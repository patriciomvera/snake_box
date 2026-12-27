import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s43008 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3482023) (lf 6125057710773940551712) (lf 57349)) (node (lf 6375596059) (lf 126453166161996) (lf 6375596059) (lf 6375596059)) (node (lf 2039993) (lf 9372062981116543303732) (lf 2039993) (lf 2039993)) (node (lf 122609976533143) (lf 7305577260705321746440) (lf 122609976533143) (lf 122609976533143))) (node (node (lf 1187977) (lf 3309873) (lf 855785096081817648) (lf 1187977)) (node (lf 11611185315) (lf 837755300114546716) (lf 11611185315) (lf 11611185315)) (node (lf 9371806279240076607646) (lf 102259682246714) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 140202699579551) (lf 7453340364479616499720) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 11879587985) (lf 3539291) (lf 11879587985) (lf 11879587985)) (node (lf 1417261) (lf 7822239236948668891180) (lf 1417261) (lf 1417261)) (node (lf 127008023109831) (lf 9150620994035402981440) (lf 127008023109831) (lf 127008023109831)) (node (lf 66527500755017) (lf 8560054939110678544396) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1237141) (lf 819749693805658123) (lf 1237141) (lf 1237141)) (node (lf 3959873587) (lf 7084369478396991160372) (lf 3959873587) (lf 3959873587)) (node (lf 62127843434569) (lf 981901274516242516) (lf 62127843434569) (lf 62127843434569)) (node (lf 7986798647) (lf 7305793440084505690132) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1335429) (lf 3211535) (lf 8191147090228696973344) (lf 1335429)) (node (lf 53328528793629) (lf 1144034161180262490) (lf 53328528793629) (lf 53328528793629)) (node (lf 855787295844221082) (lf 8486367065097252634678) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1558297154224275482) (lf 7453178234893030866952) (lf 1558297154224275482) (lf 1558297154224275482))) (node (node (lf 95117487743109) (lf 3277119) (lf 891820490707484740) (lf 95117487743109)) (node (lf 10847144912192639614982) (lf 85769423749148) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 106115557171361) (lf 954865383100809274) (lf 106115557171361) (lf 106115557171361)) (node (lf 15101321425) (lf 8560226073697495678984) (lf 15101321425) (lf 15101321425))) (node (node (lf 12013723795) (lf 3309929) (lf 12013723795) (lf 12013723795)) (node (lf 103915460010125) (lf 864785691555921964) (lf 103915460010125) (lf 103915460010125)) (node (lf 12101532530700077023300) (lf 1117009263874179144) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 630829) (lf 8560181039900245147660) (lf 630829) (lf 630829))) (node (node (lf 85232590957989897410068490) (lf 1035926879402246196) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1387137825643986964) (lf 837768494254080052) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 15034097808) (lf 8486511197877514797142) (lf 15034097808) (lf 15034097808)) (node (lf 25233924214) (lf 828750302432985110) (lf 25233924214) (lf 25233924214)))) (node (node (node (lf 4630585349) (lf 3195163) (lf 828755800930730020) (lf 4630585349)) (node (lf 12953329821) (lf 8043555121041219354652) (lf 12953329821) (lf 12953329821)) (node (lf 35738356244535) (lf 7896161326730020814902) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101305051) (lf 7010501413119470108680) (lf 15101305051) (lf 15101305051))) (node (node (lf 81605370723245044590002182) (lf 3342663) (lf 1071978769453793374) (lf 81605370723245044590002182)) (node (lf 11879637129) (lf 9150539909450900865052) (lf 11879637129) (lf 11879637129)) (node (lf 6644359235) (lf 105558217130048) (lf 6644359235) (lf 6644359235)) (node (lf 1900740) (lf 8191020978444014092300) (lf 1900740) (lf 1900740))) (node (node (lf 12147925139) (lf 3449251) (lf 12147925139) (lf 12147925139)) (node (lf 7449600047) (lf 963864884029259820) (lf 7449600047) (lf 7449600047)) (node (lf 5167996997) (lf 139646433361992) (lf 5167996997) (lf 5167996997)) (node (lf 1144045712428351662) (lf 7674539170375017906196) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 18143888236565) (lf 102263641669690) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015777091751) (lf 1008905279020531764) (lf 105015777091751) (lf 105015777091751)) (node (lf 14698569875) (lf 1117012562409291866) (lf 14698569875) (lf 14698569875)) (node (lf 141304358953199) (lf 909828289865531414) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 1105927) (lf 3309861) (lf 891813892429758502) (lf 1105927)) (node (lf 11208532131) (lf 6863008536317934354460) (lf 11208532131) (lf 11208532131)) (node (lf 140200686117051) (lf 8486511180285328752694) (lf 140200686117051) (lf 140200686117051)) (node (lf 105784551419033653416149022) (lf 7010555456314998652936) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 2214731789) (lf 3293521) (lf 8560226109981379395658) (lf 2214731789)) (node (lf 1044936280432230564) (lf 9371981903129110954012) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 14295801989) (lf 954868681635692608) (lf 14295801989) (lf 14295801989)) (node (lf 131407277777063) (lf 7010483400919983849484) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 47832447049751) (lf 117656804573195) (lf 47832447049751) (lf 47832447049751)) (node (lf 11215908654132681342992) (lf 963864885774172204) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6375989319) (lf 119854284357708) (lf 6375989319) (lf 6375989319)) (node (lf 811059) (lf 7674593213570546450452) (lf 811059) (lf 811059))) (node (node (lf 121506840682637) (lf 9060319304) (lf 121506840682637) (lf 121506840682637)) (node (lf 106115288719541) (lf 8043744285419708792884) (lf 106115288719541) (lf 106115288719541)) (node (lf 65426780905495) (lf 6051162634893771505672) (lf 65426780905495) (lf 65426780905495)) (node (lf 17249067233) (lf 828750302701420570) (lf 17249067233) (lf 17249067233))))) (node (node (node (node (lf 548869) (lf 3178761) (lf 6272640670563140157472) (lf 548869)) (node (lf 10805829787) (lf 136348770959436) (lf 10805829787) (lf 10805829787)) (node (lf 1414164371814629418) (lf 7896044233139708969014) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1761493) (lf 8781316786604770230280) (lf 1761493) (lf 1761493))) (node (node (lf 352267) (lf 3506485) (lf 1044936280431722544) (lf 352267)) (node (lf 1417381) (lf 864776895462899740) (lf 1417381) (lf 1417381)) (node (lf 175926223028256) (lf 1144016568389795898) (lf 175926223028256) (lf 175926223028256)) (node (lf 9371954918371161129118) (lf 7305793433487435923464) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 1204243) (lf 3277151) (lf 1204243) (lf 1204243)) (node (lf 24741897609229) (lf 819749697698054188) (lf 24741897609229) (lf 24741897609229)) (node (lf 1035945575865442438) (lf 9372062987713613070400) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16712016103) (lf 7674638245168773726220) (lf 16712016103) (lf 16712016103))) (node (node (lf 1515671) (lf 981879282806915083) (lf 1515671) (lf 1515671)) (node (lf 12148170915) (lf 8264961099116549947444) (lf 12148170915) (lf 12148170915)) (node (lf 62128917192781) (lf 1008922872280514644) (lf 62128917192781) (lf 62128917192781)) (node (lf 16712130775) (lf 8191246162823429537812) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 1597575) (lf 3326223) (lf 936849888300892192) (lf 1597575)) (node (lf 53330676293649) (lf 123152819290123) (lf 53330676293649) (lf 53330676293649)) (node (lf 12953559227) (lf 954863182198407222) (lf 12953559227) (lf 12953559227)) (node (lf 122610379350171) (lf 6125039683181291503624) (lf 122610379350171) (lf 122610379350171))) (node (node (lf 702640716170477700) (lf 3408193) (lf 1044942878038360132) (lf 702640716170477700)) (node (lf 12282290339) (lf 963856087936237596) (lf 12282290339) (lf 12282290339)) (node (lf 141300197630113) (lf 963872582355566650) (lf 141300197630113) (lf 141300197630113)) (node (lf 123710025113761) (lf 5682263784414951669772) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 7748434236364146507923) (lf 3309935) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 846771849111306380) (lf 8486367059599694495788) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1663051) (lf 117655261069384) (lf 1663051) (lf 1663051)) (node (lf 69826572574767) (lf 8560226075896518934540) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 120407060603027) (lf 837769590141796363) (lf 120407060603027) (lf 120407060603027)) (node (lf 846777897163571364) (lf 864790089602433076) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 5704933443) (lf 1035945569556414550) (lf 5704933443) (lf 5704933443)) (node (lf 16712016057) (lf 6493992586751244533782) (lf 16712016057) (lf 16712016057)))) (node (node (node (lf 2483200005) (lf 3375389) (lf 891813892295540772) (lf 2483200005)) (node (lf 123708011454621) (lf 6715425576528734748700) (lf 123708011454621) (lf 123708011454621)) (node (lf 35738356211759) (lf 954863184077553718) (lf 35738356211759) (lf 35738356211759)) (node (lf 15101304989) (lf 828753600028393480) (lf 15101304989) (lf 15101304989))) (node (node (lf 1433745) (lf 3490121) (lf 8191291221909447508030) (lf 1433745)) (node (lf 15637733513) (lf 963856089681149980) (lf 15637733513) (lf 15637733513)) (node (lf 13624729795) (lf 1144019866924679232) (lf 13624729795) (lf 13624729795)) (node (lf 15570862244) (lf 6272568601973985820684) (lf 15570862244) (lf 15570862244))) (node (node (lf 117110136283283) (lf 3187075) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040468655) (lf 94565516804140) (lf 16040468655) (lf 16040468655)) (node (lf 44535388872717) (lf 1035944469373550668) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856913489) (lf 7010483405318030360596) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1279039888305635348) (lf 102262098051079) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 105015642841255) (lf 963869282075770932) (lf 105015642841255) (lf 105015642841255)) (node (lf 186922681647124) (lf 9150621011627589025888) (lf 186922681647124) (lf 186922681647124)) (node (lf 141304358887615) (lf 1071957876451164182) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 581639) (lf 3260711) (lf 1044936279760633894) (lf 581639)) (node (lf 12013854883) (lf 8043600157037493141532) (lf 12013854883) (lf 12013854883)) (node (lf 140200686117039) (lf 1035927977370370102) (lf 140200686117039) (lf 140200686117039)) (node (lf 123710025195735) (lf 7674638242969750470664) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 3288473609) (lf 3424597) (lf 3288473609) (lf 3288473609)) (node (lf 1400875) (lf 6715425585324827770924) (lf 1400875) (lf 1400875)) (node (lf 56629748359235) (lf 8265105220901695832128) (lf 56629748359235) (lf 56629748359235)) (node (lf 135805726941383) (lf 828752500785184780) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 10256777044239291965446) (lf 819740897712504843) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 11879702701) (lf 8486484153190006341676) (lf 11879702701) (lf 11879702701)) (node (lf 14027448519) (lf 1144037459110920268) (lf 14027448519) (lf 14027448519)) (node (lf 2023603) (lf 828759098391920660) (lf 2023603) (lf 2023603))) (node (node (lf 8117288054694580748428) (lf 117653516124167) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12953526455) (lf 8265123228703135580212) (lf 12953526455) (lf 12953526455)) (node (lf 14967038163) (lf 7305541231908302716936) (lf 14967038163) (lf 14967038163)) (node (lf 17248821441) (lf 828753601236353050) (lf 17248821441) (lf 17248821441))))) (node (node (node (node (lf 286731) (lf 3293449) (lf 828755800662294560) (lf 286731)) (node (lf 10671579287) (lf 1035944471588290644) (lf 10671579287) (lf 10671579287)) (node (lf 105016045559979) (lf 837769593765707830) (lf 105016045559979) (lf 105016045559979)) (node (lf 16711950549) (lf 7231799291609604079624) (lf 16711950549) (lf 16711950549))) (node (node (lf 1400971) (lf 3522871) (lf 7674737344151785357360) (lf 1400971)) (node (lf 12148121765) (lf 864776897878818844) (lf 12148121765) (lf 12148121765)) (node (lf 106115691421857) (lf 1008908577555447866) (lf 106115691421857) (lf 106115691421857)) (node (lf 53332689952801) (lf 8560172030501967134728) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 5570207763) (lf 3408225) (lf 5570207763) (lf 5570207763)) (node (lf 97318390292645) (lf 837764093791649836) (lf 97318390292645) (lf 97318390292645)) (node (lf 40136939708425) (lf 123151745384520) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040681643) (lf 909828289194442764) (lf 16040681643) (lf 16040681643))) (node (node (lf 1319049) (lf 819754091852234763) (lf 1319049) (lf 1319049)) (node (lf 12282388627) (lf 9371765743541136310324) (lf 12282388627) (lf 12282388627)) (node (lf 101553901283135817486237712) (lf 1117009263874408532) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 17114783927) (lf 8560226080294565445652) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1335443) (lf 3293461) (lf 7674701306558673305632) (lf 1335443)) (node (lf 10625756967207516225552) (lf 1117019160485757030) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 12953559221) (lf 954863182198439990) (lf 12953559221) (lf 12953559221)) (node (lf 122610245066907) (lf 7305631303900850290696) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 253969) (lf 3547567) (lf 1071965575314260038) (lf 253969)) (node (lf 15503646887) (lf 85769423781916) (lf 15503646887) (lf 15503646887)) (node (lf 9445602264933595480224) (lf 1008908578629353530) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 17248821457) (lf 6272559594774731063308) (lf 17248821457) (lf 17248821457))) (node (node (lf 29139004465157) (lf 3359091) (lf 29139004465157) (lf 29139004465157)) (node (lf 3288719399) (lf 954857684640268332) (lf 3288719399) (lf 3288719399)) (node (lf 12175256455500754599946) (lf 1117012562409111624) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 110621361578709332299202606) (lf 7231799298206673846292) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 120409073901723) (lf 954863182198259723) (lf 120409073901723) (lf 120409073901723)) (node (lf 1499191) (lf 8265006135112823734324) (lf 1499191) (lf 1499191)) (node (lf 14430150867) (lf 9372062999808240975958) (lf 14430150867) (lf 14430150867)) (node (lf 1810621) (lf 7674593214670058078230) (lf 1810621) (lf 1810621)))) (node (node (node (lf 11074084997) (lf 3522845) (lf 7674728330355460833316) (lf 11074084997)) (node (lf 123708011454609) (lf 810733699934355484) (lf 123708011454609) (lf 123708011454609)) (node (lf 34638576148527) (lf 8265105215404137693238) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332690034775) (lf 7453232278088559411208) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 1433735) (lf 3293515) (lf 7674755369545411149892) (lf 1433735)) (node (lf 12416491657) (lf 8486484144393913319452) (lf 12416491657) (lf 12416491657)) (node (lf 1613893) (lf 1008911876090331200) (lf 1613893) (lf 1613893)) (node (lf 57731273252903) (lf 6051225687487578062860) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 12147925125) (lf 3383707) (lf 12147925125) (lf 12147925125)) (node (lf 12819226791) (lf 8043735273822407524396) (lf 12819226791) (lf 12819226791)) (node (lf 1695823) (lf 981902372551442508) (lf 1695823) (lf 1695823)) (node (lf 7584161841) (lf 6272631656766815633428) (lf 7584161841) (lf 7584161841))) (node (node (lf 88521223397525) (lf 105557948629003) (lf 88521223397525) (lf 88521223397525)) (node (lf 135802505322663) (lf 98963563315252) (lf 135802505322663) (lf 135802505322663)) (node (lf 14295916741) (lf 9372063005305799114848) (lf 14295916741) (lf 14295916741)) (node (lf 140204310257855) (lf 7674728322658879438870) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 1630343) (lf 3195179) (lf 8560226090190170095654) (lf 1630343)) (node (lf 29140078338053) (lf 9150404801462079504412) (lf 29140078338053) (lf 29140078338053)) (node (lf 140200551866543) (lf 9372062982216054931510) (lf 140200551866543) (lf 140200551866543)) (node (lf 140202833862871) (lf 882806691161735176) (lf 140202833862871) (lf 140202833862871))) (node (node (lf 5436219409) (lf 3359063) (lf 5436219409) (lf 5436219409)) (node (lf 11745468587) (lf 7896017206044386557996) (lf 11745468587) (lf 11745468587)) (node (lf 98530627489893313900199942) (lf 8265123235300205346880) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1108016365787996358) (lf 828753600296828940) (lf 1108016365787996358) (lf 1108016365787996358))) (node (node (lf 14429642899) (lf 954848891969896476) (lf 14429642899) (lf 14429642899)) (node (lf 11879686289) (lf 8486511174787770613804) (lf 11879686289) (lf 11879686289)) (node (lf 14966972619) (lf 136347495825484) (lf 14966972619) (lf 14966972619)) (node (lf 8523817079) (lf 855785094202769428) (lf 8523817079) (lf 8523817079))) (node (node (lf 8117414157133615890572) (lf 9060614216) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 16711622839) (lf 9371927873127721943092) (lf 16711622839) (lf 16711622839)) (node (lf 16577716439) (lf 5682263782215928414216) (lf 16577716439) (lf 16577716439)) (node (lf 3195139) (lf 891813891624452122) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 548899) (lf 3244301) (lf 7010555469509138186272) (lf 548899)) (node (lf 14966579351) (lf 1117010364392734806) (lf 14966579351) (lf 14966579351)) (node (lf 105015911276699) (lf 7822284278442500816950) (lf 105015911276699) (lf 105015911276699)) (node (lf 136354475983060) (lf 5903651732698609958920) (lf 136354475983060) (lf 136354475983060))) (node (node (lf 80999653353768227677749252) (lf 3506491) (lf 936853188446388286) (lf 80999653353768227677749252)) (node (lf 30239724199971) (lf 954848888547246108) (lf 30239724199971) (lf 30239724199971)) (node (lf 106115691323553) (lf 1144016568389828666) (lf 106115691323553) (lf 106115691323553)) (node (lf 193520556703776) (lf 8560181037701221892104) (lf 193520556703776) (lf 193520556703776))) (node (node (lf 10403094675) (lf 3539297) (lf 10403094675) (lf 10403094675)) (node (lf 95119232770189) (lf 8486340038001930223660) (lf 95119232770189) (lf 95119232770189)) (node (lf 57729796874309) (lf 139646433067080) (lf 57729796874309) (lf 57729796874309)) (node (lf 1654954) (lf 7305766414088694906892) (lf 1654954) (lf 1654954))) (node (node (lf 1269787) (lf 98961147199499) (lf 1269787) (lf 1269787)) (node (lf 1482805) (lf 7896044232040197341236) (lf 1482805) (lf 1482805)) (node (lf 123159329751184) (lf 8486484176279750525014) (lf 123159329751184) (lf 123159329751184)) (node (lf 9372063017957162926262) (lf 7010456384819777716246) (lf 9372063017957162926262) (lf 9372063017957162926262)))) (node (node (node (lf 1089541) (lf 3277079) (lf 7674737335355692335136) (lf 1089541)) (node (lf 12953329823) (lf 6715389547731715719196) (lf 12953329823) (lf 12953329823)) (node (lf 12685058205) (lf 1035927976699068470) (lf 12685058205) (lf 12685058205)) (node (lf 999920078253867162) (lf 8560009900915381501960) (lf 999920078253867162) (lf 999920078253867162))) (node (node (lf 385031) (lf 3211591) (lf 999913478834339920) (lf 385031)) (node (lf 12416508069) (lf 8043735265026314502172) (lf 12416508069) (lf 12416508069)) (node (lf 4765294659) (lf 9371981919621785370682) (lf 4765294659) (lf 4765294659)) (node (lf 9445746397716005126304) (lf 7231790286609372577804) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 10182836931262867980292) (lf 3252619) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 4228243499) (lf 94565516771372) (lf 4228243499) (lf 4228243499)) (node (lf 981897982089117834) (lf 1144037459110920264) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040911023) (lf 6125012668180596998164) (lf 16040911023) (lf 16040911023))) (node (node (lf 8043618172539944263818) (lf 1035927978913873974) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 11437512784544503578662) (lf 9371810779537410097204) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14698602707) (lf 9371954915616207143002) (lf 14698602707) (lf 14698602707)) (node (lf 1720444884563640414) (lf 7453277321781414592534) (lf 1720444884563640414) (lf 1720444884563640414)))) (node (node (node (lf 13221601413) (lf 3277089) (lf 828759099599880230) (lf 13221601413)) (node (lf 2885984291) (lf 8486313007608072929308) (lf 2885984291) (lf 2885984291)) (node (lf 96114251527134608588390430) (lf 8265123229802647207990) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 69825498701903) (lf 7305676339897124077576) (lf 69825498701903) (lf 69825498701903))) (node (node (lf 1695919) (lf 3178833) (lf 8560289157077627813956) (lf 1695919)) (node (lf 15637881009) (lf 8486511165991677591580) (lf 15637881009) (lf 15637881009)) (node (lf 97926090784102505085681668) (lf 1144019866924712000) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 108203214782563847118798918) (lf 7305604284502109274124) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 117108525670533) (lf 3539327) (lf 117108525670533) (lf 117108525670533)) (node (lf 35737416622125) (lf 9371900847131911159852) (lf 35737416622125) (lf 35737416622125)) (node (lf 7449747535) (lf 1117010363385823308) (lf 7449747535) (lf 7449747535)) (node (lf 974947) (lf 7674584206371291693076) (lf 974947) (lf 974947))) (node (node (lf 86322065875085) (lf 1008911878707740736) (lf 86322065875085) (lf 86322065875085)) (node (lf 9076653869361651925158) (lf 8265096207105371308084) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 990909030104334484) (lf 1144050653250650224) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1153061708849987774) (lf 8560226081394077073430) (lf 1153061708849987774) (lf 1153061708849987774)))) (node (node (node (lf 9740205138888510980100) (lf 3178801) (lf 891813892698193962) (lf 9740205138888510980100)) (node (lf 1315079681447600132) (lf 837755297698627612) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 9371810785588751548590) (lf 7896071256936496496698) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 122610245099679) (lf 1044936277747367944) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 14026940557) (lf 3359067) (lf 14026940557) (lf 14026940557)) (node (lf 11745452195) (lf 9371756731943835041836) (lf 11745452195) (lf 11745452195)) (node (lf 98531217821735768159698950) (lf 8486511185782886891584) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1108016365720617126) (lf 8560036924712169029644) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 118209782210711) (lf 85770967580700) (lf 118209782210711) (lf 118209782210711)) (node (lf 1466419) (lf 9371981911925203976236) (lf 1466419) (lf 1466419)) (node (lf 16040845519) (lf 963886876006727764) (lf 16040845519) (lf 16040845519)) (node (lf 8523800679) (lf 999900282278887444) (lf 8523800679) (lf 8523800679))) (node (node (lf 4228128799) (lf 116553870311435) (lf 4228128799) (lf 4228128799)) (node (lf 16711622837) (lf 1035926877858742324) (lf 16711622837) (lf 16711622837)) (node (lf 16577650839) (lf 6493920521460625080328) (lf 16577650839) (lf 16577650839)) (node (lf 3293443) (lf 7674728324857902694426) (lf 3293443) (lf 3293443)))))) (node (node (node (node (node (lf 90117) (lf 3514795) (lf 828752502127362080) (lf 90117)) (node (lf 4228112407) (lf 9060614220) (lf 4228112407) (lf 4228112407)) (node (lf 1531963) (lf 837769591081353270) (lf 1531963) (lf 1531963)) (node (lf 135804653068439) (lf 7674512142180183867400) (lf 135804653068439) (lf 135804653068439))) (node (node (lf 1138699) (lf 3375413) (lf 891813893100847152) (lf 1138699)) (node (lf 12148056227) (lf 9150422815860589019164) (lf 12148056227) (lf 12148056227)) (node (lf 1581121) (lf 954865381221662778) (lf 1581121) (lf 1581121)) (node (lf 9371954918371161194702) (lf 7674701293364533772296) (lf 9371954918371161194702) (lf 9371954918371161194702))) (node (node (lf 14027071633) (lf 3162463) (lf 14027071633) (lf 14027071633)) (node (lf 26941055131685) (lf 7896026213243641315372) (lf 26941055131685) (lf 26941055131685)) (node (lf 963883583311200390) (lf 9371981922920320254016) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 66528037642313) (lf 828759097855049740) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10805764233) (lf 837764092583575563) (lf 10805764233) (lf 10805764233)) (node (lf 3691405347) (lf 819754093328646196) (lf 3691405347) (lf 3691405347)) (node (lf 62128917192783) (lf 9150566961834990714964) (lf 62128917192783) (lf 62128917192783)) (node (lf 7986667575) (lf 7674728321559367811092) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1597573) (lf 3244303) (lf 855785095008075808) (lf 1597573)) (node (lf 53330676293663) (lf 1144034161448697946) (lf 53330676293663) (lf 53330676293663)) (node (lf 855787295844155546) (lf 864791191529979958) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1558297154224209946) (lf 7674539163777948139528) (lf 1558297154224209946) (lf 1558297154224209946))) (node (node (lf 95118293082253) (lf 3309887) (lf 909834889216999492) (lf 95118293082253)) (node (lf 10847144912193109417990) (lf 1116978477548503068) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 106115557105825) (lf 9150539925943575281722) (lf 106115557105825) (lf 106115557105825)) (node (lf 17248821471) (lf 8781587002582412951560) (lf 17248821471) (lf 17248821471))) (node (node (lf 14161207443) (lf 3162479) (lf 14161207443) (lf 14161207443)) (node (lf 846773498580123812) (lf 7896071249239915102252) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 12101424440460528091144) (lf 1144030862041055304) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 1957999) (lf 8781541968785162420236) (lf 1957999) (lf 1957999))) (node (node (lf 102815008792731) (lf 98963563118599) (lf 102815008792731) (lf 102815008792731)) (node (lf 169328347742228) (lf 9150422829054728552500) (lf 169328347742228) (lf 169328347742228)) (node (lf 1728595) (lf 1008923971792142422) (lf 1728595) (lf 1728595)) (node (lf 25233924200) (lf 7305631311597431685142) (lf 25233924200) (lf 25233924200)))) (node (node (node (lf 1409392645) (lf 3244315) (lf 828759099465662500) (lf 1409392645)) (node (lf 15100813469) (lf 8486276978811053899804) (lf 15100813469) (lf 15100813469)) (node (lf 35738356244527) (lf 8043735279319965663286) (lf 35738356244527) (lf 35738356244527)) (node (lf 14832853205) (lf 7453223270889304653832) (lf 14832853205) (lf 14832853205))) (node (node (lf 1187979) (lf 3408201) (lf 1071984267011932264) (lf 1187979)) (node (lf 15637815463) (lf 9371900838335818137628) (lf 15637815463) (lf 15637815463)) (node (lf 13356277955) (lf 1008911876090298432) (lf 13356277955) (lf 13356277955)) (node (lf 1900708) (lf 8559955859918876213260) (lf 1900708) (lf 1900708))) (node (node (lf 14295408787) (lf 3473785) (lf 14295408787) (lf 14295408787)) (node (lf 11879702699) (lf 981879282807177260) (lf 11879702699) (lf 11879702699)) (node (lf 42336231399437) (lf 963886874261880908) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584211049) (lf 6051252713483388846100) (lf 7584211049) (lf 7584211049))) (node (node (lf 18143888236557) (lf 102259682131979) (lf 18143888236557) (lf 18143888236557)) (node (lf 135802505339063) (lf 98963563282484) (lf 135802505339063) (lf 135802505339063)) (node (lf 8043744303020015894674) (lf 1144034160576168026) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 141304358953183) (lf 936849887629803542) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 73735) (lf 3162407) (lf 909828290939273254) (lf 73735)) (node (lf 11476967587) (lf 7084369465202851627036) (lf 11476967587) (lf 11476967587)) (node (lf 106115691372719) (lf 1008906379606097974) (lf 106115691372719) (lf 106115691372719)) (node (lf 105785658228184424664121374) (lf 7231916385199915925512) (lf 105785658228184424664121374) (lf 105785658228184424664121374))) (node (node (lf 3288473613) (lf 3342673) (lf 8560289163674697580624) (lf 3288473613)) (node (lf 1044936279761125512) (lf 1116978477548830748) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 116561454579844) (lf 9150539929242110165056) (lf 116561454579844) (lf 116561454579844)) (node (lf 135805324288199) (lf 7305631306099873546252) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 10256632915856606773254) (lf 123154362793995) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11216124826914795126800) (lf 9150548925446248644652) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 7449731143) (lf 1117012562409111628) (lf 7449731143) (lf 7449731143)) (node (lf 679987) (lf 6494019607249497178132) (lf 679987) (lf 679987))) (node (node (lf 103914386137229) (lf 116553870278663) (lf 103914386137229) (lf 103914386137229)) (node (lf 12416639157) (lf 8265105214304626065460) (lf 12416639157) (lf 12416639157)) (node (lf 12618104422856248672326) (lf 6272523563778688778248) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 17249067201) (lf 7010483408616565243930) (lf 17249067201) (lf 17249067201))))) (node (node (node (node (lf 286727) (lf 3211529) (lf 828753601639006240) (lf 286727)) (node (lf 10805829783) (lf 1008922871206674439) (lf 10805829783) (lf 10805829783)) (node (lf 1414164371814629402) (lf 8043618185729653817398) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 16711950551) (lf 5903633718300100444168) (lf 16711950551) (lf 16711950551))) (node (node (lf 614411) (lf 3522869) (lf 1071957878195994672) (lf 614411)) (node (lf 12148056197) (lf 7822284264148849655836) (lf 12148056197) (lf 12148056197)) (node (lf 1441187619047604256) (lf 954865381221695546) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 9371954918370892693662) (lf 7453367386077380771848) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 1543675923) (lf 3318163) (lf 1543675923) (lf 1543675923)) (node (lf 3020251149) (lf 9150404810258172526636) (lf 3020251149) (lf 3020251149)) (node (lf 8486466157489704943750) (lf 116553870311496) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1908967) (lf 855785093665898508) (lf 1908967) (lf 1908967))) (node (node (lf 1319061) (lf 981879286095626284) (lf 1319061) (lf 1319061)) (node (lf 12148170899) (lf 8486322028001467220020) (lf 12148170899) (lf 12148170899)) (node (lf 62128917192777) (lf 9150593983432754987092) (lf 62128917192777) (lf 62128917192777)) (node (lf 16712130743) (lf 8560181044298291658772) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 1204363) (lf 3178773) (lf 999900283084193824) (lf 1204363)) (node (lf 10625612834976808796176) (lf 1117015861950873696) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 12685107381) (lf 1008906378532159542) (lf 12685107381) (lf 12685107381)) (node (lf 121510733439179) (lf 6493974564656153624584) (lf 121510733439179) (lf 121510733439179))) (node (node (lf 774698310208405636) (lf 3440961) (lf 936857586492899398) (lf 774698310208405636)) (node (lf 15503515811) (lf 981870486714155036) (lf 15503515811) (lf 15503515811)) (node (lf 7121298999747529801888) (lf 9371909862027747311674) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 15101305041) (lf 5903624713299868942348) (lf 15101305041) (lf 15101305041))) (node (node (lf 1220629) (lf 3342703) (lf 1220629) (lf 1220629)) (node (lf 846773498580074636) (lf 864785693971841068) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 99739700883462732043010058) (lf 1144031961552699464) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13503584177088541540398) (lf 8781587004781436207116) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 120409073885339) (lf 100064618414134) (lf 120409073885339) (lf 120409073885339)) (node (lf 846777897163571348) (lf 7822284277342989189172) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 6107619411) (lf 9371981935014948159574) (lf 6107619411) (lf 6107619411)) (node (lf 1153058410315186360) (lf 7674584207470803320854) (lf 1153058410315186360) (lf 1153058410315186360)))) (node (node (node (lf 4630683653) (lf 3391773) (lf 936849888569327652) (lf 4630683653)) (node (lf 12953329809) (lf 6862999529118679597084) (lf 12953329809) (lf 12953329809)) (node (lf 69823350956087) (lf 9150539923744552026166) (lf 69823350956087) (lf 69823350956087)) (node (lf 14832803997) (lf 7010510420318724866056) (lf 14832803997) (lf 14832803997))) (node (node (lf 1695889) (lf 3162443) (lf 8560226103384309628990) (lf 1695889)) (node (lf 12416589989) (lf 9150548916650155622428) (lf 12416589989) (lf 12416589989)) (node (lf 14161600707) (lf 954868679756578880) (lf 14161600707) (lf 14161600707)) (node (lf 1892455) (lf 6493929530858903093260) (lf 1892455) (lf 1892455))) (node (node (lf 10537312389) (lf 3219847) (lf 10537312389) (lf 10537312389)) (node (lf 11745452199) (lf 1116987273641558060) (lf 11745452199) (lf 11745452199)) (node (lf 5436448781) (lf 116555749425228) (lf 5436448781) (lf 5436448781)) (node (lf 62129856913457) (lf 7305631310497920057364) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1279039888305635340) (lf 102262098051083) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 105015642841239) (lf 981883680853688372) (lf 105015642841239) (lf 105015642841239)) (node (lf 1531270608053633044) (lf 9371981940512506298464) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 141304358756543) (lf 7305766419586253045782) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1122439) (lf 3309863) (lf 1071957877524906022) (lf 1122439)) (node (lf 12013887651) (lf 8264961085922410414108) (lf 12013887651) (lf 12013887651)) (node (lf 140200686117023) (lf 9371981917422762115126) (lf 140200686117023) (lf 140200686117023)) (node (lf 123710025195727) (lf 8191147077034557440008) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 5435957257) (lf 3473749) (lf 5435957257) (lf 5435957257)) (node (lf 90067113590792198824411146) (lf 810742495758942252) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 47834058006599) (lf 963875880890449984) (lf 47834058006599) (lf 47834058006599)) (node (lf 135805726941351) (lf 7010501415318493364236) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 84023517546408279781031942) (lf 85770967253020) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 106114751783085) (lf 981879284283686956) (lf 106114751783085) (lf 106114751783085)) (node (lf 14966989007) (lf 126451354222668) (lf 14966989007) (lf 14966989007)) (node (lf 1728691) (lf 7231916391796985692180) (lf 1728691) (lf 1728691))) (node (node (lf 8117414157133615939732) (lf 123154362794056) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 136902151184567) (lf 8486484157588052852788) (lf 136902151184567) (lf 136902151184567)) (node (lf 14430134471) (lf 7453115184498247565320) (lf 14430134471) (lf 14430134471)) (node (lf 1157564758855778496) (lf 828755800259641370) (lf 1157564758855778496) (lf 1157564758855778496))))) (node (node (node (node (lf 548875) (lf 3326217) (lf 7010528447911373914144) (lf 548875)) (node (lf 12819095707) (lf 1008923973335646294) (lf 12819095707) (lf 12819095707)) (node (lf 105016045559963) (lf 9150422830154240180278) (lf 105016045559963) (lf 105016045559963)) (node (lf 1843413) (lf 7305586267904576503816) (lf 1843413) (lf 1843413))) (node (node (lf 1663115) (lf 3359035) (lf 8560226095687728234544) (lf 1663115)) (node (lf 11611185285) (lf 9150449837458353291292) (lf 11611185285) (lf 11611185285)) (node (lf 106115691389105) (lf 1035930175722324026) (lf 106115691389105) (lf 106115691389105)) (node (lf 193520556818512) (lf 7453376393276635529224) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 1812127763) (lf 3440993) (lf 1812127763) (lf 1812127763)) (node (lf 103915728511147) (lf 7822257251347178405932) (lf 103915728511147) (lf 103915728511147)) (node (lf 57729796874311) (lf 126450682921032) (lf 57729796874311) (lf 57729796874311)) (node (lf 1949898) (lf 936849886958714892) (lf 1949898) (lf 1949898))) (node (node (lf 1515681) (lf 837768490630152203) (lf 1515681) (lf 1515681)) (node (lf 12550824099) (lf 7084387492795500675124) (lf 12550824099) (lf 12550824099)) (node (lf 101553901350691461298487312) (lf 1144030862041284692) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16577781975) (lf 8781587009179482718228) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1597587) (lf 3162391) (lf 8781505950983259668512) (lf 1597587)) (node (lf 10805829789) (lf 1144040758250029158) (lf 10805829789) (lf 10805829789)) (node (lf 12953559213) (lf 963870381587398710) (lf 12953559213) (lf 12953559213)) (node (lf 122610245001371) (lf 7453205256490795139080) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 385041) (lf 3195205) (lf 936859785516154954) (lf 385041)) (node (lf 127005875298467) (lf 1116978477548535836) (lf 127005875298467) (lf 127005875298467)) (node (lf 9445602264933327044768) (lf 9150593969139103825978) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 15101206689) (lf 6493920523659648335884) (lf 15101206689) (lf 15101206689))) (node (node (lf 46731190509573) (lf 3391859) (lf 46731190509573) (lf 46731190509573)) (node (lf 4228259887) (lf 981879282807144492) (lf 4228259887) (lf 4228259887)) (node (lf 13893198019) (lf 1144034160575987784) (lf 13893198019) (lf 13893198019)) (node (lf 13503584176538181550126) (lf 7305586274501646270484) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 120409073868947) (lf 963870384875814966) (lf 120409073868947) (lf 120409073868947)) (node (lf 30239992635415) (lf 8486367063997741006900) (lf 30239992635415) (lf 30239992635415)) (node (lf 14698586323) (lf 8486511200076538052698) (lf 14698586323) (lf 14698586323)) (node (lf 17181671612) (lf 6494019608349008805910) (lf 17181671612) (lf 17181671612)))) (node (node (node (lf 13221568645) (lf 3178785) (lf 7674737337554715590692) (lf 13221568645)) (node (lf 8265006124671624773776) (lf 7822230220953321111580) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 69823216705591) (lf 8486466144289054965814) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825498701915) (lf 7674593206973476683784) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 1695879) (lf 3342667) (lf 8560199085085080240196) (lf 1695879)) (node (lf 15637880997) (lf 981870488190664732) (lf 15637880997) (lf 15637880997)) (node (lf 42336097181763) (lf 1035933474257207360) (lf 42336097181763) (lf 42336097181763)) (node (lf 61029808365639) (lf 6125012663782550487052) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 14295408773) (lf 3408255) (lf 14295408773) (lf 14295408773)) (node (lf 16040452263) (lf 8486457131592242069548) (lf 16040452263) (lf 16040452263)) (node (lf 5436465227) (lf 1008923970718318668) (lf 5436465227) (lf 5436465227)) (node (lf 7583965233) (lf 6493992585651732906004) (lf 7583965233) (lf 7583965233))) (node (node (lf 88521223397517) (lf 105558217064459) (lf 88521223397517) (lf 88521223397517)) (node (lf 135802505322647) (lf 1116991671688069172) (lf 135802505322647) (lf 135802505322647)) (node (lf 117112149942421) (lf 1117019159479058534) (lf 117112149942421) (lf 117112149942421)) (node (lf 140203773386943) (lf 7674737329858134196246) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1122313) (lf 3244331) (lf 8560289140584953397286) (lf 1122313)) (node (lf 10773132750418740527108) (lf 9371765730346996776988) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 140200551833775) (lf 864793387868880954) (lf 140200551833775) (lf 140200551833775)) (node (lf 140202833862815) (lf 891813890416492552) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 9731940489) (lf 3408215) (lf 9731940489) (lf 9731940489)) (node (lf 102815948431523) (lf 8043591158634331406380) (lf 102815948431523) (lf 102815948431523)) (node (lf 98531217785703672605851654) (lf 8486484164185122619456) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1108016365787996326) (lf 7305658327697637818380) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 12282224791) (lf 963856091224653852) (lf 12282224791) (lf 12282224791)) (node (lf 106114751766673) (lf 1008900882047959084) (lf 106114751766673) (lf 106114751766673)) (node (lf 16040714443) (lf 139646433361996) (lf 16040714443) (lf 16040714443)) (node (lf 8121147495) (lf 882806691967041556) (lf 8121147495) (lf 8121147495))) (node (node (lf 1302559) (lf 7516782603) (lf 1302559) (lf 1302559)) (node (lf 12953526453) (lf 1008905280094470196) (lf 12953526453) (lf 12953526453)) (node (lf 14967038103) (lf 5903624711100845686792) (lf 14967038103) (lf 14967038103)) (node (lf 3227907) (lf 936849887898239002) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260685) (lf 7305703374689027883040) (lf 77978150488493595035746308)) (node (lf 14966841503) (lf 1144031962157006934) (lf 14966841503) (lf 14966841503)) (node (lf 105015911211163) (lf 7896071254737473241142) (lf 105015911211163) (lf 105015911211163)) (node (lf 1794139) (lf 828747002958528520) (lf 1794139) (lf 1794139))) (node (node (lf 81000833945388945089052676) (lf 3522875) (lf 999903583229689918) (lf 81000833945388945089052676)) (node (lf 56628540203047) (lf 981870486714122268) (lf 56628540203047) (lf 56628540203047)) (node (lf 141300197744817) (lf 8043735281518988918842) (lf 141300197744817) (lf 141300197744817)) (node (lf 15101321437) (lf 7674755336560062316552) (lf 15101321437) (lf 15101321437))) (node (node (lf 12013707411) (lf 3359079) (lf 12013707411) (lf 12013707411)) (node (lf 103915460059277) (lf 837764096207568940) (lf 103915460059277) (lf 103915460059277)) (node (lf 44535120437257) (lf 981901273039798344) (lf 44535120437257) (lf 44535120437257)) (node (lf 15973564586) (lf 7674701295563557027852) (lf 15973564586) (lf 15973564586))) (node (node (lf 50031738724379) (lf 954862082686615563) (lf 50031738724379) (lf 50031738724379)) (node (lf 29140480991253) (lf 8043618184630142189620) (lf 29140480991253) (lf 29140480991253)) (node (lf 14027440272) (lf 981902374027870294) (lf 14027440272) (lf 14027440272)) (node (lf 2039929) (lf 7305604289999667413014) (lf 2039929) (lf 2039929)))) (node (node (node (lf 872488965) (lf 3293463) (lf 8560181050895361425440) (lf 872488965)) (node (lf 15100813471) (lf 774704902646890524) (lf 15100813471) (lf 15100813471)) (node (lf 12684992669) (lf 100063074943030) (lf 12684992669) (lf 12684992669)) (node (lf 999920078253801626) (lf 6272631650169745866760) (lf 999920078253801626) (lf 999920078253801626))) (node (node (lf 385055) (lf 3227975) (lf 1044949475108126800) (lf 385055)) (node (lf 11208532105) (lf 8265096193911231774748) (lf 11208532105) (lf 11208532105)) (node (lf 5033730115) (lf 1116994970223247418) (lf 5033730115) (lf 5033730115)) (node (lf 6913024067) (lf 7305577262904345001996) (lf 6913024067) (lf 6913024067))) (node (node (lf 10182981046450943836164) (lf 3375481) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 7449468971) (lf 1116987273641525292) (lf 7449468971) (lf 7449468971)) (node (lf 44535388921925) (lf 126451354222664) (lf 44535388921925) (lf 44535388921925)) (node (lf 17114718415) (lf 828747003763834900) (lf 17114718415) (lf 17114718415))) (node (node (lf 8043618171440365453450) (lf 100063074762763) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11437512784544503578646) (lf 98961147363380) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14430134467) (lf 1035947768579670106) (lf 14430134467) (lf 14430134467)) (node (lf 1720444884563640382) (lf 7674638250666331865110) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 11074183301) (lf 3326241) (lf 7674638259462424887334) (lf 11074183301)) (node (lf 6644080675) (lf 810733702350274588) (lf 6644080675) (lf 6644080675)) (node (lf 96114251522628260181950494) (lf 981884781841825846) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 69825498701855) (lf 7453250292487068925960) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 7600842271574581133446) (lf 3211601) (lf 8560226107782356140102) (lf 7600842271574581133446)) (node (lf 15637815433) (lf 1008892085954936860) (lf 15637815433) (lf 15637815433)) (node (lf 11953832472922519257092) (lf 8043735284817523802176) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 108203214782563847118798886) (lf 6051252709085342334988) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 117110136283269) (lf 100064618266635) (lf 117110136283269) (lf 117110136283269)) (node (lf 62126769446959) (lf 8043744281021662281772) (lf 62126769446959) (lf 62126769446959)) (node (lf 5302214727) (lf 1144031961552699468) (lf 5302214727) (lf 5302214727)) (node (lf 974931) (lf 828753600833699860) (lf 974931) (lf 974931))) (node (node (lf 103914386186389) (lf 1035933476472012864) (lf 103914386186389) (lf 103914386186389)) (node (lf 9076653869361651925142) (lf 954862084565925940) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1761367) (lf 5460866824533992112136) (lf 1761367) (lf 1761367)) (node (lf 1153061708313116862) (lf 6051252716781923729434) (lf 1153061708313116862) (lf 1153061708313116862)))) (node (node (node (lf 1188989884648439812) (lf 3211569) (lf 936849888971980842) (lf 1188989884648439812)) (node (lf 11611185315) (lf 7822257242551085383708) (lf 11611185315) (lf 11611185315)) (node (lf 9371810785588751548574) (lf 8265006138411358617658) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 140202699612367) (lf 1071957875511640072) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 10805715081) (lf 3391835) (lf 10805715081) (lf 10805715081)) (node (lf 12550791339) (lf 6863008545114027376684) (lf 12550791339) (lf 12550791339)) (node (lf 118211393151171) (lf 1008911877164236864) (lf 118211393151171) (lf 118211393151171)) (node (lf 1908841) (lf 8781397853597086302220) (lf 1908841) (lf 1908841))) (node (node (lf 7896026205551422750854) (lf 85769423388683) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3691421747) (lf 1116987273641852972) (lf 3691421747) (lf 3691421747)) (node (lf 1712209) (lf 9150548947436481200212) (lf 1712209) (lf 1712209)) (node (lf 8523800663) (lf 1044936278552674324) (lf 8523800663) (lf 8523800663))) (node (node (lf 6375612447) (lf 119852807847947) (lf 6375612447) (lf 6375612447)) (node (lf 1581241) (lf 9371981916323250487348) (lf 1581241) (lf 1581241)) (node (lf 122609976631495) (lf 828743704423596040) (lf 122609976631495) (lf 122609976631495)) (node (lf 3318163) (lf 8560172040397571784730) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 155653) (lf 3547567) (lf 7305649331493499338784) (lf 155653)) (node (lf 6375596055) (lf 7516815371) (lf 6375596055) (lf 6375596055)) (node (lf 34638576115739) (lf 837769591349788726) (lf 34638576115739) (lf 34638576115739)) (node (lf 9076798001593970114710) (lf 8191020976244990836744) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 106507) (lf 3391797) (lf 936849889374634032) (lf 106507)) (node (lf 12148121765) (lf 9371783744745506291740) (lf 12148121765) (lf 12148121765)) (node (lf 35738356162593) (lf 102262098165818) (lf 35738356162593) (lf 35738356162593)) (node (lf 8265145767599913156766) (lf 8191210127429340741640) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 14027202705) (lf 3211615) (lf 14027202705) (lf 14027202705)) (node (lf 26941055131661) (lf 8043600165833586163756) (lf 26941055131661) (lf 26941055131661)) (node (lf 1035941177349128326) (lf 1116998268758130752) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1621357445551800392) (lf 7010555458514021908492) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 1319063) (lf 94563100622859) (lf 1319063) (lf 1319063)) (node (lf 12282405043) (lf 7822239241346715402292) (lf 12282405043) (lf 12282405043)) (node (lf 53331750395977) (lf 9371927890719907987540) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114800375) (lf 8560172037099036901396) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 1204359) (lf 3260687) (lf 882806692772347936) (lf 1204359)) (node (lf 53328528777233) (lf 1035951068658057312) (lf 53328528777233) (lf 53328528777233)) (node (lf 846779546229620890) (lf 9150449851752004452406) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1558295504352788506) (lf 8559982879317617229832) (lf 1558295504352788506) (lf 1558295504352788506))) (node (node (lf 95118293049477) (lf 3350935) (lf 936856486981271620) (lf 95118293049477)) (node (lf 88859811120685952352403462) (lf 1144000075715379228) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 141300197695665) (lf 9371900854828492554298) (lf 141300197695665) (lf 141300197695665)) (node (lf 15101321377) (lf 8560289124092278980616) (lf 15101321377) (lf 15101321377))) (node (node (lf 12013756563) (lf 3244399) (lf 12013756563) (lf 12013756563)) (node (lf 792728653582860428) (lf 8043645201829859950636) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12101532526851584983048) (lf 981902372551442504) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 69826572574823) (lf 8560199054298754662412) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 120407194837147) (lf 98963563118603) (lf 120407194837147) (lf 120407194837147)) (node (lf 99517816152213) (lf 9371783757939645825076) (lf 99517816152213) (lf 99517816152213)) (node (lf 5839167571) (lf 9150593984532266614870) (lf 5839167571) (lf 5839167571)) (node (lf 16712130793) (lf 7674566193072293806102) (lf 16712130793) (lf 16712130793)))) (node (node (node (lf 2483134469) (lf 3277083) (lf 7010555471708161441828) (lf 2483134469)) (node (lf 106113677893777) (lf 774704905331245084) (lf 106113677893777) (lf 106113677893777)) (node (lf 35738356244511) (lf 8265096208204882935862) (lf 35738356244511) (lf 35738356244511)) (node (lf 14832853149) (lf 7674584199774221926408) (lf 14832853149) (lf 14832853149))) (node (node (lf 1187975) (lf 3424585) (lf 7674737351848366751806) (lf 1187975)) (node (lf 12416508041) (lf 8043744272225569259548) (lf 12416508041) (lf 12416508041)) (node (lf 13624713411) (lf 105560633049152) (lf 13624713411) (lf 13624713411)) (node (lf 15570862244) (lf 8781316788803793485836) (lf 15570862244) (lf 15570862244))) (node (node (lf 99516339626131) (lf 3506553) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879702695) (lf 1008900880974053420) (lf 11879702695) (lf 11879702695)) (node (lf 5167996941) (lf 981901273039798348) (lf 5167996941) (lf 5167996941)) (node (lf 7584211025) (lf 6125039689778361270292) (lf 7584211025) (lf 7584211025))) (node (node (lf 15944730714125) (lf 954865381221548043) (lf 15944730714125) (lf 15944730714125)) (node (lf 101717107859607) (lf 1144013269854912564) (lf 101717107859607) (lf 101717107859607)) (node (lf 1744981) (lf 9372063002007264231514) (lf 1744981) (lf 1744981)) (node (lf 141304358953151) (lf 999900282413105174) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 188423) (lf 3211559) (lf 936849888703545382) (lf 188423)) (node (lf 12013838499) (lf 819740899189112860) (lf 12013838499) (lf 12013838499)) (node (lf 106115691372703) (lf 9150593966940080570422) (lf 106115691372703) (lf 106115691372703)) (node (lf 105785658228184424395685918) (lf 7305703361494888349704) (lf 105785658228184424395685918) (lf 105785658228184424395685918))) (node (node (lf 5435957261) (lf 3375445) (lf 5435957261) (lf 5435957261)) (node (lf 1044936280432230536) (lf 1144000075715706908) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 1630279) (lf 9371900858127027437632) (lf 1630279) (lf 1630279)) (node (lf 135805324288167) (lf 7453205258689818394636) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 10256777031044682629126) (lf 774704900767711243) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 91882494649641645491191824) (lf 9371909854331165917228) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 7449862223) (lf 123152819290188) (lf 7449862223) (lf 7449862223)) (node (lf 1666396739890462770) (lf 7305676346494193844244) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 121506572181645) (lf 116557292929096) (lf 121506572181645) (lf 121506572181645)) (node (lf 12416639157) (lf 963869283820683316) (lf 12416639157) (lf 12416639157)) (node (lf 12618104422856248672278) (lf 6493884492663606050824) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17249018081) (lf 7305631313796454940698) (lf 17249018081) (lf 17249018081))))) (node (node (node (node (lf 548871) (lf 3227913) (lf 7305658338692754096160) (lf 548871)) (node (lf 12819112095) (lf 1008922873824018516) (lf 12819112095) (lf 12819112095)) (node (lf 1414164371814563866) (lf 8264979114614571089974) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1843415) (lf 6493929528659879837704) (lf 1843415) (lf 1843415))) (node (node (lf 1155211) (lf 3359031) (lf 7305766433879904206896) (lf 1155211)) (node (lf 1482917) (lf 7896071240443822080028) (lf 1482917) (lf 1482917)) (node (lf 175926222913568) (lf 963872580610654266) (lf 175926222913568) (lf 175926222913568)) (node (lf 9371950412022486253726) (lf 7674728314962298044424) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 1812111379) (lf 3342687) (lf 1812111379) (lf 1812111379)) (node (lf 26941055082509) (lf 9371765739143089799212) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535120453701) (lf 117653516157000) (lf 44535120453701) (lf 44535120453701)) (node (lf 16712016103) (lf 882806691430170636) (lf 16712016103) (lf 16712016103))) (node (node (lf 1220745) (lf 94565516541963) (lf 1220745) (lf 1220745)) (node (lf 12550856883) (lf 819754095744565300) (lf 12550856883) (lf 12550856883)) (node (lf 53331750363153) (lf 9371954912317672259668) (lf 53331750363153) (lf 53331750363153)) (node (lf 17114783975) (lf 7674755343157132083220) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1335435) (lf 3195157) (lf 1044936279357980704) (lf 1335435)) (node (lf 10625756950164884652048) (lf 1144037459715145824) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 12685107373) (lf 100063074910262) (lf 12685107373) (lf 12685107373)) (node (lf 121510733373595) (lf 7010483398720960593928) (lf 121510733373595) (lf 121510733373595))) (node (node (lf 774704907479523466) (lf 3506497) (lf 999907981276201030) (lf 774704907479523466)) (node (lf 12282355879) (lf 1008892084881031196) (lf 12282355879) (lf 12282355879)) (node (lf 9445602264933595545776) (lf 981886980865081402) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15101304993) (lf 6051198665889813790732) (lf 15101304993) (lf 15101304993))) (node (node (lf 29139004465171) (lf 3457393) (lf 29139004465171) (lf 29139004465171)) (node (lf 1433647) (lf 9150449846254446313516) (lf 1433647) (lf 1433647)) (node (lf 12175202411205714526218) (lf 1008926169741606984) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 13503521126143398363182) (lf 8781695091172493295628) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 102815008776339) (lf 100060658843659) (lf 102815008776339) (lf 102815008776339)) (node (lf 828761849185206420) (lf 7896071253637961613364) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 5839151123) (lf 1117010363386036310) (lf 5839151123) (lf 5839151123)) (node (lf 2105565) (lf 828753600967917590) (lf 2105565) (lf 2105565)))) (node (node (node (lf 9463472261) (lf 3440925) (lf 999900283352629284) (lf 9463472261)) (node (lf 15100813457) (lf 7084360458003596869660) (lf 15100813457) (lf 15100813457)) (node (lf 69823350956079) (lf 9371900852629469298742) (lf 69823350956079) (lf 69823350956079)) (node (lf 1008927827197329564) (lf 7231871349203642138632) (lf 1008927827197329564) (lf 1008927827197329564))) (node (node (lf 1695883) (lf 3195211) (lf 8781695118660283990078) (lf 1695883)) (node (lf 11879620745) (lf 9371909845535072895004) (lf 11879620745) (lf 11879620745)) (node (lf 14161633475) (lf 963875879145537600) (lf 14161633475) (lf 14161633475)) (node (lf 61029942616135) (lf 7305586270103599759372) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 12147990677) (lf 3416479) (lf 12147990677) (lf 12147990677)) (node (lf 12819226795) (lf 1144008871808434220) (lf 12819226795) (lf 12819226795)) (node (lf 5167947789) (lf 1117009263874179148) (lf 5167947789) (lf 5167947789)) (node (lf 62129856716849) (lf 7453205263087864905748) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1279038238836817932) (lf 1144016568389681163) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 100617327796375) (lf 1008905279020564532) (lf 100617327796375) (lf 100617327796375)) (node (lf 1531270608053633044) (lf 1117015860944175200) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 140204310388959) (lf 8191210135125922136086) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 1237127) (lf 3326247) (lf 7674728331454972461094) (lf 1237127)) (node (lf 801734203301724323) (lf 8486322014807327686684) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 105015911309471) (lf 1116992771199991862) (lf 105015911309471) (lf 105015911309471)) (node (lf 140202833862875) (lf 8560081958509419560968) (lf 140202833862875) (lf 140202833862875))) (node (node (lf 3288604689) (lf 3490133) (lf 3288604689) (lf 3288604689)) (node (lf 10994466657705893576714) (lf 810742496027377708) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 56630151028807) (lf 9150548936441364922432) (lf 56630151028807) (lf 56630151028807)) (node (lf 131407143297191) (lf 7674584201973245181964) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10671546515) (lf 85770967285788) (lf 10671546515) (lf 10671546515)) (node (lf 12953460911) (lf 9150566939844758159404) (lf 12953460911) (lf 12953460911)) (node (lf 16040730831) (lf 1117019159478976588) (lf 16040730831) (lf 16040730831)) (node (lf 16510501042) (lf 7305703368091958116372) (lf 16510501042) (lf 16510501042))) (node (node (lf 8117414157133615939724) (lf 126452897726536) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1515703) (lf 981883682330198068) (lf 1515703) (lf 1515703)) (node (lf 14430134423) (lf 7674476113383164837896) (lf 14430134423) (lf 14430134423)) (node (lf 3162371) (lf 828759098794573850) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 286739) (lf 3178765) (lf 7305676353091263610912) (lf 286739)) (node (lf 14966579355) (lf 1035945571099918422) (lf 14966579355) (lf 14966579355)) (node (lf 103916399583387) (lf 864791188845625398) (lf 103916399583387) (lf 103916399583387)) (node (lf 2040021) (lf 7674521149379438624776) (lf 2040021) (lf 2040021))) (node (node (lf 1155085) (lf 3391803) (lf 891817192172601406) (lf 1155085)) (node (lf 12148056197) (lf 9371810766343270563868) (lf 12148056197) (lf 12148056197)) (node (lf 106115691389089) (lf 102262098198586) (lf 106115691389089) (lf 106115691389089)) (node (lf 193520556818464) (lf 7674737322161552801800) (lf 193520556818464) (lf 193520556818464))) (node (node (lf 5570224147) (lf 3490145) (lf 5570224147) (lf 5570224147)) (node (lf 97318390292621) (lf 7896044227642150830124) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535120453641) (lf 7516815432) (lf 44535120453641) (lf 44535120453641)) (node (lf 1949866) (lf 999900281742016524) (lf 1949866) (lf 1949866))) (node (node (lf 1515657) (lf 98965106786356) (lf 1515657) (lf 1515657)) (node (lf 12550824083) (lf 837768491838160948) (lf 12550824083) (lf 12550824083)) (node (lf 101553901350691461298454544) (lf 9372062998708729348180) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16577781943) (lf 8560289130689348747284) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1597603) (lf 3211543) (lf 7305793446681575456800) (lf 1597603)) (node (lf 106113677910173) (lf 136347495825419) (lf 106113677910173) (lf 106113677910173)) (node (lf 12953559197) (lf 981884780365316150) (lf 12953559197) (lf 12953559197)) (node (lf 120410684874907) (lf 7674566185375712411656) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 647185) (lf 3227973) (lf 999910180299456586) (lf 647185)) (node (lf 8486322024707295297670) (lf 1144000075715411996) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 9445602263833815416992) (lf 9371954898024021098554) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 17248821409) (lf 828743704692031500) (lf 17248821409) (lf 17248821409))) (node (node (lf 46732801187861) (lf 3424627) (lf 46732801187861) (lf 46732801187861)) (node (lf 7449485359) (lf 1008900880974020652) (lf 7449485359) (lf 7449485359)) (node (lf 14698537163) (lf 123152819290184) (lf 14698537163) (lf 14698537163)) (node (lf 17114718439) (lf 7674521155976508391444) (lf 17114718439) (lf 17114718439))) (node (node (lf 6862900449933387776138) (lf 963870381587218443) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 34638307581975) (lf 864790092018352180) (lf 34638307581975) (lf 34638307581975)) (node (lf 14295916739) (lf 1008926170815397978) (lf 14295916739) (lf 14295916739)) (node (lf 2089087) (lf 828759098526138390) (lf 2089087) (lf 2089087)))) (node (node (node (lf 10000375941) (lf 3211553) (lf 8560226089090658467876) (lf 10000375941)) (node (lf 1335331) (lf 8043591149838238384156) (lf 1335331) (lf 1335331)) (node (lf 96111964126363120197550110) (lf 963870383332311094) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 53332690001999) (lf 6494019600652427411464) (lf 53332690001999) (lf 53332690001999))) (node (node (lf 1433759) (lf 3391821) (lf 8191291225207982391364) (lf 1433759)) (node (lf 15637717129) (lf 9150566931048665137180) (lf 15637717129) (lf 15637717129)) (node (lf 46734143692867) (lf 105560633081920) (lf 46734143692867) (lf 46734143692867)) (node (lf 56631493189671) (lf 828747003226963980) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 14295670933) (lf 3441023) (lf 14295670933) (lf 14295670933)) (node (lf 16040583343) (lf 954857686519414828) (lf 16040583343) (lf 16040583343)) (node (lf 5436465223) (lf 1035945568885194828) (lf 5436465223) (lf 5436465223)) (node (lf 62129454063665) (lf 828752501322055700) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 103914654638235) (lf 954868679756480519) (lf 103914654638235) (lf 103914654638235)) (node (lf 135801968320663) (lf 1144013269854945332) (lf 135801968320663) (lf 135801968320663)) (node (lf 14832804037) (lf 1144040757645934694) (lf 14832804037) (lf 14832804037)) (node (lf 1153061708850118878) (lf 8191246163922941165590) (lf 1153061708850118878) (lf 1153061708850118878)))) (node (node (node (lf 1188959098322862084) (lf 3260715) (lf 828759099868315690) (lf 1188959098322862084)) (node (lf 1315075282931302404) (lf 7084387479601361141788) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 140200551833759) (lf 864793388137316410) (lf 140200551833759) (lf 140200551833759)) (node (lf 122610245099727) (lf 936849886690279432) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 10805715085) (lf 3424599) (lf 10805715085) (lf 10805715085)) (node (lf 11611234467) (lf 810742498443296812) (lf 11611234467) (lf 11611234467)) (node (lf 98531217821732469624815622) (lf 981890279399964736) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1071984270166769830) (lf 7453232280287582666764) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 14429708439) (lf 981870486713761799) (lf 14429708439) (lf 14429708439)) (node (lf 12953460881) (lf 9150593961442522431532) (lf 12953460881) (lf 12953460881)) (node (lf 14966972615) (lf 1144050653250650188) (lf 14966972615) (lf 14966972615)) (node (lf 8121147479) (lf 891813891221798932) (lf 8121147479) (lf 8121147479))) (node (node (lf 2214846491) (lf 136348502523976) (lf 2214846491) (lf 2214846491)) (node (lf 12953526453) (lf 9150593965840568942644) (lf 12953526453) (lf 12953526453)) (node (lf 16577650887) (lf 6051198663690790535176) (lf 16577650887) (lf 16577650887)) (node (lf 3252619) (lf 999900282681540634) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1106053) (lf 3326221) (lf 7453277327278972731424) (lf 1106053)) (node (lf 8191210140627843104918) (lf 1144031961552699403) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 102816351084699) (lf 8043645207327418089526) (lf 102816351084699) (lf 102816351084699)) (node (lf 52232909840411) (lf 7231817306008113594376) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 81000834017446539126980612) (lf 3162431) (lf 1044939579503476798) (lf 81000834017446539126980612)) (node (lf 10846928735012479320070) (lf 1008892084880998428) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 141300197744801) (lf 8265096210403906191418) (lf 141300197744801) (lf 141300197744801)) (node (lf 123710025212113) (lf 8560199052099731406856) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 14161191059) (lf 3457383) (lf 14161191059) (lf 14161191059)) (node (lf 97318390243469) (lf 9150422824656682041388) (lf 97318390243469) (lf 97318390243469)) (node (lf 57729259970569) (lf 1008922871206674504) (lf 57729259970569) (lf 57729259970569)) (node (lf 925773) (lf 7453376395475658784780) (lf 925773) (lf 925773))) (node (node (lf 85231410240267290920763402) (lf 963869282075574283) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 169328347856932) (lf 8264979113515059462196) (lf 169328347856932) (lf 169328347856932)) (node (lf 123159329751184) (lf 9150566962934502342742) (lf 123159329751184) (lf 123159329751184)) (node (lf 206716307161192) (lf 8191048005539336503318) (lf 206716307161192) (lf 206716307161192)))) (node (node (node (lf 1409359877) (lf 3326231) (lf 8560226086891635212320) (lf 1409359877)) (node (lf 123708011454623) (lf 774704902915325980) (lf 123708011454623) (lf 123708011454623)) (node (lf 7084401006900703232156) (lf 1116992771199696950) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 990912328639266970) (lf 6493992579054663139336) (lf 990912328639266970) (lf 990912328639266970))) (node (node (lf 647199) (lf 3260743) (lf 1071971072872398928) (lf 647199)) (node (lf 15637733541) (lf 8486457122796149047324) (lf 15637733541) (lf 15637733541)) (node (lf 5033746499) (lf 1144016568390123578) (lf 5033746499) (lf 5033746499)) (node (lf 6913024035) (lf 7453151215494289850380) (lf 6913024035) (lf 6913024035))) (node (node (lf 10182981059645083369476) (lf 3408249) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 4228243495) (lf 1144008871808401452) (lf 4228243495) (lf 4228243495)) (node (lf 5436448843) (lf 1144040757645852744) (lf 5436448843) (lf 5436448843)) (node (lf 17114718383) (lf 7010456383720266088468) (lf 17114718383) (lf 17114718383))) (node (node (lf 8043618172539877081226) (lf 1144014369366392843) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105015777091763) (lf 963869282075738164) (lf 105015777091763) (lf 105015777091763)) (node (lf 14430134419) (lf 9150621008329054142554) (lf 14430134419) (lf 14430134419)) (node (lf 1720444884563509310) (lf 882806692101259286) (lf 1720444884563509310) (lf 1720444884563509310)))) (node (node (node (lf 13221666949) (lf 3195173) (lf 855785095410728998) (lf 13221666949)) (node (lf 2886000675) (lf 9150395794262824747036) (lf 2886000675) (lf 2886000675)) (node (lf 106115691405495) (lf 9150566945342316298294) (lf 106115691405495) (lf 106115691405495)) (node (lf 52232909938767) (lf 7674611221371986198536) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 1187857) (lf 3244369) (lf 8560289158177139441734) (lf 1187857)) (node (lf 15637880969) (lf 9371954881531346681884) (lf 15637880969) (lf 15637880969)) (node (lf 11953868501719538221060) (lf 8265096213702441074752) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 135805726957799) (lf 6125039685380314759180) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 7822230220957683957892) (lf 105562176487435) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 35737416605713) (lf 8265105209906579554348) (lf 35737416605713) (lf 35737416605713)) (node (lf 6375989323) (lf 1008926169741606988) (lf 6375989323) (lf 6375989323)) (node (lf 974899) (lf 7231871355800711905300) (lf 974899) (lf 974899))) (node (node (lf 103914386186381) (lf 105560632983563) (lf 103914386186381) (lf 103914386186381)) (node (lf 9076626847213796245654) (lf 9150539922645040398388) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 47834326425623) (lf 5682227753418909384712) (lf 47834326425623) (lf 47834326425623)) (node (lf 1148553160883421374) (lf 6125039693076896153626) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 1188989885118226438) (lf 3244337) (lf 7674737340853250474026) (lf 1188989885118226438)) (node (lf 12148056227) (lf 7896044218846057807900) (lf 12148056227) (lf 12148056227)) (node (lf 9371810785588751483038) (lf 8486367067296275890234) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 140202699612319) (lf 7231979435594699227144) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 11879456905) (lf 3440987) (lf 11879456905) (lf 11879456905)) (node (lf 12550758563) (lf 819749695013699628) (lf 12550758563) (lf 12550758563)) (node (lf 127007486173379) (lf 9371954901322555981888) (lf 127007486173379) (lf 127007486173379)) (node (lf 66528037642343) (lf 828755799320117260) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 10805764245) (lf 1116978478555529244) (lf 10805764245) (lf 10805764245)) (node (lf 3959857203) (lf 1144008871808729132) (lf 3959857203) (lf 3959857203)) (node (lf 53331750412365) (lf 8265123246295321624660) (lf 53331750412365) (lf 53331750412365)) (node (lf 8523800631) (lf 7305766418486741418004) (lf 8523800631) (lf 8523800631))) (node (node (lf 2080595991) (lf 123154362794060) (lf 2080595991) (lf 2080595991)) (node (lf 16711688377) (lf 1116991671688364084) (lf 16711688377) (lf 16711688377)) (node (lf 118211661586583) (lf 7010429355525432049672) (lf 118211661586583) (lf 118211661586583)) (node (lf 3350935) (lf 7674737332057157451802) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 286725) (lf 3383707) (lf 7674584212968361459744) (lf 286725)) (node (lf 6375858207) (lf 136347495530507) (lf 6375858207) (lf 6375858207)) (node (lf 34638576050203) (lf 7822257256844736544822) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101255893) (lf 8559955857719852957704) (lf 15101255893) (lf 15101255893))) (node (node (lf 221195) (lf 3424565) (lf 999900284157935664) (lf 221195)) (node (lf 11611185285) (lf 864776895194464284) (lf 11611185285) (lf 11611185285)) (node (lf 175926223028272) (lf 1116994970222919738) (lf 175926223028272) (lf 175926223028272)) (node (lf 9371954918371161194654) (lf 8560145008904202862600) (lf 9371954918371161194654) (lf 9371954918371161194654))) (node (node (lf 7674638256168252833928) (lf 3244383) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3288703019) (lf 8486322023603420708908) (lf 3288703019) (lf 3288703019)) (node (lf 1035945575395639430) (lf 1144019866925006912) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13282196226605860044872) (lf 7305703363693911605260) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 1237129) (lf 954857684640038923) (lf 1237129) (lf 1237129)) (node (lf 12550840499) (lf 8043600170231632674868) (lf 12550840499) (lf 12550840499)) (node (lf 62127843418185) (lf 8486511196778003169364) (lf 62127843418185) (lf 62127843418185)) (node (lf 16712130791) (lf 7674737328758622568468) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1335431) (lf 3293455) (lf 891813892027105312) (lf 1335431)) (node (lf 53330676293661) (lf 123154362925152) (lf 53330676293661) (lf 53330676293661)) (node (lf 855786745484361882) (lf 100060658991158) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 122610379350219) (lf 6051252706886319079432) (lf 122610379350219) (lf 122610379350219))) (node (node (lf 6346382602072256233604) (lf 3375425) (lf 999906881764573252) (lf 6346382602072256233604)) (node (lf 11745419427) (lf 954848888547278876) (lf 11745419427) (lf 11745419427)) (node (lf 141300197695649) (lf 8043744288718243676218) (lf 141300197695649) (lf 141300197695649)) (node (lf 141302345490641) (lf 5534689831825006821388) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 14161240211) (lf 3285391) (lf 14161240211) (lf 14161240211)) (node (lf 846773498580123788) (lf 8265006130714777223212) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 12101532530700077006856) (lf 1008923970718318664) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 62129856897071) (lf 8191291194421656813580) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 102814874558611) (lf 1144013269854748683) (lf 102814874558611) (lf 102814874558611)) (node (lf 103915996881045) (lf 864790089333997620) (lf 103915996881045) (lf 103915996881045)) (node (lf 6107603027) (lf 9371954913417183887446) (lf 6107603027) (lf 6107603027)) (node (lf 17249018089) (lf 6272631657866327261206) (lf 17249018089) (lf 17249018089)))) (node (node (node (lf 4630618117) (lf 3326235) (lf 7674638258362913259556) (lf 4630618117)) (node (lf 123705863938193) (lf 9150359765465805717532) (lf 123705863938193) (lf 123705863938193)) (node (lf 69823350956091) (lf 8486457137089800208438) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101305045) (lf 6494001586253917896712) (lf 15101305045) (lf 15101305045))) (node (node (lf 1302673) (lf 3457353) (lf 8191246185913173721150) (lf 1302673)) (node (lf 15637880999) (lf 8265105201110486532124) (lf 15637880999) (lf 15637880999)) (node (lf 14161584323) (lf 1116998268757803072) (lf 14161584323) (lf 14161584323)) (node (lf 1605796) (lf 6051207673089068548108) (lf 1605796) (lf 1605796))) (node (node (lf 117108525670547) (lf 3539321) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819243183) (lf 1035922479140929580) (lf 12819243183) (lf 12819243183)) (node (lf 5436448837) (lf 1008922871206674508) (lf 5436448837) (lf 5436448837)) (node (lf 7584210993) (lf 828750302298767380) (lf 7584210993) (lf 7584210993))) (node (node (lf 18143888187405) (lf 1035930177937129530) (lf 18143888187405) (lf 18143888187405)) (node (lf 135802102669479) (lf 954862082686812212) (lf 135802102669479) (lf 135802102669479)) (node (lf 186922681647172) (lf 1035951067114553440) (lf 186922681647172) (lf 186922681647172)) (node (lf 141304358887647) (lf 1044936278686892054) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 319495) (lf 3227943) (lf 999900283486847014) (lf 319495)) (node (lf 11476983971) (lf 7822239228152575868956) (lf 11476983971) (lf 11476983971)) (node (lf 140200686117047) (lf 9371954895824997842998) (lf 140200686117047) (lf 140200686117047)) (node (lf 105785658223678075989245982) (lf 7453277314084833198088) (lf 105785658223678075989245982) (lf 105785658223678075989245982))) (node (node (lf 2214731785) (lf 3391829) (lf 2214731785) (lf 2214731785)) (node (lf 1044936280432214152) (lf 9372062967922403770396) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 47833655337027) (lf 8043744292016778559552) (lf 47833655337027) (lf 47833655337027)) (node (lf 128108608413863) (lf 7674566187574735667212) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 10256777044238822162438) (lf 810733698323546123) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 11216124835161333678096) (lf 8265123224305089069100) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14027448523) (lf 1117015860944044108) (lf 14027448523) (lf 14027448523)) (node (lf 2023635) (lf 7674611227969055965204) (lf 2023635) (lf 2023635))) (node (node (lf 6936696433977169445004) (lf 116553870278667) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12953526455) (lf 9371909858729212428340) (lf 12953526455) (lf 12953526455)) (node (lf 12618104419007622332438) (lf 7231754255613330292744) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 17249018049) (lf 828752501724708890) (lf 17249018049) (lf 17249018049))))) (node (node (node (node (lf 155659) (lf 3260681) (lf 7674593220167616217120) (lf 155659)) (node (lf 14966595743) (lf 1008922871206674443) (lf 14966595743) (lf 14966595743)) (node (lf 1414162721943142426) (lf 8486340043499488362550) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 2040023) (lf 828744803935240200) (lf 2040023) (lf 2040023))) (node (node (lf 1269899) (lf 3424567) (lf 7674728336952530599984) (lf 1269899)) (node (lf 1351813) (lf 8043645193033766928412) (lf 1351813) (lf 1351813)) (node (lf 106115691421881) (lf 981886979388571706) (lf 106115691421881) (lf 106115691421881)) (node (lf 1843297) (lf 8191237149027105013768) (lf 1843297) (lf 1843297))) (node (node (lf 3422724115) (lf 3375457) (lf 3422724115) (lf 3422724115)) (node (lf 3020201997) (lf 837764093523214380) (lf 3020201997) (lf 3020201997)) (node (lf 57729259987013) (lf 119852807848008) (lf 57729259987013) (lf 57729259987013)) (node (lf 2040041) (lf 891813890684928012) (lf 2040041) (lf 2040041))) (node (node (lf 1515669) (lf 1116987274648551468) (lf 1515669) (lf 1515669)) (node (lf 12282388643) (lf 9150404814656219037748) (lf 12282388643) (lf 12282388643)) (node (lf 101553310987325458780586000) (lf 1035944470044786772) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17114783959) (lf 8191291198819703324692) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1597579) (lf 3227925) (lf 7305766425083811184672) (lf 1597579)) (node (lf 87046201075363972919820304) (lf 126451354222603) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 12685107357) (lf 1144014369366540342) (lf 12685107357) (lf 12685107357)) (node (lf 122610245066955) (lf 7231844327605877866504) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 774704907278172292) (lf 3522881) (lf 1044943977549987910) (lf 774704907278172292)) (node (lf 15503581351) (lf 1035913683047907356) (lf 15503581351) (lf 15503581351)) (node (lf 9445602264933595545760) (lf 9150566947541339553850) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 123709890896033) (lf 6124985642184786214924) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 46732801122323) (lf 3482023) (lf 46732801122323) (lf 46732801122323)) (node (lf 3288719403) (lf 94563100852268) (lf 3288719403) (lf 3288719403)) (node (lf 12175256455500821782538) (lf 119854284357704) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 13503584177088541343790) (lf 828744804740546580) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 120407194820755) (lf 954863185621057590) (lf 120407194820755) (lf 120407194820755)) (node (lf 846777897163456660) (lf 8043645206227906461748) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 6107586627) (lf 1144031961552912470) (lf 6107586627) (lf 6107586627)) (node (lf 2105533) (lf 7305658333195195957270) (lf 2105533) (lf 2105533)))) (node (node (node (lf 10000343173) (lf 3490077) (lf 1044936279626416164) (lf 10000343173)) (node (lf 15101075617) (lf 810733699665920028) (lf 15101075617) (lf 15101075617)) (node (lf 69823350956063) (lf 8043744286519220420662) (lf 69823350956063) (lf 69823350956063)) (node (lf 1826911) (lf 7305658325498614562824) (lf 1826911) (lf 1826911))) (node (node (lf 1302663) (lf 3244363) (lf 8560181070686570725444) (lf 1302663)) (node (lf 15637815461) (lf 8265123215508996046876) (lf 15637815461) (lf 15637815461)) (node (lf 945866985711370435) (lf 981890277923455040) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 61029942616103) (lf 7674521151578461880332) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 14295474325) (lf 3359103) (lf 14295474325) (lf 14295474325)) (node (lf 16040452267) (lf 7896161321232462676012) (lf 16040452267) (lf 16040452267)) (node (lf 12248998395249496195084) (lf 1144030862041055308) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 7584161873) (lf 7674566191972782178324) (lf 7584161873) (lf 7584161873))) (node (node (lf 1279039888305586188) (lf 105562176553024) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 105015642742935) (lf 1035926877187440692) (lf 105015642742935) (lf 105015642742935)) (node (lf 186922681532436) (lf 1144037459111051360) (lf 186922681532436) (lf 186922681532436)) (node (lf 140204310388927) (lf 7305793441184017317910) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 1368199) (lf 3162411) (lf 7674737338654227218470) (lf 1368199)) (node (lf 1351717) (lf 819740901605031964) (lf 1351717) (lf 1351717)) (node (lf 140200551866551) (lf 1144014369366868022) (lf 140200551866551) (lf 140200551866551)) (node (lf 123710025195679) (lf 855785093397463048) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 5436088337) (lf 3539285) (lf 5436088337) (lf 5436088337)) (node (lf 10994520702000933650442) (lf 7822230229749414133804) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 56630687899719) (lf 9371909865326282195008) (lf 56630687899719) (lf 56630687899719)) (node (lf 135805189808295) (lf 6272640659568023879692) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 12282159251) (lf 85767007469579) (lf 12282159251) (lf 12282159251)) (node (lf 12953460909) (lf 9371927868729675431980) (lf 12953460909) (lf 12953460909)) (node (lf 13893198023) (lf 1144040757645852748) (lf 13893198023) (lf 13893198023)) (node (lf 2023543) (lf 7674638249566820237332) (lf 2023543) (lf 2023543))) (node (node (lf 8117414155484147122316) (lf 7516782599) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 16711622839) (lf 9150566944242804670516) (lf 16711622839) (lf 16711622839)) (node (lf 14967038151) (lf 5534689829625983565832) (lf 14967038151) (lf 14967038151)) (node (lf 3187075) (lf 855785094605422618) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 548883) (lf 3195149) (lf 828759099197227040) (lf 548883)) (node (lf 12819095703) (lf 117656804786262) (lf 12819095703) (lf 12819095703)) (node (lf 105015911276715) (lf 864791189114060854) (lf 105015911276715) (lf 105015911276715)) (node (lf 2040033) (lf 8559964864919107715080) (lf 2040033) (lf 2040033))) (node (node (lf 42334217805837) (lf 3440955) (lf 909831590682116158) (lf 42334217805837)) (node (lf 1368103) (lf 85767007830044) (lf 1368103) (lf 1368103)) (node (lf 141300197744825) (lf 1116994970222952506) (lf 141300197744825) (lf 141300197744825)) (node (lf 1585320401457250336) (lf 8191246156226359771144) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 10134659219) (lf 3514795) (lf 10134659219) (lf 10134659219)) (node (lf 103915460059301) (lf 8043618180232095678508) (lf 103915460059301) (lf 103915460059301)) (node (lf 57729259986953) (lf 136347495530568) (lf 57729259986953) (lf 57729259986953)) (node (lf 15973564586) (lf 1044936278015803404) (lf 15973564586) (lf 15973564586))) (node (node (lf 828750302433935496) (lf 98965375221812) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 6863008549520194945170) (lf 7822257255745224917044) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 15034097870) (lf 8265123247394833252438) (lf 15034097870) (lf 15034097870)) (node (lf 16577650871) (lf 828747003898052630) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 7158066364012550996100) (lf 3227927) (lf 7674728328156437577760) (lf 7158066364012550996100)) (node (lf 123705863954589) (lf 136348770959472) (lf 123705863954589) (lf 123705863954589)) (node (lf 12685058221) (lf 1008906378532192310) (lf 12685058221) (lf 12685058221)) (node (lf 999920078253867210) (lf 8191075019440519381000) (lf 999920078253867210) (lf 999920078253867210))) (node (node (lf 253963) (lf 3162439) (lf 1044946176573243466) (lf 253963)) (node (lf 11879637157) (lf 7896161312436369653788) (lf 11879637157) (lf 11879637157)) (node (lf 1597507) (lf 1035930176393625658) (lf 1597507) (lf 1597507)) (node (lf 141302345375905) (lf 7010429357724455305228) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 46732801122309) (lf 3506547) (lf 46732801122309) (lf 46732801122309)) (node (lf 3154468903) (lf 1035922479140896812) (lf 3154468903) (lf 3154468903)) (node (lf 14698504387) (lf 1117015860944044104) (lf 14698504387) (lf 14698504387)) (node (lf 16040911055) (lf 6051225691885624573972) (lf 16040911055) (lf 16040911055))) (node (node (lf 8043492070650799079562) (lf 1008906381149601846) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 65424633159703) (lf 9150449850652492824628) (lf 65424633159703) (lf 65424633159703)) (node (lf 14295916691) (lf 9150593986731289870426) (lf 14295916691) (lf 14295916691)) (node (lf 69826438225983) (lf 7305703369191469744150) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 11074117765) (lf 3244321) (lf 828755801064947750) (lf 11074117765)) (node (lf 2617548835) (lf 8264952078723155656732) (lf 2617548835) (lf 2617548835)) (node (lf 96114251527134608856825886) (lf 9371909859828724056118) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 69825498701911) (lf 7231889363602151653384) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 1695903) (lf 3457357) (lf 8560226106682844512324) (lf 1695903)) (node (lf 12416589961) (lf 9371927859933582409756) (lf 12416589961) (lf 12416589961)) (node (lf 46734412161093) (lf 1116998268757835840) (lf 46734412161093) (lf 46734412161093)) (node (lf 61029808136231) (lf 7010456379322219577356) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 99516339626117) (lf 3506559) (lf 99516339626117) (lf 99516339626117)) (node (lf 1450033) (lf 9150539918246993887276) (lf 1450033) (lf 1450033)) (node (lf 6376005711) (lf 117655261069388) (lf 6376005711) (lf 6376005711)) (node (lf 13577312605488242360368) (lf 7305649324896429572116) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 121506840682651) (lf 954868679756480523) (lf 121506840682651) (lf 121506840682651)) (node (lf 7010591510958326464662) (lf 8043735278220454035508) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14295802005) (lf 9372063008604333998182) (lf 14295802005) (lf 14295802005)) (node (lf 1153061708850118846) (lf 8560181045397803286550) (lf 1153061708850118846) (lf 1153061708850118846)))) (node (node (node (lf 9740205138888510980100) (lf 3309867) (lf 7305703380186586021930) (lf 9740205138888510980100)) (node (lf 1315079680977813508) (lf 837755297430192156) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 7084410014100092207262) (lf 7822284280641524072506) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 140202699612375) (lf 999900281473581064) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 11879456909) (lf 3490135) (lf 11879456909) (lf 11879456909)) (node (lf 12550774955) (lf 9150395803058917769260) (lf 12550774955) (lf 12550774955)) (node (lf 98531217821735768226848774) (lf 9150566950839874437184) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1108013067185733798) (lf 7674593209172499939340) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 14429905047) (lf 1035913685262712860) (lf 14429905047) (lf 14429905047)) (node (lf 864788446912544912) (lf 1035922479812231212) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16040714439) (lf 8043744303011894837332) (lf 16040714439) (lf 16040714439)) (node (lf 8121147447) (lf 936849887495585812) (lf 8121147447) (lf 8121147447))) (node (node (lf 2214846487) (lf 139647037456456) (lf 2214846487) (lf 2214846487)) (node (lf 1515701) (lf 9371954894725486215220) (lf 1515701) (lf 1515701)) (node (lf 14430036119) (lf 6124985639985762959368) (lf 14430036119) (lf 14430036119)) (node (lf 3260675) (lf 8191210137324945391642) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1204357) (lf 3162383) (lf 7674638256163890004000) (lf 1204357)) (node (lf 1318945) (lf 119856096477274) (lf 1318945) (lf 1318945)) (node (lf 855787295844221098) (lf 8265006136212335362102) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1558297154224275530) (lf 7305604282303086018568) (lf 1558297154224275530) (lf 1558297154224275530))) (node (node (lf 81000834017453136398098442) (lf 3244351) (lf 1071961177267748926) (lf 81000834017453136398098442)) (node (lf 10847144907794593103878) (lf 1035913683047874588) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 106115557171377) (lf 8486457139288823463994) (lf 106115557171377) (lf 106115557171377)) (node (lf 123710025212065) (lf 8191291192222633558024) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 10403111059) (lf 3228009) (lf 10403111059) (lf 10403111059)) (node (lf 103915728511117) (lf 864785691287486508) (lf 103915728511117) (lf 103915728511117)) (node (lf 57729796874249) (lf 116555749425224) (lf 57729796874249) (lf 57729796874249)) (node (lf 925741) (lf 7674737324360576057356) (lf 925741) (lf 925741))) (node (node (lf 85232590831888008332066826) (lf 981883680853491723) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 169328347856916) (lf 8486340042399976734772) (lf 169328347856916) (lf 169328347856916)) (node (lf 123159329751184) (lf 9371927891819419615318) (lf 123159329751184) (lf 123159329751184)) (node (lf 206716307161192) (lf 6493974572352735019030) (lf 206716307161192) (lf 206716307161192)))) (node (node (node (lf 2483101701) (lf 3162395) (lf 828753601907441700) (lf 2483101701)) (node (lf 10805813393) (lf 7895981168451274506268) (lf 10805813393) (lf 10805813393)) (node (lf 1564735) (lf 1144014369366573110) (lf 1564735) (lf 1564735)) (node (lf 999919527894007962) (lf 828752500516749320) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 647215) (lf 3293511) (lf 1044957171689521246) (lf 647215)) (node (lf 12416589991) (lf 954848890426392604) (lf 12416589991) (lf 12416589991)) (node (lf 5570617411) (lf 9372062984415078187066) (lf 5570617411) (lf 5570617411)) (node (lf 15637979301) (lf 7674512144379207122956) (lf 15637979301) (lf 15637979301))) (node (node (lf 10537312403) (lf 3424633) (lf 10537312403) (lf 10537312403)) (node (lf 7449468967) (lf 954857684640301100) (lf 7449468967) (lf 7449468967)) (node (lf 44535388921869) (lf 136347495825480) (lf 44535388921869) (lf 44535388921869)) (node (lf 140203773452463) (lf 7305604288900155785236) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1286173) (lf 864793392365174842) (lf 1286173) (lf 1286173)) (node (lf 101717107957927) (lf 981883680853655604) (lf 101717107957927) (lf 101717107957927)) (node (lf 14698569923) (lf 9371981937213971415130) (lf 14698569923) (lf 14698569923)) (node (lf 1720444884026638398) (lf 891813891356016662) (lf 1720444884026638398) (lf 1720444884026638398)))) (node (node (node (lf 13221798021) (lf 3227941) (lf 882806693175001126) (lf 13221798021)) (node (lf 6644097059) (lf 9371756723147742019612) (lf 6644097059) (lf 6644097059)) (node (lf 106115691405487) (lf 9371927874227233570870) (lf 106115691405487) (lf 106115691405487)) (node (lf 69825364451415) (lf 828759097586614280) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 1140957193) (lf 3260753) (lf 8191291228506517274698) (lf 1140957193)) (node (lf 828759099600830600) (lf 1035913683719208988) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 14295802051) (lf 8486457142587358347328) (lf 14295802051) (lf 14295802051)) (node (lf 131407277777095) (lf 828750301761896460) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1237015) (lf 9060319243) (lf 1237015) (lf 1237015)) (node (lf 62126769446957) (lf 8486466138791496826924) (lf 62126769446957) (lf 62126769446957)) (node (lf 7449731147) (lf 1035947767908483148) (lf 7449731147) (lf 7449731147)) (node (lf 811091) (lf 7305658332095684329492) (lf 811091) (lf 811091))) (node (node (lf 88521223348365) (lf 1144019866924613643) (lf 88521223348365) (lf 88521223348365)) (node (lf 9076653869361651826838) (lf 9371900851529957670964) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 52232641372183) (lf 5903588682303826657288) (lf 52232641372183) (lf 52232641372183)) (node (lf 17249067257) (lf 6493974574551758274586) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 1122437) (lf 3260721) (lf 8560226092389193351210) (lf 1122437)) (node (lf 1351843) (lf 8043618171436002656284) (lf 1351843) (lf 1351843)) (node (lf 9371810785588483047582) (lf 9150449853951027707962) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 140202699579599) (lf 7305766411889671651336) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 14026940553) (lf 3490139) (lf 14026940553) (lf 14026940553)) (node (lf 6862972516324592599178) (lf 819749695282135084) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 127008023044291) (lf 1035933474928508992) (lf 127008023044291) (lf 127008023044291)) (node (lf 62129454243913) (lf 7305676342096147333132) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 10134659209) (lf 810742494416699403) (lf 10134659209) (lf 10134659209)) (node (lf 3557187619) (lf 6863008549512073887796) (lf 3557187619) (lf 3557187619)) (node (lf 53331750412361) (lf 8486484175180238897236) (lf 53331750412361) (lf 53331750412361)) (node (lf 7986798679) (lf 7674701299961603538964) (lf 7986798679) (lf 7986798679))) (node (node (lf 4228112411) (lf 126450682920971) (lf 4228112411) (lf 4228112411)) (node (lf 16711688377) (lf 1144013269855240244) (lf 16711688377) (lf 16711688377)) (node (lf 135804653068487) (lf 7231790284410349322248) (lf 135804653068487) (lf 135804653068487)) (node (lf 3449251) (lf 8560226083593100328986) (lf 3449251) (lf 3449251)))))))
set_option maxRecDepth 524288 in
private def p43008 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fd603187f4a4eb207c06051c3a3860d9a939d1cb053d24ce4a689330ec949c6359859ea4d3018c93451e9a44621f203ed1e900f949be073926d80c601f2935c18f03d549a601f8074a4cf039c19891d6a4cb018c8f55263890a0d9a930c6910b29475e0319201121621ac14e8015000e475a900c063102220ec90051f3a3e60a8a450c9271141476606091d90461497e41b8842a3bf006c06091df0fe121de4858876a4bb03642cf48b5927222d2460c8a5118147be8f780c09043208406051e1880e03048f0819ca23703042ca911b103d496e01e806301ce070403b882d02714966922848ca4af4894115525580c6037c04c807724a7488c40c52518b56194431042eb81120baa927c447090d49364a98895929a2252925c06301ce07dc1158163249320dc42b4875924e21d2923c8e3114a207290ac08d01ee0c7490a5245927e22aa3fdc7fb11c51fe648587f8a38303048e080769007200c47652438ee21e7a8c5c95311f7253447d4893a316224a49fc941127d209e41380c0a48323dc48b895691cf2534473514d86fa0e7a437c86f229a0d8291fc3ed07b146562439195112548f68d4839ca4771dec32b87bca4730df41ce52378426120291ac88b1162251c87b5233911622c44a387a0a4630e04229840a929f25444a791ac905b20b44a5880aa45f224c4a8893b0f3d48b62b680daa45715e434447fd81e61ff290fc37d243d21c617680c123be21c2914c94910dd489e12e86d70549219e49c8866a44b215c911c9391019485e0339216a443019406091f502d5487e1ce917d081548764a88892a437035c2405219a3521e7a43dc87110f60d8a90bc03d00e946ae8d5879e902f252c40b51c5a38a0d8a90ac057014d484e4a58870a3e747cc4335211849212d2902c0672409483e0fa81c30182026c8f7c81f12922052431c0e3061a0d8a3fec08d009a029a3fdc0c10ffa20a23f7c86310d61fbc3fd8809117e47ba906c82301811fd6060881f10461fbc3fa8809117647be8f78078a41724e445d520990d6242c45f520791020d8a902c25d053d480e25e85df09f1480603a800502c50d961b280c0a3ff02641b091fd902e21ee4a5887aa3f7024c8fcc56701b547de8fa80c0a3e347c40604837927220da8fac83723e724e441151f1904a44fc0b14365904e0d94440c7fb110147be00484f29067252441951ed80ca00fc07391eb80ea47a606091c1a38220228f3c9271089474e8e98862a3cb07f40b151e39292218a420c94b108122de4a488b6a3c321048efc94b1041477624c847ca3b7214c11651d9a382214a0dcc08f037120e641c892710d1475e0b1807523ab20cc8e9c9491011474642a91cf929620b28e6c7fb10d5472e43580c10ff6209a0dec08f0379472612e829c837b047c0de51c786c2471606091c390f247064a4881e925b031c06484809003200449650ffa1fe1e72881c08f037911ee3b8910288f311ec06a8478a2c7035c23e48918b161c0c8b14805900a22428dfc39f22fb45f444951bd84d21db28ddc58b0d2546e647687a11007200c4a248078ee246b4403894ea36f102c3b18620a36b05dc1ee51b38ee61c043ce51b1833607228d7c8ed06fa200c444839ea35b1dc43de5175a2ea224a8d5c39f235324f4442c94d11091ffe49f87ff1156121a478c8f1100f201c49d87a0a34f16942e451a58efe13bc2f151a3843611f48d0c0d90d15467e4a7880711060e7a8cec763073d466e3b887a0a33344d401b5197844e1a528cac807114d464e47485c8a323245440188ad0911463e2d38620a31b1df43de518b900e229c244488d92a222321fcc3f907554626349918791ce25344885185844e12228c1c23f029e07aa8c0c5ab0c41221e44384890ffe22aa8bfc94f22fb2544441517b86f60e7a49ac9350ec923a64a088e8a2f3049c092876ca2ef239447cc95111f145d64a8893aa2e71ffc44783baa2e31d9447e8941126945be2f188e522db2544478516b909a45a64a08886a2cf10d43d95165869a0bfa8b1c79d22c31a4c2d0c93f1282244a2cbc597019616828afc7df0f5545763be844b0771456e2d285c6a2b3007c01984e2a2af09941318424862f098c18b82fea2ab118421046af89921aba8a9c3f322a310c41d4514f90c645364a48878a29710b421251498aea08643008684913b252444e51478fc6451621987b2a28701c428287930a05450645e913f924e20e289ec50522771b8c3b6513988560e1c1d45137819a034c01b513584ca1db2899c0710ade140a898cb7b085a32ea897c57901b544b608e85c2a257083c34249039292240a894c0c5019e094a893cb2d085a31fa892c6a9224715ac2cf512182020dda88fc58f223b22dc88dc94911b11ade1a487408d5f024c2b785388d4f1adc35787b28d3b1a9c34e87b2a22b024c2629114a23315a4343c07109861412341c68701ae1a0a88bc5690b3d44562b38538a22715a428151118b7616f43b5910f87520a0e14a8283006d443621d87b2a217099c17f51098ed61d9c1f682b107b9441e37690eea20b047409381eaa2071e7c880c7bb21ff24ec87ec951129d43ee3ba87a0a1f3049c0db50f78eee1e8287ac5b50b6e00da879c7a10eba0e72878c38108821022877c26706960ad2876c65121d716ac30f50e98b0a4392873c5870b16359a872c4ef0a41) (q (ReplayFast.packedGroup 6 0x11f423f842f267d4c0e19b825d0112019c906882710ce21dc9815349809a02a2962c06d25894c7e06f931ea68f0cec90653458fc61f5a9a1c05501514d0607b831d06ed4cfe1c68424a67b0d1c10d92bea677086c897528384b20bb49418274a67312e42784117822e05ea99bc05f09c54cd6116809b2667205c42a53278af24c9a998c3d307961db2997c3310d9e1d2c396512f86aa44ba996c83905454cae93c858ea653489411653278fa64c3a992c37d08114c8e2a4809aa6430ec423b4f1d9e3a1b44792531f80764a7a98ec39d110a22a4243401b82ca44fc00d46a781ea1a9a98dc89911fe187a98cc4970f654c5e2f78502a62b130c27153138bbe05aa988c91723b54a0648b9280a61f0d543a0530d8d42167a985c1bf02b94c260b2925f033d4c1e485872ea5eb4bd423b53058986142a981c29d05de0ec4980c40308ed4bfe201819ca5fb488c03b52fb8aee1a1a97cc6bf05c94bde23c84770f1e4bd61aa87d4a5e712e427952f18f1e1f52977c35525db15dc06d487b865e21ec17647c986aa1f2423e52eb91b2163a974c7d306aa11fa973c04904e94b9647b8764a5c720cc8f252e18806120c23b52dfa50e206296ec0f9015521be044830304b221ba96dd1d5253d4b664578488a5af131c3b652c98602029a961c201122d4ae6074803d25634a7c8ea91e4a5370d543e4847ea52b1f843c786710fa94a464468882a51b03a4197803f06060964176928990e64a1e911929ea507217c439527d922a1a4a93ac33123ff038c022830d23fd49ce2d384d70b8d1a9e353859e87bf17dc28143d787ae1da41ef5209a41213ca437c32f10dd47fe04291fea4cf021495c526380ce49ca8f9c06723e5483e070920ea27b01c489e526181e24ac292dc08b2511495619892828fdf01a43f751ed83ee47b2913c0eb2529480e2ab926092a30ccc931494d81164a6a4a5c33d252125260349226928315749014939821a496a49bc08524a924d60fb92c8926301c4961492f83ee49f2495c1f724cd24a62aa9286924f0214946407b80c601ea03bc06300ed0676043819c853b019c14e409d810a0272176c08905d9067e043819e8343021c0d044f580d213d2279c06909e5026604280988a5b022c29644f180d213c227cc06909f113de03484f68543019c15042a580ce0a92151c067054505ae032816a82cb01940b2416780ca059a0b4c06502d1058e03281628a57022c295452f811614ba04dc0850135027e042809e85df02241774531811614c2491c941126923d64a088f4918b2504462488f9282223a46ac94d11a9212e4a6884a8fe724e43f9491f9272247a42fc93910bd20be49c882e922f252493a47ed92921fb2465c949124522c64a488ca915f22c4457489b9162226a445c8b1111521464588850922b245c48a48ff922e23fa47bc91711ed23b648b88ec9193245c464484f922e213a48ec92f1239235e49788d6918f24bc46347f792a21fda48dc95112352296452892a921b229448648e3914a238a485c90b12512486485892090c3242c4304909924e242242cc92710b11fc64a587f09167252c459485d929621723b2c9370ec91fde498876480371fdc00d47f38fe6006a3f8c7f100351fb63f6801a80eb039c0318074a393019c8e451e5822601948f251838c96460a96ac1f525a94a8e2b492a2a2cb02448b2431781220c5a889c0712225449608191248a73024c29c40af811a02ba055c08d0155441e0379106856b01bc15a42ff81220bfa885c09122151416038850482f701b40bd40a9811a02a2053c08d014d02b604680aca1f3023c87c41b7811e06da0dac08f036906ee04781ba8a0f01c4283450980e21422281c0710a0544ce2649132a1df01bc87752578fc21eca437c86f05d901d692b8074a5ab021c08681c10339485e3f587b2901b203449c887d06c21c7c1b34f4d81d2485a0f4c4330645079e0f487b103cd3b9677281c303823af2772cee5038a3d32969c33301da12141b052d1811a0c04055450b80e2142a967c837113d21d62dc863c908b21d442252cd8206166a451d2010967242c45144ab89661ebc2554fc1a0c60ed47e048d3914a234a965c815107f252441f51cba3960a92435c08501c60c3402280988ff3006c3fc886aa593042c0b152c7811e085495f52c58416036a8e1c16f02510306060874d23850a7e033829e904b209406052c3820a4b062b480daa57f041495ec56b01b54aee2ef8d50a57347bc04e52b78c1a1a3295aca61089629d2959c36d01b54ac628a92af8e9a1642956c48504554aae0449220a5530ed48f852a7916e2022952c84111714a8e03786e70a114a86002929f80c601d294ec80924d949269248230a53712f429851f3a3e603028e4c33723914a66082881ea4ff22e4466c94b1199207e048834301b501e603180c1103e25244048079000e49ca8fac06324fd22ee06091f502c9208e060881f1046252449c8809117649fe93f84f0a52f01bc1a280daa52b146c2c7529183fe021c9484a87890a2a1a949c3b523ad4a46089928f876a4882946c03b01394a2e9118872a51303a42ad9276a50b154c03184bd25094a1e03192858a2a13ca941c0e90ac21b4493b528191b2164293fc00900ed20a641480c088b71edc22d527d80c6059293dc4410455446e348911aa4f3488c46e52778a2e) (ReplayFast.packedGroup 6 0x504430254fd841a5192a7dc3fd29d90c5e38c83170e2553e636186c100be502aa7bc2f10e2953d62258488a9e7016405754f19c92417c2889060a9df1e1ca76c7e70f553b8604680911dc153ae14283aea6d74dac03b50819f6a41641da90809dfb0c3477e54e98fce1ecaa73c4bd23bd539612784b48ecb1d9447685c6a9c71c8c3dd54e1851a1b0a79dcf471e76070c75a54cf8c82533aa6fc93d110a4532a6ed233073d536e1448324a99b10d4046808f299948d691a839ea9b3157ca6bc73129ab242c41354d39e86070c75654d188a611ea782c30906063c12822c93d110a48e2775ceeb060a4112a67c093011e19b431d54cd8c9209240f654cb8b4e1722a60c093011e190ca6054c9911223b48d354c78b9253161cf94c3911623baa60c5b30c7952fe39a87d4a96f1f8c3ec53a58ab64e928b9c5b90cee18fa770c28506513b5e7708ed69e9302440498718900b1ddc4024ee1a96e3d240e28ee09fc745cc4aa4ed79dae3f8a402c3bb0f4220144a354bd8ca61882a5dc03b00ee494c49354b9848212ba491c92312a9508621994209e7b1ec425a4ed79e7a071c76b54b78382070c75b54b5a3aa058a3afc05901551d663ac875f0bc552ce90e8408a96309ac3b654af91f6244434a54ad81120cbc41354ab8af21f4c3a052dda5ba10ec054527f8ab612f427c927f0a6152a6352868aa94f019c12b87eca94b157c25e86d709f1528e08988baa943022c2ae8916a93f0cf4103920ca93b038c0768ddea93705441d7549981ee0c5405554978426525620d81b4a9271de43dd54918202523e10680daa91b0404a45c20f01b552262bb8508a90f15a42cd548586860c44a41c26305fd52068139083212a51fe1068347093211da4a7c94f127551f629f853b1d7151ee4008942a8f34f2487b5477a54e13c28c5d18b0c4151d608180f51d7d51ce2aa8515254e13daa38c03b0a7e026aa37c61d0a5551b637682b4a8d7479c40d809aa8d307f4089819ca8cf49e42c8546581220d3406d546381d24a7aa30c10b02263aa2a2fc69f03c2094aa2ec1252205516e3f8880aa8b322a42445457807a4a7a45dc06511754a2e94582eaa8ab0c14a29c25d05d5514602f8036a89f1f843ea46718ce211e2a26c7950ed9512e197825906060bb2a24c5630d9a13ca8fec09d23fa0d8aa23c5f7288b084408f817aa88717bca20c5750a1150462b79410a3ef07dc8fb8168a87f0e1421c83aaa87b084c20d834d08ed50ee20d9164a873181c271543781ee02aaa1ad169115550ce22e838d083d50c62cd86b8a85f15e435b54258b4a5092a16c657285748eca14c695284f24544ab5425a4761724a11c8e912a950861b784b4a83f0a141d4541d8c8e1ecaa0dc5b90c71506608c81b4a82f13442e35415869a11fa18bc34f062d504e2bc8740a8231324282540f8e1e1b0aa06c05928171314271540991de0dec445839ca80f194c34a54058b4a239c2e354038b661762a00c44708194ffe1fa83aea7fb16142a753fb851a0eb29fcc17727ef1e5c30253f58f2e0f6a9f9c6570d294fc6218828d075d4fbe1bd844b07754fb647485c6a7d70e141d653e9912e45a48a653e78f2e05dc1ed53e585ee452a9f1c64f0c714f864748896a7bf10fc21053d98c8a4f629eec8e70cae4f6e4888692a7b306ac31c5193a32623f29ebc34d08f94f56488891311ce24fc2e4875b0f414f4e1cf93d18eba1e829e7c5b30c6d4f363b38636a79710b43d953c9a48a1222123c247046e036a9e3c13503994f1614683a8945f10fc24449ff93fe1c7451753c385ee1c529e0c2f7083d4efe1be840ea77b0dbc25653bb8fa210829dcc087010a4ede11381caa76b24fc3d053b38b4e18929d8c34d083648da9d7c78f0fb94eb603388bf241647349d5d20d00220a7a9d4c08b0abe245a7fbc08d01ea036a7e6c4c30a053e7602c80a89f333e640fe8fcc9f333e747cc82051fed3e7610181ff040e3e727e6c20103fe3f329d3c0eb01be03a478453a5897a145c9c853a38aea08242fd90f90c62091c34253a1841e040c95e539f80ca177c4a0914102d54e76021806501c24e6c49a883310294e6e0e3809888ab0ccc2428454a7330104074851d00ed4e5e1998485104e12cc22a53958c9207c29c9c0410a224e4627992a7a54e01da9c7c641036e007c054538d8cea4e2e2dc8636a713084408f81b4a1f318c487c53878e921b34396533381324ccc1165385824a0e1c0da528d890a07e403a46bb84060ed40b145a9a51a0cdc12e8063011200f47a6810b1012202c3f691e32452473c8e4920505de1e041d983b50d76487c205813d112e16a449153838b7219043348636a70317cc0bd537f823208240e881b4a6fb0394023854901394dee0da81b9024e18da43dc30304b221ea9bcc03f00ed4dd69ba9202a6ef1ba43b653758e3a163a9b9c64b0f654dc61a38376a6df132c3b651e181120ce48f0536d88720ea29b5d1d3053d09ce139886110754da63598596a12f0ed408591c91072058a7e0cfc1212d4d9e96b84e2a6cb12a425187b2a6c7169c30f536184ae49a48e9829ca6bf0e141d4535d838608aa9adc557122d4d66036821701b5127e24f87b2a6af1e3c3f086710fb14d5601d851b0a9201dc9a9d25301354d461a48376a69f1cec3ea534d892611da8edc83323b54d2e18f8376a67f))) (q (ReplayFast.packedGroup 6 0x37ec12f81931be5097e035806f1bee38140368def1bf601c403081f704be1a6c35086a30c2e184c7019073138e1554289850d01de1afc6fa87b304ae284470486d7067e172c37c878d0f2a55146fe83b512b6472a508c06b00da1a847018613138e03bc28685130aaa185c6f78a1109de1c2c2e54a118e4601ac0378df700da37bc0308961143255946fe847b0fa6286a2e5ca31142228542ee85e10b9624ce401879c84bf01b40358def03ee01bc6fb8e05131e034c067807100c21e244b18a130d161a14515861909de17742f084eb0b6628943c695431c06144c077879d127a1db437c83790fa624cc6fe825f067a0ed48e5498f81a60314035868f1406263cabf95858b3e380aac1c8bd241644fc906800f02c955fe347957eab03143c7464e4585a63912abfc98f01a603142cf957e919323244a2557f80d6280cabec18f1ce9483e043920eaadb23344325463867a4a4a4c7c98f031e55b24c7ca0301a603144c794630a2e167c7c8557b910a0e8aa31ca0301a603140389462931f280c06980c500e2263ca31c59f1f0d263eab68a030a22550c4c78f829f270b4c7ac4f7f80de3d8419880e904ae01b479a80cf03263d3c0fb892b24d24a4c1d888091efe478c974829f0dae3e4a4c7c06f1ec21e2435f8f59007e095c4c7830104ea217440582d928c63dba4c7c6fb018a00740558ebf131e0c34abcc2d91edd263eabc898eaaef00ec8f5556d9406034c062956d0b3e3ddaab6c18b2ada55daabcd1610f4555de3c486190bae01c450195432aeb42acab9c511214955b6501806f00da009401385db2ada144428b9543217241947e19029214a42ec2f885e901ce07dc35f904b0eda00fc93482571012202c419885d125e05a413b811307620ed41cc8ff3072e106484c5571802613e2ab7c1e3014d55b6038954321553f960678025003a076ca87842b02b93b6676c8fe5038a3b8a76cc1c703823b62ab5c80322b555a64198162aacf1dc43dc5565876a0cf48fb556380da01ac0cb4a038b0a162c501556184ae54f2aafc44723595576217847caab312f4295555183fa528aaa2c0d1019e123c23f54dfa9be1e8a70ccddf1be6376c0e18df09bbf55146ef81c51c3155160e381c11bb94e4645d860912c1385e5198e728f131c3c3c449cf80e201ac73985131cf1271e038806b1c0e144c70049ab8032001c9c8496b80e201b40358e170a26384a3c4c40112d61e244e380d3019e457c307868a8f131e2406980d1019e10048af955908fe27dc4d589cf0896183c345909aa2bf1e148af49ed843e065a4f2c42f2aa11e261fe87e712d61c3c3d587870f12271c4f6955f00de27948335393808201dc86ec4db1166202a839c07120e6145428d8f80a0e701c40358e010a1a37fa519c5150a3642824f5c809116e13c24f2c6d1217d276e3c583eb29d9271e038806b138e437428f8e96938f14542898ea4938349a4404829b122d26be1bd931c934312e49c94995a3d20d8a3c4c0d3019e1e243c2868a92ef0a9441c816a92d725ac3d489b301a6033c307868b2a8925ae200860f0c2a26ccaac897712d626bc4dc496b936625dcaac80cf01a6183c34580d12abe25ac23f909b132a26843c084ef20e526864fb844b139d26564ed844b146525de038806f0f0e1bda4b5c0cf1366034c307868b2abe18543f394ed0ed21dbc3c3955d213641cc4b584ef146628945088453138e1a4c2148911095e239c120818b234e25dc1fc8135134125ae06789b301a6183c345909b0fce18544fb89e513d6114c4e086930852244425788e70482062c8d3896b07f204d44ca5073819e034c345806f1436284c50a8693121e43f43dc86d70d9a41caaaec43f2ac2558c2778a1b2aba284aab1ca332aba2892ab0c9f72aba27aaaafc071215955763b7955b8f7a49f693e8956aab30344067806f00da0f5c3c583dd29da0e3423e555788964634aaac4872aa722bc4ac55518c8a06ac0f5554f910a0e7aaa6c10b117520b609d882d253d552632287b2aa8f0a4436349b3880255224d7c9ab136e26ccaa389aeaa9701c403786f6aa931e14387915eaa8f16948d2869322da243aaa2d0b92a87034c062859ea3eb203c45e851523e9550638886f088ab07e422a553fa3aa05a2a9ec33124c51fbe3f7829eaa57049408d81eaa597039410081c50c3a4c8c965952aaa7719140f8553984ae54de19f829eaa6b163c97ed2fd11b954ce45a88ceaa6315dc282552f8e6e1bc2a96c4c50a7154ae08681c5033d54a63c887d6aa4f1fcc43982ecaa4b18c488148d18a5a1cb448588d0aa4718740d055218112021c72e841b1c45116e103834108b5547e0fe811302d554760328205104d546e31986aeaa330cdc15245fd824617f40bd551783b25062a8ac20302d54c260fe811303824c22a6ad4d50e59544e270805b0d8d4f269e487a2aa1f076ca0c54bf9ad61c845bb531b8c1a1f843b987750ede36a498d8d9b0cda52fa98dc7730eea36a43bb8c552a1e10fc2378ca92a26193c3e9875d0eb64c6aa89c7e10ede52faa88c2472a014c6e38987150a520ba498d8408aa1f1dd43b787731b521f8439a87d6a86710a4a19550d88521ecaa85c78d0fa954263b9879caa0f16c4a82c7970ed9540e3f49144a98f1d6c3ae94c6aa03192435c543f87ca50faa5bc79108ce52daa7fc5b90c6e) (q (ReplayFast.packedGroup 6 0x64a9e4dfd80e201ac7178e350a1a38c21dbc07100d60edc7448e950a323a621dbc3b71d2214347504de78a1a394a4e3cded0a1a379a1d3ce630a1a39a212fc25f138e01c403583a71ce639c428684c11ce90e9e12f807100d60e9c0c78e009bf71ac43d9496180da01ac708850d1c290ede2899580874f271c12f83b700d6143c1d343b780d61b1c169818f1c0d0e9e0c78dfe84bf01c403783b704be41840c78f5e84bf2584020851d076e097c06780711bf63cc434786ab0d661ac479a80e703f63ccc7ba87b31eba3d841d39139086e543c6fe8a191fe2070c7874f61804a0074309815c9ebb039c7ae4f3380e23ccc0c78f8a9ebb06fc50c4f3381ce1ac4355868f01a2033c038806d031e3ccc95087b31eba3dac16c8f6d125628649498f7d076206fc23b842b1ec13dae24f848f1eda37bc7be4f6180e2031400e80a71d7601b479992a101ce10f450c929303863df42098f3e9ebb01c40368f332542039c06880cf2a0610b416c8f6d12564a4c1d884771ef93cd60388f4b031e409a798d5431bf7258428d83b700e242ac0c78f869bdf0ed44954a19a6524a7a50bc809253d284e186809c92c301c44e383b72142063c7c043b78a2e1454288825f138e034c0628071142637bcaba859f00de417c2ef82050ac2018435990250c1a185c0738a1712c23e2450c83b70f4651ec3ab4def84be271c28885150a2e284c037818f1eba3e146f7860d05b23e247b54df385b2423a6f7d5431f052856330890d1079284e0368fbd031e3cc24e3c0d3018a00a400e8a1509c6175c50989c70a2a145c6f78f90938f01ac014801d09c6175c06980c5138e380c6f7c6130b31284e014801d09c6175c50a8dfb04be034c062806d00d6184c30481930b323cd46f78df31426380a79ac06f00da145479a8f611f1255e2252c8cd0a59127e252849e8ff71fec2c94a159bf6097c03891f724663e1c50a869103263d2a7abc5d50f652856038806b1c02147c7c592a10aae01b479981931e96285435f896323da3d5a950c06f00e23d7c19882d91ed948ce0c78dfaa40b1c942259492a3ef2844aa151cb819e0094881842f036d429e46485209bf700a400e84e31bf6034c06285d7214e49c47a350a780da01ac4f64dfb80e201ac6fb85d71bf63dd428a8f76a0e700a400e85d509c53f963b58f958ed218127c9c8030b8d3e3e06880cf0fd21f8423f4f898ac2018410285df12c23dfe0748331122e22ec40492a094271a442ef8a129edf09749314f67866e48127b2c2e921e1253e4a792429e9f387c704c42d0369381618691c49bfb031400e956e931f219c14f460b8eee09de90c917a84bf182c12f806b04ee263c350818f1ced263e12f860b04ee263c6fe818f0c2614340358df71ce137f612f827700d655f26fcc1ab071a10824c7cdf904ef182c12f82770a22146c2688071131e1a84704498f80e237f213bc60b04be263c038806f00da018470286a10d4a1a6c3518f4f01ce063c3098f650f663f9413b90ab1f863fcc8328517010e044c85d86bf209600fc12b9269101220cc3f684e7125d09de00e80e700e201bc03680250a2a147c7df90af20c207dc35f9049007e095c934880b101e217442c8277045a0e649854f65946642927acd23322993d3e038818f205214548134f41a06a145481b4e09831e42b2702c6131bee063c8534df7805200742714a0da14a1a84853460b931e1e24515860b1bee289427787010ee6284c3ce893d11ce381428886091419381612f818f131e1e245158df7144a1c043b9879d127a239c305825f00d6550c73a850d1ce2175c506c5cf141937de12f898f0c161c2c7028789145601ac0c78df71cf1381606980c50a2a145c385818f0b3e42ea6fec18f2ae9182e6fc825f0c16034c0628071031e28cc2cf95749bf3097c038806b031e39ca6fbc703144d182e4c7825f0c16175c3c4896300e201bc036806b00c2063c30c818b1ce641847df85db204e03ac28f81f7215e1afc824926910121c2c4198a27144a05a42c089c08c17097caa1860a946324f4442917a8c1701c40c790aa84bf263c038825f0c163e1c5188df593fa37c62c38a269463097c038806b1c02182c7c3851f1f1603ac8398f8900da3ccc0378f5f131e031400e86a50d361a8c7a581f70d7e3d5c3d9803f04ae49a4405880f10ba216413b8275045a08c41cc8301037e120c21e80a71d76070c1848f3f082a3d9250dc93d11ce173a50ad073142300a400e87f78c26138a305c07104be3e242e5c6a12a85097e06980c504be145428b85cb1f224c347ca45cb84be14542e595431f1e14547bb8f9307f60b647bf8f6e8b97097c2888515131e0314037806d003a172c3508f351ec23e0c352869b0d463d3c07381f70d7e3d643d9803f04ae49a4405880f10ba216413b8275045a08c41cc8301037e120c053843d1d7e070c1848f41082a3d9a2e5cf8f0983034c062859a897f4754497425f84be12fc3058788897f097c03580d3018a183425f89c72b0912fe4c7806b1c0a097c3068a2b12c6176c0378df700da37bc6fd80d1019e018437d84bf2a86380c2aa81930bd217c46f9876d03ee03bcab291f729460edc6fe83b11be238243e98419090112fe035806f1bee0cc416c8df8876f1b5c19f920d241613e400b84c1097e48841db83b30f3a1fdc49d425f80d6) (ReplayFast.packedGroup 6 0x3efc085803d09a615fc85580eb091642b4102855712b6033c062849904a606fc4ec81650bb63a542e2882c9d2b1c3c30c49d98a4a1a7403884d30afe42ac075913f101e49a435f904892b701b40388fbf00de418403083d7212a0cf41da895b23e1122e34e807109a601b47df857f21561bec03790610c9e1e245018a2b1d2a122c21f83b507ae26da245c0712106087c84a849913b2122c92287a29d2b1a74037806b06ae1afc16f4e65818a00a400e80a909c606fc73246a781a6031400e92dd0d4d3a4e18680989c9f08140b1469d8326134a2c0c35f091915fe06980c524e1135616586c289a7149412f80710afe409c26a901b09a61a7418f858100e2034c062851f207237a66fa85988d3b031400e80aa8b030b6481d44d380e201b47d1810b00de403401e806100520074771808501be160434e881901360b2c802926904ae202c3f891cf09a604ec81a895f8b8a138a34ec0711dc6037c6f4458180e23b8c06f806d1f4601bc806803d037e3b642c0902f0cab080ca314581804a033c0da840300e2525c80a858106120b2c802458180de01c4806825d066e037c94482ea89ab097c038806d0afe3e8c085806f201a409c29280cf004a3d341988809245220cc35d902f09aa06fc2c08ee31db2525c0da9015080651522c0c25f0a4a15fc03890270b021356038806d1f46042c037900d1e9a202440591cf007a04ec2e28df7206a147426b84d520760b4c802895f294d15fe12f8525007a01c4037806d0d3a15fc7278655017607dc0fc8fbf1f5e3f4c7db851b0a3e280c7a68fcf1fae202440587a923c6473c6fb85c502760054087829d100a184c51546558a4a097c073803d00e201bc0368e93215641bc7e99091021619547a64e938a4a097c073803d14062862732c5c50275393e2bf852501ce097c01e807100da39945018e931c9e3efa749ce651406149428f857f04be039c01e8e4f00e201b416c8fd69ccb15fc34e852504be01c4855806d00e23f4c0fb810b01ce00f494f865594322024405868f1066473c497813b0bb6171420086188b5307dc08580e7007a0184404880b101e20cc48b91cf10b224bc09d822d0bb6171434786550f1218622bfc69d0a4a097c07380cf018a01c4037806d004a00740df81c7038215fc8378fd31e3e3ff40fb80a7036a0c0420185a9242a0c54829907d24d2095c19b928a8b53009406781b5080601b40388fd300de41bc8488e931e9a4a4c40490c52452525ca29907c8aff097c0e381bf00e20314036801d0afe02a4766457f837e097c0e38071018a01bc00e857f01523bca2bfc1f704be06fc01285250a3e39940e081c701ce01c42bf8f0f1e420b647838e9325263c64a4b85a91dfd3a4e038802506620cf419b908d292e41da732c1bf00e2031400e80a91db1396619b91ec9c9f07dc50c4e1f888e253a478c77511e2178a709c0d1019e104c23b4e0984be04acab14dfb83ee258e0738a1883bb033c0628025003a077470480a68d3b034c06880cf018a01c4036896303ee07d40fc81fb1f7e3e6c7e58fd50d3a472c247841308fa19b42cf469d92c607dc036807103f63f5434e954292c7034c06289630b3d37a601e928692c7149412f80e7007a37a44b14df58d5637ea6f4d28710ad258e347852504be039c067807100de01b4012822d037e071c2c08ef31db23b340da89630826105478c90971dfd258e06781bf004a01c412f85811db206dc3208dfa8b0306fc2bfc0c5003a02a2292c07100d6097c06880c51ce614940c98e310afe160474a86ab12c603840768de91cca37ec24f934a92c71aac3478df51bf51606347806b00e201b470981f70216059441b8857107a243406780c5004a03bc1168df5037e071c0e08de91c3e06dc9c7861b0f661a8c74b85570cc115fe035807100da384c12f8e730a4a064c71881f70216059441b88572a863a540778a03045a06fc0e38de901de01ac038806d1c2607dc08581651076220489f806f1c9e0314030801d014e0c042bf8e591d260c542c585811cca258c19888248aff03bc035807100da384c0fb810b02ca20dc42b8835242601bc72780cf004a022419b825d11760bac2bf8403045a06d40e08e1e9d27031400e80a7060201bc038806b1c9e0c54732833101da0d8a708c1c71c2139fe044825d0fe13846070809a9c03010c0e2813a905f04ec417884283ab033c01281d5082606d2323c029003a191c271452580d601c42608e950a4a39cc12f80d3019e03140148025003a184c0c98e111c021a6c32086491d2e06dc27185390152387c7448e931bd2012c9654e1184be01ac0388e730a4a13040c98e951c6203bc0368e1303ee1a3c085806f1c9e018473f822d10ae20dc49a86bb0762384273fc06b00e2097c062801d037e071c0548de89c233e3c73f4e0184be01ac0388e730a4a1a3c71884c11d2a03bc3d98df580d601c40368e1303ee042c0378e4f01a2033c0308df5045a215c42a8837108224d435d83b11cfe123c23b840308264b5470f4df580e201ac0e38de9019e0314038806b004a00740df81c11e9e029a464c1c72669149606980c50b3e01ac0388e951ce6064c71885250d2237d2292c07100d6176c12f812b01a6033c74b878914061a1430c8a2b0b66190c3ba85d909a2289c381879d119214926ffc6d1066203b49d684f90026)))) (q (q (ReplayFast.packedGroup 6 0x388a2f4c06b1d1a012c25c83b7032637f43238e8307f607dc085806b00c22574356823104561a3c4be85e91cba39fc41047a980d60ecc2d481d5074e0edc24581931bfa120c24286a70aaa15847418e9f0bd21a6e351869b0f651a9e03583b30b5207541d3848b032637f424284830d4e271c323833101da07dc12f80cf018a0184012801d0f5214345018e7d136e08b40df81c1014e387418081b5292e100c72b825d05d621dca5649b783ee042c035806110ae1ab441b8089010e24d472b8e1d12f30ec4a1e47a9832637f42428647066203b41db87a903ee042c03580611d1a3a0c25c804b12f21ab44108e7f1cba25f4116868f09d125f60358025037e0704a4b8e2292f3120c06880cf00d654844b9c3ed08ed13a608588bb122e176c41584e88d4f07541d9864700d616a41d383310916064c6fe80ed03ee0edc12f810b00c2021402181c70d5a08b4115868f1406120c2428e8d1d0612e42f489170d4e20ac26b813a8bd301ac06980d1019e158c2b08ea31d3e52ac97487d30dba0ef434585e90ed91ab642b8853106e245c275c4eb02c916a61d9848b03aa097c2d482d9076d191e037806b1bce39322d4c2d90326034c062859f0d561a84358860d0c2e034406780c500d6009424f87b306ee10ec18f842d036a377c4be897312f2177c3818ea4876713041d944e98b5204ea1d9c1d504be00f424581930c8e26dc07383b309d24a7c28a851100de276483644e981ce144428a803d00c213a44e786ad253e37cc4ecc03d0216202c8e78e648d5b145c28a8511007a042c86b86ad20a9273e03084e90a2a145c16982cb212513a60fb80e702163d341988809244620cc8f1892f09de13ac9d543b38a2a145c27483b305a63ca21d9c5170a2a01bc1d982d320e10ece13780e7007a0eca274c0e70a2e145401e810b00de01844ec89cf20e213a482a49d981ce145406980cf00de3bdc7769269101220cc8f1869d125e1aec79385db09de3c6c34595390fa63caa4e7c7a901ce00f408581c7253e20244058833239e24bc09d85db0b53171430c43b3a53e071c04281f701ce00f408580611012202c40785a91066473c42c8331067a24d409c822b07664c72274c08509d126de28885150a2e00f4085807100de01847a0900f207a26dc773808501be0b4c80384e984ae13a493484e728b526de4db82d3200d26de037900f007a1ab2274c257010a037c93488091066478ca53816509d202ec14f495b8f46169c7c946478a2a14440c980d3019e00a4012895b0c82191c324869b036e14e481b90d51ff243442ef861d2611256e309868f0a22145428b819312b626dc4e782d921ad273e28a8517018a01bc00e82d920e240f44e781bf038e3ca4a0680a70596438418a90550116156c72c907e939f07dc073803d143126de01e80c500de007480f9093211e416c07381f70d7e411c93482571432202c0df81c710ba3c24964827492b70fec074868f0a2e145401e8193021601bc94f880910661a744ad9071207a438c35d81f71256286435187b321960ec40e08e131ffd256e309819305a603a401e929f1012478c419810b00de37dc28a851120da40dc8288331125e095c277829e9063170c3b6482d922a1a622bfc48d0d322454456448b80d6122c12f806d1c1e042c2bf8e7503aa15542868e71105a08142ef895b1cbe20c441a91cf1c12273c014801d09c617142ea86bf26ca38fc024813b037e184c894495b80d601b4707806f1c9200a400e833101e24e44271482d9c12122c03581d50afe39d4289806f1c9201c40368e770d4a280c3c48a2b12b626dc1eb843f1059256e3c48a2b00d639dc0368e0f00de392403883b5105a39ba418ce09091601ac0ea857f1cea144c12f806d1c1e042c0378e4900e21aec737869d1cee1a945018789145620b64a78a2d0fa61f4473d86d70df22892353c043010a042c0fb8e1101c2206440a88370fe6245c14c81628917075406980c50a2a145c24580e70d4e42ec938902c8d4f122c07380e901be075428a882d210a3c0c3539016905b034c062859b00e2075428a95750916037c789825f00da3f0c085806f20ca00f4167904b0d5b095c062801d01563994180883110c209d2245c25f007a122c94f44d3897a14b2245c8091066202c0ea851504be01bc03684d31c1215fc7e1906502161aec84c848b0d4a1a7485c448b84be075428a806d1f86042c8e7803d019e00a4012801d09c639942e285d51e2604ec70081bf22523fcc24e848a8aff15fc704469d840a14962ef816489a7202441981d50a2a144412f806d214a3ef408584d30d66283481285df125d134e0ea85110a2a550c85241d581a60314038852509a61a740ea8a330d59075629280710d3a134c06980c503aa42bc28f86ada4e242aa245d50d0369075612f80710d3a1494269803d0afe42ac0758a170d3a149412f806d00e23efc08584d30afe42ac075848b0d4a42b4102855712b610fc35a86ad043e031400e8833107e058c1d8882d2902100c3d981d5085e10b47f880a728d20714787482d80e201bc830806b00c2009c1ab833113b1122e292869d00e2097c269806d1f7e15fc85580eb021601bc830806b00c2009c24590ad040a155c4ad882d21060cc47a6880913b3245c0448085010e41e47878ff105be0c64a1d482d8d3a149412f806d00e2) (q (ReplayFast.packedGroup 6 0x154c35344c1842a1302714c215076d034e07b80d29c23010c7084e2781d25272710c35328d93856225918c9c27086c9744e0f81f24b72706c3f327e124d60328934924f037c4934e0b88524552508c7e31421232610a88c89c1310dc7704e01829a50fa6fec21521f137ce1a5910a9be31b5c3f74ded835637ae31c876b084937a60438089277d379e2bc8ddf869e036a6eec5750bde3f326ebc5890d2528b63b4841e9007200c87d4a258e1e2892515c38d07b1289e386915e944b0ff48af4a1988c21f5a508c4672a51208e4118003002651da506c78f268926ae4d582a0940703a43f749fd8ed60f724ecd1d500ed273e18192d28fdf26ac3f749c78af2086c3e98688936f0974a8c497d8cee506a4b9c7e10fb125c602d815c92d71dfc3ba877b1bad25863ca86f092bb04d4a1248c9824e549242fc06b01e644ba416c257067a0a723fbc0f326911fce2d986388f971dc487f87b88d5b130c88946a7897614ec2954647890211fc214842489d31b7ca9844c18ae218cc344448b84c20ad212fc2f70645075692f81a081a70c5402c80a680c31b5ca9b401d80da01ac030848b03aa130400e80d30326382a069c0d3018a167c28a806d03263e9200ec4c100c2122c0ea825f0c8e039c28b8515007a01b406980c500de00742cc84e91f623f6435f82d91f563eec12b92691016205c42e84eb04ea4b44767464780d6018403684c10916550c70a896b14060b647068753144d17a640a85cb916214b2275c1c71d25130626084ea8b53206442f827489d707540308a1109d301b44b085110a2a3f4224fc1d301510ece2d385c6874f20b44a2429980862322030c3a7005200743fb806083bb1ffc3d1406184be075424583b3074e13ac0308a031be2097c0ea848b07660e9c27585cb00c3064c085806f00d60184014801d03ba021402191f71d36394c71a855b097a07dc0e380e109c617143098615027613a441588330fda0a6449a41dda3ee077218fc6a10c361a120eec193021601bc0358e9b1ca638d46f6855b097a07dc2d48e6903ba059441e88c109f21b4416c8ea083bb064c0358e3503ee01bc729801d0bb6177c74f831f03ba3a0ca4c90971cb90c7e839819300d638d40fb806f1ca6034406780270d461ecc24f831f12ba0fb417f84771cba425c74145a9a0e607dc0358e9b0ab6022c0378e530216018407683310f521ab48f885db0bbe0ec41da8e9f1d0607743478f8f045a08c40e084830f66384c71141dda0e6034c06786850f121a2c30c87cb0ba218f40ee87b289d70e9c1d9848b0326097c08581d50256034c062806f00d600a400e91f709c614e42e285d50c2616a47298e3503ee17a473484eb066203b46f680ab015210ec0f586331d3e15842ef93908bd3122c26ac2d909a916a62d485cb940627f22d4c5851be113ae021861b021638d40fb81c7027620ac419883f0d3a067c74f86331c450ede31981b6874f0ecc245825f03aa16a41d384eb076e550a20ac6050c310ede0c983b7082a172c08586a10c26191c6fa80c5003a4b742f4464783ee01bc0358e4d1cc63a3c19880ed0bbe158445d45e981a600a429c848f0c8e384c31a83c3077a1db220ac10b018a01bc035801d1c5238ac19884152a861a8471b82050ac2177c45d92dd2939172e085806b00c21a9c25c87f3017e02f405a85610d5a25c44b985e90b9638da4b9c06b0b9639aa2f4c4850bd125c603585cb1d091a9e08580d3018a01bc03580611c9a38bc7318e7d066207dc076848512e113ae0ea83b3074e0edc2d4848b0326097c085806f00d6018427586a70ab612f43f98e4d1c5e398c73e833103ee03b495447f3821601bc03580610096143c3f98e291c7238b435d88350fe2095c1698e268fe7143c025810b00de01ac03087f31cc2391c73686bb106a1fc412b82d31c791fce0fb850f0096042c06980c500de01ac03080ed0fe6392c242833312e31ab4118896d8d1e16623f9c0ed03ee042c0358061066248348f887f3076a095c74382d31c811a9e037806b00c238cc7288e671d0207dc0768331090a1ab42f4c2310d1e550a275c1d507660e9c1db85a90916064c12f810b01a201bc0358061004e17a47198e511d16399c0fb84b9009603b419884eb1082205c3f88e7f04ae396c72186a728760bfc7108403038251a2353c30106324e6c6f545e9891607541d983a70b52097c06880cf0ab617a424786a712e62576062801d085a02aa353c3b70326042c06980c500de01ac2cc86a10c261a9c7268e631d1e0cc42ef8e2f0f5307dc07688ba8d4f123c32383ed1c25191e095806b1bbe079c4b884d712d917a620a83a6876f0edc20ac0d3018a37a21dbc087010a022406880cf00d6009401383b71bba378c20a82ff087606d21dbc0c5003a4b721d3c3b303aa01ac2f483a7010a021c4e381dd1c46143470e43a783aa0ecc323806b0b520e9c198848b032637f407681f7076e097c08580610d5a13ac3d4848b03260ecc6fe806b0b5207541d380ed03ee155450186a704611ea603580611d1a12e402587f104ae3912275c83509d620822f4c1d50766191c03585a9074e0cc424581931bfa03b40fb825f021601843d485e9140608c435683fb12b917a63238331032637f407681f70216033c03580250bd21aec1da883b106e12cc42b84550456100c0df81c1036a) (ReplayFast.packedGroup 6 0x324063847eab330aa41ee55978c9210bc92b55958a76397aac9c4c30a0d56469c3879cab1f169c2d28d9aab1b11849ab558ba48e164aac4c77b24821ee2ac3d5530f75462e3bd865f0b56462c3dc558581961a32897c5a7225d35ee2d385ab1af54c2e238930b083d56060d58420a33b197c8ce5241a48217928cec93d127623ec87e919d0c4155fe1aa83510de951ee3cb947aaafb491c2c7557b91622052abcc67f0fa955d6a6185ccaadf197c3105563904a242433055558ef616ac32f918b0f79354e32f8d52aa8b06640f55429a8521ef2aa1c3fd246554de32986571b3554d670a917f20f154963489098a86b50d41cf55238ae21a12976c07125d9170e01a85c2aa431beca5155198ca21a52a87d36f0a155426065868aa20344043d054ef81b20d3ca7754fba4a22d02a77c7e3141a1a143ed459d81ae1672a71d0fd29c553a62dd876ca7bb4f748ad52c98b124b228c4d1890765531632b8778a97b16242c28cc4a95716242c28d1ea953514ca53c05903dd528e200915ea93f10043d5505186f24142a4ec4d10765505621294150841524638794faa4d7064c935548189ae456aa3dc3ed236951ce1f493e6a8db1884a2fc64f0fb1516e3b487d6a8ab1e3c97451b98eee46e41d95161a2c21e82a29c1eb03de03d4055543f804200d4271542b8b4e52f29f8c3791e99311e3bb8773188d286e9c38a1b0f394f7e12084aaa75736dc2d38d8aa73f1b5ca9e539b8ae21a2a9c8c393083d4e3e28186f4a70f1dc43bb877318d54e0613f86c6a6ab16242c58bbaa307192c0a791830ebe07ba7ddd2510ca23eea9a5c4af059612c29a4c20d03d52f065e0870317e54d16210842301220e4a99ac08f0122108a999c5b1203d4ca6065868487270e4c1ca8036a07b40f4974532388c212ba98ec14f0bb14c2e1a787d6a3a304ec8e8822ca5d31f8c23087d8a5bb1dac3b3846f07b54b661c9876ca5a319447dd90eca59716242c28d2ea593161459c52a9859e1b1a950c65724fa559a949c79505621c2c379528b86f20e72944c65f2acd4a1e37b86f324c315dc281525f9f56112caaa52598cae1f2a91ec70d0f5548ce38694eea407087c0f551f7871a11bc21050c5871a11bc20f4e69885239a43f190c4a01b40341d14da5889648ea593c65f0ca63692591cb27164a43b459151f58b0a1a4a8f0c38d2a0d3c161138f04a39709fc36151a98f261db28d3c22729e946768d6819927bd45561c6878b0ed944be2d58b4e8fff1ffc3cf5129a2c2490a885c38d084d43fe22589aea1f716946ce506f856241ba87cc2e906513d061138f40a1af03d405350cb8bbe3b02862c46114594286a6285cea12f195c3dc491d8f160fac1ec46d989de1c0436c87a09237246c49d46d99286247436c5093843e28ba793c773171523de48a88f711da1dec2d286571e4d424613786c2a11f18d43b65025a04a43da846c42f0f6541fe1f787aaa0fb015c057507986f60e726f6c645085e37b283bc4cd0ed941ce21494e8a0e310a41c6845d084141be3ca8a2aa0db1d9c31c505b826a3d8282ac0570151414e1ab83229ec3531c7b04f4188963d02828c26f073941260cc941aa08f17040d98638a07b1da4705503988de1e443ec5037a5b2256281ac289064540be2628e82945b28b43ec502da296107c10981b6a04b0dec91e49df890a1edc4ef501f8f1e1db2766c4331d993ca679487a0a02b1d1c243500da3521e8a803c0d708fd168634a85a10f39401632888909ffb225c3b893b49fe310cca744fd9844e162c34c4fd7803a27da4fac01d13e93f561138fd3889651e27e8c19b277d3f3e1a68fbd842611f27ddc8fb27b53ede01891029f6316ec01b4fafa4b21e827d5c77d08961eea7d1c23301b53e6e3f187d49f2745f49924f8f888e490c8ba93249f1345348d492429f0b1e3437c4f81898a1b0274ac6fd0ef23a544aa4f7d8dfa54227b6c7250dfa11ea7b5c211023e06da7b0c7a11cc324f444288e71cc13d7e13784d10d8d3d76081859e9e9f1c2c3784f4da47a1e8a7a0c88722f539a62308e689e631c247984f35844e073a364c70f0d913cce38486c09cfb0dbc73e47798ef21c943dc4f318f0e1bc2795d085202e1a448434f29aaf624f2793c5c70bc614343494f1f806e0e5478dc5bd0ed93c6687e923a9b43197c6d04f09a86a1232783c0f125013c1624692450f3d243e47c890e9def45a447e4eed86e60caa734c7e31cd13bae34c85a10f453b9e9df917d24713b8e47a85e29dc3195c223822728553b3e09a91a69d9b0dbc1954ea382be1792750c70b0d853a5e14986c69d2b24fc9214e9395c604d46c84e8d8e4a524a743c20901b53a0e14486c69d030fa41eb46c985121b2273fc2890d8539f6144832a9cdb3ddc7a386911ef139ae11381c89cd31c443ed4e67844e3412732c20904a5398e2299231249a1eea730d19d0b91397e075953491a3157c4684e5d81c24cca72dc219270139660ff91e089d703b4275429981c20a6272bc0eb23e9394e7828eea9ca3019ca4f4e4d81d651ca725c205273d391e2b193869c8b1564930485f811a217a509c0451425390e10095229c8303949914e3f841e517a71bc347292138ce10794a89c5f010c9cd4e2d81ca4d52715c0ef240525460768950929b156c4a64949867625224a0c069128124de01d89368d4f))) (q (ReplayFast.packedGroup 6 0x5a9c57685db0cae5a4ca9a8b3f15fe137c94356938cae1dec5a486fb2d265abe473915b2d5b134436056ab9f2a00dc0a083aaad53456c5a056a78df65382b52c4ff0ded248e49187bcad4715c429c56a18e4a1bf4a68569f84725a7623284aaa14f429c3ce43e188620f82b4dc5370c6d5a6656d871d15595a5eaa183fd0e1e276c87782e0a7bf0fa49ef43e187c24d7ab4ac05f2be15a4e48889530d261d243dc55d38cee574aab5d56b23355a460369345023e00da948c77d25215a3e30e8fe8ad1b1b5c36790ae94070cc45014fe38efa3f8c8c651f98412023c08191f8ad1708240da52af81e24aba8eec20d23b9470603191c0ad131b9c343561b807a04340e080e7033e586c03b52bd81fe01ac10d92bcad0f156c25e84f0ad0b04340fa819e893b047c7144491893a12443d95313840a4c4ab41c0ff2d031a848915665acca22a23f9c6430fe5517ea2f8694acff239c461567d8fc65432b3dc7e32cf310d49b95677a9924532b3ac43f28bd59ce0748076ace3225445495e4a7771da43b381ab27b210bc9dd566f84524a02b36c4412cb159ae1f683d68b5b042c2d685e4acd306ac2178420a413158c12b9208accf10fc4035665912a5962b31c19b24a159861fd9322acbf04d48bd565d8c8a459ab2dc11502161722b2cc37d0815595e2d285e2a44b039c115922500ed27c60cc923093c300744f0871d13e1595609a85ceaca716e433b8604aca34184b27c5df20cd593632187b2ac97177ca3b5649870211041dc53c1885a4f023fcc2570ff220b273ec4331cf913ae02184ea9caf155472b53238fc64c8a0a6c4390299567e322959e90bf086c42f425f885a097a509c0e3142538fe07a8e3e9c5f0384717560f8c82583aad1c6452b4557d621595f49383019c4e0556580ce5592a6cc08b29b147c603291f0a72f07e49cb558380ca560a904c6d724120182b23c1f72bdd591628d804100ed590e434880f253e001c14f54779cae145489f892f002e0014a3b5551810e5542784cf0922990dae1b9836b01b558d63f086412c69507e21b941e8e7f1e3439f87d6ac8309bc1748324ac7f04d48a6563d80ba138ab1dc103245945ae8b5914ca6171f5c1a7930b084604940db541d8fc25072b1cc349291958de235846901b558d633686b8a64710a49915435a86a5792b19c65323193bb60518eecac631c546f986f8ac5f023c049863cac5b17e4ad2562b888e221ab14c7670ed204a2943c79505624a1ab13c0f30155589626f86c0ab5f1914ad7562387ae0adc361562184fe587e154826cac3b0f741ed82ad08f9586e420880aac331bac3b65617886a09249ca5615843611f2ad7d5af0c7a4e3410a80daabbf1e5437b4d9d8726192c87a95df006d2c9e5938d9d1b6d579eaf38d08ac2708340f35611806e069c9a255db8b76133aa74c79729d136ae09f91c292d725ac6d54295852a576ab07c669283558361818486ac17137c2da85d8ac131d743de560786064c9278dc7931e3558160478091084941d63d781f09dfb41d477e90409f6f3edc17f55f1812657c2b01c21b08415806220840aabff111c20555fd8bf25412ad1c1a9205d54162dc9504a71f568c9c755fb86860d2438a55f986860bfa2cec0c70b3957de02f86c09c83011c72055f5870e0eaaaf9c213220557c62628036abdf042c0b254b3a9662392266c4cd0a7157b6036821702463ec40bd4887910e0e72ac2c0c72b09576e21c95daabd74e6c31e53ef8efa4fbaaf4c5df2aa1579e65f844118e157962238488abc70e14a8255258a6e1c4a87dcf2b090a54926bdcd7b21f6360a948d07925224fbaaf0c1a50c71577e0a3842f2bbb069c094818503d5576e1418f952bb556fe3ca85f90ed931feadf8c7eabb705141d54c03888e300aaecc03d00ed575e1ee95d582461db2ae7c5130a3e39caad2c7971e353e561c4838b006d17e61c795ce81a301bc06895a48bdb17e42f6876c82e304fc0b885bd1f2a04a2ae9c5b92b5d37ae6f58714ab9f0e4401b51018ee244027bfc0671efd31fe63f845318490f661ee95cf07b157462c286989b3b195c6ce55cf869a085c23e54938f2e16f41c8876c9b9307c40f78233220536f6442928a8f7f1efca498dbd0ca63722ae6c233043946d63cb91b4ab9705dc1eb414d829a0ebaae4c76b07b1571e9fc86189813111c2258c08ab8b161c87255c3888e1022411c0691045570663b8453183156fe2258447182556f66268ca521e23392addc9c704320f5aadcc17927ed49362238409249a1efaadbc88f12a956d638e8c8aab67046c08e876cab63083c3454fa3847e3e8aad7c6450c6d56b6229909aab5741149214deb8e3215cc1448deaab53322cad38d489def3bdc91c55a7888e3a32ad2c06d019e11f41eb554b814607b2817c5c10c7136ae3b98daa9bd710ec36183230e161ada014c43b05ee1c54014902f035619146f5842306aa1f4c10d933e9fe32f442c28bc29faf162c9658d0e80530bdc38a87190ae6024c21d95a500521da481781ab0c8a37ac2118ff1267627d4ad28723087606ac3228deb0846451c327933b264e552c37d87cb1fad40be17b87190e2a15cc817853888bf1924a814029812610ec8a5841f034606ac22f80db005214e2ad2c43b01460dcc19355a38f261bcaad0c7710eee31baacfc1ab0c7956763a687faab37) (q (ReplayFast.packedGroup 6 0xc441bb4f6f81123dbabceceb12f3750f4754577d80be07cc0fd81f903ee07d47608eb71d4e3aa42b586a10be601b4047811f0d161a14a2287d10c620f2c89a977caf330a8c8f991e30006285abc7d7952f1d5e5e0ca8eb4af2b03c419f85151be14af62ad85551d7a3afc04992bcaf271d2c367833129aa004414f886d114a1cb2a6ac33100ce5352bc8c90b0e595e3e6ed978d85a23ad2300cebf0d960cc49b58f4900e60d5c03c85550ab2155c75d8ec51d8201c4bc58eab020e4cec75b8def1d4e1804899536b800600449b5578b8d96083c2ba80710dda1b7c7578ec306623d2439c93a101b63afc07d8ddb0a3e5e1cbc4d7171d795e1e045855300f15ade3e98e329c8f49b46ed4925aefe3a9a48fc74d066a03c472383630d9a155448f89252d6d247e3a686cd0a26247c3824e47866a391c43c57839d660cd407885151be23abcbc1978585723ad2bc1ceb32f063b0c28a833501e23ab401f80771012391e4658e46af070cd407885151be23abcbc0c2c71d695dfe0c48eb4aefb4b5c01b577b85ba3ad2bbccf490e921d2c75f8eb3068e24c2bbbc6d70972158c27c53e9a7d25962bbac4110876459236ec6dd0ed95dce21d80a303e15dc60a794188f7f1eec3b887be9e775ba479d4c7d98fa32e42208c6a981f31f42258447181d5dbe2fa85eb0ed9579e2fd85ff23793ea624582e698f731fcaf34c1f983e114c63d4ecb81ce08aa763cec706120c0c7654ec79d8e0c147d44a9399c62a4c09a8bb6abc31914af0576dadd23d1a7c6d76d1f1a150c75f576d8a9214ec75e52fd81d64bf4b49576b81da21eaa5dc0df29755da602a815caecf01740ae56938a765a4abb2c33f00f105b60b68128aec722ecac19761802e13c2bafc76d082e1c628c9c5a72326187a606c44708963032baec1250369300e2258c02a9cf3134652844119c9508e6558c57088233ba93dd423076506760898819102a206c41b883f10b2479493d819c905f20bc0cf54d3844e46c2a1ac28d1d41109e0498091011e108c21387b10ed618f28bad0f722ea43c27edc64924ad3d2e7a58e149ea7023404887af06513d0e18483051ea53cfe21496048e37024c048871a9e6f0df4a1a4edba9a63cda76ccedb1fb607147a14e3d8ab6539a6f2c1c51db9378e76c8f3e9bc3378c71e8de10606379271ec305061238f2badc2bb0d855d663b486f6aeaf1a2c320863caeab0244047846f22155d4e3ef907eaea3211c4698530ae9f070c1164e558122023c72a53bd88664ef2952c091011e10b42114e558852108a71dc941254a390a6f1cde31c760c3472a574d806a00cc1cb574b850a0532ba4c42d2e8e0bcc9c85747806e06cc9a2514b80660bdc1ca93c30e32452c2b981b30a713a5e2708e96ae8b0bdc216825f2e870ca4ba0c0f701514bc633b92f0ab0f111cac395e4ae7f111cb3295e4ae7b0b040cb573b862a1ff2b9cc3550e295cde2b9930eae6b494c4934bbd97ca162c5de5733821608140b25731830a0f6ab97c63322550a8612b82a0a4331ddc90c9078ae5b06ac838572b81f25b5ab94c2f728655c9e68e813515395c9615a82deae470404195572181d65912b8fc53f1cbd030607880c09f8f41a47e383b521395c76107820920795c6e39a8714a0a71104878848705d2414ab8cc43b26e55c5e2f79132ae2b1f8c219846727795c4e23084acae231ebc3ec570f81d249a2b86c055015d5c2e39a8a10ac5b58b401b56398af258e283fc78b20fd5c263c786810fb15c1e2bc85710e25580e10a96028de71e3439a86f2ae0b1484b3f83b2ae071f6432791ba86ff0dfc1cf422f8d2208bab80c06301d25bfe1978824a3ff121419991fea3d347a493455678ca6559a920c77b24821ef2b7ec5a50ef648ec32b92408133071c02180e101321c8470851d1821607dc8e856fb8c8219240db56f5897614b4a99d53309b5589e0269626a2df456c2d2916eadd7114c1c08408a11f423c212441f85ee108c20f81251c521c62b74d6f52dd25baab7cc119023a18e2b7bc64b0bb14d7e1f1935eadeb071cb754ed3838e070476956f3a12a1b4482e56f1867a0a8aae4c7672b9131f66818c7d08a630826f8c5631be15bbe06f8076addb15a42845195a1e211048ca555385620b82a7ac7e32c6e1f627a5d55329e93cfe79f8eba9e733ce47574f458dee1d0279fcf4b03863cfa79ccf3903863d12b75cedf03823b52b74c1c51fc116a6022830d0b52284a43fc85910fd5b9e01d8098adcb044c0b256e38226067ab70c43503d95b7ea5882feadbb15c4319952cadb715c4a9656d9a96245928f4d1e906c15b5e2b3859aa3b30ccc8ec56d5897a156c27956d3818e035c2cd56d1824605eab67c38108155b3604b8c3cad97017c26f8036ad930f3c1e284aaad8f210442a40c1866a0302437ceb31d5a21bc75856c5806a00cc1cb92d6a49307dc9248162ad8741841da9094ad831c2436156bf8ade132428556bda75a13ccb5dc0132d73006493156b78e3e1cb2b5ac5650ab21a4a399c5650e655ace320866d0c715ac60aa83ae8f571eac5a58b490e062cba4cac0e9132a01da401c80322b55a9e1379024ad27154c2c847ab88021becb4987ab0f0e2d1c59786ff16915a4e37d915f169a1f943f38b49168a2c8459786ff168e3cccb49860f16815a4e37d8b49165e1bfc5a386c304de) (ReplayFast.packedGroup 6 0x20242459806a7330cd4c08448b89163b0c16182bd1d665c3c756448bb0265e8c06b80d501d24e6493692691d72145c7568ebb09161bb47e68ec50bee033c75357a3af0a3ab4bd198129147082c10488a2af475fec6ed803f076203a494f88091066608475a82c7078a3b0c75392b110de5e8c7545821842e084c451c8a31d4d607ebd08eb6b03b086410d820f1d4e21bc7555819858e3ababc4c5630aca157c75d97891d8153f62ef84f6819f53f410680cf1d55601ebfd8ddaa9fb5fecc0380871d520824a7e8eaab00f376c75b834129fa3aac104820f1d523b042b29819007e3ab415b980701d23acac0cc20f1d8215941a0806503e647ac0749813b02a3acaa7ec86f25a75e0476140cfaff6086c760856504263aa404381f301ae376c07380cf29f921bec0a886e91474794754486fb0323b146ed80e71d6e07cc06b80d51d660ccc242981b0762228c90087b50966220422a92d308060c046f987411d621bb42038ebb10de3aa4c0982151d81606e6ed8eb7090a0ccc07397851d5a00fc8f483031d62441c8778ebb0d961c449d28ebcb033376c0738eb7302a3acc3a5895110fa5e149119817a4d23ab2c0ac2bf1d69228e073848511461162c09c0e703e6145c2ef856110460ccc15b8eb2b0231d2c1b35807810e07ccc039264a9fb57a4c088eba819f035c06380cf06760d0419a8eb11d6e3acca7e8217057e065ac08c0872aa249942ed8041301f3f3475c532fa4c6285e48b8007142d4bbe0388f4901b651941968351068e3ac47578eb304ba4bbc14f886d114a4cba865c33f0aa215d42b4856f0e623b0475f8ebd0a3e03acbc3865b0b29393607591c084d3099c75882611d5a00b401382690dda39348658eba84d3099c75882611d5a176c01a802d004e142c75d85df1d8215e499d87d3043609a471997cd020d142e2bb850ab01b0cec762832f1d66393413458098a2e02fc059832d00de3d2425e98090d9643bc15a848b1d6200c4756832f007e3acc03b8809116e13c42ed980b1d4e177c134933b1d81602e10b817ab01302cc9d29807807e5f7ac02c33306823acc76281050ada4a5a4d5c5170da226aac01c16303ee064c75552c582024b12c00c553097614b2bffc2c31d655ff616082c91d66247c76157fb858a3ad2bfcc2d91d694cb69968168afef1474bfac50509863ae2977cf490da21b3c75d92ef1d890f7e762874d0ab203c4365832d01b2176c1ef8ea700ca080c1528eaf06963ac4a56890b0e621edcbf9c5ef1d810a961018065076a25dc906922110ce00541524977801e00444bb514f8e9a03c41968351069a3abc758978f1d5a3d9c8a797a687bf13fc1ef57f181120974a9e57e9865a0d141a38eaf1d6e09741da951f854a20e4a8f4f078e9a3c1abe3c1f703f2579e75383cf1d6d393604486ed1d7601a43708ec301ba032c06380c9018639346ed80ff01f601ac75f8eab1d6615543aa832f06065f1c8e24e4d8dda3aec3708ec301ba00fc28b8077101248a4726944b1d6539360828ebf1c9a15542ac8ebb0dda3b12726c1011d56041475f80dd0196031c41988b7007e1b2c04495e71d76145472689292f62176c00b880f10b25fa405d833906763adc76286eb2fda3a9c2ef81631d820ec43e98e130d16120cbf7c68f04615fb61e7817b02425752bf4c06323da245c75381f503f23aa475b83cf2889579e0828ebf007e1b9c761851f2f621b2c404881123c62484a9f8eaf0dda1b9c7628ec30a3e1d24382553f84b20cdc14f51d3a3a601da134c0fd1bb600fc0808eab020a3afc06e80c903ee5fa475782690aa61554af38ebd1d760ad4b5f83b10bb654fc94f426981ba03f46ed81051d7e040475597e91d5e07dc01f808901960324bf68ebb04d20ad41d8929f23da202419c88331d6e05a41e483d10bb6543abf6c1011d5603f46ed81f70112018c0828ebf01ba1454a3b85df26f23b044049223122e5f4419d8eb72fd74c9c762426981ba03f46ed81051d7e040475597e91d5e09a401a80cb2ede142aaf3c5530aaa155c75e8ebb1d82579cb5f57e9811207dc19b936123da518c1d885570ab23ad475b8ec11d8a5f9e2498e12a5c30cbc18191e925c20baabdac5db0bbe5ed20c1c20503f63a9c75581832f7a376abf2c351006204943b695a50f260ad288dc55722355d5e10d87d30e225d5c34657e38836232413397e31c42546c38957e387925f861e8876ca69b4d3475a57df9d6a0ae4756578daf1a3ab245fc8bd117e44fc8e681652fbb005414f57db8d961d02035c06b01fa036abecc5150d423afabebc4032fab06fc0da57d383f20ccc48b57d181120ce490657cf816a02f42aa85530aae156475d8ebd1d823b1404996bf2c725e2c759529986620cdc75992991d615f362b687d30d421a2aa28d2d728a15f2e0379269253e3ab401c8261008200dc96b8eb8af933ad41e28ea6af8f07dcbdf57c5879e3ababe1c5132f835dec76157bf830e3a9abded7ab1d6603c401f8077101222dcbc18ec50af215cc7608ebd2d0e177cbddc1851d4d5ee61818eb0af6f03eca3a8ddb2f5600fcbd857b582f63a9a865d33b21954af62b092bd1d815ece00a829caf6303ac03b57af85ae3ad2bd6c0f10eaa1652bd5c5152f5306446ed57a786060d8abd2d50f1d755e8e1048eaaaf430f0475a579fa2663aea188c0cb069a))))) (q (q (q (ReplayFast.packedGroup 6 0x112436b95612f195d46bd58df11bb5390e2018e42ad731f343b655a5804a00ac03c80dd04d2036c2b68ebea96306147554e21ad7213e23fac5632ffa376cbc1851505861fd43668ec28ddf1bbc3b6450b857a3ab2035c031065a01aca588ec51c420ad42858ea70242048cb0c450b80560cb4012807929623b14018806b1c420ad439b80db0e6a142c75d80bb02125694040964b80f21a740b28ec10bb61a2c35286a1302a041aad2c02b065a009403c94b11d8a00c40358e21056a1cdc06d86e11d861b2c2858ebb017e02cc41e913f1182203ca9f851309e6002403b975b1bb554fe75f80ff1bb6145c9364e2180d660547598333303d142e035850b29623b12285c0330062388437683910a1552c6a58806a8a17569428552c1804a00ac07f92c0a9630cd4c0951bd9c863af2423c16b22825a1a301c5152f86376a035ceaf066e3ac419e8eb700d6106c019802b004a007c1c991bd067e3b140188079108e3b0494c85bd1e3e180c09452998fa65d5c2e0868c908f3abc19b8eb1067e3b143888ebd067a3adc035841b1d52100c1988eb3005646f40128e371d56446c75f80bf01760424348861d1c86211c469890d0a6214bc33084bd28fa0dce2ed8fcd1d7501ae75783311d6601e4015832d237a01ac6ed833d1d6e009471b8eab01b6446c75f83371d620cfc76280bf016600cc018916506e611dc9eb83912b4a1f4c86587351d82048c2858ea72c963aea8dec0251d5e446c75f83311d660cf475b833f1d8a02cc196810900f215e476091bd253212048ee847d07620e44755848309261a44aeb83d324923a9a94cc33f1d8a15cc75e85771d7612f42bc8ec1066e3ac419e8eb7017e0424201841b1d521874ba88e42a37b0cfc39d8ec4a2370cfc76280790ada4a62865c7cf0ed917f60fd911a805b1b3c19f829f10da238c45290ca804f1b2c3918035006201e413480271d4e05ec2fe85010f2652c489a91bd271e3ac47568eaf05b6376cbea953e804f1b2c01382ab1d5d009e013826904aa00b403c833f2f8a02240458eb11d7a0d0c131856f1d5a01ac6ed9805853e5f568f1880924d15f1619f855904d209549314027805a009c10281f704063b047558eb70aea38daa8fc33f0bbe1b5ca8f57c180ca019cbe28ea6af5f15642b1855f1d7e3aec75e809312610f063da8eab03ee0ec406e80c31d6601e403981071d6a0f0475b9805090a116444f92230572605a03ac1f702120014a3097d500e95d96101806504d220240078917067a0cccc098eaeab071b2c37689291d75559601f922d856e3ab24ecc559068248324a5c3492459228eac184f0819f47344db407990de01e4b698ebf04d2252c75d80cf1d5e035c28d851f1d723b0c3438fcd1bba1b2c36f85db0bee3b047628ea72f460cfc15295511d6e084c7544079ada63afc03c85531d7a155c760894b2e2e3aea03cc07910df5e5c6ed4079ada63afc13480cf1d5e01e40438003001e3aa410882131d4e3adc4ec86ba80f3228c75596d31d7e09a403c8ec310de3b04936881311c64cae3a78e2a80f3228c75596d31d7e09a44a58ebb019e3abc06b95651d8a1b7c3438eb900f20cf419b8eb71d62086c3888ec12c8a3e34348932a8537238c2c74079ada63afc134829b019e3abc0f98078aacb5b4c75f82690536033c75781f32ec9228eb698ebf04d20a6c0678eaf03e60644104820d1bb63aa475b8087067a01e2134c0eb01de09a214dc6cb0536376c0c88eab12963aecb698ebf019e3abc06b85050a12504426184cb0bb63af4045947d02ea3a9cab28eb70426086c754863f1d821874687429b8d96252c75d81f301ae0a6c282941109863af475c808b2f5d0a6e0678eaf067a0a6c75b88a330415efe044808b0a4a3ac2bd7c0412381252e0678eaf12963a9c10b8eb7067a5b4c75f820b1d5603bcbd78ddb0a2a15543f786d71d8a5b4c75f894b1d4e082c75580ef0aaa0844754808703e6033c7578067042e3adc19e82191d821a44bd78ddb0a2a209448480d701aa1b2c3a087b50cc6186c30e8ebd238254b40208eb8af5f252cbdf57a98a1a4ce24a5d6d31d7e15540678eaf03e6252c75580ef2f52177c760821b042a3adc7549461067a0ed404391f0af535b4c75f894b1d5603bc2aa97af1d6e084c7549551019e3abc1988eb32da63afc4a58eab0aaa03bca3b97a8af5f5b4c75f894b1d56155407794771bb6033c757833d054a1b44be0494bada63afc2aa80cf1d5e0644104820f041a376c7548ec11d6e03ac2ef894aaf535ebc6ed57a38ac25e8c75d577baef6376abd1c5650aba3b1475e84c909d15c3e9388eaa91474754936486f819e3abc0f9821904363a9c32ed4631d6d14963888ebc8917504475e40cfb026033c224c0ed01d209a6bd48eaa819f5c3c0f98eb5058a0b1c15c8ddb1d863ab4031848b303a2044760888104d23adc19994a11d7a033c753820b1d5612144e793991d621c4476240cf9d6a0b141348eb70666376c245881111020b1c761981d1d82488c03197a305723ab4b87883f1066033c4378ec51d560824224946106c21a741818ebb220e3ac2134d70f10665e8c0f982170426149475394611d76033c0b28ec504d23882224c1f30416082410688a31d4e3aa4a308eb7089211040b2808703421974906452583e6085c109821b1d4e51842928ec0ae1f) (q (ReplayFast.packedGroup 6 0x24344108841021246f43da86670c3a14928dec07909021c4420191bca4ef00ac0128033003e00c43e98e130902123c1c98f1f25321092725d77f1d4e1bc47578a17076a3adc1d88eb312920c7c762819906223aec019801f004a00ac03c85610ab63b0475e87d31c771c44323c4810726191a50bceb312921bc475783111d765dfc7538025005601e44bb8eb7142e15442aa92bd01b651d46ed892b1d55285e75989771d6e112418f8ec52efe3a9c0fe808706223aec03581092442177c4c7d3271d8125de4a484490de23abc4bb83111d765dfc7538025005601e42a8855501b63afc07f94751bb637bc755494988920c7c76286f11d5e5dfc75381fd06223aec035810900f20d541a78eb71d620ed420397c312ee06842b085550c363b0475f873d0d4248aa18fc6f11d5e5dfc75381fd06223aec03586d70ac6263c18f8eb30892392c1da95611d6d0c7e4c780d906223aec3788eaf0dae5dfc75381fd021201e41a183471d623adc12e97e9080e0ed4a8f85db1292392c760886504d2210475f831f0341263e1888ebb0de23abc36b977f1d4e0424012802b00f2263c50b80dd04d2112443780db1d7e3acc1da856b0ace3adc75a8ec11d7a124c9808e3a942f0c4475d85630de23abcbbf8ea703fa021c032806b104e473493b8eb32eb6018450b8ddaa4ef5dfc75386f11d5e3ad41888ebb0ac607f4035808700ca209c8e686d7059654e47564e4b86223aec2b1977f1d4e07f403580870de23abc36b91f2931f0c4475d85630de23abc36b977f1d4e07f4043806b076247cc437c3111d765dfc7538109004a00ac03c80dd04d2036c75f856b0ace3b047258ebc8de30c4475d977f1d4e0424012802b006201e4378886f01ba09a42248ebf1d660d1494b894b257e0ad42b38ec51d820ec41618ebd1d861b34725486f83321bc4437977f1d4e07f404383111d7601ac4c78ec51d6a0b1c1628ec31bb61b3493b52c18ad61a84342498f810e5dfc75381fd00d601940cc86f110de209489f810900620d4c15a83b102c521be1888ebb2efe3a9c012802b006201e42a885630ac215547628ec11d7e0d4cb1d92bf056a036c1c880ff0252376c2e085bd078256123fac7d32b091bc60cc977f06221fd4bc086f08feb1fd475f819910de0d444c7977f1d4e07f404383111d7601940358109004a00ac03c86e10ada3b0c06d953f01fe202441989170ac2592c3e98ec08feb0ac4c0a8eb3033221bc1a8898f0d965dfc75381fd010e0c4475d806500d615543fa882710523b1444088c10dc23b0c289875529fa0d9c76084831c25263e188977f0892569475982c30de121be43792d292ef5dfc753808703fa042403591f090df06641888ebb2efe3a9c012802b00f21bec37883532b4a21bc2a8855501b63afca3a953f020a03fc75588091d6620cc8f283b1303521bebbf831103321bec37883532b4a1b2cbbf8ea703fa021c1888ebb00d63ad416292771bb51bc6b1486f086235dfc753806500d625dc99686cb10de0c4475786ed0dce3b14761898f1d52021c0fe92c1104e220448593171d6e6054759874b2732112c3985317aefe3a9c032886f265a0c44757898f1d5207f403580872582209c48586e71d861bb476286cb00f25de439652c1a65a0c4475782af004a00ac03c80dd04d2036c2b48ebe931f049409386ee86235dfc7538033062208147608575262d0c46019802b004a007cbbf8ea712ee0ed475b806b265a1b2c4379561076201e475a898f1d66124c23b839312623afc1348f6f1d6250f47548129010e16f493182571d5a0c44281498faefe3a9c9608ddb265a1b2c0358109006611244c785772c8644fcc11498f80d61124437932d0d963dbc758977f1d4e25dc1da8eb72ac20ec476297931d865fc4a6a898f010e120cbcd57f1a65a1b8c7628977076200cc00f8025005600c403c874d1d7e444c78f8481252a165a4c7c44929aa0d9c008898f10f955861a3834d1d663ac42248f6ea58325dcbbf8ea7304a5fec03c932d10de5dfc75381911d5607dcbf892c11d7e09a43658eb505ae0b4416e8eb31d5a3b0cab09793010e3b1475486e922f15fc63658347055e0d347598eaf1d621124bf858259d6e0ed4bfdd7fb1d5d21be43780b5017a154499686cb2efe3a9c03581090066140c2ed8165227e590c75786ed2f123b12c11c1650bb6140a99ed77f1d4e0094015807926794cb6019932d0a09608689f880f00f54cf699e81051d6e4a5c1da8eaeafd71d34bf552fd80824bf4a8d8ebcb03f106c758555180d643bc758808923814cb6bbf8ea700d604242a885750ade15a47608ebd1d7e08140458269117600cc2ed850692ef25dc2ba8ec12efe3a9c2a882050ad23afc134810900d615bc75e808b23e125debbf8ea700d600cc03c85030a0a176c36589771d7e55446ed819125823aac0fb82af265a3abaaa8d81f1d6600cc28185bd0bb61414bbf8ea7021217bc760820502d644fc22486cb2efe3a9c03596431d5e1bbc37681251d8a3aa42b29550b03f25dc75f8025005601e4082894b103e1c524bbc0330a065fcc13480330a0a1b2c28185bd0bb65dfc753806b021208142ab9221010e25dc7548eaf024a1bbab44d6891d85607603b80070539604641c89b6afab605475757c58aea15bc760861d1d795f0e421886704ba5e361da829caeb7) (ReplayFast.packedGroup 6 0x5dec761445b92ee3adc2ed82b91d82116c45f8ec52f7e15e43e997db129925de1888ebb2efe3a9c2ed82d71d5e019403583b5117e3b14bdf920d2446219c4a686d109de3b0c416981d11a63ab24a6c06b05ae47cc75748d385aa376a45fc45b05ae3abc1888ebb00d61b5c8f986f186223aec16b8eaf0dae1c8c15c8ec1063e3aa4012802b00f2022c4ff8ebd0ae218cc06d8f852b09116e16b8eaf05723b0418f8ea906223aec03c80d908b602240458eb11d7a0d3c3198ec50d1a1b5c7c289fe88b70b5c757977f1d4e0194035920d10ce116c762834f23923ac222dc3111d7601ac36b82a285af0ae476082d706963ac4044806b068a3acc224977f1d4e01941a88eb7040620a446985bd122e214c06c810900f2116c75584851176080c2ed97ef0d0916f618f8ea906223aec30d8633129a3af222dc2d706963ac4044806b068a3acc224977f1d4e01941a88eb7040620a446980d905723b0418f8ea906223aec22d85db0d4a208c8958ebd0c36253222dc2d7068a3acc224977f1d4e0d4475b820306963ac4044845a85af0ae4760831f1d52049c092977f1d4e01ac0848025005600c403c82bf0b7a0b5c76296192f7e15e415a80db076248840fb82031d563adc3e997e52b0a1a2c0d9825108f90b5e16b86f11bb60c4475d98152f0516f616b82b91d820afc18f8ea9024e0494bbf8ea700d6042401885bd1bb6064475581f70de23b14b0c97bf056a0ec48f846f186225ff475d45bd86223aecbbf8ea70bb60b5c15c8ec1057e0c7c754806b021200c437885bd03ee080c7558eb70d4a21bc76288bf0d0606cc8ee9782917f0ae4760831f1d52049c09287d10ed921be2bc96b6904715c4b9746f185723b0418f8ea90066022c75e86678ae2191e31985388b7b01948f8882924ca0ec44608009056a1b2c49442d785723b0415f831f1d520c4475d977f1d4e01940358025005601e475f93a10ad63aac06d81f701fe376c16b85db0d421a143198ebd0116245c9328809008200fca9f8eb91d5a1afc76142d785723b0418f8ea906223aecbbf8ea700d6042445d88230116144475e8eb90c66445215fc025005601e406e826901b615ac75f42b985ae3abc15c844930250ae618f8ea90c9e0ae415f83b100620b5c7578351056a049c0929619058a3ac4044864688b701ac2de42c5a87a4ec43f1950a857f0b5c75782b906a25dfc753820506223aec2ef831f1d52049c092806b021200c4989883d11820afc910801309f21b2cbf082b4857f0c4475d84492b4a21bc75982c51d890ae616b8eaf06223aec012802b00f20ae415f80dd04d2112475f8eb312960d14762886f058b1b341618ec2857f3adc15f83111d760424bbf8ea705724c4c41e88c1106e0b5c75782050bbe0c7c754812500ca01ac01892212fa2004c75884f906961b2cbdf82b51d8a0f6c9fa87910f6e287215fc2b906223aec084977f1d4e4c4c41e88c105ae3abc10285df00d60afc22d8eb309e21124009922085730b5c757977f1d4e08141888ebb0bbe01ac1d898151d663ad422482c50572116c6ed8ead007e01dc409955123822304365957088b70b1c1628ec30a2e376a16bc45b1d561bc475983111d7625dc76286d72efe3a9c0358eb50cce039c16b4667840a177c292445b8de23acc1888ebb12ee3b1436b88bf2efe3a9c03c845b0cce21bc1d883b5269a3ada45fc3111d765dfc753810906860d1c7588eb7076a6044989445b92ee3b143788eb306223aecbbf8ea70212100c45f83471d6e0ed422d92cf262522fe1888ebb12ee3b1436b977f1d4e08142ef831f1d5201ac012866704d23afc8fc8ebd117e25024bbc6f11d665dfc753820506223aec2ef806b02120d24ad297bf11750b5e16b8dda92931b5c29246f18892199ebbf8ea7040a0c4475d85df00d6149436b8ec52f7e191ebbf8ea700d608141888ebb0bbe16f608488ba8a4b4eb4b5d84f8863f0c4475d977f1d4e0194035808703fa1bc475786671d66149422486cb063e3b042ef856110522304710431f92ee3adc01586671d66252401280790892191c06d831f1d8a1bc4757977f03320c4475d8ea70066007c3e985bd0ab6155495e8ebd28ea376c755892b076238ea2dec31f1d8a25dc75b87d30056199c7598949004a01e4224864701b65dfc75381fd010e0664032806b021200cc00f88211082285c1d8848108060e4c0d081290c3616f4ac24a17810e1bc4757977f1d4e07f43338eb308921494365806b23e525de3338eb30de23abcbbf8ea7076a25da333c31f1d8a1bc4757977f1d4e07f404383111d7601ac0848025005601e41a495a50c8e036c0828ebf0aaa3ad4af491f11d820ec41da97e71d6d191e18f8ec52efe3a9c0fe808706223aec032806b0aa215cc2bc856d10523af47608ebf1182191a292c31f1d8a5dfc75381fd010e0c4475d806500d63acc2248e4b1052230429285730af215b475e8ec11d7e191e25e85df0c0613c2292ceb308925dfc75381fd00d6021c0328e4b105224343788eaf142e3ad41da8eb70762252418f8ec5033258a4019801f004a00ac03c92771d82149432383111d765dfc75385df03fa00cc3da86670c36187429c8ebc8a4b0c4475d977f1d4e01e40cc9629063e3b147598949142e0ec43788eaf076a3adc75a92771d82177c22481fd00d6021c0328e4b1052))) (q (ReplayFast.packedGroup 6 0x1fba45fd797063e376a134cf492f2e376c03c80b506923afc06d82690a3e15dc2b98ebb113f3af494288c110265e5c7234827866a483203ac07503691bc69d884aa8d13155428692f28c073aec75786031d5a1a247629795123e22fa301c33100d209a42a8802500f25e3c76285730af23af4760808b097a180c37296bd104e245c90686d1239a20249058ec309e25ed41d8981d11a51b960fd82052f763aaa344c33106ae15cc75e85791d82180c04582690aa25e5c6ed803f2f7a4704300c1fb1d55060e1ab8ec50ae63af42bc8ec1011601a4134855104c2099c7568eb1065e060c4138877289516f67598755089216f413082671d5a21ec75845bd8ade3af42ba8ec10aee3b142248025056a1154c0383c58a3e0f1222ac205040e579a1e2c06301160cd42a88f07238251f401c84c3226d01d6201845480c35f1c10f83b11d66112401280792f423adc24285bd00c23ad41e283c7077e3a9cbe58075296916f675b8eb1011e3aa48858407137e0f561f684aa80c35f1c1d88449004a100c1c68455113e12cc91192012f960f547534019a3c622dc0308019289113e62bd833108921b2cbc386011d7912fe76186df1d89116e76183431d663ad427c82c71d5e0b4c07f8ddb1d5a00fc198845b1d5611242b685bd0c523aec25f8077101248a40c4944b1d4e3ac48f686478e22022c75e46298dbe1a1c36344bf8662112431484ef03123a9c8f69269001e12fa314c25706621124c0245bdaf463b0403581891d4d13e675a8ec330323b0c1a18eb31d6a0b741698ddb1d5a00fc198845b1d5615b4012859f0d1e1a8476097a303f606247538def23da258c75b8089010e06fc7588497a92e3aa222dc1030ada49c21e0c4c309d10d0ebfc8ec2863f039c188ceab05af064c75a42bf8a2e22f4460913f10261a74002807a854b376c0738eab04d23afc06e80d924e1075691482a503aa3ac2152c55f2ffe099c048808b004a0d5c22482a5057a43bc1e797c11d4e245c0fe8ea90573525ca1d977506550a961a8806f116e022c03c86cb0dce1b9475d8069097a13e448b84f30bb65fb4753894103ee3b0475597ab27423afa0ead7ff2896142a0b5c1fb2941033e2428230816b04144a5406b9d56376c05a80bd017e033c037806b1d5e3acc75a816b1d6e5f9c1d891d682d702d405e806f02c3518c75740cf9e9201e40678349257d01ae01580b5017a009403c806f00e23abc75d892b1bde156c00e83b11d6e3af49368e130fa6203c241806b09022164a308ea9080608c43478160819f3aac6ed8eb30056154403c80db019e3abc0b581d507821a842a880790d161a24a8283bf1d69075675b84851bb602d405f981b2f0a3b0c75686e123d243bcbdc416b9d56376c0678eaf0aa21f4c350816b09823af42ad8ebb0dda4c3a0b5c0790fa600aca308ea902c2100cbd08480819f00ac05a80bd017e01e44958def1d6a0ec475b87d31c26120424184970806033ca308ea902c21a3c118932710b21b2cb2141618fa602f42a8868b138e176c30d81d5125d033e3e98025083201ac75e855b1d76033c4e386292a19033eb0b93271bfa4dda035c4c12c2e38a2015c35306aa3abc6f78eb6804b0c4475d831f1d52049409380250ac615842ad85551d8a3b0475e8ebf0eda1f3435084c0804b0c7c754977f1d4e01ac0848025005601e415c8ec102c2033c0b58ec52f7e15e406d82a51d7e51d49638eab0f523aca152c0cf05723b040b58ec52f7e0afc0b0977f1d4e01ac08482a51d5607dc45d42a5819e0ae476082bf06223aec0c897ab1bb60a94460881324d90a961888ebb2f5605ac76282b91d8205842bc831f1d5200ccb4386471d7905ae06782b91d82009418f8ea902d63acc9638ebf06223aec16b8eaf0dae0afc0b0977f1d4e01ac29281f71d560644ba8416b86223aec16b8eaf0dae0ae476080cf057e0584bbf8ea700d60094015852503ee3aac0c893a11bb65e5475f40cf82c20b5c75783111d765dfc753806b08b6033c2de8ec50dae0a9475b8347069a3acc758914f1ece3afc43688c1294a5ddc75e91151d71033e06c816105ae3abc15c8ec106223aecbbf8ea7021202c413484491d7e3acc99e8349068605ac7628eb110761b5c06745bd82c20b5c757977f1d4e01ac0848355069e3adc7588203076a4aaa22dc16105ae3abc15c8ec1063e3aa4bbf8ea700d604243198ebd0116116c2de8ec506aa3adc101928e8b7b0c7c75482b91d8218cc75e861b02c20b5c75783111d761b5c93f445b81b2058415c8ec12efe3a9c08480b104d2112475f8eb3267a05ac41a88cd0b79058616b8eaf05723b041888ebb00f2176c0b0826908920afc75f8eb301b21a8499e834906861a147628eb10dae26dcab685bc82c30c4475d977f1d4e176c16b8eaf05723b0418f8ea902120094015845b03ee080c0b08eab1d6e0644352886f1bb6208c7628ebd0dae12f437893a11d7e24a445e913f30063ad2378c6a501920364719912b08d206a4732445b85ae3abc1888ebb12ee3adc22d8347069a0d547598eb11d8a022412e939e88b7176c22d97bf0de23b1222dd77f1d4e0b5c757845b076225dc75b83111d760194035920d2446253416b8eaf063e3aa4bbf8ea700ca01ac0188f6f24c63ac412b841b287650f475694850602120c8e38eb2929b1b44277926d117f) (q (ReplayFast.packedGroup 6 0x2475d801903063abc19897971bb6112400a8eb90082146c8e0936b01161b2c245401581823ac4048806d1d7e00ac0048ebb00e200640c18eaf06625e5c6ed844900c601e42618015241a022c75e856f28ca036c75b834f03420f7c89941a180123aec0458ebd0ade1a1a00ac0c11d6202440368ebf00123aec038801900f20054282946501b6140c75b834f07bd005643397971bb6018c00c84490056060c757833100123aec2b78ebd0116208442085751d82528443c806d1d7e15dc762874d06ce120c06c80c11d6201e41528eb705561ed423f93d70762100c20d829d1d520054be281a0855700640c18eaf06621124bcb8ddb00c600ac0048ebb0ade3af40458829114a01b475f85771d8a1d3439742a58032060c757833108925e5c6ed806300123aec2b78ebd0aea3b04a50887900da3afc2bb8ec50e9a254418840c180da3afc01580091d7600640c18eaf06625e5c6ed844900c601e4044825d1ede52b490686cb10ee242c91197211d72130ca9885051d8a03643a680c105de1cbc241844726063ada03ec1f71d5501b600494871d7500aebbf8ea70aa2002475d807100325e5c6ed80792f123b140368ec10aae157475f8ebd23f600acb87406daf123b14bbf8ea7017a002475d801908925e5c6ee85ef1d7201b475f806b2f165222036d7971bb602f40048ebb0032060c75785530a363af427c96be8013002405e977f054900260128079001201b41d8807d1d4e05ec2f981850c023b0203ec00903ee0c42036c1831d5e01f475f806d2f2e376c00c8331001211243f785111d724d84756977d1d5606147538205224a3b02004c1831d5e01f475f806d00320cc4bcb8ddb0892009403c82a50012176c0bd83b12f3101b636b82aa80130a9403682b30ab6158475e80091d810ace03e8ebf0032060c7578331089214944a482ab8da2116c762400980fa3afc2b597971bb601e48fd80092fb21662004c07d1d7e00640c18eaf06625e5c6ed84491be23b1422d834f0da23ac47b3886d23c6230440484f5001259ca152c07d1d7e00640c18eaf06625e5c6ed84491d4e3ad415286cb05563b1422d88d30ac23b040c9806a855700640c18eaf1d4e01f475f83310892158c4a485df2d023b02152c01903063abc19897971bb6112403182a51d8a1b5c2b189ff265d0a96753807d1d7e00640c18eaf2f2e376c22d856d0da2145c4ff8a0324aa3b0403586a90b3101f6272801903063abc19897971bb6112403c97950c0614542aa8ec50fde1b2c1528eb101220d3c06d806d1d4e0aac323807c8557080c1598eb6854b060c75797971bb600641988555089214543f786cb2f2a3b142728603054a3adc1aa82ab05663a9c9ac808f1d5207d4a5842b3840a263a155c1831d5e02242aa97971bb6145400c8331089201f6031807c854b060c75780890aaa5e5c6ed851500320cc4224806300fa080c49241d5a452512a0c1c18306963ac41a98ec500321124bc08ec30e965e1443d8eac830701bc03c81831d7e47ec75e82a503aa3aea152c1831d7e01bc03c8569054907560c18ebf00de01e40ea8ec10ad60a967a480da83ab060c75f80192f2e376c0ea85171d86116c76286e5066a1124bcb8ddb00c64ea440482bd302d07562ad808b03063afc037801908925e5c6ed82a51d86116c762833503aa470401f850a83ab5e5c6ed82071d6e075494e42a580325e5c6ed80791e92036c2b68ec50d9a0cd4372925a830701bc00c83572f2e376c03c97811d863d2428f80db054a16f475d891f1d8a060c2bc8573056a3b0475e83b108aa5f242ef88472d0e0014460881304e90a96bcb8ddb1d860064224802500f20acc75d86ed0aea15bc2808ec51d823af415882ab02f60a941e242b38d965e5c6ed851f0032112448f8ec50ae6227a152c2051d4d006600c8eb284eb1454bd8401980320d0a134c57b0a363e3425d802daf62172c404402784ea21844084019afaa00647a480790d9e1b447628ebb06924bb200cd7971bb6009c036806f00e23a9c18f8eaf1d76145c016826913720ed475b8eb505963ab412b803f00ee202445b91e300320a7c76280bf2fce53f47604269804e5e5c6ed80711d76145c0378eaf063e0ec41348ead05963ad2016d7971bb6009c0388ebb0a2e01bc757806d063e1becbac802d07621e541ee82cb1d5a09a6150803f23a500b675a8027005a01c403786fb0dea5e5c6ed8ebb0a2e01b475397e71d82158415f94fc805b5e5c6ed806f1d5e01b418f8ea70caa3ada013c2691d8a3d2437d97971bb601e445f80271d5e1bd4016881f01b63ac4152834701123d9c75b886723c6202493697971bb6147475c8ddd2f1239447604027917e09a47628f492f2e376c03c9297004e3aec15b8ead063e13da013c3451e92009403c893109fa3afc3828039226e0acc0134705af2e376c1a28f4900f224c475f851f0e925ec440889210e0922fe45f97d489ef5e5c6ed8517007e15440128079274a01dc75e88090ae222dc76084f729fa5f24bda48bf84d23b147a497971bb601e419f802d103e036c75882a51ece478c40488bf1d76158c46948bfaf2e376cbfb97971bb601dc02097f4805b0cfc7a497971bb601e406c8551117e234c75d89310aea15bc75f8ec11d7a1d2428f9787005a0804103825d1d523adc758841b290a095c75648d38a2e) (ReplayFast.packedGroup 6 0x3acc030800901ba032403c926910122044914888100d63ac44e781611d6d01ae40888811012232c00c8eb300c2003c00a8ebb0012037487791070d961b9c7628ec30e964e644a884831d6e566c3da872a8033018400780bd2efe3a9c00480dd01925e5c6ed8079020a5ebc75f8ec50aae00647608eaf1d6a5f9c32e4061801e02f4bbf8ea700120374bcb8ddb076201848eb8eae80c30ec400a8ebb017a5dfc753800901ba5e5c6ed97851d5a006475f9475020a3aac9348075240201844049461110220cc0b485db25463b0c0358ec500db1bb4a44406b8012006475f81051d6651d475580151d761d2c2b289511d825f8c75b4019802a3aec2ab85591d823b143769442802b5dfc75380092f2e15542b185611d7e51d4008cec500d63b02007d77f1d4e02dc03e80b704d2202445b92292efe3a9c1028ec103fa3aa4008806d1d5e003c00a8eb3004a060c1e483d103423aec00c8ead28963ac413382b880330024a3a80c501865e5c6ed802500323ae428d84b909e2176cbc1886f1d890686004977f1d4e081476081fd1d52510c9d186ee8307002405b8269101248a4bbf8ea703fa3aa4008806d1d5e003c00a8eb301ba0324bcb8ddb004a01e40c18eb102c25f7a0c1d497048a50f20b0c25925c102de008806d1d5e003c00a8eb32efe3a9c00480dd2f2e376c03191eb00720014020803f23e23ae475683b10305003ebbf8ea70012037406497971bb6009403c80890116021c05b8003001e3ac475e8ea9253e099c20d9497101250ec88188330c5a058cbb98491264101b6008977f1d4e002406e80c92f2e376c012807905463ab412b81a11012203c91491e310b20a741d88eb500da3acc9708eb102c2120c24a8eab03ee3b2c8f681bf010e125a0b0d7971bb601e41518ead04ae002406e80c90022068440491e3053a0ec4914806d1d664b84758829f2efe3a9c0b0943d138207f475442a3801203740368eb30546120c40681a180120374bcb8ddb253e09a400181a0854701b475980112efe3a9c00480c92f2e376c03c8161034207f410281f71d523b04755947504d220248f182a31d765e547628e130fa60ec423e91c9303d0a8e004977f1d4e07dc7559475040a3b040fe8ea90022032c06280c32f2e376c01293a305460a9475c92fd0eaa1d3425f97ea854b017c261803704aa44d414f85ff0d964c12151c0092efe3a9c0fb8eab28ea081476097971bb6146c6ee8eb884d30024bbf8ea703ee3aaca3a82051d820374bcb8ddb2c8a49b475c97ab1bba3aea0d0c06d1d665dfc753800901ba032cbcb8ddb00c6245c90691eb1efe202443380070bb649b414f84ef0d96142475d4161aefe3a9c00480dd2f2e376c0448087016e3ac4754897923ad01b6008977f1d4e002406e97971bb6040475581f723ae3ad41d88493002a0224043979c802b5dfc753800902023aac0fb81051d7e037406597971bb6018c48b91eb10120014020926d11763ae428a837280235dfc753800901ba5e5c6ed8eb704060584c09800901ba5e5c6ed977f1d4e3adc1018161002a5dfc7538eb704065e5c6ed8063001203740088917101200ac75c806d007200fc756818384c2002406480c501865e5c6ed8025056a1b2c01b95f109863af415e8ebb24b63b0a036d77f1d4e3adc10197971bb6018c00480dd002247aa015d7971bb6010403640119d6e5dfc7538003002200ac756806d1012478cbc697851d5d01b600480dd2f2e4a7c6ed402b81163af4007977f1d4e3adc004802b1d5601b475783b5105a21a48f1913f10125454bdb85db2f3d01b60048eb7002a00ac75594752f2e376c0448eb10026000c06e90ef0d963ad41638ec30eaa147c03b8809102222dc46588811242560c1b387071d8a1cc47e989ba80575e5c6ed80871d52022c75e800f00065dfc7538203001203740128079090a4a3493481bf1012203c0da8e29113a20cc42c84031d8224bc118865708ad0056bbf8ea71d6e080c00480dd018a5e5c6ed802507620054757802b0112022c0078eb11d7a099c0368eb92d2a01d475640c18d4a208a03ac16323aa49a2036c02b001e000c1d8977f1d4e080c00480dd2f2e376c0368eb3020a3afc28d94b500ed01b601580871d52003c1d8977f1d4e080c00497971bb6009403c806d28ea3aac2428163249620ec0df84b300e901b61d8977f1d4e55a4bcb8ddb10125c82015c3b12efe3a9c101800901ba5e5c6ed8063122e48344048853106e01b401597211d7101b6bbf8ea70406002406e97971bb6018c01280791d7e51d40828eab1d66479424293971d525f5c765402baefe3a9c10197971bb6018c00480dd122e202406580c5018600942bd9815020e3ad41df83c700323ab401f97b723823aec28f968880330984a284015aefe3a9c75b820300120374bcb94631bb500260048ebb002a00642ba86e51d8100660048ebb0032060c757801501823a9c1018eb7005601e40fe8ea9011e01c41028ec126763b149778ec300da3afc3a694651d620cc422481a110222204bd38eb505a63ab2060c0c100da3afc01580091d7600640c18eaf06625e5c6ed802500f205ec1d881a11012478c14e82a3000e1b2cb5f93051d7a09a475c41a1818201b475f80091d765e5c6ed9721301d030600a80091d76030475382052fe5030600485f71d7500560368ebf0056)))) (q (q (ReplayFast.packedGroup 6 0x5794922919a8aff089c2bf49798cae556a4bbc88f0771258e3a29128929b0f9c416494b927a2254b67482d8fc620b24a4c5a31d460b2a397c4350e5d25061138f4a9267169ca658621126304acaa2492b85623a02492c4412d9e0704a3c49218ada02da48fc93307651b1613f86c4923b10cc1b79034921f04d40e448d38b164392187cdc303362b92185c30b061e410243ec08500c6037cabb48658ada167a431c86510ce205c43e8a130e3a218a465c1fb03f2253a464cce5026a2a5233dc67b01b619f4a7a467b8cf61cec7cd48bfab5e14d406d88a58cf2578244fc7350e25227621786450356514a440c121072d21ee38c871310ef0d3c3a04871811221c2408c8111d8e3b22437c29706ae0b82436c2fd04d9211e38789da908b0b7c1a8c35105691e9e3d387b2907316ac29e85470c3e45dc8ad482d905a1f621f2c461105a4ba21dec43f07c90e6e3f184292e2509a61cd95ff021a4c94aff8269289501c67f1895312b2221444a88af229a579498495fe80df41148cd404f888e48ea00ec35504361f4c422884710da007424081ab0e62271a00ec7d3108a21b421a8579003a05843f487b2803b0d5410d87d3108a211c436843503e2046422e95f3003a023c3cb806f264e54141e483bd2d4a57f4027805b05c501be1aa821b0fa62114423886d086a07c408c845d2be618cc464801d1072023c99386df0dba0e3c0a58037099e1c64a1d86bf1dd900761aa821b0fa62114423886d00de01c437d843f0e460072038d543264d01be993807100de1f4c10d83550af221bc34681ab09021e547a2486f80e201bc3c98f44803b00744fa847b13ed21b61aa821b0fa62114423847d0356271c2bc92b690d31554a3b486183ee08b2423c1ed2dc25572422c6450c92271a41cc7d304360d542bc933b28ca023c99f96e1299a1914915482d8fc612bc25696390fad209e8d68953112a23ec8db4823836a06ec10a8636902302547638fa7061a3eca406c095060a3bf23fcd36f0a051fbe07a80ac8e631fa4a86472f87d252e2395d2f50fb11c1e10b835108ed1c168008edd06124022376c44108a63322375c55d28dd1b9613a855513d51aa60f6805503d519be02d805703dd197695396868c8f022c71e462d855246d2301c11d1f6118061f682ad08c6572a2ffc42d05ee452c014902c8b9704640db45bd823208240db45259812306a285cc7f18e113f634a890f0c3d13e632994af0c4113de7eb92cb1ac113d65de8be2897f1c642b9952c8967308c38e8c16892f2c9c6e844959ada35d49028c3c892719bcaf0448b808e03840e1946b033d05361fb814c88b70bdc216832888af5bec92b4455a0f245fc7d5444988624ffa1dfc3c50ee636cc1df8777252631621f2c2e908110f7e21d81ea878b1ddc3ba83c5077e4a546278773252636621e2c3bf0ee21ddc62f8773252636fa1c2c38507ca46d21dfc3bf0ee21ddc62f83ed0ee21dcc6df877718be0ac451187751b3e28843b7870b0dee5a941e285f9051e0b8c02986c4878b1dc43ba8d9f0eee317c3b785f707b90f0e21b828526bd0efe3ba87730e6a36cc3068d9886e72dec5ba858916950d9e049857129150d8e3288dae8697366432b8db2868736d4a9b8dc2863f10a42574311826a464a177c7b1095d0b5e10a952285971d9c3b583da857f0b0c25542b9886a10a40da42b38fce276c48e82c309590aae40a880910f2249cb77858706c50a962f7857502c10a8e09a91af0b9d0a862d5919c853f5bac14ec72305d21c520c1c42f030509a6422819e84cf192c98e41a189a255aa0c1d3d92b3e580c9cd416184361a2a062c2f70e3102fe2179372817b0a2475040b786aa523a03ec0ed104d01e60e391fe80eb042c1da87f880d70ed449a88392de1018621a84b08057187495d40258f5a41d200cc2132c250046077935a801f0164af840098e8215cc38c4005800a004475780091d6e0cccc09400980223abcc0a80190762004475797971bb60b5c00280091d66041c19a832f001e3b147588ebb08b643bcc0486fb0dd6550475e401980223abcbbf8ea72f2e376c16b800500120374012807900323acc0838335065e0ccc0078ec51d623adc75d845b04ce145c936801510124b8c754401980223abc002977f1d4e002400c8eb1301a48b200cc0191d6e0044757977f1d4e5e5c6ed82d700120374012807904ce005475495652561006600481051d7e0044757977f1d4e5e5c6ed8005017e02ec06e9565253e2024bb29568802b106ca4b943b22061914bb940119d6a001419e8eb7067e3b1400480c522363afc1988eb32f2e376c16b8eab01ba004475692691026238c16c8ec30a3e0054bf3932b1d81005600283311d660b64761977f1d4e5e5c6ed800901ba004475692691012478c419833d1d6e02fc05d80cb07620f0c1de8169054226ac2ed86cb2f490046002833105963aca007c00506663adc1978eb1066a3b141988eaf2f42441a002c009018a003c00a8ebb000a51d4be785572fe5001600797970032002408380111d7a3aac00a8ebb2efe3a9c6ed80611d5e0014404883323c644cca0885db0d965f744974011aefe3a9cbcb855f0aba0042002ceab00c23abcbbf8ea72f2e376c00c8009020e003c00a8ebb01ba4a7c01580051d72446435686cb0bb6590c89f892e80c35f7cbcb8ddb0032) (q (ReplayFast.packedGroup 6 0x2e545ea8e1f17a5252e1bc93f11aea359c64b8ab319ae089cb1547898f6210b421d86090b721e240198ecb12831c3ca7c478988762324334864f0f121ec42168f670cf201c428587970b7258bc21989410bf20fbcb0e49418526503a464c7b100e210ec216941b27121e5c05e94fe911f416c544483b9f4a195480748079ffa3bb2364c8c923362a4a285c7b10f5e3ea2038c42d08661ec43d780710cee3b7c4be40718c1209a421d8437085a10cc1808a83182625040388441088e29cca7381351ec2142c15184d10d9101c63068b8f18260c04219842d086e10ec1348609150601c4403883b188a27c43078d8a907710ec3048c13171e01c44038301086610b421b82691506089c533860f13e22b02403cd8d044e2b0a038cb8f1282304c1808433085a10dc21d82690c122a0c30d85db00e2183c4038135044e3d846e8480786fa2b9c5398f61100a43dc984894a80e32e3c4a08c13060210cc2168437087609a43048a830b72186c2ed87b1197e089c1148223107659640cc86390c9e01c4307880714e120ee1808433085a10dc21d82690c122a0c4a0837d1826176c44b893f1076183c8cd8a7090772254454889b12b2225c447916927de45747d5839f090e57bc19f8747107532fe1be861b0bb632fc038864f03f6506c0cc966d112e226c8b4888f12b20e7c9f78fab0aca285265fca6b026a3d843078c64971f0c04219842d086e10ec1348609150625041be8c130b72186c2ed87b1091222a44568885112a24541cf96590332583c31c864f0d2a2e3c09a8add00e229aa5c7cd8d00e231124a0cc13060210cc2168437087609a43048a8312822e44524860d1712089c307898f171d25066098301086610b421b843b04d218245418441128251e44f88a5f044e18345fb4941886e25043078c009283304c1808433085a10dc21d82690c122a0c1c087b10c1e18345fa8a5d044e2504327941b033259c4aff4c13886610dc6098cbf0c1e2eda65fc43704d210cc6098b8117720c04216843b0c122a0c4f8c77d08a61ec440387a10c9e24f4a0d889513e131fe8b5890e984b1c3c73f4c13860210cc2168437087609a43048a8306fa183c6098d09184a2a4c63f8cbf0c9e3dfa65fc4330c1210ec21b8a93184a0df43d8941b033246fcb674c1388660c042168437087609a43048a830f6216e46098a6320b63062609c7770f423d6449e893b1192225487e845324623d2c8c64a83950631dc5c98a75026a183c7b09126950718345418ba514962e745bf844b044e51e43078ba29507183c6098a83026a29e2541cf6119662a0c65f4c139f1a301a541cc1306f61df47a094dd1505304e6038f6118253e366528ca314f63f5464e4e1599422a0409a8ba080e311041c080711c293dbe09a8f6e9eff467c8c6483ba40e20ea76fc78f0fb2084c3954eb1867a0ce482b4863a02e3e84811900b20063b7c198825710c63ac2134c60904d1399e7ce83249bef37347338ae2974f1fdc16f4353a1de0ad41a9871484d3183c38e861b087610b421987b10f5e2e9c6fb8d9119c232847c6837d1f521bec3d18d931e9a24f449d89471f12225487e88af04d137de5d3871d087610b46fb8cbb20b62a026fbcba70e3a10ec6fb8d3f1efe2b8a6fbcba70e3a10ec21684330f621ebc18082891d423e3437d837d0b723ea43639159287e37dc76595f10072416c7a68a9115be2b943b984471f1e1ffc197928284d30df4aff82691f670704af2426986fa111caff924f2abe080413443a1a9860e825d3c71d086e2ff421b871d174e2f6a7d8c447100d3ea62dc867712fa1e3c3ec901f04265d725d3c437087610b421987b11f1a1bec3d1893d1276251444a88e721fa24541448ea10d8e13442e38763174e2ec633b878f1ece53fa5d3c71d176a2e845ff8ba7209257fa5d3c64f0cd22ec48fa8695174e089c5274bb1973a2ec4aaf8bf69f4f583c334968b0d713e3636194f9062d3e1634c91872ca93dfe26b82a29edf089c79b4f678be64e24a0d4f4b83324f8a776c4472cb13b76090980a9d97208c31e4ec9824a06ea2f1c5ab0cbe178a763c65723e93b16229918c9d87182489992610e253b063bb877118ad3afe381858b214d3af65938dc49d77162c2c38d5c9d73050c0a980369d6f1c7c5b349fd83ea27f2490c10312413ad60fa961a9d67086cbe64eb1867a5e32757c1f702d13ab63bd9096883f10b420f4eab81125c02754c0e924d93a9e2ac92ae9d4710d47764c4f81aa313a732c55b2ab1392e29d980090cb04144324e478aaa5ea21e2c68f07891c1e1e787069c7b0fdcba54e3b87ce5c52719c03b2ddd38863c996a49c2f0704b424e1387d25a7a4b5c79b12d5381632193ce8b7b07442de41bd842206f26f7c70f29c1377e07c8f9c9bb7087c87d4d9988e24c2a696c42f2c2134961c895d698e31dd436c4c4f88d253ba4b5c77112d52f8e322908c977b15a49664b759a4a34cc32b8d2c942b2854af74a218e261c642bb8dde943b3ea41724a1781ea3e7224fc0f5093d1bbe2b79411226617ac377913d271d0b5e31982d69407016c8cc49fd81c25d3a4fbc1fd2dc9219e11c84aa8d7720dc43397b30d7527d618296e693d710bc21d95f8939f038c70249c18836031c06495f31f6e0464bb949bf842651924dcc76713f926de10387b729ad26ae70b90aa931f) (ReplayFast.packedGroup 6 0xce629482e90e3108860cd89d513ae0df4b2c840f087e0ce44f186930d2a03bc1108459114220942be8cca8d931e6c21d843708661b22507c6fb1cfd279e44a88fb2cb2188421f89e38c9e194c3ec8ce4900f1b1c360826f0df6201a424c43300e210ec096813510922a3a4bac7a31193232449e4807a08a1e8a2d7cabf0e3a2a9a096ca4b06fa01c421d85af025a04d409789e313ce111c4c78fb123361964403882b044608a449e8947010e067c4ba8895115e479c20496ff249d279e5528ad7141e1c0405e8ae093c710ec09681350b5e01c4525837d100a278c5348a9b0cca1e8c7a6893d04de22541de807108762b443b987a3127a239c54d860d0c121e6c36384d10b8e2b4c2d188911d7e193c27295c693c704b4424c13514960df44248a0e9193239c53b43bd8f5e1cd4a9483bd0e292126332843b15421bf405e8a9e8ccb10ec3818701017a2b7a096c5af0c12292c038843b025a2ae454c882b158619943818abe9057194c7d846658b5e1e8c4a388af128a245449e889514960df47a6804908761824402812d14ce2a641808665087e59642048487021a0964197813b105648a417646658f2e10ec3d79703157d04c63d18945122a1ebc9e496750d2904b62d780710c12292c40287af044e263c0968c431b0a346c3cb81310f464f244a2843f122a517a098c7031b0104b652585af044e263c096813100e210ec3048805086e1ebc180819b16fe10fc22184450cca232461489e713c632fc3cb87d90c9e2a0c424848d172a4eda464c22703362dfc2218703119248e44448885109e245445493b72ba2123407191fc9193089c0cd8b7f088610fc4c7837d0f5e23243d0876f14d6244434a864f0fb2364a535c8952506103a464c22706fa24f44a289471096225448a88af276e103cae8848d04b216a2332c22706fa1e8c7a6893d128e09bc4258895115e4edc207848d012a23222d7c60914961834038843b0b5e19946be819b15751996306860908765c9c0388a4b06fa04d45678665141f1e8c49e88e707663d7c7a646658e0202f456c45af8c1a182421d972700e2292c40285db0f5e201c332843f0b5e04d45358acf15ba1e5c2d387d90c9e188447e9169127e48e43d18a0b84de241637d86c28b5f292c2ed80710c1a04ac304843b2e4e1994221843f100e201421687af157631146c68131025a1e5cb849529037216bc10f848502ee0fb4ae5973d1fd9199640383012cb22dfc44b8899112a24fc42788ff11521e848d984870eb60efc07686210c4a07ec2ae8665120a243440b885b1c5e08b49e380bd1b0d16be18080710c1a10ec6be8a0b141e2aec0cd87af0fb2193c424837d039602545d4848d1152221444a88fb0b5d2ea63d787d90c9e10ec3068abb00e235f40cd8ba9277e225c44c893f11fe18843ad879f0e6a1d443808dc697530d5c174832504de48e4441888b11f2251c310875b0f3e1d446c4484986fa2134424916911f248742d7d2390c42103c2d782592a4d2e561ab864f08762a640388d1b03360df404a8b950d2e24444428895247259042074b958ea6347a541c227115222b442588fb122a4edc311869701ca2a0a5bfd665091129dea4e86c694eb1e5c3ec4a4b8c12292a531c58b0e063baa517ca2f0fb1292e21b842d087638545258437085a1c745ca4a4b949610b4038843b026a29fc2d38a77085a10ec21b8e150e061e8c1448f66949710b421d8433086e29d470a842d087629ec3068c9d044e02f46418c9f0b160e9c7be480596fe1714219842d086e10ec4028a750c1a1ebc525813514c62e72525c071085a10ec21b8a7f14963d048dc4b7f885a10ec4028b7f0c1229ea5bfc433085a10dc21d880514ea18343d78609193a298e11383b121ee51e47e98945087e298c48a97090f1e465c327872a94eb29d45c981350c1231da402c77700e210dc21988051dbe2dfc3d0871d127a239c7bf813517513dfe21d843708662a3c52683b31e833d7c8124b7f9dbe10cc402860916fd3b7e0388433087620143bb84371dbe3d045478a4d0b4e40943d0826f1ecf24f447394170d8d3d0609a8bb49dbf10cc402860919c120161c087770bb60c0422090f728f2201449e893b2c8e2254446883521e20ee4909833704ba0bb270fcbd90ca62f5a684c7190e2a15cc29c49018e3a2e0a447c90111fe226c4ab888e997f348c5528bc515ce34ca652c489248a490a464c2e9119131fe3a3924e982700cc011815c971f33845bfc71d19952b9e0cd8ab5826a31fa54ac7390e25209e0cd882694c32dfc5308135180d298e5d28a85026a329243fc789256919c633892f6850f09ec143803686c303b41b0887f04611e263c48a6315292a4e8ac976694c7114c5314a838a96154c9334a73891222a44558885127e4f4a538d4cb03362394476921d128a4f4420549f1a35e532a4a5cf6118ed23261ab8324911f5824aff487588825b3a3c4c447088229ca068c2272bc901c603883ed01a109a6113958681a3182446487890f6210b421d8f670cf2193c038850b0f2e09a421b843301a25874bae838f072221d44a584d12ece5a54af886c300a61bec0cb821f13e2223c64b8ab305463532447c88f14e2322c82d8a78911f223c6654a71931e2ad482d8d4e92972324334864f085a10ec2858269086e10cc363826f0d821bec4a589f19752))) (q (ReplayFast.packedGroup 6 0x2c038860f0442073c216812d196604c46db819b0f5e171409a963f02ce220c4448c6511f248744278797027904b6038860f001605a46988289025a01c4307800b02d2088411381cf1b82162c34c89110d8e239c268965482d305a411082270016183c2168301033609e44738911190e1a642c5913084f304b40e78135299505a60e7812d026a0884113800b00e2183c216890f109a45a447494cb2c7e32ba096c221044e002c038860f085a18246c18ca3033610b421d80710016183c2198221194609e41f6857d02ee0ec40e7860d0bb61ebc180973f16fe3f847cb8d95088a110c096825301f603d4081816901ba0dc470d8ed51fe620cc7f6803b055509e603d8c4a8443002c2198c251a0a10cc0058c250e3a335a0e7c60f0c1a01c421b843b001610b421981cf17fa29745db8bf5044e088448886970b122f4a110cba314ba2fbc0cd88fb231e18245ee41cf886e10cc306864f0f5e002c0388bef17ea194c600878f0fb210fc21d8a5d176e089ca2c8437085a2e8c21d8a5d0336225447d840b081a1d8c11041cd842a06e20b3d17b22fa21d209ed6591dda39ac21f8dd11b6e4eaca3641318c12362a03dc441112621d2005c13d02ce04c4005807b29be1c0c38080bd086633fa09ec1670262002c1be807b00e210ec3d7914d110623e490e81cd039e04f48d5875b077e09ce0cd93bf04430ce4312413d82ce1c0438187af087601c403d8131001607340e7914d1116251c441921d11f20df43068f5923361d6c3b783bf0336102c310843f0c9e1f6409e8dca839f453444288a91116251c4448915109e466c73591851eb21e8c8cb843f0ede1c0c32787d9061d0736098807b00164534445894702ce10ec3048f61236602f455e41678c1204c403d800b039a4534444884f02ce01c421d822129a6073a110c07b026210ec7b085ae839f1ebc7b0914d110a22a444489151572089c8c280d11e1210fc6c2878f0fb2193c34b87531b01073603884330876059c098800b00f61ebc3048f61229a220c90e88f906fa336c54581cd03361e5c11041cda29a2224476837d299648d460c41678c1a10cc661813100160df403d807102ce073c0cd81cc839f183421d8a9c82cf059c098807b00160df403881cd877e53720b3c13100f6002c8a68883243a0df4205843f1dda4efc47c860d0f5e0ba469c878f0fb2193c31185290e3104f61be966d1dda318c1de8dce801710b4306800b027332c438e8c90801704e4304807b026210ec2168f61001629ea09cc609085a04c403d84331295002e113800b091a3ebc454875d2a9d002e1138a73087e10b43d781390ea2002c79483a30ede1dc44448915232e193c3ec8cbc80171d441138a73066604f43d0875d073e222442789150392073c9dc91970d3207fc2ab854b139e002c2d4413d927a25144258885122a073c1bf86990a9616a209cc22714e60ccc21683010f46403449e8945109624540e481cf232e1a640ff804501c6155c3a9854b1392499a099cc03191104c603d860d00e210dc21684330f5e04cc0988b9d17262e6c09c8609172d04e611394cb27aa465ca0388ef0c9e2e94457878f145d04c63068071086e01ec0988be90c122f6409c88e5299504e621b80710c1a01ec09981310c122fa45ec819b11f24ecc09c893d109607342a28bcc82732f043d141318c1204cc0388437086604f45d7822700f62f5c4c793d517e21a643c78139026104f6099860d00e210dc219807b0f5e066c09e822702ce18245d594cb22ee463a0b3c2270c9e194c5dc878f0fb210fc5388166827b46c44268851109e23a448c88ad299604f40b3c609175504f6244843f088204f43048b8514ea116209ec64f232d04e63a78bec826710dc21d8a4f087610dc099860914a504ce21d843700e2295403d94cb11da25148d980bd14b104b6106970880f70c5c0bb860d086e04b43cb80710876292c40285db085a10cc1f6857d0266087c0c8813904f20c840cd8f971c3609cc0858167007a213441a913f11d2473c407813d00f614741d94321977e1c0405e8bea84f31e8c49e884b04e6066c5d784f917d109ce7cb8e1b0396042c0b3803d01be4b6a09cc12d086e183418b879700e210ec5258433149a293c52b8a551056297c3328130826710b421d8071062e0fb42be8177025a10dc30488050bb604cc09c8a53149e295433287a30512232209cc3012dd2070418d83211f2e3fac7f3810b02ce012412c827282670c5c0bb812b07da065c216843b00e215f421b8609025a292c40285db06023e847f0810b02ce20d48e7885d027210fc203819b2dd22f5c190813304f2400a203c12d086e10cc21d8a4d149e19949e441399f42042c7f0812b20460f5c20382bb2022400c18d80492eda04e22becec90372084c9f344f9931e04c45f8445997be111c70f8826862f04b44028437087629243048b8500e22e1c219860d17022e241138a4b0336169c27c8b910f1e04c405e8b8b0dfa2e32096c60902590886b2c840f087e0ce44f18622825b10cc096880510923064525807119b610ec545819b085a08842d1875b062e201c26296a30d5e4fe218bc719062e1b0c17486fb245e4efa110c433025a10ec424880518321e5c525807119b62a2c0cd860d19ba1ebc4f38911127a1b243da8221113223fc310864f0faa1cd46708f7d19bd) (q (ReplayFast.packedGroup 6 0x408e51d8721152d405e5218721155d404626186c0a01b17443b64327a0aa0c9a804c657232d094e06580d704a53e963c884750ce61f62037d19b128e22bc49e8895088e01bcb03924e971704ac7d28b8a93db195c2d29241284a50a4095815f13d9400e32087b2a003007c0554ffd846a10d432281a50d531aa405596e0914b16e44524ffb9d96046431e4ff78b7219e4adc4fed82f208727f5c4352a753f9e06395089fc701640f84fe18b661db27ebcc871c350f36a02895282b71dac1e686048293056c0a44fd589864982345c68b042a18f27e9cd7d0296065a7e5c7710ca645827d8c21b01b53ea608c81ba9f4b424c4f24fa3a96e15e45084f97849a02da0a4c149006d3e561288f8d87ce0dd4255431f88ba0c7a7bfcb8b0c9e599a764c4471d913df633585350c6d20ae0d4882a9ecf10fc5c54ec9a336251c45791010e96121a3a7c45d07ce41ba3a1c74f0e864a821d0c5a5026a0e842e446f39d921bca7b0c60323513d7e2dd91a8983330646854f4387f61cda7a0c7510e86497a78fc5a72aea4532788c24f17ad349e5ba86530cbe349a639c45321fa48748c6864f2d9e06643f947398fd2092403047378fd25392376c7370e72036a099c133182a04cc3768c7298071cdca97856f0e2504ce0998441180630ba786d36f22793c263c786770fb10da61b4837101b53c1e3f086b92da61caa77fc67f01b53ba67748eeb9dd614fc29d8f0c9dd7428c2a48f109dd33c4c859854321493b7e19790569db73d246c64ed9886a253276ad1032dc13b460c882de9d9337ccb8d4019804a1cac00c87d89d8b085c302412d8ed604b275fcebf048e036c07c93949d83084c9a44de786ea379a6fecdfd036e0e543b641b18cda06c24f0c0f7015910964f0842494af278452b482793c2209a541c9e1150529364f08a4c9493278452443e593c20f92529c9e114a52a7e4f08a9e94072784501428793c20a1a75cc9e11d71101e4f084069443278451048bf93c222fa490c9e1124126fe4f089be8cf7278433d482d93c220b21b3c9e106cd180e4f086029d7f2784a884e8793c247ea007c9e1001d38de4f094509c5f2784b4a40b593c202d205bc9e1016d387e4f097489c372784adf4df993c25d1a6f8c9e11e3d379e4f092b29ba32784a7a4d9d93c25b2a6cac9e127210dae4f0836a9b1b2784b1b4d8b93c247e26c3c9e12d55360e4f096389a5b27846964d7d93c23e8a68ec9e11b39346e4f095f099cb2784afe429593c20a5266fc9e11f2917e64f085f8872727841c94cdd93c24d1240fc9e1103d336e4f0948c997f278471b4cb393c23fda123c9e1048d328e4f0933a993f278495f428393c20a0a64ec9e12221036e4f080da806f278401b4c8793c243d2641c46f26ad31de38e8d1698cb546448987752769312e38f8b3a988b4f342384c2ba6f618ea4a6c791129930a638f8b32929b2784233894c983352ac68e4c018d5e1c4a2e1c0310b852fd63b384cd14be4d3a5f4d0d921a618747fd4423885a108a2ecc4e12a261762057c0af29e6015c3634bdf87ee44e25eec9e114925a6c01b44718cda513a22bc9e1221d06ce238873d0fad06c6214903d036606c422b4bd98e6a542a5ebc3fb09552f068c88698977f106c0dc46c9867e1b225dbc4b909b12eae3f4824f095d2ea6148832a97470fec16f4b9d8fd210d49084b97a0064134348904a972b43f476249338ca624ca5c8c64328052e2e2178df89703044c5c04b898aaa13c25c2c61b0a712e0630d819e96ff1104b0690f0816302c403b4ae183f608b256ed6c31f952b66122954a884b1dac52482fd08492b4602e94a688470bdc9f28423071a086c3d9929b27852b1e3b6841d2dbd0f962148461266a0f92561c7130e320d3cb6f4abb87ea213255cc38106fa2e22552d1330e252a7e96c8f1e84c309843614a9d8a7e249a540ca811db52a6e5678ac70cbe2b72541c08f1d0d2a0676c81c703823b4253ac5590aca157c86f4a7386063ba2538c00b065529ae23b8f9b090129a6b2a8135074129760788a5c91475d8c00988a294bf18bc2b884cc94bb03bc80d48058d22201252dc7751d8129662a9853f0b1e491c04e4a57a1ea1762529d4e92c59293e392956693cf279c3424a4d8eda29262e08a489497090c32483de949316fc01b4a2f98da34142208cba93cf1a343f087d686cb12141b249e38ab21d342ca49d7952a21ea4eac5d3225925c64b897670d8d273e387907e939303142b993c2929713bc6f1490f886610dc21d807115222b945408f8f14b5232617a871491431a842cb487f80ee38cc01e800490a310b417b8326909b10dca754849836620ae2e08128904f02446f34807810e4b0a402c55301de05ac975478984261064bae475b81920364a1846c981be37c2332cc2b18c213bc628462390fe1e2454245af8ca61944695457d8ca216ac92895190bca066410f815f043913e6861968d20d10d361a6973888b31564783440b9e860012203c479072650521dec1e703e21914af9437f807a039c94f432181120cbc9064317820a167a155c089010a3bfa13cd0371d1908868ad967f0a41073e2688e8280e310ec038416985ea587a0b3c7910cda25ca09ec08105bd04c617a826c825b1fe437c407195661c74571400b8c1e10ec005807115c6002c307843b00e21c7455940718c1a) (ReplayFast.packedGroup 6 0x3d241fa843105aa09f478d95f50756337c710914f0322459425a87e323d24c3c38a4f1b831a0aba706c2af086247f264ecf491e350abe1578431211912067e19099076a4192157d435055e0db41f98c9d051a120264ec2af06de0db47a483f307ea10c41679139075e454464e876907160e24b6f815124891b9e0c0860489034544171838905690e962eb86c6855f0abc706828d07e6454416f838906a2062c25542af9c1a3d241fa82af00b60e9413e8f60855f0fd43c983f30862454417382df0ed60abc373818b096a12ac0c087e30c0a086c2405247904e1c4a7afcdf50b2d3a7630e8e9c9e373c6c7af8036a46b5044a988712a2bb54b443d448187c244e424044b1804a0ef42584d379a7e345c2c48d3680c3078403043f5a2ba0fd28a9d4830e311b8637082de9aa71da45614737a46a3922224c3431d76162c6a943f588620fcc22491fd089210c416683f30e6e0fd2858ce4d2382037c7894845984e346464088452b592dd65ba86cf0da242c25bad0610d9a41aa422cd191a1e197c6864449851a0f848a9838907e610c42248b750fce550c422444988920a348a9838907160fcc89c836f2bf249163638d1b0e31490689994890e2548d6830851520c948be899922d8dbe1c4a90dc5330e2548461a782fea3ff002438a43f9a1363f141da906687eb18641fa843123fe53b40c6876907f134e68ad8b609a4f1b8c3fc4b7587ea10c439b86188b5f349c5ba85af1a71481e01e803b000948060738230908b211425651ff88620b548fec18d075d28ce2ba8fcc86c736b46e0865f1bb106b60d68362935726ac51995731ce947ee2ef90b086c739e485d8515215d0d0e1b18342a3f313bc2c384d72e0947b62c28d708687368c6e7865f06850d8ea9b8363068547ae6e38da309de34d2519ca330a1a39c28f4c0d92435478e10d816101b212028eec6ff0b0e088626b8220a3af13bc11051d58bf2541a5bccdd50e3e2de28e9c4e102b22e4248dc91b0f3d473664686511921472668f871d1a15471e3c884709f673bb47d9914ca37346e43634307a1e20c1c24351bf8c82495a8dec7530d3146e61498a56a36b04ac8da4295a70a0a52670cce1198a33549398cf4a353332c1d98cce9e970fdc9fd4bdf851a2f7a55ed43d0fb52ade69691a9006d2a6655b8abd09de2a62735d1971e9639aa8dbcc950e3e2c428dac5cf09a2551a8d9c3f7109946c638e8d0c94530a04363497b94524ee44bd51af89be337a8d4c1a71d82101a8d3c76712e5467e38e8c048dcb12e4372519d8b162d125acc71f16b13bfe3408efea33743bc16f51998e3e2c0a1a2c345056936a638f8b4096bf2d7c38f8da8a2c31c7c57d44398e3e28fa213c427087105b61ca816c82b71da40ad4ad988662b624f1c0f113c5178e3bd85e293eb037c4fa422f81de08ba434c0e710d14576218915c9f4b1da48b04bbf84262efa4eac4c713a93b763f08fa48ddf0f2c76e44bf89921bba1f5c4bf0e290ace1f582b280eb019c03a4ddb8c9e376a323c0690c8d005610980148c5315dc3144217842e5fb28c9c5792ead116619a8458833b07fc0ce4d9981aa366245fc5b9117d1b9628a86e4901b0d5c406519181da5f4a008c1fb002137e62138df8845f07ec117518fa66a5a4270fd2a51c3d365699a8d94a30f0e045c1515d87e64572096c76702591be63c986f919bd45863b591612d6536363b692d70ba658f237cc4ff0df131063098c4088af0fdc66f84568cff283433f8d8ca30b0924324961702325b827fec14f0c960f7a6c3c0c71ff9115e6c3803108ad45fe3d783229fbb06a4b07431d863a50da224c28b02a211227a1ca4516562df48d38b729e7310cc1b78f429e4f563c2e34c7d86f63042607cc0f18f93b4e33e8e049bcb3ce47698de51fb936863bb8f2698a71dcc629434b8696194c6d04849872a21228bec78904260a56a0c83aa82af0a540ab4439885e0e4cac0415788724db41d7815719bd26de2b289b698a71dd43bb8c52a2ef10ecaee4327864e0c8a8b5c135214145863369160a2cf4c6cad0430f861e32f28b0c78912e537f610a8dfc829b0a340a6414989be0e240a4515d851a5ac28a7c191095506b6ae78e750a2e42aa0b6c1ad02d944f63b887baa26f5b14271512d87662fb2893c883111a457288dc6411d9541be09a94c8834306847a486fb0d861b0473f91cb051e1e448378391149a1db401983ed02de0f6c96e9165221544460658376a2171c5438c90fb8e7614e27ebc4df1fad43d633b938a834343d487d87030dfa068437d910b221f1bec360510b89be4a1c38e8d12a1f71bec73f90fb0e02441e59c87211a2943ee37d8e7f1e921b040d0962523963f5ca5f50f58c12068257cc71f15f1428e3908bd096a71c7c5a941a18342428c37d8e7f0dfa437e38f871d168d068637d8e7f034241d65aa87211a95068637d8e7f20ea434c37d8e7f214e068436050d999aa1c8459550d396fa1c846b950a796c21c846ab50a38df61b0483a87950562300e6018fcd0ded425e32487e922cd424e5248636a023404482a508d851a4d7a83ac7971e921bec36186c1292639fc8e5906fa0aa38bc71b84c7071a2b0a82ac28f04fe00da824c46307ad4116064925c891f123c98c50418b0a3f2a7ebc4e11fad11b60b9846d07ad40de1f4846502e60f5a816c2272ba1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2dca1e1cd651ac243b46ab43af989e520a1d6d3570fc2583c1098670822f50d408b438b8b72407a1c4c67d035e40ba1a6c50b0d8d0a3606d8eff08ea3fb20a4d3710fb5045e08b8e3d02910a166588cfb0882318a0bfccb119f65804631411797be045a0aac2bb07ad05063b3834d1f79045e1fb8141022e0f0c0bf415184fa03648ae414d85520ab413e414187ee01440a0814d078610dca0f884d02a219dc3b5878f17621eb455d87d90e56303c282843082a305341e18437050a0e2c87782f1028238241fb941f0ed621343c78add174e34841b88eff0dcd05360a083f7029a1e3c1468add075e0eb20a6c14115ba3d2441841419bde05044228c4c8283307c21b83f7283e3e946268155029a0e240a081511c1200dc59383c3050a444487782e90ed20de40288add0d862e9c26886fb06d219cc4b9843f198e3d2c7064cc7998e34127a5c71d1b8231b465d8d9114ee4f848784e0d9a9a325c6ac94b322b5307e6f7817f1c1a31340aa80510c321f843368641183e18e43b38f069c1b31340aa814102a23832604d0ef1811383656e8e0d287e4482626c3f7189a21340bf428b851600da626cc4d07ee21340288def15ba3d2c0ab86189ea31c64389873d2905313656e8f49189a3d2a783c6410cda0832706cadd1a03442c262871899db29942208a78841b08347834ce38f9a3812106c6a504192c762208b1c998f340466b8ced198e33dc8fc8ce2841b1cac10687d89aa71f0438949e785fe459406a80d90e7a279c3ee4d23abe6440c10a87da98f7008c010873d0e760bfc7ae4abd8f621ebc55e863887c71c8438f8d70829b0f8c1428ea10299303e29b8c0e975319f4af04a8ba39a323a340c73b0e250ea61d98d4a8717444438c8715004643ea0a6c3e3050a01441e186c30df62b7469084d11c12348c21b8a8b00ba0fdc89c83a91ec21dac1bc876907120e2c1a992451a360ba438987230e7605345d3835706d2303c5d486810dcd2ea66298ba8981f3fec33e87ad0fb245f431f4ba982561e7449e894311ce200460787e10ce61f6421f879d127a225447391b514f61024ada4ba7886e0a145d38ba8981f29ec2e7875718321c742c58d46951746cc1f14a7b99c23c9c63d43e3a86a05260a4817f851a0f8c9f58add00ba44e40aa8141287e05fc9224275807e09d2533ca6714f645d4545414997be0fdc0a44831989a4cca2e9c40b1ea1142e96b883082af1f843b58769158613147d285392db6035c3954149851a2b747a48d2302ae303c3c783ad075e05242e9901e875f01747a4943f22b2180c81943ad8f1e0eb41d7876b0f5e142c5618abb2a59055e7a4815726da13142638d52981f0a3456e8f491c1a31346074e0d851a2b74691943f22b238341d6805d248a448668d82ff0e7a1c4a706c051051a2b74a1f835322b21dac3b4903300ba014c70682df02f657ec8908196a2a315cc615428b94920a2a0bfcdf322ca57e40bf83d69f7b3ef4b0a8638a1931c540489525006d04f609e80da87b3293415483d904d905fe0bf82dea18f15e443d508d8b165bd2803c6431761307ea0c937f2da658d2606d3bb035610943b6497792ee303460f4fef84da49127e0d5e52b0e22a439188951eca1c5214ec29d08f53ea638f871d1699310662087989ebb14e438c4e858926036a63dcc4922ea3282401cc0708ae200c63d4d2387ee045a690d41125f61c4a67ec0d9056910ae2158df498f3175490b4c67a3960d12626c4e1235d310e3b686070f31303e2eb83ac822f0a3408b494b832e094c7ae484582aa18621d2c6230266115c4a58c0e822f0e941d6838b07121da43b58117085610dc361870b0d8e0d4c819827d00a657ec16f43a5822e10ac21b8ea1074a1b1c02e84e3287e13144224c418cd22f72604d5f905bd2d660d586450b7e14dc31e4b4f81b2401a56ec28d0d8d25de65a8cfd0882319a422c87b01b209f2370c0c901961d0208bc14d022d149616a89aa88af115ca1144958efa1eec4bb895488af14942298c0918f10d8e38f8b4e852b2d646c9428b8a6e133a08bcbdf05164234a0f8285109a1dac1bc87692d6204ac73f80bd1c12551c6f786fb2222115c26884c509860ba4877871310f60a54391856d0196035c2bc8fa926861b9c195811705b618640288a1b08f20d8c42284950b9e239438e921d0812321224acd2108f6348a1b1c0510dc22b742e788e511da43f44a2959106c61c7424a4add98823fbc56e8fc10c3a35fc2778d7698833104621865f18990a5614a8712943731ec50d8c068dc33a14863851521910b9e37082e6a2235d0c19150e78fee466a14ac87b01ae15e414a863e980f539cae084470896301a145c28b29350d16173834505c54236146908c9a6f439c69b508d875e05040a883a90ed61da41c490338d8e346c56150318c82411a24ac49519ad383606a80c71c1940667a48c869ec305249e24f1b9bea26aa762c0d922213af601986430a6e3b2a710c0d5018e0dda706c3772e4936c680c90330e9a40c2593c73b24352aee3c7873b2af12a5629b911a892f12b415b83d688631da43b5821b1d890fd67a48a5287e757ac31c43e1952a454a1d5c53527190e163d684a92dc10abe59384971d7a19446d8427d85fe47fa028c3f3055e0fd402883e105760e12028c051055e063455d4051855e383415d82cd00a2) (q (ReplayFast.packedGroup 6 0x3c4c2d490648627314c0ab8e972e8a0ba408b86c709a224141ab8313080a08742438f61264a2ed2202c1571d2e5d1408b86c709a2241420281f398a61c746408a8b03e631ec0cd9663277e2f22015c6130d86135416e8609005510167b08ced1fda101473441f39886343a015c1570d8e137c88582f51e923ae474b803705e25d140c4819300561c4c29c96a301ae11dc0dc96290fb900ae62981571d2e5d1436384df22160ba448287a3127a225408b8947115e251448a893b22da250c40088c711f643bc6908f4905ea00dc64384d10e461c440158f9d189a07cc27bc21d1ec210249928fbc843b1c745458409264a461a013cde51502386412b93a7240e009c94f41f383e61b1c2cb81571d2e5d1408b8d2102121344482843f09ee0a147b08fed033208742be864f190247d4550457d821204a46f18de5150238641bc833d04ae4e9c903840f0c8e3b9227bc43f03e6314c2cb871d190239ac10a84f71c4e20ea27bc75718f613dc2c5857d1a1939ae6f18de51502386419e8257274e481c32a864710763ee2015c2e90e461c442cb90ef018e03740838c1f03720c6c0948379005633b438e8a8914f2414c5324ced952229bc8298f60990333b4544402b98a6165c734871d00561024545cc8119222a2c4484e699ec2103c0cd8c5b20a633d2015c71d10761d5c0158c7b0b1638d61138cc098f730dc6689195192100ae8108fdf1f3e406c015901c90771c743a9883b090a25f66608ccd21ca334a41dc83b1c6910567818fb521024e747b441578d861c2c0ab416d8f2637c20abc16d120a56444a28915127643f449e88e7022e1b1c2688157167e456c59083bb0c1a338c3909074877731ec6ab430b8b9e0ecc70a8ad305462fb20b6c1570d8e34840b6876906f21dac26889050f361e8c49e893b128a212c473888d122a39ac7a18fa51cd219dc20a860502be338c33b8abd0eee0eec21f87d9275e1eb487a897d0e220664390830b19a9338e6718b4886171c841858d65276e2ac27a1cb3f1e1f0ecc5784e6b920a1e8c4a2891502ae1b1c0b684d11cd63e941fb4e6b8f4624f44738437967e1c7c1d9843682af05b43638f49120a137c270839302ae354c3d1893b1e1e31ce5888abd18e6434a6a9d15d02a2036413591fe82af05b43b586c709c23d2426f8393120a055c56186430f4624f44a2884b112a245458883f7157a354c6b28ab119aa24947354ac38ed61da4561910b0a720364b6f4afd94762bf4b2f8aea82db44444829591128e22bc49d90fd02da045c7ae8b3f16422af47a191218e422ac482d8bd0a2372bd4b2a8a4495e335843908b6a947f1c7c2e7915b147e04d457851119eba05b436384d1120a4444734c6c7120a1344629879d127a239c88d8e691aae456c6a5511b98a61e7449e88e71a731c7469c5111a03e40ce2d187a3127a239c81950fb9b1e35e42778d1ea067171c59f4f5d8d8e05b42688117120a40cc3d1893d11ce3d746a59075956259545e84f5d920a1b1c268816d206618347ae50338e3a1e8c49e88e70c1a31ea7aec7a3127a239c69ccb3f0e3e5aa263dcb3f0e4234e23e0c6c7287e45645b1873d18f60bfc922416d8f361f040b686c709c23aec30487989e1f564449d90fd16431c7459045a984ae16a2590d0df0e3e2d34590920515fd3aee3b68fe12032457417e80d923fd39a64828eba964714a4734416d8d8e175c2e889052666314c309879d127a22143e08d2129e6138426f811702da2c8c75d8ab11692345466a8c3b1aca2f446b58d571e0a41e4277830d1e1d3aee3ce8945122a354e3908ce3948a2dcc595902d16712c8e629879d128a24541fbc71d07ed2126671871287ef1c7c51e8b21168a3f64597416d920a1e7449e88fb0b2e1b0c36394f31e92135416382dd0312064c4368107006e05b40948849189a0664389852916460fdc1e14b238f3a24f447d871d1645310e6af8d511d764392591c71f086e53ec5a247c18d8e1e6c08b843d0f8231e436387c10f361f0e2e88c428f83241408b86c7087a4ccc26f84d10ba217543b687b31aa61f043e185290e2a0ba421e941d18a61e744a188c7127a23ec44a8f5d22160ba4591502f8e3e1c7421b8a3d1682598c5a24f5d8fe606647ae8f611fdb4efc2078fbd87022e327b0cc95196232a465b90e919093d763d1893d112a2c449df840f07022402591cb111eba0f0c55e872121e22c8a7aec71f0e3a2c8c8ba8afe9e970bd46f54c018dbe300220ac189082939a639187129c7b38f46a08dcf23ea35ca71ec71d1a3222446b4450b8f32142a706cccf25123332704c7e920050d2e1a587250685025e6a6809716ad28561028a1496c71c5438982ff01b254b2588cb6316221c7458d4def81463bfa663c2f507d531965bd832301ee0ca2626cf4916f5307e06393288e2f5044a988716981f15b42b587da97bf0b5c7344b7796c22ddc8748b38974f19143e3954896f71cf439d80da8f8f2f743e390c8863b015c18e4b3fa0ea1c7c38e8b3e96c71c8438f8c948e7f1f8c234873e95bb103c19c93b2957b2c243908c3a9577362438e8d4680f7089c03d415782ae1b1a426cb63012e35621fbc72107ee2dcc59582271489211655e871490631904336911b18561d9c23589728dcf0f8c338cb4b0e3a2dea21bcb6b08631c745a143f787861c845b08b6b18ca) (ReplayFast.packedGroup 6 0x50fc8ac8353074a3824320842904fa0e5c0f980c901b20db43b680530b36275c31782df09421ae21d2c6c709a2184c361870b18a6241418dc79d127a239c59f84371e1d0c4e59f8a3f0373456c1dd41af83721e6c0138f490d8e06bc361870b287e0d4c30c91590fc606c40f986410cda20c41fd824f00a614d4b1a82df05b30414a1841b9835e06e4013423984720c6a0dcc7e32c9a10a418985350d8e1b0c38583a50e2a43bc1fd85d705b20fe4604803103710e963f1964d08520c4c29a86430b661b1c36183a507f60fe42eb819703724e2409096b90fe5101679d9389032d0fe616d80811db612aa1d2c4a10922128c433831b849631320d7c0270fc61b1c0d787c122b2543432696612e3a1a7c0db903c835f1b1c01387e31eae009c21486c70d861c2c68090ef18a6134405789050f3a24f44a188fb118e0fec3098c4f05fe00c40dd82d9035e175c79d41af9622408c8178adb035e161455842d989463b4210ec71d147906be5648adf21ca2a820c4c2f707d5055eb9a931e82670ccc2428360804f045c0ab86c7043a50fc0d781890b7205fc8ac83970eda1e4c1a98a930016009c26886c3120a0a14194832b06ae0b6416d860d0b2e16e43b6876f0f361e4c23c85ed0be2065c10f968b1f5e18fc7cc871109660fe4240855702664174737909f1e160cfc43e4133980e188c0998977143604d42c58bb4850b016405486e12191087630481ae83e74564a1f84e314922a520d7c6c702ae05fc3cd8117035e50fc8ac83971526009c23c84d1120a3a8469087990f464d9c3b68803127a01642d188e70b8e07cc84a8f711e1643ec54c81c70e3a4f2466541f38312241408b86c702ae05fc01387a3127a239c26885a30b8e2254549847909aa0c9417495bd14ce440439187130c6a064c76b41b9832e4e2472d87f2835f062432185b30d8e055c3cd8117004e05fc23c89051d4234843cc87a31fc224f41bc8895035e56cc09287f30c9e184c1f98fe701aa083c7ce91ff074a0ba4204894f1dae2a120d7c6430b6605fc1cb8ecb05ea232429a86e10d6e399a0c4c1570f3606bc0c4800b004e18343269216835f055c363818900161e6c013860718f1062601386c702ae05fc3cd81170d860624a1f9159072e1c2c28541898d8e137c684802714b6045c363815702fe24143cd861305d21e7449e88950baa175c36187eb0f660c6c3858a5b08f21e6c690915d01ae094c0dc83a5043a3b5c48740278d8e055c013817fae8a016422d4027804e05fc363943f022e45641cb838b0f36062438a873b02ae1c64a06832506e23d241b483290f5e1ec40d7861883970cdc94141af8cfa08eca1841898d8e009c8ac817f03121e6c0138618831346fc32087e10cda3c1c3b38ecb0e2221120bfc1570d8e340417b86c3022e055c3638d0105ea0ba401384d1120a2a4c8ac817f03760e5c3c7901f00164d9c2d180590f460cac49e894706ae0b6447388af0b8e299c79d821f091a2e3a0bfc4d105d21e8c49e88e714f61c748d4813122ea30c48ad8c328263322c8ad8c8c80571c7454540278d861c2c01581571d2e5d1418985350d8e137c3618f49004e0b0cba083690cfa1fcc0d78213006e04c417a87692e220ca2013c905022e1b1c2688157005607cc74b9745200e314c3ce893d11aa0c4c29480270e2a0c943918095031205fc5508ab127fa2b6a0bfcc530f3a250c4638f61128a245449d916d127a235444a884b050a193c3f98199039605fc20286910a9d05fe55c817e850b0a148cb8cd5297a153a142cdc71b4634d48f587590db10626629879d128a245449e88950e3a062432787f303320a142028a8914f221d453244059286231c49e884b08290a1661b8cd110ea32420c4c71d03122ab44488a9683131c742028c3719a22f3464889251eb1009e0ab802b1d2e5d1418985350b663d2417890ef0e22009c16f87f706560204422867d01b5009e0ab8e970d8e137c7a482f5006e0bc41748905022e134401581f32e8a401c629879d127a250c4a388af128a245446388950b2e0c4c29a85b30d860b7475c81890326009c7b08fed03321fcc094864f0cfa0de406d8409020e0a1418d85a119da07048cb94dd1769009e015815705ea3d2436384df1d72064c0c48e97006e5d14189871105e20ba4482900718a607cc3ce893d112a165c38e80270afa0664a1e840d09ed15f62d987f3025219f41bc8477081213de6d88a791922089c63a40278e3a00ac0ab82f51e921b1c26f8eb90326062436182dd1d2e5d14189871121de0bc41748905200e314c0f9879d128a24544a188c7127a212c2cb85350b6613446408027012a02a406e883b18f6101432787f3033210560e593b70d2225f2202c71d1122465c660402786023d241958107004e211410a80da8627190c2d98ed3109218f4bae8fe083e716cc74b86c30d8e3d248df8fa50cda5acc70288450a6a1c440f9832505860da40d78fee83e7383c50b963480571b0c385860902ae3a5cba286c709be442c17489050f4624f444a81170c26250c46384d118a613dc0ab86c709be442c48287a3127a225447d8943118e251c45786131d2e5d14174811700560c4c87782df0fee165c18084d103e63d847f68199087e175c0c881871e76218c5488485082907ce0ab8e972e8a1b1c2688117120a1c740f987532096))) (q (ReplayFast.packedGroup 6 0x451c05e891d0f320bd47f08037024a54ac11a83f283af142c27b4061804e060c01481d70d8e10ec1f582e909a21ddc48280610f3e24f44a3889511ce22bc1d287770f3e1c7449e88e70a1645d48d443a599c2414c27b4061822e009c0c1802903ae1b1c1f582f1198e3d241b78ecd017a4564052940d072e00dc38984c7074a451c3f190cb00c10e963a091e904822f5a0ebc183004a075c3cd80270876552401486c7022e0c6e3f5943f22b20e5c1c5861883af1e6c01381830c8a1b1c0148f49022e451c1d58ecd017a50fc8ac8634830700940138117120a3d2436384d10306075c2498d010636138426f83a51d4215f417e8d1c86371b1c249890509a21ddc18d449383ae060c36384d11e9200940138117120a124c8e984df1d42126c304857d8eee1e7c4a388af1286231c49e8895110a0ae483c857d0db21d4c38e875716fe330466688d319a51d5e5978b4711a62d023a9c75319a22dfc5a247538ea62dfc6618ce92b8a33e23a9cb3516ba57145b846d98e3a46da2bec7770f3e24f44429079128e22bc4a188c7112a3d842be85b116922dfc66a45b18e422dda2becb7316fe33ea24dc42f07263032249c9050eee1e7c49e88e703ae1b1c2688f49004e045ca1f915909260e5c1c58d390f3e24f447381b9167d124e322842f17c606ac56887c683af060c36384d1004a1ddc01389050f361fac3cf893d1276221487e849b0afa02fc24990791d4218241fc87770f3e250c46381d71ec115f648287770f3e1b1c2688ea10751126e48280250f36009c0c187eb17c63a8424987770f3e24ec87e893d110a41e45908b1103af1ddc3cf8947115e24f444a85b083073d24013843503061f8caa487b32cf21f04b308461048a08d40eb8b7b28b6382a0c1c027086a1b1c0c1849b1d420a9c8ae8d5302a2036406b826d287e12ce7db91828937060c4828777004e00943cf84350d8e13447a48ea122ba03648ff82fd091e0ea649d90fd127a239c1fc857d0e420ea2204c93d11ce102438e84b2891f192c27084df006e175c213c1a72951060e4828117004e009421a86c72a92060c75082a7084a19143bb879f057228c409594a90332109c3bb879f1f5224f444a92311621109e3bb879f18e624ea212cea1086a1b1c8ac943f04fa032406c836d13ae1d7c2628d1b2c7a014c25884a705bd060e21a95490c8a1b1c7a481ab16b22b441c98427084a060c1d68c9d091e124424d83532dc2589c16f469f872e1924121869f029631046c64493920a1ddc3cf893b21fa24f444a81171d420834249829f15f108365ff829f1741009636c8025004e10ec7ed89050c921e6c363802907d6425c88682e9041a3a848ae80d70c1604ac35a864907be440ca2e87c322b11b66012802708763f6c70480291bd60ba410682f10d8e55247a98f4b120a1ddc3ce893d110a045c3cd917b02563a8435a869f88761924bb983df272a22fc0d48635814a1e64b628036841b24143bb879d128e22bc49d90fd127a225408b820d1d42124c8298bb92d422eca106cbb522ea2e82012c027004a08347ed842f0c261f02106c613041917b636384e109be3d242178393075a175c55b43ad90da3a84153420d804e425c01286c709a224143bb879d127643f449e88e70bda3d0a012c613004e1b1c01290971e92101c1d684d1120a1ddc3ce893d11ce34e401390971e921b1c2038025075a19b43f084d1120a1ddc3ce893d11ce22543248623041a1d9cb59819910ea4362311cca122b632a2012c613004917c66818cd9199257146774025804e24143bb879d127a22142d4917b02563d2436384070c923a84a1f827d019203644eb875f048600940f386330eb517b67508b208b630a7c6838b7f16f90a7e14f94d08b53045c15c4493974a2e7c9028b92880f425c324842f03562d648df8ad119ba109424984068afb2dcc5a48b6b25923f2c5be43a987523582285c93d11ce1c7464783b3191513de65683b319411356322843b07be0094bb981a9034a02945bd88c9174d0eae4528ea30c8a10ec1d588bf06d60bc419144b3a25a2f6a15cc2b921462bd2251c135298e39843ce44a18cee515222dc71f0e3a2bfa21bc1352aea597a20acd4519163f445534409978e0ecc5e543bb8e3a1c7c5a242b98e3a1c7c57642778e3a2f320d7d1ab04ee0df46084027804e06bc766891d017a0dbc3fb90ef174506be15c8117004e06bc3638409287e4564361870b0776105426889052b2224f44738437167e448488d4437822e009c0d786c7081250fc8ac86c30e160ae41dd8415120a564449e88e709a22cfc38e871f147a595457644158f1e19dc1c592e9072d0eee36384d1004e241432683bb081b1f8ca8687c0854f43bc1a982a723fd102630481ae87f31c7438f90df16862d145278b4c874b16c47a4878f26662a7c56142b9835e1b1c01387e90c0e45641d28e090c82583c2148fa72da60ae21d2c027022e06bc36386c30e16181c1d284d1120a0eee9c3831a874b1b1c8ac943f2b1a1f041cb838a835f1b1c361870b0f3606bc3cc83a5077618647a484df09c216cc3218fe107f2102406a96df23fd1026bae83f2877706bc3cd83a50d861b1c30c879b0e161e647a484df09c20eec1fcc3931d750eee3cd915d01b247fc3cc85d12dbd0e9601387e90d861c2c3cd81af0f321b1c7a481170c26) (q (ReplayFast.packedGroup 6 0xa7c36384df1e9213842fc9507030613443618117120a0f9c11e915d028e036406580d706de0b0c8ff875f05d2097c1538fb7070a59e2153c96b0f3a24ec87e8943118e24f447d889505720fe458882a7277e14a418787130e460e92153c3f907861c842d88b7284bf10a422e82fd231e3a0211ec4670f222844a5b910b07b6307c10c8826828f009411a829f0d8e137c7a484e10bf2541c0c184d1022e24143cd896b0f3a24ec87e823d086a0ea412f8cc7203200dc0a391c327be066421f82a706961efa1d4c6c722ba03648ff80d709663d2417e848e847b009414f86c709be3d2427085f92a0e25ac48281830f3a251448a893b21fa08d48ae80cb07ce3e7476683a90a521c4c39183a5047a38f21d4c96b0f3a24ec87e893d11f60ea41fc81af07850ea64b5879d127643f41d283a9043e12ac21f834b86961ef21d4c96b0f3a24ec87e893d11f60fe41a183c30b421c845b943a592d61e7449d90fd0f9608f61fc8342846b009414f86c709be3d2427085f903061b0c2d98643047a513411a83a9074a0dd49b2875f029e3faa1d4c5b309be3d2427085f9123a0bd401b81470352470a1d2c0250d863d243638183053e138426f85f9047a16cca2682351fc21e441f386432a0e361c0a683f305be06a4b138435029e0904258423587ce3f843c886430b66541c1d2836f058640dc11a43a587ce1e441d28ecd0fee285c16f83d109550e961f3814d1c2608d61f99389036a0f5c018846304690a9e49e8943112a231c15396591956322465c8c9921d232d2153cbc517f62f9c5ea90e917ed0a7e0128f49053e3b6475086c7054e457406b81830f3634841d28ecd014a50342718713098e48acae343a58d8e3a840128f49053e3b64153818309a2241418dc3a90f450a9e7a48ed90d8e4564a1f8ea10c8a0a9c76680a5281a43248638bdc854f5cb421a95491e923b64750814d08490a7e3638ea1287e060c7a48025053e0a9cafd837506361e4433d431b86de57ec3cd827d071a541430c41c983922cfc09a82b8853f3a84363864d053e3b3471d8f9d0196457214fc6c722b250fc206915d02a2035c14f42a78f36060c01286c71d4218646909159287e0f9ca8285b9071a571c33a867710f60a1468d8ecd00a6053416f429f836e41c211ac235149908f6214845d28660bf46fc42358f2209f20d7c7210e3a2df20c1c613212e1fa4363802503060dbc1f384330656285c25a4183a12e1b1c7a480251d420f9c8ac8183035e119c0f9c1670f8106bea1f83e7029a054413e81f306da014c16f41838fd21cc4838831f047a5bea030c4670f2220b2013c64b228e24741b782410de23ff2012c02700c2192c2e28025037e045c482879b0d861b1c2688183046a07bc0d7914709261c2c68082e90f46182449e894318a6221444a88c7053e467c48081ff0e3a30dc613900518650a7e61d8c63185a31a48748c54835f009c0308905004a060c0f797191e921e6c3f5829f035e1dc438e8c37184e162c4488fcb0cae30d41d58c32853f30ec6318c6f185a16148948fcb0cae316c1d58c54846b1b1c27084df1e9210bc0148393091e0bf41d6849b221507fea6f9239277e4c94024810d03fe20ba0c1c061004e00940c187e12e3207ba0c1c0270f36018436384e109be3d24325818308765c647a580370d6a02f4a9587c28307045c01280610d8e009c84b864b0bda060c26889051d421e8c49d90fd1286231c11a91610c0e0a7c1538b79187e30bcae28c56854f01bcad38b06853f305c6108c152b8a306a11ac71f15d1060e5c68b09182231bc0378c2280c3241401286c709a2018411a87a3127a239c38e8182846b31244ad8c5a830730c41d98c3480c301843638027022e1e6c3228183046a0a7c18d910c853f00940f74235804e009432286c709a23d2421a87b30fc607bc1d58235035e1c74618956b186508d66248c6f041b55ac62a41ef88b62af20d7c71d187d060e32286c7085e00a40d58b592c7a52a2030c6c7004a009c08b8905212e060c0d7806103de10ec1f58fdb05d21c7460b8b83180a3e3c61f41ef835e060c3638ea10f8250fc0a841af804a060c01386c709a2241421780291fb63a849c3879f127a239c22d8f428307009c3638f49022e1e6c203818308763f6c6f58f4b05e202f48ac869e8307241408b8027004a425c7a486c7080e116c030cc23171a459c60881af0f3e04ac49e8abd112a10ec5258fdb03323bb4637402b8726192c64380370bae45da012c0610d8e009c0c1843b046a331c2eb83eb05d224143bb879f128e22bc4a188c7127a225432584d100521b0c012820d0e160d4c30483a500560e04207819903de07ac93583151da1083603086c7004e060c21d82350bae0fac17489050eee5c643cf893d112a192c0148025022e451c05e836f054e083414f8381081e06640f584a71da10a7e3cf893b21fa1c7464c8c911926293c647420d8eee1e7c4a28915127a225410684d5053e4efc6a08dcf1ae6066490195d089ab32f464a8cad190a410465842358306009c030879b004a08d4249c5b30d8e10ecb8c8f490fd62ea42498c650e29124e2d984df1d2e5c643258f4905e20bd401b85d72b4606a426a823f06ce18f21d2cf6120a633ec67f8cc519aa43a4675423580c216cc0c180270d8e137c3cd843b1d2e192c7a480250756) (ReplayFast.packedGroup 6 0x1bc3c88f490d8e04c405084e109be17e43b68169190d028636381310f360094050806f1a4207cc0a086c71a020bc41748025017e1e6c2688f490d86045c48287a3081224f444a8151264a10fc0a3861882a324f447381d6828f05dc1f6879107b6572c0ad82c31bde29c20a0c6c7053e1862098c06f0d8e00947a48791074a02840f9806f0d8e1e6c01280bf09a224143e0829f0f4624f447381b8817f009436384d10f2224141c68029050a0f0a037c1310142053c36384e11e92009426f85f9028e1e6c0f987eb2e3202fc0a684d10616045c482814122ba054403780d90196035c136821f1f6e0f220a0c0250f3602841f6813103e6051c482830b12d61e7c49e8895110a1b1c2708f4909be17e43f59719017e053432585c5037e045c30d83d902820f5c0b78fef05d20ae40ff8b108263051c0508117120a1b1c26881310f36028436186c71a42051c0f987eb004a0a7421d80291bd64434aa482f122ba458c0bb83ed0596572cae382c314e20b2471f81e5061d0a76012879b01421b1c268814703e61fac482829d17c60c6a1eac0e514b10eb60a58fe280df25ac3cf8947115e24ec87e8943118e0eb40378b10875b0eb45bc90d30b022d945a695c5167901be4c790d90e3a01bc3928e0c87931d7c0f342859e921b1c26f84e10bf210bc0148285091d07ce3638f49014219240a38025048607cc7ed8edd085e10ec30987c1287e45648e381670cda58d439e873b16f62f7407f80b507da3f4c38382de83e7051c05086c70c1a184c08b890503e50a76a1f915907da053413e80d92bf621ec16f807f1a3507ce26881318f4624f444a88e7127643f40dc80291bd60ba409881f30e3a353c8ad8d5a83e7364c8ad8dae826307cc38e83d50262456c5c78f8f178d07ce31181f3171e3e3c5ed41f38b8e456c3b1829d062506e659f8d390371028601281f30f2202847a486c7074b138426f85f920190c2e7a483a50d8d07ce185802501423d2436384df09c217e4a83896b120a051c3cf8945122a250c46384d1079207cc1f4871d1ad235bc4698d1887d335cc6a08dd521d2373a1e4c30b004a02847a486c709be13842fc950712d624140a3879f128e22bc4a289151286231c49e88951096134408b83e9060205fc0b48c87006e0faca83879f127643f41f9871d128a245449e88951e920f5475c91c3079206647768c91298a324a1f9c3d50e3a3344a628cd287d73d841f5897b053a263c223924f06fa232c23d80ed066a2fcc4d196b523890fae1898cfb198a3b1c66a43e992d61e7c4a2891505520fdc67187211aca33548048ab087a31c7c59e43ad8be2341a037cb4719262f3c0378cd28617184c05042a9855236a46ab42a98e421c745b04285855221b20f9cd5b1b4e33bc695902d1599028608b8025028e07cc142830b02fe24143d18945122a24f444a86c71e920eb45c783d10eea0fa46a58aa7178e322ca6f812b07d602846a38f05044e46f21f5cd0105d210521f4c285075a045c01281f3061605fc1e889050f46250c463893d112a1b1c2688f490e3a363c55f8bdb1942537c09583e9014236248748d1e87d334046c082e91fa1028676e879102ce471c7d2873b16f63e5c9b3808101420fb420243d19af21c746a143ad850a07cc08b89050d8e05fc26887a3127a2214473915b07a21c741d6417f82fe1b1a1eac3130e3a3554ad38c8c87a32f94654963f15910c4e675871d19990c2e142896b120a1e7c49e88e7112a07cc1e88147022e2414363817f09a2171c8ad876306160c4c14e8acd20b62f9a1e8c147022e0a144b589050f3e24ec87e893d11ce22540f986c702fe13441e88d930e3a353a1e8cb8f07a21c74ad443d18c462afc5ed898f1dda07047c443c9979a402452843ad9792416c554429dab86111c14e431394fa128c5cc430b975a128c546429f8cee16e469095c6850b07cc0a38025022e24143cd86c702fe524c26897670c1a0a1414f83eb03760ba41f685970f4610244a28915127a239c44a830b1576472420a94ab2ba21c747bb8ff303822afa185c3b30616128c38e8aaa853f05dc33b85b91a424fda142d4930d8e3d2400587eb0f6619342dc9505071e0a1469095c706563fdc33a836884a73dac21041f383e6051c01281170f360eb412986c708de10f423a84731a4250fc3e082ff0e321c5499387c90f6618acae34253875a07cc36384d10d86051c0128117120a3484189879702ee094c3b5838d27ee5b64993871484a705dc3cb83ed28f6541416182c922ba094c14f43ad8f3607cc1d680250d8e34841f686192b964f9c1c6815b0cee1f021d6c6c7004a045c48284d1075a0fb41c693e706250d3606c916283e71b1c2688147022e009448281f3069a11bc1898147022e07cc1a68025071a1b1c26889050f2e0f0e819876c869b1b1ca1f843d22ca1c6438a9737237e1f020f9c6c7022e13440128905069a07cc1d6c3ed029a572c189434d804a0e343639159022e134448283ed27ce0c4c3c8816706990c4e4b5879d127a239c18943ab886a0fa41d4c24109690e9627084df23a90566325801f02b2372211ed00104790e161248649086a1aa21a5d5b312e10c3e0cb81770c310a9e3859552853f065c16f83c91b19097e33b94b6847b092432491851da908d61f382df2d92065a0c1c24f07a9051e7508235004a)))) (q (q (ReplayFast.packedGroup 6 0x117415984ab1b1613dc9fa824b150614d40568131055e413485c90871e2a0c341b944a988ba4f7c83881a3034e015c214838d1e7e125c3d6943305fa12a46f38533006e0eb43634057a8660bf48388057034e38bc25682cf0d8112b602b845d27bd015e8388429071a3cfc4a684970fd213041f3874f2e52117415984ad0956015c27b8e8127ea0af415d96bf0db2068437344f7a8660bec8388f6b0a6a092c54144ad87ce0e3479f907108ba0adc236c3d708da3dac29a8de6892f10a41c68f3f07ce41c422e84af095a08246f385350bca3dac24b84f68bcb117439744f788ba10a41f384af20e212b41c68f3f0412379c29a8f6b1d0211f616186c2889f1e3c7cd4027817a247473e836f0512009c873444d8e161bca202c26f10dd0e063f1824926950c7e83c822984de04c2111c04f1a7e04c468a872105122ce2068cf932299013e20083810f16013c21f860f1092034466280510fce1cbc30a8bc315420c7c68f81352cee3212068c3810c2e34d44d98d410c1e212432b877b009e10fc3c5840113e627bc223844d089e32141c683db02be185468f85a50bca562447988f511ce244c8ad86950d265ad42a3966e809f183c1c0804f108e3312027c381139e120c4d98d410702185c69a88492476255c48a895511ea254c47d88e70cae1dec02783b113e61eb43d786151a3e50b435d94252cae596caad9197043e08a4111812b0aaa47c455089331d820cb40f58d2f035611f2027c3810c2e34d43c58401136635040688cc5009e32141c683db27ce057c42496fd110103461c086171a6a26cc02887e70c1e1cbc27b404f8702185c69a84011366350436a8883114e579492780d1043e2a847008bc306fa0e7430788490cae013c84d89530d0622543229325080a0c0c21d8b388dab185c69a89b31a8243f4027888e8703218c44789b31a8230b443d8c8508a6224c66283810c2e1b5469a8d3b0cae1c248489534912726cc6a08c2d10f63214229838108021f9c307886d109234ec36ac9b31a821df430a86171a3e34d42d286572476219c49189550daa3b8a447c60f109113de27b88818c2a347a43dd10710e30a240bf486d8f0e48f20bfc02902fd219e3be83b92b6e4632431c117178507ce01481f2909346c46944845851204c241dc7df139d20c63ca8fd7071a4d9a417caa51e6120b6457888b11363eca415c79f24861dcc69e48038216393a400d04720a91f9613288808f9301a4045855b24191f1e0d685af217d0c3e38c830f29051f0e1fd94208d13152488f86888f83032406384768f7f1b7ca4440e381c60c823dec5530a76489a078c0f1238a0c04b134799883251723cbc8b10d4d1e4e41988b70bbe1584bb0869c8eb7010403b972101ce403a2e1c5c322691d662b2856321591d5ea2094890fa91d4e10191c08e631cc42c2858716e51cc68ce8b488e0f15b43a046f18f5a3cf236cd09d211239e485790bf1e2e0ccc2b0820710f91126830856120cd0976033825c85e70bcc13643378686161c224425d84ba0cdc43843f98ca60fe235dcd291a6a5bf46a046059d2e321a2ddc96324b1018605e879700c239f40bb848f0c12524c7418d2100b2138c68d85bb084a181235ac5710d7117b62f686c68d530b54363469f8fca273a2c0c14d209209f202bc05721ad0afe3859286854f3e8ca5b84670b020afc1534577829a26e2153d12b0432588cb4e41798f2a1c2c94982b12bbe15dc1538de702f2300c36042a785621e543858d252bbe404415346358cae18d233ec4d1079919eeac986c08c6b1a4ca1387788c5b15bc510462b91ee255a311c78b0e123ccc36182b10dee34942619054878716cc3218fe1078617642fc45fd8d821b0c02f8a528be314d438945eda87e09f2204c4470ca610240cd888e8b632d5c09a8a4680c310cc030440b800a102c1868f6282f311940bc83d68afb2844233857d1f1a2dea2d0cd25006d0ace1c6845d08520aca15fd4b71f46119c508912b057e1a122c0cfa30d0a52da2bec67d296d09ee1c7827a8a17109470242bf857e56ea18fc38d08ba5cc418f44f79a522f0c6a0895d154113862c5830a879b0f3475644d5871a4f02259c58527b912c632b91a489171e4424542ef8f5a0bba0b4cd371b9a47b469f41538286054c75c82870bf205a2253c38d08de4f0213dc27b02d1126e0b7882a8927119c7d18edd1bce3c42142c60108ce3e8c3f197091bce0a1406d448f871e18b20acc0a502b1122e2378a2a88eb49e4936445b910a22542024425a18e1c4a210c6452b46023a20fd13514060e5c83b44158fc60ea61b783a8881b03c40748e74875310d41fd83a8880b45344989658870b1014696423d870a08f48814409833650aa203cef90dae3c82202c2fd1b290fe632b8ac487ef0df463e43f3927a251c4428895115e3eca1f5c71f15e50fa6609850687b31c9463843c981fe166a1e1c5b31d790ed67a48a2085970ed416543a58ef627b219ec341136d01d60248074863703bc2fe408f811e2f72187c0d913ad0c2e3bd897885970cf435d429f93822efa14ec1f509150a1612584aa83ff41b47cd41f385ee107c51641d7a99a19247be8e84837303144e4853882b72ac42518d4a82a30cd4ace4147ae9a41da047c08f012618ea0a0c43f11264c92098cea100dd02fe21790c48143346c849406f804a) (q (ReplayFast.packedGroup 6 0x55e04e906b01fe040c80580f91de204141fa84231eb60eac22e906302ae419c2f787bf05c9117608280f91de2040c80580ff013a41ac1fa84231eb60eac26484e905c9055e081900b013a41ac1fa80dd020a416407c8ef101fe39242118f5b101e21644048063018e05ac199832f20ba415c0ab822b037e070c7f481192929055e082905901fe392407c8ef106b215140ab44239016026640b809887eb07ec0fc81f720ce41747d685f31d650eae830880f10b22024419809d20d603fc72480630206402c07c8ef1020a416406e83ab0ab6112483186a107ea176c2f98fad13ee05947f48109098238a43e981bf08174ab482e43f58d423acc16b905d1fd212149ae43ab901222dc91180852322038c82e90570756176c759906707cf1e4c0c08fac87575a1c1bac71120c5027607f8e4901f23bc401d80dd07560f9ca78807707ce41842b1837520ce041482c833501fe392403180f91de20214081900b01ba202404e891703ea3fa21f3c37520ce0eac82f810520b20cd407f8e4900c603e4778803b0206402c2f7913320c6157c2a1920f1fd2027498f4375820a416419a80ff1c9203e4778803b010a040c80580dd06e90f867198e48813b202c40b88090756417c0829059066a03fc724806301f23bc401d80850206402c06e83e12322245c82e81f71f5a047c04e854320c618cc24e81bd037e27d420d9056813b027404d8305037e525c82b43e18ac6157c830951b20c50f3ead98a0287570eac8308563020a416419a80ff1c9203e4778803b010a03741e792650206402c06381fb03f207d40fb906720ba3fa47d692c1288a18c499843cf8206402c1e781fb03ee419c2f98fac879f0eac8308563020a416419a80ff1c9203e4778803b010a037493243c99c223d6a1d5c10520b20cd407f8e4901f23bc401d80850206402c06e8ddd20ce0dd62b281fb24c90b9e72490650e6e146c343905e835706ac17b82e686733a4c5fe4337989a1d02193c971032d0beeb1f888311f248749d98339277d0be6afd832685cf108c6f642c38f5a10ec05197232ee50abe93d9632854f35b438e8dd2850b039c988427da18247ec7e4427b8cae1d0c2dd42358cae49f475641c9838a043404380690ac60cd441291e7170a067a0d1c4bb0a861bacabd809a82f3102c2e9417381124d1a00ec85f003905be272816f05b60b041668b75209e41a490490c282df39ec36686d71cf20b0c72441538a7e14b209ec7490b2104a630d868280c304a409e8f4907ce0182094c13d1d0602f46908e7d00b209ec71d88471e9202b4094800f006e109426384df2b8d04a60b78391006604f47418e7d00b202f41b7828904f638ec4238f49015a0f9c8ac85970c0a054c14281290936127c3fb8234827b211c7a480ad07ce015c0b98179039205340d1903704fe0e3cb1082f9027a0e3cb1082f9270209fc13e82a70e0e0a163418284854f1a0c3899115050b01bc23e427d84fa17c209ecde7027909f6388850b0c3107267a480ad07ce284415382390af9068e1f38f4902f2015c2c0827d08c657ec0c284aa82e73d241f380570c020a14247817904f9041e01b85f92b3102b67a4824f1e7202b4232846308ce1fa41f38057020e05cc378871303461ae42bc8ca301021c643a0948305cd068e389856d01b6020437083e105cd05ce056861308ca0dd40838f3908c6119c02b87130dda0c3c2f64107849e02b423284670fd20f9c0b986f1020e0f2c1e9817703461ae42b8868d0c5e1db20d1c107015a0f4c0b983e7079641dc0b783cf0ace0f240c1d05505bd041e056846502e6093c1f386f10fd20eac79c846308ce045c02b81070ace3a1c04081970c262284a0c8c130a7218e48848576820f1ae42b880db0102041cb86819682e73ce4056846508c6119c02b8de70c2615cc94994f9059e17b2056c7e907ce3e549de8bab049e060c3d8836d1e92124c05681731bce068c3898e870d69068e05a85790d7102b602b8e811256053202bc42908ba0f9c5d59071015a068cb968429071a3cfc4a682b300ae0f9c3a7943305f60bf4b94845d039212bc7c684ab0f5a0cdc15783b500de1c4c21282cd059e1c1c2fe87c6855f0acc1c6842908ba50cc79f82fb0e9e25341f38057015a5cb438984250e0e05a485c9473055d0cde2cb86fb0d8206843af81f100ba10941fa847c83930904056c429071a3cfc4a680570e9e50cc17d972920e21174056846d0e2604c40d083e709561fbc104821f022e1c8c38386e10e82209c2a8947312d61e7c49d90fd0952072484c90851e2642ec103833305aa21f473a41c9892e1e7c49e884b033206bc19b81c8892f3ba435f90b70a7e3c5a0e4c1c9155a195c55443379c0a0cdc2d741af835e125a254d0b9216a3c543dc853f092f2d3438f8d7288fb0abc0b490b8815b0accb9480ad0dcd06b66b68d710ef235d2056c0ad07ce10a41c68f3f129a1d3ca1982fb2e52068423e9603285e327c6f3857513c204c415b82cd059e41a40d68e79218642bc3648f1688fb06841f390bf059e04c2056c05707ce10a4838845d0c9e02b415b83d72b923dac31b87ad030a12ba236d72905661b9a1b9c5b115ed02b6b9482b302621b9a02bc057015a11f405684a907ce0e3479f907108ba11b2056c4a900ae41c4214838d1e7e253424b87e909820f9ca1982fb2e52) (ReplayFast.packedGroup 6 0x155c08185490e22417c82b80e308ba21ca071c305065e01a4176944b04aa40fc717845d01c608041028fe9023e3eb213ac013010a01a404e90650aae040c06e81fb04ea0c6c008920d104223641e492130b1e392429f854901fa418c82f90590eaa0fd48344275802602748328557020609d472480fd20b20ccc197905d20ae118c46e88db241623343889063097a14fcb4386eb0a56177c7f4861b1f5a106c0de44638206027483280dd0b1e14fc1ba4275813a41942ab810301ba0f2446e854b0b1d004e04e90650aae040c06e906b0026416407e8e4904ea418c29f846d0b1d09d6835801320b203f47248101201601a4081809d20ca09d42318e2b08db0f2446e446380264164080900b03f603f4724809d20ca155c08180dd01961c9c394868920be0f24483866307c3186ca9643c98206117213ace492016021404e9065020600444048e3280270214034809d20ca040c19a874d13c60c6c46e900b244603ec1f0400384c64184833800320c603cc724809d20ca419c08182750026417a13ac55700825652009d06301ea402c07b905901e60274832801325f205ae7248275207d004e0fd8069013a41942ab810301ba2024407881302d62164471859506b608c2001c0f5201607ec07b905900d2027483285570206037400197ad13c641a4835871120ae0cbc190801324160f22009c0f720b201a406e80130972208482f921307e90f26081809d20ca03dc82c89e320d6155c07a900b03f603cc72480cb018e13c449485db0bbe1b2c7d687110dc2415c3da8eab1212198c30d84cd0a721db4019879102f5000e07a900b01e6392404e906502060374236800284c7419c231826320c60f24778846d81ee11b21e4d06708c6098c83183c91c9203f4236d059066a0cbc232d06b0e22415a22ed2231c650f2613190630176027483285570206037406583c91012204c48188e30b1e1524357845d20bd108e0e18fe88793040c7194263813a41942ab81030846237446d9223119a205c131905901ee03f41f08ef084c7040c04e906506660cbc82e905708ca3bc429f8a13207e098c23e905f00be38cc72480fb08da0f24805447d8d4e390430d861d037e2efc7f4446d8196030c2618037228656ca232c10301e63aa472444238206027483280dd0b1e14fc29d8ef120be03dc82c83350845118e04e906520ce155c081800d1de203cc07b80f51c92416423289e32f5a118c835906920c60f043de905e88cb3924805809d20ca040c06e800380c6237446c92230022000c03b44638d5e040c04e906513c65eb483590690dbe5afc1c586e0801b027483290670aae040c06e80cb010a00347d68065040a245c41488d9121a163c2a4853f20be418c357845d8c3619842ed8fcc801b027483290670aae040c06e80cb0192030c006900b01f64b147249059007601dc72f88130a92238c82f89e308475eb483583c120d1054e724803b013a41942ab81032e3d0036042809d20ca419c2ab84230bb611744588011001a44cc0a9906288bb040c04e906501ba032c46c858f0a923f3482f4423a0ce07ec042809d20ca155c08180dd0846245cab188d90c36163c29f845c8847040c2fb89e885cf3d6c1db90628207027483280cb0186108c08190690a3e1464724905f01fa03cc07d805309863f346ee90591de2402c28285db0bee17ac83387550d2207ec7d6806508c60ccc19a832f20ba41ac82b9377082e386c1734463813a41942ab808501ba1fecab1853f0c361176357906285cf0ccc82e87351259040e211809d20ca032c08183c10dbe417c173941101fa03cc8318eeb20b23bc41e788151162392a081c423013a419406e80cb018641ac2ac845d20ce118c82f868709863f34365976f0dc6176c2fb8fad00ca08140818e4908ca416407b81011de2402c042869108fa3d6c2eb805d2b661be4236976720ba06fc1a0828488fb071c8ed964688db031c06480c3072617e4535446580ca419c835809d20ca037406380c901860d5c3a684651de2016407a83930bf2402c53584ab20ba4ebc4ef833c88cb0274832906b0e9a0cd4833855901ba0214bc8951c82070274832855901ba03f407980fb20b23bc48058335010a47bc081446388ba419c04e90650ab2037428d8e4901fa03cc07d90591de2402c3a68549079e1a44ac5445d813a41942ac842301ba3774b8b905f20c6146c045853b1c92064407e80f3030e402c82c8ef11f5a0f3c19a806503ee47ba211c09d20ca037439b906101fa03cc07d80690aaa143428990591de2402c82f9069010a040c40b815720d60cd441081d583ee11220abc0fd20b20274832855501f6402c0798ef10206205445892290846055c269906282af03f482c871120ae07540ab4449830e3eb2211c09d20ca14fc83183f58e22415c35f944b207d040e02983cf0a7e418c262810309c6175c7ad43cf9426055e16a903e820713ac35f903e813b03e407f8ef11c924c7c04e906b01fe3924081900b01f23bc408290590186202440592231162205c0ab83f508463d6c450906708920f3c82f851d20d21b7c2749411096e418c2a1855d0a590f3e88c84c30d5a0f0437486c30bd60f3a224ce4900c6021483094f10892145c2eb919101c641a482e90570d7e40fc43581bf03864564a4b8fe8876f06fc0e18fe902320eda1d5c71d0445))) (q (ReplayFast.packedGroup 6 0x119482e807d20d6105c8c981252a2e0052232c07308b2402c6ee906108da03dc82c809d20ca1554031919110120bb21c7c07300c6116480580470006040c04e906501ba031c377812102f641741c781811eb600f46ee807720c220242aa846d01ee003c82c90630116464222cc45920be030c06580c919b641640638cb31de203ec72480030ed21dac081809d20ca38cc404922908ca14fc83184c50cce3fa42498937038a3d6c08d805d006e280c135903f2896415a249c0030192030c180830d060a40fc82b826500be0e4c17f4465820638cc40588170076000c06e80c9018652ec509809b06020c140e4903f037e415c7f4826500be0bfc0e2839309be0e1c6098f5a88b3030c06580c919b641640638cb31de203ec72480030ed21dac081809d20ca03742a484591fd238b4a5d81c5061a3d6c81f811b140612dc9c94459818e03240658cb31de2027483285490186336c82c80fb1c92011c0e48927102a22c43528c1f05ae055e30d81568393000c3b4876b01920c04182845882af1a9c831404788ca011c2f79060808f055c82f80f31de2011c04e90650a92176c72388b9119a205c0e444658bb6055c82f809d20ca39242f7906100821b920abc09d20ca055c2aa8ddd20c11166563905685db3924173c10324dd055e2ed8003013a419417685ef0be641847d681571c920b9c72b900b227e27dc7f4823f0f11055e83080030ed2040c06e80cb019203f407d9059201607dc451833520d61f4c0ab8f44879f06fc08b815c876f392401d8085020603748e042eda0ba030c06580c9076e402c66d905906660bb477880fb1c9200ec042810301ba17cc3a98fac876f41742ed810301ba07e41db8e4901fa416419985ef0be641844518fac876f0274173906485db027483280f301ea392480582e78bde11948304275813a152c8324263876e3d6a0e4c0f31de203ec8058e111eb60374063809b05ce06fc0e1861b0013172c7f440038006098c83084591de200240e4905f013a419407e9059020609d414ed06b0e9a088a13ac069013a41942aa8549053a417408180dd04ea271c3fa868f0bb6163c88e8e46853b03ec80580fd20b20214081809d20ca037419981f923224a0440a8755079e41a213ac047013a41942a484b90206186c13a8fe90c66418ca9986a684eb0274832854901f6402c14e810d02d5072600480fb201603f482c84591de2021404e906504c641842aa806900060374065805304ea14fc83184c52db6199c271861b1fd2175c0fa8f5b1c2e07248f3906b104a1c4476f4275801203f482c84591de20274832826320c2155408180dd04ea40fc509881d11c63a9c2c8906b0eaa055c8344275801203f482c8103013a419435f82ed20d105ae0c68f5a80131164778809d20ca098c83085550006032c06480c31c9211b48058cdb20b2002413a816b09261afc82f4493820612e4719803b21b905ae82c903f02d6494c509400988b23924778810308ba000c22c809d20ca030c06580c904c64184236900b19b6416408188dd0012123e2c4822280131164778809d20ca000c29f906314be098c830855502060324bd689e320d241ac38886dd0eda1f34004446d9de2392401d809d20ca155408180dd0792119440c8857119e2374231905f08da163c4fe853f08fb3fa4b6e906288db0274832868f183e186c2a582e781ba031c708809b1cca0b9a231c5550a924df438f859088b3040c07980f51c92402c937880908b2118a232c5db0be621a47d644638206088a22cc8b70006098c07980f50636417c80580f720b2392404e906520c2155403481030e9a1d54835906907ea417499386cb0dba4a142e8940d20c50fd621f8485232212ac4e8431b81ea402c07b905901e6392404e906520c21554034810301ba01044d080770d96202440992231162238c18d874d20d64c9c82e81f92fa2392c1ba90568637027483288b71c8e176c07a900b01ee41642aa806902060374b49859520c61a3c16b8fe9010e07d403e832108c9098e00180cb04c60c6c77880f301ee0b9218dc0cb0006098c8348ddd20be17bc081809d20ca03742a4831b20b203f4724846d027a41ac1fa950f0f9a1ada09ec55902790fd682f809d20ca1524001810301ba4ddc52f90630aa6163c34787351fcd0c6e001809d20ca032c131906902060bb63aa822284c717bc69394408007027483280cb018e0324833855700061a4480580fb196604047248ef120b2038c830826304ea0bb43df8509025a44ea176c5f50bd63c3213ac103013a419406e90691c661d54a3342638006038c83080c70192032c04e906520ce1a448058cb31de2152482f976f1f99038e06380c90196027483290670d22402c6598ef101f6392401d810120b2040c131906304ea1624071906b066a2654832854920be416418692f9207d09d61319063018e0324065809d20ca1a448058cb31de2021407d8e4900c6040482c8557020609d418290570e2241ac19a874d08b2391432d930711c109d606380c9019602748328691201632cc77880fb1c92040ca5d4263813a4194348900b018e03240658cb31de203ec7248557097a0274832853f020614b422e88ce8007419c131906100063bc413a900b01f6004c0a99062802703ec724803b0026027483285570206397c071c10120b203ec724809d20ca) (q (ReplayFast.packedGroup 6 0x3665f82e4801306147d640038ab2155c8358d8320cd00060008ef101e6392403180f720b2003c8338013201607ec04e90650d2200342ab800302060374063801120ae0024180926f02662024407881320ba21644718799046238ac7f4835b100d004603181fb0aae0c84911926e8013000477880f31c92018c07b9059001e419c009900b03f6027483286910aae000c3b4876b01ba032413582ff158e105c7f4905d010e12148ec4001801e419c009900b013a419434885570206037404282750b1e236c46c88df102e2164004822f01360004022803b002240fc72482cd20b20d6404f4009803a3d6c009900b001a031c0df81c30011007604e9065001e419c009900b0d22155c08180dd0086071c173905f003a55f404d401d801a027483280cb0a7e011a009c00f20ce000c06580c7019232cc0808ef120b2004c7ad801d1086015418083050392415c7f4820104d60bfc0e2810d25fd015600e8819018e03240658cb31de203ec724800d013a41949be8a9d20be011ea969062803b031c06480cb19663bc407d83c91c91004e006800f20ce16f47f482010006004c13280c70192032c6598ef1010a03ec724803b0202416404e9065001e419c2ab81031c6642c44058333066a0cbc40b905d20d6415c20b82ff0e220c0454e90628027031c06480cb19663bc404280fb1c9200ec0809059013a419400790670aae040c81f8e3321620c344058335065e205c8359057153a0dd2006c61b001a004c7f4801d1de2070c0e2900b1eb603ec080804700b60b7a023c0030c3600340098fe9003a3bc40e28f5b0236003c3f983ce803b003c001876b0c36004c3f9863f1fd200340df80c301ea402c0e08f5b02360154bb4853719bd004e00681bf013a419400790670aae000c06381250f1206d482e841d040e415c0098ef101e603dc07a8e4920b2402c7558691090a21649004013800600340df878920ba049406381b5083a415c0079067040e0274832855701ba004c82c80fd1c92018c1e497d08027000c00681bf024a031c0da841d20ae02243c4905d1d62003c8338207013a419406e80131c9203ec805869102d6033a009c09d20ca003c8338557020600ec726400d820600747788047201603ec724800d002606147d680e32dc602ec7f440e388ba210a05dc10120b203ec7248103039224da009c00f01c641848338003040208141038fe91f5a41741e59446801b011c80580fb003a3bc4007906702ae02ec006815320c2004c831415781ba02748328103001e419c2ab801d1de2011c80580fb1c92040482c815705ce417c00186610bb60bb47d686ef20ba0ccc1db415788ba241a023c01d1de20274832800f20ce155c001810301ba1a440fd826320ba055c7d682e720be011c176c00f20ce032c2ed85df1f9a4182173c5492afa3902131c00f20ce07ec04e90650d22007477880dd045a05ae007906703f602748328691010a155c08180dd10a6216c48188e30cc6163c3db853f20d6418c3888eb1001a245c0349060803b0274832800f20ce155c001810301ba03cc07b80f51c92416480580630d2200740ab905d090a08bc1fa885282af07ec37785db008f1984486885b0459007604e9065001e419c07a900b0d2203cc06e8fad10c2215c91182ec801f000c081809d20ca0374023845920160e3c007905f02d639243ad80411012202c407883f102e21640ab8fe9003a3904912822d1de21a3c07b8c1f20b2186c242819f20ba044c173401d801e417c081809d08b205ac724875b1026238c40788590006011c805838f20ca03741318ef101ee416400e8c1f0d1e278c118906b090a1fd482e401d84c63bc422c900b02ae3fa40e08f5b00aa000c08d800f20be05ac18d8103013a39243ad88091162007483280c30c361a9c83184c919be3b0cbb44157801e417c081809d08b205ac724875b101222c400e800320ca031c09281b71c52055a131c00f20be040c04e845902d639243ad880911620074805800320ca031c0e182631fd2418c09281b70817186c353416b88b2402c0798ef10816071c0b5440b801e417c04e906501e63bc42a480fd20b20074001804708b2402c1c781031c82205440e883f11c63a9c835840b0dde1e243fa8fad17023fa2205c0fd003a11640818464803b003c82f84592016040c04e9065037e102c07e80f320b23bc42a48e41103a238c753906b003a417425584851981102e2058fe9037e003c82f8003008e1164805838f0206027483280dd1c921d6c0208e2d1012203c9128ef1107e216407b822d20b21a3c2428c1f20ba186c377819f02263eb2205c1bf001e417c001804708b2402c1c787690ed6040c04e906501ba03242058e4900c61d6c71692231de203dc18d80a320b22b1ca8d905720c6154c190440b837e003c82f8003008e1164805838f0206027483280dd01fa03cc82c8ef10a92390440d881d10b2238c753906b003a102a007c00f01023922232d059201641742558a86871f07e40fb905d05cf1bbc7d64263838e098a00aceb51fd1003e22c900b071e3eb40fb807300c6000c04e906501ba3774830855508da03dc82c82e724460c8482b826b002a022c04390631fd204940074015800601cc22c900b1bba418423680f720b2018c1c78fad03ee0274832855501ba0b9c911832120ae09ac023876b018e) (ReplayFast.packedGroup 6 0x131489980010d5e583c3f9911709c6419402f96c1026205a20a9c56724e104f67d6812503ee00447ad813d20be150c14c868f026504f62ed8fad0d5a4184b41964e8267000488b91232ca104960088f5b2c8e20d440b85451c210476b238fac8237159c08cc0010b35045634786a1045a07ec833411380220dfc7ad410386920d5482c905d01da4ab207ec0010122328c83380111eb624842b6900b137e03b40fd8fe90382187411696c71c2d03de7d6810b0d39037e0088f5b000201e40998ef106021d7a04fc09f05b60b54029803b20c22124050906701be03dc385800101fa0d3c41386730e8103f68ac943f248903de82c829d20c9037e82c90650af20a7204fc03b013e4182050c5df0891027e83290690a2641a483282230eaa416402ec2cd0d8500ee01d84c32266140c06b80010769015629f84e300b23bc2022c0111eb6086410782151f5a402c7f481c110c100ee82f868f20ca00ec02280478322392201dd05f0d1e4194805803b1c92011600e8044807744cc224905f20ca418c29d80ef0d1e00447ad81f705323bc43fb81bf10c221544668e4a803b5c8493c87bc80270a0c0ae4011808e004408a905e80230154008818d1c920174778803b01be1a3c00e90650d661a84805906703f6027c831855d0976150c0508fe901fa480400980f7119d004e2419063002614ac30d85cb042641742428e2120b103f642b80f7a4464c7a050c1c303450076023818d1c9200742ab855320ce5c5c831405580aa418c04fc04700221834899405581424194180801100260634724805d1de200ec023868f0aa60f5400e851f20be41a42eb8055013d0286180801100260634724805d1de200ec023868f0d661aac35086b12016419c0fd8e5d1bea4f2c0e1800b1fd244cc88981190996208a02ec00100264d0a023c18d1c92418402390650e6e155400e905f0bae007482f80eb0026004434780011f3a58f477884c51c66418c409853f0535011e83080110026063472486b30d561a848059067008e417c02e8ddf0bae3bc40c0860d0c2e3eb42ef88490a2e58f48ac8a93287e41a401780a10d7e10ac09881bb08462b2a023c0110d66402c3509067031a392407390610a22010403b83e71011007600980110d1e0074b909279244d004e008868f037e03dc77881df03b2402c7f481f5008e417c07e906501de08b442b92232e42004a07ec0f71de2078c089404781ee3bc40f180111bea004c07b8ef103be402c0ec8fe903ea004434781bf20ca03bc1168857244649bc07b8ef103be402c0ec8fe903ea004434781bf20ca03bc11688590a3e41a435f804681ef00440df868f01ee417c0c68e4901fa402c081906501921cdc08ac4c30bae58f2064c0df1c660324407906710b22b82081c1031fd2076c089cdf50021040e07e900b031a392407b905f012a0044324868f033227f40f688570f5e488c41b8e33020600442eb86a12c7a419c0c084c31f5a4184089869c820754046ee873681fb063407b905f00ba06fc00881d1046e09247f480fd02fa3eb207ec6b3022607f472480df00c6021483280fd106603ec0b285550aa6176c022906081fb419472480df102a2024a388e3320c61cdc2629439226503ee0fe8833107e245c8f29469065a11441d8840308ee417207bc0f701be004a07bc01103023eb40c684d1037e1a3c0008e491c5a4194359900b10c2215c9118e33290e53c2079ce3301be4d4a067c57901b503260778e331016203c40b885928e227f423e40c381de11d205dc57505ae0854831840b0d090276000807d066641ac651905c807f3d242aa800111ba1f2419680db0af241ac09e8173066a14fc82b905929323bc200ec0010a924d0c778401181760634067801d013a004200ec03f20be00049a18ef10a9203248324011819e00440288d111c6a2a5a008c0cf0002063401f80c30022304c30781811f5a0074889906129e221242ef912320cd007606780c30c1e00040c68e49007e417c832801d2686417c83297211026238c4058817101222c40738ef108c64184071d1331c96418a067c18d1c92030c01f905f037e165c83280cf1c5a3bc2067c01d037e078c0ec81e51fd2021c0fa8223031a03bc724806300825c849128809101e120c42c822d0b06245c196835b20b24d043d382e2819300042a1859d208a3a1c83140c3807e417c008818d1c9201040c5900b01ce06047d686190bb604ac04e80771012202c41988b31d5e24bc00b811509ba17242cb88ed20ca251487b8168813b00fc82f8001003a53c488b9064809f0dec893917a807f063472480110186062c80580e703023eb430c809d20c201a402e84d1025658f425b84c520c6022c2ad859720ca1cdc43485df0bc21774833804f1832173c47288f901921afc3d2903f26ce00fc9bc83791012202c3b288b104b61fc408986210a610326834915f0eaa1d2482c906b069215e4a1787871e89030e04e90610bb60634724818b0302402c7d688690b2e419205dc18b2015015608e811b098644ec02a95b2813f045cbb3409d8022017498a40558bea141a023c80f01ce49a481f40118b2e4194008859720ca175c82f801d0b8a18240c68e4900825c8440588b3176e136483084bb008b44cc831401d8a36004e0c68e488023175c2a3905e801f3924043849126ca417482c83331c99))))) (q (q (q (ReplayFast.packedGroup 6 0xcd43a691f10f52477c3c184ef0bba0e0c12d892329b100fe00490630116037c2c58951232221e2011c04520cd005e83380012d0200447ad9067007e392401e80e700ee202441f88332446008c0049063001a41842ad80690116010c7788059002e3eb408581f702c6245c04d821504363fa482e845125a9005e833802300863bc402c808d002e212400690610012418c2ad84bd00223d6c01f8e49007a039c03b8809116e13cc3bf922300d2022c0008219013607d41c781f91fd2417408f944519460f4c83592d70da600dc12a87ed021e044497285ac8137023400490630ab601a40458001122e0cb404e80db20b215e4835817300a7526482b403f8046005c000804500863bc4029803f012706fc7ce40538c26027a01fc04500863bc483280ef004607540298073002e0024831800d20c212f42ad8069043e022c0498fe9042a026c2bc906b0152416416d816f20d25b54905803e81530cd43a680f08137023407780730012418c25e855b00d2022c000868501b6186c19688211052209498888cd1182216429584f3020616240b780f120b1024e000805303323e740558ffd184a1862021c0111eb6071c021404580025a02011c001008a15ac0118598808b0024831800d20c2156c82f90650a7600447ad804b00125bd48314023a0be0024831800d20c2156c0088f5b0d1e1a8483280ef0a7600742c78e4911b6237c40b88591c223bc43fb81bf030e21847d64017801a4184004906300223d6c2ed85f32d0e01147d6400d843e000400685ef007617bc2ba85030996510c0048023002e289c3458682804717bc2ba85030996008c0008011001a377430c8b912dee452434280a9032e08547788f3b01c5005e3d6886c801b15d49864009801a3bc4004900b00223d6c0e3811b00850036004900b002e417c0088f5b0002046c83280ef001a035c2a8856f0ae215cc8309067013641ac28681fb0d2208b40df81c10fee02a47f48e49003e5c844d080c3036e2024715861b12061c94331400d82364194004900b002e417c0088f5b01ca00342ed85ef0be641847d685550a1a4ce4022d1412c8d003600680e5008a39243fb962708761a6c0228e492c4e0c043fb81bf009a046c832855500d20394004900b01de00447ad82d71fd20f7c043810d03ea1914342821b20ba396482b8711293241ac82c83410e9a0d92022c11b20ca155400b905f097201a405d80e50c9e002480580ef00223d6c02585292e42268440488b7107e391c3bf80450d1e0b5c7f48087021a07d40e08939033e4b543f690eb0b560df435e9170808b046c832801720be5c8440788590aaa01a40728009201603bc04980111eb6000402280db065a03cc7f482d70c66199c351868d0066008c5bd8d23278602aa079c08703ea070414240e58012402c08d906501de005c82f90670aae07ec348809b045a06fc3fb8e490a36030c9ba409b90a6026c006801720be215c91197211c92482c83380a11c8d02ee00b905f0a1a0032004c00102a6419405d8009001b44cc830400381aa419472480eb00c60004006905d04060b94001881f2fa2415a004c0090aaa02ec060801720be06447249721101220cc91180eb00c6000434e90670d4a0b5c1b38fe9065a021c0fe920c818300447ad810b001102ee00b905f01362024b9080468137176c00b905f116e20cc72390610bde0324833406f8d3a177c41e88c12671005e0088f5b00de3bc400b913320c2046c832804301ca071c0e2900b1fd20644724873710fe20240c28fad0f260304833406f80b200043af84c509c6184c30a80bd0512046c037816920c900560088f5b0416084400a900a8087419407280111eb6010c04d8e490176418c96f94708177026c72480bb20ca00447ad8043002e44cc39b80f2813702ec83280e500223d6c02981912016061c7d680e320c2155409d9063098a05f400b809a82fb010c4af91d08137024c83280e50d1e1a44833857105ae3fa404d81658b0a123a04dc06500223d6c02180010136483c0ce832d1f62417209dc55501ca010c29f84bd0bd2026a071c0bb0322402c0c38fad03ee41940088f5b1bba04ec83391330d22418c29f82988177419482f8e2d1c82392440a88b101761434830813b01c502ee832905f1c8220544588e2d1c9215240088f5b008602540b29061027600ec899884920c606443538d11152e19440f380bb20cd05967208819116a152425c84da827700447ad80430bde17dc8338fad0192042c41a8817239e390409d905f0b8a014c98a40f38a9603ca0abc4c31d861862064c0111eb6176c2fb97331f59005e26285db00223d6c00b81572e2e17dc8338fad040a57bc89f880f1c6605947244017802e046c8324017802e392430481a2802f03940be90610aaa00447ad8043098a176c03b8809116e13c400b81bb1f5a17cc83380c90386402a064c0111eb6071c34880c88387176c262906102fa03940088f5b008601dc2aa8809116e13c400b80090377395c89f89f70d3a3fa433390668347131402984e282fb13142bd873702cb014c30484e282af5c5c83381570ade44cc00086af0c360594b6b906482cb176c0088f5b0002155c2fb8fad142a1634348858502ca402c77881d31f3905ae2fb8fac82cb02140088f5b0002042c10288bb2bde0cb441a8a83102e38448054157a822) (q (ReplayFast.packedGroup 6 0x564c006900b01820614007857520ce005c72485db0d5a4194075906b0aa21b2c0088f5b007a0024831808b1f5a0814011801520b20cd49324023840a005c72480eb20d6018c0049063011600447ad905702e60cec911951d1042576448588cd0e661cb432f85870a5d0056007857520ce3eb410280171c9203ac83580d701b2018c006900b0012418c04580111eb600544049223106620fc4ec880320ba0ec424c82c508ee390c7f44015802e3924075801128ae3d6a001c0111eb6005c724803d001e005483280eb0006377483392db0191000e011800f0006564c38681568047008c00a800f0056130c2809234805700ec0074023801e000c26180090a061a1c9c18c008007003c006900b00062ef48324003a0d2005c724800f0a3e21240b580171c9241a428f80111eb600f40758077101220cc911857b1e92003c006900b000257bc4fb82051fd2419c2ba80031505003e006900b030a005c7d690610012418c0088f5b1c9200f4015800f00465a1a007c0111eb6003c7d6810b0012418c83084bd0ab61cdc02290670d3a129441a402b9c92003c7d69061001a402c2ef90670056449439b402b80223d6c01e800920c6418425e855b008a00b48324023917a230489f8813016257ba00bc00d0322402a007cfad001e419400ac00d26d2402a007c00920c6003480580010a7e14ec778905f00b2285c3af849f037e07847f4800f01d6011a007c1fd00223d6c0859061001a402c0049063001e20d441b88410f92067c196861d20ce083c659857920d60cd419d9059062a415a007c1fd0af600447ad810b0012418c830855b00d20034805808b0d3a419c10781911c921cdc01e8077001e03ec404400d80223d6c000800d03f60054832804301de1a44778802f20be3e740df822d10ae20dc00b9061012603da00bc00d03f60054832869101de010c778802f20be000400b8f9d037e08b442b883700b202ac046864f043e002483180111eb6130c02a864b1c0a0f7c0118fad2c8e176c05e9592804706f408f839300560a1c17940178046019400b4023801a0054832869101de0024831855d03f6022c0088f5b00462014906882126221fec41b9213037e07047f4803f20c2024c39b8fad009a553201fc015005e417c83284c3007e3eb4025874520d500fe000801500863bc4017905f00b2029c180808d023e3dac9c480371c3e100c20d825505d6415a011c02f20be00fc7d68023012601bc835833500a64162049c01520c2024c0c387368127002483184bd2446482c00a906501de00447ad8b89009a5764724406f898617dc9304023802a010c778802f20be0034832869101de07ec0008022807f00540218ef1005e417c02c800d20ca1a4407781fb00223d6c000803f20b2014c835804b106a20dc42e8857045a06fc05380d3242a0c0482b903f04b24b9a025c0111eb6042c017905f00960032029c01500863bc4017905f00b20cec029403f80223d6c085802f20be003400a90650d2203bc00490630aba07ec045815120d600fc2c988dd106e012eb23869d0bb63f54830403f80223d6c085802f20be003400a90650d2203bc0fd875506b641a411883c110ae418441b869c805f00540218ef1001a419434880ef0012418c2ae81fb011614ec00e8e49005e1464286906920c2061c16d82d51f5a416403281510c5241aa017c0ef0b1e237c42c822d037e1fda011c857012608b200bc06300463eb200ac015002e00340fd800920c600447ad806f20c200bc3e4804b106e00fa025c01500223d6c00b905f009600340fd800920c600bc3e4920b244601dcb43804d1c9101be0009486807f53c40c380a1023900be00b905f0012418c006855d00223d6c07380ed1c9241640c382db1f5a41a4085850f00dd005600a8e49007e00042ed804d20c2444c1968569005e036c01a800920c6061c04d8fe9027a084c778905d06663ac41a090592e7627ac8358df510c9026e00a8e49001a00fc0c38fad0166002483180111eb6070430e8e17107e214c08a8132809b0284006401580e600fc2ed801720be002400a851d29e241a42b4922d0a11005600b8073007e176c196801120be003410f8001009a41842b49113005e036c00a8196809b00447ad804b016601dc404832d0012418c2ae800113421e4c3658fad002a01342b68336809b41ac3938222802b002483182112d1e005201fc0b300223d6c00b905f00960024831803f1f5a0134724809b20c253c432e409b865a00042b485f722261424424802f0a3a4d64834905d0dbe0d04835404d889200fe05c800920c6005c82f84bb00223d6c025800d03f6022c0859647003600fc72481251de2013404d9058809b0134166903f04b2014a04dc00920c60004199832f066a417482b906b01fa15b44b6403fa27e203c089401781363eb40088f5b001a00fcb23883710ae005c04e80b310c21a3c2cb409d801a026c7d6803f00223d6c085800920c615740fd808b117603840738ef11c9201347078f5e807f176c2ef803e8137061c72480e700223d6c00b837f101e216408a8596807f1ab48304023830e392200bc0111eb606fc0e38ddf1de10036833800920c6022c0088f5b001a4184034855b097a005c011906500861cdc077850d0a263bc40ea905f20d20b6c16a818720b240fc7d68049021600fc82e885f20d6) (ReplayFast.packedGroup 6 0x3e607e80fb01f103f655780df152d03ee32b819b2cc6462c47d8725122246ec68940f99abe037c68740f78e2a47fc37082f881e705dc3f295ed0ed903c606580cd0e760022075d4090b8d039e3ae81a10f3d03963bb9169127e41e4505879e81c7192488640df8b1618d204dc7e3013500e67a4803881bb135c25940d988760562069c3911b5503260178bfc818f37f40e640c38efa3f02060c6ff2b8902ee51491b8808b0ffc02240b1871a00ec2ff40a98eee43fc225826f0151013604f80bb0162030402682230186312c7a480390311030e1118e83189501361118f4900ae0e340d0813105120a3c13f8a5310920f4406186c10e160132061cf49071a294c11184d11062184c0d088490eea1e7c49d90fd127a239c38f8b31166e416c1d98e8d14763d9c599404d8eea1e7c49d90fd0bb649041118f4927021b1c14783d10e3e01343928b36818302c405d838d0182541c42480b302620a2411181af04f60eea060c0c11e920e3430c94e920aa05fc111813118950306a498618817702c41c6869f0e1e1e2c4e783ef0f5e472cb0286c30d82455402a85fd149a38dc4ea81230b5e1a0c69281271ef23f1415d82b71fea39dc95c9086816302c405cc70f23960fbc3c58f49184a1b0c36080550c46053418784c50b4102de38e8d18816b06843d140b18446018405981a1108a02d4058826f1d4220ac49d90fd0e3e2cf458f95a7166d02d638f8b0e816731dc11140b1ab560f42054c9050ffd027e1d58c26813b31846e5844b19f1026e219846103e5025e1b7891d05125a5a046c27717e501de1bc876c80a70fbc311402b89a2247a006c7350f1a003401540458fce52e2021c367113d00e601d817e804b1c8c41740199bb2111c682400f801e19b43f08bd8801f185c02296352da60064a67808d008a58d4320860d0136184c336800f0ece1e4431b96b3288a02d4306811729f200e4388819705a61b1c37d972b0af6134409882a7004a014c551402582620c9403b8131064a00140bc809f012e475c59d400f80323e94a67808d008a58d405a86410136184c08b809d008619b43f087d9001e036c07c802508ee411c428876d2006168c2df841120aa1b1c09884d100ee05e4053cb0b15ee2d5c21b8a46804b0114b1a94cf013a003c06d80f90cda1f8400c8fa5011a02d4320903918561c4429b8025064a1db42e08286804b19b43f09039022e010c21e90028033023433694cf013601144f295a3037e58d405a86410c1a184c021868f0032059c4b9817b0ece1da431b87112e564e5421d94f9004a065c01cc0ff2dad0096b95819505a60b1c13686c71a365b5c01c802501ba029c3388de11022394c6fd9012814f029c4088de10caa37ec38240a796162c745964019811a19b4a67809b008a58d405a860d013a010c3f087cf06aa036c07f80f913ca568c00c819700b2085c2df81828143101c796409f909a2b2a04ec66d0c82159c2b68c448137045c04d86410cda5be43098970811b19b402187e1238e023204dc7e10c82026c3b396b303b61eca04dc09b2d66076c7ed409b8fc216fc33687d90c825be402194cf17c6026c3e0818f02960604083409b8c8219b423880452c6a15b43f09430808b01140b391c70cda1f8481c8edd299e190412191511f2d01de19c871f06e50116021866d0fc2190403b810101361ecc216947f008a1f6a04dd351029101de021866d0fc2190403b863b0c6e08243b387d90e56104c8014077808619b43f08077011b11c43ed87672d6650f438a4077a99e15cc388873d048e14dc03b80f5011a18444a0408d8c821f843d9808d02620a240218117299e19b4320880108790236a6d86e680ef533c3368a83016e469cb594045849a08ec6264043849e01dc33681b10fc21904021804503fe1f6c23581b5006250ec38a40458cda1f845ec9635008a014433680430c8206c406380ff011a3e94a5b8bb10c263c441fd87cf0eda1704b68832681271bf43808222808b02340228edb1e210236b1a80450cda1f8432082d8808758d433687e1011a1ce44b987db06920414021408dac6a011476d94cf08d210d43f0866d08d63afc082808c808b01dc33694b703621f8432080d90196035c04996350ace303c2b680451855024e3f080d70cda06c43208249185615cc24887da811b063c5ce40778fc219048a2406fa4222d8a034ca61074501663ec86ef0ed900660c783ed00310156afb86c280a72b045658ab300460882026cb1f167a11ec3e59289088e193c5998b0f20620a2a025c19b05f5011e5ba84f8808b29ac11e80438ece075a01fc62b1b4900f647e889715b900ae3f187350e7e2f643c6802a807703141408293229614dc01b402f908a0ae2016c65f0b564a24591861e80575c6cb1897071be65b7c2fd812c80472b2c2778aa2803b3d0465240178ee6246c36d40158c8a06aa008c72b08e61f62007c66d08e20d544b9400d8fc62862004c67f089d000eb79909c8003005c724800f001a402c000800320be002428d90650ad249c2004c01520ce00240088f5b002e392401e800f3042032200ac0090bde003a004c00920ca005408c40098012418c001905f0976005c72480eb0a3614ec9c940158006417c00b8e49001e002483185690aea4194833851b2e42007442488090ca21e5a001c00f0986000c2ed850324c2))) (q (ReplayFast.packedGroup 6 0x11ac0a180830261050eae991732eba0e2a041c78f022e051c388873507161c5c3f296528037020c017400d8c8653042d987e3022e04c4b2e801b001a1afc5c8818f0316050c7fd819f08d6119cbb887f30fa2107a0cfc2cf0955006e321967c801b1b043f18643026254342eb84df0d7e451ca60811707f609fc82a8389001a01847a88353003614d46f3914f05c904060808a9b07f22b320cecb5f033a2114153419d984a2d7a0cac4df0d8d06262da84ce81e703cc1c6818882b71c840ad41898f2a1c2c15882bf26de1bda079c0f3026202f405a893d110a09bc0acd239162103ce08b815880b3524c143401b851e09fc3f1916508d61c545bd82390fa61f3c040819701e657b402c4015802a006a0c1c015067901f600a807c80eb005403a417d802a49920bcc01523bd05de00a91f082e70054a9e416f802a39420b5c0151175059e00a87f082c7005448b4161802a48320abc01523e5055600a922082a74d547f84151a43a23e4139413d969e058209dc52926c504ce837965e825b26cc0554115822a088a092c42908c20e02091cad3023f416c6c0411b96a2416c52041159852211405589b31a61044e38f8b6c81eb1c7c58240eba472486460540e78e3a2f2a055cd3301ce3714075870f0c1e185c6cf8dc31b72162c0558dbf09de49042cb90da815702f405540eb81ce371437d860f1b3e045c5f88a231b861bfc6df861500a6361462f86c30d821694268826f01d5039e6e1871f108a2dba055c71f16dd028677e880d0612410a045c08b21161d5485e408b8e921d2c84240898e3a358a043d02503dd02160f792190571020e1fb811280ef53241d1405fa17e1b4485640578efa398a01dc71f019100560918015127a02d400a893d024643dc09e401580ee0a2400a8885024604c4137811700761c7c87989a480770054442812312fe41e41ce80e71301005608b801500be045200ac08300be00ec49d90fd11f6212c02b8483022e0214046811b0c1200544ce811f133d021621682f700ae048c303941d133a269c3ba8133087e112c26a89908107045c042805f0076225402b81230106021c0448993280221d420789a713220de43c881311d2e1db41408c86810b017c08b811480bf017c44a8de90246270c39088451305017e01d88fb110a021c045812500be01dc13783a3073a04ac3b18b91010a1c8431289fa810b021c045812c80bf0494091803b02622214041826f00be0e8c1ce907902560de426f813b010a02ac83e80f50c9610bc44e94a9070a0a7c68440858246068435f808b010a05547928f17097e258405083c7201904b63128988824b2214058c17f04de0e741bc8039807217fa01dc03b13f200ec058808b010e23ec9d988951096015c241808513f6045c4cc8de9278e270c00a896e8163261438f8a048077251c4578123024a00ec098808b010e23ec9d98895110a212c02b808504de1c844c4811712fe41e46f493c7074626044c18b8b12c900ee03b826f007501de098812280772254442884b00ee045c01d90791bd2055c01489a8807723ec44a8057010602244c8815121e200ec4c94077825a045c47d889500ae020c043808902a20a4c14080b11492264ca0089a7081e1e4403b412d912a37a438e80830162272a092c895110a048c041813104de1c844c38117133641e46f489b10162271202bc123025a1e8409181250eee1dc43b989ff00ae054c08b970b134d054e08b899080af048c3b989ff0ee21dd43bb812502a6015c4da89bd1352118439a8a0c80af054c09281230ee627fc3b880572e1627320a9c08701123b9c13781230ee6054a0acc0bd05710556045808501123c943888f00825b04940968117127a2214030815482af021c0428969278e26c20aac123134a0c7c4dd41539d4227fa0a8c0870116054a096c151025904ce0a487ba825b045c099812d127a0554442808302fe00ec137928b0bfd055644a8de9110a048c18f89a881ef0bdc07b412d8e3e04b20a9c99b2766267a0a8c061024905263918714827b26b438e89ba82671c744cc41238266048a09dc13b130104ce61281330e3e1c84502413b8e3e26ea099c98d025b1c744c24127ad7e011a092c9dd0e3a274a08ac11512fd02864ff8085011202840938eef1de61c443668efa814327fc092808501123c0438880a0824f021436786d11e461c4415541258116021478e8ef48247281c38e8a34822b1c7c4d240d98b6e16cc2da81150372036401b411fa1da14a4062411d89ce234208dd3b912cd04665598cd7044e359a08ac035022902460488d08822b0bd46844113873a0322088c2d102a9043e8419095090a409a086cd051b9a3cd457140f181e21e3c6e880090e7a3bfa067c20f019d04062ed8a9b0cae0402083c71d1865040e2838509006a33f2080c65115ad03fe16986c0804b1c7401240fd8e8a4f6a07dd6590382453207cc71f1661009677080fb037e176c07c80fd1982162c012823481fb550c07c40fb84f628240df84030cae1a3c07c816906161a4c2298447122230f466b888511f61e54028966317a6358cb1f83c31a9903e632b877b01fa03e46898725298a3a5413489531a2e33044428051177658fc30a8d0a81f303f407c84030cae1dec448858b01be0c2c50082a70d26114c22389111872334c442878b00a22f3c1e1963f1a91) (q (ReplayFast.packedGroup 6 0x365a0aac4530771051e3b8847b1f1256ac3ff872900920c0c94141278a2a013207cc51f009903d610d847e819f147402640bf8a22013205bc12b13e1027e28b804c810b35345e98ab30546325a026c0cf01f2021404f80b7022e0ec40428053009a265a05bc7092ea5027e04281272a86027c111871d1981027e111809f017e02da04fc09f024e021407a82230e3e5b041378143022e2baa0a1c4550e8e43fa093c0cf01f30214111871f184a2cda067c0cf01eb309404240cf810a02fc0dd8b3d0c1e185430b884916622cd4042870f04461c9433e86c0817f26cc04240b3ab4e20b44ac40af84524862056d13314410216059822302620a2438f871d165d005e10285df02a9003608b800d016a24f400b8885026209bc1448142802f024c0068f49002e1e6c1c6813104fe010e5298618801b008c08b8085001a5b1404984e2801b024c01d800d022e021400b802306963d24057910f0d8e1b040d893811d060b4c0218f51028e504401b89ab015a252a042c085014f09fc098408580463d240538719010a01547c08393149a442a042c6fb014e3d240118117017e21c40498df1006649141378084817f1e6c00b86188087088c02180f8814f0bdc05382f70b5102be01187350e365c6c3898f4f099244cc05782fd012605b2057c0bd0899024e1478130807700ec043c845026209bc08b8087057100ee01780bf05fa10bc8fb81a72eaa0e3401181311c6e1b0415e82d3091500be098811704de02d449e8885108a050a015c69303664d8a00bc01700561f84071402b802e049c015803b005e02bc0678093001e03ae08b83ea819f003c015806f005d02be00780f48127003cacb800d078a1e7c49e888501d6251c457893b111a225430581370e3e2c5c0578b24805f005c093802b0076003408b800f078a00bc62d8cf516d6486487b959704e224f449d8947195a225444688af015d00ee00787b5022a1bec38180931b76565c379402b8c1a049c0078023022e056401d81bd019e070498d802b0d8d033e09386fb0046443c02a80ce837b003408b802f024e2e3c6508c4916aa1104072889711560c1a01dc1bd001a045c0ac81270f36070c5c7871f16022c4c577844101ca22ac24387510075070e38e871f0f56049c0de811702b2003c011879d127a239c1d984d10d8e07067a885c3028e279c68441bd824e1dd43bb919882b3565c00b4127802e1f8400780b5127a239c47d8159190640e421791f70c9e0664093871f037a18848c085a71af106f60ac8c83002e10bc8fb87e12072193c00780b5127a239c47d8199024e1c7c3da81151b02366ca408d60824f1ed4041811516a22d6ca408b42810744bc310406f8e3e2d42021c0830f3e24f438f888515f9005e0db813104de211402180b5127a22141d18017026a2cfa00bc845026209bc02180b5127a22141ce876100461f84037846f0fae1c8c1c68c83034203cc80b8017052e48fa053c0a7026101be422813100de0684053406f826209bc08b8127127a02d40374127826209bc44281428047049c42280230b51049e08b87850046049a0d5c13514721c7c53740afa2ea2dfc0e59648814f09bc043406fa43207ba011c0230f22010e098826f0512021a011c1bd0d8e13443c281ab001e1e3c6bd878d054e010c3f0876900de038c01c8023026a1734477888b2c7e325c38e8cba80df1e443c681ab001e06f43638d01287e1e3c26887851af60a9c021811700de565c54980af004604d400280a7086e5b320dec78505121b9a011cacb15c62acc01191dd154506ee38f82228087010c59f403b80761e7c4a388af127a22540dd8c4916aa2dfc65041bb83761e7c49d888d127a221438f8aef162645ec8ba96490092072a01dc1bd00762bba0ded219189206ee38f8b00808721143c280428373156cb7a41b7822e00ba0d9c583211906ae3c2878f0c31067e1af857e8087364438e8d4c8013002412587e317b21cfc021412781921c745e9400987f6002207fc6d70001002607f800d1e92018438782a7049e08e4125859702d21c543898009217a43bcb5f80010dae42aa092c1270e2503fe03091cb06a61f8c11c824b0e260644172836d09320d9c3ed40a19dfa02845398f02819f045c89b400d908a0032063c5d50c3102b608b87e52ba9020e3bb8773188e36842518a6c801b020c00687e3022e04c406380ad1ea22fd40a386af226a1db488596a30fca3f944f340ad815a003409880c7075e020c08b8f51221601840a340c781061f8c2308e5525d21f5c06381b32cc2091406740c78262049404187e308c24ba41f28e55085200340638e0b22ae0e54a86864d1b3a03fa092c0830fc611840d192e91caa10a400681250ce6366406d82512cc1020e09881ab036e020c0988f510c2606aca7c819f04fe1f3c8b28714836f1f8c2148461269506ae1278082833f0b4c0cf401b8f36006a041c083035611a43e78715290604c20d5c083001a06ac09883af04721c520d5c083035506d616e82db095506c635486c0835700340988f51075e442c6808f8103560b4c25541aba5521b02041cf490ed2382c3c78bdf01061c4a0d1c7d90af21f5a0c7c7e30f85020e39d83fb01065c74991408387f6379c1cd400d801a003c3cd80830c31056605a893d110a04c413781170287056415c40838fc6097c25092f11e12) (ReplayFast.packedGroup 6 0x358404b81bc807f00fc30a803a807f00ec02a80ab0c2e013405c816d089600fc2708d80817300ec3078d9b0e3a3542055c12d00750156029805518b502a637f804c80ab1c7461a405380761a7c02a80a90172014c612803a80a7013401d860f00762d9c4c580ab16b6037c02940b9907600ea054c71f00ab00ec38780af015202ac01d89cf07de1eb43d791cb017236d450f803b0f1600741c686c10d86455402a85fd25ae38dc8068d9b1a5a44146c0843f03220e92057c617007502a601d87b50259022691c837d020101be22381471f1d00ee0378089108a00ec0e68cf4807702240988089015200ec62d80b5127a221400e8845022e2fb40498f4904de09fc1ce923907460de4656812b14a610bc07980af1b020fb407281b1009a490478d861881cb02d449e88e709a23c9a057c42f04fe192cb058a57084e415201dc0a90112024c7a4801d108a02bc072826f04fe039c01d8c870e3e2c1405a8791127a36f43b640e781ca09fc1378089015202bc055871f0112024c7a48845160a02d40d0893d2b56221458b839d071a1d8452980f316b62da41ec804c81cb04c404440af908a03aa054c089108a045c0548115026209bc05787030e3e486457940af815e0222054c089022e02a4057c1bb17d902a60448845022e02bc05483ea815f02242258f6d108a045c1af8af316d20394750895504de3eac3a5921880df02bc0378088815f02bc0448845037902be044806118b606cc0448061015e316a037c11717da21141f5401d803a01bc044401d8c2e0072037c11b00de2b4c08f80b501ee003405580e71482044c21f844709aa29fa073c1c100df047c05a80e701ee003405583f30246360464d838d007201ba091d05b01cd047e0d080e701ee04cc54784a3171d046e07380f70266046c5478b8f19ea307409a860b0e3e1bec73f8b248237047c09180e701ee1c7c08d412381ce03dc091411f81ce03dc09180f7001a02ac00e868f077e047c225844710e2302a08fc113141e1e7a089c93b128e43f445790152279039e08b80e717d904064a388af127a2254af2924f2ed6570a07bc613003902266b1871d1b8100760998117003a03dc0448cf517da2b4c656822702023704114837d2472221c4458441128e02d462d4101822e2fb4656813319ea2b4c113812d1e6e04d408f4089811204cc38e8cce811303dc08b808914aa089c00e8b9b020202ac08a8a630b162fbc3ef81130882273c5c34113822e29541138bc08203022408b8a55003a2e6c07b8227088e09e45f580bd07d5022607b801d0266022453f81130f6a04e456a819f08f2183c22387b502021a0c200909a833f007407b808902722b5408987b5017104e600e80f7011229fc089844722023b243a381dc8227007407b808914fe0df408a812d15aa1c0c1148f4c8113089c08980ab022a298c4d980888227089c0898139195e416c13d8c9b0c12329a09cc71d06fa111c443826f120a32946b141138e3e089c38e811306fa111c059888704de5b046af4113984a2c5a07bc117011a04cc00e813919e236d456780f701563adc4d98289026236da07bcdb501ee31641be80b307e636cc05a8db72d823ccc30a826f09a229a455d40f781ee02ac41689591f561c8c38a82e90e8e465207bc7b5022a07244d98db6803b00744d981131b6a3adc21680bd01ed044e0e28113003a04cc08b81c3175e2fb40cf844b009a13843078be0833f045c5f68133175e04542c58871033e2bca0e1c01d025a044c0e2801d02661c3c0e18cf510e2073638f8b2483870dec113844b2122221a08fc6151b01044e08f81d118b500760e2811f003a21c4578401d8266045c00e8baf19ee30740e180ae803b07340e88113022e007404680a910e20d7c5b3401d8896089c00e41d18e3e21c458241cd822a073462c8c5d044e298a0e6c115039a045c5f7808d0eee1c0c3cf82270b160e9a0e6c1150392044e438811283931c0c05741c595a621c40e2411f823e07340e581c4823f0734099838d0e3e047c01c8b24823f073438f811f03962d9a08fc11f0392073438f80ab071a00e41138b6d1316074421f827900a7014c5b441d18f160e344e783ef0f5e094c1ed41cd839a047c3078dc0839b04cc67a8db515a6089c08f8dc1039202ac1a18d9b0ef61a54a148913087e23d48aa83ef1291072e1c680388393047c3da81c9025a37020e4c11f08de20ec26a8112838b1c7c520411f823e129c08f87b5022a02d44a289150266071467a8db515a640b46b041c58f6a045405a8945122a04cc38f8b2516ce3f64520411f871a00e408b811f15e61c7c5f6411f8156047c5b38b6b1482416c13d8b5123c22d6a08fc0ab0266047c0e0c71f15a5047e0e0871f023d07060e080b5128a245438f8cf5044e47849f98d9a83831c7c6da416d9b6a1c746ae4159809a18540b68aba8267018409981c101120562013c3fb004d070642281c083871c0c02641c182b206f638f843082b304cc6e0815918b606ee05781b3ad4e24120acc11717d904ce30b804d022e0ffc307815902662f845f6923317d6069e06f812c82670564307804d02da069c6cd8c5b02662b4a0d3c12d009a056430783ff2466025c0d3871f16b5069e06f871f16d105b630783ff0c2a35dc9198d811afe289406f80aa82b318543078117011a2b3c62c8abb0266)))) (q (q (ReplayFast.packedGroup 6 0x4410c8083022e067c1be808701b2111c09180d31bd60ba4992924d112a0212008c649035600441148653012b02d438e808e8023193c0d582190c961ec43d6811700461f6421f801101d6020c07f80d30e3e03cc04a916911d248e41378a76812b036444b88ab264a121c17483572069004632782190f5a192c01180110faa045c3ec864903563d2438e819f005e01bc39d837d1afa04b40608f1f076604ac47588e9045e235c01e80950c3a153a117c2190f62079c8bc83bc8453021c111c71d011108860e8916e843b06b40de81c484372b4433786c6843300a409142178112555408941fd83fa42ca109c1a72a05033606b80cb019a18b2108c71d00dd083e029871d01ed083608b819e841703042e7420983ae07547bb96ed1ee9056630b8613212e045c79c81590e3e0532103cea51d3a3892100c201024e076c71c42019c6203e481d41ff814e1c7404941fda17218747f941f5811e43b408941f3ab362d3c2cf41ef824e42ea0f6c199003907960c4816d00390136291804c83c7148402641e18a4e01320efc4ed00990776286804c83b7144c02641d98a3601320ebc51900990756287804c83a7162c02641d189de01320e6c61b0c99007631c801c839318ec00e41c58c7a00720e1c63f0039070629a801c834b069400e41bd8a6e00720ddc66b003906e6313801c836f19d400e41b38cf200720d8c669003906b62df801c8357191400e41a98c8600720d3c641003906262dc801c802f158400b405b89be062200ac0650029004e02d80128023035400841a1ab4e056a0cfc0c90e3a03aa0b6c677003905a60d4801c82b702f40a34085915231fa006c00d01090436006810c8233003408c4019801a00620acc00d06e505360068338828f00341534139801a06b2099c00d1d2504c600683e2825b00340b44123801a1b9a08fc00d145d04760068df680e30034038411b801a44c208ac00d146d044e0068dac8203003468240ff801a353207bc00d187903ce0068b4a81d700345e940dd801a356206cc00d19ad034e0068d70816b00346b340a7801a2aca049c00d15c5023e0068dcc811300346ec4087801a35d2041c00d192d01be0068cba80a70034636402f801a364200dc41b1f9d00360178087071a0034098827f051e006cbaa8791190e1db200dc087016a006c098826f127a22140db839d0e421d8c49d916d108a00343048613009a03cc38f81af1ad6429c2588d648037021c00d802f071a013400681311e92165c13f828f190e4784a26924100a61afc169852480a7211400d8597009a1cc40d083ed217500be01780868087568c00e40358b660072016c38d0ed9006e309800d908a006c0f780b5127a221400681b70f363d24049813104de09fc1ce8379008500360db8b3f01ee00340309097026209bc00d8101248624f444281ab0745006e098826f204a06da006c0f7036e0404921893d110a0c7c07b8101248624f44428b3f036e006c006801d12ea07bc0498f4904de09fc1ce837914a60aa2006c01b01ee0404921893d110a024c7a481b7022e1904006864f014e00d4016813104de41548238068806b00d4019808e805b190407b810101263d240db8ce5062604c4853871f20aa01bc8238b14801b006c07b8101248624f444280931e922cfc0db800d129e1f2c391952502624154137839d07460de409a802d00a629bc6728ac880a71f2c39195251d2a03640498f4919ca014a016c5c1087e59a47ee81a901a6115a00dc0f70202490c0db85db0036022404180f3005a007405380ff0c9e3a5438f8b2900de2c62016c93b21fa24f447d802c81070224324801b0bb603dc0809243127a23ec44281b7026209bc1d1812b0e3e03ac217824303d627940cc801d0cbe020a044c0890035036638f8a38811306dc07b8101248624f44738b3f1d9e1c7c10e401b967e06dc07b8101248624f44738ecf0036056c522401b81ee04049218b3f036e006c06e8b2b01122c6c217838d01b203fe7bf80a681bb08a42ed80f3167e169407b8101248624f44428093036e0034ad583a3025604dc06e801d014e193c3e588f1113a32dc0a683ed01fd037649d916d127a23ec47383b30cbe178c875872101ba06e200dc6490b4a490c49e88fb110a1dc40db8117026209bc7948243003604ac21781eb13ca0664ab7801c820303dc59f81b70342443c26881010366183410641018e3e1c743d540f7801a06ba044c93d110a0222053c093014e1082034d079247201a2075d07924722bea073c76d13920314266842d018a0bdc84740d985420072048c5b30b6a024406c40e58c6e007206fc7f30039037649d916d21fa24f447d92890cbe03741a091ac81bb16ac2f191a5023a43aa060c4d7009902be09a93e881572bd409a8b5480ab387430e8e8a80a703cc0ce400f801e0072022c7b30f8a1db201fd22f248100ee1308352803b007401f803b008a185c67840458076183c026801d007e00ec67a8ce7008a069c6794045803a00fc67a80bd03990076057803b02b2015401d860f003a1c746cd401d803a10d401d804507fe183c02a804d09ae171405787e700a6520447588e7118e244405585870182165c06f915910da602c6d995931f86375c2ef90aa815702bc02a804d015603746da40df815e01540268597214a16142c38db4817326ac02640558076) (q (ReplayFast.packedGroup 6 0x1c74091803d019a045c0cf8f49043e016c025813280b7031c004871d080600f400781231e9200d474b81cf0175012e11f82331afa3134a7b404587be5dcc0f88169034a31340528713119206f401b400981a600f400780950246045c0cf8f49017a3a0c73f81d30b2e051c69084d10df6002407f8609006a06a474b84df01ba068c8a381d101ee028c85581e3088200fc0c988c3014e01c422d4009824639fc37d8e8309a202f40a3803d001e034c04a81d3022e067c1be8045043e002434c80a3122624645e090a1118a22bc2228443026e07840f1848d01d2077c0be404582463a0c2e2943f22b200f42688289022e067c1be8403031e031c00690a108760eb409581eb09c6502c9229773034a131c92380e4807b045c0cf80450e3a00f4053805b01e6084402d80f30c26012a02dc8710245012e022871d0c12037401e80a70336016a01ec0450e3a048c014843b01e63f6c04a804b007a03fc304809101ba194406f819900f6087c7fe407b82463a5c051871d1e9201ec22080f703460a240ca407b891222b448a81d30d2d00f608b804b0146048c0cf802901e61714011803d043e08fc1198c4d0e261c54a7b82e906ce05043ee403d822e012c0638123033e00a4079837d00f645a401e8199016e0f7a03dc04b024610ec08b819f005203cc1be85a7018e453491c812b04de07ac363819909a202c2025c41502450116025888911da01ec0178117033e026c091843b005203cc1be9169007a0664071812b05120112071d4cb005d026e025888911da213c441807b005e169c06981230262045c0cf8093029a05442e6806f0236153404d810d018e495a025c07b005e008c0918117033e04643f080e30126039c02580f28233048c0e6843b0231073603d802f0046048c08b819f012607348a3811d01ce2b9c0794119822e067c10c80f306fa01ec01785a7073a0e7c137812b0d8e1344022819901634fb401e4045824601143d683a90021011688681eb058608cc0228c4d0e2901ee0698123022e067c74b807b033202c4079837d0336024c038864b2cf602447ed809502320e741cf826f02561b1c0f5821f039d046630481130ca2220c44488f9122a07d429e869281631824062842d016214a4a0e888311f207d206fc1230c9610ec92b805a80f71824089861300b702540968fba807f07bc04a81231e9206fc07f8035035217648a380a3023205c4079803f034603dc03d84410332122406f88ad0c9e24540968696807f1824b1281bd007e016a0b8c03902e203120f7c1231e9206fc38e802f006a06a42ec9147023a3a0c26f81cf072600e20e7c0a3012a3d2426f812d0346047c5e041bb839e0a8a0bac3f10c2e05d473c81bb215e165c04f41bb87e2183c30a86170b2e42ec0ec81bb215105d61f8860f0c2a05d404f81ef1ce639d40eb81bb1ce107be1f8860f0c2a033c07c90a5215606ee2618507266e5b020bac6170b2d027e0ba809f03b639d20bac1ef1cf105c60de8392810b0214106413f8c1a044a042c399039608a4014819f085a0bdc38a808501461c8c1378455041d04ee07f8135014d04567ff90e30c3a4382080ce031f22027c7c34027804e048a078ce9b0c3a3a7a05fd0a51cea02fc85540eb8256090c32481150192003c07581f103d606940b481232ee602946f582f105ea0c6436380db1a3600dc0dd81ad01c903ae21d8122819304ac10c815900de090c324812308760f7c7ed81990032183410b404585d2086403781170192045417882f501d618240788045005d03ae21d8fdb011e044c07581ab0c96194401780d3107246242a092d081d7045410c806f022e032421d8fdb011e0ba417881130202451c075802f0b4a59dc09583df043e08cc6be8b7b0e2614a40e0865109f904060cc93bf113223fc92881a501b603360e08680808b004477f804503ca06240d280e50382036a022c01106fa086402281991dce00f413788e914ed011677f81170876086c06680db1afa05d41ef828d2b9a180c09f8397008903360668b2702e200da075c2e905ea024408a80110bb21824089843b1fb6023c080821900de099c09684df0bae00dc0d18053023e43c45e08899043e24541ef86930ca205a2073c0e720a205fa063c011022e048c0cf80eb05d20bdc07980c70276069c0ff871d014e084602580fe83ff024c025802e8277045c011819f0f5a07340ff813b087e1f640b686188277034409a814d0e3a03fa063c117024603ac17b80f305d2067c3d881a90c12507409d80c70d8d068e3c885f90ed904ee008826f1dce066c0ff40eb824600443d88289010b1b1c194832306e23e72008c1ab010a048c00887150e321cec1f08e828147036438e81008023021409182f105d208640798f49022e067c3258023002206ac3d680eb087e068c09d80d3005e35f4051826f063248e47738883033223e40f393630256150478f413b810a192c08b819f02460ba410c80f301d610fc1788f490e3a03fc14480a38c96008c3d681a31afa1f640d587b10d8e134478f812b01460cac0f3821506d1028e32580230f5a1f6432480a31dfe1862079c211010503ae32581ab264a225c8b488e9247209bc53b80b581fe1c740174085822e021438e80110432192c0d5819f02460224017810100de37ac223837d05d24c9492688990e4623fc09d8712810b) (ReplayFast.packedGroup 6 0x16e02a801f0096008c6c9813515c9016600480230c1e012c56481351af1015e0ac801f0096008c55d81352d3100c601b85968043045c01180210062057202aca250011007e120801e80a7195c6e340258e1e002200fc0370b2e002421a87e7096a014c18e82cd00460b3c04f801f0d824c540124053801210d43f384b506de00243f38435095e12d41a380532c4e06340f3954305b6276c8af93b123fd014e00480232a861c3c4238051868a50fc362401f8012007c3f38435095e183c0a58197077a0accc05404b805e045c0258bc90e3a2f92025c009022e185c04681532a86008c01c804b17a22f1c01e8bce8097002408b8617011a059401c954300461c745ed8bf922b61dfc0e888eb22de231c32b81e32a422ffa01cc00909a200e2022d5430011010e0e98634807f002401cc70f0d8100de30b8008806b195c110402f8c1e0022014c02901f2075c0ed8e88805300a474881dd1d3100ae015802f006a00dc06780f11c4500de868861d1ff100d607c81d700a900be01780f903ae3a3a017ce9f019e4352015c20717d2076408a402983b2049c8674027813e00967398011813e004485740238c2a002200ec0090f0e1c246018f3280330674630865718d5004607c90aa80171c34004c019003a04b400880090f6a1fac091808500161b1c2ea87b300e2028c04a80f3044e111c5e0401d8512048a004c01d0012021a00ec00904450066309800a80230184013800a801b03548d0400b8246045c00680250146002404280f30112002c02980c30022006409f401181460254113801080170094006802f0016044c08b819f00520066006800901121dec012808501e6028c223819f003203448a682e91106538c38a401981d60532005c009004a0214079800d0112028c223802f1e92006400581892926578c0cf8029034e06c43d9801d01ca008c0cc81a5037a07046f593e9050e0bc409582c301b500a6004808501e6028c04480951ede0042012c0610032084c04a8433001a034c0048089005e014c3be80c100a204b40cf837b22d64284049812b043206ac079824108a607c41ef955b061606643278113243e062413780e5281a1b1a00cc20d00320094079800d01a60024044802f03fe425c04a8653005201840298453055d00a626885410d8e4d8c1378ef6804b003401785a701a600a401c81cb01260e1c029819f018210da00cc009001a02140378009001a022405a800d004a023c1068009001a00640ff8deb05d2032406840258d1e028c204801180e200243f5809300221eca011c189012600bc00480190fd602bc0d881ec801b048c011871d001203fc043800d0ca6009426883b311ca43f405e8138804b1c7400480870ca61b1c1378291033e00940418029018a029c2948310804b1c744f89239026e220c44488f911da245401583b2801b1c74004808701fe048c011868f0e3e3d2401b802501ba0034363826f05260a440b8819f01e60df491c88831112223448a812d0d261a6432c865b006a0a1c0219493014e012c09d80f7044a0974a638154806b06f4aed87130e3213fc27d8876801b1c7401280dd006e00fc00681890e3a0024043812300461a3c26284c3018a070cae380f30332015c07b400d89a200dc0918f490e3a00d41498291050e05c4021800c806b00fc38e802501ba0624091800b006e002404380230d1e1b0c0bf80f3008a070405e8687281a571c73e832901ee036401a8f64808b03cc0c4871d0012021c38980e503860f040d581992712015c9fb80f6807f1c740918009010e1c940ad4025806e1c74004808701fe008c2d28657004a13442e383cd11ce03f2012c02302461c7407f8025037a3d24363826f05220a1c0cf8043027601da012c71d0012021c7a480c50e2603cc3918025079a029c26881ab00861b1c07281ad050d00de38e8009010e03fc09180230d1e00fc06e80370e261c8c02240378e3a037400480870d1e06e40e081bd05ae56c401b8149008b04b411a40378e3a00240438f4905ee0bd40798025014e01c410d81eb006e04ac0a29677033d00fe32780090246008c3478f490e3a002c0db81b3007e06e40de86670f661fac1b5804505d20bdc17880f301b62b641068087009704ec1cc800d01a2134422986c700b203da022c009010e07a4137829305220a1c0b8819f292603cc91c80f7172a220a01fc009024602f4212403da2b659fc00740238046048c10c871d0012025404380f308be03646f5844705d200d4992820c806b036444d89590341008e01181231e720252011c123041a0024042871d010e03cc05380d90166056a007c1d10152078a004c123001221c40794009807a048c08b819f00121c740079147035606a404981bb005d003e004871d022e067c1be804b073e2224476800f041600ba007c0090e3a100c08b819f06fa012c1cf88851152028c007821f0912047c063803d02463d2401a8e9700b6068c9bf821c801f003c08b819f06fa012c1cf8883243a031c004871d007a048c7a480450046053c01740238876100c2e296770046044cad9818902da07940728199034a545c0de93bf050e43e2007c04b022e031c004871d007a003c0cf8093023a00fc55a967703320794089404b822e031c004871d007a003c091819f1e9204ac0258045012604d401f404588760112025c12b0012))) (q (q (ReplayFast.packedGroup 6 0x64416a8fc31eee40a4a5180070d961e1c035949f21321eb423c801b22661fe43b584190025006e00487870dea55fc7a240078012001401c81871f86064481481f7001e0b5485d94a30022421401480350042000430b860f0036142485990ab0ab61b446ff801f000d00e60048011006a0084007860f05ca1c34284803880230024010800f0c1e0b341678e752176004406790a5003a564a01ac00500121544007860f210a00d484c8b4f0f0a1f7c8af870d05aa1d5c01cc6bf017100d6014802100020cc4033803502c6058440482cb1f86061c0c081851cea3ddc1bf9028806b080c0fc80319f8606148144029881a03b40c89028800f0084000833102e6055c003848102fa061c73a402180120014007860f057639d403180210d960ac415b9085081a0af4a5190bb0022033c03690a5217a022c7e68a33169e42e40c190988043002415d860f00420af40ba40218576040c15e8010803f177c09e90b8802b032c018400f8012003c14b80150e1e0b8a00ac0050042007c859904b001e095c0338187031a06447e18f77205207dc024810b005200d485584bd00ea059c00a9099106a177c1a3893521720ec407a403580125b040048f490102183c284803181ae02b2014c009030e3f0c0c68f770216412c0248191205207dc00f90b3001e095c14b80670c1e4214170833101da1c3432390ab2912510c28390bd14ea12dc0bc40219366002200fc0250037002430791332156185485d809f03aa01fca0590a4801f000400496c1001d004e00486170c1e071409481fc801f00240028013058242140c8902901da061c7e181f7031a3ddc0858065059242eca51904b0c1e007c1d8907f055a24d43d68835106e205c42b84eb1e26008485980292b2642ac2ad87c900fa0c8419990bd20f64264a09801b001d00a600287ad210a064481480ed030e3f0c0fb818d214a07543fb9627215606fc1ef917f288608b4115801b1bb642e2010c0090c1e1854a069133214a0754855401f801203b482580492176183c30a90ef020641ec8558259065e075432390a5216650fca0683511e2601e484c401380121c3c0048e750c1e05d400896c10205003e0fe81c8800b00241fe80090046001404b8b3e800b0024002818b0c1e0114387801f00260674054800f00ae3dea007c009003e025c38796ad001d004e004870f0042001410f80310012007c04b870f000a062c3078037008a015c02e867b0025007e004870f000a007c010821f0c1e018401b804b005200c4b4c8c6306f642441d040318cae1a54b578910805300243878061003e012c5648c5506f600fc2688058804300240308055003e012c387803f09a20084572805b18dd0086004860f008a00fcac984d1012e1c3c002818b006e015400780571b96369c009c0a903a23e2a007c009000a087c307804b03a63e140094005807200240108023000a003c3078d79005205946a540298012008c02a8d930cae01146c7806118921e04aad843f08a60bbc8398ca08043002401187e72842001430783630012003c00280230fce508402a8295004601140218b52800b002400787e72842183c0228055003e0094a76876f000a004c56f8ac9006a2b92009c01f03a610e4022801f007a1c7c52140058012003c002802529da1dbc3f394210c1e018402280550096595453488e706f6244400981d30e3e1a4c58186571619004e6378c69006a3152002c0090e1e09bc004860f00c20114011800505c60d140188103287e02e2007c0090c1e01840118037008a007c025805715765a6438794910ede003c00280290b9e23948b68013032e057c0108a6904de0142010c061006e0114025876306f6314433285e68027002402b8023006e2aec307870f001e001401485cf11ca45b403094911e921dbc00f84832d3201140258117182600842838345040209bc00980ef14d204243b1837b18a2199492485e68053011400f8117004613440eb81d900520fa4703400f80121c3c02b8061008a007c026806900420d1413780390012007c01b969900462aec02b860f00c2011402585cf14d223ac1bd88c718a231840078c6280d300243078045006204047c88e032b26033c7c1404d8012183c004870f001201cc3f39421006e011403788eb00d2231c6d18dc70d820744268804c80df00dc0118abb00ae5ab42e74069806e011447588c700ba02a401c81e080bb1c7c5b8405b86f601668488a68800b0024307806f0af6001402b81d300e2016402e84aa80b30024307806f0af6001402b81d300e2007c3f394210ffa018402281170046016c02c90ef05820aec05080ab1489016e00487e70852017425a4059801210fc3078061008a015400f91e90a1201641b686b7246e011cb748ade80b3015c030801f0096045c01182e104de01a402c805b1e32220a038c00900ae007c3f394210ffa0184011803700aa012c08b848305b606d416482d500b2016c25a843f0002195ca16923b0852254c8f18e15110a22547958b971e2a03ec93a4005801201bc2bd801f0fce50843fe8187031a183c0308037008a01542418f471e5e00140fb80711ef60b6c0da82c905aa12d47b480011eaa10a4198830d23c639b41b040718412076c7b995931ee901be0188009003e1f9ca1087fd030e06342418f7720523f0c78981f7038e0384115809910a9) (ReplayFast.packedGroup 5 0x61c7a480150a063f3401984cb02f6396c0e1859d0055000e01b8597000a176c001800d226600740368712801b0094001801b000a176c00e82bb004d000e00d8005004a00dc00b82cd0576064400c8013208a001c0108001001a155c00140198bb619ea009c0170102006c0c882bb059a001401280370002007c003800d0aae0084001c01303a2000c7df8a5d059605ba009c01b04de00142ed8037004a00d408b8013008a00fc00c8049135e1d5484e4021801a193c00d8017057609bc00285db006e009401a8117087e00f4987804704fa004c022801900921d344d7400d800a176c0128035006e003402090bf03b642b2006c01b002e064415d82cd000a176c0128035006e00840068047002600fc08781db2139008600d8017057600040128035006e426c02f803e803f00d42ce8e870e0e1c4a00bc025003e009c00d8289004a00dc8228016803f006c14480050bb60094081850900220b9200dc0250d850016002801a802f005c50e40058046007c0028ea104de00dc08b8021005e013427a81d302863142010c02f003e0014750826f004a1b0405e8021006e045c6018c5517ca368c6bc8b61052e013c025929121fe0d741ac812f0cb619640b5401f800a02f40128035035d0016002802f033900160128035006e007c0178c571b4e36bc0128035006e02a40e980072396411400282b51f8d007e0178025022e007c62a8be500a21c8c01d812480a30dec225925f08aa101424a401f803e009401a80370e4a02a40e98007208a001438390cd0896041a00fc025006a00dc6d18c510e4a02a4225909d003e430a00dc02f003501362cb800680970dec22595352aae10144334017820a005a024c0531ba900fe009803f03a637542258c68803f00f498740138026074c00f400d801a504a022c08d03a62fe2002c00503e500260ba8008808700141a64041800a04f201fc005013900f60028b4e80733cc40044035a2be0022018c005234500a63c5800880431e1c004401f800a33e200dc0050625005e00283768027001467f4011800a3b12007c4010011001e004800f000e004c00881750d7e02fa008c009000a004c8558011210a00a401080010662001c3c583b1001e185c3078187031a0b547e1811107ba3ddca51810b002e0e348d190b88027002400383b10042000400786170c1e44cc8598011210a0cc401480131cea061c0c6819105aa3f0c0888f772052528c08582a503ee05dc2ae90b8802700240089085005200840008331000e003c307807302ea1c3435f8509288642942a890b9008205f410281fb0061001e004800500420004007860f002200d401c8187031a)) (q (ReplayFast.packedGroup 3 0x72000c02f0006003400080030052061c0028031071a0f7415d801a800b061c001966b02220b2436140018006000400680030052061c00282c913720f5c0168043261d00160c386c3000600a408882bb261e5cdc4dc975f0085000600180290762006c008818705aa044415d8191010226e4000802d008614242cf8047000e067413e80050eb20cfc077815703f607dc7e24011800600360128008800b409c81585df1f41000e0018187000a0a24750802518cd001601b8025005e000c0c38005001a004c0088317004d004e001817b02425b4400282e50026586401c401380760b92006c59d004d001600194452266) (ReplayFast.packedGroup 0 0x3c00080250069000601b8003000200140058008800b000475082bb005e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43008 : (runProg 6 (evenMask 217) (s43008,get4 s43008 0) p43008).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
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
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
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
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h64 h76 h84 h100 h102 h108 h114 h117 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u50 := (R u114 Z2560 114)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s43008 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3335,Z7398,(R u1 Z3 1)⟩,⟨(R u7 Z720 7),(R Z4536 u102 102),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u84 (R u76 Z1440 76) 84),Z5417,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨Z2233,Z6741,Z2233,Z2233⟩⟩,⟨⟨(R u84 (R u76 Z184 76) 84),Z3550,(R Z7688 u28 28),(R u84 (R u76 Z184 76) 84)⟩,⟨(R u114 Z897 114),(R Z4976 u120 120),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1605,(R (R Z5521 u100 100) u102 102),Z1605,Z1605⟩,⟨Z2446,Z6850,Z2446,Z2446⟩⟩,⟨⟨(R u71 Z368 71),Z3741,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1076,Z5212,Z1076,Z1076⟩,⟨Z1808,Z5645,Z1808,Z1808⟩,⟨Z2674,Z6980,Z2674,Z2674⟩⟩,⟨⟨(R u108 (R u76 Z576 76) 108),Z4195,(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨(R u57 Z1248 57),Z5314,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2036,(R Z5765 u120 120),Z2036,Z2036⟩,⟨(R u57 Z3033 57),Z7145,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3384,Z7441,(R u65 Z22 65)⟩,⟨Z762,Z4646,Z762,Z762⟩,⟨(R Z1496 u125 125),Z5438,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6773,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩⟩,⟨⟨Z285,Z3610,(R Z7741 u28 28),Z285⟩,⟨(R Z941 u20 20),(R (R Z4999 u100 100) u120 120),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1644,(R Z5548 u120 120),Z1644,Z1644⟩,⟨(R u108 Z2485 108),Z6876,(R u108 Z2485 108),(R u108 Z2485 108)⟩⟩,⟨⟨(R u65 Z427 65),Z3799,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1119,(R Z5236 u102 102),Z1119,Z1119⟩,⟨(R Z1839 u44 44),(R Z5670 u100 100),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u62 (R u54 Z2792 54) 62),Z7020,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨Z625,Z4294,Z625,Z625⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5337 u120 120),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R (R Z2082 u100 100) u102 102) u120 120),Z5797,(R (R (R Z2082 u100 100) u102 102) u120 120),(R (R (R Z2082 u100 100) u102 102) u120 120)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z7192 u28 28),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3443,(R Z7502 u28 28),(R u1 Z39 1)⟩,⟨(R u76 Z796 76),Z4929,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1554,Z5464,Z1554,Z1554⟩,⟨(R u126 Z2377 126),Z6797,(R u126 Z2377 126),(R u126 Z2377 126)⟩⟩,⟨⟨(R u7 Z317 7),Z3651,(R Z7767 u28 28),(R u7 Z317 7)⟩,⟨(R u84 Z1002 84),Z5019,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u1 Z1675 1),(R (R Z5587 u100 100) u102 102),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),Z6898,(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122)⟩⟩,⟨⟨(R u76 Z469 76),Z3861,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u7 Z1149 7),(R Z5259 u102 102),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u54 Z1930 54),(R (R Z5706 u100 100) u120 120),(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R Z2876 u120 120),Z7063,(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨Z653,(R Z4374 u100 100),Z653,Z653⟩,⟨Z1372,(R Z5356 u100 100),Z1372,Z1372⟩,⟨(R u121 Z2128 121),(R Z5835 u120 120),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3242,(R Z7251 u28 28),Z3242,Z3242⟩⟩⟩,⟨⟨⟨Z88,Z3495,(R Z7590 u28 28),Z88⟩,⟨(R u65 Z840 65),Z4952,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1583,Z5489,Z1583,Z1583⟩,⟨Z2423,Z6830,Z2423,Z2423⟩⟩,⟨⟨(R u7 Z336 7),Z3694,Z7835,(R u7 Z336 7)⟩,⟨(R u84 Z1018 84),Z5050,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u114 Z1758 114),(R Z5614 u120 120),(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨Z2646,Z6937,Z2646,Z2646⟩⟩,⟨⟨Z512,Z3939,Z512,Z512⟩,⟨(R Z1203 u20 20),(R Z5282 u120 120),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u7 Z1995 7),(R (R Z5729 u102 102) u120 120),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2946 57),Z7102,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z693,(R (R Z4470 u100 100) u102 102),Z693,Z693⟩,⟨Z1421,Z5382,Z1421,Z1421⟩,⟨Z2209,Z6717,Z2209,Z2209⟩,⟨(R u126 Z3293 126),(R Z7297 u28 28),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3351,Z7411,(R u1 Z7 1)⟩,⟨(R u71 Z733 71),(R Z4548 u102 102),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5422,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u108 (R u76 Z2272 76) 108),Z6747,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3569,(R Z7695 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u114 (R u84 Z903 84) 114),(R Z4980 u102 102),(R u114 (R u84 Z903 84) 114),(R u114 (R u84 Z903 84) 114)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5531 u100 100),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2451,Z6856,Z2451,Z2451⟩⟩,⟨⟨Z387,Z3754,Z387,Z387⟩,⟨Z1082,(R Z5219 u120 120),Z1082,Z1082⟩,⟨(R Z1816 u100 100),Z5652,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u114 Z2694 114),Z6987,(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨(R u108 (R u76 Z582 76) 108),Z4223,(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨(R u121 Z1270 121),Z5320,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2044,(R Z5771 u120 120),Z2044,Z2044⟩,⟨(R u121 Z3047 121),Z7155,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3390,(R Z7448 u28 28),(R u65 Z27 65)⟩,⟨Z778,(R Z4663 u120 120),Z778,Z778⟩,⟨(R u126 Z1530 126),(R Z5444 u100 100),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2325,Z6780,Z2325,Z2325⟩⟩,⟨⟨(R Z295 u102 102),Z3615,(R Z7746 u28 28),(R Z295 u102 102)⟩,⟨(R u84 Z945 84),(R Z5003 u102 102),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1652,(R Z5556 u120 120),Z1652,Z1652⟩,⟨Z2489,Z6885,Z2489,Z2489⟩⟩,⟨⟨Z436,Z3824,Z436,Z436⟩,⟨(R Z1127 u118 118),Z5242,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1871,(R (R Z5677 u100 100) u120 120),Z1871,Z1871⟩,⟨Z2834,Z7029,Z2834,Z2834⟩⟩,⟨⟨Z632,Z4315,Z632,Z632⟩,⟨(R Z1336 u122 122),(R Z5341 u102 102),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u57 Z2091 57),(R Z5808 u120 120),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u108 Z3117 108),Z7204,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3451,(R Z7524 u28 28),(R u1 Z43 1)⟩,⟨Z800,Z4937,Z800,Z800⟩,⟨Z1558,(R Z5470 u120 120),Z1558,Z1558⟩,⟨(R u126 Z2390 126),(R Z6808 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩⟩,⟨⟨(R u71 Z321 71),Z3658,Z7788,(R u71 Z321 71)⟩,⟨(R u84 Z1006 84),(R Z5026 u120 120),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u65 Z1698 65),(R Z5597 u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R u114 Z2612 114) u118 118) u122 122),Z6905,(R (R (R u114 Z2612 114) u118 118) u122 122),(R (R (R u114 Z2612 114) u118 118) u122 122)⟩⟩,⟨⟨Z476,Z3866,Z476,Z476⟩,⟨(R u71 Z1165 71),(R (R Z5265 u102 102) u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1937,(R Z5712 u102 102),Z1937,Z1937⟩,⟨Z2884,Z7073,Z2884,Z2884⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4409 u120 120),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1378,(R Z5364 u102 102),Z1378,Z1378⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z5845,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3246,(R Z7256 u28 28),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3503,(R Z7595 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u65 Z851 65),Z4958,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1588,(R Z5500 u120 120),Z1588,Z1588⟩,⟨Z2428,Z6834,Z2428,Z2428⟩⟩,⟨⟨(R u7 Z340 7),Z3710,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1023,Z5193,Z1023,Z1023⟩,⟨Z1768,Z5618,Z1768,Z1768⟩,⟨Z2656,(R Z6949 u28 28),Z2656,Z2656⟩⟩,⟨⟨(R Z518 u12 12),Z4063,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u84 Z1209 84),Z5287,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u71 Z2010 71),(R Z5737 u102 102),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2957 121),(R Z7118 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z700,(R Z4477 u100 100),Z700,Z700⟩,⟨(R u76 Z1426 76),Z5390,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u108 Z2216 108),Z6724,(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨(R u126 Z3306 126),(R Z7322 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3357,(R Z7424 u28 28),(R u1 Z13 1)⟩,⟨(R u71 Z742 71),Z4570,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1475,(R Z5428 u120 120),Z1475,Z1475⟩,⟨(R u108 Z2280 108),Z6756,(R u108 Z2280 108),(R u108 Z2280 108)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3579,Z7713,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u114 Z908 114),(R Z4988 u120 120),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨Z1635,(R Z5535 u102 102),Z1635,Z1635⟩,⟨Z2463,Z6861,Z2463,Z2463⟩⟩,⟨⟨(R u1 Z396 1),Z3759,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1103,(R Z5224 u102 102),Z1103,Z1103⟩,⟨Z1822,(R (R Z5656 u100 100) u102 102),Z1822,Z1822⟩,⟨(R u117 Z2761 117),(R Z6995 u28 28),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u108 (R u76 Z590 76) 108),Z4255,(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨(R u121 Z1277 121),Z5326,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2053,(R Z5786 u120 120),Z2053,Z2053⟩,⟨(R u121 Z3057 121),Z7165,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3418,Z7456,(R u65 Z31 65)⟩,⟨(R Z783 u12 12),Z4702,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u126 Z1539 126),(R Z5454 u102 102),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2334,Z6786,Z2334,Z2334⟩⟩,⟨⟨(R u7 Z304 7),Z3620,(R Z7753 u28 28),(R u7 Z304 7)⟩,⟨(R u84 Z952 84),(R (R Z5009 u102 102) u120 120),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1656,(R Z5569 u120 120),Z1656,Z1656⟩,⟨(R u108 Z2497 108),Z6889,(R u108 Z2497 108),(R u108 Z2497 108)⟩⟩,⟨⟨Z457,Z3833,Z457,Z457⟩,⟨(R u7 Z1135 7),(R Z5248 u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z1897 u53 53),(R Z5685 u100 100),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2850,Z7045,Z2850,Z2850⟩⟩,⟨⟨Z641,Z4331,Z641,Z641⟩,⟨Z1341,Z5345,Z1341,Z1341⟩,⟨(R u121 Z2112 121),Z5816,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 Z3209 126),Z7222,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3458,Z7541,(R u65 Z64 65)⟩,⟨Z804,(R Z4941 u102 102),Z804,Z804⟩,⟨Z1564,Z5474,Z1564,Z1564⟩,⟨Z2402,Z6812,Z2402,Z2402⟩⟩,⟨⟨(R u71 Z328 71),Z3668,Z7803,(R u71 Z328 71)⟩,⟨(R u84 Z1010 84),Z5031,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1712,(R Z5601 u102 102),Z1712,Z1712⟩,⟨Z2623,Z6918,Z2623,Z2623⟩⟩,⟨⟨(R u76 Z480 76),Z3881,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u71 Z1172 71),Z5269,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1977,(R Z5717 u102 102),Z1977,Z1977⟩,⟨(R u54 Z2891 54),Z7083,(R u54 Z2891 54),(R u54 Z2891 54)⟩⟩,⟨⟨Z679,(R Z4423 u100 100),Z679,Z679⟩,⟨Z1385,(R (R Z5370 u102 102) u120 120),Z1385,Z1385⟩,⟨(R u108 Z2164 108),Z5852,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3256,Z7267,Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3519,Z7625,(R u71 (R u65 Z127 65) 71)⟩,⟨Z881,Z4964,Z881,Z881⟩,⟨Z1594,Z5508,Z1594,Z1594⟩,⟨Z2433,(R Z6840 u28 28),Z2433,Z2433⟩⟩,⟨⟨(R u7 Z344 7),Z3716,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u117 Z1053 117),Z5199,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1787,Z5625,Z1787,Z1787⟩,⟨(R Z2660 u113 113),(R Z6961 u28 28),(R Z2660 u113 113),(R Z2660 u113 113)⟩⟩,⟨⟨(R u76 Z523 76),Z4082,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u84 Z1220 84),Z5293,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u71 Z2018 71),(R (R Z5750 u102 102) u120 120),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3019 57),(R Z7128 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z704,(R (R Z4502 u100 100) u120 120),Z704,Z704⟩,⟨(R u76 Z1430 76),Z5396,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u108 Z2221 108),Z6732,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3319,(R Z7355 u28 28),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3375,Z7435,(R u1 Z17 1)⟩,⟨(R u71 Z749 71),Z4614,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1485,Z5433,Z1485,Z1485⟩,⟨(R u108 (R Z2289 u100 100) 108),Z6764,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩⟩,⟨⟨Z268,Z3595,(R Z7736 u28 28),Z268⟩,⟨Z928,(R Z4992 u100 100),Z928,Z928⟩,⟨Z1640,(R Z5541 u102 102),Z1640,Z1640⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6867,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),Z3764,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1108,Z5230,Z1108,Z1108⟩,⟨Z1830,(R (R Z5662 u100 100) u102 102),Z1830,Z1830⟩,⟨(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),Z7002,(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125)⟩⟩,⟨⟨Z599,(R Z4271 u102 102),Z599,Z599⟩,⟨Z1288,Z5331,Z1288,Z1288⟩,⟨(R (R Z2078 u100 100) u102 102),Z5791,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨Z3069,Z7179,Z3069,Z3069⟩⟩⟩,⟨⟨⟨Z35,Z3427,Z7469,Z35⟩,⟨(R u76 Z790 76),Z4922,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u126 Z1545 126),(R Z5459 u102 102),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R Z2344 u125 125),Z6791,(R Z2344 u125 125),(R Z2344 u125 125)⟩⟩,⟨⟨(R u7 Z312 7),Z3644,(R Z7760 u28 28),(R u7 Z312 7)⟩,⟨(R u84 Z998 84),Z5013,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u1 Z1663 1),Z5580,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2504,Z6893,Z2504,Z2504⟩⟩,⟨⟨(R Z461 u12 12),Z3854,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u7 Z1143 7),(R (R Z5255 u100 100) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z1919 u102 102),(R Z5692 u100 100),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u117 Z2864 117),Z7055,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z649,Z4350,Z649,Z649⟩,⟨(R Z1363 u28 28),Z5351,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2121 121),Z5822,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7242,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3472,(R Z7578 u28 28),(R u65 Z68 65)⟩,⟨(R u1 Z817 1),Z4947,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1578,Z5481,Z1578,Z1578⟩,⟨Z2409,Z6822,Z2409,Z2409⟩⟩,⟨⟨(R u71 Z332 71),Z3689,Z7815,(R u71 Z332 71)⟩,⟨(R u84 Z1014 84),Z5037,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1734,(R Z5607 u102 102),Z1734,Z1734⟩,⟨Z2634,Z6925,Z2634,Z2634⟩⟩,⟨⟨Z484,Z3886,Z484,Z484⟩,⟨Z1184,Z5276,Z1184,Z1184⟩,⟨(R u7 Z1987 7),(R Z5723 u102 102),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2939 57),Z7090,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z683,Z4442,Z683,Z683⟩,⟨Z1389,Z5375,Z1389,Z1389⟩,⟨(R Z2187 u122 122),(R Z5872 u120 120),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R Z3260 u125 125),Z7285,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3545,(R Z7645 u28 28),(R Z164 u20 20)⟩,⟨(R (R Z890 u20 20) u50 50),(R Z4968 u102 102),(R (R Z890 u20 20) u50 50),(R (R Z890 u20 20) u50 50)⟩,⟨Z1601,Z5512,Z1601,Z1601⟩,⟨Z2440,(R Z6846 u28 28),Z2440,Z2440⟩⟩,⟨⟨(R u71 Z364 71),Z3733,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u117 Z1062 117),Z5207,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1791,Z5633,Z1791,Z1791⟩,⟨(R Z2665 u113 113),Z6969,(R Z2665 u113 113),(R Z2665 u113 113)⟩⟩,⟨⟨Z538,(R Z4110 u120 120),Z538,Z538⟩,⟨Z1235,Z5306,Z1235,Z1235⟩,⟨(R u71 Z2023 71),(R Z5758 u120 120),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3029 57),(R Z7134 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4515 u102 102),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u76 Z1436 76),(R Z5409 u120 120),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u108 Z2225 108),Z6737,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3325,Z7372,Z3325,Z3325⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3337,(R Z7401 u28 28),(R u1 Z4 1)⟩,⟨(R u7 Z722 7),(R (R Z4542 u102 102) u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1447,(R Z5419 u100 100),Z1447,Z1447⟩,⟨Z2234,Z6743,Z2234,Z2234⟩⟩,⟨⟨Z194,Z3563,(R Z7690 u28 28),Z194⟩,⟨(R u114 Z899 114),Z4977,(R u114 Z899 114),(R u114 Z899 114)⟩,⟨Z1606,(R Z5522 u100 100),Z1606,Z1606⟩,⟨Z2448,Z6851,Z2448,Z2448⟩⟩,⟨⟨(R u71 Z369 71),Z3750,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1077,Z5213,Z1077,Z1077⟩,⟨(R Z1813 u100 100),Z5646,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2683,(R Z6982 u28 28),Z2683,Z2683⟩⟩,⟨⟨(R u76 Z577 76),Z4199,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u57 Z1250 57),(R Z5316 u102 102),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2038,Z5766,Z2038,Z2038⟩,⟨(R u57 Z3034 57),Z7147,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3385,(R Z7444 u28 28),(R u65 Z23 65)⟩,⟨Z768,Z4648,Z768,Z768⟩,⟨(R Z1497 u125 125),(R Z5440 u120 120),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6774,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩⟩,⟨⟨Z287,Z3611,(R Z7742 u28 28),Z287⟩,⟨(R Z942 u20 20),(R Z5000 u100 100),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1646,Z5549,Z1646,Z1646⟩,⟨(R u108 Z2486 108),Z6877,(R u108 Z2486 108),(R u108 Z2486 108)⟩⟩,⟨⟨(R u65 Z428 65),Z3818,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1124 u118 118),Z5238,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R Z1840 u44 44),(R Z5671 u100 100),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2825,Z7021,Z2825,Z2825⟩⟩,⟨⟨Z628,(R Z4301 u120 120),Z628,Z628⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5338,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2083,(R Z5799 u120 120),Z2083,Z2083⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z7195,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3445,(R Z7512 u28 28),(R u1 Z40 1)⟩,⟨(R u76 Z797 76),Z4932,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1555,Z5465,Z1555,Z1555⟩,⟨(R u126 Z2380 126),Z6800,(R u126 Z2380 126),(R u126 Z2380 126)⟩⟩,⟨⟨(R u71 Z318 71),Z3653,(R Z7768 u28 28),(R u71 Z318 71)⟩,⟨(R u84 Z1003 84),Z5020,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u65 Z1689 65),(R Z5591 u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),Z6899,(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122)⟩⟩,⟨⟨(R u76 Z470 76),Z3862,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u71 Z1158 71),(R Z5260 u102 102),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1931,(R Z5708 u102 102),Z1931,Z1931⟩,⟨(R u54 Z2879 54),Z7068,(R u54 Z2879 54),(R u54 Z2879 54)⟩⟩,⟨⟨Z654,(R Z4379 u102 102),Z654,Z654⟩,⟨Z1374,(R (R Z5360 u100 100) u120 120),Z1374,Z1374⟩,⟨Z2131,(R Z5836 u120 120),Z2131,Z2131⟩,⟨Z3243,(R Z7252 u28 28),Z3243,Z3243⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3498,(R Z7591 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z843 65),Z4953,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1584,(R Z5491 u120 120),Z1584,Z1584⟩,⟨Z2425,Z6831,Z2425,Z2425⟩⟩,⟨⟨(R u7 Z337 7),Z3696,Z7846,(R u7 Z337 7)⟩,⟨(R u84 Z1020 84),(R Z5054 u120 120),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R (R Z1760 u100 100) u102 102),Z5615,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2647,Z6939,Z2647,Z2647⟩⟩,⟨⟨(R Z514 u12 12),Z3947,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1205 u20 20),Z5283,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u7 Z1996 7),(R Z5730 u102 102),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2947 57),Z7107,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z695,(R Z4473 u100 100),Z695,Z695⟩,⟨(R u84 Z1422 84),Z5383,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2210 u44 44),Z6719,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u126 Z3294 126),Z7298,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3352,(R Z7413 u28 28),(R u1 Z10 1)⟩,⟨(R u71 Z736 71),Z4561,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5423,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u108 Z2274 108),Z6749,(R u108 Z2274 108),(R u108 Z2274 108)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3570,(R Z7696 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z904 84),Z4981,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5532 u102 102),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2452,Z6857,Z2452,Z2452⟩⟩,⟨⟨(R u1 Z389 1),Z3756,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u54 Z1086 54),Z5220,(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨Z1817,(R (R Z5653 u100 100) u102 102),Z1817,Z1817⟩,⟨(R u114 (R u84 Z2696 84) 114),(R Z6992 u28 28),(R u114 (R u84 Z2696 84) 114),(R u114 (R u84 Z2696 84) 114)⟩⟩,⟨⟨(R u108 (R u76 Z585 76) 108),Z4224,(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨(R u121 Z1271 121),Z5322,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2047,Z5772,Z2047,Z2047⟩,⟨(R u121 Z3048 121),Z7156,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3412,(R Z7450 u28 28),(R u65 Z28 65)⟩,⟨(R Z779 u12 12),Z4666,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u126 Z1533 126),(R Z5447 u100 100),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2326,Z6782,Z2326,Z2326⟩⟩,⟨⟨(R Z296 u102 102),Z3616,(R Z7749 u28 28),(R Z296 u102 102)⟩,⟨(R u84 Z947 84),(R Z5004 u102 102),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1653,Z5558,Z1653,Z1653⟩,⟨(R u108 Z2491 108),Z6886,(R u108 Z2491 108),(R u108 Z2491 108)⟩⟩,⟨⟨Z440,Z3825,Z440,Z440⟩,⟨(R Z1128 u118 118),(R Z5244 u120 120),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1893,(R Z5679 u100 100),Z1893,Z1893⟩,⟨(R Z2847 u53 53),Z7030,(R Z2847 u53 53),(R Z2847 u53 53)⟩⟩,⟨⟨Z635,(R Z4322 u100 100),Z635,Z635⟩,⟨(R Z1337 u122 122),Z5342,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u57 Z2095 57),Z5810,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3119 u122 122),Z7210,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3452,(R Z7526 u28 28),(R u1 Z44 1)⟩,⟨(R u76 Z801 76),Z4938,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1560,Z5471,Z1560,Z1560⟩,⟨(R u126 Z2393 126),Z6809,(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨(R u71 Z322 71),Z3661,Z7789,(R u71 Z322 71)⟩,⟨(R u84 Z1007 84),Z5027,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u65 Z1700 65),(R Z5598 u102 102),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2613,Z6906,Z2613,Z2613⟩⟩,⟨⟨(R u76 Z477 76),Z3868,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u71 Z1167 71),(R Z5266 u102 102),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u54 Z1940 54),(R (R Z5714 u102 102) u120 120),(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨Z2885,Z7075,Z2885,Z2885⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4411 u120 120),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1379,(R Z5365 u102 102),Z1379,Z1379⟩,⟨(R (R Z2160 u44 44) u58 58),Z5846,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3247,Z7258,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3505,(R Z7596 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u65 Z854 65),Z4959,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1589,Z5502,Z1589,Z1589⟩,⟨Z2429,Z6836,Z2429,Z2429⟩⟩,⟨⟨(R u7 Z341 7),Z3712,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1044,(R Z5196 u100 100),Z1044,Z1044⟩,⟨Z1770,(R Z5622 u120 120),Z1770,Z1770⟩,⟨Z2657,Z6950,Z2657,Z2657⟩⟩,⟨⟨Z519,(R Z4074 u100 100),Z519,Z519⟩,⟨Z1210,(R Z5289 u120 120),Z1210,Z1210⟩,⟨(R u71 Z2012 71),(R (R Z5744 u102 102) u120 120),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2963 121),Z7120,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z701,(R Z4486 u100 100),Z701,Z701⟩,⟨Z1427,Z5392,Z1427,Z1427⟩,⟨(R u108 Z2217 108),Z6725,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R Z3315 u120 120),(R Z7333 u28 28),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3359,Z7425,(R u1 Z14 1)⟩,⟨(R u71 Z745 71),Z4594,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1476,Z5429,Z1476,Z1476⟩,⟨(R u108 (R u76 Z2281 76) 108),Z6757,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3589,Z7725,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u114 Z909 114),Z4989,(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1637,(R Z5537 u102 102),Z1637,Z1637⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6863,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),Z3760,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1104,Z5225,Z1104,Z1104⟩,⟨Z1824,(R (R Z5658 u100 100) u102 102),Z1824,Z1824⟩,⟨(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),(R Z6996 u28 28),(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125)⟩⟩,⟨⟨(R u108 (R u76 Z591 76) 108),Z4259,(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨(R u121 Z1279 121),Z5327,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2054,(R Z5787 u120 120),Z2054,Z2054⟩,⟨(R u121 Z3058 121),Z7166,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3422,Z7460,(R u65 Z32 65)⟩,⟨(R u76 Z785 76),Z4706,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u126 Z1541 126),(R Z5455 u102 102),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2336,Z6787,Z2336,Z2336⟩⟩,⟨⟨(R u7 Z305 7),Z3633,(R Z7754 u28 28),(R u7 Z305 7)⟩,⟨Z958,(R Z5010 u102 102),Z958,Z958⟩,⟨Z1657,Z5570,Z1657,Z1657⟩,⟨(R u108 Z2498 108),Z6890,(R u108 Z2498 108),(R u108 Z2498 108)⟩⟩,⟨⟨Z458,Z3835,Z458,Z458⟩,⟨(R u7 Z1137 7),(R Z5250 u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u117 Z1909 117),(R Z5686 u100 100),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R Z2851 u53 53),Z7046,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨Z644,Z4334,Z644,Z644⟩,⟨Z1355,Z5347,Z1355,Z1355⟩,⟨(R u121 Z2115 121),Z5818,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),Z7227,(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3469,Z7547,(R u65 Z65 65)⟩,⟨Z808,Z4942,Z808,Z808⟩,⟨Z1566,Z5476,Z1566,Z1566⟩,⟨Z2404,Z6813,Z2404,Z2404⟩⟩,⟨⟨(R u71 Z329 71),Z3670,Z7806,(R u71 Z329 71)⟩,⟨(R u84 Z1011 84),(R Z5033 u120 120),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1713,(R Z5603 u102 102),Z1713,Z1713⟩,⟨Z2625,Z6919,Z2625,Z2625⟩⟩,⟨⟨(R u76 Z481 76),Z3882,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u71 Z1174 71),Z5272,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1981 7),(R Z5718 u102 102),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u54 Z2894 54),Z7084,(R u54 Z2894 54),(R u54 Z2894 54)⟩⟩,⟨⟨Z680,(R Z4427 u102 102),Z680,Z680⟩,⟨Z1386,(R Z5371 u102 102),Z1386,Z1386⟩,⟨Z2171,(R Z5866 u120 120),Z2171,Z2171⟩,⟨Z3257,Z7273,Z3257,Z3257⟩⟩⟩,⟨⟨⟨Z141,Z3521,Z7630,Z141⟩,⟨(R Z885 u20 20),Z4965,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1597,(R Z5509 u100 100),Z1597,Z1597⟩,⟨Z2437,(R Z6841 u28 28),Z2437,Z2437⟩⟩,⟨⟨(R u71 Z361 71),Z3718,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1054,Z5200,Z1054,Z1054⟩,⟨Z1788,Z5627,Z1788,Z1788⟩,⟨(R Z2661 u113 113),Z6964,(R Z2661 u113 113),(R Z2661 u113 113)⟩⟩,⟨⟨(R u76 Z525 76),Z4086,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1222,(R Z5295 u120 120),Z1222,Z1222⟩,⟨(R u71 Z2019 71),(R (R Z5751 u102 102) u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3020 57),(R Z7129 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z705,(R (R Z4503 u100 100) u120 120),Z705,Z705⟩,⟨(R u84 Z1431 84),(R Z5400 u120 120),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u108 Z2222 108),Z6733,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3321,(R Z7357 u28 28),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3376,Z7437,(R u1 Z18 1)⟩,⟨(R u71 Z751 71),Z4618,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1487,Z5434,Z1487,Z1487⟩,⟨Z2295,(R Z6769 u28 28),Z2295,Z2295⟩⟩,⟨⟨Z269,Z3596,(R Z7738 u28 28),Z269⟩,⟨Z935,(R Z4994 u100 100),Z935,Z935⟩,⟨Z1641,Z5543,Z1641,Z1641⟩,⟨(R u108 Z2481 108),Z6869,(R u108 Z2481 108),(R u108 Z2481 108)⟩⟩,⟨⟨(R u65 Z421 65),Z3784,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1110,(R Z5232 u120 120),Z1110,Z1110⟩,⟨Z1831,(R Z5664 u100 100),Z1831,Z1831⟩,⟨(R (R u117 (R Z2771 u113 113) 117) u125 125),Z7004,(R (R u117 (R Z2771 u113 113) 117) u125 125),(R (R u117 (R Z2771 u113 113) 117) u125 125)⟩⟩,⟨⟨Z609,Z4275,Z609,Z609⟩,⟨Z1296,Z5332,Z1296,Z1296⟩,⟨(R (R (R Z2079 u100 100) u102 102) u120 120),(R Z5793 u120 120),(R (R (R Z2079 u100 100) u102 102) u120 120),(R (R (R Z2079 u100 100) u102 102) u120 120)⟩,⟨Z3071,Z7181,Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3428,Z7472,(R u1 Z36 1)⟩,⟨(R u76 Z791 76),(R Z4925 u100 100),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u126 Z1546 126),(R (R Z5461 u102 102) u120 120),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2345 u125 125),Z6794,(R Z2345 u125 125),(R Z2345 u125 125)⟩⟩,⟨⟨(R u7 Z314 7),Z3645,(R Z7761 u28 28),(R u7 Z314 7)⟩,⟨(R u84 Z999 84),Z5014,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u1 Z1666 1),(R Z5584 u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2521 57),Z6894,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R Z462 u12 12),Z3858,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u7 Z1145 7),(R Z5256 u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1925,(R (R Z5699 u100 100) u120 120),Z1925,Z1925⟩,⟨(R u117 Z2865 117),(R Z7058 u28 28),(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨Z650,(R Z4359 u120 120),Z650,Z650⟩,⟨(R Z1364 u28 28),(R (R Z5352 u100 100) u102 102),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2123 121),(R Z5829 u120 120),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7243,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3475,Z7583,(R u65 Z69 65)⟩,⟨(R u1 Z821 1),(R Z4949 u120 120),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1579,(R Z5485 u120 120),Z1579,Z1579⟩,⟨Z2411,Z6823,Z2411,Z2411⟩⟩,⟨⟨(R u71 Z333 71),Z3690,Z7825,(R u71 Z333 71)⟩,⟨(R u84 Z1015 84),(R Z5039 u120 120),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R Z1735 u50 50),Z5609,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨Z2635,Z6932,Z2635,Z2635⟩⟩,⟨⟨Z486,Z3915,Z486,Z486⟩,⟨Z1191,Z5277,Z1191,Z1191⟩,⟨(R u7 Z1990 7),(R Z5724 u102 102),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2940 57),(R Z7097 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z684,Z4450,Z684,Z684⟩,⟨Z1390,(R Z5379 u120 120),Z1390,Z1390⟩,⟨Z2189,Z6713,Z2189,Z2189⟩,⟨(R Z3261 u125 125),Z7293,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3546,(R Z7647 u28 28),(R (R Z165 u12 12) u20 20)⟩,⟨(R u84 Z891 84),Z4969,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1602,Z5514,Z1602,Z1602⟩,⟨Z2441,(R Z6847 u28 28),Z2441,Z2441⟩⟩,⟨⟨(R u71 Z365 71),Z3735,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u117 Z1064 117),Z5208,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1802,(R Z5635 u120 120),Z1802,Z1802⟩,⟨Z2666,Z6970,Z2666,Z2666⟩⟩,⟨⟨Z545,(R Z4111 u120 120),Z545,Z545⟩,⟨(R u57 Z1239 57),(R Z5310 u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2030,Z5759,Z2030,Z2030⟩,⟨(R u57 Z3030 57),(R Z7135 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4523 u102 102),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u84 (R u76 Z1437 76) 84),Z5411,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨Z2226,(R Z6738 u28 28),Z2226,Z2226⟩,⟨Z3326,Z7375,Z3326,Z3326⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3339,Z7404,(R u1 Z5 1)⟩,⟨(R u7 Z723 7),(R (R Z4543 u102 102) u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1459,(R Z5420 u102 102),Z1459,Z1459⟩,⟨Z2241,Z6745,Z2241,Z2241⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3564,(R Z7692 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z901 84),Z4978,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1614,(R (R Z5529 u100 100) u120 120),Z1614,Z1614⟩,⟨Z2449,Z6853,Z2449,Z2449⟩⟩,⟨⟨(R u71 Z370 71),Z3752,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1079,Z5214,Z1079,Z1079⟩,⟨(R Z1814 u100 100),(R Z5650 u120 120),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2689 u20 20) u50 50),Z6983,(R (R Z2689 u20 20) u50 50),(R (R Z2689 u20 20) u50 50)⟩⟩,⟨⟨(R u108 (R u76 Z579 76) 108),(R Z4211 u102 102),(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨(R u121 Z1265 121),Z5317,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2041,Z5767,Z2041,Z2041⟩,⟨(R u121 Z3045 121),Z7150,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3386,(R Z7445 u28 28),(R u65 Z25 65)⟩,⟨Z773,Z4654,Z773,Z773⟩,⟨(R Z1498 u125 125),Z5441,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6777,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩⟩,⟨⟨Z290,Z3613,(R Z7743 u28 28),Z290⟩,⟨Z943,(R Z5001 u100 100),Z943,Z943⟩,⟨Z1650,Z5550,Z1650,Z1650⟩,⟨(R u108 Z2487 108),Z6881,(R u108 Z2487 108),(R u108 Z2487 108)⟩⟩,⟨⟨(R u65 Z430 65),Z3821,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1125 u118 118),Z5239,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z1842 u44 44),(R Z5672 u100 100),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨Z2830,Z7025,Z2830,Z2830⟩⟩,⟨⟨Z629,(R Z4303 u120 120),Z629,Z629⟩,⟨Z1322,Z5339,Z1322,Z1322⟩,⟨(R u57 Z2086 57),Z5800,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u108 Z3105 108),Z7197,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3446,Z7513,(R u1 Z41 1)⟩,⟨Z798,(R Z4934 u120 120),Z798,Z798⟩,⟨Z1556,Z5466,Z1556,Z1556⟩,⟨(R u126 Z2384 126),Z6801,(R u126 Z2384 126),(R u126 Z2384 126)⟩⟩,⟨⟨(R u71 Z319 71),Z3654,Z7777,(R u71 Z319 71)⟩,⟨(R u84 Z1004 84),Z5021,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u65 Z1692 65),(R (R Z5595 u100 100) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R u114 (R Z2610 u113 113) 114) u122 122),Z6900,(R (R u114 (R Z2610 u113 113) 114) u122 122),(R (R u114 (R Z2610 u113 113) 114) u122 122)⟩⟩,⟨⟨Z472,Z3863,Z472,Z472⟩,⟨(R u71 Z1161 71),(R Z5261 u102 102),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u54 Z1934 54),(R Z5709 u102 102),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u54 Z2881 54),Z7069,(R u54 Z2881 54),(R u54 Z2881 54)⟩⟩,⟨⟨Z657,Z4383,Z657,Z657⟩,⟨Z1375,(R Z5362 u100 100),Z1375,Z1375⟩,⟨Z2136,Z5837,Z2136,Z2136⟩,⟨Z3244,(R Z7254 u28 28),Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3500,(R Z7592 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z845 65),(R Z4955 u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1585,Z5492,Z1585,Z1585⟩,⟨Z2426,Z6832,Z2426,Z2426⟩⟩,⟨⟨(R u7 Z338 7),Z3707,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u84 Z1021 84),(R Z5055 u120 120),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1765,Z5616,Z1765,Z1765⟩,⟨Z2648,Z6940,Z2648,Z2648⟩⟩,⟨⟨(R Z515 u12 12),Z4055,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1206,Z5284,Z1206,Z1206⟩,⟨(R u7 Z1997 7),(R (R Z5735 u102 102) u120 120),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7111,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z696,(R Z4474 u100 100),Z696,Z696⟩,⟨(R u76 Z1423 76),(R Z5387 u120 120),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R Z2212 u44 44),Z6720,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u126 Z3302 126),Z7300,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3353,Z7416,(R u1 Z11 1)⟩,⟨(R u71 Z739 71),Z4562,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5424,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u108 (R u76 Z2275 76) 108),Z6753,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3572,Z7698,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u114 (R u84 Z905 84) 114),Z4982,(R u114 (R u84 Z905 84) 114),(R u114 (R u84 Z905 84) 114)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5533 u102 102),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2453,Z6858,Z2453,Z2453⟩⟩,⟨⟨(R u1 Z392 1),Z3757,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1088,Z5221,Z1088,Z1088⟩,⟨Z1819,(R (R Z5654 u100 100) u102 102),Z1819,Z1819⟩,⟨(R u84 Z2701 84),(R Z6993 u28 28),(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u108 (R u76 Z587 76) 108),(R Z4243 u120 120),(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨(R u121 Z1274 121),(R Z5324 u120 120),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2048,Z5773,Z2048,Z2048⟩,⟨(R u121 Z3055 121),Z7158,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3413,(R Z7451 u28 28),(R u65 Z29 65)⟩,⟨(R Z780 u12 12),Z4670,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u126 Z1535 126),(R (R Z5451 u100 100) u120 120),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2330,Z6784,Z2330,Z2330⟩⟩,⟨⟨(R Z297 u102 102),Z3618,(R Z7751 u28 28),(R Z297 u102 102)⟩,⟨(R u84 Z948 84),(R Z5005 u102 102),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1654,(R Z5563 u120 120),Z1654,Z1654⟩,⟨(R u108 Z2493 108),Z6887,(R u108 Z2493 108),(R u108 Z2493 108)⟩⟩,⟨⟨Z446,Z3829,Z446,Z446⟩,⟨Z1129,Z5245,Z1129,Z1129⟩,⟨(R Z1894 u53 53),(R Z5680 u100 100),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R Z2848 u53 53),Z7036,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨Z637,(R Z4327 u102 102),Z637,Z637⟩,⟨(R Z1338 u122 122),Z5343,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u57 Z2099 57),(R Z5814 u120 120),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 Z3202 126),(R Z7217 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3454,(R Z7528 u28 28),(R u65 Z62 65)⟩,⟨(R u76 Z802 76),Z4939,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1562,Z5472,Z1562,Z1562⟩,⟨(R Z2396 u102 102),Z6810,(R Z2396 u102 102),(R Z2396 u102 102)⟩⟩,⟨⟨(R u71 Z326 71),Z3663,Z7796,(R u71 Z326 71)⟩,⟨(R u84 Z1008 84),Z5028,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u65 Z1703 65),(R Z5599 u102 102),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2619,Z6910,Z2619,Z2619⟩⟩,⟨⟨(R u76 Z478 76),Z3875,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u71 Z1169 71),(R Z5267 u102 102),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u54 Z1943 54),(R Z5715 u102 102),(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨Z2888,Z7076,Z2888,Z2888⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4419,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1381,(R Z5366 u102 102),Z1381,Z1381⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5850 u120 120),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3254,Z7262,Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3506,Z7607,(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z859 u113 113),Z4961,(R Z859 u113 113),(R Z859 u113 113)⟩,⟨Z1591,(R Z5506 u120 120),Z1591,Z1591⟩,⟨Z2430,Z6837,Z2430,Z2430⟩⟩,⟨⟨(R u7 Z342 7),Z3713,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1046 u53 53),(R Z5197 u102 102),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1771,Z5623,Z1771,Z1771⟩,⟨Z2658,Z6954,Z2658,Z2658⟩⟩,⟨⟨(R u76 Z520 76),(R Z4078 u102 102),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u84 Z1213 84),Z5290,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u71 Z2013 71),(R Z5745 u102 102),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),Z7121,(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125)⟩⟩,⟨⟨Z702,(R Z4494 u100 100),Z702,Z702⟩,⟨(R u84 (R u76 Z1428 76) 84),(R Z5394 u120 120),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R u108 Z2219 108),Z6726,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3317,(R Z7343 u28 28),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3372,Z7427,(R u1 Z15 1)⟩,⟨(R u71 Z746 71),Z4602,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1481,(R Z5431 u100 100),Z1481,Z1481⟩,⟨(R u108 (R u76 Z2284 76) 108),Z6759,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩⟩,⟨⟨Z247,Z3591,(R Z7734 u28 28),Z247⟩,⟨(R u114 Z910 114),Z4990,(R u114 Z910 114),(R u114 Z910 114)⟩,⟨Z1638,(R (R Z5539 u102 102) u120 120),Z1638,Z1638⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6864,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u1 Z402 1),Z3762,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1105,Z5226,Z1105,Z1105⟩,⟨Z1825,(R (R (R Z5660 u100 100) u102 102) u120 120),Z1825,Z1825⟩,⟨(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),(R Z6998 u28 28),(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125)⟩⟩,⟨⟨(R u108 (R u76 Z592 76) 108),(R Z4266 u100 100),(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,⟨(R u121 Z1280 121),(R Z5329 u102 102),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2055,Z5788,Z2055,Z2055⟩,⟨(R u121 Z3059 121),Z7170,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3424,Z7461,(R u65 Z33 65)⟩,⟨Z787,(R Z4723 u120 120),Z787,Z787⟩,⟨(R u126 Z1542 126),(R Z5456 u102 102),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2339,Z6788,Z2339,Z2339⟩⟩,⟨⟨(R u7 Z306 7),Z3635,(R Z7756 u28 28),(R u7 Z306 7)⟩,⟨Z969,(R Z5011 u102 102),Z969,Z969⟩,⟨Z1658,Z5571,Z1658,Z1658⟩,⟨(R u108 Z2499 108),(R Z6891 u28 28),(R u108 Z2499 108),(R u108 Z2499 108)⟩⟩,⟨⟨Z459,Z3837,Z459,Z459⟩,⟨(R u7 Z1139 7),(R Z5251 u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u117 Z1911 117),(R (R Z5690 u100 100) u120 120),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2862 117),Z7048,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨Z646,Z4335,Z646,Z646⟩,⟨Z1358,(R Z5349 u120 120),Z1358,Z1358⟩,⟨(R u121 Z2117 121),(R Z5820 u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3211,(R Z7238 u28 28),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3470,Z7559,(R u65 Z66 65)⟩,⟨Z811,Z4944,Z811,Z811⟩,⟨Z1574,(R Z5478 u120 120),Z1574,Z1574⟩,⟨Z2406,Z6818,Z2406,Z2406⟩⟩,⟨⟨(R u71 Z330 71),Z3672,Z7809,(R u71 Z330 71)⟩,⟨(R u84 Z1012 84),Z5034,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1714,(R (R Z5605 u102 102) u120 120),Z1714,Z1714⟩,⟨Z2629,(R Z6922 u28 28),Z2629,Z2629⟩⟩,⟨⟨(R u76 Z482 76),Z3883,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u71 Z1175 71),(R Z5274 u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1984 7),(R Z5720 u102 102),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2897,(R Z7085 u28 28),Z2897,Z2897⟩⟩,⟨⟨Z681,Z4429,Z681,Z681⟩,⟨Z1387,(R Z5372 u102 102),Z1387,Z1387⟩,⟨(R u108 Z2173 108),(R Z5867 u120 120),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R Z3258 u125 125),Z7275,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3522,(R Z7633 u28 28),(R (R Z162 u12 12) u20 20)⟩,⟨(R (R Z887 u20 20) u50 50),Z4966,(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨Z1598,(R Z5510 u102 102),Z1598,Z1598⟩,⟨Z2438,(R Z6843 u28 28),Z2438,Z2438⟩⟩,⟨⟨(R u71 Z362 71),Z3719,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u117 Z1056 117),(R Z5205 u120 120),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1789,(R Z5629 u120 120),Z1789,Z1789⟩,⟨(R Z2662 u113 113),Z6965,(R Z2662 u113 113),(R Z2662 u113 113)⟩⟩,⟨⟨(R u76 Z526 76),Z4089,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u84 Z1225 84),Z5296,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u71 Z2021 71),(R Z5752 u102 102),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3021 57),(R Z7130 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4506 u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u76 Z1432 76),Z5401,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u108 Z2223 108),Z6734,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3322,(R Z7359 u28 28),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3380,Z7438,(R u65 Z19 65)⟩,⟨Z754,Z4619,Z754,Z754⟩,⟨Z1490,Z5435,Z1490,Z1490⟩,⟨Z2310,Z6771,Z2310,Z2310⟩⟩,⟨⟨Z270,Z3606,(R Z7739 u28 28),Z270⟩,⟨(R Z938 u20 20),(R Z4995 u100 100),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1642,Z5544,Z1642,Z1642⟩,⟨Z2482,Z6872,Z2482,Z2482⟩⟩,⟨⟨(R u65 Z422 65),Z3789,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1114,Z5233,Z1114,Z1114⟩,⟨Z1834,(R Z5665 u100 100),Z1834,Z1834⟩,⟨(R u62 (R u54 Z2786 54) 62),Z7016,(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩⟩,⟨⟨Z620,Z4279,Z620,Z620⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5333,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2080 u102 102) u120 120),Z5794,(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z7185,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3430,Z7481,(R u1 Z37 1)⟩,⟨Z794,(R Z4926 u102 102),Z794,Z794⟩,⟨Z1547,(R Z5462 u102 102),Z1547,Z1547⟩,⟨(R Z2346 u125 125),Z6795,(R Z2346 u125 125),(R Z2346 u125 125)⟩⟩,⟨⟨(R u7 Z315 7),Z3647,(R Z7762 u28 28),(R u7 Z315 7)⟩,⟨(R u84 Z1000 84),Z5016,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u1 Z1672 1),(R Z5585 u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2522 57),Z6895,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R Z464 u12 12),Z3859,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u7 Z1146 7),(R Z5257 u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u54 Z1927 54),(R Z5701 u100 100),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u117 Z2866 117),Z7059,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨Z651,Z4367,Z651,Z651⟩,⟨Z1368,(R Z5354 u100 100),Z1368,Z1368⟩,⟨(R u121 Z2125 121),Z5830,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7249 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3489,(R Z7588 u28 28),(R u65 Z70 65)⟩,⟨(R u1 Z823 1),Z4950,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1580,Z5486,Z1580,Z1580⟩,⟨Z2412,Z6824,Z2412,Z2412⟩⟩,⟨⟨Z334,Z3691,Z7830,Z334⟩,⟨(R u84 Z1016 84),Z5041,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z1736 u50 50),Z5610,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨Z2644,Z6933,Z2644,Z2644⟩⟩,⟨⟨Z491,Z3923,Z491,Z491⟩,⟨Z1196,Z5278,Z1196,Z1196⟩,⟨(R u7 Z1992 7),(R Z5725 u102 102),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2941 57),Z7099,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z686,(R Z4459 u120 120),Z686,Z686⟩,⟨Z1391,Z5380,Z1391,Z1391⟩,⟨Z2204,Z6715,Z2204,Z2204⟩,⟨(R Z3263 u125 125),Z7294,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3547,Z7668,(R (R Z166 u12 12) u20 20)⟩,⟨(R u84 Z892 84),Z4970,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1603,Z5516,Z1603,Z1603⟩,⟨Z2443,Z6848,Z2443,Z2443⟩⟩,⟨⟨(R u71 Z366 71),Z3737,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u117 Z1067 117),(R Z5210 u100 100),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1803,Z5637,Z1803,Z1803⟩,⟨Z2671,(R Z6972 u28 28),Z2671,Z2671⟩⟩,⟨⟨(R u76 Z573 76),Z4114,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u57 Z1242 57),(R Z5311 u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2032,Z5761,Z2032,Z2032⟩,⟨(R u57 Z3031 57),Z7138,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4526 u102 102),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u84 Z1438 84),(R Z5415 u120 120),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2230,Z6739,Z2230,Z2230⟩,⟨Z3328,Z7378,Z3328,Z3328⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3341,Z7406,(R u1 Z6 1)⟩,⟨(R u7 Z725 7),(R Z4547 u102 102),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1461,Z5421,Z1461,Z1461⟩,⟨(R u108 Z2269 108),Z6746,(R u108 Z2269 108),(R u108 Z2269 108)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3566,(R Z7694 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z902 84),(R Z4979 u100 100),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5530 u100 100),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2450,Z6854,Z2450,Z2450⟩⟩,⟨⟨Z386,Z3753,Z386,Z386⟩,⟨(R u54 Z1080 54),Z5217,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R Z1815 u100 100),(R Z5651 u120 120),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2691 u20 20),Z6985,(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨(R u108 (R u76 Z581 76) 108),Z4215,(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨(R u121 Z1268 121),Z5319,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2042,Z5769,Z2042,Z2042⟩,⟨(R u121 Z3046 121),Z7153,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3388,(R Z7446 u28 28),(R u65 Z26 65)⟩,⟨Z774,(R Z4662 u120 120),Z774,Z774⟩,⟨(R Z1499 u125 125),(R (R Z5443 u100 100) u102 102),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2323,Z6779,Z2323,Z2323⟩⟩,⟨⟨Z294,Z3614,(R Z7745 u28 28),Z294⟩,⟨(R u84 Z944 84),(R Z5002 u102 102),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1651,Z5551,Z1651,Z1651⟩,⟨Z2488,Z6884,Z2488,Z2488⟩⟩,⟨⟨(R u65 Z431 65),Z3823,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1126 u118 118),Z5240,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R Z1844 u44 44),(R Z5673 u100 100),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2832,Z7028,Z2832,Z2832⟩⟩,⟨⟨Z631,Z4311,Z631,Z631⟩,⟨Z1331,(R Z5340 u100 100),Z1331,Z1331⟩,⟨(R u57 Z2089 57),Z5801,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u108 Z3114 108),Z7203,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3449,Z7517,(R u1 Z42 1)⟩,⟨Z799,Z4935,Z799,Z799⟩,⟨Z1557,Z5468,Z1557,Z1557⟩,⟨(R u126 Z2386 126),Z6807,(R u126 Z2386 126),(R u126 Z2386 126)⟩⟩,⟨⟨(R u71 Z320 71),Z3656,Z7779,(R u71 Z320 71)⟩,⟨(R u84 Z1005 84),Z5022,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u65 Z1694 65),(R Z5596 u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),Z6903,(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122)⟩⟩,⟨⟨Z473,Z3864,Z473,Z473⟩,⟨(R u71 Z1163 71),(R Z5263 u102 102),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u54 Z1936 54),(R Z5710 u102 102),(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R u54 Z2882 54),(R Z7072 u28 28),(R u54 Z2882 54),(R u54 Z2882 54)⟩⟩,⟨⟨Z663,Z4402,Z663,Z663⟩,⟨Z1376,(R Z5363 u102 102),Z1376,Z1376⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z5844 u120 120),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3245,(R Z7255 u28 28),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3501,(R Z7594 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z849 65),Z4956,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1586,Z5493,Z1586,Z1586⟩,⟨Z2427,Z6833,Z2427,Z2427⟩⟩,⟨⟨(R u7 Z339 7),Z3708,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1022 84),Z5056,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1767,Z5617,Z1767,Z1767⟩,⟨Z2649,Z6941,Z2649,Z2649⟩⟩,⟨⟨(R Z517 u12 12),Z4059,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R Z1207 u20 20),Z5285,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u71 Z2007 71),(R Z5736 u102 102),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2956 121),Z7113,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z699,(R Z4475 u100 100),Z699,Z699⟩,⟨(R u84 Z1425 84),Z5389,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R Z2213 u44 44),Z6723,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u126 Z3303 126),(R Z7310 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3355,Z7418,(R u1 Z12 1)⟩,⟨(R u71 Z740 71),Z4563,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5426,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u108 (R u76 Z2278 76) 108),(R Z6754 u28 28),(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3575,Z7707,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u114 (R u84 Z906 84) 114),Z4983,(R u114 (R u84 Z906 84) 114),(R u114 (R u84 Z906 84) 114)⟩,⟨Z1633,(R Z5534 u102 102),Z1633,Z1633⟩,⟨Z2454,Z6860,Z2454,Z2454⟩⟩,⟨⟨(R u1 Z395 1),Z3758,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u54 Z1095 54),(R Z5223 u100 100),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨Z1821,(R (R Z5655 u100 100) u102 102),Z1821,Z1821⟩,⟨(R u114 (R u84 Z2707 84) 114),(R Z6994 u28 28),(R u114 (R u84 Z2707 84) 114),(R u114 (R u84 Z2707 84) 114)⟩⟩,⟨⟨(R u108 (R u76 Z588 76) 108),Z4246,(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨(R u121 Z1276 121),Z5325,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2052,(R Z5780 u120 120),Z2052,Z2052⟩,⟨(R u121 Z3056 121),Z7164,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3415,Z7454,(R u65 Z30 65)⟩,⟨Z782,(R Z4699 u120 120),Z782,Z782⟩,⟨(R u126 Z1536 126),(R Z5453 u100 100),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2332,Z6785,Z2332,Z2332⟩⟩,⟨⟨(R Z298 u102 102),Z3619,(R Z7752 u28 28),(R Z298 u102 102)⟩,⟨(R u84 Z950 84),(R Z5007 u102 102),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1655,Z5564,Z1655,Z1655⟩,⟨Z2495,Z6888,Z2495,Z2495⟩⟩,⟨⟨Z450,Z3830,Z450,Z450⟩,⟨(R u7 Z1132 7),(R (R Z5247 u100 100) u102 102),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z1895 u53 53),(R (R Z5684 u100 100) u120 120),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R Z2849 u53 53),(R Z7043 u28 28),(R Z2849 u53 53),(R Z2849 u53 53)⟩⟩,⟨⟨Z638,Z4330,Z638,Z638⟩,⟨(R Z1340 u122 122),Z5344,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R u57 Z2100 57),(R Z5815 u120 120),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3203 126),Z7220,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3456,(R Z7529 u28 28),(R u65 Z63 65)⟩,⟨(R u76 Z803 76),(R Z4940 u100 100),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1563,Z5473,Z1563,Z1563⟩,⟨Z2401,Z6811,Z2401,Z2401⟩⟩,⟨⟨(R u71 Z327 71),Z3665,Z7801,(R u71 Z327 71)⟩,⟨(R u84 Z1009 84),Z5029,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R Z1706 u113 113),(R Z5600 u102 102),(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨Z2620,Z6912,Z2620,Z2620⟩⟩,⟨⟨(R u76 Z479 76),Z3880,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u71 Z1171 71),Z5268,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z1946 u46 46),(R Z5716 u102 102),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u54 Z2890 54),Z7077,(R u54 Z2890 54),(R u54 Z2890 54)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4422 u100 100),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1384,(R Z5368 u102 102),Z1384,Z1384⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z5851 u120 120),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3255,Z7265,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3517,Z7613,(R u71 (R u65 Z126 65) 71)⟩,⟨Z864,(R Z4963 u120 120),Z864,Z864⟩,⟨Z1592,(R Z5507 u120 120),Z1592,Z1592⟩,⟨Z2431,(R Z6839 u28 28),Z2431,Z2431⟩⟩,⟨⟨(R u7 Z343 7),Z3715,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1049 u53 53),Z5198,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1773,Z5624,Z1773,Z1773⟩,⟨Z2659,Z6959,Z2659,Z2659⟩⟩,⟨⟨(R u76 Z522 76),(R Z4079 u102 102),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u84 Z1219 84),Z5291,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u71 Z2016 71),(R Z5746 u102 102),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3018,Z7123,Z3018,Z3018⟩⟩,⟨⟨Z703,(R (R Z4501 u100 100) u120 120),Z703,Z703⟩,⟨(R u84 Z1429 84),Z5395,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u108 Z2220 108),Z6731,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3318,(R Z7353 u28 28),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3373,(R Z7434 u28 28),(R u1 Z16 1)⟩,⟨(R u71 Z748 71),(R Z4610 u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1484,(R Z5432 u102 102),Z1484,Z1484⟩,⟨(R u108 (R u76 Z2287 76) 108),Z6762,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩⟩,⟨⟨Z267,Z3593,(R Z7735 u28 28),Z267⟩,⟨Z917,(R (R Z4991 u100 100) u102 102),Z917,Z917⟩,⟨Z1639,(R Z5540 u102 102),Z1639,Z1639⟩,⟨(R (R Z2478 u46 46) u64 64),Z6866,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),Z3763,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1107,Z5227,Z1107,Z1107⟩,⟨Z1828,(R (R Z5661 u100 100) u102 102),Z1828,Z1828⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z6999 u28 28),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4268 u100 100),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1282,Z5330,Z1282,Z1282⟩,⟨(R (R (R Z2077 u100 100) u102 102) u120 120),Z5789,(R (R (R Z2077 u100 100) u102 102) u120 120),(R (R (R Z2077 u100 100) u102 102) u120 120)⟩,⟨(R u121 Z3060 121),(R Z7178 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3425,Z7463,(R u65 Z34 65)⟩,⟨Z788,(R Z4724 u120 120),Z788,Z788⟩,⟨(R u126 Z1544 126),(R Z5457 u102 102),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2342 u125 125),Z6790,(R Z2342 u125 125),(R Z2342 u125 125)⟩⟩,⟨⟨(R u7 Z308 7),Z3642,(R Z7757 u28 28),(R u7 Z308 7)⟩,⟨(R u84 Z997 84),Z5012,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1659,(R Z5578 u120 120),Z1659,Z1659⟩,⟨Z2500,Z6892,Z2500,Z2500⟩⟩,⟨⟨Z460,Z3840,Z460,Z460⟩,⟨(R u7 Z1141 7),(R Z5253 u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u117 Z1914 117),(R Z5691 u100 100),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2863 117),Z7054,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z647,Z4342,Z647,Z647⟩,⟨Z1361,Z5350,Z1361,Z1361⟩,⟨(R u121 Z2119 121),Z5821,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3231,Z7241,Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3471,(R Z7568 u28 28),(R u65 Z67 65)⟩,⟨(R u1 Z814 1),Z4945,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1577,Z5480,Z1577,Z1577⟩,⟨Z2407,Z6821,Z2407,Z2407⟩⟩,⟨⟨(R u71 Z331 71),Z3675,Z7810,(R u71 Z331 71)⟩,⟨(R u84 Z1013 84),Z5035,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1723,(R Z5606 u102 102),Z1723,Z1723⟩,⟨Z2632,Z6923,Z2632,Z2632⟩⟩,⟨⟨Z483,Z3885,Z483,Z483⟩,⟨Z1182,Z5275,Z1182,Z1182⟩,⟨(R u7 Z1986 7),(R (R Z5722 u102 102) u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2903 u64 64),Z7088,(R Z2903 u64 64),(R Z2903 u64 64)⟩⟩,⟨⟨Z682,Z4431,Z682,Z682⟩,⟨Z1388,Z5374,Z1388,Z1388⟩,⟨(R u108 Z2177 108),Z5868,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R Z3259 u125 125),Z7276,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3524,Z7636,(R Z163 u12 12)⟩,⟨(R (R Z888 u20 20) u50 50),(R Z4967 u100 100),(R (R Z888 u20 20) u50 50),(R (R Z888 u20 20) u50 50)⟩,⟨Z1600,Z5511,Z1600,Z1600⟩,⟨Z2439,(R Z6845 u28 28),Z2439,Z2439⟩⟩,⟨⟨(R u71 Z363 71),Z3722,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u117 Z1058 117),Z5206,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1790,Z5630,Z1790,Z1790⟩,⟨(R Z2663 u113 113),Z6966,(R Z2663 u113 113),(R Z2663 u113 113)⟩⟩,⟨⟨(R u76 Z529 76),Z4102,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R Z1232 u120 120),(R Z5304 u120 120),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u71 Z2022 71),Z5753,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3022 57),(R Z7132 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4510 u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u84 (R u76 Z1434 76) 84),Z5402,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨(R u108 Z2224 108),Z6735,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3323,Z7367,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3382,Z7439,(R u65 Z21 65)⟩,⟨Z758,(R Z4640 u120 120),Z758,Z758⟩,⟨(R Z1495 u125 125),Z5436,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6772,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩⟩,⟨⟨Z271,Z3609,(R Z7740 u28 28),Z271⟩,⟨(R Z940 u20 20),(R Z4997 u100 100),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1643,Z5546,Z1643,Z1643⟩,⟨Z2484,Z6875,Z2484,Z2484⟩⟩,⟨⟨(R u65 Z424 65),Z3795,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1116,(R Z5235 u100 100),Z1116,Z1116⟩,⟨Z1837,(R (R Z5669 u100 100) u120 120),Z1837,Z1837⟩,⟨(R u62 (R u54 Z2787 54) 62),Z7017,(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩⟩,⟨⟨Z621,Z4283,Z621,Z621⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5335,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2081 u100 100) u120 120),Z5795,(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7191,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3441,(R Z7491 u28 28),(R u1 Z38 1)⟩,⟨(R u76 Z795 76),Z4928,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1553,(R Z5463 u102 102),Z1553,Z1553⟩,⟨(R Z2347 u125 125),(R Z6796 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨(R u7 Z316 7),Z3649,(R Z7766 u28 28),(R u7 Z316 7)⟩,⟨(R u84 Z1001 84),(R Z5018 u120 120),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u1 Z1674 1),Z5586,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u114 Z2602 114),Z6896,(R u114 Z2602 114),(R u114 Z2602 114)⟩⟩,⟨⟨(R u76 Z467 76),Z3860,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u7 Z1148 7),(R Z5258 u102 102),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1928,(R (R Z5705 u100 100) u120 120),Z1928,Z1928⟩,⟨Z2869,Z7061,Z2869,Z2869⟩⟩,⟨⟨Z652,Z4372,Z652,Z652⟩,⟨Z1369,(R Z5355 u100 100),Z1369,Z1369⟩,⟨(R u121 Z2126 121),Z5831,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7250 u28 28),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3491,(R Z7589 u28 28),(R u65 Z71 65)⟩,⟨(R u1 Z827 1),Z4951,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1581,Z5487,Z1581,Z1581⟩,⟨Z2413,(R Z6829 u28 28),Z2413,Z2413⟩⟩,⟨⟨(R u7 Z335 7),Z3692,Z7834,(R u7 Z335 7)⟩,⟨(R u84 Z1017 84),(R Z5048 u120 120),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u114 Z1746 114),Z5612,(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨Z2645,(R Z6936 u28 28),Z2645,Z2645⟩⟩,⟨⟨Z493,(R Z3931 u102 102),Z493,Z493⟩,⟨Z1197,Z5280,Z1197,Z1197⟩,⟨(R u7 Z1993 7),(R Z5727 u102 102),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2945 57),Z7100,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z689,Z4467,Z689,Z689⟩,⟨Z1392,Z5381,Z1392,Z1392⟩,⟨Z2207,Z6716,Z2207,Z2207⟩,⟨(R u126 Z3291 126),Z7296,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z3548,Z7680,(R u84 (R u76 Z181 76) 84)⟩,⟨(R u114 (R u84 Z894 84) 114),Z4971,(R u114 (R u84 Z894 84) 114),(R u114 (R u84 Z894 84) 114)⟩,⟨Z1604,Z5519,Z1604,Z1604⟩,⟨Z2444,Z6849,Z2444,Z2444⟩⟩,⟨⟨(R u71 Z367 71),Z3739,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1070,(R Z5211 u102 102),Z1070,Z1070⟩,⟨Z1805,(R Z5644 u120 120),Z1805,Z1805⟩,⟨Z2672,Z6975,Z2672,Z2672⟩⟩,⟨⟨(R u76 Z574 76),Z4191,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u57 Z1244 57),Z5313,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2035,Z5763,Z2035,Z2035⟩,⟨(R u57 Z3032 57),Z7140,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4535 u102 102),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u76 Z1439 76),(R Z5416 u120 120),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2232,Z6740,Z2232,Z2232⟩,⟨Z3333,Z7390,Z3333,Z3333⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43008 ok43008)
