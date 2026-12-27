import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s28113 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473785) (lf 90117) (lf 90117)) (node (lf 12013838499) (lf 1026915281496997932) (lf 12013838499) (lf 12013838499)) (node (lf 7896134315035445444742) (lf 7674728314962298044424) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 131407411765419)) (node (node (lf 10268844169) (lf 123158188318784) (lf 10268844169) (lf 10268844169)) (node (lf 24741897609229) (lf 8634112159970596012096) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465223) (lf 96767761055776) (lf 5436465223) (lf 5436465223)) (lf 1666396739890462770)) (node (node (lf 1543675923) (lf 8634040080386325397528) (lf 1543675923) (lf 1543675923)) (node (lf 16174686353) (lf 1103472077786349576) (lf 16174686353) (lf 16174686353)) (node (lf 14564384919) (lf 7969930296323065118788) (lf 14564384919) (lf 14564384919)) (lf 3318163)) (node (node (lf 88520954929289) (lf 15034024008) (lf 88520954929289) (lf 88520954929289)) (node (lf 69823350956087) (lf 1103490771497566246) (lf 69823350956087) (lf 69823350956087)) (lf 7181492323) (lf 3506485))) (node (node (node (lf 1204359) (lf 864774695634010119) (lf 1204359) (lf 1204359)) (node (lf 99517413499043) (lf 8486403092794760036404) (lf 99517413499043) (lf 99517413499043)) (node (lf 12101460473106039095364) (lf 114358605185036) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 1941677)) (node (node (lf 9887652990688889487364) (lf 15033491582) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 103915460010125) (lf 1035937873914544200) (lf 103915460010125) (lf 103915460010125)) (node (lf 62127843434569) (lf 8781541981979301953572) (lf 62127843434569) (lf 62127843434569)) (lf 8523817079)) (node (node (lf 3556941843) (lf 98967589650476) (lf 3556941843) (lf 3556941843)) (node (lf 1482805) (lf 1103489670241091596) (lf 1482805) (lf 1482805)) (lf 8120901705) (lf 3293453)) (node (node (lf 120407194820755) (lf 15302606948) (lf 120407194820755) (lf 120407194820755)) (node (lf 141300197744801) (lf 16443277380) (lf 141300197744801) (lf 141300197744801)) (lf 195719848542244) (lf 3457353))) (node (node (node (lf 2483134469) (lf 12885426187) (lf 2483134469) (lf 2483134469)) (node (lf 88859811120685952352403462) (lf 8486403093894271664182) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 119310502109321) (lf 107762072190996) (lf 119310502109321) (lf 119310502109321)) (lf 132507192090855)) (node (node (lf 1433739) (lf 125354526933016) (lf 1433739) (lf 1433739)) (node (lf 4228243495) (lf 1035945570495938646) (lf 4228243495) (lf 4228243495)) (node (lf 16174948497) (lf 118758665027626) (lf 16174948497) (lf 16174948497)) (lf 1117028512710705334)) (node (node (lf 84023517546404981246148614) (lf 117659824472116) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105015642841255) (lf 1103512760522489876) (lf 105015642841255) (lf 105015642841255)) (lf 9150593986187843141784) (lf 3277083)) (node (node (lf 12819095707) (lf 15301853284) (lf 12819095707) (lf 12819095707)) (node (lf 15235326147) (lf 1103496271203270726) (lf 15235326147) (lf 15235326147)) (lf 16040911075) (lf 3514795))) (node (node (node (lf 73735) (lf 1032199) (lf 73735) (lf 73735)) (node (lf 1450121) (lf 1035927978309894198) (lf 1450121) (lf 1450121)) (node (lf 129207314800843) (lf 104463671476246) (lf 129207314800843) (lf 129207314800843)) (lf 17248952559)) (node (node (lf 5435957257) (lf 8486322012608304431128) (lf 5435957257) (lf 5435957257)) (node (lf 62126769446929) (lf 1080990369439416422) (lf 62126769446929) (lf 62126769446929)) (node (lf 729109) (lf 108864805060676) (lf 729109) (lf 729109)) (lf 210015244697710)) (node (node (lf 18143619768341) (lf 128655075131446) (lf 18143619768341) (lf 18143619768341)) (node (lf 12819194011) (lf 1103496268653133856) (lf 12819194011) (lf 12819194011)) (lf 123159933796510) (lf 3195179)) (node (node (lf 123705863905425) (lf 8486322023603420708908) (lf 123705863905425) (lf 123705863905425)) (node (lf 1026930679425286276) (lf 7305649318299359805448) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 1974501) (lf 3309935)))) (node (node (node (node (lf 155659) (lf 3219847) (lf 155659) (lf 155659)) (node (lf 12013887651) (lf 1116987274044571692) (lf 12013887651) (lf 12013887651)) (node (lf 8486466157489704943750) (lf 8781541966586139164680) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1071986469458493610)) (node (node (lf 1138699) (lf 1035937874518523976) (lf 1138699) (lf 1138699)) (node (lf 1351106279510458380) (lf 1008923977697640520) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 7449731143) (lf 118757993938976) (lf 7449731143) (lf 7449731143)) (lf 2007219)) (node (node (lf 1812127763) (lf 119856969007128) (lf 1812127763) (lf 1812127763)) (node (lf 3557187619) (lf 16442785800) (lf 3557187619) (lf 3557187619)) (node (lf 14430134423) (lf 8781623065464292442182) (lf 14430134423) (lf 14430134423)) (lf 3514795)) (node (node (lf 119307817394325) (lf 131954818023496) (lf 119307817394325) (lf 119307817394325)) (node (lf 106115691372703) (lf 16443064362) (lf 106115691372703) (lf 106115691372703)) (lf 15504023779) (lf 3350935))) (node (node (node (lf 1335435) (lf 1035911486239457304) (lf 1335435) (lf 1335435)) (node (lf 12148056197) (lf 963869284760207412) (lf 12148056197) (lf 12148056197)) (node (lf 119310502125765) (lf 82473304375316) (lf 119310502125765) (lf 119310502125765)) (lf 62129856929871)) (node (node (lf 774698310208405636) (lf 1080989262411497483) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8707655931444491223180) (lf 1080973870188331080) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1513271052884099088) (lf 104464745218086) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 8523800679)) (node (node (lf 810731505810817156) (lf 117659287601196) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 169328347742228) (lf 1103512759985618956) (lf 169328347742228) (lf 169328347742228)) (lf 123709622509769) (lf 3244303)) (node (node (lf 1302559) (lf 16644784248) (lf 1302559) (lf 1302559)) (node (lf 1153027620231151792) (lf 16443441240) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 125909316706469) (lf 3244363))) (node (node (node (lf 4630814725) (lf 1835143) (lf 4630814725) (lf 4630814725)) (node (lf 15503646887) (lf 900819989488533558) (lf 15503646887) (lf 15503646887)) (node (lf 14027399305) (lf 130851816718356) (lf 14027399305) (lf 14027399305)) (lf 131407411994799)) (node (node (lf 1695879) (lf 136349643374616) (lf 1695879) (lf 1695879)) (node (lf 11879702695) (lf 9150666042126304673878) (lf 11879702695) (lf 11879702695)) (node (lf 8855446076609906933904) (lf 118759067680816) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 206716307161176)) (node (node (lf 118207768879251) (lf 126455917625396) (lf 118207768879251) (lf 118207768879251)) (node (lf 855784546461073558) (lf 1103489670912180246) (lf 855784546461073558) (lf 855784546461073558)) (lf 14698504347) (lf 3277089)) (node (node (lf 1564831) (lf 15436071014) (lf 1564831) (lf 1564831)) (node (lf 14161633475) (lf 1103500669518282826) (lf 14161633475) (lf 14161633475)) (lf 16040911015) (lf 3457381))) (node (node (node (lf 1122439) (lf 900819990092513334) (lf 1122439) (lf 1122439)) (node (lf 90068884478223274941366282) (lf 8486403099391829803072) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14027415693) (lf 118757322850326) (lf 14027415693) (lf 14027415693)) (lf 132507191877809)) (node (node (lf 9731940489) (lf 7896071238244798824472) (lf 9731940489) (lf 9731940489)) (node (lf 11879702701) (lf 9150621013826612281444) (lf 11879702701) (lf 11879702701)) (node (lf 1761367) (lf 111063962566726) (lf 1761367) (lf 1761367)) (lf 17249018097)) (node (node (lf 48930482233367) (lf 109964048269376) (lf 48930482233367) (lf 48930482233367)) (node (lf 104466222497946) (lf 16443015204) (lf 104466222497946) (lf 104466222497946)) (lf 15101272273) (lf 3440941)) (node (node (lf 1008894837821472912) (lf 8633941012189639344172) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 47834058006599) (lf 7969741112153366380552) (lf 47834058006599) (lf 47834058006599)) (lf 1974473) (lf 3457393)))) (node (node (node (node (lf 548883) (lf 3408255) (lf 548883) (lf 548883)) (node (lf 29140078338083) (lf 8855256909476329340980) (lf 29140078338083) (lf 29140078338083)) (node (lf 40136939708425) (lf 81373255860236) (lf 40136939708425) (lf 40136939708425)) (lf 15906726117)) (node (node (lf 614411) (lf 109960223506504) (lf 614411) (lf 614411)) (node (lf 97318390292621) (lf 9150548940839411433544) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040730831) (lf 93469494558756) (lf 16040730831) (lf 16040730831)) (lf 1859795)) (node (node (lf 14161191059) (lf 123155503890456) (lf 14161191059) (lf 14161191059)) (node (lf 1482931) (lf 1103492968507588616) (lf 1482931) (lf 1482931)) (lf 9076770979996205891734) (lf 3227913)) (node (node (lf 7969714099905612644488) (lf 15034138710) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1581121) (lf 1103486374122078256) (lf 1581121) (lf 1581121)) (lf 15772475619) (lf 3522881))) (node (node (node (lf 1597603) (lf 12080701492) (lf 1597603) (lf 1597603)) (node (lf 8412526040113556504708) (lf 9150666023434607001652) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14027399367) (lf 87970862596116) (lf 14027399367) (lf 14027399367)) (lf 69826572574799)) (node (node (lf 647215) (lf 94568200896536) (lf 647215) (lf 647215)) (node (lf 1433647) (lf 1053965472469172310) (lf 1433647) (lf 1433647)) (node (lf 16174948559) (lf 114360350015526) (lf 16174948559) (lf 16174948559)) (lf 7986798647)) (node (node (lf 98966046916740) (lf 126455380754476) (lf 98966046916740) (lf 98966046916740)) (node (lf 1098977826827436180) (lf 1103478675661520916) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 136903762043033) (lf 3162391)) (node (node (lf 2080595991) (lf 15705309290) (lf 2080595991) (lf 2080595991)) (node (lf 1153027620096835744) (lf 1103492972131467326) (lf 1153027620096835744) (lf 1153027620096835744)) (lf 1892455) (lf 3293521))) (node (node (node (lf 13221568645) (lf 15435874311) (lf 13221568645) (lf 13221568645)) (node (lf 11208532105) (lf 9150548930943806783542) (lf 11208532105) (lf 11208532105)) (node (lf 1486230763019452426) (lf 7969930269934786052116) (lf 1486230763019452426) (lf 1486230763019452426)) (lf 1080995317913600174)) (node (node (lf 7600842271574581133446) (lf 8486276976612030644248) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12819226795) (lf 131956429504624) (lf 12819226795) (lf 12819226795)) (node (lf 14430134467) (lf 7969930285327948841008) (lf 14430134467) (lf 14430134467)) (lf 1153058410315284696)) (node (node (lf 118209782145171) (lf 12080627764) (lf 118209782145171) (lf 118209782145171)) (node (lf 1107989974220062870) (lf 1103489671180615706) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 15101288655) (lf 3309861)) (node (node (lf 10625612834976808763408) (lf 136355548954736) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 4899512387) (lf 76974940848136) (lf 4899512387) (lf 4899512387)) (lf 135805726941383) (lf 3408231))) (node (node (node (lf 1122313) (lf 1035927978913873974) (lf 1122313) (lf 1122313)) (node (lf 15772000427) (lf 8486466149786613104704) (lf 15772000427) (lf 15772000427)) (node (lf 15906414733) (lf 8781541974282720559126) (lf 15906414733) (lf 15906414733)) (lf 17248952497)) (node (node (lf 10805715081) (lf 7896107267041817853976) (lf 10805715081) (lf 10805715081)) (node (lf 12953460909) (lf 9150639029324633423974) (lf 12953460909) (lf 12953460909)) (node (lf 12618104419557713788998) (lf 114362765934666) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 17248952513)) (node (node (lf 48929945329673) (lf 125357211287616) (lf 48929945329673) (lf 48929945329673)) (node (lf 1548469) (lf 1103492970386636836) (lf 1548469) (lf 1548469)) (lf 15101206689) (lf 3211569)) (node (node (lf 1008911880453030032) (lf 8486403088396713525292) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 98530627489893313900199942) (lf 104462731952136) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 61030076604459) (lf 3424627)))) (node (node (node (node (lf 1138821) (lf 3539327) (lf 1138821) (lf 1138821)) (node (lf 10773348927599370608674) (lf 8486367063997741006900) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 48933703852101) (lf 91268860657676) (lf 48933703852101) (lf 48933703852101)) (lf 1974509)) (node (node (lf 1663115) (lf 14630838398) (lf 1663115) (lf 1663115)) (node (lf 130303739125901) (lf 1117015866312949832) (lf 130303739125901) (lf 130303739125901)) (node (lf 1695943) (lf 118758262374436) (lf 1695943) (lf 1695943)) (lf 2040053)) (node (node (lf 12013756563) (lf 9150620972045170425880) (lf 12013756563) (lf 12013756563)) (node (lf 12282388643) (lf 1103464381473275916) (lf 12282388643) (lf 12282388643)) (lf 5973401625) (lf 3178765)) (node (node (lf 972865490711117960) (lf 131955757547606) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1441187619047604256) (lf 1103496269726875696) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 15772442787) (lf 3227975))) (node (node (node (lf 1409359877) (lf 12214919222) (lf 1409359877) (lf 1409359877)) (node (lf 56628540203047) (lf 8412580088802280210486) (lf 56628540203047) (lf 56628540203047)) (node (lf 13490512009) (lf 7674584206371291693076) (lf 13490512009) (lf 13490512009)) (lf 69826438324303)) (node (node (lf 1302673) (lf 109961363914776) (lf 1302673) (lf 1302673)) (node (lf 7449485359) (lf 8855464093750886432854) (lf 7449485359) (lf 7449485359)) (node (lf 16174948553) (lf 7969930279830390702118) (lf 16174948553) (lf 16174948553)) (lf 16712130743)) (node (node (lf 47830836387863) (lf 11543756844) (lf 47830836387863) (lf 47830836387863)) (node (lf 30239992635415) (lf 1103490770289606676) (lf 30239992635415) (lf 30239992635415)) (lf 1117015867454570696) (lf 3326231)) (node (node (lf 10805829783) (lf 126459138850916) (lf 10805829783) (lf 10805829783)) (node (lf 5033746499) (lf 1103496271069052996) (lf 5033746499) (lf 5033746499)) (lf 13208400242012121219142) (lf 3359063))) (node (node (node (lf 11074183301) (lf 15704342539) (lf 11074183301) (lf 11074183301)) (node (lf 1368201) (lf 8486529194683838267446) (lf 1368201) (lf 1368201)) (node (lf 15772278987) (lf 87970996813846) (lf 15772278987) (lf 15772278987)) (lf 62129856716849)) (node (node (lf 3288473613) (lf 7896017195049270280216) (lf 3288473613) (lf 3288473613)) (node (lf 16040583343) (lf 125358956331108) (lf 16040583343) (lf 16040583343)) (node (lf 981902380672499858) (lf 111063425695806) (lf 981902380672499858) (lf 981902380672499858)) (lf 2007277)) (node (node (lf 7896026202252887867526) (lf 14631223350) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12685041835) (lf 16442982432) (lf 12685041835) (lf 12685041835)) (lf 14698602703) (lf 3260711)) (node (node (lf 106113677910169) (lf 9150395803058917769260) (lf 106113677910169) (lf 106113677910169)) (node (lf 15369543875) (lf 7969669054559328321544) (lf 15369543875) (lf 15369543875)) (lf 1974503) (lf 3441003))) (node (node (node (lf 9740205143286557491204) (lf 900825483422728199) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 8633859947400709554314) (lf 8486529200181396406336) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 129755929673868) (lf 111061009776666) (lf 129755929673868) (lf 129755929673868)) (lf 974899)) (node (node (lf 14027071633) (lf 900803496814116888) (lf 14027071633) (lf 14027071633)) (node (lf 132504104607917) (lf 1117021358905032810) (lf 132504104607917) (lf 132504104607917)) (node (lf 14564384979) (lf 130855843250256) (lf 14564384979) (lf 14564384979)) (lf 3187075)) (node (node (lf 10330573015638421438472) (lf 136352327729216) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 12685058221) (lf 1103478676869480486) (lf 12685058221) (lf 12685058221)) (lf 1153045214162190496) (lf 3375413)) (node (node (lf 6644080675) (lf 9150548925446248644652) (lf 6644080675) (lf 6644080675)) (node (lf 118211393167559) (lf 114358336749576) (lf 118211393167559) (lf 118211393167559)) (lf 1630361895557480490) (lf 3375481))))) (node (node (node (node (node (lf 155653) (lf 3506553) (lf 155653) (lf 155653)) (node (lf 15235063971) (lf 1035922480751755308) (lf 15235063971) (lf 15235063971)) (node (lf 8486430125394151096454) (lf 7969876220142187741192) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 129207851638955)) (node (node (lf 110511187435657) (lf 1035933474257108999) (lf 110511187435657) (lf 110511187435657)) (node (lf 26941055082509) (lf 1035933475868033088) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449747535) (lf 107762877497376) (lf 7449747535) (lf 7449747535)) (lf 2023669)) (node (node (lf 1812111379) (lf 8855401009271242670104) (lf 1812111379) (lf 1812111379)) (node (lf 8855301943827497320592) (lf 1103473177297993736) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 119311441649815) (lf 8781560015069509140550) (lf 119311441649815) (lf 119311441649815)) (lf 3350935)) (node (node (lf 119307817394327) (lf 125357748158536) (lf 119307817394327) (lf 119307817394327)) (node (lf 12953575607) (lf 1103492970520854566) (lf 12953575607) (lf 12953575607)) (lf 6913024035) (lf 3522869))) (node (node (node (lf 1335431) (lf 900803497418096664) (lf 1335431) (lf 1335431)) (node (lf 12148121765) (lf 900818889976905780) (lf 12148121765) (lf 12148121765)) (node (lf 12101460469257547055112) (lf 118756651761676) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 1957999)) (node (node (lf 9731940485) (lf 1035953267681312868) (lf 9731940485) (lf 9731940485)) (node (lf 130303739076749) (lf 8855491107652069310536) (lf 130303739076749) (lf 130303739076749)) (node (lf 62127843385361) (lf 7969930278730879074340) (lf 62127843385361) (lf 62127843385361)) (lf 8121147495)) (node (node (lf 3556974613) (lf 100067101294636) (lf 3556974613) (lf 3556974613)) (node (lf 169328347856932) (lf 1103490769752735756) (lf 169328347856932) (lf 169328347856932)) (lf 5973286937) (lf 3326221)) (node (node (lf 14698143899) (lf 15436824678) (lf 14698143899) (lf 14698143899)) (node (lf 106115557105825) (lf 16443293766) (lf 106115557105825) (lf 106115557105825)) (lf 1603336999258325028) (lf 3490121))) (node (node (node (lf 4630618117) (lf 13422878792) (lf 4630618117) (lf 4630618117)) (node (lf 12282290339) (lf 8633977046484216512566) (lf 12282290339) (lf 12282290339)) (node (lf 13490495625) (lf 108861583835156) (lf 13490495625) (lf 13490495625)) (lf 132507192090831)) (node (node (lf 1695883) (lf 126454038577176) (lf 1695883) (lf 1695883)) (node (lf 7449468967) (lf 8855491115348650704982) (lf 7449468967) (lf 7449468967)) (node (lf 132506252353737) (lf 107763951239216) (lf 132506252353737) (lf 132506252353737)) (lf 2039929)) (node (node (lf 84023517546408279848181766) (lf 14631206964) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 105015642841239) (lf 1103472078725873686) (lf 105015642841239) (lf 105015642841239)) (lf 1117015867454455960) (lf 3178785)) (node (node (lf 1302683) (lf 128658296356966) (lf 1302683) (lf 1302683)) (node (lf 13624729795) (lf 1103500669249847366) (lf 13624729795) (lf 13624729795)) (lf 15504007367) (lf 3375461))) (node (node (node (lf 188423) (lf 1026915279751708683) (lf 188423) (lf 188423)) (node (lf 96768164659336) (lf 1053942376819408950) (lf 96768164659336) (lf 96768164659336)) (node (lf 129207314768067) (lf 108861718052886) (lf 129207314768067) (lf 129207314768067)) (lf 16175194321)) (node (node (lf 3288604689) (lf 8855256894083166552088) (lf 3288604689) (lf 3288604689)) (node (lf 11215908654132681342992) (lf 126458870612070) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5973254165) (lf 114362363281476) (lf 5973254165) (lf 5973254165)) (lf 1720444884563640382)) (node (node (lf 13745439023113) (lf 131953610063926) (lf 13745439023113) (lf 13745439023113)) (node (lf 12013887643) (lf 1103512761327796256) (lf 12013887643) (lf 12013887643)) (lf 123159933730974) (lf 3244331)) (node (node (lf 123708011454617) (lf 8855256905078282829868) (lf 123708011454617) (lf 123708011454617)) (node (lf 1630279) (lf 7674584199774221926408) (lf 1630279) (lf 1630279)) (lf 2040037) (lf 3375473)))) (node (node (node (node (lf 286731) (lf 3416479) (lf 286731) (lf 286731)) (node (lf 15235113123) (lf 7379517383576880857140) (lf 15235113123) (lf 15235113123)) (node (lf 1646665) (lf 7969930263337716285448) (lf 1646665) (lf 1646665)) (lf 1062978719843958954)) (node (node (lf 106507) (lf 1053952273028038728) (lf 106507) (lf 106507)) (node (lf 1351104630041640972) (lf 8412679177889687191624) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14027448523) (lf 130852622024736) (lf 14027448523) (lf 14027448523)) (lf 2023651)) (node (node (lf 10134659219) (lf 1026943870544150552) (lf 10134659219) (lf 10134659219)) (node (lf 3557187603) (lf 1103486371437723656) (lf 3557187603) (lf 3557187603)) (node (lf 16577650887) (lf 8781623070961850581072) (lf 16577650887) (lf 16577650887)) (lf 3383707)) (node (node (lf 119307280490633) (lf 136352864600136) (lf 119307280490633) (lf 119307280490633)) (node (lf 12819292335) (lf 1103496269324222506) (lf 12819292335) (lf 12819292335)) (lf 15772459235) (lf 3408193))) (node (node (node (lf 1597579) (lf 1116976279532273688) (lf 1597579) (lf 1597579)) (node (lf 15369412773) (lf 8855464075059188760628) (lf 15369412773) (lf 15369412773)) (node (lf 13490512069) (lf 7674521155976508391444) (lf 13490512069) (lf 13490512069)) (lf 62129856929839)) (node (node (lf 253969) (lf 125353386295396) (lf 253969) (lf 253969)) (node (lf 8707709976289488486540) (lf 1117002667207360584) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12396716465226540187664) (lf 107763280150566) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 8523800663)) (node (node (lf 83572884127876) (lf 14631141420) (lf 83572884127876) (lf 83572884127876)) (node (lf 99517816152213) (lf 1103469879568367636) (lf 99517816152213) (lf 99517816152213)) (lf 136904298930391) (lf 3260687)) (node (node (lf 2214846491) (lf 1785982) (lf 2214846491) (lf 2214846491)) (node (lf 1153027620231151776) (lf 16443621486) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 15906676933) (lf 3178833))) (node (node (node (lf 9463472261) (lf 1835147) (lf 9463472261) (lf 9463472261)) (node (lf 127005875298467) (lf 8412679167994082541622) (lf 127005875298467) (lf 127005875298467)) (node (lf 14564270217) (lf 7674728321559367811092) (lf 14564270217) (lf 14564270217)) (lf 1080995317913796814)) (node (node (lf 1433759) (lf 10201579544) (lf 1433759) (lf 1433759)) (node (lf 12819243183) (lf 1080981566769725526) (lf 12819243183) (lf 12819243183)) (node (lf 712787) (lf 130853695766576) (lf 712787) (lf 712787)) (lf 25233924184)) (node (node (lf 100615985504407) (lf 128654940913716) (lf 100615985504407) (lf 100615985504407)) (node (lf 1107989974220161190) (lf 1103490770423824406) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 120410684874907) (lf 3326241)) (node (node (lf 1318945) (lf 131957099724906) (lf 1318945) (lf 1318945)) (node (lf 15235375299) (lf 1103512764146368586) (lf 15235375299) (lf 15235375299)) (lf 16577781959) (lf 3506533))) (node (node (node (lf 1237127) (lf 963870384875814966) (lf 1237127) (lf 1237127)) (node (lf 11745468587) (lf 8633977051981774651456) (lf 11745468587) (lf 11745468587)) (node (lf 13624713357) (lf 130851950936086) (lf 13624713357) (lf 13624713357)) (lf 16175177937)) (node (node (lf 10805715085) (lf 8412580072309605793816) (lf 10805715085) (lf 10805715085)) (node (lf 132503030849709) (lf 1053967665586847844) (lf 132503030849709) (lf 132503030849709)) (node (lf 48934106587159) (lf 114362497499206) (lf 48934106587159) (lf 48934106587159)) (lf 17249018081)) (node (node (lf 48929945346057) (lf 117660629778496) (lf 48929945346057) (lf 48929945346057)) (node (lf 103366039781530) (lf 1103486373316771876) (lf 103366039781530) (lf 103366039781530)) (lf 17248821465) (lf 3457325)) (node (node (lf 1008911880453079192) (lf 8855301941074556616748) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 56630151028807) (lf 93467615510536) (lf 56630151028807) (lf 56630151028807)) (lf 2040009) (lf 3482023)))) (node (node (node (node (lf 548899) (lf 3441023) (lf 548899) (lf 548899)) (node (lf 29140078338053) (lf 819754096684089396) (lf 29140078338053) (lf 29140078338053)) (node (lf 48933703852103) (lf 82472767504396) (lf 48933703852103) (lf 48933703852103)) (lf 1941739)) (node (node (lf 1155211) (lf 109959619084299) (lf 1155211) (lf 1155211)) (node (lf 103915460059301) (lf 963880279876485192) (lf 103915460059301) (lf 103915460059301)) (node (lf 13893198023) (lf 96768029491236) (lf 13893198023) (lf 13893198023)) (lf 1859763)) (node (node (lf 10403111059) (lf 8486529178191163850776) (lf 10403111059) (lf 10403111059)) (node (lf 12148170915) (lf 1103496267042521096) (lf 12148170915) (lf 12148170915)) (lf 1777753) (lf 3260681)) (node (node (lf 972865490711134356) (lf 125358687682646) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 35738356162593) (lf 1103489672657010736) (lf 35738356162593) (lf 35738356162593)) (lf 15504007363) (lf 3547567))) (node (node (node (lf 7158066364012550996100) (lf 12080021515) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1368103) (lf 1080962875072053300) (lf 1368103) (lf 1368103)) (node (lf 114912455614601) (lf 7674566191972782178324) (lf 114912455614601) (lf 114912455614601)) (lf 69826438324327)) (node (node (lf 81605370723245044590002182) (lf 98966247473176) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3288719403) (lf 1080987070233444438) (lf 3288719403) (lf 3288719403)) (node (lf 123709085573321) (lf 118758396592166) (lf 123709085573321) (lf 123709085573321)) (lf 7986667575)) (node (node (lf 98966248267908) (lf 128654404042796) (lf 98966248267908) (lf 98966248267908)) (node (lf 9002857884217955877012) (lf 16442884116) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 136904298930377) (lf 3211543)) (node (node (lf 4228112411) (lf 16107962480) (lf 4228112411) (lf 4228112411)) (node (lf 1597507) (lf 1103496270666399806) (lf 1597507) (lf 1597507)) (lf 61029808365639) (lf 3342673))) (node (node (node (lf 10000375941) (lf 15436144742) (lf 10000375941) (lf 10000375941)) (node (lf 1368229) (lf 963870384271835190) (lf 1368229) (lf 1368229)) (node (lf 12175328513094792527882) (lf 8781623037976501747732) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 1080995317645164718)) (node (node (lf 1187857) (lf 8855211858086892765208) (lf 1187857) (lf 1187857)) (node (lf 16040452267) (lf 15034171518) (lf 16040452267) (lf 16040452267)) (node (lf 14430134419) (lf 8781623053369664536624) (lf 14430134419) (lf 14430134419)) (lf 2105589)) (node (node (lf 118209782210711) (lf 105565330604086) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076653868811560468630) (lf 1103472079396962336) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15101288607) (lf 3162407)) (node (node (lf 1297054836638023696) (lf 16107159664) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 6778560579) (lf 81372987424776) (lf 6778560579) (lf 6778560579)) (lf 9076870067985174806694) (lf 3424615))) (node (node (node (lf 9739988966106397196292) (lf 1080963973643681803) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11745452195) (lf 8855401031261475225664) (lf 11745452195) (lf 11745452195)) (node (lf 129756332376260) (lf 7969930271034297679894) (lf 129756332376260) (lf 129756332376260)) (lf 16174948529)) (node (node (lf 11879456905) (lf 1008916277894905880) (lf 11879456905) (lf 11879456905)) (node (lf 11879686289) (lf 9150666050922397696102) (lf 11879686289) (lf 11879686289)) (node (lf 12618104419557713788950) (lf 118760812511306) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 17248821441)) (node (node (lf 48930482233353) (lf 126456722931776) (lf 48930482233353) (lf 48930482233353)) (node (lf 1548461) (lf 1103496268921569316) (lf 1548461) (lf 1548461)) (lf 17248821409) (lf 3244337)) (node (node (lf 1335331) (lf 8633977040986658373676) (lf 1335331) (lf 1335331)) (node (lf 98531217785703672605851654) (lf 107761266884616) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1630363545429098570) (lf 3506547)))) (node (node (node (node (lf 1204357) (lf 83571943604235) (lf 1204357) (lf 1204357)) (node (lf 10773348923200854310916) (lf 9150449850652492824628) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 44535120437257) (lf 93467883945996) (lf 44535120437257) (lf 44535120437257)) (lf 16175177901)) (node (node (lf 1155085) (lf 14630871166) (lf 1155085) (lf 1155085)) (node (lf 97318390243469) (lf 123158725115976) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040714439) (lf 130852890460196) (lf 16040714439) (lf 16040714439)) (lf 2007269)) (node (node (lf 14161240211) (lf 1035911485635477528) (lf 14161240211) (lf 14161240211)) (node (lf 12282388627) (lf 1103472078054785036) (lf 12282388627) (lf 12282388627)) (lf 66526426882121) (lf 3195149)) (node (node (lf 1270031589404983306) (lf 136353804124246) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 175926222913568) (lf 1103500667773452336) (lf 175926222913568) (lf 175926222913568)) (lf 8634112179769926238370) (lf 3260743))) (node (node (node (lf 2483101701) (lf 12214255627) (lf 2483101701) (lf 2483101701)) (node (lf 10846928735012479320070) (lf 8486367065097252634678) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14027399365) (lf 91269397528596) (lf 14027399365) (lf 14027399365)) (lf 69826438324271)) (node (node (lf 1433745) (lf 117657945423896) (lf 1433745) (lf 1433745)) (node (lf 3154468903) (lf 8634112172065223917654) (lf 3154468903) (lf 3154468903)) (node (lf 14027399313) (lf 96768432144426) (lf 14027399313) (lf 14027399313)) (lf 16577781975)) (node (node (lf 47832447000599) (lf 100067638165556) (lf 47832447000599) (lf 47832447000599)) (node (lf 34638307581975) (lf 1103492969312894996) (lf 34638307581975) (lf 34638307581975)) (lf 1008925627905540248) (lf 3490073)) (node (node (lf 12819112095) (lf 128658162139236) (lf 12819112095) (lf 12819112095)) (node (lf 13356277955) (lf 1103500669115629636) (lf 13356277955) (lf 13356277955)) (lf 13208400242012121219110) (lf 3424599))) (node (node (node (lf 13221666949) (lf 16107044875) (lf 13221666949) (lf 13221666949)) (node (lf 11879620745) (lf 1026920779055136822) (lf 11879620745) (lf 11879620745)) (node (lf 14698504387) (lf 91269531746326) (lf 14698504387) (lf 14698504387)) (lf 202317723713616)) (node (node (lf 5435957261) (lf 8486313005409049673752) (lf 5435957261) (lf 5435957261)) (node (lf 1450033) (lf 126458467958886) (lf 1450033) (lf 1450033)) (node (lf 680005) (lf 114361960628286) (lf 680005) (lf 680005)) (lf 2007229)) (node (node (lf 7896026205551489900678) (lf 15033876534) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12684976283) (lf 1103489671583268896) (lf 12684976283) (lf 12684976283)) (lf 14698602655) (lf 3309863)) (node (node (lf 123705863954585) (lf 7379517379178834346028) (lf 123705863954585) (lf 123705863954585)) (node (lf 15369576645) (lf 84671522357256) (lf 15369576645) (lf 15369576645)) (lf 2040039) (lf 3457387))) (node (node (node (lf 9740205143287027277830) (lf 900825483422728203) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1417261) (lf 8634103152771341254720) (lf 1417261) (lf 1417261)) (node (lf 129756332327052) (lf 114359544709146) (lf 129756332327052) (lf 129756332327052)) (lf 811091)) (node (node (lf 14027202705) (lf 1008923974476415000) (lf 14027202705) (lf 14027202705)) (node (lf 132503030833297) (lf 1117024657439916144) (lf 132503030833297) (lf 132503030833297)) (node (lf 119311441748119) (lf 130856380121176) (lf 119311441748119) (lf 119311441748119)) (lf 3195139)) (node (node (lf 88520954929301) (lf 12885934144) (lf 88520954929301) (lf 88520954929301)) (node (lf 1564735) (lf 16443031590) (lf 1564735) (lf 1564735)) (lf 1859683) (lf 3391797)) (node (node (lf 2886000675) (lf 963864886713696300) (lf 2886000675) (lf 2886000675)) (node (lf 127008023060679) (lf 118756383326216) (lf 127008023060679) (lf 127008023060679)) (lf 131407546245291) (lf 3408249))))) (node (node (node (node (node (lf 286725) (lf 3539321) (lf 286725) (lf 286725)) (node (lf 11476983971) (lf 1053936879261270060) (lf 11476983971) (lf 11476983971)) (node (lf 8486466154191170060422) (lf 7674737322161552801800) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1071986469458690250)) (node (node (lf 13490135177) (lf 123158725189704) (lf 13490135177) (lf 13490135177)) (node (lf 11068262641749675245580) (lf 1053947874377547840) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 5302214727) (lf 108862389141536) (lf 5302214727) (lf 5302214727)) (lf 2007267)) (node (node (lf 3422724115) (lf 9150548914451132366872) (lf 3422724115) (lf 3422724115)) (node (lf 1466419) (lf 1103475376321282056) (lf 1466419) (lf 1466419)) (node (lf 135804250415255) (lf 7969930297422576746566) (lf 135804250415255) (lf 135804250415255)) (lf 3449251)) (node (node (lf 119307280507017) (lf 126457259802696) (lf 119307280507017) (lf 119307280507017)) (node (lf 12953575599) (lf 1103500667102363686) (lf 12953575599) (lf 12953575599)) (lf 7181459523) (lf 3359031))) (node (node (node (lf 1597575) (lf 963853892201398296) (lf 1597575) (lf 1597575)) (node (lf 11611185285) (lf 8412679166894570913844) (lf 11611185285) (lf 11611185285)) (node (lf 12101460473106039095304) (lf 130851279847436) (lf 12101460473106039095304) (lf 12101460473106039095304)) (lf 62129856929895)) (node (node (lf 11611021453) (lf 1053967664244621323) (lf 11611021453) (lf 11611021453)) (node (lf 6936768500368374268044) (lf 9150639012831959007304) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1513254010252492816) (lf 93469628776486) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 8121147479)) (node (node (lf 99516071190675) (lf 105564659515436) (lf 99516071190675) (lf 99516071190675)) (node (lf 169328347856916) (lf 1103492968776024076) (lf 169328347856916) (lf 169328347856916)) (lf 8120901657) (lf 3162383)) (node (node (lf 14698111123) (lf 15705260138) (lf 14698111123) (lf 14698111123)) (node (lf 141300197630113) (lf 16443326538) (lf 141300197630113) (lf 141300197630113)) (lf 195719848296484) (lf 3162443))) (node (node (node (lf 2483200005) (lf 1785867) (lf 2483200005) (lf 2483200005)) (node (lf 15503515811) (lf 8855337975369133785142) (lf 15503515811) (lf 15503515811)) (node (lf 14564335817) (lf 114359142055956) (lf 14564335817) (lf 14564335817)) (lf 132507192090799)) (node (node (lf 1302663) (lf 128653061865496) (lf 1302663) (lf 1302663)) (node (lf 7449600047) (lf 9150639020528540401750) (lf 7449600047) (lf 7449600047)) (node (lf 123709085524113) (lf 108863462883376) (lf 123709085524113) (lf 123709085524113)) (lf 206716307161176)) (node (node (lf 84023517546408279781031942) (lf 15033860148) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 100617327796375) (lf 1103478675795738646) (lf 100617327796375) (lf 100617327796375)) (lf 14698569931) (lf 3211553)) (node (node (lf 12819095703) (lf 131956831289446) (lf 12819095703) (lf 12819095703)) (node (lf 14161600707) (lf 1103512763877933126) (lf 14161600707) (lf 14161600707)) (lf 16577847527) (lf 3391845))) (node (node (node (lf 319495) (lf 1053936877918584843) (lf 319495) (lf 319495)) (node (lf 1400875) (lf 1080963974583681078) (lf 1400875) (lf 1400875)) (node (lf 8634058124478159274122) (lf 111060741341206) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16175194289)) (node (node (lf 5436088337) (lf 819738703521300504) (lf 5436088337) (lf 5436088337)) (node (lf 11216124826914795126800) (lf 131956428750960) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 565269) (lf 118760409858116) (lf 565269) (lf 565269)) (lf 210015244697662)) (node (node (lf 48929945346069) (lf 136351656640566) (lf 48929945346069) (lf 48929945346069)) (node (lf 104466222563498) (lf 1103473179177041956) (lf 104466222563498) (lf 104466222563498)) (lf 123159665295518) (lf 3309867)) (node (node (lf 123708011454609) (lf 819749698637578284) (lf 123708011454609) (lf 123708011454609)) (node (lf 47833655337027) (lf 7969732104954111623176) (lf 47833655337027) (lf 47833655337027)) (lf 1876169) (lf 3408241)))) (node (node (node (node (lf 548875) (lf 3359103) (lf 548875) (lf 548875)) (node (lf 8338730055520019054755) (lf 7896026217641687826484) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535120453701) (lf 8781587002582412951560) (lf 44535120453701) (lf 44535120453701)) (lf 1071985919098699946)) (node (node (lf 221195) (lf 1080973870792310856) (lf 221195) (lf 221195)) (node (lf 1351106279510409228) (lf 8634040106774604464200) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14027448519) (lf 7969876233336327274528) (lf 14027448519) (lf 14027448519)) (lf 2023635)) (node (node (lf 10403094675) (lf 1035951069798907928) (lf 10403094675) (lf 10403094675)) (node (lf 3691405347) (lf 1103489669972656136) (lf 3691405347) (lf 3691405347)) (lf 14430036119) (lf 3178761)) (node (node (lf 119307817394313) (lf 13422805064) (lf 119307817394313) (lf 119307817394313)) (node (lf 12819292319) (lf 1103500667370799146) (lf 12819292319) (lf 12819292319)) (lf 15369789635) (lf 3440961))) (node (node (node (lf 1335443) (lf 11543085067) (lf 1335443) (lf 1335443)) (node (lf 125906229502117) (lf 8855473082258443518004) (lf 125906229502117) (lf 125906229502117)) (node (lf 110514274869385) (lf 7969669061156398088212) (lf 110514274869385) (lf 110514274869385)) (lf 69826572574823)) (node (node (lf 385055) (lf 125352782102539) (lf 385055) (lf 385055)) (node (lf 8707709974640019669132) (lf 119861129756758) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027448521) (lf 108862791794726) (lf 14027448521) (lf 14027448521)) (lf 8523800631)) (node (node (lf 98966248267922) (lf 15033794604) (lf 98966248267922) (lf 98966248267922)) (node (lf 1098981675319574692) (lf 1103472078591655956) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 123709622509721) (lf 3293455)) (node (node (lf 2214846487) (lf 15302656100) (lf 2214846487) (lf 2214846487)) (node (lf 9445602264933595480224) (lf 1103489673596534846) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 15369543845) (lf 3211601))) (node (node (node (lf 10000343173) (lf 15301927012) (lf 10000343173) (lf 10000343173)) (node (lf 8486322024707295297670) (lf 8486466144289054965814) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7969930299079227113608) (lf 7969876226739257507860) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 1080995317913796782)) (node (node (lf 1695903) (lf 7379472332187444281368) (lf 1695903) (lf 1695903)) (node (lf 16040468655) (lf 1117010363788755030) (lf 16040468655) (lf 16040468655)) (node (lf 5839151123) (lf 7969876242132420296752) (lf 5839151123) (lf 5839151123)) (lf 16712130777)) (node (node (lf 118208171548823) (lf 131953475846196) (lf 118208171548823) (lf 118208171548823)) (node (lf 1107989974220161174) (lf 1103496267982045206) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 120410617757850) (lf 3178789)) (node (node (lf 35736342749209) (lf 136355146301546) (lf 35736342749209) (lf 35736342749209)) (node (lf 8338874188302428700867) (lf 1103500669920936016) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 15503777959) (lf 3539301))) (node (node (node (lf 1368199) (lf 123157517230134) (lf 1368199) (lf 1368199)) (node (lf 11611234467) (lf 900825487046672448) (lf 11611234467) (lf 11611234467)) (node (lf 15906513093) (lf 7969876227838769135638) (lf 15906513093) (lf 15906513093)) (lf 16175177905)) (node (node (lf 11879456909) (lf 8486367048604578218008) (lf 11879456909) (lf 11879456909)) (node (lf 12953460911) (lf 9150666049822886068324) (lf 12953460911) (lf 12953460911)) (node (lf 48934106488855) (lf 118760544075846) (lf 48934106488855) (lf 48934106488855)) (lf 17249018049)) (node (node (lf 18143619751945) (lf 14631305280) (lf 18143619751945) (lf 18143619751945)) (node (lf 104465551409306) (lf 1103489671851704356) (lf 104465551409306) (lf 104465551409306)) (lf 15101272225) (lf 3522861)) (node (node (lf 1008911880453079184) (lf 864785694911365164) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 56630687899719) (lf 96766150443016) (lf 56630687899719) (lf 56630687899719)) (lf 1117024664420122824) (lf 3359091)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473791) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 55528894341157) (lf 7379562419573154644020) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535120453641) (lf 87970325725196) (lf 44535120453641) (lf 44535120453641)) (lf 15906726061)) (node (node (lf 1269899) (lf 117656804900950) (lf 1269899) (lf 1269899)) (node (lf 95119232770189) (lf 119860190232648) (lf 95119232770189) (lf 95119232770189)) (node (lf 1695947) (lf 108862657576996) (lf 1695947) (lf 1695947)) (lf 1728691)) (node (node (lf 12013723795) (lf 8855464059666025971736) (lf 12013723795) (lf 12013723795)) (node (lf 12148170899) (lf 1103500665089097736) (lf 12148170899) (lf 12148170899)) (lf 5973401673) (lf 3293449)) (node (node (lf 972861642219094152) (lf 126458199326806) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 175926223028272) (lf 1103490772168654896) (lf 175926223028272) (lf 175926223028272)) (lf 15504007331) (lf 3162439))) (node (node (node (lf 1089541) (lf 12080734260) (lf 1089541) (lf 1089541)) (node (lf 30239724199971) (lf 7379562420672666271798) (lf 30239724199971) (lf 30239724199971)) (node (lf 14564270279) (lf 7969714097152671875092) (lf 14564270279) (lf 14564270279)) (lf 61030076833871)) (node (node (lf 1187979) (lf 100065759117336) (lf 1187979) (lf 1187979)) (node (lf 3288719399) (lf 1117015867252473942) (lf 3288719399) (lf 3288719399)) (node (lf 132506252353743) (lf 130853024677926) (lf 132506252353743) (lf 132506252353743)) (lf 16712130791)) (node (node (lf 1237015) (lf 131952938975276) (lf 1237015) (lf 1237015)) (node (lf 1098981675319459988) (lf 1103486372243030036) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 123709622395033) (lf 3227927)) (node (node (lf 4228112407) (lf 16644833400) (lf 4228112407) (lf 4228112407)) (node (lf 4765294659) (lf 1103490773510832196) (lf 4765294659) (lf 4765294659)) (lf 61029808365607) (lf 3391829))) (node (node (node (lf 11074117765) (lf 15435874315) (lf 11074117765) (lf 11074117765)) (node (lf 11879637129) (lf 119858982273078) (lf 11879637129) (lf 11879637129)) (node (lf 1486246156182241290) (lf 6125012669280108625942) (lf 1486246156182241290) (lf 1486246156182241290)) (lf 1076488969238724782)) (node (node (lf 1140957193) (lf 9150359763266782461976) (lf 1140957193) (lf 1140957193)) (node (lf 12819226791) (lf 1035953273251348580) (lf 12819226791) (lf 12819226791)) (node (lf 14698569923) (lf 107764890763326) (lf 14698569923) (lf 14698569923)) (lf 2105581)) (node (node (lf 6715326495144419672198) (lf 109963377180726) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12819341483) (lf 1103473178908606496) (lf 12819341483) (lf 12819341483)) (lf 15101255887) (lf 3211559)) (node (node (lf 1297071879269629968) (lf 16644030584) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 6778593349) (lf 5903633718300100444168) (lf 6778593349) (lf 6778593349)) (lf 15504023753) (lf 3457383))) (node (node (node (lf 79791760533807327459983364) (lf 100064618856502) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 15772016811) (lf 9150548936441364922432) (lf 15772016811) (lf 15772016811)) (node (lf 114362766885004) (lf 6125039693076896153626) (lf 114362766885004) (lf 114362766885004)) (lf 9445818464107209818288)) (node (node (lf 14026940553) (lf 8633977029991542095896) (lf 14026940553) (lf 14026940553)) (node (lf 16174686381) (lf 1117019159881777254) (lf 16174686381) (lf 16174686381)) (node (lf 103367511405016791359471638) (lf 130855440597066) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 1157561459784024256)) (node (node (lf 10330573015638421454868) (lf 128655746220096) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 12953559221) (lf 1103500666968145956) (lf 12953559221) (lf 12953559221)) (lf 123709622460577) (lf 3260721)) (node (node (lf 2617548835) (lf 900814491930394668) (lf 2617548835) (lf 2617548835)) (node (lf 98531217821735768159698950) (lf 108860778528776) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1630363545429098538) (lf 3539315)))) (node (node (node (node (lf 1335429) (lf 10201653272) (lf 1335429) (lf 1335429)) (node (lf 11611185315) (lf 864790092957876276) (lf 11611185315) (lf 11611185315)) (node (lf 48933166948361) (lf 96766418878476) (lf 48933166948361) (lf 48933166948361)) (lf 1941733)) (node (node (lf 9887652990688889487364) (lf 126458870685798) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 103915728511117) (lf 8634112164368642523208) (lf 103915728511117) (lf 103915728511117)) (node (lf 1958095) (lf 7674737337554715590692) (lf 1958095) (lf 1958095)) (lf 2007221)) (node (node (lf 7748434236364146507923) (lf 9150666008041444212760) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1466531) (lf 1103473177566429196) (lf 1466531) (lf 1466531)) (lf 48934106505241) (lf 3244301)) (node (node (lf 1270031589404983306) (lf 14362329174) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 106115691421857) (lf 1103512762401538096) (lf 106115691421857) (lf 106115691421857)) (lf 1876069) (lf 3293511))) (node (node (node (lf 4630585349) (lf 12214951990) (lf 4630585349) (lf 4630585349)) (node (lf 10847144907794593103878) (lf 8855301946572114755638) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 114912455598217) (lf 96766955749396) (lf 114912455598217) (lf 114912455598217)) (lf 110620845065368920025317422)) (node (node (lf 1695889) (lf 14630977560) (lf 1695889) (lf 1695889)) (node (lf 4228243499) (lf 8855473100950141190230) (lf 4228243499) (lf 4228243499)) (node (lf 16175079633) (lf 107763548586026) (lf 16175079633) (lf 16175079633)) (lf 16577781943)) (node (node (lf 84022336846697872777953286) (lf 105565196386356) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11437512784544503578646) (lf 1103496267847827476) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 1117015867454570648) (lf 3162395)) (node (node (lf 1319071) (lf 131956697071716) (lf 1319071) (lf 1319071)) (node (lf 13624713411) (lf 1103512763743715396) (lf 13624713411) (lf 13624713411)) (lf 13208400238163494748198) (lf 3490135))) (node (node (node (lf 13221798021) (lf 16644104312) (lf 13221798021) (lf 13221798021)) (node (lf 1450149) (lf 8855473083357955145782) (lf 1450149) (lf 1450149)) (node (lf 15772246211) (lf 93468555034646) (lf 15772246211) (lf 15772246211)) (lf 202317723713584)) (node (node (lf 2214731785) (lf 8855247886883911794712) (lf 2214731785) (lf 2214731785)) (node (lf 62126769446959) (lf 1117018066946818148) (lf 62126769446959) (lf 62126769446959)) (node (lf 679957) (lf 118760007204926) (lf 679957) (lf 679957)) (lf 1941693)) (node (node (lf 7896026205551422750854) (lf 125356540198966) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12819259563) (lf 1103490771094913056) (lf 12819259563) (lf 12819259563)) (lf 123159933796558) (lf 3326247)) (node (node (lf 123708011454623) (lf 7896026213243641315372) (lf 123708011454623) (lf 123708011454623)) (node (lf 13490495621) (lf 87970057289736) (lf 13490495621) (lf 13490495621)) (lf 1892553) (lf 3162479))) (node (node (node (lf 9731907717) (lf 963875882433953856) (lf 9731907717) (lf 9731907717)) (node (lf 26941055131685) (lf 9150611986836148224064) (lf 26941055131685) (lf 26941055131685)) (node (lf 1695823) (lf 91270202834976) (lf 1695823) (lf 1695823)) (lf 811059)) (node (node (lf 7674638256168252833928) (lf 8412679151501408124952) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12953460881) (lf 1103458883646619656) (lf 12953460881) (lf 12953460881)) (node (lf 14564384967) (lf 7674737355146901635140) (lf 14564384967) (lf 14564384967)) (lf 3227907)) (node (node (lf 84122774184073) (lf 117661166649416) (lf 84122774184073) (lf 84122774184073)) (node (lf 35738356211759) (lf 1103486373450989606) (lf 35738356211759) (lf 35738356211759)) (lf 6913040483) (lf 3424565)) (node (node (lf 3422871587) (lf 8634103141776224976940) (lf 3422871587) (lf 3422871587)) (node (lf 127008023044291) (lf 130851011411976) (lf 127008023044291) (lf 127008023044291)) (lf 130307900334251) (lf 3424633))))) (node (node (node (node (node (lf 548869) (lf 3187075) (lf 548869) (lf 548869)) (node (lf 12013854883) (lf 9150666019036560490540) (lf 12013854883) (lf 12013854883)) (node (lf 8486466157489772093574) (lf 7969885227341442498568) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 1071986469458690218)) (node (node (lf 7379382255801213173892) (lf 1026930675263766600) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1351106279510458404) (lf 1116998269160849472) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 7449731147) (lf 114359947362336) (lf 7449731147) (lf 7449731147)) (lf 2007251)) (node (node (lf 5570207763) (lf 963853891597418520) (lf 5570207763) (lf 5570207763)) (node (lf 3691421747) (lf 1103478674856214536) (lf 3691421747) (lf 3691421747)) (node (lf 14430134471) (lf 8781587036667273412678) (lf 14430134471) (lf 14430134471)) (lf 3482023)) (node (node (lf 88520954912905) (lf 128656283091016) (lf 88520954912905) (lf 88520954912905)) (node (lf 12953575583) (lf 1103512761730449446) (lf 12953575583) (lf 12953575583)) (lf 7181459491) (lf 3424567))) (node (node (node (lf 1204363) (lf 123155503964184) (lf 1204363) (lf 1204363)) (node (lf 15369347237) (lf 8855401024664405458996) (lf 15369347237) (lf 15369347237)) (node (lf 114912455614661) (lf 8781623033578455236620) (lf 114912455614661) (lf 114912455614661)) (lf 69826572574827)) (node (node (lf 11610988677) (lf 1080989263955099748) (lf 11610988677) (lf 11610988677)) (node (lf 8707709976289488486564) (lf 1053952272424058952) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12396716465226540187664) (lf 96768163708966) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 8121147447)) (node (node (lf 99516071190661) (lf 109962706092076) (lf 99516071190661) (lf 99516071190661)) (node (lf 1387137825643986964) (lf 1103500665357533196) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 66526426767385) (lf 3211535)) (node (node (lf 981871590588432522) (lf 16107913328) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 869299194305052832) (lf 16443375696) (lf 869299194305052832) (lf 869299194305052832)) (lf 15369789637) (lf 3195211))) (node (node (node (lf 4630683653) (lf 1785995) (lf 4630683653) (lf 4630683653)) (node (lf 12282355879) (lf 9150485880549023481910) (lf 12282355879) (lf 12282355879)) (node (lf 119311039013001) (lf 118757188632596) (lf 119311039013001) (lf 119311039013001)) (lf 131407411994831)) (node (node (lf 1433735) (lf 131951596797976) (lf 1433735) (lf 1433735)) (node (lf 11879702699) (lf 1053959969005453398) (lf 11879702699) (lf 11879702699)) (node (lf 132506252353681) (lf 114361021104176) (lf 132506252353681) (lf 132506252353681)) (lf 25233924214)) (node (node (lf 100615582834835) (lf 125356405981236) (lf 100615582834835) (lf 100615582834835)) (node (lf 135802505322647) (lf 16442900502) (lf 135802505322647) (lf 135802505322647)) (lf 14698569883) (lf 3244321)) (node (node (lf 1302679) (lf 136354877866086) (lf 1302679) (lf 1302679)) (node (lf 15235342531) (lf 1103496271471706186) (lf 15235342531) (lf 15235342531)) (lf 16040911047) (lf 3424613))) (node (node (node (lf 581639) (lf 119858847449099) (lf 581639) (lf 581639)) (node (lf 10994466657705893576714) (lf 7896107289032050409536) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14027415749) (lf 114359276273686) (lf 14027415749) (lf 14027415749)) (lf 141303419363537)) (node (node (lf 5436219409) (lf 7379562404179991855128) (lf 5436219409) (lf 5436219409)) (node (lf 11216124835161333678096) (lf 136354475262072) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1531272257321074708) (lf 130855037943876) (lf 1531272257321074708) (lf 1531272257321074708)) (lf 210015244632126)) (node (node (lf 18143619768329) (lf 12214845494) (lf 18143619768329) (lf 18143619768329)) (node (lf 104466222563482) (lf 1103478676735262756) (lf 104466222563482) (lf 104466222563482)) (lf 119861130412190) (lf 3391789)) (node (node (lf 864779649745617040) (lf 7379562415175108132908) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 56629748359235) (lf 91268592222216) (lf 56629748359235) (lf 56629748359235)) (lf 2040049) (lf 3441009)))) (node (node (node (node (lf 286739) (lf 3383707) (lf 286739) (lf 286739)) (node (lf 1351717) (lf 8412535051706494795828) (lf 1351717) (lf 1351717)) (node (lf 48933166964805) (lf 8781623031379431981064) (lf 48933166964805) (lf 48933166964805)) (lf 16175177963)) (node (node (lf 352267) (lf 109959619084295) (lf 352267) (lf 352267)) (node (lf 97318390292645) (lf 8855401035659521736776) (lf 97318390292645) (lf 97318390292645)) (node (lf 1712335) (lf 91270471270436) (lf 1712335) (lf 1712335)) (lf 2023603)) (node (node (lf 12013707411) (lf 1117015863091724312) (lf 12013707411) (lf 12013707411)) (node (lf 12282405043) (lf 1103490769484300296) (lf 12282405043) (lf 12282405043)) (lf 16577650839) (lf 3211529)) (node (node (lf 720660063086346376) (lf 14631485526) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 864796144030826654) (lf 16443113520) (lf 864796144030826654) (lf 864796144030826654)) (lf 15369789603) (lf 3473729))) (node (node (node (lf 1597587) (lf 12080021511) (lf 1597587) (lf 1597587)) (node (lf 125905692565637) (lf 1035926878798266420) (lf 125905692565637) (lf 125905692565637)) (node (lf 119311039013063) (lf 7674539170375017906196) (lf 119311039013063) (lf 119311039013063)) (lf 62129856897071)) (node (node (lf 647199) (lf 1080992560946429963) (lf 647199) (lf 647199)) (node (lf 8707709976289488437388) (lf 1026943874704900182) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15101206735) (lf 111061815083046) (lf 15101206735) (lf 15101206735)) (lf 7986798679)) (node (node (lf 810731505810817156) (lf 125355869110316) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1098981675319574676) (lf 1103473178103300116) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 119311441666201) (lf 3326223)) (node (node (lf 4228128799) (lf 15436873830) (lf 4228128799) (lf 4228128799)) (node (lf 1153027620231053472) (lf 1103490773108179006) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 9003074083391570215076) (lf 3244369))) (node (node (node (lf 11074084997) (lf 15301640203) (lf 11074084997) (lf 11074084997)) (node (lf 11879637157) (lf 8855401025763917086774) (lf 11879637157) (lf 11879637157)) (node (lf 1663051) (lf 7969885233938512265236) (lf 1663051) (lf 1663051)) (lf 8855513644349823500462)) (node (node (lf 1695919) (lf 7895981166252251250712) (lf 1695919) (lf 1695919)) (node (lf 11745452199) (lf 128657894621290) (lf 11745452199) (lf 11745452199)) (node (lf 14698602707) (lf 7969885249331675054128) (lf 14698602707) (lf 14698602707)) (lf 17249018073)) (node (node (lf 118209782161559) (lf 136351522422836) (lf 118209782161559) (lf 118209782161559)) (node (lf 1107986125593821334) (lf 1103500666028621846) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 15101288663) (lf 3195173)) (node (node (lf 35736342700049) (lf 15704506474) (lf 35736342700049) (lf 35736342700049)) (node (lf 1613893) (lf 1103512765085892696) (lf 1613893) (lf 1613893)) (lf 131407143526599) (lf 3359079))) (node (node (node (lf 1630343) (lf 1026920779659116598) (lf 1630343) (lf 1630343)) (node (lf 129204227498147) (lf 8412679173491640680512) (lf 129204227498147) (lf 129204227498147)) (node (lf 14027366541) (lf 7969885235038023893014) (lf 14027366541) (lf 14027366541)) (lf 17248952529)) (node (node (lf 14026940557) (lf 9150449835259330035736) (lf 14026940557) (lf 14026940557)) (node (lf 16174686383) (lf 1117018060370149476) (lf 16174686383) (lf 16174686383)) (node (lf 47834326425623) (lf 130855172161606) (lf 47834326425623) (lf 47834326425623)) (lf 17248952545)) (node (node (lf 48930482233365) (lf 15033958464) (lf 48930482233365) (lf 48930482233365)) (node (lf 1581245) (lf 1103490771363348516) (lf 1581245) (lf 1581245)) (lf 17248821457) (lf 3178801)) (node (node (lf 8265006124671624741008) (lf 7896107278036934131756) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 56630687948871) (lf 7969786148149640167432) (lf 56630687948871) (lf 56630687948871)) (lf 1925227) (lf 3391859)))) (node (node (node (node (lf 1106053) (lf 3506559) (lf 1106053) (lf 1106053)) (node (lf 55528894275589) (lf 7896071253637961613364) (lf 55528894275589) (lf 55528894275589)) (node (lf 48933166964745) (lf 90169349013516) (lf 48933166964745) (lf 48933166964745)) (lf 16175177957)) (node (node (lf 1400971) (lf 125358956118027) (lf 1400971) (lf 1400971)) (node (lf 103915460059277) (lf 1053965471529648200) (lf 103915460059277) (lf 103915460059277)) (node (lf 16040714443) (lf 114360215797796) (lf 16040714443) (lf 16040714443)) (lf 1108019663920054450)) (node (node (lf 14161207443) (lf 8855473066865280729112) (lf 14161207443) (lf 14161207443)) (node (lf 1499315) (lf 1103512759717183496) (lf 1499315) (lf 1499315)) (lf 8120901719) (lf 3326217)) (node (node (lf 972865490711134344) (lf 128657222615126) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 175926223028256) (lf 1103492971191943216) (lf 175926223028256) (lf 175926223028256)) (lf 15772442819) (lf 3211591))) (node (node (node (lf 872488965) (lf 12214255623) (lf 872488965) (lf 872488965)) (node (lf 56628540137507) (lf 7896071254737473241142) (lf 56628540137507) (lf 56628540137507)) (node (lf 119310502125705) (lf 90169885884436) (lf 119310502125705) (lf 119310502125705)) (lf 61030076833839)) (node (node (lf 1187975) (lf 105563317338136) (lf 1187975) (lf 1187975)) (node (lf 4228259887) (lf 123159664640086) (lf 4228259887) (lf 4228259887)) (node (lf 15101206729) (lf 7969885243834116915238) (lf 15101206729) (lf 15101206729)) (lf 16712130775)) (node (node (lf 47830433718291) (lf 136350985551916) (lf 47830433718291) (lf 47830433718291)) (node (lf 1499191) (lf 1103489670777962516) (lf 1499191) (lf 1499191)) (lf 136904298930329) (lf 3277079)) (node (node (lf 10805829787) (lf 1835134) (lf 10805829787) (lf 10805829787)) (node (lf 5033730115) (lf 1103492972534120516) (lf 5033730115) (lf 5033730115)) (lf 61029808136231) (lf 3490133))) (node (node (node (lf 13221601413) (lf 15704342535) (lf 13221601413) (lf 13221601413)) (node (lf 1450151) (lf 123157517156406) (lf 1450151) (lf 1450151)) (node (lf 14698537163) (lf 6125039690877872898070) (lf 14698537163) (lf 14698537163)) (lf 1974385)) (node (node (lf 2214731789) (lf 774702707247513624) (lf 2214731789) (lf 2214731789)) (node (lf 16040452263) (lf 1053967671760863332) (lf 16040452263) (lf 16040452263)) (node (lf 14698569875) (lf 108864402407486) (lf 14698569875) (lf 14698569875)) (lf 2105533)) (node (node (lf 7895918115861830975622) (lf 117659958689846) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12819341467) (lf 1103478676466827296) (lf 12819341467) (lf 12819341467)) (lf 15101255839) (lf 3227943)) (node (node (lf 10625612834976808763408) (lf 7379508371979579588652) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 13490495683) (lf 82472499068936) (lf 13490495683) (lf 13490495683)) (lf 1892581) (lf 3391851))) (node (node (node (lf 9740205138888510980100) (lf 100064887291958) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15771984035) (lf 963875881829974080) (lf 15771984035) (lf 15771984035)) (node (lf 129756332376204) (lf 91269800181786) (lf 129756332376204) (lf 129756332376204)) (lf 974947)) (node (node (lf 11879587985) (lf 9150485864056349065240) (lf 11879587985) (lf 11879587985)) (node (lf 106114751766673) (lf 9150666053121420951658) (lf 106114751766673) (lf 106114751766673)) (node (lf 12618104419007622332438) (lf 118761215164496) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3162371)) (node (node (lf 10330573015638421454856) (lf 131954281152576) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 12953559213) (lf 1103512761596231716) (lf 12953559213) (lf 12953559213)) (lf 141302345441441) (lf 3309873)) (node (node (lf 2885984291) (lf 8855401020266358947884) (lf 2885984291) (lf 2885984291)) (node (lf 127007083520195) (lf 111059801817096) (lf 127007083520195) (lf 127007083520195)) (lf 1630363545428901930) (lf 3252619)))) (node (node (node (node (lf 1597573) (lf 10200743947) (lf 1597573) (lf 1597573)) (node (lf 12148056227) (lf 7896107282434980642868) (lf 12148056227) (lf 12148056227)) (node (lf 48933703852041) (lf 108861046964236) (lf 48933703852041) (lf 48933703852041)) (lf 15906676909)) (node (node (lf 1206973497100812292) (lf 136354475335800) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 130304007577741) (lf 8855473093253559795784) (lf 130304007577741) (lf 130304007577741)) (node (lf 1712209) (lf 7969885242734605287460) (lf 1712209) (lf 1712209)) (lf 2023543)) (node (node (lf 1220629) (lf 1080947481909264408) (lf 1220629) (lf 1220629)) (node (lf 1466515) (lf 16442818572) (lf 1466515) (lf 1466515)) (lf 66526426882073) (lf 3260685)) (node (node (lf 10671579283) (lf 1835226) (lf 10671579283) (lf 10671579283)) (node (lf 106115691323553) (lf 16443228222) (lf 106115691323553) (lf 106115691323553)) (lf 195719848542276) (lf 3342663))) (node (node (node (lf 1409392645) (lf 12886007872) (lf 1409392645) (lf 1409392645)) (node (lf 10847144912193109417990) (lf 864791192469504054) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14564270277) (lf 104463537258516) (lf 14564270277) (lf 14564270277)) (lf 110621361578709332299202606)) (node (node (lf 1302667) (lf 15033630744) (lf 1302667) (lf 1302667)) (node (lf 7449468971) (lf 9150621006130030886998) (lf 7449468971) (lf 7449468971)) (node (lf 15101206673) (lf 114360618450986) (lf 15101206673) (lf 15101206673)) (lf 16577650871)) (node (node (lf 84023517438318590189256710) (lf 109963242962996) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11437512780695877238806) (lf 1103500665894404116) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 1117012018962432152) (lf 3195163)) (node (node (lf 10671579287) (lf 136354743648356) (lf 10671579287) (lf 10671579287)) (node (lf 14161584323) (lf 1103492972668338246) (lf 14161584323) (lf 14161584323)) (lf 13208400242012120989734) (lf 3318163))) (node (node (node (lf 1105927) (lf 16643981323) (lf 1105927) (lf 1105927)) (node (lf 1351817) (lf 9150620988537844842550) (lf 1351817) (lf 1351817)) (node (lf 15772377291) (lf 96767089967126) (lf 15772377291) (lf 15772377291)) (lf 202317723467824)) (node (node (lf 3288473609) (lf 8412535036313332006936) (lf 3288473609) (lf 3288473609)) (node (lf 62126769446957) (lf 1053968771675144294) (lf 62126769446957) (lf 62126769446957)) (node (lf 729157) (lf 130854635290686) (lf 729157) (lf 729157)) (lf 140753864851644)) (node (node (lf 1253401) (lf 126456051843126) (lf 1253401) (lf 1253401)) (node (lf 12819259547) (lf 1103492970118201376) (lf 12819259547) (lf 12819259547)) (lf 1008926177661403294) (lf 3162411)) (node (node (lf 106113677861009) (lf 8412535047308448284716) (lf 106113677861009) (lf 106113677861009)) (node (lf 15369543813) (lf 90169080578056) (lf 15369543813) (lf 15369543813)) (lf 16175112393) (lf 3285391))) (node (node (node (lf 10268778629) (lf 123158187737095) (lf 10268778629) (lf 10268778629)) (node (lf 26941055131661) (lf 1026926276613275712) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465227) (lf 7674593220167616217120) (lf 5436465227) (lf 5436465227)) (lf 679987)) (node (node (lf 1204243) (lf 8486466127796380549144) (lf 1204243) (lf 1204243)) (node (lf 16174817457) (lf 1103469878763061256) (lf 16174817457) (lf 16174817457)) (node (lf 16577667287) (lf 7969885260326791331908) (lf 16577667287) (lf 16577667287)) (lf 3293443)) (node (node (lf 119307280507029) (lf 14631370824) (lf 119307280507029) (lf 119307280507029)) (node (lf 35738356211743) (lf 1103489671985922086) (lf 35738356211743) (lf 35738356211743)) (lf 7181475939) (lf 3473717)) (node (node (lf 11476967587) (lf 9150611975841031946284) (lf 11476967587) (lf 11476967587)) (node (lf 127008023109831) (lf 7305793433487435923464) (lf 127008023109831) (lf 127008023109831)) (lf 130307900137643) (lf 3449251))))))
set_option maxRecDepth 524288 in
private def p28113 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x353a6a0c0511a8134360368d0c8ebf1d7c1344e6f8c3a1b7a6f9cdf300e536ce0dc806b02f636ca0cdc08d0206066a03dc41f00f539b62cb80329ccb01ac7324e6b851639a63bf876b8fd61daa733c053025539960e381549bcb037c6f24e6386ee0a9a730c3791cbf18841534dcf856e038c1c982e28ec3373c3b04d1b8de60ddc68d4e5d8c4211ca6a4c5711a91349e693837703cd396e01781309cb315d42644e57837a15b40f4440980de10221d7c5630aca133c2a643a7875e1b5c1d34e55995e0cec632473d900e1cf23adc08b01b20a0c020809c8dff005437f875a9ca704040b0813c9ca300bc00d843d07c1393e0dc80d09c9b051c08e4e4b87760f821fdc3fb0a21348e0288d228e570b4c32a423d80ca08f2059c72b0165377606b8ddc9c9314d42bc4e4781f612340684e4581f6390e24780d08143376c0504e4185da0342177c2ef01a138fe1c981d09c4315b42884725816638843924e3d8f2a1c3271ac5b90fde1f42393c0b31c6a1c9a71dc05b025538e63cb87a790121e9a71bc097058e034217dc2fb01a138d640487a708a137360598dcd027d119604c84649c67106c252407b9be601ea718c659094d38be1c989689c5b18944e44e2b9be21d8a713c47f00c20ee47134e2980c2389e20a83f28e5f1cbc0594e2581661c94403870d00ed388e0308167027d388640387ab094d387e6f887ae9c3b1c940594da79b4e08f23f7c80b0fde1a02708c0611c21386e6f887729c3300dc04e47118e221fdc70bc74703a5385606e8e1380c201ea708c03b00e5383e0308dc29c1b0e4c1734db7816636dc0eb4dbb802a02cc6dd86fa8ecb1efc3b24e0b80d6071c28081568f3f1e243cf4ddb9bb602ca704c727016536f60598dbd0335381e3c6839a9be737cc0e84e059be21c72133c08f04cd36d63b287bf0e410a6e04980ed053636d2701c1e30af11e363fe878c8e031c043d94e01929637fe09188c48dff1efc37f47098e121eda3fec7ff0ff91cb639680b2902f1ef43e088168f6b202c3da4d618bb219523afc75f1ac20b8a6fec4bd0ce937ee35086c69bf30ec46c9c0eb1b8d2036407880d1b2537260748dc89b3f02e405f8d9e9bef09a40598dbb0ec137d6403875e8eaf1fdc3ab4df38e8e37c63fb87109bcb01946f24def80c602cc6e681449bdb0ef423d4deb864637a66c686c69bcf1d846e782e49aaf01346ab4de5807201ca6c7cd8f0d8d1c6e404871a9bc7344c3e14dad8d0236b43e14dd5811e01940fd8dd504d21d5440487609bc301946ea4ddf812603bc0544ddd835602cc04f8ddb8e4a201c38c4dd981b20a0c1724dc98126012c05447539262252410a89b88e07189c4e4470181661c0c39746f98ea61d6c37c87010e1a1e746e447298e5202ca6e4cdc900ed375e05983f30e521e663fb87989bab07ec11e4dd3813a0b8c6e8c71b1b9f20243b84dcb9b9602ca39ac7f70e69373639a87f70e51372e3958d5302791dde38087769b93001c1f94dc78126367a398c8070e613716031803b01ba059c6e1c0731b4702cc6d1870c8e831f7c3a04dc189d2159a6d7cdaf0ea536fe40387528e7f202439f4795900e1e526dec73f1b7720243934db98e86074a6dbcda30e8536d602a80a89b67042c0aa47378e6e1f7c3ac4db18e6236be403870c9b5b203c3f64d4d813235326d5c7010eb536a640887d790161f5a6d3c75b01661c043964da585c602cc3b78da3900e1c926d0c25d0761367e02980a88fd3205432e87078e0e1fa26cec6a10e161b8a6cdc49f08e536661158d669a2b1a8468a47098e12200a385c70b1019365e0a7834e9b2b1a8c3624d938d421b926c8c6c91b1f0c946c6c7fb0ef7202c3bd4d878d3a361a382c7fd0e0a1e341ca470b8e161fe43644d8b85b60e526c4c6af07da13c26c3c30f065d361606785649b071ae46ba4d818d421b226bfc201006535f635686e48f0b203c3c24d7b8d320c441974d79901a203c3bc4d77860e0c926bac6ed0da31a6436847f18fe21a0239dc7090e751ee640787b88efb1ffc3be4d73805a00bc2cd4d71859e09e26b7c61308be11ca6b6c6e10cb6203440787e29ad70d9c1b5809703fe0b4413c41298656043c0944d698132124c1e184649acf1a741ba832c9acb05ec6b1c10b02513586403876e9abf0dcc1b54d5d86ee1b7a6adc0bd019a07a26acc06f08061aec2004d5780d203c40c380869aab1e6c6a9c7df0e6d354620185c30b961a5a101c37106220cb2100c20104061a5a6a7c06f092610026a6c49508c9352e24e80d09a93123c0de855e9a8f11fc2544d45805e0efc1e0813106561a5a6a1c0f1037206040f44d4181e201a40c68441010d34fe0c485429a7b05ec69dc10b025507c605b80c503d907ae0f880b903d534e62b88d37891e132269ac0cb03d934ce07b83029a631294697c795100e1eaa696c125044200ca695c2cd0ca534a62b786de9a4f06f40f381e90de61b7a2b0c48d00de109c1dd84028abb1584066855c9a4312346904d25891e158a691c06901ea10f40434d218866132268fc6c70b4234763fd87c590161f1268dc6210dbd346634a868d04920d3a68bc6950d1a06fc0e0834c896712cc26280d09a2b1b1c37187f91a27203c406411b8236069a559c5171565344635386c89a1f0b7c32f4d0d840a0b3c126428785be0a1a210c3ed0841) (q (ReplayFast.packedGroup 6 0x3db609383349ed717bc13c4f698d521b8a7b3c0f7037603427b2c0f7037a03427b1cce5083633da7b0cc45083631027afc49b080d3d760278086901b20343fc4f5b8b4a3d6668e86c69eaf134428583c70d2d3d562bf85a29ea73d14068809506d53d4677085f49e9f19747a6c70710013b2e76583f09bcf17c46f34c6d883e106c6364f4b8be2114a3a0c7410e3e027a7a4c0db0cb237460208dd09e8f381404e4f45812e0b440684f438c26181a7a0c0df00e53cfe165838e9e7b06ec1c74f3b8e1e1c6c3ef4dcd80c6373279cc05d00653cde078818d010d3cd62c986bd0d2d0bde17b83770c420294155476185660b8c3b0826684d30acc0fb827d04d13746141809d1ba20b92799c1bf02260572798c4fd1e5f12642034f1589263c52796c5f51e570dec13283649e530e0c18b83648fd31fa43714f278afa1682792c5bb1e471ecc3e14f2185e20ec278fc223065904ce37686de825b04cc00d812c9e3b189c3714f1b85a20e3a752c6990dd23a9278cc60f0dbd3c5e24e86529e2b0f0c2014f138cfa168a788c78306453c3e34985ae9e1b0c441b54f0b8116023c7754f018d42162c22f8f010c093c2635f834c9e0f0dd411583349e0b1bbc36f4f03810a0662261c6ef098615e2780c6230dc10cf6183838106793bfe1ba86de9dfb0c3c1984efb86ea0cba77cc45f0a993bde35f814f06993bd61388d5e8bef189c2fb4ef3814a11da737c6f105fe0ec22c7c69b1cdd0bee2c7858d00650bae17582fa9de30dcc36f4eef8d4a1b24776c78d072d3bae16f82889dd309c43034ee784e20d92772c1ff04f13b8e048808f1db93b863fe87d89dbf0bc41d44edd8afe17e276dc091090e1f0276cc09301d6034276bc3bb085210026f6cded08c90a8e07c82a29dab1c6c3cb4ed387e63b4671e80769c8706f407c8e429d9f16443024ecd807a10441f98ecb9c7a01d2764c021034d3a3e04e8e8f03a537ce1c981af1be53b1e0da833b0279388e06f82bb03f6388a762c15502ba14040cc4ec38776143473f4e878c223a1a6f3c27d03ee379a760c5770dbd39b601d80768ba3166473645cf805e043c08884090b9e174434b4ebf8b361a5a72ac0cb03cd36f61658302878b0f1c1e2869699b3023c15e8dbc874b395466c43a3874a0e8c36f4ebd891a100a75dc42f080d3ae6085817d02553ade187832c9d6b12642044cf58906120467a8ce90b8e10ac2014eb3806e106c1a880749d63184c3054eaf853a02a26dcc7311b713ab60bd81e69c9f01ac7274eab81aa00dc0394ea9870e0342753c2cb03923912752c6190dbd3a8e0e48d4a9d4304ac099810f06593a7e32986511d3b16443054e9b876a0fc274cc64301a13a5e085815c9d2b16c42014e9382ae00bc2004e9183a6027c747c71b0e893a366ea83e09d17127473a4d4b85b2352a744c4990a1a101a743c58b0c153a16307860a9d07387c2524e818b5a38ca73fc499080138766f887351c3a01d26dac0e3007e36d273ec35100e536d613f8db49ca7132c7294e7b891a100273cc3230ef61e2c1ca466f8cde19ac36f42a38ae207b2150c2a305421b7a73bc7c11b7139d616c86529c4709fc01b8e229ce70e441c74e719be201da72dc3bb0805374e06f841f1ba5394e37e87789c8f0ed41f942a982160552152c2a90dba0a926f3c2b31bce09a2719c3bb08560f82715c6130dbd1fb62d683e08f7b1ef43f64e299be2384a711c2691c5601ca6dac09d1b6a09a23afc08f04fa07dc3af4e1d8a2a04fa70cce2b00ed38363c883969bab0f041df86969ba7196424184a69b8b0b641c74da78376079a6a8c0d900820a0c69643518e1e1c6c04f434986921a3c1a8407b80c201ea3afc2b30ebd351600f8e5a9a5b022c6e940a181160282407c0651b4d202e0378d509013016c6a246f980ce1be2403c1ad1b891ffe0938d2c8fef038471947f5856e38323f9c1ad1ca51fc60378e468fd706b471147e1890238a23efc08b1c311f7615d8dd480ef018403b407380c201ca03cc06100f101d603080748477019411d4269811e09a20cec08d03390fce03383f2813b022c04e44538122114a1f8c06707e10fd603383f484830194120423f80ca08fa0a2c063028904fe031813e8283018c0a0414380c6050a09ec06302791146048845088ab024422a409f8116027a3edc7ff0fe11f4e3ff87d28f771ffc3dd47878ffe1e1a3e3c7ff0f8d1d9e4058766802b1fdc00a47c1900e387237bc8070ded1e9640387dc8f27201c3d247918f261e423c1c7930f051db63c9876c8f7b1f043de47b78f821eda3d1c7c10f451f563f587da8f9f1fac3ea47a18fd61e823e4c7eb0f911bf640786fc8f67203c3e747898f121eca3dfc7bf0fc11d463df87508e931f7c3a446fb90121bea3a7c8090e9d1a063fa86808fdb1fcc34046fd8fda1a0200ac6fd00291bee37d80148def1bdc00a4df381ba01846f9419b8356066a6bdc3711af535c604b8d70825301640944d2181ea348269cc0f91a710cc634e833086671a74199424d80da093213cc09704f1100e037840282ab01ac0aa415b80d6056a0aec06b02b9021e03480868153024c054415980d605620abc06b02ad16be34d85ae865f1a7419743358d3a0cd2196c69d0659046e04a811a834f02540d3440580de1012203c06f080d1006037840084071a741014d4f8786) (ReplayFast.packedGroup 6 0x105401c806d00be321c6338cb10fe606b4080813f07ca0fa4440c8810df5209e0348191023e01ac0c78569104d220611a87c08b570e6420a8411082e33946158399082201b4655841519c61c543bb870d0f4a36fc20580c9018e02dc0378069004613247cf86570ce63eb466184890b6e0ae41728de10c7a09ec7b58cbc8733064420580c9018a02dc037806d00d630d481e8cad18c6058c2d58399201633ac2ba84c91f3e195c3398cef198a0ae406f8de50e2a1ddc173839103d90e6681e85ab0ada01bc81e806b18c616ac289806d195a221444f904b07320dec19d834910d90e660378cc50396335c1cf888107321e34365504b881601b403482db0fda098a2d5cc35032201ac037903d00d2047c2d59049832a15c47f9439b85be0e6a81ec06f190a30d406e8191007201bc035903d18c5411e2a481a6a07b06b481e5045835a037481e5043811e07ec37d504181ae027a81fc0a908ed40f60b3871100e540ee2ba8c828e031c04254503983ea08ea81bc62d0b711c2638486caa06b18b41c08f68a0373fe45fa841d19c13fe620b840f17e520ae037882b0b5716ac20b8c51882a33da2d5cf7919d915be5e0841b176906462b78c51082e10542d5819119ed3fb610a83291f1a1692628c5ab0ade01bc0c88c511ef3107c6754c5180de33b20c8c849032216ac2b8806b00d2065c7fb456f8b5615bc4154c4d901a37ea415c06f00d22fd45fd841317f115be42485ab00de01ac034856f0ae22fd45eb8bfb17ba065c7fc902f1f3a14844154c398e9e1dc2619c6a71bd235da617c021002e04c2012c025002e1a6c1f045ab909215a40c88849185e30e420580690ad631342068b0917e616ac6194c4d985e01a45fc4c4b9ef216e261ccc2f186b01a40378bf4985f2124617841b079e15a4037901e985f21240c8840b00de009400b85690ad630bc1f085ab0d3630ce80d86de985f402c6714c2d990e10546424c2b8ad2338a44ec7fb10471dec6bb4191832201bc6214191a06a102c0c88823019202dc03684c91f3e312461d85b70bb22272411c4151889064620590350822105c20a806b185e06446158c4b18a215b461980dd035a3fb43f68c390e2238420c8c06b00d215a42b88c4d185a30d40c881671046009400b8ec98bae0f82617c4e900d6153c81b8c2b189631443f6856d18723b246198c2f01ba3fb40848e111b621faa81bc06900d615a42b88c2d186a06440b3881ca06b01a45e950338d8a40c637e87f8a05f05a42768824a05b1e6c3cc8d530e52002409f502b8d221a2c2885029841e01b403482629bbb02346ee50278f4e1d52812c6f11f7d408e3bd832898eb06b463a5021806e370a80fcceb203b104467147ed804a005c3f6501b8042005c1b881309f833f0436550198d421b8280bc45f0c093dc61dc8f711c72114280ac3b908a13dbe0d88f6e9d93031476450138ef60c8a806c57d0b3d3f9e10a85a48ccb0b0c15a8bfd0cca2fb2442c829110a102c0378069004a005c8068bf51fce402a806c40b00d2009400b8415081a4032808d00b17e922162f588849da7004c0028ed29b13132c6c4500f86ee0be41d8500d9fce2fca7fdc06b00d23fea805c41508363382804c70d0f2a0fc276aced5013d16ae01280170b560f82803c61f0dbd39e61838e789d9b0ed476650059e223c9a801ce1b05c94006354862d1ad93fe67fc806b00d23ffe5fd816917ad3fee7fa8ffb17a601ac0348ffd82c22f5a7fdc06b1fea3fe60348bdc9fef008400b812a9feb3fd40b3816d18513fd6618816318b10516120873702891d063a0819c9fe7031405b81e89fe30e543c888189fdf1dec1924fed82ce05b46154fe986e21b7a414c5eb1fd1208e414882307da2092787cf0f06593fae036806b061e0d3a7f4c025002e179c2f183e1019202dc264806f00d233ac5fc8ce3082222127f3c5e307c13e7e06480b71f3d3f96389879b082a0fc400380749fc70ad440746f98df208f27f0c37306cd3f7e281818502ad3f761da840f07e13f6e0fa8fd9858608f2738c4a51ce21eba7ebc04b01d2021a7eac49b08053f4e05e80bb0ca93f4615c80d90e513f3e07580a89f9b13447e5c3cb0d2d05ee0bd81569f933bb43654f2986de3ca27e3c947024623027e2c6ef097a15e27e1c06b02ae009c0684fc18ff61f142cf4fbf86de1b7a7dec6bf0d2d35763798d5c9f7719f41934fb987aa3ede2bf859e9f6b06ec7a24fb388be11e27d8c6250b0217ca74ec099012e3a727d7c3a905b619727d6cce717fa10446774fab97ce32ac2088cac9f53329465785f119693e9e3e387e69f4b15fc2d08f119e221f327d1c093012e187c11682ac98370a0c60d4fa1877236ea7cfc663099119ae23c866b09913e762958f7e9f37078c0c94f9983c60ec27cbcd130dc53e5630b86de9f27182c306860f0ca53e4629281231b213e2630c8f889f1f16847c6c7c90efd3e1e1bb8093012e0be47c34f8b8d760fea31fc4870c7e1efc3964f898132024c25e84768b83170434b4f878c360aaa7c2c57f0b413e0e12d83b09dff1a7477f4f3b806e3cec03a4f81896e15e27bfc6b70da11f6e3ed88129e430ddc7904f7d8d6e14c46ba4f7b9b6204f27bcc6770cf613c2105c20904161a5a7bbc08f05661cb27bac56d0ac93dce03281f50ded3dc624383b90b6e0fd27b7c1091b99))) (q (q (ReplayFast.packedGroup 6 0x6fc08981a6a0b303e42644ff385e23fca82bc6a90c5a1b827b0cf6117a51df63be8328953f189c3198a9e95c3189c3198ae0a0ab048c465505385ea19d2828d0230ff5413e2698696916f048c45b504d81ce1c927b1cf6317f5412e34186dea09330540cb41338d3204ca406c80d0d91411e1f685b88323189c0c84aa385e20aba44fc89f1545410e3138d9c913b227468850418f0635da81ec7d5102a1b8a81dc3df045e16ba81bc7fd1bf540c63168f68a05f06dc068501f85f21e92807c123117d3d6e1ea8f5a9ff31a8468f4ff3844e0aba421c02310853f9677085f69fb304340984fd5836e07b27e8c2f3055d35861698d60945b28b43198a329f470b4c3284e7181c239c2747c0d71d1d3b160e38ec49e03184c7804cd98366336203dc0e100f534b606c8d2c9053038441440c981ae03227cfc6a9206d3dde0708fe49eeb022c7e845cf8936173a6dac2b31b692f6e3528bda9057024c41545418c2a15027b5c06520853d9e06d809e9e9b0b2c7b34f47837a3dd27a0c03f01393ace06d8eb28feb038c3fa476588fe1d92336c1c30cd93c960e190469daf00fc8204ed38de2403a0bdc1b902f535f61c08d7c9b8b07246e24ec18a623dfa151c1bd05453ae606a87de997b0c4465e4eaf86f23e8a756c6eb1f393a5e02a82309ce717642f484028df316dc37c4e17893a379616980d09bc3126427e8ed69ae308541454d4b862e0d2a698c7e50cb932f61b8836498cb006c01783e098bb3b843644c358cbe3d343654c2d8d2a0d3a615c31106e20d9a60ac15b1d2e0662609c27d1b9d2fde24b82d30c02193a37cced30df12fb63d78e3097d707242b14bdf80b204c25edc517099613d25e8c6af0d4a1aac57a48a1913e2a843128aa6913f18b43138a9c910b1afc286834e8e1700dc38548818b4a21b67d3865c905701a40748d4a9053107c25547378e6e050a413c1f5058208ea40dc04d1d711fce2ca803283231a840c847ed877639ea3d2c6f10ce91d961db84508e73171c7ea4205840a35c2385c0d51e8e01ca338c1b901d63ab2336c4950a92158a332c6130b2e1174302464d80723d02325c1c5071d16ae32580cf0c99150613882a687d315f4793862d1e490f9602b80a8874b106406d84810a3234c47ee43a38f5e12921ccc0510886021a11ad0310d8d07c62db8fd883231c2c37040c9807e3a42063c755047503160d680e31b99017e13387651eed009606280b703cd008e0c880690046009402f816302ca2fea02fc025073201ac0348bd7082e31a2012c0250046064408f856d1ff500960118191023e3fec0af8ff28047017c0128023105601b4035856d110a227c064886d06920dec06340c9910a227c034806b17ae01b45f3833b018f3134450405f804a01a40118bf9073212040c8806b17ae04040368be7023e031c062805f031e2f7440d81ad01ca032439a8ec70fe604fc5f8833707ca07c405987491ce6075a0f8c81b00d201ac5eb810100da2f9c02f82b5046a2fb400a804504ba2f7a064c06900d62f5c0d68e16804701a403580250732064408f80231ff22fec0f887391aa61e7c1d1818f17ba206c2b4806900d62f5c0d6839900da2f9c20580c9016e01bc02f84c91f3e19943398fad17da122407180b287470e640348bf3076a3fe45fd806d17ce102c06480c500de15d47cf8fad091216dc1fa84e91ee907c61cc8069004600942058ff917f607c42ba80c9016e13240368be700d62f5c0c881011d8e2fc458480c50cde0e740f641f180d200941cc80231ff22fec0c8806b17ae040408f840b031e2f740d6813f09d207c4442854080470644034806b004a2f5c080806d17ce2c241cc840b019202dc2378bd1007e119c5fb848507720e8c26480230e663b1c1d28bf103622f6c1ab866e8047022c036806917ce031c02f80230f4e1c6c37d904308a607d45f585ef17be09e413d828f013a03645f643a5804a01a40c8806b17ae102c1cc83a3093e040409f84e909da20a45fd43a3832201a4012846f17a200fc0358bd7020215c45ee81f1035a4104274871d0e6a04fa0f8c06900d600945eb83990322047c0c78bdd205e15a45fd4025804a037c06a8399082a10440f88cc7198611bc60e41f1804a037406a83990822105c20580c9016e07c433984c9074611bc81d8ce4874730542ba8c2283e3009406a8399082a02dc00b8ba7184207c433686711d5e1b7a0f8c82b00de0e6420a901f004a035461080dd185a2e9c06380b708e20e8c181829d1d8207c2012c191007201cc38785ab004a0e940c88399082a1c6c01c846b013e30821d2c191073210540358c67020201b4658870d0072102c678809107723dcc3f68c96804b16ac1f4870f0e361c343d2819100720e6420b840b0192031c05b806d00d6008c237802518b631a4609857509923e7c23386570ce631ac04e8c6518be12242db82b90c7a17c413d85ef04f23172012c40b004a1c3439881910732032405b806d00d6040441385750992119c3378881027e050405781b1185631e41ab83a498571c343c9901491030e6420a840b09d220a64148538904f01a40c8811f00d641221f4c70d0e621c3c0c880390732105c08f806d00d601a402f818f10360fa44138c8918d232cc23387f3035a04046798485077222021f4c0690322047c035818f10361c34398870f0732) (ReplayFast.packedGroup 6 0x11fc67a502d80c640b28d4c1ad22e53b2e20d803d00e91fae0b38f77082a354c3f5801100063b2a7b7c08d1edd469e0278d7ea34b14fc5d451a3809a021a78fc3791e3d46861bc86dea33f14dc3684eed9dda1b1a8cec2cd1ec9466e042814f0a5e06528cccc4717f6058c63451978126026423c5195812a02642a6519382a240aa8c8c15122da14428afcae722bd463e04a8099017e0eba8c6c147069d462e5668515155529a6534863314d54626121820c9527148428b8a92a30f016c0975151862e365a882c6bf22092f465e89150a30b3f4c33a4a758a2a29d28c1c30f1e693ff628b852114cd3fd67fa8bdd1ffa2f4a827c3ed159932ee35d904e9923025404b836a983732ec60d8c90a2eb02648ba518183920d9a8bfcae71f7945f624785649f7b133c7de517b9932308c1418cc8837f06fc0ab4f6780863d9a8bcc311065d45de0df811302a945d61de8032a2e7040409f517185f20aba8b7c34f069607140ab512581724492876d0ed0a99195616c8654a2db1264201433d8d5a0cf28b5c45b08e545a635e8ae70d2d459e08081ad1b994596762818ea2c70d3c8b0c1170d2d457e35f904ea2bb0c4c18a803295cf0c64573514b838e065a573c31b006523be8a588ee95372b9c2908a9aa2b7337466483931911456626b854ca2af043c0888696a2ab0c6c1a55153837a15928a8c6a31581453e81b9018a29b0e046ce4ea9870a3aa28a4d1490a461454483514b8a2e149447451499526146447c51478c4e35b2795cf2b1e392a461bd8f1c91ef23dc291851915212b2648e8519159123be53a851911dd37b66f68476a28b1a848a1c4df1eb12336290852511992a3628b8525119d27be290851713dd24162908517151923de47b8515120945067728cbc93f327e428c88d4a27f3994288513d8d421a945654a658d421a9c532513b85061c2a89cc0bb01720e3a89bc3bb080944d62bf85f2a26704ec6344f2b9e561df2898d117065944be1c08394a25b189c7a78d80898714d426150478c4a411a503ca07042a28c2440c3d5110144ae16f8ff09bdb12546f64e0d9c1a418a894c7a70f59449e25785789f031bac2998f80a24b02f42b351239b5a3c9a724c4b71c91448625f84af01a1431e10a90c69e233c442d0511f8d761a5c3f9c5930fe544766f18f68956f145c55b50c3a18600ca40bc81709e5446e81b8f68901b1a844065119826a0d22848c6f12121445e10f82290065365e35f8d96a1f3186423d50c189a23cd2819c7930e31017e159805e9f2f1a9c8194327860e0c9a68ec6c51a3a3e1247dc5250a2e23ea7aacf970fc51de618b90c11a950c9e2bf84cb0dfa1f0c3bc8f5509ca0c9a572c253069d2b8657090f915c9445618381230649444e6f18f84a223113c23a510f841e0cb281ed03d0ef91366018802d09b11df62bf85f4851708543be828a8edb1db43e65109a0fe3e347c24fa5842a3e92834c2df1a1e44241ca44ad895a41a2886c053025d442e05e8564a2131c1c3c7510786f6099465e4d9b889e366a882c4d10d2d440e31390caa203113c23950ff889e0f3c23950fd8c4e418a78dc36b1e360d9a87dc2df0cb943e63128ae2858f0b1c1b250f790021f3c2dd50f583ee00543b18266a1e7189c32d50f185be1c12877c3d90b5d2a6654c890e91e7148429288f29ea33d443634a998a462a62384c70909cd43b624a8564a1d743641b24a89a1d6145c2908a88a1d72a6428a8ab4a1d30c1c11a50e78d421a9c3518a60a1cb160431285f4a1c71a9c3528a0ca1c30d2436050df86ce0da404b90d8a1bb025404b8368a1b702f42af50d9863a0c7c01950d78d4e1a9451b50d588f203bc26450d385be0e52868c2c704f1433e3508d909ed3189c80c4f2d8b0218cc7968f68a10b1af48424ff19fe21b8a866c3831a95432e7a78dfa8efb1df43b450879e520e0c84350c9842a1a84863d0931bf53c4633c8f10a18b186c7784ae98b022ba2861c6bd0b2a1a5a860c20506c9429618b90a5021a0daa85fc36b06ce42f61688278a17742dc2d050b98d260d9285bcd1d0d8942d635d8696a16709142ca820ca1630c5c1c58364a15f1a6418b86b90d2d407e30d901e8e0b1c1436350ad8c460b6c33a4e79870239e27accf591f6d42ae0919050a15301741f050a78c661aa43705033860e40ca83cc24920f1429618b836b20ea069a851c6b9069542761f6851b213942863e985b8a13b4274364509f8f661fe284ec8010f9e16e284dc2150afa3e3e7c7907ea13315f43518d1ea12f0c1c35886fca12b160431990469b170dec6c550938ff61dec191867d1a3d424617f83a8a11f0c5c846c6bd069d422e09188b8a11317a449f5087840a352a3d2c2ff0f490bbe18082eea10b09241a550838d461b1a840c21520ff0c1c1914fcb87923f2a83ec36f02652abe28b8aae9b5336a42f9507b86de0c5c1c18366a0f31af46a54869804621a253bc6a514ed0f2e1e5859aa0ef0c5c79a4e0d9c1a206283ac317071a0d92839c0a7055541c635a85d295470ddc5515051a0a21b22837c0cd071d41b61bb81329123008c448506b805e007c0974ad58c662b52834c4bb01a1419e34c86eb0dbd419626880329c0f381c36250638d5a0e0437142358b021a8c11a4c5d8d4631747d85061a0ae40de81b881289a7134c019505f8c5a367282ec34d20b7)) (q (ReplayFast.packedGroup 6 0x48fe1b9829105960dac0e080d0a47b0dcc91d826d21d548ee01981a521bd48e604b80991d0d48de1bc8223054d1db634d86850d061a642f682570ba5168e1488dc8851b0a343b685a29463125c73a491d8d321a7448e8a309ebb03c47ae52359e4e16ec107823304c548ce20a8b6ea46308cc2dd50138ba617b2789c7c51e26404a917c0e101be2e620a0c101028107f60fa81fd064537a63538de920fd48b633e83229c7b38f48df522b84e23ca26d6cdad0b3d48a617683a8a44f15540685005842a4012912c2570751488e8668f32a443107420f8bb8a43f07d490ec2b50479486e38792198e363b5a90bc4810949485671e80789dab036c76a91bea42706d48b94ecb81c23b2a908cba1081e2e8a776c6a71dd9483e0de81eca41b0144725520b8d36392a486c52512194826091894ea40f149447e491d82462472902c6d3098a07842bc43538d7a0d4a889d1131e393d462c086251ea1480e16d91aaa40313f46a74545879215142324c9d842a3c425f1cbe3082e32728ffc0df1c21457e8af8032a33b12748ce518183864602184c309064947f61c982b71aa147ee8ef8e10902f1afc0a785108dcb1aac40b86e4a3f33ee429090b6a3ef053c0ca51f58c4e17d23bac49d0ee938c62418e30a3e71d5438d875aa3e312f42394919957e146448c51ef88b60f3237cc4890df147b606a80768e5f06bc072872ea3d7127432751e9891a101a3bac2d90ca107560ea87490ee93ffe7ff817302ce31a28f3c73f03390426084813ea3cb04240ce51e38f1212928f0c5ad1f4d477e70d82e2a3bb109c3f651db877212141f951d9806e01d28ebc1c702b51d860fb827d0ec1369604782b304fa36928eaccad0676335a8e9c5eb1fad474637585789a4b071c69251cf81ca074a0dfc113037d4736026812e83df03c40f7449382b6056405c801b010d102624983c30811472e20984a4867f018c032833ea3933f5c1314e638c36398a8e3c10b02b1460e1b78ea9197a38dc1d45093829e065a788d0930cee3c42849d0930d8d400e06f900300ed431e23f84a69f4f01741184d31a2ba00cc092832e9a571a8c31986e08fb71f6c37249f9951a27e2548c69d230504ce30981329323196c7d3859e8f9325bc4c887c91522471c4da85e7136626bc36e86d50c5a34ac16d82f1125a187430989ad1362431c6984d2b87520dec81888151a56178c4d651c7952226bc4c8861920c226ca548c9910c3225bc4c887c91521431e3e291cb1f092a464d985db152218744d64a91936a1a8436e86d51bf61fe468990c7125a0bc430a83a9152226c2863c9b50d42431c8e447c992de083c30e89ad0f9226bc2ed89b50d42347c2bf861313611f2636e86d51f5e26cc3e491c58bce26d27d7c62d1e4e42843e2837b0fca3eba3e4cf270f9220046fd486d8c5a21b4793438987120e9a8e1c37b04660d2a8d7c7cf10293b4e1ba8eb69a5718b42be87c90f9e1c1c2cf8f9f0cb610342f58980932325bc4c887fb10021fe43e287071a2634ac2ed86ed135e178c4d68ed30bce26cc31690311e4e19741bd82db07520ddc8e64ed393221fec2f189ad0bb626bc3e291ae9a5734ac4d685e113663b4c31685d7135d3b4e4b78991238626d26f5c22b1d6d34ae4b789b513221fe46898deb203226d43508d2b136624b4863894513221fe468986230c4e18b44d889af0b223b3c3039179040609dc02c86e5109621241bd8c2b021a00cc231899e9bd725bc69589b3136a26443fc8d1310021fec3e2837705e237ac76985411361470e3fc8d1320313b4e31391aa9bd7083c2d08f850af626c47748623203134ae4da86a10de20bfc695892d06ee3eb44a28ed3041e37ac1d483070706256a769c9b51a5624b41bb82ff10922a8c15380a506ee1bc476983a906f63ed468a84b10c46407a7d6c223040534ae4da86f10d42431c77f89449323470c4d98dfb136a176c2f185eb135e26b44c0857d0c5a264416d82610cba1f943f387c50fa6167c7cf83cf07c610442068fad17f2124469549919bf626d42f189ad132247148e6836f238d473649691cb842a47261018944a38b47144d991c38bce470a8e2d1c5135e083c3168dfb136a1bb42f189ad1e4e42843e2837b0fca197416d836f075147162ed91c293230ddc17891c5135a264410791c3238f176c37689af07520dec85085e7136542868188de31e4d26468e289ad05e20ddc1578dfb136a176c37689af07520ec4354857d06f603ac0dd81e91efa26442f385eb13662604818862d07da428440951c58bc6470e6fd89b4a35715fc3e487d5235616821d6c37705f21bc41d651c180ba45d2718c0e71c6138960308e249fbb12042768fdc859f025c16780d0a37f12141dc83f0a37b109c76151bb82263c921d0c3a1073a1b7a7d1c6011f4546e6659833b19b946de06f8076a36b177443851b38b223ba2266c101099a13ca43ec2390b7521ae43e838110d546c635f889489e3132c27851af841e3c9a8d6c06d00d61a4c345834ea3571df41078265054d3b9e1b98ee69dd31854774482786f2361a37fc1f50dfe209a7f9c3771fe50fa635483e89eef12047bb51a982c246a281dc621207520ae0e4882a8a830dcc2a04fb38c263eca7a0c0d71e8145e61b8917882f7042c0bd519f8d721bac8cf4e1d82ca387231fc0910c7d372e0318dca99eb) (ReplayFast.packedGroup 6 0x104c2078c0095f32be45ff841d083230125ffccfd083e2ffa57ccaf919fd40468088ceaa62b187425b83db08e54bce37692f282eb04ec0ba50738c420d8c83990d89f2b1a6c7ca4c4b87da312a645c6591915356e0de8d5aa627188c8a7531182ae467c0ae530f889e12dc2394f4f9e9e1b1a986c62d1a294c2e0af92e4a26709241a450078c5a1aa47aa41398d6a1b4209bc139026e36ea7ffc69b200d341628f9132980f15f42dc4af9980e341257bc3770de23ffa579c3e100ae11da578caf115e618cc57b4af18c4e18b45784af595ea2bec3128af8a043022c03080d5204136c62488db0a613160431985baa60f06bc40653058a4a241a981c60b0c0a4c061698652a5ff1bcc77f4f559eaa196a4c8c62d132123c629085250a2e23c26fbc08f1bed4bf602d83e0a5f709dc10652f998fa316c0b38be6a5ef098c16a824ca5eb07041c752f386ea4bc6196868f0da14bbe1c183171ded4a7e0ef92e88c23184494f52358afa204440987c50fa648d256bc21515ad48b610a87c50ef648b42d052eda5821a4477c4e858ba23a12975c501037d4ba617e83b08fd712043f552e7835a074a95fc50123ad1a062be86af0d013ece2c592c10c3a4a7c7d981ff00aa0a5495f4c4b8d5e1ee43d98c4a9e97121c7a552e580b641ac1f052e3813609fc60d52e1878a100296fc01d005a04aa72ac0bb1ca94b7602d8e8ca5b7015c74652d98de63efa96ac6270ef93b462088ed0a0134a9424090089da33b448df4fa181223e82861c061056a370a832c2431b2d405e08890649f830c3c54890c29f770bec11692c89e0b04340db81a69d330f1420243fb8a5e0fea6bcc613202d346e3418d1a95b7166496047418086035c3a04ad98c2a09c41b982ac95af1f143bd8fbb0b412b5630c8f0495a72b6456a8ad6955b0e0c83d811306992a5683f8d7920c529563228e9892130de48ae833291370dd419a489986ea3b4c02c8d868cef0c3c093833087fb1a9435186a70d421a7c44c8ad3155a295456d889b0cee24240a7852d049234642888d97069215541fe8ae700fe4b640cb8f4d04c519de29286a10d462b6c2ee86a125aa2b6433b8a9507aa3f020bac6cb02ea1cec40152d980b2013c0ca52d7861e365a96ac6a10d46175c56d51a18c424682969c37904463ada968c123129914662928518956b1b5436e83a88a33146455a52cf896e11ea966cc67188a058c5fc490f86de0eaa47dc8fb121d46668cc92cd185205c45eb52cd82d605945e94d5b9ab61592912c68d0d2a0d32851c3ed0b7d3ffe17c83a8980f2a6420d8c069cd31bb491290a2932315f44c84bdd9ffe2f72142c2851cd20c8a8d0c69d23414b2e312865aa593187c2d752c78afe3e5a962c1c90ac94b0e30a82710c154b0622f8eb0a57f02a405d80ef1ade09e295ec6d508e6377c23c52bb836e4adc8bc52b982be04b47fa52b7821a069a950c0e325414ad6080833b0dfd19a6166866906054ace1ba8d869e970edc7a552b180ae45d2957c5ab0ca6125c30552ad88b24a52955c31106614aa62e38f5ea54f060c0ab528185664a02952c41500ed1d4610d87510e294a8e03780d10056100a950c2b90e51391e24081ad02d2104c2768e47001a49b2723c169082606b4276902c868b12042068e46840f081c1a2824ca53f162c2d7529d835e38fa0a2c0f90cc612440a24c038776300a94dc2cd1c89157e24785690abd0906120813ea5330cec11d52979fc209e294ac6131d9d4a4e38b87890fed472e24091caa523171c798528f81ba05cc03a528d8eba36fc3cf870d07e6001c03c502da05a0fc2945c6ef0af1396600f80869bdf103474d4db18cd21322120cdb11c2505162228e58801f07140ae400b88fe0edc2294009836a018c19d80090e5237bc3ab800f04810026004800b0289413632c904ca2c304548b052898cb20b92943c1af056e1f02942c08f057a1ca26d7c23b1b5e384a79ccdd51e714a0e0e381568f3b003c11d43f587ea16dc3ce8dab1fb501de0708076a50309f41724545892a1512680c0e70586105437c47dd84fa1f72605c50d08010fd62db83b509120fd20eacdcf072606bc0ea45c581ce120c32c84a88b8317142e04c0388561ce254cca99180610546804a99881a104460548f391e62a6293fc32d1b0e01640954c5980aa11ea5eecc8917ba05ac62c527d9a22296a935c37324d549ee4588123124149e60d684ed0285495604792549e77035479d527780a604c293ad0c70be21eb43d38452a4e7016c098402980520ab2938c0e1083e12ac70f8074a417015c905526f834630aa936cdcd205a00441f8526b9abe07041b252699186048c4a45055a0aa2542933c20f0a8141c62c89070a4cb463c068526381ea468a930c01d00620f826b1c05b1ac5497e04c80971d09497604c8097012a0db434a854c90973e2442552598b223ac27f9c61f1fe500a600c802924b1496e0738760a4b30bd4118518f8186463a92bc093012e1b5436b82aca4ab0af46e5525386de324274ec6151d3949463108ef0a49f3a7c304524d82c630fa7d0c4851f41492e04b8095062e357a924c18b0255491e3788efe9f27030c0608099012e3e4a922c79f0e5d3b7e1bb8ede86d3025c04a837306d1490e1b783689e1b025c04a83711e19490604c8093096e11da75ecf151d7a11da85bd0b71f6d)))) (q (q (q (ReplayFast.packedGroup 6 0x5c1754ea3802e3b62721c0171c85391600b8ea29a9b005c7534c2f802e39123ffc0170ffd034600b80d08967005c2594033802e00ca56ac3710d3a2b52615cc9d127d22ae24f8d0e914f15f43579122912b0f9444a80a8914712f430c85791bda03ac7e783e5112b007c6a6488b8c4241b2421c09b2221198638392030cb9183e2c5869b1af2183c34686611085183e00b845f0b163ac413b8ef910e2183c1ad83df07b248ea307c0171df2068c22f860f213a35bc260933114aa09d43044871802e3be40d2845f0c1e0d8474286091d461304437c0a308ed217613890b92585213642683611df12136309845f258218242c88e8a9087005c91c858b1c56210c7d948498fca43ea421d2c107be09dc1ac8c8a906324fc10a89828ba3005c2e848259be21ea240ec1250a3f005c89840b7802e087c88b8597191501ae309847680d3042c0ab4023a2c2055a00bc8430bd6005a010c581208d005e011881d0046008400b812b016e01ac03491991cae3fea0bac51f02e9008e424802304ba080c617889486470dd4037c6f303c60eaa011c84906462174011884280db187497f402380461bcc1ba806f00da01ac03485e50bba098c44588310762083c615832f0d2a1a3c71088250d8a1fec3e2884c90a7184c97f48318d3e3fac418484d909a3c9c42948318d4e1a8c8da432390622174421832300da01ac034886f0692098c2f4837b0bca17741078f11114e22ac98688a290df01b403482630bca1774107886f213221c2191c85d0d4e1b1c3fd877b060e40a41914c2b8046008400b86f3026204ac1ba8f98912b008c035806903c6063a448c6150c0d223630c92469117008c035806903c614d40cb48258a4a145c41248898c4a43ea443c48107e121d601b8e7090d71a8c3128f4e907318841574025815601d2011c02310ba009441c881c907f04ac8bc4839909220fc421806d00d601a429a81970396222c4358517111231a4659833b107121ae42185352666221c034806b032e21d4446886b112922361bd854f1e0a30aa43ac1cb107e1e347768874911701a40358843109214d40cb81cb110e20fc03683491fd60dec444878d2361222628b8eee910f01ac93c4869a37231a2012c15f004a3fdc7fd402582be0092011c02300d601b457c91ad215d008e2f385e310d217ac41f806911221ab4011888d110e222c83188150e0e197416d85db246a2222445c06f00da188c3168627111241c444548918bd62242434c5eb10d14ce62be83ed0b3e3c8c7cf5337841e080a87bc57d21ed4cd634a84d704ee0daa999c06900d606520e7c253202505e60e78e0701be05e2998c4b109824992936ce5d1b9140be04a902ea05b40b461080e7183940b606c80db198d3ff636986db0761305e13e8c1694eb3ff453a400da4da00348164d17812a345c64592b697db120c5f65255820249528ecc37306c9457e35291d891f744148af45198a3223ea6ebc0670912375a62fcc610726317a645c69709af135c64544d387f613442694c8b89aa00ca640cc8b19012a4667d865919910f261e48a90a65f1884967532d837607b2681c481090611fc6815255836a4952995c1bd0af116be5ef92730b5d17d636387fb0fae3d3c13e85f48ec31a8c31290831ea242647a788010ec21c1c073865a9ea31a8c7a84497a586125c774526785b6499a994c1e101f94c9e263867498eb0e4c3af4c5788523c5262acc55035606c462b4c5598ea3152120c16b048149369268bf0a64b058c8104737836a0cec39b91a69c2f025c70b4dc381be018415c84891b854c8e05c80cd09913b861b783649b2b365477090e48c1b165c231860ca5a34b4446353218906413298fd0d91e354c761eb916aa63735540845319807203740b68072a593023c159872895eb03ec264434599f6326467b8ced068a32ca578caf115e938e680a8e39237d0f9623b83e508e5462611392c884df09bc2cc9188a62f0204131530988be4a52726c31b1c99424e042852f21253fbe33c8feea54f1bdc3a6821a9b7336e48d4529981260a923c6c3970f1a37ea93cc017004201a493c502ba2da40aa904d2090e8d3a0602e8e80a4f304c40ca4225843a089401952098e6a04226d4d20911911b9e6d486e6a40b344c6be42bd85820af465251f183ea47cc8d351ed822a003a8ecc6a70d42294a0e9c1ab03a51aee354930887f71aec1fd4aad86362ab28d3c2c12531391e0728e46a2e305a493c5015890a40526d8c0fb1b6104e637681389bdf12046f7466981f619a28b1c1b9254d427630c91f09f4703548ec4e6385f2398a763c03723d9387629a92049bcb125c7d142cf80da0b3a5e8c6c317a123de30d88f697db038c5f64dd180d2469a6bfc1011c3933f618d916299eb1a9484e4cf381b23742616c47d19e901ee0b9807a97a31a845e848f786ee45c2478c8f111ed1fb66a787ed08ed182e302860b09363792602c0591afd074e06b81d2821306c408447e18af21f7e36a84728f3b1cd43ab879d1d8d1d7613f87de8b8b018c0da872c868b17141a28c228b8b07d40f88dbf0e1a01049528bfb23e60984664434583ea07c43ae879f0b6e0d1467285c508d633ca2e2c1f503e21d743c483b90fc2171466447e18b6e3f6c3ae879f0fc209845fd4c018a9235325ffc2d30c023b9257cc68d18592a6657c8a99082e) (ReplayFast.packedGroup 6 0x1be27ddceaf1f750da61b490d89fa3437483640218d5e00827e0c5dd070e04b4361853f188e175c7e38e01246a4dbc3654f5b927a25349b38950997b1bbc8624a6580b63a8218ad1c702b20c5477d49fd8c4202947e843879f5a0e1a480cdfb237220021c3c5d70bb2240465e8901061e1af4124834b069e07141c3869d13fa055c856810b0af63bf41078903227a42ec4de46fd8afe3d6426d86fc92030e1c53289bd0bba3a748fc89ca870f0e1c4808cbd84063c341b88d87043e0c3c35e8249063619dc34e8fc10fe6345c85f490192020e1a4fec30f0d7a09241a7869d02a2277e8608f0d26d5240618786bd04920d2c1a781c51e1a0dc4101929b10870c3c35e8249069e1a740a890c11ec90e1e2ee8e9d2476457c421890106ea3c3444d8245006200bc1888203070e42fc10781a7208e3d6c4d649019202457c101820f0a421b1440087f9100a1c1c68987911ed225847ad89fc9203457c101820f0a421b143fd87c5139e3e144e04843a476177474e8901108641cc8af86c52362258440087070c4e441c51c90fb13bd27f64fe914d14f5210e74e890126d90a2668782df093e0e541bd8cbd04ca3b7442182889203457c28d8527120e23f448091071bf54dbe9b787faa477177474e8f0d1ace14849b68d810ff61f149b891b19b0220143c886a12476441c49991b112e945368a68d0ea47736044028791247627f48d88a7aa6db259c35386c50ff61f149b689c0a6e325847dc895ca6df1f147dc536d9f72273a955c3110d3a3a3496e822925554dae1b8851ea4774d9c4b851f58c4e3d3a896c6a70d8a200438387fb0fae34742bf8627225a47be91d91f4a29b44bc32c914c9a63384c23f8e82848b3fac698420d848a08321fbc59307ee0f5c26a91eea6d327049b3c627229934c6698802d0a3d4d9636a86d7054d4d8e319914c915f22bc77188a8945b28b44a5481d86e220748bc536183c60c8c9afd049038a065a44dc229024e226a106c26d0419380e3798e02a6bb145c4c9535b8de6078c72449038a2e14944814f038a6a3c0a9acc51712ad4d5e0f18198a6ab0ddc1788f98a6a706640858196a6a30dcc78d4651892219429a7c2b520054d36933869523013d360968fc7188d067e1b9802f003641b47a6826b033e03429a4c6a326914d2e1888f2c9217149448552f586220dc4101916125ea35aa8b0c31106e2080c7728364870f032c13c838686270c4c8b04387870e32f29a4c6a50d4e29329a3c58126874d0c44e514181960e1c8a0534595aa26027c8c6a7060e3e429a1c4dd1f2d4d060859282a67f455c095510580660bec882533d87060e9a99dc40908e54cd618b8f2c9a9b078c7cc83ab1a9a15e2999c1db031d4cc60a5838d06914c7e2048474a3231afc8c84c8997f6311c0b68c888b1b16348155305892a0f9297fc4c109620342974c0bd019a07b26b9cd7322ad481e28b920691ff149428b88fea5bf0bd42a052dba2160f9296ac36f07064242960c0b9017a158a885c0b922154ac61c5838d01a14a6e187815702160cba93cc56524cf070c2a6526598ce059c5fc524388e64b6c23b4a8b8a2e2a2a46cc5170a4a236291ec517260946d60e480d0a26312cc89880d0a0bb0c5c1c1905d20f546361eb847283cb079417e83a6921f0e0c4874fc18d7a092418d869d0cee3f0218dc31b2319447e1c19078a16b051c0ca50ad99fa45ba33bc2290ced209e57388fa8fff0de418788270ffe0cb274fd063215a44ba6b3d1790622359c10f82291f5a1a7480b8e9f223e164409290729d3f405c85a44d189a2447a74ece9f131a3a744c1893f2192249a74fce9f236a1fec4c1923d2469411e2a886f31e1a0c441b78d671ad6068c823923f83ca4ba2883c7f91a261fec3eb92d5220e3c7291ec3110f8a359c1078f85130d41ce188836f1ace08a46b591791dc304340954e9fa46a184c97f89809d3b26244c691b51002260c91a836f1d3a18848dc89869d3b2004383923d130a09c417b861506de46cc74e86230c8e192474f865d1d52117416d8ee120e6490a91ec8010e0e1fec3e2862d1e4e499c32e523ba4b6196a91ac955131a25a4902cdfb240a1fe2913c1e31f89480e0f183a69f331bcc7cc51c18b224b028dcc6270cc146d63638dfb0d4e29228d8c2df225d46b6323864901a1467617482f301a134d605d8d34a30706e40ad517f817a03340f351758732098a8b4c0a908e9458696f83329c830bf4720515d9316145c4be513183ca15e200bc0172669385e00b8e16a05f005c8174d17802e345a645c0171915135e00b84d691f7005c47d44d3802e134a602c0171809089600b8224a247005c98f460b802e182a839c01720e50bbe00b82ee9d0b005c7424909802e24227ddc0171f75405e00b90168fe7005c3f9511f802e447a7e0c0171f81295600b8a54a243005c9584f39802e3ce288bc0172381444600b929aa1d7005c91f50df802e489a86cc017247942e600b9168a15f005c91d42fb802e0bea838c01724c9390600b8e40a0db005c8755047802e460a698c0171a6140a600b919c9ff7005c8ba4ff7802e45fa754c0171d513fae00b915c9f6b005c8904ae7802e2b9a256c01709593d9600b91169ea7005c86c4f4d802e437a7a2c0171f6938de00b8e369ddf005c7b24eed802e3d1276cc0171ea53a9e00b8f4c85d7)) (q (ReplayFast.packedGroup 6 0x187c6bb46358a4a017a30fc4e31eb108661ca80e50c5618a409bc37f1ced01de44791e30e5d017e03b813700be05d62a78958826f256c03bc17500ee086409b83870d4e1b143fc8d131396273c81a89c285130ed4804421980ee05d410c86a70d8a20143c887f91a261bbc30c84bd1d3e273a10cc077136104de3538077026e1b12108cd73025505d64ba80778d4e01dc1c382890d8a2004383821102ea08649b389c9111224e2109cf6912f508461448077070e084c30f817504324d9c4e48d95042221aa0bac05f12de153c4b64077842618dc0ba82890bae1a9c36287f91a26200438387fb0ef601dc9b389c90c6a222449041758c6e1a9c36288010f9e1fec3bd8213044e175c1b981750cc24d9c4e485e5239519869688d77129918de35386c50ff61dec49e88b71aed18d61838d77222a137411a891a80ef0b846bb911509ba01da170ca2d20c628ca144c5e104271a9c10982e10d8a200438382890c6e0e1c4b889bd125e22244dc42898d4e0b8436288050f22200438387fb0fae1d9c3e282131f6e0f3c31a83ef1eb60e1c10c9367051224e231ac63505c30b8431b83870e7625c2170c6a705c247e42f4934485c31a9c36287fb0f8a3ee41f79088842719841c382e104261cee4dc93631381198617086379a221fec3bd8fc71aee251a170c2131a2220041b986a723f218dc1c387630bd21884170463787de344435391f910020dcc49f86210bd2253433086250bba25221f7cd110ff21a9c171421392e20dcc35383ef070e18d417a861b0bd21b143fd88010f8a46ac7dc82128c6b25dc896897a82eb17a40ba43ef8d4e1b143fc893d05c70c1c37e42e184324d9c71686608433274c9b189c4842729a4536417585ea186c8e4405f80be258402f899700be23141098387269205d2109c05f12c2017c36581378ff61dec09b417987aa139a09bc94b1bfe35da02fc21900be0b8409b838726921b14400870702f2084c2f088b126921b1440087cf23d9084e0bc8137070e4d2436288010f9e1fec3eb82e100be187c2f091ed1482291443590e504230b6c132923682f304dc1c393490d8a1fe43dc87fb0f8a0b8402f89551f72292c6c48a58826f0b8402f82190d96200438386350bae17849a4876105c622c40bc8a1111c604dc85541798d9620043e7802114c2278209bc4cb0d96200c39d87f90f7220043e787fb0f6a2844471887314ba278c091858107de33d41f68211042605e4273863717b60f4409b48b19482276c4448a448ec3175c2f082270d9620043e7934923da497452046358d86017c31a8fc10bd918d6361853f0bb24d2431a433989961a9c19c42e18ec20b8443ec22b04050b863b0838705c21b0c02f85ec8ec30b8410c8d1110021c1c3e786a70d86017c29f87610bae04b462392d124d2222491a927a8ec31b0c02f853f0d4e18d2170c5e10ec21a9c02f934523f20b823b1c7f91a261fec3eb898d269626123b0c6a70d86017c29f85e10c6b04b47a68c4723f20de6845893e85c32b544d6405f8432017c170838726921b1440087070bd20de44af89231112258a1bcc5e905c20e1c9a486c51002017c1bc86210bca257c4b1823712b90b8e5278a4d11122772170c5e900be04b47e088b512c6257c49d8625024605de2d58c4880bf017c45d805f043205dc2f485e5070e3444400870705c226544cc888912510b861bc8621133226544c982378c4a19820bbc05f1a221fec3bd91151281017e10c805f070e05dc2f485e51a22200438386a7118e230c46088891ea221ac68e88b104ca0b6c1078e6082ef1a9c0bac13b1a221fe43dc84cb09e5017e265805f0bba17940ba88db258e244a0bac5811f2e22ca03bc91721d2237202fc5e90432177468887fb0ef64454205894d129204ec68888030e76200438387cf0d4e160443e83ef11123d44312886b259616ec1708065046e017c13381cd0ec605d40bb8df1007201da10cd0d70d8a1fec3e28761043228d47dc8a390bae28d451b90d70d8a20043e78a3b0042178451e42198d86435c36287fb0ec214fc3e282190bb2175c74e82e30c6a3ee453742e39f7223aa10cc6c321ae1b143fd87610a7e200438387cf0f8a239c5338a711f7229bc17183210456178453982191931239e86b86c50ec21fe43dc88010f9e23a447688e709960ce62c0823507da16f419c8bda91d31d84361853f0c6b18d42498d048ec317742f485e512e625dc3b0897085c723a47c88a168433160443e8f510c4a21ac96581f70bea039c1718c39043118d6682815b238e06e464443ef8b0218d41f785b890fb160431b887ca4bb472c522523b949632744ee4a618d8a200438390fb0c4e298291ac2272395472615382af1a1a47228fdc9bd126a48b44a651ed92c6255c010895ea39716047a8862510d609942dd82db054a08cc8e4481d862220720cfc027033d16362c4858c9acf3c346b351b18dde4c9a3aec0d50eb9453607291ca8fd703743f5513d897a43e242ec37310b9441e3768edea1d70d0c8f6413780c604da86ec0652569436623f92748dff019437f4fa180ce3e82861c0df21854316187927ea1830ae499050bb812643aa6bfc0391afd402620a90089da300f47684df3807637ca857c2db25c541b6071928680130b0400441d581c6075248cd25d215d23fe47f8918a08f037c8fd46f98586) (ReplayFast.packedGroup 6 0x32fa2c3c58717f2104c5fa4587882e3de22c2c1f523e6487226dc6270c4a2b0212dc25b09b5155631386330a2a2af21f7c3ef19c9136e7d6907289431884693432f953e2aa2191c1bd03d1096e19784a104b60c8c26d85d706f60dd44cd89d5137e132c31386ab0dc61cec40844db80da17b2250c9d104b70dd47cc86f3233e14dc978825b26c10cbe4da83750dda136c6ba92f302721a3c2d5832f09422b8467d8bfd1302107420b8ce7226e33ba26dc6ed06ea136a26ec6250e05136e6bd820303123682251d00b081a2fca1e9c09908e90ce64a583d306710cb6196832f00b234ea1edc2cd0c9d0f4e2f589cc867325d419c83d3139a144c1ba86ed1efa35d46c192f30d1e0cbc2509361152e145455843d3939a0f4c1ed44a1830e3e0a1f7cbfb082233b21edc3751aea1a3c197812725e61bb40af929f1e3e0974129825f043e02a466483a919662fec6118e23217a33021e9c53713610cfe1ea84cb1b590ce64ba89cd05c30b844d8433394ca0cd218ac89f154d0b864e585db0b563ab41708315132e258446289cf138604ec3168c6a85c30dd476992b3061e1ae4862810b15c908b684f86c68433021425b822c84271f143eb8fb721fe44d20bac6a1026f189c2fa41219e6a1fcc85c405f82422584090821302ea04844a981370426017c0af833307b60b844b1883b26b2255c41b892312aa1a9416f8c351e9e381c38284a1094618ac10c4333824204dc19993590d9620042f285d70f9e47b44aa4333826e1a6c65e821285c3178409bc121042605d4090895d0afe04dc8af93371a3d04de09b812112b904de090821302ea084c090805f05c204dc3fd88050f8a1e447db83cf07aa255429a8085096e11342f485dd08121f840e5895312460e6c8fd43319b2602a425f857885c3048417086a512ad0b8609082130c4209ec2bf86c71eb2347c3fd87f9079e01243eb83d507a61bf449d883712aa0c2c9878338846b0cb419886dd0dae049c9678fcf1c9108b622686210bba4cea10cc1af1ced084e090895a833f083c78841378d8e1a9491d90e2824304dc35381210d8e1fe46898d7d139d04de4ba812180be08d4109819f045a0b840af887d0d4e1b1c3fc8d130ff61d9c09090fd127204dc7858218824313a4090894c85c3084c0cf86a70d8e1fe468983330ff60cfc8a184da845b017c1b983ef045a08d4109819f07de137435386c70ff2344c17090fd09bf153c4d542e180be057c11a8213033e0fbc35386c70ff2344c27481210bae0b82090c6a70d8e20143c887f90f0a344c3fd877b1aee048442d89d3070244bc3c69063067a18ec31c80c489bb1a6c36186f524a10fbe7d6819f04260cce35386c70ff2344c199833f937a43f44e043338d4e1b1c3fc86fd22860c1c7ad419f8bc2067a171c09701260ab20cfc23500be067c1f782e30d4e1b1c3fd87c5066626b20cfc05f046a186419f852d197a3f1437784bd0a9e1a242ab82f50aaa078433a8dc526a2067c0d3433f9f5a0b8e4a282e31359084e19f887d04250fbe29686ef0a9e228a19fc9710d4e084c36387fb0f8a0cce99b8f84845b3abc1168127024a3eec1ec8244845b08b43108333067e1a4c877433f845a3abc19989090d2640ea109c33f0d4e1b1c3fc8d13042625da19fc33f0c3208d402f896f0a5a3f1425e854f03c222546f6433f8bc208d41b9861900be00a44b7852d1f8a1bbc25e81db0aaa0bac33a8623229e25ea014c61b012e024c01482aa846b017c361823507de0cfc26e8fad07b614848ae44dd87de1a9c28b84df1eb2264a19fc6c3067e1a9c8a18aae87df08d443e82350d4e18d436387fb07de200c26dc371216e136c39d43ef87de2b5411a43ef846a21f435389ad266e347219ccee3226a3b7415f90f4846b0fbc11a84dd0672148428b8a1e8673175419c44dd846a1a9c36387fb0ef613846bb433f8bca2a2211ac3ef046a175c19cc6a70d8e1fe43dc88010f9e17944a0893f0672252211ac3ef0ec618d402f815f0c3e0cfc1ed85d70d4e1b1c3fd877b1aee37a411a81370c510f6e30e85350baa0f6c98a84b7259e10246e4844c867f1a9c36387fb0ef635dc6f4827b0bae08d609080450d4e1b1c3fc8785060e0cfc2ce84dd1f2e08d42c2858710aa4a9a314c6a70d8e1fe43dc88010f9e26644c48339138904de35386c70ff21e14183833f100a1e4440087070ff61d9c785839b21f60b7c68780e50c5618a409b87048ec725141f786a70d8e1fec3bd8d770ff2175c4d7858109ba425a30fc5e107df0fbc30f87630a2e28923b1c6a72285187e30f935c8987148454543ef8c6a017c3b183ef128e1a9c36387fb216e0f3c7ad87d70d4e1bbc25e8619213a113c89a86230cea0b6c70381cb098647e449f43ef87de1fbc401d36913791fbe35386c7100a1e443fc8d130dde12f430c8e9f13811d8e4a283ef1359086635386c7100a1e444008707124220bc1cd90fb05be0864687476185de19d2330c0b501820c0a31ac6610bca175c35386c70ff21ee440087cf0c691cee2bf87c50fde3e14182910e8cc325c42bf86610d4e1b1c68f87fb12d6083c35384cb0fde0c141b8832c8cc31a9c36387fb12e23d64272866085c71a9c36382e30ff11986411893c8c6b25a44b5833912e5017e02f86350a2e22fc45d854f117918de28b88ba8c3f1a9c36387fb0ef6))) (q (q (ReplayFast.packedGroup 6 0x264c1f689b88c530144043406b86e201aa306c117118d172e7fd84768b270fb428e8cec8ab3452c8244555893a4c0a26dcd5709b5142e8be92da89b7498c2bc42e7819e41ba166c57d0b723c8c2d04223817602f432941a7859a0c0a035c1890d3a18344738f0d1f5a2074447806b07764af40d38e2b25ea02ec0548475096e172a0d3c3110d3a3c34306881d00d60f147d68189034e199497a80cb0a1615620d3c06b1e1a183440e83110d3a126c8c08f570ac901ae4478f0d0c1a207401782030622239c0c4806b15aa23a43f781a702ba23b4484890b0cca0b9c25b822285cf21f47d68189121202a4786881d09aa080c10785930dd6176c368825f04a60974345869f032e0f3415183cf0c520c4c17385550a2a2b2c26d8ac68aab155428a8abb0c5a2b0a314c6290d821c0c3f288110dc22a9c5508a6d13ea222455447038f8a16944c146c18d82104c20f8c088d83303420b8d068c53342c6848c0f184e340c20a88748b27062402f887d0bda0624786881d09aa080c107803110fa3eb42c98703079a1a7c1e7825f04ba22fc0cb881105461b04314812713a2189c8c54629939a27443138aab150e282416f86289217371470b8364921302040f0819691db01ac447860d03122b54101820f10fa3eb4473869d0a6a14dc2b4856b1c56017c97a80bb015211d41e792ab139a1a7c45f88110d822744475c62713a91b0637086c0917f1f142d289be8fdf062430683111e1a2074447806b15aa45e47d6869d019603346cf92f50c2619942cb847926060efc2e046c195f62a1c5778a0915560b7c440406b9e1a183440e8fad0622062403591810ab31594067849d0cca4bd2035c88f1e1a183440e803122f2239c0c4901700d617ac1eb83cd0b2e1fba035cf0d0c1a239c40e802f06223eb40c486c10d161adc03580812302069c2ac90710fde09d445f406b831218344738fad1e1a2074360888f11d6143c0cb8d351f9e0a8c03592f491d73c34306881d0312239c7d684ff0d81223e786860d103a00bc7d6831111ce0624122845b25ea032c0d346c19e1a45e4018901706221a747e58dd50d2e4af42cb92f501761b7c05486191a6e223a2e5c3110d3a3c34306881d078a00bc0c485cb0d823ab420391810aa2069a360c6c111d3155c2a781a690db0b7c43648e784523db2306c1890622080c11491810c19226e25b861308f51fbe02f89b48c1b0c448bc8ee11e350b9e173862919f62fec67b8d0119d90fde37586d086eb179c2a1429b819602e418141a7834e3c6a111c3d711b50626111818926b601b20c4c22300da06247d6889b06ea3c3440e820322f2450401783111ad6069c22d83d705364af41c29228849f42848898ade8313088c44d806d010a0dd434e8f0d1f5a207410191790fde0fdc1c18f2920f609d40c4824f08c649bc14d424fa576416c0cb4189831205fc12783a687ef3c34111881d0b2e00c444d806d0bd618344cf870307ee1b02306cf0d0446207401891791136359c80b899f08c6239c30683610a990a6e1eb829a91cf0c441ba820306ca0d9c13a825d074e077c2ac902e9147165c45f424f849e0d22111c2031146088c429907291c744d457485f291bb356c1d348a3914645e2306ce8b0c19236e12f844c919b3e4c47d48c7a1da157245fc45d1d6122c6292891085374af4256829b08e9228e101822902560434195822306ea267c6b5810d02223be244fc90b2132243244ad0e70d8d223e7e6847490d74934630432d861e0cb2036c06d10d61bb47be83750d3a38ac8d09072911b117474348738b9a098a435c88d10d60c446cc85ec90d7359c036432d865a2b92417cc6719b60cec65844d18b2232ec26880329007233429188d48f0b064c7eb476398e631b45ec462997de334420a8cce8b933f6c11e82b519a5161e83d8383066b06fc1a443338b92098a197c5870f090c563b18be685370a6c6fc4313865e0c52036c20304be01b2122c09908ba0912115c3e1077a11da036c06d06ea1a743f78803066a01b41ba882f04563b4c18983330c5218442f6422b80da08ac4178375026617b241fccb302d6316a1f7d01b07dd20be4178202906f0f84017883e905f01b44298229066a01b42c8869d22f24cfc095868d021a208e77c855c900709741014335866a080a314c6ed0bb618a219ac06d06ea1a7419a87ef8de23c6219ac22b113601b41ba825d0fde17b419a81df03b23c3412291ad0cc91fbe03686ed0c263bfa3c6ca9913011e166768c5117f51d8e656841519610cd699e83348e774abc303470597ca328c20a8c9e80db01b430c924700d918ee06b8db68673323c60c828119490b9e5f48cb7082a32e2170c0df05ce386c0394127920a2b1428a8aa480db049c3b182e100da18ec4e642e18672049c170433986ea0ce4786889b048a1c1439d4763824e26c239dc63b0e750ce61c88321024e08ac31d83388e770c8409383910671096e017801f0255049e12d812706ea18ec1158f071d42016c30e8f0e8dfb172c970433586ea3e641d3853926bd049e1ba86fd066a049c12d863b1e1a0914382c61d07b23c3a381c69d1e1a0c4464546fd8456096c31dc6c3070e17b231cc48d15e918d601c803718210cbe450832e8c5703740eb4629a5ee0ea230fc6f3247d186e3138f5489474044251901d17f117d667c8cf10be2) (ReplayFast.packedGroup 6 0x1f8602290dc8f3b0edc86c420d863a08323bcc87110991d062058a748dcf0b043ce467783561d02321c0ed217517f62088bba8b5f407c31191aa8b373e347f3458da48a0fc2262c4c501064ca22b3c02113910cd635f83348aab04c40cc451fa2ae16ba285c31706de0e0c794820506690d4e911835289e315948be849d0ce913764fd8a03189627d21f1c2b7208d0cc61988262879b4554941834886e3053c296858c86630e9c0c08348865b0e9c1a481e303ba153c0ab431b874e07242b3425b829a065a122c45f0aaa35e2114c199032a06e40ae421f88be35e4981822309220f920f0c2011d7d04862598578816f02dc52886af14bd02de35886b3157d01ae03580b71e1a07844218202816f07842ed81e10d3a01ac18786bd049217f405b86770636080c786821f09ae048205bc5fd03c201ac35e830f04920d2c846837b016e1a7485681bf0d2215ec2c8854d089e17644ea89cd0dce189c4e841e183c2091435b869d1e1a0c441019179043e08a480b806b065a20742988330848b078403586b9040608a410f83111e3e45e41b88f0d0d3a0f341228d6b11ce23a4086825b08b63ce440b424583c201ac35c85e7040608a41888f1f22f20dc4786869d0c260cb440e82450b2e19944049303044612448b4432d83c201ac101837106590f360f0806b04060dc4285438b937613744de425b83c2178c34e821f0452135c2cd8feb0d2d08461f0919683c33c341b8806b1d6e08a410f869d0622078447d8d871bd608442cd825b04a64542108c06b1e1a0dc475b8229043e07846c39017016e084477087f2870f3ed423b41e180d64b4c0f0861915aa0dc475b821f1b0e0c44786838711d235ac473810d07c6147a1c3c06b03c22b54786838b103a199432183cd070e15921e6c1e115aa15721c5c06b03c22b541b88eb71b0e08a40958ee10222208a0f0c0b7136a20dc1b8806b1d6e087c6c392d306220f344748f0d1ad6043428f845b11ce37ac34e855109e20e2c9588fb503c21de40bf834710121f823bcc779121113c641b806b06223c341b88d8725a63adc1e68d6b021a147c1148deb22c202ec12380a9069205fc27885ec906f0dc40358eb71b0e4b4c18883cd1e1a35ac086825b0a3d205e885917d22d10f3603580b706e24b4c75b82291b0e3c343098817103a09142cb83cc902f04ac77081110fe73be44d4478da09e2aaa3bcc5350bd917f605b89a88b4b0074054450ba33e0cb2166c3ed05990cb635c832c88c702e486d40b79f5a21f405b43c580764a9205bc0b70bb202dc34e806b061e0f147868371040645e46b5821f0452043401988e708c61afc7e687791e720e2c30c92ff08e5118e1e2806b061e0dc4101821f11ce45e46b5810d1e1a08a401980b70c322b5447483e388b6142a1e2c20300d60f8c36180b715aa0f14101806b0a7a2b548bc83711e1a08a418785e904a6097c19a838d07164bfc12d8837080a1e321f1c25307c50cd619a836687c708a410f830f0d3a1afc466834f0b2e05447868f64878b01ac1088203016e3c3440e8ad50cca190c12993310ac908461088f0d005e20721c3c38d24dd093e2f483e0842319dc187869d25ae3c3412185d111f50716476925e831300cc2318e84824b4c5c06840b780d60c3c34e81250d7a09241c3859119fa02dc4ef90ac816f0e1c12486bd0d3a164467e830f069642340e286771b2e3c341018f65016e0f142e9912523590496092806b03121a741f1824f0b4a1afc1019179045208421f4d0a123860fa22d2d3370b49093e1f181250a2601ac187869d0cee3c341b8820322f2207410f88e909ae093c35f8331878a205a127c3e300d60c3c1b88203043e239c33b917911d23c34107881d024a144c127845b0662130c4828a9307f244747c2433187ae4af419884f0849f2f44101820f156e2abc559824f06f636148b044f1896e0f5c98f88da87f3145c2908a8e87c70494289806b061e062434e8f0d06e2080c8bc820f043e08a41f184f10b4a1afc46690170b2e17440a8919323224294784834f07f2180c2fe8beb04a234a423b8d9317ba22f22d2c6c3247a481c47789f9120621b447f44f187c604941b8820322f2087c114820f113e1b0c12d89190a9e0dec91e92071206428447f43e39e1a0dc41018229103a165c3098245079b19949818223092240fa092c189024a01ac1878371040645e4862821f022204341b390bf06f63be44b6892b134e26ac143c6a121e108d69658d9b18b90496035830f0d3a19dc7868371040645e440e821f024a08d435e9077049241e41c387f3078a345c00b837b0ba6188c6ce89aa846b0624035867722f2080c10f820f1e1a20741b8830f0d3a08d485288e904ca165c47d8bd10d8a1fec3b3896d12560a1c4d3423580d619dc7868203043e135c8bc8125041e20741b8830f0d3a08d435f854f016e26bc4d689b10d46347211ac69d17a21b143fd87c5079a26cc11a89bc879b2f4436287f91a260f344e0905713710f3636287f90f721fec3e285a11e4e34742d2857b079e116c95e83cd1c560f8c2788aba846b2714793900d041e0f3c1ea82351311243631690fa9217196c24f821291db1a448ca48e9a17e4adc473c0cb04f21fba45fd25b0cb9226e02d80531135223e1b2838f0fdf0d940e0836a8e07033c126430381f636f416383028d83)) (q (ReplayFast.packedGroup 6 0x244242872890870ad481c483d8216375460245df9086461a267c511099e4b021eec6190972177c40483dd18b1209e283880a901307fc03582308fef217482b4213897a1bbc30c82130ce9163e379858e8be7196c44f85f28fe3175c122c58b0c3a0912340c4cb0d011f3682087cc8f93142428782008ecb1b1489487648f4b036496446c588fe1fda306c03d00ea3b2c06e8c7e8b7f101c20280bd1cb1161e0688e4f037648921fbc6b907ed0cb615a832c896b23e448d83ed120d12ce0dc88cc8713161c0f2c12d03ca17940f285e30a7e23c4623838903ca187434d92d9049249a435185e10d8a1fe4689851b20aa157467d8f010b550e262f18da8865b47cc81c41e58b0e183425a812d070616fc19682570de63b7c40481e4865b091c2f58da904ae311c37985eb071230f425991310bd2311424e8ac90cb231220f2c1e5048e0e2406886f31dbe228c19689431356268441e892a8c1b04b425a860d0bba098425a85eb0a7a146462387c90f4a17ac28c837b0bd636a482a8d9d0bd2146a3d2cba90f4a0e9c1a481bf0372231a3e4c2590c1b161c12b860c8f4b1a34447460d870612d42f5860d0a3214f466e8cc918d206d40968c6917f60cdc8cc8c470c9a04047bd460d874e06fc0dc860d02ad174e3f885d2896b0e0c3e486f311b6209c25a83a705fe0bb42bc8c2f038e44cc2f644b58f92077425a86bd049244cc8aa8156896b1f240ee81e5096a021c00d815704b20d2225ac7c903ba236c25a82ff0bd912d63798edf03ca2ad425a834904c6055c016801b046112d612380d1093a17b425a87a4904f236c29f47c991b60e0c88f85ed05fe23722dfc2570ada0e9a28dd2d120aa18b493442bb80ca07ec15d8df687bf1a6c1ec83df0b4e209a17dcff3014e1a6c35f8aad05f60c5c7de905c89eb1a9428d86c50ff21ee440087cf07da417c31684f50f9216fa204c40923d244dc239490b8d36242630e92d892071aac4814905a5fe11da481d0a7235e425247dc62311ef162c6bc48efa5fe43e2476d17d22d523a605280fc8f930dec3e448e7842a3eba285d0870d7e142a46dc31707060dbc73448d98daa1b741d8426f863209ba196c6f31dbe0794035855101a239041238ab5074e0cb4016801b015208c42b8917508f523360df90ec9147184c05e8459095e0f92166c2150599227e24f844f1cb9223e3488695215921f63578fb91e464252438c3171dcd21b602a8dde8fdb353c3f6847890bb378c80645978b2e40aa0d3c223034d052e0a581db032d09be10e826e90a7184c122484382563bf241ecd810ff61a8410a8ad71a3a37fa269c24921190fee82d81971e0a0652125c14f07f6134c1258af8906f0c6483248178d4229da3e4c23322310e260ee83888423029c1ee932e8057189c4854019803200ac10846a782964cca321d1950aa20342320c0972531090e0168319048645ba22ec45d2319183e02883e08bfb035c74845af88ba00ca26ece051d8d0eb66118f3b17f50c0621a85d285f3039c06f8bf8853b17f45e1421f8de6353209bc06b026e017c10f829d060204dc02f8de9041e0be41b3c37304e2150456c88a30126029c7a98fd105ce190a17ccc9d0d4e1b1c3fc8d1305f22492180c6a70d8e20143c887f91a2624f44a8894d225e418c81a82df0c4625248d98920853b24ec09b8c9d00be254c4918967107a09c46fd8f1111462014107879105390be66be8938853b2b6441180a71ea5087e14e899f026e0a7402f83ad043d0a7609b805f043e0be4873829c85f312f437786130c82414a14ec13700be1bbc25e821f03421b1c40287910ff2344c09b805f0c2625b44ac8e9f135506867c484bd0dde184c22f83671ade11dc02b80a5053a0a5c33a92ed1d0a068452a421f843e26dc10f88531259087e2f482f90bb2087a17cc4bd026e017c2ce897f0c26117c6b78af30b2e21b44c6421f826e017c40b84bd0c2616742a7845f1ade11dc1f283cf15e6015c1808fcf2362165c7e2862310da144c36587fb0ff21f143dc84dd1fce183a09bc06b043e04dc4db42138c46084a10fc21f05f216bc09b935520aa30ca2d7c13712cd0eb68c7877886cf188422f8e2b0d0e1a142a68d790386191452a92ff1de50be609b821f193a24e210fc951026f01ac6fd821f026e0ddc400862123721fec3e28f85041e0be42d789b285f30ddc3108f8705f2398c47b91ab04d60294311901f096219bc7548689075a40bc1b345af843e04dc1bb8dfb100218848dc87fb0ef616bc9aa88428b5f0ddc31082f9097a16ba10fc06b043e26c410f894b026e37ec3fd877b12c235dc9aa8dfe826f0e4410f87c900d637ec40087070ff61f5c3e28137126624d42bf8f850c4e47bc88141379bf61fec3e286a12192252c4a6857f026e3e123e4c7c90c3220da3bcc45f25862174348877885ef09c4773849705ee3aa210fc21f0f930e443e44853a192251210fc613043e3574342886d10a64d544ac89431f2222f2421c94d12c64b446bb421f9086087c2c88853102e21b69898d78843f214c30992d90d0a087c40bc8171285210e3098837897a4c4c3d2464984e246cc324888e8b2b0c742ca48239dce362c2a0481d8b2242e240bcc9d125520265469207193a2362307ca291b1228ba2ccd2390c1d16562cc92fa841b165410646e786761b9a3f9c6951a2d) (ReplayFast.packedGroup 6 0x3c463e80e91832022c8368ca916f60ef41958ca505660802195c60106ba15142e08fd2856701046fa80bd056609a46ee85ef18ee152423242238eb6080612f8c8e81f303bc07a8c1917ce0cac7558201196a03d407c8c7d01de306407d8ca701a61c3c38d8223243630ec5f3803709e23eac02d875b013a323c13d827f0b5a202465244f189b232cc205929089b3107420b8cab0977300c65642238e1e1c6c07a8be701de306401b80f918fa03ec65380d3044606bc0d58ca9097631da111c70f0e360cac1008cb501ea2f9c0778c1901f6329c11184c79e761d6c13d827f191e2ffc6524223995e131c1118cac898f1c343ca8df1040232d407a8be700c203bc60c808b01f231f407d8ca7017212148df91db20da1e9427485b1195232947e98e8b0bf6199c26384f08447080465a86630b8e088a217c17f00d10cae07a8be701f231f405c815f02e64be40b68cb318761404034420181ea2f9c0778c19006e03e463e80d304021364659842f1f560cac03a850782be4be40b68501268230ea195c42f195a122407d8ca7057203d45f3806101de306404580f918fa034c386832b0f8206ac63b442f89b232cc07d8ca7057203d45f3806101de306401b80f918fa13f421785071a9e32bc2438ddd18ee0cac755450781ea03e405e80b902be4be42818e9289b3034c07a80ef183203e463e820119562f9c01b841d06a24a3a195c70f0e361c3407d8ca701ea2f9c03080ef183200dc04580f918fa034c195906d195212ee04e827f08c70d84652432b81f603bc60c80f918fa0cac387871b017a02e405d80b516f612242438cad195e0f0c2a48fb509763b5c2318f151ab230ec28385c322ae3012195c70f0e361364653420181f6329c15c80f517ce01840778c19006e022c07c8c7d01a62dec4808cad09120cac6598417251e1c34387879520da1f0438d8ca9035606b463b8c5b040213663ad8c8e8403044c07a80f9016a08040cc8ec5037e1afc1a187c91e71080608980b5040213a4287850907e20ecc6024201822603d407c80b9016a305487583471e7208042a384d886570cac2b4910a865703e463e832b035a14162808c5a86572404656848901f6329c15c80f517ce01840778c19006e022c07c8c7d01a602e405a8b7b1eea38246f8871b1c1e4c640af92f911ce1d6c61d84fb0a0a054464782011e720cac8c349019bc2109c07d8ca7057203d45f380ef183200dc04580f918fa32cc0b98ec318b624042438467195d24060d680d31c1d239e63e8be725f205b41548c3a9097409c80a46338c66212c4d946338c66188c4db899f0c5a189c4d79309136118ce3198901135a04dc4da891112de26dc445892d20fa18644d9836f0dda01ac2ed894511ce26ba488c9b70c66256c8318911125a0dcc4db863312b6418c488892d0d5a24044d6891313620e0481e826500d6251454a8ff1041e0b6c72f49138c6624044d68137136a26dc4cf918f12b6184c3bc892d20fa25bc831891190221dec48089ad0c66256c840891092031a6c30e8901122626d43768fbe9227240430e869b136e267c81289b31226188c31388f71361244e4db9019206e26da480c9b70c66256c4cf896f0702178c4da805f11ee188c68a48fb85be39e2425c9010c6604dc8e24633936e23ec3198ea5136a212c496806b128a4324480c5e11359212e4cf8633109626dc3bc89b10c6623ec75289b51bf61fe46898d2b135e1764319c9b30c6626d448089af20c226da480c06b128a23ec4d98633136a175c4d68c9d125a1884788820f05c6244c4d88901136d244e3bc899e8c67178c4d689b300d625142ed863311b625ba319c9af0d72463c4db862d109224b431086a90afa23ec4cf8779136246e440a863291f723ec488c06b128923ee4898317122226bc47d89b50bc61ae42f389ad136608541f489b691f7245c48889af0d461b1c64e8801135a1c1c47d85e1136523ee4cf888921f623ec4d8491786de25ba488c91112270dcc496491180d6176c4a289b5193a175c4d6411da2fe39548178e4f0239241e28a8d8891f30fb467648bf82c61c2a446c69b24a120760d787c08ec73c7440a8707207a444c45f861a831306940c446038c4e1b822ffcfc7026e36a22a5c5ab05ae343439d44b3891e46d2230c18b230d056620585bf226e10148f4802f02b21d8a009c6a321ee420a002c4890b6e4a340f88013000a48541f9427584c22ff42db825717cd0496720812483cb0e0c2308ab5074e079418b92531e5209d49158e4308ee03ac19a446185fa07941b7831724a63ca413a922b230230bc19ac61307c907960f2825703ca0c5c929907b07060cd20f2d07b062e494c0358f2904ea0e0c0f244599936332c1418c2483cb0e9c23083491e1207940ef8459205d11862ff86f30da63ca4301831704ea41ec82d8fbd0a96118425981df205d0cd619a83492662416c2308e408bff0e0c1b783ab20f60ea418b9253036e39042308f290bfe412c82e433587060dbc18b8335219919260e48eec85ef1a6c882411b8b1640ec34d83730ef209c477492c3111a3f447a98a311dea0bdc93586490236207246ec37b220d18ce18b86331e3a3cb41bd87d91a961f4c9184849a45a2122382c70517c6107c2098be08c6b18d403a48cd9ea60db244fc6970402046488b488f8b6e12247f1485d80ce))))) (q (q (q (q (ReplayFast.packedGroup 6 0x67462d8343022a3b140efc05b036701ac098419d800e31f4111819d1aa61c4c70a419d89d2005c000400789d2000411180bd017202ec7518c191f461c34398800718b6005e084835f18ed001e0008343022a39940ef9138800713a400086930d1e1a5411180f9196202f405d80b516f632a40038c19000631f40788eef17ce329c15b8017036606d463b8c5b0a1a32b40ce8fa30e1a1e548df8caf113e13ea0cec15f062e45da00bcbe7006e022c11180d31c49000e65484e90002088c06981cb035e000c5f380f300a2329c1d382b7002e32cc27e8501195a316c006807b82c230ec035810f08c1005e0018be701e6329c1c982b7035e001c60c808b09d2000411180f9196202e405a801702be05bc0b48c3b18b614341548cad15ce019c1d9858c802f022c31d887f10f213144104003835e001c60c808b0002088c07c8cb101a6018401b8003196605cc947870d0e261f043a482bd03a60d8c63b400781f232c407480ed01d62f9c6538c7d072606bc001807b1965000e27e86671959000607c8cb109fe30642328cab000211fc327400189fe30640ce8cb3000e2f9c0758c7d01f232c411180d300023a0c9474001800213a42328cab09fe30640758c7d000e2f9c07c8cb1016a2dec0018039007630ec6478017195a1fac62d850f0a1220f200bc00109d213fc60c80eb18fa001c5f3819d1966088c069850d18b606b4120400188ca32ac0ce8cb3000e2f9c27f8c1901d631f40b980f9196203b465380610446034c05c80b516f6141c6568481002e32d415c86591c62391c93887ab18b6000401c803b20da1f0460a8c3b191e32a40d5810b068e31dc6ea8c050a8e4ada00bc4ff18320674659800717ce03ac63e81730446385407c8cb10a0e32b424084ff183211946558057033a32cc0038be701d631f40b980ed194e034c5bd87130e2e1d243c488290cae005c94e8ca8802f02f405a9125258a39d43ba85790b821b5c2a380168a0f119465580bd09570eec215840088cb0674659800717ce13fc60c80eb18fa05cc07c8cb101da329c11184ab0c1a1c4c38b87490f1238c43628cb5195e0f0c23280af0c560e441c98ca9227222142e38eb489ff001c5f3819d196603e465880b90a0e32ac27f815f107e05c41d28c3b195a143403444ff8a0e32ac05a80bd017613fc63e8eef194e001c5f3819d1966088c07c8cb11f463cec386871704f60a0c13f87930f12323c6528dd31dca32d42f78601001632ba283c0b5017a02ec27f8c7d1dde329c0038be70446141c79d827b050609fc6478ca500ba170a2efc47f195d141e05a80bd017613fc63e8eef000e2f9c0ce8cb301f232c405c8b7b02be20fc0b88c3b00d2042c287850d0a12375460284fb195913fe0038be7006e06746598223251e1c3c38d85fa800f03a460c80f9196213fc6558007195a067465980f118fa03cc653822301a63d9c38f87230e921e242528e31015e32d48e7816908724aa42868c5a89ff001c65680bd16f60eec21688270801001e07c8cb1090203c463e80e9183206746598223017245343d787ad0f321c6c76b8c3b09f2001c1f884e909da316c0be806889f303a42fd8c18833b177c656850718321bf427c8cab01f232c4240822301a6067489284e9094a34bc6f7419d844613fc63b8549195e38e4274819c89ff03c463e867701fe040c61d804d249113e637e80f3194e141c60c80f91962177c656822309f2323c3ad87230f1238c4100c201196913e637e85071832177c6568b7b09f206760788c7d01f232c4240822301a6449425287ad0e7e1e9c38d85fb202a3b5c0018caf187615240c5934118ee31540ce44f98882014427f84f90d2e16a474646fd8a0e30645f3822301a63b1c01b835089f7329c64783c51c0a1d6a1d1cc1917ce03e465884810446034c27d83a28bf7034c04f4507844603a40758be718fa141c70a80f91962177c65684810446034c38687170f1217ec253466789d214043f58c5a8bf71e542ef80e901d6141c2558cab18fa03b46538be701f232c4656848100ce088c32b8659196a10fc2fd8ca91d1616c4713864f88d632ba2fdc37b072641b41d3887a895703ac63e80ed194e03a45f380f9196232b424080670446034c05e80bb007a3b3403a85b10e1a1c5c6f887930f1212ac32b8659196a3a2c3278ca90bde06bc942800b194a180465744ab81f232c4240822301a612aa283cc7d0a0e2f9a2efc0bd16f613f421a86fd1e5d137611184dd1d7113ee01b80710396088c07c8cb1017202d45bd87991be23e8c947815f25f205b44738cb31876042c03484e90d7e13ec6f7888719560ecc02d8c050bbd170e2d68808878b2f9c1e28c8e89e337c47634465844603e465880d30949088e07c8cb1044632cc20f8be701e6329c2098cad083232ac6018cb50572120c20580f118fa03a460c808b0cb2034c7618c5b00c606b4380422388ca102c9488cb501f232c424184650816034c05e80b91bc2480427e8cab195e100420d8091005e007c5f38f3701e603a47ef8c7d194e306462d82230572018c0d68dda88cb03e465880d3062a32b407980e901e2019c240840d194e306463e8cab0116088c38d8201196a0ae4195ce09056706ac0d68c7718b60614975420181e6329c03380f9196212040748c1904461c643c98201202a32ba100c0f3194e) (ReplayFast.packedGroup 6 0xc54055811902be000400b8c7d01e6008c0f380b9015602b4379839116f6002c07c804f195a09ec69382a1053e329c8ef83c48047002c00b8c7d02be06ec0dc834902523f5c2f585e500d617fc0114129802e31f40dc8c5b0016057c5f3883f02c615dc61d8d93234204b205cc0f3009e32b4240800b093e005c63e815f00022dec0ee80f917ce0c5407080b90233364c7e78c3b0036015c0b184a51956316c3d783b502ae1e6427483f081732dec000815f002e31f400580f303ba03e45f380e10de60e440278cad0902019c1508d27191e0a6414f80b881f312846e440f3802e31f40af8001064502e66538da51949020e2258fd6809f002c0af804f08723f5a027c00b002e31f40af800117ce013c61d80830172395c41f40b980a619c40368d648107002c00b8c7d009e30ec0298d3d17ce10d441f404f97ce005c63e815f02c605c462d8cb30372140c21a84991d25002e000815f001632ac0278c5b07322f9c0b180071875013e0058cab009e020c07c8be70172127c18a801718fa30640af80f281f3057c000839881e706e40ab802700f621d205cc01718fa020c0bd8c3b001632ac7618429085a32cc0b88be68107002c65580831876057c000839917ce05c42808cb28107002c655815f00d6358a027c00b1956057c0008399001632ac035801718fa2f9c131805d009e32cc41f81711aca30ea027c00b1956098c2d6805d17ce013c60c843f1c9632b42408874809f127c0af800107320c5474082628017306406d815f0002002c205840d083632b45f3825f010e0984647801f194e0a0c3ad87390e4232d43bb82b92511002e60c83cf093e013c00583d317ce010c00b8c7d00f639c2005c04f17ce329c60c84f10e3a1ea43d78eb90eb638c413d827f191e32d465281ff17fe0b4c13c8caf0bde002a027cc190172007c0278c8f01b6020c1308ca70eb61c8c3c48e31196a1ce490b8cac817330640af8001010e020e225843919660e94656407b890640a465a4023825a30ea00bc02318b6057c0b08c3b002e2f9c026800102d201ec6594023802e2f9c0af8001004630ec0b78cb31c16006c03dc44b010d008e00b8be702be042c03591cc802f05b461d815f000f01ac096400380d604ba000c001044603e40698003025231f405e80071956005c5f3819d0e22183200bc007195603e465880e918320004001812918fa02f47b387190e7a005c875835f18b6479463b401781f232c40748c19000e32ac7b3871f0e9203cc6538001000604a463e80bd0d261a3c11180d301722dec65483a7016a0e4c041896b03a2008c1e68c5b0276254a003c129000e2f9c00b8cb3088203cc0018001044602d48758c5b00f6020445c40b5994e31f465483a71c5d005e00b800717ce0004001812918fa02f407c8cb1239e1d2c3c48119016a0eec8a68cac823303e46588017025231f40008003017a473c3a2871b000e13e45f340bd835e06b465490eb18b502d60748c1900021a3c34a80b516f6010401f8c8f1876043c6e84017825231f400180010d261a3c05c8b7b02be05a40118c5a800f04a463e800301f232c405e820118b6001c6598017095632b200bc4ed0fd5001e0948c7d0402316c0d68071033a018400080f91962034c6f08cad09020e8c0768ca7000e37c49648ca50412005c048808d195e31dc08c9120802f0004038812918fa378465683a301da329c030820118b606b407c8cb10902034c0ce80071be24b24652801706ba32a200bc071025231f46f08cad074603b465380f9196212040ce806120da1c3400b420180e20674030812918fa000c000822301f232c406980b921d60454941815d19520c641008c3b033200e46f08075195a1c3424083a301da44846538241995e024483642018002000c05c811502ba0c3c939419d8252000c00086930d1e02e45bd815f00464be2094c00300021a4c34780b916f603c45f38129195606740af8023107e15b421f853a833b02f405d80b91d4630640788be704463e8c387871b006e17ea094c0bd017602e47518c1901e22f9c07c8cb11d6602e405d80bd1d4630640788be7016a3bbc653800300021a4c3478b7b02be008c62d8163187613741418129191d000e00080f9196213a40018cab033a08045f38ecb0e1a1c5c3ca87310f1237bc656850d18b6042463b81190d8a3c946574201833a000c65584e90002034c07480f10402306463e8cad0a1a316c0d68db918760134120871d0e6a042463b83111fb1090607c8f67196106760ce80f118fa080465684fd0a1a32cc0b48c5a8403000c65580e91832010c07c8cb109d237bc3cb871b09f106762748003195603e46588be7033a32b401e8288833b13f4286883e800703e465880030906120425d8cb4802f2f9c003c2231c29000e274800101f232c40018007196613f42808cad18b601ec0ce8be71eee354c00b419d80f632b411180d301e603c46538c7d035a003415c820080f700040ce80f100f631f20cec15f00022f9c0b18c3b021e38ea003c0030002144c0ce8be7000e05cc41f817118fa0d0c6d98c3a833b144c000868f0d2a02d4028819d0a220eec7a9419d81d230640798ca700a213a4000868f0d2a088c07c8cb1016a2dec1a181150a1a44fc656808302fa30ec01f8ed5195e0ef47fd8dd1041242bc1528926800f000c0008be7000e)) (q (ReplayFast.packedGroup 6 0x14404f842d05523c5204fccb1195a120405680c91966075c07980db000630ec01f809f23c61c8a079c41301e632b20ebc0c9196602b465880db000630ec01f800b195e027c391878903ae2f9c0ef8413195a351c1308c03194e196465a41df800630ec01f8cb1195e036c04f87230f1211fc25241d7883e088a064ccb101b6000c61d803f0016032473e8be6819302b40018c3b001600046a0839918fa061406441d38016088a0d9cbe7191e002c89d8ca681e7102c1de8f1501e62f9c0288ec881e7102c9008cb3083e03ca0d8c0031876002c064cc5b035a03220cec003187646a490c8732832f11a40cb8c190e3a1c7c39a87490362067463b41b18016074a0cec0031876070c2a4855f09d214048d48c5a832f000c61d846902fb3b5c60c415789c632aa097c0e31c7d04ae00591fd072630640eb846b04821d0a088c0ad077610ac73f410f9d0601d2086c00b038e06f462d92e718f902b6655807b8006139461d4059a4da3062029cecb1c3e1b12026c4352401008e0018c3b195600462718cb28007000409780111956008c656800318b6042c0268cb110362f9c03d8323183211fc04980531b8e49dc6578d3d025614341e187ff0ab101360118cad091a001c0d8800318b6008c6058cac800f12dc3194003804632b40088cab0c66002c001802f021a31dc026800717ce00f402c8cb104021c343988109096e046202cc00717ce000c0868c77004632b40088cab00162dec1918ecb09061c3465a87310b9e13a408440078006001c02c8085004632b431980110932043c017801b004e00b45bd916d080213442a78d69017101660018111021e00bc0118cad16f61234219880a809b0444087802f004632b40088cab025e32cc5bd840b083205f2001c011195604bc6598003083a02b2001c13500b231dc001804d015b06745f3404d98fa0044655812f1966002c03880ad032e1c4c3a481d31cce3062001c633000215cc2b88cb100062f9c03d81571831000e02681870005055e6e391a124ed016609a812f1e4a32bc02c8157032e067602681b282af004465586330ae2061c658813f8eca2f9a02cc12d0256016410140ad807a4a3a011c023183202b41048c5a815b00040118c191b8e1884319812f19660044655840f001613b4056897d096e32c4239815718ee043479240ad825e32cc2768001004630646e38621002232ac319800b16f6153c2ab8373256e34a463b81571961008e0978cb3002232ac20786330016008c65884b7015a316c276897d0a9e155c2b892b718fa31dc90481d2815b04bc65980111956206c13f8be6804704bc65980111956103c24080db064612945f387af10361e647ee8c5a802304bc65986330016000409f8cad00ce0044658846f1832022c0ce8caf090a077c0118be71f46035400b870d0e2613a427680ad0e92316c2478571038e31f42ac81d318ee025406892b105622074654402383be04fc656819d195e12140088cb108de30640978cb3001610f40118d5718b631f406b829e83bf04fc6568011196211bc60c812f1966002c205841717ce008c6ab825f04c2316c63e8c8f194e06b402082831d1d067600880f388ce32c2008c13f195a04bc659800b0902104c0ce87af0f5637c40798caf08d630647d18be71036001c0c38c5b18fa13b40d68010833b04fc656812f1966104c24081df033a2f9a0efc13f195a04bc6598007030e453463e41b180d635120cec0e1094903ce0978cb30826002c3cc8df1237e13a427680f318b62f9c0bd8fa318fa07fc60c407b801604bc659841f1f461c5c3c487130e921c3c38d80d5094a120c23f8cb5195e3c9404c84c718ee329c0e9807b18f904fe0ef83bb00b604fc60c846f19620c44005840b085a2f9c070819c827f0eec215810b18b6043463b81b10222043c07f812f1966002c5bd8119027e1cd46a987470e26074c63e8d5717ce3e8c20f817d99621234405412f96f605f40978343063232ac02d83bb03be392c087861d0fda3af42c48cba863318cc1a8834302fa0c645f3832308fe4804657412f8c6604bc1a8c569196104be24f86330002371c0be812f1cba15ac90091a10a6a04b2097c17d085204bc0ef417d86322f9c656834919620c5424080e1094a05f43d743498ad218ca1a1c6330a6a001a191c00b25263b2a18cc18b000d0c468b682a98bae392a150c46b0bbe129214fc1ad25ce13b40088742853332d415c8ca684ff010c005841d04473e8c06a83508413042c035927684032f9c005807880231e5439883f1002204fa0ffc0e5001606762358d31195d05f65f3800b1c51055e98d8dee825f044408783bb16f6126440541299f5223d208cc4e91cfd03ce27680ad02fa316a05cd26d08e902b6276934118b5008e0be8d22802f105c71e8fa28017005c63e80b900462f9c41f8cb302e230ec005800102be06e405681e68017002c65884b701e502e600b8c7d02be000472b40ad80da04b2055c06b0712056a011c00b1962005c63e815f0002008c027c4470aea07a41ba93228047002c6588449004632cc0058cb1002e31f40af800124c6021c61d801b00d605941bc8c5b0a4e06e40ab8ead1b51008e0058cb102be008c61d844924c5008e00b8c7d196605946a18c5a8017013c65684810016127c00b8c7d02be00045bd80f30046079c07c80b917ce) (ReplayFast.packedGroup 6 0x2b45f38061082e1ca46568d7f01933b0c62d40ad881602d460c809f000630ec06b80bd1956014c65482c5035e011c0e5800d195e02440008051010e064c8de8cad00ce382438d825f015a3d0205ac0bd1956011c65981cb016a04145f380af0191041620f80c8816b014c65482c5035e011c659800d195e02440018c3b016a2f9c030803901ba03ce6d1928e816b02f4655805319520b1402381cb000603146568067016a03262378cb0816b0034657809101ca02d439740c5885a3b0c3c240bd808e03ca04ec40b1952011c65981cb00063f5c1308193194e0e9c2868e890726176c3a0408381c6036a029c0471966000c61d815700a6020c5f381c90002123c7768ca5001a097c1308c8f194e027465a866305b2194492c8e8a813b07dc0068caf000630ec2f88db508de3062041c1c90002014c2478eed194a011c659800d195e02440018c3b00160374041841709b232b465a91dd237a0afc274916718b5020e06e8003187600e40e4800100a6123c7768ca5008e32cc947870f0e3611bc60c809d0eba0ce412e8ca680a7011c659800d195e000c61d800b1962027c0728c1901062f9c01c8053083e4a3c6558717016b1e241504083808e32cc0018c3b02ae110c13081cb008e027c60c8cb101ca32cc0578083195a00040498e45196a00346578ca70cb22fb44c487990bce46fc274928b1511020e00080931c8a32d40e4800d195e126404180d11dda0ac41658ca5194e38c432c87b10f3a1efc655863d077610b474a40af9966000c205841908263f5c6558cad00973b0c0c94047801a32bc04880031876002c0578cad00ce12141dc8111008e012c658809f062a03942068c19056632ac7eb826104be06146538c8f18b6011408080b5195220ac65a82b90cb2372c0628dbb0d660fb4277830d03f21f6c31f40b581ca04aa041c00d000220ac0e48eed1f5101663fa906d0edd012e0238111001a32bc0578cad077212140338091000630ec0008b7b091e15a426480591f560acc3398663194e32d407182b91c121e9c38d84531dae3ea460c804b0cde0a5c0544059891e04442b480010992003465780af195a0ee42428003187611bc60c8ed70e321e4c229805901920e6202cc00d16f619cc331866f03663ea402e85ad05262022023c0031876002c023805917ce00e406e80750e1e1c6c041846f02f9020e0058003187601645f3803901ba01d438b87890e1a1cf40578cad1962027c60c808318b606b405a81c3033631da041c047013e306402b809319620444041897d015e32b40068caf090a0ee40058003187601645f3803901ba01d4386879507e61abc38b878900ce144c048800116f6071c05a81ab017a06bc63b8ca902263ccc7228347196a37542d9803303e61bdc08281070f7a133205ac093001a32bc24283b90f2a0fcc033809100021f0415880d1093a32d431784a680b3016404f8c191962039408880470566003465780af195a121403381cb012202d463b81c3027a127465a80db0572413209ec09301ca003465783b9090a019c048800101a20ac439340b580020e640c28cb1000630ec62d810100e20034657848500ce065c09e882b195202d466c85a31949065e8ed91e70f2d04f60068caf00ce024465a82752182329a02cc001008e0e640c2846f03623062023c111001a32bc0578cad077212140e983f300b2075c02380dd01c6329c6d88274808f075c247800d195e02bc65684850772020c65581970e8a1ccc38780031876011c03380910016000403a8be70566382415881df18b6040409e81ff012612cc654837d03a107fe00081d7091e003408880590cd5077e0e381851f85075e0068caf015e32b424283b91956065c3d6870f03a60fcc03381cb0122002c658860d01ca431c5f3832b0cae16c4158862f1e2e32d202cccab001a32bc0578cad090a000c61d800b0ad232c40728053094a2f9c3d6871b1dae01620e9c00d195e02bc65683b9090a1e5c0cbc7a7001a11446574083815e32b40068caf0006020c61d4111887e0442041c4e90a0246fc0418c5a82231114655800d195e002c658844b00a62f9a057c4fd0221013e93c855c809b13f429c400d801a30640278c7d013e065c0ef400d801a32b402681de801b013c63e84691962002c0068c77011a06ac05784950132000415880d1039232a416282bd056e32d465386010522169413c40af8902019c0728e76801b1254000809903860344158854908d232c40eb8cab081a12040278c7d01ca002c8dd8c5b035a370400640839aaa46a2027c04f183211a4658808303be12547a3408383ae32ac0ef800b015e1c347658be7031a020a057c4e903ae32ac0ef87951bde13f46564083809e306404181de809f077c027809f031a122c2ba844706ea4162027c04f0136077c5f380d509fa2f9c27481d71956077c0018c3b001632b47d586350e1a1e543988e9b015e45cc282404f83ae077c000809f009e074c2058d4f1f55074e000800303be075c61d809f009e2f9c655804703a5013e0c6804e83af11ac0eb8c1883bf077c60c846b0045077e0798cab03af119c04f40f39966000c2718c3a81b7098465340ad991e0a0c0568ca6819306140d840ad800630ec01f800b04c22f9c06a8e7c813f02b46588003187600fc00580c91966075c079809f04462f9a04fc0ad03ae))) (q (q (ReplayFast.packedGroup 6 0x19d460180290bde09dc01983b3012a027404f806126322cc459d8b35167a2ce420a82b7012211fc0d78724813f2c4c5838b0b16222c3c048847f00ce016204ec70d0e2a1e4c3bb8455172e1fd45d8409596562bfc5af8b6116ba00e4952882508a900a613c8031049d006e30c837300364d340168f95234200a417a8095055e0a9c052826b1c2e4bfc33a4095803618641b9802d0dbe3e548d08029269a025413582951209025617a868906e600a430c82ab23b2029472280878cea020e25e8632805b1bbc319401b86e618642a484570036020c01686de81070dcc34482f523023f841b58eed014a1304041402d85ea006c22d80990c3208941b982af26ca029c13680328037117c2a2845b08ae152404c83730c3200b400d831f123246041b58eed05d609ac05284c1055e23bc04a86d30de21bbc8918087258a3fdc35f815101fa16a40f08251211d021e18f918100361bc489186ef03d6021c72640959f2a17a48544087863e460400d86d30de2448c0f591531fee1afc2d481e104964b72041c3730c320aac15790f904da445a03dc6170d36409203ac6270ec5014e02880f1010d012e34d861d25b20c5c83d8f29070606940d1826d00960da417b83d911d9012e30e822f014e2a8a023cf591295009e0f2894a804b266c1f6898a80471a8c11685ba802f00c400f82308023037c134803b1c3100364b1862d12bd002e3748f7e800710ac89b40018002005c03d842b1955000600580011956005c0018c3b09fa0042005c04718fa002c65881bd0ae245f2005c00d195e00046558023027d000600b83bb0232009c0118be7004a32c4070800d002e300c65a83bb000630ec01c804718fa002c000804b1966107c03a87170f1238c465381bd0a1a12648b681951c6e4a54094404b9bc2005a013c027004a32c400b802317ce44dc4be841f1966176c29c4027804a014c0128cb1001a32bc00b8c03196a121c02b8e4b00462f9c0238c7d1f9e02541b9841f1ffe15dc6594025802e032400b800d195e300c65a848700462f9c0238c7d0ae2012a011c017004a10b41dd804718fa000402880870302316c08c8003187604040068caf004632c423f80910016300c12f8261196a323c65382b901ce19646e68de7036a329465484991e89009600680b90047005c0238c7d0866008c2ba818d06ea3482011c0170866008c2b080510551005e00b804718fa00940dc800116f6009c0c080f900a7027c60c4027802e32c40068caf195a12145f383150129005e0238c7d0ae2009c0238c7d004a06e40068caf195a000c61d800b0002350c0f48be7030632cc00b8c1908de055a013c04718fa00940dc84e900a6009c8be8cb0804f32b40138cb3004a011c63e80531a862f9c20b800d195e002c0018c3b0072020a029ccad004e32cc274804718fa00940068caf090a15c46588413012a2f9c0c08052812b000c61d800b007203840874053800632cc0238c7d037230ec005800103ce056c6c192b30c6e36a2013c4e9008e31f401281b9000600048b18183004e045c08a80ab02390096656804718fa000462d802500a613b4659818d1cad014e656800d195e014c39987a72029018e24e865480a700346578cad18b60ee42428025000630ec08080670122002c084921318ee32a412f8c8f008a014c22987a9002a07dc231405380020254722800d06c23ea2012cc5b195a003465780031876002c5f3803900c6014c01291be80a7018c0298be718b600346578cad090a011c63e840b062a105c65985750097000c61d8101008e31f40068caf0122002c0008b7b1a7211bc236804b183203546e68f6f036a31dc65483a11fa9018e0298be718b632b40238c7d09d213b465981bd0ada018c8be831480c7000c61d8039001a32bc656800b00c632c4041c0e100ea1c343c9901480c732b40068caf001611bc80a8c190f5237c47d14053800630ec5f38039001a32bc656800b1f5640543d48df100f100963cd879f1aa61c5c0129172809719cc3318298808f072c0068caf000630ec0238cb300a6121423f8487195a32c465a806300962f9c01c928f0e1a1cc405e8cab084e3b0c1dd8c5b023246a2025c1cb008e00346578053090a32b423f8cb1000610cc025802280c732cc0018001081613645f392a90e72143400f8193010d012e0258d2280a7011c65981cb015a32d403184d917ce014c658809f015e3062029c0ad196a011c659806309b22f9c041840b00a632a40d781cb001a32bc0488003000202746558d230326071c7618e17195a329415e80670e5a1ddc12f8261191e304c653409d815a32d40238cb300c613645f3840b00a6103c656809d25523064274850d033a316a031c0ad196a014c65481af008e32cc0068caf0122000c61d800100c62f9c01c80dd251e03cc38982bd0e92043470b406380a632a40418063016a0adc06d4063808e32cc0e580031876019c6568063013e3064062815680c7019c656806318b632cc0018c3b237a055a05ac053195206bc0068caf0122002c73b40ad80a632a40d780471966072c0068caf0122000c61d800b0c460b1405e8cab016a306401f80d7013e02b40798be71a46064c8de8cad00ce0ee46eb8edb04ea1d0c0978ca681e7018407940ad800630ec05a8c1901ae02f4655805319520b140d780471966003465780910816) (ReplayFast.packedGroup 6 0x30a40c09182832f0dbc1d8417d8bc60c1c006832502561bb47bf877f0f061e840be89830d0225f20bec12b0dda195c12c80010b6e18b4311826100e23dfc0be9149031304fc319417d952210920abc3911892332c64d8d571e4237246a88c24825718cc2f3812b02722712095c5e3025504fe3768f7f1b06078c2ac86d10d1604e468d88531146098418d412b8cae04ac19086ed0da21a7c34581391efe360c0ab813f1a36257c4ca89c30ea60c9a0abc139137104fe42989a2825701ac09c8948801b04ac006811f0dda1b4434f868d02723dfc6c189c90c66489c0f18f9b26ae380c8938f3304c2127c18d92030a9a117c1bd89c50c36270a095c00d0dda1b44347811f1df604e4934400d825604fc0ab800d060e1bb4368869f0bd6178c4c689c10afa0cfa0abc6ed1efe267209fc12b0dda1b44347811f1df62542095c13f02561bb4368868f023e3bec2f385eb0bc6253449f894702a30f5499c413f8256132c319800d0dda1b44347811f1df61a7c09c8f7f060e048c2f385eb0bc604fc460851b005215f471a413fa6ae0984097c36f1f3104ae319811f0dda3dfc09581231176078c9ab86ed1efe179c2f585e304c226644be8993074e0dec08b412b8dda1b44347811f1df63dfc4a0400d8c6604bc2f38d8302561bb47bf8957024622d409c800d027e1b440f181510bc625720a8c69f1f02346c4aa82cd124504fe09c8d8312bd04ae08f812a827b178c507412f9b06259a095c6ed0da21a3c77d8d831275049e0938517131d04a64bf85e51341049e3618129024e04a4095857f152637ec7fc87fb10021c1c00283f9005605d431089ee825704a454984c30bc2446c1fc41298a2e17944c9899d228a265a08ec1d904b5046617a8212822b0454375869924a1045e05b9030822b1bac08a8f9d119d045645c85e711a60f5446b93390bb62342089c5e3130504468338632821f179c4c4404b841e012a086c1af025d04261df83e0820f079428541058b22165a07cc1e5210d03ce002884c80371a8c00d40ed843a0832075c647255901de449807681cb1a1c3f940db83ea172206bc5350431035620588028193260c062c5e3017b26344c585d70bc237ec3fc8d1312fe3c04189914e80ef039403b40b9930629242f085e30bae26245239061148102de2be862d1022204c40a87c50fa61c1c8068f9f081a196a05ac6b10c5a0e0489540af85e20ddc056cf990c65012e17886410a820ddc1c8827b11b641ec794911f25aa0e0c132826b0b562ad41d483a715461bcc07581b703d2057c9778331015a2f4405386c700961fec2f284ad010a1f5c05a80af263a0da2057c08507f602bc21f9100816b326c6658cdf07c62ff2057cad31dba2692025d2ef223e41ec29c85ed009609641fd40ad82be15042d5827b15e2326c6658cdf056e411c12c8bfc8157235409189d8814722dc49e409f940e2bb204ec5330c6502560f28136806b0dcc99a402d9d524ac402f402986f249a41f688ba803b14d42ac401b8d521abc5664005805a001430c80290036025422f80350b320f7400b801c812b186400d80050052178404a831d0c663a5c7d3913c812b186400d80050052178400b809f1802028c36d825d0bb2151422b81e1013a0252051c6df0d1235aa04fc01b0bc2001430c8029002e17a400ec619003a42a4239401d8c3212e4854886d08f100162f08005006a0072043c17f1ac5018e36f868906c900d630c845f038a4bb456d86090312068c3228a5525fe21ba00ec5d9003a006c30c808308ee0f940769184803b001430c809908ae116c2a48095006a007418e90b3119a018c0e482ef010d025604c86190d1e0db40e482ef0bb2018c0434035800a152404a85d90069025636d868906d500d61e586190a8a115c04c844f204a1a5c18b80350a9e18ca01ac05f0bce02dc4e385e90c3218cc25e855305de19d431189cd0b02238c3ec87d50fa620542dc86e10f19001600d800508be115c2a280350db60d5404a85d9013b115c22f86190e56021a04ac5e70bb2081404b90d105de082c0e3855b21c100d630c800508be006c2a486df08ae1a2485f8273012e460497f86191ac21d82014c69d1fd1001630c8005010611da002c01b0c32001436f835b06aa0d6401480a907ca007425e84b10cc615343488d79252e032c1d740298c32001436f835b0a9a1a341ac84c10bd2490a002c0970c321a1c933800508ee11e425e84b109824bfc1678e371c2e0ac48be84e90cae17642b0802916ce2e745cb8b79172a07d442581f0805300a45c18b1d17022d9480a90330eb500a6014803519e62c8a01ac1f5006a1d543b881f11bb22ca201ac7a70e3640543ad8b2480532ddc5b88b6f09123dc2002c6870a9a0d840d292670db61a7400d8dc924ee00a425e84b10982377c23782cf1c6e385c00f803522fa001484881ec800b13a4739800516c62d6c5a98b5d07ea2d52002c6571ce6025404e8b93173a2c1c5bc8b95082205b4002409d813a2ebc5878bc5177e2e040d7816d0122121c861409d81c6027c04e8b011da22dc204fcb0d177a2edc5d68b7f02da122404881af21850276071809d17963b4458b409d80ce0fd42448b8316fa024402c409596822cdc5968b3907ea2cba014c6870d3a15340d29277003637241b080970c32195c1f284730176034c07680eb0146)) (q (ReplayFast.packedGroup 6 0x1f820d8c0270dfd06ae0138e24833b009c7b94197804e1bea0c4c0270ded02ce01380b282b3009c3e04157804e1ca200ac027002904fe013880e827b009c403413b811a2ea207cc0c900d61af407c898920f20dec09d8a23142a0a1c4eb413b993a31344fa41398a5618ca072c2151f1d02460358942811f306c8578281192502362708b328117171c2f6407ba4364c62025c9d111d62732013c139004e1fec36386a310aa1b2c6fd85210bba224a013c027108a04f40254027811a01ec3b380270116023c4168d711dd601ac433800512990236416808b004e1d9c0478eeb0bc2216a03dc767004e022c04788631dd6225c00288a88097012c09c88591dc61f643fe86c70d96049c319854f07f9012e42c813900961f643fe8dfb0d8e1b2c45686a310aa04e42ea85211125012e0258855011a04ec03d408d8312216a025c091011e16042fc4027809604e409b80270272225409c8dfb00f7175c456404b804e210409c86c70d46447c42a402790821fec3eb8027009601ec0028139112e4b5409b407b827222a404a88ae809701ec42d40279082009c09c81370ff61f5c048808f009617dc45687d7011e43940ab404b90b204e409b804b027204dc42786570fe102262eb88528097056444b402782721fec3eb8841027e3b8c0258c9d00d6009a025c8410ff61f1409f87d71dc6065c044813903ca252c0258f108113022404680910d3a22641878ed3256608841078f270b4221542bd86bd0d2e06740728c78833b1af434e9157079200ca0cbc139012a219209fc13f02b30dbc2c7863282af175c42a413f83ca2294456813b827202440478fe51bf504e60358833027620b442f815702b220ec0458139108204ec416808f10be179c42d8eeb032e1dac3c7839506f641e442a87690f8e3c9c09f41978272210409d882d10be0b7c2f3885a82b301ac4198139108204ec416808b011e05640cb8e6b20fd065e16f885b042a06262f0884e82b304ec416806b10660c1c42f808b011e0a140abc215027f178c427413d81121de209dc37310be188408841398c66217c09c888b105904e6006853300da20cc0068537103e022c04781230516242c427412f825a17fc05c40998c3237f204bc09701320304061924e825702642d74117998a335c1c98c8481732ccc36f40b78b364202056c3e100ae20e2010c8b5024624ea007c0a906e6397a006c5e700d6003c6c1800d027a00840078d83001a284c09586ed1efe28342f58151141500362f5800f001a22cc010812b0dda3dfc05680b712fa0dbc05c837b00de18ca05cc1170bc6289205bc0ad025e04ac007800d116618cc481813f129502b60078950801b003c095800d02721bb47bf8d830bd602b451480b9144502b66c186ed1efe04e4006812b004217ac05680b7017204be007893e816f04ac31686ed0da21a7c7bf897d016e1b82056c5eb02be003c095800d0dda04e47bf8d830bc6289405689828173057c056c13b025d008603580b9015a003c095800d02721bb47bf8d83142222cc09d8021025f0fb428e815918de471c62740b980d617ac00785e3145606244a58a33015a04ac43e8988815b003c3768f7f00d6289a007c6ed1efe003c2f389990bce003c2f589890a2a04ac00785e70bd626241f68ced0dda17ac09c8f7f1e5d00862f58988801f04ac0068157079e003c01087cd2019008601086ed1efe178c4c940218256008482b88130fa61eec007862d02ae195c37686d10d3e04e47bf85eb0bc644dc4c190a307da08cc7cf867b09ee47547458cee801f17ac0108157079e04ac3fb86ed1efe04e40ab9137001e04ac6c180b90bc6237c2c98a4a801f04bc13080ad0dda3dfc0ab85eb0bc631940978261032e360c0078321073a066e9398192832f480c319412f8dda3dfc6c181570bc617ac6328229064249ca010c5eb0c661bb400681970042098409784db188d00860cb86ed1efe04e40ab9137004200346c1819b188e471c67684b517ba31a409d897d0ae20cba0cdc6ed1efe360c0f18558832f055c19086ed1efe360c2f1819703c61564632826100a204c4901800f0325065e3768f7f229100862f18d8314ae04ac6c18a5b0afa055c1e786ed0b3e1f0c3d986d10d3e3dfc52985eb14920fb42de8233180e188c0108a630cae1f2c3d188770336065c24f842106de147410f88e4833704ac3768f7f1b06294c1f68071027e108c28e88e4832f360c52d819b06de065a0cdc20f042a098c17889e4832f187c6c18a490dda3dfc09c91370da21a2c347870504ba3ba41d883a9114606ec1c28ed882af360c0ab89670bc604ac0ab800d0dda3dfc6c185eb12ba065c4be811706f63b7c4ee83d51fd9065e6c181570bd625744aa81510255055e2f581390dda3dfc0ab819703360fbc8f48f5f1ec62ff420e8ce68337178c18386330dda3dfc4be812b0da2260c19084cb114e20c468d8926832f055c6c186ed02721b44345812b0bc60c1c190800d0d3e3dfc0cb80010b6a066c4be8e531aed066e00686ed02723dfc1f7840523d235147b041978c5a188c686817d07de260c4508891200a27d20bec405080e00c438141578dda1b4409585e3060e003434f8f7f04c2096412f80010472065c0ab862d0c4a16d40be8ac7154e0cfc5754197801a1bb47bf8d832552065c6ab8c41188e310c207897d09da) (ReplayFast.packedGroup 6 0x1c2c070cba108de2c7a05fc01d00121a648d2406982be02fc03440c984ba09ec06480a981c2002400e8e7b003e03ec36c80a90fd903e601e803b16d9038607d8079003a1b6c36986730eda444433484911b62077475483aa81932e9c13080f902be007403a869b0d32095c07080c90bd904462b6916481f30074004869911e2469203cc01d0d361b6400c401d84020072031caaf15b900760888063010a01e400486330da614d400e814b024101e6089806302be102c00485e9010a177412b825d161200045b481f5007601e43868dbf01f22e7c8d38b47030605ec09d40f981ee1a1475380f91b7a0cdc24b90390b560b0c5d5411380c6078c0ec8683073e057c20580090d121a1c5cf80c51612095c12e834b00022da40fa803b00f21c346df91a7168e3ccc46340c58896061c09d406380121a7403180c5071204ba062c0f7017e079a031c07704ae1a7409686db0da61a6436c8063119222cc06280b905b61a6c34286830da61a6434e85ff1f8e41540ef90c9100249ec38382f525a2432c32f86230a36127c1808578818b1a64004853d0a322ea2031c0710d3a04b47fa8009038e018a034cb0916b21b6c36986d90d3a05b40fc406396b21b6c36986d91612018c0b68069017102fe3418689037606e41a6812e80ef09845844009801201dc0a780bf0d3a07fa05fc50100ef01dc00486830d120d3a03bc009049201da031c1a1168d002612b826100120bb403b85dd00ea018c06180cd07fe0494062406380121a2436d806319223902031c0770bba01d41308063001202fc097815f02264c8c08e8ba6825f1a6c36d86d30d321b6434e812e82a71384596406385fe002603b85d90d121b6c0318303001104ce6a292fc823b0974070c5b1161200045b480e1082a38445d1870d0b8e36fc7ed8baa801301dc2ee807504c2095c031811d0b6213a45d38b090002038420a841f02662e8c5d48b9f0b8e140c5d58b4709060022099c29b1e7d018e031811d03920ba41c7406380ee2e7c13d86db0da61b64031828f05222c7c130825716122da42d88001058207d411e87550e363ae208ec11d02a601dc34484d2823b1a0c344811d05960b241a5411d80ee1a2408e80f70492365c0f3411d80ee09242ee81330c661b4c08e857882671a6c36c8019024b1a1434191110ba5047603b86890a02134a03bc11100ee18ca08cc5ab15e22eaa088c6890db60b2c16340778d321a6c088825d023a01dc2f685290aae04cc08c411d8d321a6c088826104ba17b4274869d023a2da4584803b024a07fe096813a824b111421f843503fd047634c869b02220bf417882ed04c2095c12e85ed0db214bc08e8201024a30bc98242018d121b6c64841ff97462e9c1448ba083f304b405c41a19612059c5ac413385e60ba486f41198da634cc09041138db614b410f411184c20322087c81b0a0604ea064c6d9161219cc2f48ba700ea107c20d841517522e845d18c57241611da062cb09017b2e9c20a8ba280ef1b6c36c82e30cc101d60d08985131a01dc4938075017a0dcc08840b5902a415a03bc113131218b405a80c500ea02f483e80b50226262403b8a35062e02f435c80c9042a0fa2062c849019102d6035893e80ef01dc062898300d601d405e909b20fa285203bc0bd016a043a03ac06b127e07fc05e810f0c4204644fa807514da0b7c91688490f161f941cd83951a1e0b1424180768233188403a86dd0232279c10a86130c3229ac4c486271f4a3e1418286790f8e07e208cc0bd0dba046475289888233188449388490c4e184c4c340758c4201d405e806d0dba0464099894a82331b7408c80bd0bb601d430e89830266290c4f9909b153907fe30e89828343176c05e407580ea0682089c5e7017901d603a811900da03144c18a2314920c1c7d2862113e901d605e8113023207fc0368391017a176c5208a210d5a0c1c7d2807511ba27c20ffc62707221b7436a86a903fe0dec1d482db0cba1f8c68986e083ff1aa403a41a1821e02f208cc8db017b01ac49f898b034218cc05e8983131a04dc64e81df10021c1c3fd8927130e18840158119131106860ff89830342262c0358613012e25fc3bc8c2b124d06860ff8983131604dc0ff898b040218cc49381a112fd08060ef87fb00d6260c916893e83ff17842c585d710a625fa0fcc7d910263caa0f6c06b1256250c64e89a083d3490400c41e18b6e0002047cc1b011e305c60e41b7a6a61552056d0a90159043609b89a081f306ec79f40f383be2252059c1af056e04343a480b2808f17742eb86bd008e184c07591c108be4214079838d06aa1a1c2b28d292485011e0f0800520f20dec2eb81270492077c3fd85b1100a1e4407c8001036e07a4869881703da48b41ea804683db29fc8218a7a83d3253464e89bc836f01940ef88050f221fe468987fb0f8a0cdc0f483951f92038c15a823f0eae1dcc17281b714023ee450241b79a2a4c1c31881b683d327ac4f68f6913d1078635e81e520f60e0c794820506a5077e3658dfb03be2a4c36386a50d46177456041df8d8e1a8c6fd81df03c22b8a0efcdfb09be1b2c2898dfb0d862a6c0ef88b083c337ec26f41df829e34647c541d78d36147a063c197018d0166342869b2025009e013805883a7009c44741d1804e370a0e2c0270b89070e013906c836f009c95041b3804e)))) (q (q (q (ReplayFast.packedGroup 6 0x16e5b08009173248bc03080070cae47fc013870d0e2a2ecc3c987771c8a0b64229928111d217bc13c8b8a809f2d840048b990d360ef423592fd215203f459e8b731c8a05b46f98bb28083010403a8415174d010624780070d121b6c00291810ac500f600386830d0e2f3424784bd08ce013c28880051a49008e908829c803f0a0c45f4013976a2ee420a8b0c802317a403a4007802600240038b09004601d400f80110d061a2413185dd007a2e9c32c8bab1d160d2c097403d801248bc03a86db0da6057c709803d07522e9c32c8e8b175500f6107803d00821a644bc869b213225c2020c69b0d321a744e38a191e2229e201ec70d1bea0b7c16e803d174e000432c8bab0c6638740ed8e17171207ec133403d85be1c543bb8ba716b219646e780791755004e34c869d129a00240038b09245e008c03a801f00221a6c131820f0bba000415a801302be384c38687151b7e1ddc172827b007a2bb44e380710afa07cc0728dae807b37a411d80f31b1a07f2009c69d129a1a6c36d86d30db2004c05c8039123a4d3c01e90c90246245201ec123123d008e5848007174e102c00f8011083610540118b7f1702482c7408c03163a2d945c382b91e91008e20a841b00462e847408ba28047007c20f841b0816001c34d86990bda008c0208b6d1bc22dd2011c5b1082a107c20d8009245e102c34c921f0eaa36fc38d870d1c22057c011856f177613f429f402382be1a6c34c869d25ca1d6c0118b391786058c29f85011695008e0af869d0d364b9436c920b0fda3044593850302c62c6200fc009171d004e34e812c8023001c5d382530012001c584922f003e1a6c34c85ed0816004c6868b8f16d22e2402d8011175617bc16b91ea80271a6c34c85ed081608cc0048247171e2da473687170f1200f4009827d171238c45d5930108fa1292009ce6d0e2e1e24387874f0e1a1e5401d8009171e01dc01d8009171e1a1436c865917564abc9808de509362e945d18e270046004c2c1821a807b1a6c34c85ed08162da473687170f1200ec0048b8f048e1a1436c80690e7600f403b865917561274980403d8d361a6434e827b03ca00f416f809e807b1a6c34c869d007a29f203cce8b173d01de80180b1094d01c634d86d90d3a3e9c74b847a80d31a6408c401f9612001c2e6801e80b700ec8db87170f1238c200fc5dd003d01069198b72803f02f403a40178a6a18ca003c633096e001c00b80090d361a6403a83490bda16c400f8b07162a2c040208b0d081e2c3c2e385cd162e2c0c90f85850eaa2bf43d3809301de11a45888f4b160a0b44259404196020024583869b0db211bc00c8afd0c661d6c25784bf0e3a07243ab80d1243e0b54581401f802e0d2403a804100d22dd420e8b6d003e016c0a940698d361a6400b8349001217b42d880410b9a171c003807100d2007c905805b09c201dc598406980ea001c1a4869b0d32005c2f685b10082171c2e68071083a01e45bf921f1b7e1c340344071891a01840048b9b179e2e1406f82b901b616143aa8757164e1e9c077846924162f245dd8f4b090e2e340ab81a91dd9010603a808b01522ea2003cb09008211140388041000e005c03d80bf0ad234e434c818f0a8502fe34c80bf0aea34fa05fc00910e6002403a80bf02be0ccc06480d588222e8a064c0d501922ed206ac00901aa2e445ab8b9d168a1224162813c81ab01848ff870d01922eb45ad8bbd0912070a064c69b0d3a04ca05fc699017d01ee020869900f602fe2b4854280f701d4038803b0082001c00b80090d12057c842818302fe21cc199807b174610445d68b93177a2d6c0d781d080f71a6c6328ec480e30104003801700121a745b38b6b088a0adc03a807116de10445b6846708de2dc458d8485017e2d0c0438b2d00f6057c0c19021035e2d4a03dc6990a8615d403d8b52817f00245b382b70d361a740da932520424c2c5964071801221ca020c0070bba01c400b807501162ea403a8017001202a45838b0b161e0adc033840f161a119c2378b1115fa121402080d9050602840d78d3915fd02a603a80090db61a6436c841d082e2ed45ca846f055e2c8c141870b02be0352045cb0116de105c5ba407980122c1c20e8b9280e301c40034077965e161460840718012005c43940698a4647fa003c69b0d32001c2f6403d842a286a01bc0f9161a0124580401784a6005a00fc69b084e392a00bc01f17422c240308009171e037c34d869d00020ad421d8e81007a01d48548ba308ce038420b8017174a00dc5d4827b090a051438580a116b20734696401f9612007c34c8253000200f42188075083a2ea427e85690a7100f60048b8f01be2eac34d86850d061a640e78ba308161be200fc00904a6007434186890d3a2e3c5848001174600f415a8411076a01d48db85dd088a1c3c745834b003e2fdc5c48f6b01fe2f7c09d401f97522c24208803d00122e3c06f8687174a121476881ab09d206a42768b47182a3ccc2a68d48803b1a6c34c84310115002603b801d00ea032420e806900121b643f6920b1a9e02a434e807908e612348ce8e7b005e007c09882f50c7201c405f81db0d4e04440db40a980d2007400486d91a9e1fb490580a908e50326034801d00121b643f6920b174101a65d1801d00ea10545d3801d00ea104403880c900f219cc3b6911100d2) (ReplayFast.packedGroup 6 0x18842e5409f8a6e14cc08a8fc6800f001c6b9409d800e490a04cc0071d3102460038cbc811b001c96c408b800e3a32041c00722ad01ee0038ef080f3001c6ae4077800e34a2038c0070dbd01b6003869680d326f44e091f51375016e0d1929680b3048c7f79050809f013402c804f0fe20042027c04d0bae01d4290805f00b201ac02d8069129625844e789c318664c340278dfe80d301ac02c804d0bae01d4290805b0322259c4e485812686254202dc94d1396258c9a389c480b31784026c137009a0156004895c809b01d4036804d00aa04dc29080590ff61dec7e38d7712b901666c0927c80ab043409b80550c66153c2614055826e2704406804f86f618cc1b7806e809b01b409b8946803b128c03a4019a33e18ca008c01113520074319919f12b226ac00c8d7d003226ac1c08633003a14dc0488811102620643bd87870f2235dc19e8397023e04d40e58192807b00444d4401d803a22f201bc3d500e9004601e89ab002200dc4d08091219224ac4238f11041e01044d39061134603ac00f4041800e32f4319403d935600f401b89a103be1fec04890c91256188440087070f8a26947dc802b00ea17a44d34037807a077c3fc8d13135617844d380371ed2269201bc03712561784423811a806f17844d3801903be200438389ab121a00da01ec01112da04342f089ab12b2269c1c0930d006f175c4d1401d806e0074094403780d6250c0038037026e26ac864892b03be20143c888010e0e1fec3bd80190c66048c19483250c42083c1828cbd1046269c01589a4806f26a400e85eb00e9007e2a0837304e20d9c83a919c803b0074035894313520ff429386c90ff61ed400f81231b2219fc27383d50bae268200fc9a3003a26a41fe806b0a4e1b2440087071286048c8288d8f041e19fc38483cf07aa26842f0861d0c22269c11a89a4803b18cc756801d131e147420585db1e5e23e44d1401d8c6614ac4c785e70bc6176c4d389a1134605444d5401992da004600c8037002200744d481df0ff2344c7b489aa8033006400f801d03da26a201bc01103ca2692013c00724a1007e00e89a9135631341bd8af7003e008e00386151aba18ca00fc01d135226ac626837b0046007c5674023802200744d489ab189a0dec0ef87f91a263da4568801f8de63b7a00ec633002200348cf806b0a56211c1c44011803a00444d4401d800e04344848632803317844d34011801a18cc29b801100ea144c048801d0032256445e8123099644543c089a10f6e05e200ec00d0c6614ac4c74019800e1bb430e8fbe802302740064009866e04dc4b89205066e04dc4e04007800e006440d80070012021400f851300221a0c34c86870872177412c8bab174614440f088fe8033023400f400980ea007c008800700122eac5c782b9004e2e9c00c8ba3081e007412f865716d233cc0704019800e009c5d380f500122e3c0088bab004601d400c848d1742097c12c8b69000200dc8f48d4f080216c45d283b3243e121c3aa87a708a100de0048b8f16d2001c00f8259000207d40af851300221a6c34286890db61a6436c84e91b2e043c09d8b47030e1cdc7fe8b9f03923bb430382a71712017c13e83d513fd009e03a801f082610645d180191741008e00f8513000e1b4c34c88f309b604ea00fcba9003e004400380090da61b64225801d069219d200ec011000e1a0c34c801c803f001c36c843700463784900856908e5007612c8058802300443194019800e1a6c9064011803a01d40048b8f00322e9c0738011000e1a6c34c85ed04b2097c2d885c700022da45d182b50b0a07d42408413081a2c7c09f8ba917423f5c6a0818516b206b45a3401d803200245c78623000e1b6c36986990db21a7421c844b0af24cac07880c51c2e2e2400e812d04be02e45b482a704fa02aa00ec00717521a0c343914f247a388440d813a803312dc003801100122e3c34d869900ea097c00e85ed16d22e8c12c85b100021614070840f0ad22ea2008c4bd000e0044225801925222e8a00cc009000e00442258075171e2e9c07386570d361b640338481081a2e846a0805107c22d641de84a908ee1eac41581c3173d00465d38ba9003200445d14019800e300c21c8ba10027106403a401188260042003c0130bd2001a009c01f0c66004c03a8019082e107c00384bd1781007e0098075003218cc00384bd00121b4c36c86751806488200cc0070106004c03a800700121b4c36c86751626104c20c8b0f18062c32009cb0900121a6c0098019004e2e6c5dd920b07763b0c59392fd21522d3c59f801f16e9009e00380090da61b6427e80230ad24aa433a4019802601d420d8019000e12f45d480238d32013200cc00700121b4c36c867525222f32009c0750032035403a8023000e002434c801317262ed42b480df0cc614e42a18bbd09d214040af82b909122d247b78b51169200245c980070cc62ef415c815f0cae009c01b8b6d05c204f41c882a316b5009e0048b93000e198c5de82b902be037c32b869d004e2c8402a886d04f60b947ec8773166e37c432640278db2026c336847880332e8c34d8c650db200640308075000e00243698415007a010425e856d01322d840278af3178e00c41d98485004e2dcc02d815f02ce382c5a6402780622d840048b99000e195c34d869d1f4e23a40138e451765)) (q (ReplayFast.packedGroup 6 0x15402f85a710a6013c2d5854f0a7e23c4629405f9f66013c0bb4009801226fa025c0090095016e0048936804b002401240598012271a02ac0091b51013e0048af0809b00244e84047801225e2020c00913a900d6004894e805b00244cd40238012259200fc0091399005e18b806c8013002401185e500ea007c29380ab10021f3c3fd87b50ef617842eb827b009e005c091805900221fc419283090cfe0c2c273804907a2086c3a68189033a218442b86bb10a1007e00480230bca02ac3fc8d130ff61f5c2f0802d0bae007c45e87f11196230c01a88c48047007c00b88c100b618cc0118009009e005c35081230a4a42ac6c0820f0ff6200440287b50fae1c1c3c890cf0cfa19fc182897109ce208c04883cf137601a44de90f30cb217ca011c63300f2002200fc0090d86007c2f28227111a00b42f09257004620dc17d86f506e20f7c8c440238012007c2f280ab0ff2344c40087070f9e1fec3eb8075005a22342f085d700221fc4011899d132a00d44cb40238a42132c01189cf0ace274a011c5ab0c66002413d806309ea270c8218627220643cc67d82db03aa013200fc01f0082008c0044041803e002402d8055189a0dec438401f802e2704023805f0082007c35081df0ff2344c3fd87d70012005c4de8f1d06f641e401a89b880830104004405b802e2702026c5771901011e05780098c660044026804700110136004802d00de00242eb804d1bf61fe468985e100c6016c4988d2b1265018e6fd87f91a26271469589ca80b7016c830897280b737ec4008707121a0b7c88189c2809b00242f0804d00b6077c03788010e0e175c4e789391392274c444897a80b7242c02f404d80120044023c58b0bc20222004c63300c60024023804f002e22744ae40478012013c00b806b03be1fec400892f13821dec383832500220c142a78005008e01bc4de89b9121a25c2004c05b002e047c004804d12e2078c379890e809b005c03189c11b0224bc02d811f100a1e44026807500121fe43dc86a100f614b44c984cb010a04d42794085802e264c18b8d810ff21ee42698907137101ee00b892f00f6097c1308dc922f501ee00b819523ee066409a899303962f6c1cd86c10bb226f2026c017010a14d47819357039617a44b8839b1379002600b895d009a002403bc0850a6a4d5a031c63300b6148403a8063002e4d6c004807712ba0214289806b212606dc44d812680ef016c28b80170172264a031c52100ea016c03b80850a26005c36180630172066203bc52100ea016c9ad80090a4201d428b80171326466c4ae405b802e016c29288c080b7013c00b806b1f8e22744d089c111821a846c0892f12ba42ac86788010cfa19fc38380050e1226f41e78175137607946b788ab12e1013e0358017128e01ac2eb85e1009e162c4298942809f01ac4a580c50bc2446c4a6402d8bca013a015c0e30165007e4dd8017826e005c00f80c91e22083c01680770c6602fc310807b062e0dcc925859d0d8600444fe82e900b61fbc156802b0c8611ac346809c80b70c5c925862104da0a4404a838d00b5025671b8457070d01de31980bf06e618842ce80ad055e397c008845b09aa029413592670c8500b605f8633019204dc788820f062e0dcc925801f0c420254136826b00ee0abc05380a50022135c2a88643005a016a03bc0bf06e61884148807708f502563108633011a01ec18b83732496077c40287910d86476415382ad00560dec16d82f3014e11cc1ca80d512d900ae18b8f2921621fbc7da92ff0de9007e064819f017e18840158097012a005c2ce86c3003e03ac2f640bd88be0042015d2df017d005e01580df026e032400b802b064202fc2ce85e9017a0044042815f0816188413d86c324961de403d81270dea084429a80d702623f641d6846b22b1005e01580df026e00ac00b8093017e029406d80a70c4209bc070803301a218ca070c085028e063c0ca85351faa4ba469a85871c99037e9ad863281b7005c015840b019204dc0ef87fb010a466c09380db079e0f5c235846f1e2618cc10b853517f633dc6168e7081b700ac09b919b017e035c319401781b600ac09b859d017a0214015815f081602fc13d8127002e0eb206dc02b026e02fc310826f010a18cc10884b70a6a11dc85a812a805700ac31984b7017e084409b81df0ff61dec06483250cfa02fc310859d0c6607a43e2859f079e11ec72e80a501b602344b6845f01a9036e05f86330c4204dc0ef87fb0f8a1dec06483250cfa167c1e7847b014a39741829023041e16740f488050f22208c00880d58c4245ac1b48457005900ae05f86210b3a17a431981e901920c8409b81df10021c1c3fd92d120aa418401592691c0203ac03c8f11041e007a068c4b708b90326035813703be1fec064894b017e2004383862101a22534015895081a301ac064894b026e077c3fd80bf05ea084c31940c980d620d403580bf0ef2250a037c38306de01bc08340c580d6254205fc06b0c6604dc18b80bf193a00442a78005008e24e44989061126902fe0358633026e0c5c008854f000a2534023895120c2252205ed093017302e431983171dee0dec0f1854f03be20143c881cb072e25b205cc63303c6015609b80548163145403a40798c4201e2055c1df009d01f67eb807d045611ea054ca99089a01d202ec05d18ca) (ReplayFast.packedGroup 6 0x19478a8cf1000e178c7608e4b0daa338c1db8049005a031c30580ff0ba1016e0038009080e4a8c274814d0352050c63340598936194a029c0071e2a014c332840480a700143ef8ec08087001478a80070182032c06784070806396c2f18ec1078e338c36a860b0b5633e4016c0370715003e0028cf7000e33ac020802d17f2338c1308cc70086178c12c825f08d6000464b8cf100b2003c421805319b60b641688cf9197e17d42db87dc801f00146758cf700822fe400385e304b2097c64b802d19c611ac6788059019e032c1dc800103ea31940748261198e014419b805b190e4744031815d0d6e022c1d78363001d018e071800118ce20bc0d682d903a633e202dc00103ea019c0c0818718ce20bc622810105b201140cb8cf90eaa07c202cc00d19ee01045fc800700b20cdc02d81811e7a20ba02dc00d00b20cdc2428cf700822fe41308cc700020ad40048c8701c6016c633882f09da3dbc1c781c118f5016e006848500ce0024325802b19b50166006800519ee01045fc802d19c60984663800100a2001c42187591aa6014c66d8059190e45c4633864b0d720c5c0454059801206040c38c67188a13b40a0405387720ad402980e3190e06040c38c6703663112029cdab0eae121442e81c5035e319c0c08c868087001467b804117f2179c130902d1842331c12f8c9700d2096400082b503ea16148f9903903e2016467c85ab0bde3c5c16982d9197e336c15d837f0ebd001e03580091166001c096900f1889001e0028043000e4742021c00d000a001c67b81eb22fe1bac75686d10d6a101c6758041005a2fe40298ce2800f18cc0038c45001201ac021800d000a4b4445988b70bc6176c7e3851b1092027a021c0050c663ab40038c45001201ac2ec80291e6233aa003c00500d6016c36680430bc6176c78a847508e6184c003910c808701ac675806700b6338c00e8fd71aae02948d1825f04c2308412c8c8718ce034c64b8069198e010c00081ad056a161402c80a080b7461c97280050d9a169c041400980c6321c048808700124b34037856d00b5021e00280871d5a18ca043c063190e00245fc817b188a05c467b8063190e02440af856d0a75018e048806b00122fe40af817302da499467b8c45010e0074281842f019a41ac200405b801a01ac0048bf902be07ac0968c8702da3112004c06b0012016c0318c4502be04b202dc005014e04e400285eb000a01ac0af80a5188a06fc63d81031fae124c61083370bce00fc82a92d10bb6096412f85bf24d2000464b8ceb00b606c480340a780d60024643815f19ee05a40b78c67188a029608591cc80130014004833702be17ac7ae8fd704b2098464b8c2100020cb46634009800a03c40af80091d5a17ac8c191a318ce31140b2856d19ed0026006815f037a07ba001c0030012310401e8c44813b169c0eb409b8d6218942c080231c69025635486ab132902462f5800480db178c002400d8c660014036800c811b2f4c0238c42811344dc8f48cd5007a336a042cbf119ba010401a8cd7226e335203ec117005a456a03dc5db000901e62f3800480ef02f4981407580963102037cc6719ee05ac0b48bf91aae321a02acbd718d20104631400d8bc60032025cbd30096310a006c00d0a5617ac2ed806b00aa04b40378c4100ea15a46224075809e00f462185bf17a501be035812d00aa176c2f5800d0a5644dc621806f188a011c5e982610c52350446c807c80df15a4006405580d601d40f180550bce01ac03a81e300aa176c934806f0de6146c968807706f60dbc1d482db0cba1f943e280790bc63f1a03cc037201901de035807503c601542ed926900de4b4482a851b0d521b8c40888130f8a1f4c7aa85e31f8e15f4806804f1f3d01d637980050bb601b41b7806b20aa49a43548e6f07620eac28d92d105b60dec3f4406f80d6047c2f5807700a901b629b800c80d330846638283192d018e6338161190d017e89c82e70991016e1f3807480b30fac03a404f881a01d2026c41300e9012e2088074808f105403a4041882e01d201ec41b00e900d620e8074805b103c03a4025883e01d2011c3ed00e900462a68010803f1544008401b8aa60042004c48d1d750016319803d000a188400d81e900121de400f40098036001401680ed0c420104011804d0c4e18cc01e81e90012011c40880250069011e31087c50fae3ee43be807504ca12dc98e82111ea600cc0d28d5e806b01040118603009900b6002801b06e600240208023009a188402c823701690096355854f0059008e3198091000b009400d800900b618cc01e8005009a008c0378047006a012c4244035804a006c004802300b600f4002804d0c6601bc02382df042a01042a7861308be228c016803500ea12dc6b7833508ee0f3c05d809b249e0a34132867d050900d644081510c463b3c02c4023807a001402680250036002402d8215008218cc01a86130046023447d8046806b007c00d8009004a4424011402580d600d200dc5e1009a175c319803d0c3a167432b805900be057c2f2804f048a007c2d58581004a153c204801b0b721f443e987d70fce43947d892cb0cba0994227849f05b611dc23985ad1942018c6048dc926ca2232031c03b23fe09f40fb8750804b00f4319854f004a0162027c62311ee013a02fc5e50cae18cc01e806b025a))) (q (q (ReplayFast.packedGroup 6 0x4e002805b00c2004c63140159fae01ac686825104aa023c152927a80273f5c66b8c1f00d200fc0438c8502c206b42fe4011a4d200a401185b702c23834021400b801201ac002805b025a019c0308c3f1852020c0348407010e310c61881ad00163f5c12f826104b2304403c8c37187a000406c8e7503ea074c624400b80d6001402d812d001230fc03380610106101c007400980d6001402d812d00ce01840048c2900162f4c001806b000a016c004812d00c230a4005800f811a15a4003400b9fae304412f826104b230dc61e91f10001002682a80210702022a002c091013200cc319801b00b2006434f80110086004c003807b23d20054002806d001204d460a808102b60984728815f0162132c007800b003a00ec37280371ada33346468cff091200aa007c011008602c4009800700f647a400f40098022010c0048023001d0026009800700b2006434f868b0022005403d80790016451c0048048801f004c003805900321a2c008804300f647a400a807900d6400400b802f060e003c004c48f0011003e2d5800f0c4a026c68484eb18e1004603c802500d2004c003808300be019c02c80190d1a01b4008807b1cea1a2c3248f43004e47a41bd801520d200b44948023126100b6677802d19c10046233846d00220d5c03840258026001c002806d00f601e4035802500a6019c03193230daa00d42b08c650062055469b80f50126066201ac02500c61b5403c8013000e019c03d803d091e004c003800500f22bd403e8034807b123478a90d48063014c2678d36804b004c003800500f647a4012807d006200f46918034807b004c003803101ea01e469b807b23d20014012807d00da01ac01a8c650336071c040403599aa330c1c98c82806300142ac8025002a475c002915b0026001c03d91e9022e010403e806d17ba12d401884ed18be2f52018c995132223f2012c26104ae004c003807b23d20054002855923ae2f74042805500020cec472900111c1005600a8632803f008c676401580f201ec4e2806700f200540118998802b01e40338013000e01ec8f4801500b201b40358ced01622ae45138037016e009c4fb4015949e008c0588cec8027127c002806f0c65003602880730b950016319801f012e00140af809100f6001c01280f10302061c130825f04b200040098cc9193231a462380e703ea005420384e900ce1cdc0068cdc802b31a4003807b00f20d146768e752602120466e886924aa3302009c07b0122001c01282590002019412f8005030e060403f806d002601343198067080e33846318c43192a3194080804503ea00c43078ffb076633a400a847f0f521142012c02517f600f40238ce51cb633b2012c013004a01345f98e5b17e90016002803380ce18ca018c0310806013a002c033012e001402c932a800b01ec0488407012e00140278077049a01b403580351d4603dc0788263015201748f04097812201e469c404f812e02a412f806d04b21654054800704b201e42d5804f068a0134670404f8b56013c009802d1a1102660028632812f01b493040939a8a027497e400d801a4cb202fc00d00bd022e00680a2810f00346d3400587ee0012041c00d05cd0206988800480ef003472a4073a3a60012037d1d1000901a6006913880cf3ab400240639efe0012030c5330009016e29b800480b31bac00240578d720012029c6b7000901260068a80808700344b5403b801a220a01ac00d03cd00ce00681ea805f003450e401d801a29e200cc6d10009005e0068a3e801f0034542400b801a2a0a004c61300ed001e00285eb000a002400c80068013003c12f8005002e00240078007001614c403586cf0bb6178c203801d24c2009c7d3401784ba003a004c00d08fa331c00482e719b50026017801700020ad4032800b000e0024019815902ae1c343738c67030a05fc0c18bf9188a4c6464340338016001c0da81af18ce060c643402f8016001c17c80e3031a321a00bc253001f00142f38005002e33c464b800f03ea001c00585310bb63cbc675802f030a062c0c6826118ce31146438cc7035a011408080e3056a3e82017c005001a001c00585310bb63cbc00b8c97001e07d4119853717f2098c01d802f190e03dc907402f97f233c467583b9090a002406e80730e1a36fc3c981f108a633e42f7849d07b5005e0028007001614c46a78ceb192e003c0fa823300f6005c6638263030a06346338c87035a038c0e98cf90b5628c45fb85ef19b631d465f4017800a0034003800b0a62353c675800904c22fe400e846b18421c2c755827b0e1a069c6df81f119f1003e0008259000a325c005800917f2018436682570bb6178c66382f923fe1c3438787930e36003c675801d18ca49843ad8c210126015c23584710066042467883b30782121422980170a9634342fa400f800a001c00585311ebe353c0be809919f233c4123820706820ae476d8c67036a336a005c0050bb633dc007800b17f200d467184991cb5002e006800f04b2000412f8c9700920cdc0058407080a0334173802f02ba20ba005c005001e3c540038ec100161b54040807f0bc6010c719805919c633e40168605012e17440a481048093001400780070bce020403f804300b233e4024913719c6178c029802c80930014021805919f20b0c81c87591aa6016c06680c303ea) (ReplayFast.packedGroup 3 0x18cc004807b000a01840338409002201b4035805b025a015c1218c4118ca003c691800c802301ac002805b025a01b403080371f8e012c7eb826104be0964000800b80120cdc61e8c11065a30da004c0050012016c319400980124afc00240098c6601ec0048067000a016c030800b0b7e101c041808917e1002e002805b00d6002c004806700c20044009801500522fd466b803900d2021c8228c84802b01ac002805b025a4ae44358069010d004e008800b00120014033805b00c201ac6318c61005201a404392b88023001402d806b0016008493490550012019c03080150002004c00885b718c231ac04180791ce9)) (q (ReplayFast.packedGroup 2 0x603580050c66018402d806700f601b4007800b025a00045e9800300ea0234003846d0019002e82a927b0a363f1c93492d1012a00dc008400180d60014319805b025a003c03d80611fae098412f82590002002c93d851b08b10046806857d0f861f143d987e50b7243ec0118042801f18cc02c8026801b) (ReplayFast.packedGroup 0 0xf2003c319800900f6015c00085ab114639d432982471a95))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28113 : (runProg 6 (evenMask 217) (s28113,get4 s28113 0) p28113).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1.H4 := by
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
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
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4101 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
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
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h42 h46 h64 h78 h84 h92 h93 h102 h106 h111 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u47 := (R u111 Z2401 111)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u45 := (R u62 (R u46 (R u42 Z2354 42) 46) 62)
  have u48 := (R u62 (R u46 (R u42 Z2360 42) 46) 62)
  have u14 := (R u62 (R u46 (R u42 Z2367 42) 46) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s28113 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3862,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z845 65),(R Z5302 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1813,Z6858,Z1813,Z1813⟩,Z2761⟩,⟨⟨(R u84 Z184 84),(R Z4442 u48 48),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1082,Z5643,Z1082,Z1082⟩,⟨(R u7 Z1984 7),(R (R Z7434 u28 28) u92 92),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u1 Z389 1),Z4872,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1227 84),Z5974,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u111 Z2222 111),Z7808,(R u111 Z2222 111),(R u111 Z2222 111)⟩,Z3326⟩,⟨⟨Z577,(R (R (R Z4995 u14 14) u48 48) u78 78),Z577,Z577⟩,⟨Z1560,Z6422,Z1560,Z1560⟩,(R u57 Z2518 57),Z3569⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3997,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z895,Z5358,Z895,Z895⟩,⟨(R Z1839 u52 52),(R (R Z6996 u28 28) u92 92),(R Z1839 u52 52),(R Z1839 u52 52)⟩,(R u126 (R u102 Z2818 102) 126)⟩,⟨⟨(R Z270 u38 38),(R (R Z4670 u48 48) u127 127),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1119,(R Z5701 u127 127),Z1119,Z1119⟩,⟨Z2036,Z7551,Z2036,Z2036⟩,(R u57 Z3019 57)⟩,⟨⟨(R u42 Z450 42),(R (R Z4921 u14 14) u78 78),(R u42 Z450 42),(R u42 Z450 42)⟩,⟨Z1288,Z6070,Z1288,Z1288⟩,(R u42 Z2256 42),Z3378⟩,⟨⟨Z638,(R (R (R Z5030 u14 14) u45 45) u78 78),Z638,Z638⟩,⟨Z1642,(R (R Z6538 u28 28) u92 92),Z1642,Z1642⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),Z3656⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4071 u14 14) u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z943,Z5449,Z943,Z943⟩,⟨Z1859,(R (R Z7129 u28 28) u92 92),Z1859,Z1859⟩,Z2852⟩,⟨⟨(R u71 Z325 71),(R (R Z4745 u14 14) u78 78),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1146 7),(R Z5810 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u102 Z2072 102),(R (R Z7648 u28 28) u92 92),(R u102 Z2072 102),(R u102 Z2072 102)⟩,(R Z3069 u127 127)⟩,⟨⟨Z517,(R (R Z4943 u14 14) u78 78),Z517,Z517⟩,⟨Z1378,Z6166,Z1378,Z1378⟩,Z2293,Z3446⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5046 u14 14) u78 78) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1695 65),Z6634,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u116 Z2640 116),Z3763⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4117 u14 14) u78 78) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5502 u127 127),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1911,(R (R Z7248 u28 28) u92 92),Z1911,Z1911⟩,(R u116 Z2909 116)⟩,⟨⟨(R u7 Z341 7),Z4808,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1202,(R Z5844 u48 48),Z1202,Z1202⟩,⟨(R u46 (R u42 Z2149 42) 46),(R (R Z7741 u28 28) u92 92),(R u46 (R u42 Z2149 42) 46),(R u46 (R u42 Z2149 42) 46)⟩,(R (R (R Z3232 u47 47) u61 61) u64 64)⟩,⟨⟨Z547,(R (R Z4962 u14 14) u78 78),Z547,Z547⟩,⟨(R u93 Z1487 93),Z6330,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R (R u111 Z2450 111) u127 127),Z3519⟩,⟨⟨Z802,Z5217,Z802,Z802⟩,⟨(R Z1762 u106 106),Z6799,(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u116 (R u84 Z2705 84) 116),Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3868,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z854 65),(R Z5312 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1817,Z6868,Z1817,Z1817⟩,(R Z2769 u125 125)⟩,⟨⟨Z194,Z4494,Z194,Z194⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5673 u48 48),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1996 7),(R (R Z7449 u28 28) u92 92),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z2953 121)⟩,⟨⟨(R u1 Z398 1),(R (R Z4882 u45 45) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1244 57),(R (R Z5990 u28 28) u92 92),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u111 Z2228 111),Z7829,(R u111 Z2228 111),(R u111 Z2228 111)⟩,Z3337⟩,⟨⟨Z585,(R (R Z4999 u14 14) u78 78),Z585,Z585⟩,⟨Z1585,(R (R Z6454 u28 28) u92 92),Z1585,Z1585⟩,(R u121 Z2535 121),Z3613⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4030,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z904 84),(R Z5389 u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1846,(R (R Z7043 u28 28) u92 92),Z1846,Z1846⟩,Z2828⟩,⟨⟨(R Z294 u78 78),Z4683,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1125,(R Z5706 u127 127),Z1125,Z1125⟩,⟨(R (R Z2054 u38 38) u48 48),(R (R Z7588 u28 28) u92 92),(R (R Z2054 u38 38) u48 48),(R (R Z2054 u38 38) u48 48)⟩,(R u57 Z3029 57)⟩,⟨⟨(R Z487 u78 78),(R (R Z4928 u14 14) u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z6098,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,Z2273,Z3385⟩,⟨⟨Z705,(R (R (R Z5034 u14 14) u45 45) u78 78),Z705,Z705⟩,⟨(R Z1654 u92 92),(R (R Z6554 u28 28) u92 92),(R Z1654 u92 92),(R Z1654 u92 92)⟩,Z2596,Z3665⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4094 u14 14) u48 48) u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z952 84),(R Z5453 u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u116 Z1863 116),(R (R Z7136 u28 28) u92 92),(R u116 Z1863 116),(R u116 Z1863 116)⟩,Z2864⟩,⟨⟨(R u71 Z329 71),(R (R Z4749 u14 14) u78 78),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1161 71),Z5814,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2081,(R (R Z7693 u28 28) u92 92),Z2081,Z2081⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨Z523,(R (R Z4947 u14 14) u78 78),Z523,Z523⟩,⟨(R Z1388 u92 92),Z6202,(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R u111 Z2336 111),Z3472⟩,⟨⟨(R u111 (R u71 Z751 71) 111),(R (R (R Z5050 u14 14) u78 78) u127 127),(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨(R u65 Z1703 65),Z6658,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u116 Z2646 116),Z3780⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4322,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1046,Z5593,Z1046,Z1046⟩,⟨(R u102 Z1954 102),(R (R Z7253 u28 28) u92 92),(R u102 Z1954 102),(R u102 Z1954 102)⟩,Z2914⟩,⟨⟨(R u71 Z361 71),Z4829,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1209 84),Z5855,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2189,(R (R Z7748 u28 28) u92 92),Z2189,Z2189⟩,(R u126 Z3301 126)⟩,⟨⟨Z553,(R (R Z4979 u14 14) u78 78),Z553,Z553⟩,⟨(R (R u93 Z1497 93) u125 125),(R (R Z6362 u28 28) u92 92),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,(R u111 Z2485 111),Z3530⟩,⟨⟨(R Z806 u78 78),Z5243,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1770,Z6814,Z1770,Z1770⟩,(R u116 (R u84 Z2711 84) 116),Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3882,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z869,Z5324,Z869,Z869⟩,⟨Z1822,(R (R Z6891 u28 28) u92 92),Z1822,Z1822⟩,(R u126 Z2803 126)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4510 u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1105,Z5678,Z1105,Z1105⟩,⟨(R u71 Z2013 71),(R (R Z7502 u28 28) u92 92),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u65 Z422 65),(R (R Z4888 u48 48) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 (R u93 Z1268 93) 121),Z6006,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,Z2239,Z3353⟩,⟨⟨Z594,(R (R (R Z5022 u14 14) u48 48) u78 78),Z594,Z594⟩,⟨Z1606,Z6498,Z1606,Z1606⟩,(R u121 Z2544 121),Z3619⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4058 u14 14) u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z915,Z5415,Z915,Z915⟩,⟨(R u116 Z1850 116),(R (R Z7072 u28 28) u92 92),(R u116 Z1850 116),(R u116 Z1850 116)⟩,Z2833⟩,⟨⟨(R u7 Z316 7),(R (R Z4734 u14 14) u78 78),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1129,(R Z5798 u48 48),Z1129,Z1129⟩,⟨(R u102 Z2059 102),(R (R Z7592 u28 28) u92 92),(R u102 Z2059 102),(R u102 Z2059 102)⟩,(R u57 Z3033 57)⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R Z4932 u14 14) u78 78),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R Z1338 u92 92),Z6126,(R Z1338 u92 92),(R Z1338 u92 92)⟩,Z2278,Z3422⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5038 u14 14) u48 48) u78 78),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1658 u92 92),Z6578,(R Z1658 u92 92),(R Z1658 u92 92)⟩,Z2613,Z3694⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4101 u14 14) u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z999 84),Z5479,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R Z1893 u38 38) u45 45),Z7163,(R (R Z1893 u38 38) u45 45),(R (R Z1893 u38 38) u45 45)⟩,(R Z2875 u127 127)⟩,⟨⟨(R u71 Z333 71),Z4779,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1169 71),(R (R Z5820 u45 45) u48 48),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2123 121),Z7723,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R Z3120 u92 92)⟩,⟨⟨Z535,(R (R (R Z4951 u14 14) u78 78) u127 127),Z535,Z535⟩,⟨(R Z1392 u92 92),Z6262,(R Z1392 u92 92),(R Z1392 u92 92)⟩,(R u111 Z2429 111),Z3495⟩,⟨⟨(R Z779 u14 14),(R (R Z5054 u14 14) u78 78),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u42 Z1714 42),(R (R Z6721 u28 28) u92 92),(R u42 Z1714 42),(R u42 Z1714 42)⟩,Z2656,Z3786⟩⟩,⟨⟨⟨Z141,Z4350,Z141,Z141⟩,⟨(R u93 Z1058 93),Z5620,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u102 Z1969 102),Z7277,(R u102 Z1969 102),(R u102 Z1969 102)⟩,(R u116 Z2922 116)⟩,⟨⟨(R u71 Z365 71),Z4840,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u84 Z1219 84),Z5864,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2210 u47 47),(R (R Z7754 u28 28) u92 92),(R Z2210 u47 47),(R Z2210 u47 47)⟩,(R u126 Z3305 126)⟩,⟨⟨Z561,(R (R Z4985 u14 14) u78 78),Z561,Z561⟩,⟨(R u126 (R u93 Z1533 93) 126),Z6378,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,(R u111 Z2489 111),Z3546⟩,⟨⟨(R Z810 u78 78),Z5253,(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1787,(R (R Z6839 u28 28) u92 92),Z1787,Z1787⟩,Z2735,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3886,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z886 u20 20),Z5347,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1829,(R (R Z6961 u28 28) u92 92),Z1829,Z1829⟩,(R u126 (R u102 Z2812 102) 126)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4646 u45 45) u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1112,(R Z5691 u48 48),Z1112,Z1112⟩,⟨(R u111 (R u71 Z2021 71) 111),(R (R Z7527 u28 28) u92 92),(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u65 Z430 65),Z4896,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1276 121),Z6034,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u42 Z2246 42),Z3372⟩,⟨⟨(R Z598 u92 92),(R (R Z5026 u14 14) u78 78),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R (R Z1631 u28 28) u64 64),Z6514,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,(R u121 Z2551 121),Z3645⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4062 u14 14) u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z935,Z5437,Z935,Z935⟩,⟨(R u116 Z1854 116),Z7090,(R u116 Z1854 116),(R u116 Z1854 116)⟩,Z2839⟩,⟨⟨(R u71 Z320 71),(R (R Z4739 u14 14) u78 78),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1139 7),Z5804,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u102 Z2068 102),Z7623,(R u102 Z2068 102),(R u102 Z2068 102)⟩,(R u121 Z3048 121)⟩,⟨⟨Z500,(R (R (R Z4936 u14 14) u78 78) u127 127),Z500,Z500⟩,⟨Z1355,Z6142,Z1355,Z1355⟩,(R Z2289 u106 106),Z3430⟩,⟨⟨(R u71 Z736 71),(R (R Z5042 u14 14) u78 78),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1672 1),Z6610,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R Z2634 u52 52),Z3716⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4107 u14 14) u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z5494,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u102 Z1900 102),(R (R Z7192 u28 28) u92 92),(R u102 Z1900 102),(R u102 Z1900 102)⟩,Z2888⟩,⟨⟨(R u7 Z337 7),Z4790,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1175 71),(R (R Z5827 u45 45) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2131 u106 106),(R (R Z7735 u28 28) u92 92),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u126 Z3204 126)⟩,⟨⟨Z543,(R (R (R Z4958 u14 14) u45 45) u78 78),Z543,Z543⟩,⟨(R u93 Z1478 93),(R (R Z6310 u28 28) u92 92),(R u93 Z1478 93),(R u93 Z1478 93)⟩,(R u111 Z2438 111),Z3503⟩,⟨⟨Z790,Z5206,Z790,Z790⟩,⟨(R u102 Z1744 102),Z6760,(R u102 Z1744 102),(R u102 Z1744 102)⟩,(R u116 (R u84 Z2699 84) 116),Z3805⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4421,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1072,Z5638,Z1072,Z1072⟩,⟨(R (R u102 Z1975 102) u110 110),(R (R Z7356 u28 28) u92 92),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u71 Z369 71),(R Z4848 u127 127),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1223,(R Z5871 u127 127),Z1223,Z1223⟩,⟨(R u111 Z2216 111),(R (R Z7762 u28 28) u92 92),(R u111 Z2216 111),(R u111 Z2216 111)⟩,Z3318⟩,⟨⟨(R Z572 u28 28),(R (R Z4989 u14 14) u78 78),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u126 Z1544 126),Z6406,(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R Z2506 u110 110),Z3563⟩,⟨⟨(R u1 Z821 1),Z5283,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1796,(R (R Z6843 u28 28) u92 92),Z1796,Z1796⟩,(R (R Z2744 u54 54) u61 61),Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3863,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z847 65),(R Z5306 u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1814,Z6859,Z1814,Z1814⟩,Z2764⟩,⟨⟨Z185,Z4449,Z185,Z185⟩,⟨Z1088,(R Z5646 u127 127),Z1088,Z1088⟩,⟨(R u7 Z1987 7),(R (R Z7445 u28 28) u92 92),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z2949 121)⟩,⟨⟨(R u1 Z392 1),Z4873,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1232,Z5978,Z1232,Z1232⟩,⟨Z2224,Z7822,Z2224,Z2224⟩,Z3328⟩,⟨⟨Z579,(R (R Z4996 u14 14) u78 78),Z579,Z579⟩,⟨(R u93 Z1580 93),Z6426,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u57 Z2522 57),Z3570⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4002,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z901 84),(R Z5362 u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1842 u52 52),(R (R Z6997 u28 28) u92 92),(R Z1842 u52 52),(R Z1842 u52 52)⟩,Z2825⟩,⟨⟨(R u102 Z286 102),Z4674,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1121,Z5702,Z1121,Z1121⟩,⟨Z2049,Z7557,Z2049,Z2049⟩,(R u57 Z3020 57)⟩,⟨⟨(R u42 Z456 42),(R (R Z4922 u14 14) u78 78),(R u42 Z456 42),(R u42 Z456 42)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z6074,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,(R u42 Z2257 42),Z3380⟩,⟨⟨(R u93 Z641 93),(R (R (R Z5031 u14 14) u45 45) u78 78),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1646,(R (R Z6542 u28 28) u92 92),Z1646,Z1646⟩,(R (R Z2585 u54 54) u58 58),Z3658⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4074 u14 14) u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z945 84),Z5450,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u116 Z1860 116),(R (R Z7130 u28 28) u92 92),(R u116 Z1860 116),(R u116 Z1860 116)⟩,Z2854⟩,⟨⟨(R u71 Z326 71),(R (R Z4746 u14 14) u78 78),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1148 7),Z5811,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2073,(R (R Z7689 u28 28) u92 92),Z2073,Z2073⟩,Z3071⟩,⟨⟨Z518,(R (R (R Z4944 u14 14) u45 45) u78 78),Z518,Z518⟩,⟨Z1379,Z6178,Z1379,Z1379⟩,(R Z2294 u106 106),Z3469⟩,⟨⟨(R u111 (R u71 Z746 71) 111),(R (R Z5047 u14 14) u78 78),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨(R u65 Z1698 65),Z6638,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u116 Z2642 116),Z3775⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4231,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R u84 Z1017 84) u92 92),(R Z5505 u127 127),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z1914,(R (R Z7250 u28 28) u92 92),Z1914,Z1914⟩,(R u116 Z2910 116)⟩,⟨⟨(R u7 Z342 7),Z4810,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1203 u20 20),(R (R Z5846 u48 48) u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u42 Z2151 42),(R (R Z7743 u28 28) u92 92),(R u42 Z2151 42),(R u42 Z2151 42)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z548,(R (R Z4963 u14 14) u78 78),Z548,Z548⟩,⟨(R u93 Z1490 93),Z6346,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R (R u111 Z2451 111) u127 127),Z3521⟩,⟨⟨Z803,Z5219,Z803,Z803⟩,⟨Z1765,Z6801,Z1765,Z1765⟩,(R u116 (R u84 Z2707 84) 116),Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3875,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z856 65),Z5315,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1818,Z6874,Z1818,Z1818⟩,(R Z2770 u125 125)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4498,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5674,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2007 71),(R (R Z7452 u28 28) u92 92),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u65 Z415 65),(R Z4883 u48 48),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1245 57),Z5994,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u111 Z2232 111),Z7845,(R u111 Z2232 111),(R u111 Z2232 111)⟩,Z3341⟩,⟨⟨Z587,(R (R Z5000 u14 14) u78 78),Z587,Z587⟩,⟨(R u93 Z1590 93),Z6474,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u121 Z2538 121),Z3615⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4042,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z905 84),Z5405,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u116 Z1847 116),Z7048,(R u116 Z1847 116),(R u116 Z1847 116)⟩,Z2829⟩,⟨⟨(R u7 Z304 7),(R Z4690 u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1126,(R Z5707 u127 127),Z1126,Z1126⟩,⟨(R Z2055 u48 48),(R (R Z7589 u28 28) u92 92),(R Z2055 u48 48),(R Z2055 u48 48)⟩,(R u57 Z3030 57)⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R (R Z4929 u14 14) u45 45) u78 78),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1322,Z6110,Z1322,Z1322⟩,Z2274,Z3386⟩,⟨⟨(R u7 Z707 7),(R (R (R (R Z5035 u14 14) u45 45) u78 78) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1655 u92 92),(R (R Z6566 u28 28) u92 92),(R Z1655 u92 92),(R Z1655 u92 92)⟩,(R u116 Z2598 116),Z3689⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4096 u14 14) u48 48) u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z958,Z5475,Z958,Z958⟩,⟨(R u116 Z1864 116),Z7147,(R u116 Z1864 116),(R u116 Z1864 116)⟩,(R Z2872 u127 127)⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4750 u14 14) u78 78) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1163 71),(R Z5815 u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 (R u42 Z2086 42) 57),(R (R Z7696 u28 28) u92 92),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨Z525,(R (R Z4948 u14 14) u78 78),Z525,Z525⟩,⟨(R Z1389 u92 92),Z6206,(R Z1389 u92 92),(R Z1389 u92 92)⟩,Z2339,Z3475⟩,⟨⟨Z758,(R (R Z5051 u14 14) u78 78),Z758,Z758⟩,⟨(R u65 Z1704 65),Z6670,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u116 Z2647 116),Z3782⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4334,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u93 Z1051 93),Z5594,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u102 Z1957 102),(R (R Z7256 u28 28) u92 92),(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u116 Z2916 116)⟩,⟨⟨(R u71 Z362 71),Z4832,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1212,(R Z5859 u127 127),Z1212,Z1212⟩,⟨Z2193,(R (R Z7749 u28 28) u92 92),Z2193,Z2193⟩,(R u126 Z3302 126)⟩,⟨⟨Z555,(R (R Z4982 u14 14) u78 78),Z555,Z555⟩,⟨(R (R u93 Z1498 93) u125 125),Z6366,(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,(R u111 Z2486 111),Z3531⟩,⟨⟨(R Z807 u78 78),Z5244,(R Z807 u78 78),(R Z807 u78 78)⟩,⟨Z1771,(R (R Z6819 u28 28) u92 92),Z1771,Z1771⟩,(R u116 (R u84 Z2712 84) 116),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3883,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z881,(R Z5326 u127 127),Z881,Z881⟩,⟨Z1823,(R (R Z6907 u28 28) u92 92),Z1823,Z1823⟩,(R u126 (R u102 Z2806 102) 126)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4511 u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1107,(R Z5679 u127 127),Z1107,Z1107⟩,⟨(R u71 Z2016 71),(R (R Z7512 u28 28) u92 92),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u65 Z424 65),Z4889,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1270 121),Z6010,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2242,Z3355⟩,⟨⟨(R Z595 u92 92),(R (R Z5023 u14 14) u78 78),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1614,Z6502,Z1614,Z1614⟩,(R u121 Z2547 121),Z3620⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4059 u14 14) u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z917,(R Z5416 u127 127),Z917,Z917⟩,⟨Z1851,Z7077,Z1851,Z1851⟩,Z2836⟩,⟨⟨(R u7 Z317 7),(R (R Z4735 u14 14) u78 78),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1132 7),(R Z5799 u48 48),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2061,(R (R Z7593 u28 28) u92 92),Z2061,Z2061⟩,(R u57 Z3034 57)⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R Z4933 u14 14) u78 78),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1339,(R (R Z6130 u28 28) u92 92),Z1339,Z1339⟩,Z2285,Z3424⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5039 u14 14) u48 48) u78 78),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1659,Z6582,Z1659,Z1659⟩,Z2625,Z3696⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4102 u14 14) u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z5480 u127 127),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R Z1894 u38 38),Z7169,(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R Z2876 u127 127)⟩,⟨⟨Z334,Z4781,Z334,Z334⟩,⟨(R u71 Z1171 71),(R (R (R Z5822 u45 45) u48 48) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2125 121),Z7729,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u126 Z3200 126)⟩,⟨⟨Z538,(R (R Z4953 u14 14) u78 78),Z538,Z538⟩,⟨Z1393,Z6294,Z1393,Z1393⟩,(R u111 Z2431 111),Z3498⟩,⟨⟨(R (R Z780 u14 14) u48 48),(R (R (R Z5055 u14 14) u78 78) u127 127),(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨(R u42 Z1720 42),(R (R Z6738 u28 28) u92 92),(R u42 Z1720 42),(R u42 Z1720 42)⟩,Z2665,Z3787⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4359,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u93 Z1060 93),Z5622,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R (R u102 Z1971 102) u110 110),Z7283,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,(R u116 Z2923 116)⟩,⟨⟨(R u71 Z366 71),(R Z4842 u48 48),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u84 Z1220 84),Z5866,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2212 u47 47),(R (R Z7755 u28 28) u92 92),(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R u126 Z3306 126)⟩,⟨⟨Z564,(R (R Z4986 u14 14) u78 78),Z564,Z564⟩,⟨(R u126 (R u93 Z1535 93) 126),Z6382,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,(R u111 Z2490 111),Z3547⟩,⟨⟨Z811,Z5254,Z811,Z811⟩,⟨Z1788,(R (R Z6840 u28 28) u92 92),Z1788,Z1788⟩,(R (R Z2740 u54 54) u61 61),Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3895,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z887 u20 20),Z5350,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1831,(R (R Z6972 u28 28) u92 92),Z1831,Z1831⟩,(R u126 Z2813 126)⟩,⟨⟨Z247,(R (R Z4648 u45 45) u127 127),Z247,Z247⟩,⟨Z1114,(R (R Z5692 u48 48) u127 127),Z1114,Z1114⟩,⟨(R u71 Z2022 71),(R (R Z7530 u28 28) u92 92),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u65 Z431 65),(R Z4897 u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1277 121),Z6046,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2250,Z3373⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R (R Z5027 u14 14) u78 78),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6518,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2556,Z3647⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4063 u14 14) u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z938 u20 20),Z5438,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u116 Z1856 116),(R (R Z7097 u28 28) u92 92),(R u116 Z1856 116),(R u116 Z1856 116)⟩,Z2840⟩,⟨⟨(R u71 Z321 71),(R (R Z4742 u14 14) u78 78),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1141 7),Z5807,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u102 Z2069 102),(R (R Z7633 u28 28) u92 92),(R u102 Z2069 102),(R u102 Z2069 102)⟩,(R u121 Z3058 121)⟩,⟨⟨Z503,(R (R Z4937 u14 14) u78 78),Z503,Z503⟩,⟨Z1358,Z6146,Z1358,Z1358⟩,(R Z2290 u106 106),Z3437⟩,⟨⟨(R u71 Z739 71),(R (R Z5043 u14 14) u78 78),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1689 65),Z6614,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R Z2635 u52 52),Z3719⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4111 u14 14) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1008 84),(R Z5498 u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u102 Z1902 102),(R (R Z7217 u28 28) u92 92),(R u102 Z1902 102),(R u102 Z1902 102)⟩,(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨⟨(R u7 Z338 7),Z4794,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1182,(R (R Z5831 u45 45) u127 127),Z1182,Z1182⟩,⟨(R u46 (R u42 Z2141 42) 46),(R (R Z7736 u28 28) u92 92),(R u46 (R u42 Z2141 42) 46),(R u46 (R u42 Z2141 42) 46)⟩,(R u126 Z3206 126)⟩,⟨⟨Z544,(R (R (R Z4959 u14 14) u48 48) u78 78),Z544,Z544⟩,⟨(R u93 Z1481 93),Z6318,(R u93 Z1481 93),(R u93 Z1481 93)⟩,(R u111 Z2440 111),Z3505⟩,⟨⟨Z791,Z5210,Z791,Z791⟩,⟨(R u102 Z1750 102),(R (R Z6769 u28 28) u92 92),(R u102 Z1750 102),(R u102 Z1750 102)⟩,(R u116 (R u84 Z2701 84) 116),Z3806⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4423,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1076,Z5639,Z1076,Z1076⟩,⟨(R (R u102 Z1976 102) u110 110),(R (R Z7357 u28 28) u92 92),(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 Z370 71),(R Z4869 u48 48),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1224,(R Z5872 u127 127),Z1224,Z1224⟩,⟨Z2219,(R (R Z7765 u28 28) u92 92),Z2219,Z2219⟩,Z3319⟩,⟨⟨Z573,(R (R (R Z4990 u14 14) u78 78) u127 127),Z573,Z573⟩,⟨Z1553,(R (R Z6410 u28 28) u92 92),Z1553,Z1553⟩,Z2507,Z3564⟩,⟨⟨(R u1 Z823 1),(R Z5284 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1799,(R (R Z6844 u28 28) u92 92),Z1799,Z1799⟩,Z2749,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3864,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z849 65),(R Z5309 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1815,Z6864,Z1815,Z1815⟩,(R Z2766 u125 125)⟩,⟨⟨(R u84 Z187 84),(R Z4486 u48 48),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R Z1097 u30 30),(R Z5649 u127 127),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u7 Z1990 7),(R (R Z7446 u28 28) u92 92),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z2951 121)⟩,⟨⟨(R u1 Z395 1),Z4874,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1235,Z5982,Z1235,Z1235⟩,⟨Z2225,Z7823,Z2225,Z2225⟩,Z3333⟩,⟨⟨Z581,(R (R Z4997 u14 14) u78 78),Z581,Z581⟩,⟨(R u93 Z1581 93),Z6434,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u57 Z2524 57),Z3572⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4014,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z902 84),Z5384,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1843 u52 52),(R (R Z7000 u28 28) u92 92),(R Z1843 u52 52),(R Z1843 u52 52)⟩,Z2826⟩,⟨⟨(R u102 Z289 102),Z4679,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1123,Z5703,Z1123,Z1123⟩,⟨(R (R Z2052 u38 38) u48 48),(R (R Z7568 u28 28) u92 92),(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,(R u57 Z3021 57)⟩,⟨⟨Z469,(R (R Z4924 u14 14) u78 78),Z469,Z469⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z6078,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,(R u42 Z2258 42),Z3382⟩,⟨⟨(R u93 Z644 93),(R (R (R Z5032 u14 14) u45 45) u78 78),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1652,(R (R Z6546 u28 28) u92 92),Z1652,Z1652⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),Z3661⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4091 u14 14) u45 45) u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z947 84),Z5451,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u116 Z1861 116),(R (R Z7132 u28 28) u92 92),(R u116 Z1861 116),(R u116 Z1861 116)⟩,Z2855⟩,⟨⟨(R u71 Z327 71),(R (R Z4747 u14 14) u78 78),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1149 7),Z5812,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2074,(R (R Z7690 u28 28) u92 92),Z2074,Z2074⟩,(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,⟨⟨Z519,(R (R (R Z4945 u14 14) u48 48) u78 78),Z519,Z519⟩,⟨Z1381,Z6190,Z1381,Z1381⟩,(R u111 Z2332 111),Z3470⟩,⟨⟨(R u71 Z748 71),(R (R Z5048 u14 14) u78 78),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1700 65),Z6650,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u116 Z2644 116),Z3776⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4239,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1023,(R Z5507 u127 127),Z1023,Z1023⟩,⟨Z1923,(R (R Z7251 u28 28) u92 92),Z1923,Z1923⟩,(R u116 Z2911 116)⟩,⟨⟨(R u7 Z343 7),(R Z4812 u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1205 u20 20),(R (R Z5851 u48 48) u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u46 (R u42 Z2154 42) 46),(R (R Z7744 u28 28) u92 92),(R u46 (R u42 Z2154 42) 46),(R u46 (R u42 Z2154 42) 46)⟩,(R (R (R Z3234 u47 47) u61 61) u64 64)⟩,⟨⟨Z550,(R (R Z4964 u14 14) u78 78),Z550,Z550⟩,⟨(R (R u93 Z1495 93) u125 125),Z6350,(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,(R (R u111 Z2452 111) u127 127),Z3524⟩,⟨⟨Z804,(R Z5221 u127 127),Z804,Z804⟩,⟨Z1767,Z6802,Z1767,Z1767⟩,(R u116 (R u84 Z2708 84) 116),Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3880,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z859,Z5318,Z859,Z859⟩,⟨Z1819,Z6877,Z1819,Z1819⟩,(R Z2771 u125 125)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4502,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5676,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u71 Z2010 71),Z7464,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u65 Z418 65),(R Z4884 u48 48),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1250 57),Z5998,(R u57 Z1250 57),(R u57 Z1250 57)⟩,(R u111 Z2233 111),Z3351⟩,⟨⟨Z590,(R (R (R Z5001 u14 14) u78 78) u127 127),Z590,Z590⟩,⟨(R u93 Z1591 93),Z6478,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u121 Z2541 121),Z3616⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4055 u14 14) u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z908,Z5409,Z908,Z908⟩,⟨Z1848,Z7049,Z1848,Z1848⟩,Z2830⟩,⟨⟨(R u7 Z314 7),(R Z4691 u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1127,(R (R Z5795 u45 45) u127 127),Z1127,Z1127⟩,⟨(R u102 Z2057 102),(R (R Z7590 u28 28) u92 92),(R u102 Z2057 102),(R u102 Z2057 102)⟩,(R u57 Z3031 57)⟩,⟨⟨(R (R Z489 u78 78) u106 106),(R (R (R Z4930 u14 14) u48 48) u78 78),(R (R Z489 u78 78) u106 106),(R (R Z489 u78 78) u106 106)⟩,⟨(R Z1336 u92 92),Z6114,(R Z1336 u92 92),(R Z1336 u92 92)⟩,Z2275,Z3388⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5036 u14 14) u48 48) u78 78),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1656,Z6570,Z1656,Z1656⟩,(R u116 Z2602 116),Z3690⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4098 u14 14) u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z969,Z5476,Z969,Z969⟩,⟨Z1866,Z7148,Z1866,Z1866⟩,(R Z2873 u127 127)⟩,⟨⟨(R u71 Z331 71),Z4772,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1165 71),(R Z5816 u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2099 57),Z7708,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u116 Z3105 116)⟩,⟨⟨Z526,(R (R Z4949 u14 14) u78 78),Z526,Z526⟩,⟨(R Z1390 u92 92),Z6214,(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R (R Z2346 u110 110) u125 125),Z3488⟩,⟨⟨Z764,(R (R Z5052 u14 14) u78 78),Z764,Z764⟩,⟨Z1706,Z6674,Z1706,Z1706⟩,(R u116 Z2649 116),Z3783⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4342 u48 48),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u93 Z1054 93),(R Z5597 u127 127),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u102 Z1962 102),Z7268,(R u102 Z1962 102),(R u102 Z1962 102)⟩,(R u116 Z2917 116)⟩,⟨⟨(R u71 Z363 71),Z4833,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1213 84),Z5860,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2198,(R (R Z7750 u28 28) u92 92),Z2198,Z2198⟩,(R u126 Z3303 126)⟩,⟨⟨Z557,(R (R (R Z4983 u14 14) u45 45) u78 78),Z557,Z557⟩,⟨(R (R u93 Z1499 93) u125 125),Z6370,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R u111 Z2487 111),Z3534⟩,⟨⟨(R Z808 u78 78),(R Z5246 u127 127),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1773,(R (R Z6829 u28 28) u92 92),Z1773,Z1773⟩,(R u116 Z2713 116),Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3884,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z882,Z5340,Z882,Z882⟩,⟨Z1825,(R (R Z6936 u28 28) u92 92),Z1825,Z1825⟩,(R u126 Z2807 126)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4618 u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1108,(R (R Z5686 u45 45) u127 127),Z1108,Z1108⟩,⟨(R u111 (R u71 Z2018 71) 111),(R (R Z7524 u28 28) u92 92),(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u65 Z427 65),Z4891,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1271 121),Z6014,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u42 Z2244 42),Z3357⟩,⟨⟨(R Z596 u92 92),(R (R Z5024 u14 14) u78 78),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6506,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u121 Z2548 121),Z3642⟩⟩,⟨⟨⟨Z35,(R (R Z4060 u14 14) u78 78),Z35,Z35⟩,⟨Z928,Z5431,Z928,Z928⟩,⟨(R u116 Z1852 116),Z7078,(R u116 Z1852 116),(R u116 Z1852 116)⟩,Z2837⟩,⟨⟨(R u71 Z318 71),(R (R Z4736 u14 14) u78 78),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1135 7),(R Z5800 u48 48),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2064,(R (R Z7596 u28 28) u92 92),Z2064,Z2064⟩,(R u121 Z3046 121)⟩,⟨⟨Z493,(R (R Z4934 u14 14) u78 78),Z493,Z493⟩,⟨(R Z1340 u92 92),Z6134,(R Z1340 u92 92),(R Z1340 u92 92)⟩,Z2286,Z3425⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5040 u14 14) u48 48) u78 78),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1663 1),Z6602,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2626,Z3708⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4103 u14 14) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1002 84),(R (R Z5487 u45 45) u127 127),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R Z1896 u38 38) u45 45),Z7175,(R (R Z1896 u38 38) u45 45),(R (R Z1896 u38 38) u45 45)⟩,(R Z2877 u127 127)⟩,⟨⟨(R u7 Z335 7),Z4782,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1172 71),(R Z5823 u45 45),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2126 121),(R (R Z7733 u28 28) u92 92),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u126 Z3201 126)⟩,⟨⟨Z540,(R (R Z4954 u14 14) u78 78),Z540,Z540⟩,⟨(R u93 Z1475 93),Z6298,(R u93 Z1475 93),(R u93 Z1475 93)⟩,(R u111 Z2432 111),Z3500⟩,⟨⟨(R (R Z782 u14 14) u48 48),(R (R (R Z5056 u14 14) u78 78) u127 127),(R (R Z782 u14 14) u48 48),(R (R Z782 u14 14) u48 48)⟩,⟨(R u42 Z1726 42),Z6749,(R u42 Z1726 42),(R u42 Z1726 42)⟩,(R u116 Z2695 116),Z3789⟩⟩,⟨⟨⟨Z163,(R Z4366 u127 127),Z163,Z163⟩,⟨(R u93 Z1064 93),Z5623,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R (R u102 Z1972 102) u110 110),Z7294,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,Z2928⟩,⟨⟨(R u71 Z367 71),Z4845,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u84 Z1221 84),(R Z5868 u127 127),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2213,(R (R Z7758 u28 28) u92 92),Z2213,Z2213⟩,(R Z3315 u127 127)⟩,⟨⟨(R Z569 u28 28),(R (R Z4987 u14 14) u78 78),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u126 Z1539 126),Z6386,(R u126 Z1539 126),(R u126 Z1539 126)⟩,Z2498,Z3548⟩,⟨⟨(R u1 Z814 1),(R Z5257 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1791,(R (R Z6841 u28 28) u92 92),Z1791,Z1791⟩,(R (R Z2741 u54 54) u61 61),Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3974 u14 14) u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z891 84),(R Z5351 u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1833,(R (R Z6982 u28 28) u92 92),Z1833,Z1833⟩,(R u126 (R u102 Z2815 102) 126)⟩,⟨⟨(R Z268 u14 14),(R Z4654 u48 48),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1116,Z5698,Z1116,Z1116⟩,⟨(R u111 (R u71 Z2023 71) 111),Z7547,(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z436,Z4901,Z436,Z436⟩,⟨(R u121 (R u93 Z1279 93) 121),Z6050,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,Z2251,Z3375⟩,⟨⟨(R (R Z621 u14 14) u45 45),(R (R (R Z5028 u14 14) u78 78) u127 127),(R (R Z621 u14 14) u45 45),(R (R Z621 u14 14) u45 45)⟩,⟨Z1635,Z6530,Z1635,Z1635⟩,Z2560,Z3649⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4064 u14 14) u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z940 u20 20),Z5440,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1857,(R (R Z7118 u28 28) u92 92),Z1857,Z1857⟩,Z2848⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4743 u14 14) u45 45) u78 78),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1143 7),Z5808,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u102 Z2070 102),(R (R Z7644 u28 28) u92 92),(R u102 Z2070 102),(R u102 Z2070 102)⟩,(R u121 Z3059 121)⟩,⟨⟨Z514,(R (R Z4939 u14 14) u78 78),Z514,Z514⟩,⟨(R Z1364 u28 28),Z6150,(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R Z2291 u106 106),Z3441⟩,⟨⟨(R u111 (R u71 Z740 71) 111),(R (R Z5044 u14 14) u78 78),(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨(R u65 Z1692 65),Z6626,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R Z2637 u52 52),Z3722⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4114 u14 14) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z5500,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u102 Z1903 102),(R (R Z7228 u28 28) u92 92),(R u102 Z1903 102),(R u102 Z1903 102)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨⟨(R u7 Z339 7),Z4796,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1191,(R Z5841 u48 48),Z1191,Z1191⟩,⟨(R u46 (R u42 Z2143 42) 46),(R (R Z7737 u28 28) u92 92),(R u46 (R u42 Z2143 42) 46),(R u46 (R u42 Z2143 42) 46)⟩,(R u126 Z3208 126)⟩,⟨⟨Z545,(R (R Z4960 u14 14) u78 78),Z545,Z545⟩,⟨(R u93 Z1484 93),Z6322,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R (R u111 Z2448 111) u127 127),Z3506⟩,⟨⟨Z794,Z5213,Z794,Z794⟩,⟨(R u102 Z1751 102),(R (R Z6783 u28 28) u92 92),(R u102 Z1751 102),(R u102 Z1751 102)⟩,(R u116 (R u84 Z2702 84) 116),Z3818⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4434,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1077,Z5641,Z1077,Z1077⟩,⟨Z1977,(R (R Z7413 u28 28) u92 92),Z1977,Z1977⟩,(R u57 Z2946 57)⟩,⟨⟨Z386,Z4870,Z386,Z386⟩,⟨(R u84 Z1225 84),Z5954,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u111 Z2220 111),Z7798,(R u111 Z2220 111),(R u111 Z2220 111)⟩,Z3321⟩,⟨⟨Z574,(R (R Z4993 u14 14) u78 78),Z574,Z574⟩,⟨Z1558,Z6414,Z1558,Z1558⟩,(R u57 Z2509 57),Z3566⟩,⟨⟨(R u1 Z825 1),Z5299,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1805,(R (R Z6847 u28 28) u92 92),Z1805,Z1805⟩,Z2752,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3866,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z851 65),Z5310,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1816,Z6865,Z1816,Z1816⟩,(R Z2767 u125 125)⟩,⟨⟨Z189,Z4490,Z189,Z189⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5652 u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1993 7),(R (R Z7448 u28 28) u92 92),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z2952 121)⟩,⟨⟨(R u1 Z396 1),(R Z4875 u127 127),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u57 Z1239 57),Z5986,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u111 Z2226 111),Z7826,(R u111 Z2226 111),(R u111 Z2226 111)⟩,Z3335⟩,⟨⟨Z583,(R (R Z4998 u14 14) u78 78),Z583,Z583⟩,⟨(R u93 Z1582 93),Z6446,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u57 Z2525 57),Z3575⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4022 u48 48),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z903 84),Z5387,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1845,Z7033,Z1845,Z1845⟩,Z2827⟩,⟨⟨(R u102 Z292 102),Z4682,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1124,(R Z5704 u127 127),Z1124,Z1124⟩,⟨(R Z2053 u38 38),(R (R Z7578 u28 28) u92 92),(R Z2053 u38 38),(R Z2053 u38 38)⟩,(R u57 Z3022 57)⟩,⟨⟨Z480,(R (R Z4925 u14 14) u78 78),Z480,Z480⟩,⟨(R (R Z1312 u28 28) u58 58),Z6086,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,Z2262,Z3384⟩,⟨⟨(R Z647 u78 78),(R (R (R Z5033 u14 14) u45 45) u78 78),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R Z1653 u92 92),(R (R Z6550 u28 28) u92 92),(R Z1653 u92 92),(R Z1653 u92 92)⟩,(R u116 Z2589 116),Z3663⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4092 u14 14) u45 45) u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z948 84),Z5452,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1862,(R (R Z7133 u28 28) u92 92),Z1862,Z1862⟩,Z2863⟩,⟨⟨(R u71 Z328 71),(R (R Z4748 u14 14) u78 78),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1158 71),(R Z5813 u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2076,(R (R Z7692 u28 28) u92 92),Z2076,Z2076⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨Z522,(R (R Z4946 u14 14) u78 78),Z522,Z522⟩,⟨Z1386,(R (R Z6194 u28 28) u92 92),Z1386,Z1386⟩,(R u111 Z2334 111),Z3471⟩,⟨⟨(R u111 (R u71 Z749 71) 111),(R (R Z5049 u14 14) u78 78),(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨(R u65 Z1701 65),Z6654,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u116 Z2645 116),Z3778⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4283 u45 45),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1044 u29 29),Z5589,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u102 Z1951 102),(R (R Z7252 u28 28) u92 92),(R u102 Z1951 102),(R u102 Z1951 102)⟩,Z2912⟩,⟨⟨(R u7 Z344 7),Z4826,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1207 u20 20),(R (R Z5852 u48 48) u127 127),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R u42 Z2160 42) u58 58),(R (R Z7747 u28 28) u92 92),(R (R u42 Z2160 42) u58 58),(R (R u42 Z2160 42) u58 58)⟩,(R (R (R Z3235 u47 47) u61 61) u64 64)⟩,⟨⟨Z551,(R (R (R Z4965 u14 14) u78 78) u127 127),Z551,Z551⟩,⟨(R (R u93 Z1496 93) u125 125),Z6358,(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,(R (R u111 Z2453 111) u127 127),Z3528⟩,⟨⟨(R Z805 u78 78),Z5235,(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1768,(R (R Z6808 u28 28) u92 92),Z1768,Z1768⟩,(R u116 (R u84 Z2710 84) 116),Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3881,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z864,Z5321,Z864,Z864⟩,⟨Z1820,Z6880,Z1820,Z1820⟩,(R u126 Z2800 126)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4509 u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1103,Z5677,Z1103,Z1103⟩,⟨(R u111 (R u71 Z2012 71) 111),(R (R Z7491 u28 28) u92 92),(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u65 Z421 65),(R Z4887 u48 48),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1265 121),Z6002,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u111 Z2234 111),Z3352⟩,⟨⟨(R Z593 u92 92),(R (R (R Z5021 u14 14) u45 45) u78 78),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R Z1604 u127 127),(R (R Z6494 u28 28) u92 92),(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R u121 Z2542 121),Z3617⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4057 u14 14) u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z909,(R Z5411 u127 127),Z909,Z909⟩,⟨Z1849,Z7063,Z1849,Z1849⟩,Z2832⟩,⟨⟨(R u7 Z315 7),Z4711,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1128,(R Z5796 u48 48),Z1128,Z1128⟩,⟨(R u102 Z2058 102),(R (R Z7591 u28 28) u92 92),(R u102 Z2058 102),(R u102 Z2058 102)⟩,(R u57 Z3032 57)⟩,⟨⟨(R Z490 u106 106),(R (R Z4931 u14 14) u78 78),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R Z1337 u92 92),Z6118,(R Z1337 u92 92),(R Z1337 u92 92)⟩,Z2277,Z3390⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5037 u14 14) u48 48) u78 78),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1657 u92 92),Z6574,(R Z1657 u92 92),(R Z1657 u92 92)⟩,Z2611,Z3691⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4099 u14 14) u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z997 84),Z5478,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1871,Z7154,Z1871,Z1871⟩,Z2874⟩,⟨⟨(R u71 Z332 71),Z4775,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1167 71),(R (R Z5819 u45 45) u48 48),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2121 121),Z7714,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u116 Z3114 116)⟩,⟨⟨Z529,(R (R Z4950 u14 14) u78 78),Z529,Z529⟩,⟨(R Z1391 u92 92),Z6218,(R Z1391 u92 92),(R Z1391 u92 92)⟩,(R u111 Z2428 111),Z3489⟩,⟨⟨Z775,(R (R (R Z5053 u14 14) u78 78) u127 127),Z775,Z775⟩,⟨Z1712,Z6698,Z1712,Z1712⟩,Z2651,Z3784⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4346,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1056,Z5619,Z1056,Z1056⟩,⟨(R u102 Z1963 102),Z7274,(R u102 Z1963 102),(R u102 Z1963 102)⟩,(R u116 Z2921 116)⟩,⟨⟨(R u71 Z364 71),Z4836,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u84 Z1215 84),(R Z5862 u127 127),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2204,(R (R Z7753 u28 28) u92 92),Z2204,Z2204⟩,(R u126 Z3304 126)⟩,⟨⟨Z559,(R (R (R Z4984 u14 14) u48 48) u78 78),Z559,Z559⟩,⟨(R u126 (R u93 Z1530 93) 126),Z6374,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,(R u111 Z2488 111),Z3545⟩,⟨⟨Z809,Z5249,Z809,Z809⟩,⟨Z1782,Z6835,Z1782,Z1782⟩,Z2719,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3885,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z884,Z5343,Z884,Z884⟩,⟨Z1827,(R (R Z6949 u28 28) u92 92),Z1827,Z1827⟩,(R u126 Z2809 126)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4627 u45 45),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1110,(R Z5689 u48 48),Z1110,Z1110⟩,⟨(R u71 Z2019 71),(R (R Z7526 u28 28) u92 92),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u65 Z428 65),Z4895,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z6026,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,(R u42 Z2245 42),Z3359⟩,⟨⟨(R Z597 u92 92),(R (R Z5025 u14 14) u78 78),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6510,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u121 Z2550 121),Z3644⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4061 u14 14) u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z932,Z5434,Z932,Z932⟩,⟨Z1853,(R (R Z7085 u28 28) u92 92),Z1853,Z1853⟩,Z2838⟩,⟨⟨(R u71 Z319 71),(R (R Z4738 u14 14) u78 78),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1137 7),(R (R Z5801 u48 48) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u102 Z2067 102),Z7614,(R u102 Z2067 102),(R u102 Z2067 102)⟩,(R u121 Z3047 121)⟩,⟨⟨Z497,(R (R Z4935 u14 14) u78 78),Z497,Z497⟩,⟨Z1341,Z6138,Z1341,Z1341⟩,Z2287,Z3427⟩,⟨⟨(R u71 Z733 71),(R (R (R (R Z5041 u14 14) u48 48) u78 78) u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1666 1),Z6606,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2632,Z3713⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4105 u14 14) u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R (R Z5493 u48 48) u127 127),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u102 Z1899 102),Z7189,(R u102 Z1899 102),(R u102 Z1899 102)⟩,Z2878⟩,⟨⟨(R u7 Z336 7),(R Z4783 u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1174 71),(R Z5824 u45 45),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2128 121),(R (R Z7734 u28 28) u92 92),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u126 Z3203 126)⟩,⟨⟨Z541,(R (R Z4957 u14 14) u78 78),Z541,Z541⟩,⟨(R u93 Z1476 93),Z6306,(R u93 Z1476 93),(R u93 Z1476 93)⟩,(R u111 Z2434 111),Z3501⟩,⟨⟨(R Z783 u48 48),Z5196,(R Z783 u48 48),(R Z783 u48 48)⟩,⟨(R u102 Z1739 102),(R (R Z6754 u28 28) u92 92),(R u102 Z1739 102),(R u102 Z1739 102)⟩,(R u116 (R u84 Z2696 84) 116),Z3803⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4368 u127 127),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u93 Z1067 93),(R Z5624 u127 127),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R (R u102 Z1974 102) u110 110),(R (R Z7322 u28 28) u92 92),(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u71 Z368 71),Z4847,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1222,Z5869,Z1222,Z1222⟩,⟨(R Z2215 u47 47),(R (R Z7759 u28 28) u92 92),(R Z2215 u47 47),(R Z2215 u47 47)⟩,Z3317⟩,⟨⟨(R Z571 u28 28),(R (R Z4988 u14 14) u78 78),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R u126 Z1541 126),Z6398,(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2499,Z3550⟩,⟨⟨(R u1 Z817 1),Z5282,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1794,(R (R Z6842 u28 28) u92 92),Z1794,Z1794⟩,(R (R Z2743 u54 54) u61 61),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3975 u14 14) u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z892 84),Z5354,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1836,(R (R Z6994 u28 28) u92 92),Z1836,Z1836⟩,(R u126 Z2816 126)⟩,⟨⟨(R (R Z269 u14 14) u38 38),(R Z4666 u48 48),(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨Z1118,Z5699,Z1118,Z1118⟩,⟨Z2030,Z7548,Z2030,Z2030⟩,Z3018⟩,⟨⟨Z440,(R Z4902 u127 127),Z440,Z440⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R Z6062 u28 28) u92 92),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,Z2252,Z3376⟩,⟨⟨(R u93 Z637 93),(R (R (R (R Z5029 u14 14) u45 45) u48 48) u78 78),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1640,(R (R Z6534 u28 28) u92 92),Z1640,Z1640⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),Z3651⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4070 u14 14) u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z942 u20 20),(R Z5442 u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u116 Z1858 116),(R (R Z7128 u28 28) u92 92),(R u116 Z1858 116),(R u116 Z1858 116)⟩,Z2850⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4744 u14 14) u48 48) u78 78),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1145 7),Z5809,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u102 Z2071 102),(R (R Z7647 u28 28) u92 92),(R u102 Z2071 102),(R u102 Z2071 102)⟩,(R u121 Z3060 121)⟩,⟨⟨Z515,(R (R Z4940 u14 14) u78 78),Z515,Z515⟩,⟨(R Z1365 u28 28),Z6154,(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R Z2292 u106 106),Z3443⟩,⟨⟨(R u71 Z742 71),(R (R Z5045 u14 14) u78 78),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1694 65),Z6630,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R Z2638 u52 52),Z3756⟩⟩,⟨⟨⟨Z88,(R (R Z4115 u14 14) u78 78),Z88,Z88⟩,⟨(R u116 (R u84 Z1012 84) 116),Z5501,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u102 Z1905 102),(R (R Z7238 u28 28) u92 92),(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨⟨(R u7 Z340 7),Z4807,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1197,(R Z5843 u48 48),Z1197,Z1197⟩,⟨(R u46 (R u42 Z2147 42) 46),(R (R Z7740 u28 28) u92 92),(R u46 (R u42 Z2147 42) 46),(R u46 (R u42 Z2147 42) 46)⟩,(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩,⟨⟨Z546,(R (R Z4961 u14 14) u78 78),Z546,Z546⟩,⟨(R u93 Z1485 93),Z6326,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u111 Z2449 111),Z3517⟩,⟨⟨Z801,Z5216,Z801,Z801⟩,⟨(R u102 Z1757 102),(R (R Z6796 u28 28) u92 92),(R u102 Z1757 102),(R u102 Z1757 102)⟩,(R u116 Z2704 116),Z3823⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4441 u48 48),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1079,(R Z5642 u127 127),Z1079,Z1079⟩,⟨(R u7 Z1981 7),Z7418,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z2947 57)⟩,⟨⟨Z387,Z4871,Z387,Z387⟩,⟨(R u84 Z1226 84),Z5970,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u111 Z2221 111),Z7799,(R u111 Z2221 111),(R u111 Z2221 111)⟩,Z3325⟩,⟨⟨Z576,(R (R (R Z4994 u14 14) u45 45) u78 78),Z576,Z576⟩,⟨Z1559,Z6418,Z1559,Z1559⟩,(R u57 Z2512 57),Z3568⟩,⟨⟨(R u65 Z843 65),Z5301,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1808,Z6856,Z1808,Z1808⟩,Z2755,Z3861⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28113 ok28113)
