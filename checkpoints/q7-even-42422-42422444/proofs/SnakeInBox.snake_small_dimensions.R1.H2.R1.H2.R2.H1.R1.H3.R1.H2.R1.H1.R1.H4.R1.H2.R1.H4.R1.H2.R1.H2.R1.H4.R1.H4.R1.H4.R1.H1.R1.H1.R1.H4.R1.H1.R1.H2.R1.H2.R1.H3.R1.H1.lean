import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s29859 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3440993) (lf 90117) (lf 90117)) (node (lf 15100813469) (lf 105565196386356) (lf 15100813469) (lf 15100813469)) (node (lf 106115624272048) (lf 1103509463195516966) (lf 106115624272048) (lf 106115624272048)) (node (lf 16712016103) (lf 7305658338692754096160) (lf 16712016103) (lf 16712016103))) (node (node (lf 1269899) (lf 954862082686615563) (lf 1269899) (lf 1269899)) (node (lf 1044936280432230564) (lf 8855392024062220468288) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 981897982089117834) (lf 6493920521460625080328) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 62129856913457) (lf 118759605272624) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1812127763) (lf 1144040758250029158) (lf 1812127763) (lf 1812127763)) (node (lf 16174686383) (lf 8855446081551400173658) (lf 16174686383) (lf 16174686383)) (node (lf 186922681532436) (lf 7453376393276635529224) (lf 186922681532436) (lf 186922681532436)) (node (lf 1121531563521802424) (lf 8560289158177139441734) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10404098780955983101962) (lf 128653330300956) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 1515703) (lf 1103478675124649996) (lf 1515703) (lf 1515703)) (node (lf 9371954918371161129118) (lf 8781587004781436207116) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3277089))) (node (node (node (lf 1335431) (lf 3482023) (lf 1335431) (lf 1335431)) (node (lf 11476967587) (lf 9371900851529957670964) (lf 11476967587) (lf 11476967587)) (node (lf 15235342531) (lf 1103503966308384816) (lf 15235342531) (lf 15235342531)) (node (lf 131407411765419) (lf 7674737335355692335136) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 647185) (lf 12885426187) (lf 647185) (lf 647185)) (node (lf 26941055131685) (lf 123151745466444) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449747535) (lf 7674539163777948139528) (lf 7449747535) (lf 7449747535)) (node (lf 1085498367919587504) (lf 1044939579503476798) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10182981046450943836164) (lf 9371720694350722990108) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 3691405347) (lf 139653010145376) (lf 3691405347) (lf 3691405347)) (node (lf 15101272277) (lf 5534689831825006821388) (lf 15101272277) (lf 15101272277)) (lf 140204243271870)) (node (node (lf 18143888187405) (lf 8486313016404165951532) (lf 18143888187405) (lf 18143888187405)) (node (lf 12013887643) (lf 1103490770289606676) (lf 12013887643) (lf 12013887643)) (node (lf 123709622460577) (lf 7305793440084505690132) (lf 123709622460577) (lf 123709622460577)) (lf 3260721))) (node (node (node (lf 4630618117) (lf 3416479) (lf 4630618117) (lf 4630618117)) (node (lf 810742502000967812) (lf 136351522422836) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 6912794691) (lf 1103496271069052996) (lf 6912794691) (lf 6912794691)) (node (lf 69826572574799) (lf 855785095410728998) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1433735) (lf 1035944471588290644) (lf 1433735) (lf 1433735)) (node (lf 1062946280693907596) (lf 14227783764) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 16040845519) (lf 7305658325498614562824) (lf 16040845519) (lf 16040845519)) (node (lf 1859763) (lf 1044946176573243466) (lf 1859763) (lf 1859763))) (node (node (lf 10256777031044682629126) (lf 7822284264148849655836) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1098979476296319124) (lf 136355548954736) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 999920078253801626) (lf 8781316788803793485836) (lf 999920078253801626) (lf 999920078253801626)) (lf 3211529)) (node (node (lf 1302559) (lf 9150449846254446313516) (lf 1302559) (lf 1302559)) (node (lf 69823216672799) (lf 1103492969715548186) (lf 69823216672799) (lf 69823216672799)) (node (lf 61029942616135) (lf 7305631311597431685142) (lf 61029942616135) (lf 61029942616135)) (lf 3408201))) (node (node (node (lf 319495) (lf 954848888546885643) (lf 319495) (lf 319495)) (node (lf 11879637129) (lf 9150566945342316298294) (lf 11879637129) (lf 11879637129)) (node (lf 7047094341) (lf 134705074339934) (lf 7047094341) (lf 7047094341)) (node (lf 140203907735727) (lf 8560226090190170095654) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 5436219409) (lf 15033171979) (lf 5436219409) (lf 5436219409)) (node (lf 12819243183) (lf 1144034160575987798) (lf 12819243183) (lf 12819243183)) (node (lf 1080987069898670224) (lf 118759604944904) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 7986667575) (lf 8191291221909447508030) (lf 7986667575) (lf 7986667575))) (node (node (lf 12416458901) (lf 8855392004271011168284) (lf 12416458901) (lf 12416458901)) (node (lf 100617327796375) (lf 134702523547656) (lf 100617327796375) (lf 100617327796375)) (node (lf 69825364451359) (lf 909828289194442764) (lf 69825364451359) (lf 69825364451359)) (lf 3227925)) (node (node (lf 12819095707) (lf 9371954890327439704108) (lf 12819095707) (lf 12819095707)) (node (lf 17114325175) (lf 1103489671851704356) (lf 17114325175) (lf 17114325175)) (node (lf 135805726941351) (lf 972886381230080022) (lf 135805726941351) (lf 135805726941351)) (lf 3473749)))) (node (node (node (node (lf 286731) (lf 3359083) (lf 286731) (lf 286731)) (node (lf 12953329809) (lf 954862082686812212) (lf 12953329809) (lf 12953329809)) (node (lf 1597507) (lf 1103489672254357546) (lf 1597507) (lf 1597507)) (node (lf 61030076801099) (lf 7305703374689027883040) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 80999653353768227677749252) (lf 12080734260) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1044936280432214152) (lf 8855419045659984740416) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 8634058124478159274122) (lf 7674512142180183867400) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1657386792662138928) (lf 972885283463266352) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 14161191059) (lf 1144050653250650123) (lf 14161191059) (lf 14161191059)) (node (lf 16174686381) (lf 131956025983066) (lf 16174686381) (lf 16174686381)) (node (lf 121510330671253) (lf 8560181037701221892104) (lf 121510330671253) (lf 121510330671253)) (node (lf 2007261) (lf 999917878491463760) (lf 2007261) (lf 2007261))) (node (node (lf 120407194837147) (lf 8634112140179386712092) (lf 120407194837147) (lf 120407194837147)) (node (lf 12953526453) (lf 1103496267310956556) (lf 12953526453) (lf 12953526453)) (node (lf 53332689952801) (lf 828750302298767380) (lf 53332689952801) (lf 53332689952801)) (lf 3162407))) (node (node (node (lf 1597579) (lf 3473779) (lf 1597579) (lf 1597579)) (node (lf 12013854883) (lf 1035926877187522612) (lf 12013854883) (lf 12013854883)) (node (lf 1613893) (lf 134703463465030) (lf 1613893) (lf 1613893)) (node (lf 1071986469458493610) (lf 8560226086891635212320) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 647199) (lf 1116998270033264704) (lf 647199) (lf 647199)) (node (lf 3288702989) (lf 1080983764853276748) (lf 3288702989) (lf 3288702989)) (node (lf 6375989319) (lf 7231844327605877866504) (lf 6375989319) (lf 6375989319)) (node (lf 974947) (lf 118760410644548) (lf 974947) (lf 974947))) (node (node (lf 10537312389) (lf 98966515908636) (lf 10537312389) (lf 10537312389)) (node (lf 12148170899) (lf 9150639026026098540640) (lf 12148170899) (lf 12148170899)) (node (lf 1794139) (lf 6124985642184786214924) (lf 1794139) (lf 1794139)) (lf 3162371)) (node (node (lf 88521223397525) (lf 7084369473998944649260) (lf 88521223397525) (lf 88521223397525)) (node (lf 11946770586) (lf 1103472078725873686) (lf 11946770586) (lf 11946770586)) (node (lf 1013431976446263456) (lf 8560172037099036901396) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3522871))) (node (node (node (lf 9463472261) (lf 3441023) (lf 9463472261) (lf 9463472261)) (node (lf 10847144907794593103878) (lf 9372026952319524274228) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 127007486173379) (lf 1103512763743715396) (lf 127007486173379) (lf 127007486173379)) (node (lf 110621361578709332567834670) (lf 936849888703545382) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 1695919) (lf 123154362794070) (lf 1695919) (lf 1695919)) (node (lf 3288719403) (lf 126458065109076) (lf 3288719403) (lf 3288719403)) (node (lf 6510223437) (lf 7231889363602151653384) (lf 6510223437) (lf 6510223437)) (node (lf 2007253) (lf 1071971072872398928) (lf 2007253) (lf 2007253))) (node (node (lf 12282224791) (lf 105563585773596) (lf 12282224791) (lf 12282224791)) (node (lf 1499191) (lf 9150666053121420951658) (lf 1499191) (lf 1499191)) (node (lf 14832853149) (lf 7305604284502109274124) (lf 14832853149) (lf 14832853149)) (lf 3178765)) (node (node (lf 6375612447) (lf 9150539918246993887276) (lf 6375612447) (lf 6375612447)) (node (lf 11732696719070564040734) (lf 134702523744288) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 108203214782563847118798918) (lf 7305703369191469744150) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3195211))) (node (node (node (lf 1368199) (lf 10469212167) (lf 1368199) (lf 1368199)) (node (lf 15637733513) (lf 128655075131446) (lf 15637733513) (lf 15637733513)) (node (lf 1477237857751449668) (lf 1103512765488545886) (lf 1477237857751449668) (lf 1477237857751449668)) (node (lf 140203773485263) (lf 891813892698193962) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 14026940557) (lf 1117015860944044043) (lf 14026940557) (lf 14026940557)) (node (lf 16040452267) (lf 1117015860944044118) (lf 16040452267) (lf 16040452267)) (node (lf 6107603027) (lf 7231979435594699227144) (lf 6107603027) (lf 6107603027)) (node (lf 17114783975) (lf 972891881875308612) (lf 17114783975) (lf 17114783975))) (node (node (lf 14564139157) (lf 1035913683047989276) (lf 14564139157) (lf 14564139157)) (node (lf 7010591510958326464662) (lf 1103492968507588616) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 105785658228184424395685918) (lf 1071957875780075532) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3227927)) (node (node (lf 14966841503) (lf 136350985551916) (lf 14966841503) (lf 14966841503)) (node (lf 140200551833759) (lf 1103503965503078436) (lf 140200551833759) (lf 140200551833759)) (node (lf 9076870068535266394278) (lf 1044953870872936470) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3424599)))) (node (node (node (node (lf 548899) (lf 3506539) (lf 548899) (lf 548899)) (node (lf 8265006124671624773776) (lf 954862082821095476) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 6644392003) (lf 1103509463463952426) (lf 6644392003) (lf 6644392003)) (node (lf 1630363545429098538) (lf 118759605141536) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 95118293049477) (lf 1144013269854748683) (lf 95118293049477) (lf 95118293049477)) (node (lf 10994736874783047434250) (lf 9371954901322555981888) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 44535388872717) (lf 828744803935240200) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507192074449) (lf 8191246178216592326704) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12013756563) (lf 774704902915325980) (lf 12013756563) (lf 12013756563)) (node (lf 12953460881) (lf 9150639022727563657306) (lf 12953460881) (lf 12953460881)) (node (lf 9003002017000365523092) (lf 972891877848776712) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 69826438225983) (lf 1044957173837004894) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14698143899) (lf 9371999917527620468764) (lf 14698143899) (lf 14698143899)) (node (lf 16711622837) (lf 1103512759985618956) (lf 16711622837) (lf 16711622837)) (node (lf 193520556703776) (lf 7231871355800711905300) (lf 193520556703776) (lf 193520556703776)) (lf 3309863))) (node (node (node (lf 7158066364012550996100) (lf 3408249) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10773132750418740527108) (lf 8486484157588052852788) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 14228693186) (lf 134705074077790) (lf 14228693186) (lf 14228693186)) (node (lf 15906726061) (lf 7674728330355460833316) (lf 15906726061) (lf 15906726061))) (node (node (lf 1187975) (lf 1105996) (lf 1187975) (lf 1187975)) (node (lf 130303739125925) (lf 15435874380) (lf 130303739125925) (lf 130303739125925)) (node (lf 14027448519) (lf 8560009900915381501960) (lf 14027448519) (lf 14027448519)) (node (lf 2023669) (lf 936857586492899398) (lf 2023669) (lf 2023669))) (node (node (lf 14295408773) (lf 9371756723147742019612) (lf 14295408773) (lf 14295408773)) (node (lf 1466531) (lf 9372063005305799114848) (lf 1466531) (lf 1466531)) (node (lf 1558297154224209946) (lf 7010429357724455305228) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3293443)) (node (node (lf 121506572230797) (lf 9371765739143089799212) (lf 121506572230797) (lf 121506572230797)) (node (lf 532509) (lf 1103489670912180246) (lf 532509) (lf 532509)) (node (lf 7181459523) (lf 8560181044298291658772) (lf 7181459523) (lf 7181459523)) (lf 3350935))) (node (node (node (lf 11074117765) (lf 105562176487435) (lf 11074117765) (lf 11074117765)) (node (lf 15503581351) (lf 12214435894) (lf 15503581351) (lf 15503581351)) (node (lf 126457663250566) (lf 1103503967784779846) (lf 126457663250566) (lf 126457663250566)) (node (lf 132507192090855) (lf 1071957877524906022) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 2214731789) (lf 136347495612427) (lf 2214731789) (lf 2214731789)) (node (lf 3154468903) (lf 139652204838996) (lf 3154468903) (lf 3154468903)) (node (lf 6510223377) (lf 828759097586614280) (lf 6510223377) (lf 6510223377)) (node (lf 8121147495) (lf 1071978769453793374) (lf 8121147495) (lf 8121147495))) (node (node (lf 14563860629) (lf 10469605404) (lf 14563860629) (lf 14563860629)) (node (lf 11437512784544503578662) (lf 1103458883646619656) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1826911) (lf 828753600296828940) (lf 1826911) (lf 1826911)) (lf 3326221)) (node (node (lf 4228112407) (lf 1035922479141011500) (lf 4228112407) (lf 4228112407)) (node (lf 17114341567) (lf 1103503965234642976) (lf 17114341567) (lf 17114341567)) (node (lf 131407277777095) (lf 118759605059606) (lf 131407277777095) (lf 131407277777095)) (lf 3375437))) (node (node (node (lf 1122437) (lf 1116978478823964700) (lf 1122437) (lf 1122437)) (node (lf 12416491657) (lf 9371981917422762115126) (lf 12416491657) (lf 12416491657)) (node (lf 58829979623499) (lf 828739306377019400) (lf 58829979623499) (lf 58829979623499)) (node (lf 9372026984762366017742) (lf 1044936280029069354) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 11879587985) (lf 16107044871) (lf 11879587985) (lf 11879587985)) (node (lf 1450033) (lf 16643981398) (lf 1450033) (lf 1450033)) (node (lf 14698586323) (lf 8560145008904202862600) (lf 14698586323) (lf 14698586323)) (node (lf 2039929) (lf 1044953873959944260) (lf 2039929) (lf 2039929))) (node (node (lf 14564139145) (lf 119857237147676) (lf 14564139145) (lf 14564139145)) (node (lf 9076653869361651826838) (lf 1103509461182251016) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123710025195679) (lf 972885281047347212) (lf 123710025195679) (lf 123710025195679)) (lf 3162395)) (node (node (lf 10625756967207516225552) (lf 9150638997438796218412) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 4362592289) (lf 134702523793446) (lf 4362592289) (lf 4362592289)) (node (lf 9076870067985174806694) (lf 891813891624452122) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3440987)))) (node (node (node (node (lf 1204357) (lf 3342703) (lf 1204357) (lf 1204357)) (node (lf 6644080675) (lf 8486457135990288580660) (lf 6644080675) (lf 6644080675)) (node (lf 14161584323) (lf 1103490772168654896) (lf 14161584323) (lf 14161584323)) (node (lf 131407546245323) (lf 7305793446681575456800) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 774704907479523466) (lf 1008906381149601846) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 15772016811) (lf 136352327729216) (lf 15772016811) (lf 15772016811)) (node (lf 1695823) (lf 972859992011096072) (lf 1695823) (lf 1695823)) (node (lf 132507057856689) (lf 891817192172601406) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 46732801122323) (lf 94568469331996) (lf 46732801122323) (lf 46732801122323)) (node (lf 8855301943827497320592) (lf 126458870415456) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 65426780905495) (lf 1044953869933412360) (lf 65426780905495) (lf 65426780905495)) (lf 140204310388927)) (node (node (lf 18143888236565) (lf 810742496698466348) (lf 18143888236565) (lf 18143888236565)) (node (lf 2039993) (lf 1103478675661520916) (lf 2039993) (lf 2039993)) (node (lf 123710025179297) (lf 891813891221798932) (lf 123710025179297) (lf 123710025179297)) (lf 3244331))) (node (node (node (lf 2483101701) (lf 3506553) (lf 2483101701) (lf 2483101701)) (node (lf 12148121765) (lf 9371954894725486215220) (lf 12148121765) (lf 12148121765)) (node (lf 116561454579844) (lf 134704671473726) (lf 116561454579844) (lf 116561454579844)) (node (lf 62129856929895) (lf 972891879727824932) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1302667) (lf 116554004594699) (lf 1302667) (lf 1302667)) (node (lf 130304007577741) (lf 1117021358502264908) (lf 130304007577741) (lf 130304007577741)) (node (lf 14966972619) (lf 8560027915313891016712) (lf 14966972619) (lf 14966972619)) (node (lf 2023651) (lf 1071965575314260038) (lf 2023651) (lf 2023651))) (node (node (lf 7822230220957683957892) (lf 100066027552796) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3557072917) (lf 139653412798566) (lf 3557072917) (lf 3557072917)) (node (lf 122610245066907) (lf 7674512144379207122956) (lf 122610245066907) (lf 122610245066907)) (lf 3514795)) (node (node (lf 990879889489084564) (lf 8265006130714777223212) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1564735) (lf 1103473178505953306) (lf 1564735) (lf 1564735)) (node (lf 15504007331) (lf 8781587009179482718228) (lf 15504007331) (lf 15504007331)) (lf 3227975))) (node (node (node (lf 13221798021) (lf 123154362793995) (lf 13221798021) (lf 13221798021)) (node (lf 12416508069) (lf 12214517814) (lf 12416508069) (lf 12416508069)) (node (lf 4765294601) (lf 1103509465611436106) (lf 4765294601) (lf 4765294601)) (node (lf 140203907735783) (lf 7674737338654227218470) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 3288473609) (lf 14630871130) (lf 3288473609) (lf 3288473609)) (node (lf 7449468967) (lf 1008926169741606998) (lf 7449468967) (lf 7449468967)) (node (lf 131956429430990) (lf 972874285662470152) (lf 131956429430990) (lf 131956429430990)) (node (lf 8523800663) (lf 7674737351848366751806) (lf 8523800663) (lf 8523800663))) (node (node (lf 12416376969) (lf 1144000075715411996) (lf 12416376969) (lf 12416376969)) (node (lf 135802505339063) (lf 1103472077786349576) (lf 135802505339063) (lf 135802505339063)) (node (lf 69825498701903) (lf 828759097855049740) (lf 69825498701903) (lf 69825498701903)) (lf 3260687)) (node (node (lf 10805829783) (lf 9371927868729675431980) (lf 10805829783) (lf 10805829783)) (node (lf 140200686117039) (lf 1103475378200330276) (lf 140200686117039) (lf 140200686117039)) (node (lf 131407143526599) (lf 7674728322658879438870) (lf 131407143526599) (lf 131407143526599)) (lf 3342673))) (node (node (node (lf 221195) (lf 11543085067) (lf 221195) (lf 221195)) (node (lf 15637881009) (lf 12885524544) (lf 15637881009) (lf 15637881009)) (node (lf 99740291233317385788735498) (lf 7674476113383164837896) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9372026984762097385646) (lf 8781650071668893925418) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1204243) (lf 16643981323) (lf 1204243) (lf 1204243)) (node (lf 11216124835161333678096) (lf 1117024657037197398) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14698569875) (lf 972885280778911752) (lf 14698569875) (lf 14698569875)) (node (lf 25233924200) (lf 8560226107782356140102) (lf 25233924200) (lf 25233924200))) (node (node (lf 972878684649324680) (lf 8486511165991677591580) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 12416639157) (lf 1103469879031496716) (lf 12416639157) (lf 12416639157)) (node (lf 140202699612319) (lf 8191246158425383026700) (lf 140202699612319) (lf 140202699612319)) (lf 3326235)) (node (node (lf 12953329823) (lf 9371765743541136310324) (lf 12953329823) (lf 12953329823)) (node (lf 106115691389089) (lf 1103492970520854566) (lf 106115691389089) (lf 106115691389089)) (node (lf 8121032807) (lf 8191291202118238208026) (lf 8121032807) (lf 8121032807)) (lf 3318163))))) (node (node (node (node (node (lf 155653) (lf 3490145) (lf 155653) (lf 155653)) (node (lf 106113677893777) (lf 8633941016587685855284) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115624272032) (lf 1103512761730449446) (lf 106115624272032) (lf 106115624272032)) (node (lf 16712081641) (lf 7305676353091263610912) (lf 16712081641) (lf 16712081641))) (node (node (lf 1400971) (lf 98961818288139) (lf 1400971) (lf 1400971)) (node (lf 1044931881714614408) (lf 1008911876090413120) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1053955576127045770) (lf 828743704423596040) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 62129856716849) (lf 1071957878195994672) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10134659219) (lf 1117021358502264839) (lf 10134659219) (lf 10134659219)) (node (lf 132504104607919) (lf 9150593986731289870426) (lf 132504104607919) (lf 132504104607919)) (node (lf 119311307530437) (lf 7674737322161552801800) (lf 119311307530437) (lf 119311307530437)) (node (lf 9187586568371679461560) (lf 8781695123058330501190) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 85232590831888008332066826) (lf 131951865233436) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16711622839) (lf 134702523580428) (lf 16711622839) (lf 16711622839)) (node (lf 1144037465621381278) (lf 7231799298206673846292) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3326241))) (node (node (node (lf 1597575) (lf 3506545) (lf 1597575) (lf 1597575)) (node (lf 12013838499) (lf 981883680853770292) (lf 12013838499) (lf 12013838499)) (node (lf 14161633475) (lf 1103509463866605616) (lf 14161633475) (lf 14161633475)) (node (lf 129207851638955) (lf 972886381901168672) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 385035) (lf 12886040640) (lf 385035) (lf 385035)) (node (lf 26941055131661) (lf 704588) (lf 26941055131661) (lf 26941055131661)) (node (lf 5302214727) (lf 972862191034384392) (lf 5302214727) (lf 5302214727)) (node (lf 1085498367919390896) (lf 891820490707484740) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10537312403) (lf 7084360458003596869660) (lf 10537312403) (lf 10537312403)) (node (lf 12282405043) (lf 8855473106447699329120) (lf 12282405043) (lf 12282405043)) (node (lf 16711885013) (lf 5682263784414951669772) (lf 16711885013) (lf 16711885013)) (lf 140204243140798)) (node (node (lf 2214830101) (lf 8633886968994110799916) (lf 2214830101) (lf 2214830101)) (node (lf 12752142506) (lf 134704671129620) (lf 12752142506) (lf 12752142506)) (node (lf 1013431976714764496) (lf 7674728321559367811092) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3309873))) (node (node (node (lf 2483200005) (lf 3359103) (lf 2483200005) (lf 2483200005)) (node (lf 1368103) (lf 139650057355316) (lf 1368103) (lf 1368103)) (node (lf 5839118407) (lf 134704671522884) (lf 5839118407) (lf 5839118407)) (node (lf 69826572574767) (lf 882806693175001126) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1695879) (lf 1117009263874179083) (lf 1695879) (lf 1695879)) (node (lf 1062944631225090188) (lf 1035944469373567060) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1712209) (lf 7674593206973476683784) (lf 1712209) (lf 1712209)) (node (lf 1728691) (lf 118761215950928) (lf 1728691) (lf 1728691))) (node (node (lf 10256777044239291965446) (lf 864776896133988380) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 9002839869819446395028) (lf 139654083887216) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 990912328639266970) (lf 7305586270103599759372) (lf 990912328639266970) (lf 990912328639266970)) (lf 3227913)) (node (node (lf 2214846491) (lf 9371810775139363586092) (lf 2214846491) (lf 2214846491)) (node (lf 11732417495893667069982) (lf 1103472079396962336) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 61029942616103) (lf 8560009908611962896406) (lf 61029942616103) (lf 61029942616103)) (lf 3457353))) (node (node (node (lf 581639) (lf 85770967367708) (lf 581639) (lf 581639)) (node (lf 15637815463) (lf 123157516910646) (lf 15637815463) (lf 15637815463)) (node (lf 5436383241) (lf 134705745428584) (lf 5436383241) (lf 5436383241)) (node (lf 140203773485287) (lf 8560289140584953397286) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 9731940489) (lf 1035951068658057312) (lf 9731940489) (lf 9731940489)) (node (lf 16040468655) (lf 15033172054) (lf 16040468655) (lf 16040468655)) (node (lf 131956429430928) (lf 999900281473581064) (lf 131956429430928) (lf 131956429430928)) (node (lf 17114800375) (lf 7674737355146901635140) (lf 17114800375) (lf 17114800375))) (node (node (lf 14563942549) (lf 9371900838335818137628) (lf 14563942549) (lf 14563942549)) (node (lf 105015642742935) (lf 1103486371437723656) (lf 105015642742935) (lf 105015642742935)) (node (lf 105784551419033653416149022) (lf 936849886958714892) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3277077)) (node (node (lf 14966579355) (lf 126455380754476) (lf 14966579355) (lf 14966579355)) (node (lf 17114325167) (lf 1103490771363348516) (lf 17114325167) (lf 17114325167)) (node (lf 131407143297191) (lf 8191246163922941165590) (lf 131407143297191) (lf 131407143297191)) (lf 3490133)))) (node (node (node (node (lf 548875) (lf 3391851) (lf 548875) (lf 548875)) (node (lf 15100813457) (lf 12080218164) (lf 15100813457) (lf 15100813457)) (node (lf 4765294659) (lf 1103490771766001706) (lf 4765294659) (lf 4765294659)) (node (lf 61030076604459) (lf 882806692772347936) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 81000833945388945089052676) (lf 1035926879402246196) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1400875) (lf 9150566950839874437184) (lf 1400875) (lf 1400875)) (node (lf 44535388921925) (lf 972858892499451912) (lf 44535388921925) (lf 44535388921925)) (node (lf 1657386792259289136) (lf 8191237171017337569328) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 10403111059) (lf 6641602571436743295004) (lf 10403111059) (lf 10403111059)) (node (lf 106114751766673) (lf 136354072559706) (lf 106114751766673) (lf 106114751766673)) (node (lf 9003002018649834406084) (lf 8781541966586139164680) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1941725) (lf 1044953874765250640) (lf 1941725) (lf 1941725))) (node (node (lf 10537361555) (lf 8855473069064303984668) (lf 10537361555) (lf 10537361555)) (node (lf 136902151184565) (lf 134704671064076) (lf 136902151184565) (lf 136902151184565)) (node (lf 193520556818512) (lf 7674566191972782178324) (lf 193520556818512) (lf 193520556818512)) (lf 3211559))) (node (node (node (lf 1335443) (lf 3506547) (lf 1335443) (lf 1335443)) (node (lf 12013887651) (lf 1080962874132316212) (lf 12013887651) (lf 12013887651)) (node (lf 5167947843) (lf 134703731900490) (lf 5167947843) (lf 5167947843)) (node (lf 1062978719843958954) (lf 828753601907441700) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 647215) (lf 9060401228) (lf 647215) (lf 647215)) (node (lf 97318390292645) (lf 1117012562409111628) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449731143) (lf 7305631303900850290696) (lf 7449731143) (lf 7449731143)) (node (lf 974931) (lf 999906881764573252) (lf 974931) (lf 974931))) (node (node (lf 12147990677) (lf 8486313007608072929308) (lf 12147990677) (lf 12147990677)) (node (lf 1499315) (lf 9371999954911015813216) (lf 1499315) (lf 1499315)) (node (lf 52232909840411) (lf 6272559594774731063308) (lf 52232909840411) (lf 52232909840411)) (lf 3195139)) (node (node (lf 88521223397517) (lf 819749695953223724) (lf 88521223397517) (lf 88521223397517)) (node (lf 104465551409306) (lf 1103473178237517846) (lf 104465551409306) (lf 104465551409306)) (node (lf 1013430876934635680) (lf 7674737328758622568468) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3162431))) (node (node (node (lf 11074084997) (lf 3473791) (lf 11074084997) (lf 11074084997)) (node (lf 10847144912193109417990) (lf 105565330604086) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 113263053914246) (lf 1103492972668338246) (lf 113263053914246) (lf 113263053914246)) (node (lf 110620845065368920025317422) (lf 118759605190694) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 7600842271574581133446) (lf 126452897726550) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3288719399) (lf 128657088397396) (lf 3288719399) (lf 3288719399)) (node (lf 7583965261) (lf 7305676339897124077576) (lf 7583965261) (lf 7583965261)) (node (lf 2007221) (lf 122060287705182) (lf 2007221) (lf 2007221))) (node (node (lf 819742003734659206) (lf 8486367050803601473564) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 30239992635415) (lf 9372026982006338224234) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101305045) (lf 828750301761896460) (lf 15101305045) (lf 15101305045)) (lf 3195149)) (node (node (lf 2080595991) (lf 981879282807259180) (lf 2080595991) (lf 2080595991)) (node (lf 12953575607) (lf 1103489671583268896) (lf 12953575607) (lf 12953575607)) (node (lf 131407277777123) (lf 882806692101259286) (lf 131407277777123) (lf 131407277777123)) (lf 3244363))) (node (node (node (lf 1630343) (lf 10469212171) (lf 1630343) (lf 1630343)) (node (lf 12416589989) (lf 131953610063926) (lf 12416589989) (lf 12416589989)) (node (lf 1477237857080344584) (lf 1103512766159634536) (lf 1477237857080344584) (lf 1477237857080344584)) (node (lf 140203773485231) (lf 936849888971980842) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10805715081) (lf 15436144742) (lf 10805715081) (lf 10805715081)) (node (lf 12819226791) (lf 15435874390) (lf 12819226791) (lf 12819226791)) (node (lf 6107619411) (lf 7305766411889671651336) (lf 6107619411) (lf 6107619411)) (node (lf 17114783927) (lf 8560226106682844512324) (lf 17114783927) (lf 17114783927))) (node (node (lf 12416458889) (lf 1080949679992782876) (lf 12416458889) (lf 12416458889)) (node (lf 9076653869361651925158) (lf 1103496267042521096) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 105785658223678075989245982) (lf 7305766414088694906892) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3277079)) (node (node (lf 1318945) (lf 139649520484396) (lf 1318945) (lf 1318945)) (node (lf 9371810785588483047582) (lf 1103509463061299236) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 8781695141208057757862) (lf 828750302701420570) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3490135)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162479) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1335331) (lf 8043735278220454035508) (lf 1335331) (lf 1335331)) (node (lf 97322144410151951708749891) (lf 134702523875376) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1630363545428901930) (lf 1044936279357980704) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 6346382602072256233604) (lf 954863185621057590) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11745468587) (lf 126456722931776) (lf 11745468587) (lf 11745468587)) (node (lf 1495239061920104516) (lf 7231799291609604079624) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 132507192074417) (lf 8560181059691454447664) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14161240211) (lf 7822194192156302082076) (lf 14161240211) (lf 14161240211)) (node (lf 16174817457) (lf 9150666044325327929434) (lf 16174817457) (lf 16174817457)) (node (lf 9003002018649834291348) (lf 8560226073697495678984) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 1720444884563640414)) (node (node (lf 14698111123) (lf 9372026939125384740892) (lf 14698111123) (lf 14698111123)) (node (lf 1581241) (lf 1103464382010146836) (lf 1581241) (lf 1581241)) (node (lf 123710025212121) (lf 7674593213570546450452) (lf 123710025212121) (lf 123710025212121)) (lf 3326247))) (node (node (node (lf 1089541) (lf 3424633) (lf 1089541) (lf 1089541)) (node (lf 1315075282931302404) (lf 8855419039062914973748) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 116561454579844) (lf 134705745166440) (lf 116561454579844) (lf 116561454579844)) (node (lf 16175177901) (lf 7674737337554715590692) (lf 16175177901) (lf 16175177901))) (node (node (lf 1302673) (lf 622603) (lf 1302673) (lf 1302673)) (node (lf 130303739125901) (lf 16107044940) (lf 130303739125901) (lf 130303739125901)) (node (lf 14966989007) (lf 828752500516749320) (lf 14966989007) (lf 14966989007)) (node (lf 2007267) (lf 118760544862278) (lf 2007267) (lf 2007267))) (node (node (lf 14295670933) (lf 7084369465202851627036) (lf 14295670933) (lf 14295670933)) (node (lf 1466515) (lf 128658296356966) (lf 1466515) (lf 1466515)) (node (lf 1558295504352788506) (lf 7231790286609372577804) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3318163)) (node (node (lf 88521223348365) (lf 7822284272944942678060) (lf 88521223348365) (lf 88521223348365)) (node (lf 434221) (lf 134704671146006) (lf 434221) (lf 434221)) (node (lf 7181459491) (lf 972891878654083092) (lf 7181459491) (lf 7181459491)) (lf 3457347))) (node (node (node (lf 13221601413) (lf 9060319243) (lf 13221601413) (lf 13221601413)) (node (lf 15503646887) (lf 1116992771199696950) (lf 15503646887) (lf 15503646887)) (node (lf 1035941177349128326) (lf 1103509465343000646) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 140203907735787) (lf 7674728331454972461094) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 3288473613) (lf 139647037456470) (lf 3288473613) (lf 3288473613)) (node (lf 4228243499) (lf 9371981933915436531796) (lf 4228243499) (lf 4228243499)) (node (lf 101553901350691461298487312) (lf 7231916385199915925512) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 8121147479) (lf 1071984267011932264) (lf 8121147479) (lf 8121147479))) (node (node (lf 10805764233) (lf 1035913683047907356) (lf 10805764233) (lf 10805764233)) (node (lf 11437512784544503578646) (lf 1103463281693196296) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332690034775) (lf 7305658327697637818380) (lf 53332690034775) (lf 53332690034775)) (lf 3162383)) (node (node (lf 6375596055) (lf 1116987273641639980) (lf 6375596055) (lf 6375596055)) (node (lf 106115691372719) (lf 1103509462792863776) (lf 106115691372719) (lf 106115691372719)) (node (lf 131407277777063) (lf 1044936278686892054) (lf 131407277777063) (lf 131407277777063)) (lf 3391821))) (node (node (node (lf 1187977) (lf 1144000075715018763) (lf 1187977) (lf 1187977)) (node (lf 15637880997) (lf 9150666024534118629430) (lf 15637880997) (lf 15637880997)) (node (lf 58829174300739) (lf 7231754255613330292744) (lf 58829174300739) (lf 58829174300739)) (node (lf 9372026984762366017710) (lf 7674737340853250474026) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 14027071633) (lf 16107044875) (lf 14027071633) (lf 14027071633)) (node (lf 62125695672337) (lf 17046683734) (lf 62125695672337) (lf 62125695672337)) (node (lf 14295916739) (lf 7305793433487435923464) (lf 14295916739) (lf 14295916739)) (node (lf 206716307161192) (lf 8560289157077627813956) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 828750302433935496) (lf 8486484144393913319452) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 9076653868811560468630) (lf 1103512759717183496) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 140202833862863) (lf 8560172032700990390284) (lf 140202833862863) (lf 140202833862863)) (lf 3195163)) (node (node (lf 10805829789) (lf 9372062976718496792620) (lf 10805829789) (lf 10805829789)) (node (lf 35738356162593) (lf 1103486373450989606) (lf 35738356162593) (lf 35738356162593)) (node (lf 1908841) (lf 8560172040397571784730) (lf 1908841) (lf 1908841)) (lf 3473755)))) (node (node (node (node (lf 1335429) (lf 3375473) (lf 1335429) (lf 1335429)) (node (lf 2886000675) (lf 8634031088580233429044) (lf 2886000675) (lf 2886000675)) (node (lf 15235326147) (lf 1103492971191943216) (lf 15235326147) (lf 15235326147)) (node (lf 131407546245291) (lf 7674728328156437577760) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 774704907278172292) (lf 12214255627) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 15771984035) (lf 139650862661696) (lf 15771984035) (lf 15771984035)) (node (lf 5436465227) (lf 8559964864919107715080) (lf 5436465227) (lf 5436465227)) (node (lf 132507057660081) (lf 936853188446388286) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 46732801187861) (lf 8486276978811053899804) (lf 46732801187861) (lf 46732801187861)) (node (lf 1466419) (lf 128657893703776) (lf 1466419) (lf 1466419)) (node (lf 12618104422856248672326) (lf 1071975467697684488) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 140204310257855)) (node (node (lf 18143888236557) (lf 8043591158634331406380) (lf 18143888236557) (lf 18143888236557)) (node (lf 12819259563) (lf 134702523645972) (lf 12819259563) (lf 12819259563)) (node (lf 123710025113761) (lf 936849887495585812) (lf 123710025113761) (lf 123710025113761)) (lf 3178801))) (node (node (node (lf 4630585349) (lf 3539321) (lf 4630585349) (lf 4630585349)) (node (lf 11611185285) (lf 126455917625396) (lf 11611185285) (lf 11611185285)) (node (lf 14228693124) (lf 1103509464806129726) (lf 14228693124) (lf 14228693124)) (node (lf 69826572574827) (lf 8560226089090658467876) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1433739) (lf 981901273039798283) (lf 1433739) (lf 1433739)) (node (lf 130303739076749) (lf 1144042956669141068) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040714443) (lf 8781388844198808289288) (lf 16040714443) (lf 16040714443)) (node (lf 2023635) (lf 936859785516154954) (lf 2023635) (lf 2023635))) (node (node (lf 1237015) (lf 8486322014807327686684) (lf 1237015) (lf 1237015)) (node (lf 1387137825643986964) (lf 131957099724906) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122610245001371) (lf 972858892767887372) (lf 122610245001371) (lf 122610245001371)) (lf 3547567)) (node (node (lf 990879889489084556) (lf 105564659515436) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 35738356211759) (lf 1103475377529241626) (lf 35738356211759) (lf 35738356211759)) (node (lf 15772442819) (lf 999917874464931860) (lf 15772442819) (lf 15772442819)) (lf 3260743))) (node (node (node (lf 1105927) (lf 126452897726475) (lf 1105927) (lf 1105927)) (node (lf 11208532105) (lf 1116992771199778870) (lf 11208532105) (lf 11208532105)) (node (lf 7047094343) (lf 1103512764146368586) (lf 7047094343) (lf 7047094343)) (node (lf 132507192058063) (lf 972886382303821862) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 5435957257) (lf 1117012562409111563) (lf 5435957257) (lf 5435957257)) (node (lf 7449600047) (lf 14630469718) (lf 7449600047) (lf 7449600047)) (node (lf 123159329751184) (lf 882806691161735176) (lf 123159329751184) (lf 123159329751184)) (node (lf 8523800631) (lf 972886383914434622) (lf 8523800631) (lf 8523800631))) (node (node (lf 14563860617) (lf 954848888681562140) (lf 14563860617) (lf 14563860617)) (node (lf 101717107859607) (lf 1103473177297993736) (lf 101717107859607) (lf 101717107859607)) (node (lf 69825498701855) (lf 7305703363693911605260) (lf 69825498701855) (lf 69825498701855)) (lf 3293455)) (node (node (lf 12819112095) (lf 123156845821996) (lf 12819112095) (lf 12819112095)) (node (lf 140200686117023) (lf 1103478676735262756) (lf 140200686117023) (lf 140200686117023)) (node (lf 131407143526567) (lf 972885281718435862) (lf 131407143526567) (lf 131407143526567)) (lf 3375445))) (node (node (node (lf 352267) (lf 11543863340) (lf 352267) (lf 352267)) (node (lf 15637815433) (lf 1116998268757835840) (lf 15637815433) (lf 15637815433)) (node (lf 120410416439491) (lf 972854494452875272) (lf 120410416439491) (lf 120410416439491)) (node (lf 9372022478413690945710) (lf 882806693846089776) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1543675923) (lf 16644137080) (lf 1543675923) (lf 1543675923)) (node (lf 106114751783085) (lf 1144046255204073558) (lf 106114751783085) (lf 106114751783085)) (node (lf 1744981) (lf 8191237149027105013768) (lf 1744981) (lf 1744981)) (node (lf 136905775456473) (lf 999917877820375110) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 972878685320429704) (lf 9150593952646429409308) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 12953526455) (lf 1103472078054785036) (lf 12953526455) (lf 12953526455)) (node (lf 1144037465621479630) (lf 8560181039900245147660) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3178785)) (node (node (lf 123708011454623) (lf 7822284277342989189172) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115691323553) (lf 1103496269055787046) (lf 106115691323553) (lf 106115691323553)) (node (lf 8121098345) (lf 7305649331493499338784) (lf 8121098345) (lf 8121098345)) (lf 3342687))))) (node (node (node (node (node (lf 286725) (lf 3514795) (lf 286725) (lf 286725)) (node (lf 123705863938193) (lf 9150449850652492824628) (lf 123705863938193) (lf 123705863938193)) (node (lf 106115624206496) (lf 1103478677137915946) (lf 106115624206496) (lf 106115624206496)) (node (lf 136355549880550) (lf 828759099197227040) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 1663115) (lf 12080021511) (lf 1663115) (lf 1663115)) (node (lf 1044936279761125512) (lf 12885606464) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1053962173398212746) (lf 7231790284410349322248) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 62129454063665) (lf 7305766433879904206896) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10403094675) (lf 1117021358502264843) (lf 10403094675) (lf 10403094675)) (node (lf 12953460909) (lf 126458467762266) (lf 12953460909) (lf 12953460909)) (node (lf 121510599237781) (lf 972886380290555912) (lf 121510599237781) (lf 121510599237781)) (node (lf 1121530463204868280) (lf 8191291228506517274698) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 10404368998033136959498) (lf 136349911810076) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 16711622839) (lf 1103489670241091596) (lf 16711622839) (lf 16711622839)) (node (lf 1144036915530023070) (lf 7674521155976508391444) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3195173))) (node (node (node (lf 1204363) (lf 3391859) (lf 1204363) (lf 1204363)) (node (lf 15235063971) (lf 1008905279020646452) (lf 15235063971) (lf 15235063971)) (node (lf 15235375299) (lf 1103512762401538096) (lf 15235375299) (lf 15235375299)) (node (lf 1071986469458690250) (lf 8191246169420499304480) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 385031) (lf 1035933476472012864) (lf 385031) (lf 385031)) (node (lf 24741897609229) (lf 136347495612492) (lf 24741897609229) (lf 24741897609229)) (node (lf 6375989323) (lf 8559982879317617229832) (lf 6375989323) (lf 6375989323)) (node (lf 1085498367650955440) (lf 909834889216999492) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 12147925139) (lf 7822230220953321111580) (lf 12147925139) (lf 12147925139)) (node (lf 1482931) (lf 9371981940512506298464) (lf 1482931) (lf 1482931)) (node (lf 16711950553) (lf 5903624713299868942348) (lf 16711950553) (lf 16711950553)) (lf 140203706269886)) (node (node (lf 2214830093) (lf 9150395803058917769260) (lf 2214830093) (lf 2214830093)) (node (lf 12752142490) (lf 1103509461987557396) (lf 12752142490) (lf 12752142490)) (node (lf 1013431976714764448) (lf 972885281584218132) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3391797))) (node (node (node (lf 4630683653) (lf 3383707) (lf 4630683653) (lf 4630683653)) (node (lf 56628540203047) (lf 8855473082258443518004) (lf 56628540203047) (lf 56628540203047)) (node (lf 6912925767) (lf 1103503967650562116) (lf 6912925767) (lf 6912925767)) (node (lf 69826438324327) (lf 891813892429758502) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1433759) (lf 1144030862041055243) (lf 1433759) (lf 1433759)) (node (lf 1062946280693858444) (lf 119860995244116) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6510223439) (lf 972868788104249352) (lf 6510223439) (lf 6510223439)) (node (lf 1108019663920054450) (lf 999913478834339920) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 84023517546408279781031942) (lf 8043645193033766928412) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1098977826827436180) (lf 139654620758136) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 15101305051) (lf 6272586616372495335436) (lf 15101305051) (lf 15101305051)) (lf 3260681)) (node (node (lf 2214846487) (lf 116559775957036) (lf 2214846487) (lf 2214846487)) (node (lf 11732696719620923834398) (lf 1103473178908606496) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 57731273252903) (lf 828753600967917590) (lf 57731273252903) (lf 57731273252903)) (lf 3490121))) (node (node (node (lf 1122439) (lf 85767678558219) (lf 1122439) (lf 1122439)) (node (lf 12416508041) (lf 8486511180285328752694) (lf 12416508041) (lf 12416508041)) (node (lf 7046995977) (lf 134706148081774) (lf 7046995977) (lf 7046995977)) (node (lf 131407411994831) (lf 7305703380186586021930) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 10805715085) (lf 1080987064931844192) (lf 10805715085) (lf 10805715085)) (node (lf 11745452199) (lf 1053965465221333078) (lf 11745452199) (lf 11745452199)) (node (lf 1728595) (lf 1044936277747367944) (lf 1728595) (lf 1728595)) (node (lf 16712130791) (lf 972886384317087812) (lf 16712130791) (lf 16712130791))) (node (node (lf 12416360585) (lf 981870486714236956) (lf 12416360585) (lf 12416360585)) (node (lf 135802505322663) (lf 1103489669972656136) (lf 135802505322663) (lf 135802505322663)) (node (lf 105785658228184424664186910) (lf 118759604977676) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (lf 3162391)) (node (node (lf 12819095703) (lf 128654404042796) (lf 12819095703) (lf 12819095703)) (node (lf 17114325151) (lf 1103496268921569316) (lf 17114325151) (lf 17114325151)) (node (lf 135805189808295) (lf 8560181045397803286550) (lf 135805189808295) (lf 135805189808295)) (lf 3359063)))) (node (node (node (node (lf 286739) (lf 3441003) (lf 286739) (lf 286739)) (node (lf 15101075617) (lf 1035926877187440692) (lf 15101075617) (lf 15101075617)) (node (lf 5033730115) (lf 134704671309866) (lf 5033730115) (lf 5033730115)) (node (lf 58830516477995) (lf 891813892027105312) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 81000834017446539126980612) (lf 1116991671687872523) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 10994466657705893576714) (lf 9371927879724791709760) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 44535388921869) (lf 8191020976244990836744) (lf 44535388921869) (lf 44535388921869)) (node (lf 132507192107241) (lf 7674737344151785357360) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12013723795) (lf 6715389547731715719196) (lf 12013723795) (lf 12013723795)) (node (lf 132504104607917) (lf 139652607492186) (lf 132504104607917) (lf 132504104607917)) (node (lf 9003002018649834406036) (lf 972888579313844232) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16376496348) (lf 1071975472529522768) (lf 16376496348) (lf 16376496348))) (node (node (lf 120407060603027) (lf 9371981903129110954012) (lf 120407060603027) (lf 120407060603027)) (node (lf 1515701) (lf 1103503963892465676) (lf 1515701) (lf 1515701)) (node (lf 193520556818464) (lf 7674584206371291693076) (lf 193520556818464) (lf 193520556818464)) (lf 3227943))) (node (node (node (lf 1597587) (lf 3252619) (lf 1597587) (lf 1597587)) (node (lf 15235113123) (lf 1144013269855027252) (lf 15235113123) (lf 15235113123)) (node (lf 5704818755) (lf 134704134553680) (lf 5704818755) (lf 5704818755)) (node (lf 1071985919098699946) (lf 936849888569327652) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 81605370723245044590002182) (lf 5771984907) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 97318390292621) (lf 15033172044) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449862223) (lf 7674566185375712411656) (lf 7449862223) (lf 7449862223)) (node (lf 811091) (lf 1044942878038360132) (lf 811091) (lf 811091))) (node (node (lf 14295474325) (lf 8633886960198017777692) (lf 14295474325) (lf 14295474325)) (node (lf 12282388643) (lf 9150666047623862812768) (lf 12282388643) (lf 12282388643)) (node (lf 1558297154224275530) (lf 6493920523659648335884) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3227907)) (node (node (lf 121506840682651) (lf 8043600165833586163756) (lf 121506840682651) (lf 121506840682651)) (node (lf 532533) (lf 1103478675795738646) (lf 532533) (lf 532533)) (node (lf 1859683) (lf 972886381095862292) (lf 1859683) (lf 1859683)) (lf 3244351))) (node (node (node (lf 13221568645) (lf 3506559) (lf 13221568645) (lf 13221568645)) (node (lf 88859811120685952352403462) (lf 100061330112566) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1035941177349128326) (lf 1103496271203270726) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 110621361578709332567638062) (lf 999900283486847014) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1187857) (lf 131950455947350) (lf 1187857) (lf 1187857)) (node (lf 4228259887) (lf 131955623329876) (lf 4228259887) (lf 4228259887)) (node (lf 62128917192781) (lf 7674611221371986198536) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023543) (lf 127557845844072) (lf 2023543) (lf 2023543))) (node (node (lf 10805764245) (lf 8633941003393546321948) (lf 10805764245) (lf 10805764245)) (node (lf 34638307581975) (lf 9372063010803357253738) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101304989) (lf 7305631306099873546252) (lf 15101304989) (lf 15101304989)) (lf 3244301)) (node (node (lf 4228112411) (lf 1008900880974135340) (lf 4228112411) (lf 4228112411)) (node (lf 12953575599) (lf 1103490771094913056) (lf 12953575599) (lf 12953575599)) (node (lf 128108608643271) (lf 891813891356016662) (lf 128108608643271) (lf 128108608643271)) (lf 3293515))) (node (node (node (lf 1122313) (lf 1035913685262712860) (lf 1122313) (lf 1122313)) (node (lf 11879620745) (lf 136351656640566) (lf 11879620745) (lf 11879620745)) (node (lf 1477237857751449608) (lf 5460866824533992112136) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 140203773452495) (lf 118759605223466) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 11879456905) (lf 15435874315) (lf 11879456905) (lf 11879456905)) (node (lf 16040452263) (lf 15704342614) (lf 16040452263) (lf 16040452263)) (node (lf 5839151171) (lf 7674701293364533772296) (lf 5839151171) (lf 5839151171)) (node (lf 16577781943) (lf 8781587035567761784900) (lf 16577781943) (lf 16577781943))) (node (node (lf 14563942537) (lf 1116978477548617756) (lf 14563942537) (lf 14563942537)) (node (lf 9076653869361651925142) (lf 134704671031304) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123710025195727) (lf 7674701295563557027852) (lf 123710025195727) (lf 123710025195727)) (lf 3293463)) (node (node (lf 10625612834976808796176) (lf 8855473077860397006892) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1581121) (lf 1103512761596231716) (lf 1581121) (lf 1581121)) (node (lf 9076843046387410583718) (lf 7305631313796454940698) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3359067)))) (node (node (node (node (lf 1106053) (lf 3285391) (lf 1106053) (lf 1106053)) (node (lf 2617548835) (lf 8265096207105371308084) (lf 2617548835) (lf 2617548835)) (node (lf 13356277955) (lf 1103486374122078256) (lf 13356277955) (lf 13356277955)) (node (lf 1630361895557480490) (lf 1071957877122252832) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 702640716170477700) (lf 100064618528822) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11611234467) (lf 128655746220096) (lf 11611234467) (lf 11611234467)) (node (lf 1495239061920104460) (lf 7305586267904576503816) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 132507191877809) (lf 972891880533131312) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 7748434236364146507923) (lf 774704903586414620) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16174686353) (lf 9372026973210245202010) (lf 16174686353) (lf 16174686353)) (node (lf 47834326425623) (lf 8781587002582412951560) (lf 47834326425623) (lf 47834326425623)) (lf 1720444884563640382)) (node (node (lf 8043492070650799079562) (lf 7084360466799689891884) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 16711688377) (lf 1103472078591655956) (lf 16711688377) (lf 16711688377)) (node (lf 123710025212113) (lf 7231916391796985692180) (lf 123710025212113) (lf 123710025212113)) (lf 3162411))) (node (node (node (lf 872488965) (lf 3449251) (lf 872488965) (lf 872488965)) (node (lf 11611185315) (lf 9371927873127721943092) (lf 11611185315) (lf 11611185315)) (node (lf 13222035588) (lf 134706147819630) (lf 13222035588) (lf 13222035588)) (node (lf 131957302050988) (lf 972886382169604132) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 1433745) (lf 136347495530507) (lf 1433745) (lf 1433745)) (node (lf 97318390243469) (lf 16643981388) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040730831) (lf 7231862342004387381256) (lf 16040730831) (lf 16040730831)) (node (lf 2007251) (lf 999907981276201030) (lf 2007251) (lf 2007251))) (node (node (lf 99516339626117) (lf 7822239228152575868956) (lf 99516339626117) (lf 99516339626117)) (node (lf 1482805) (lf 131956831289446) (lf 1482805) (lf 1482805)) (node (lf 121510733373595) (lf 7305577262904345001996) (lf 121510733373595) (lf 121510733373595)) (lf 3350935)) (node (node (lf 121506840682637) (lf 864785692227010604) (lf 121506840682637) (lf 121506840682637)) (node (lf 434205) (lf 1103503964563554326) (lf 434205) (lf 434205)) (node (lf 15772475619) (lf 8191291198819703324692) (lf 15772475619) (lf 15772475619)) (lf 3162439))) (node (node (node (lf 11074183301) (lf 116557292929035) (lf 11074183301) (lf 11074183301)) (node (lf 8486322024707295297670) (lf 116560447045686) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5436399685) (lf 1103512763877933126) (lf 5436399685) (lf 5436399685)) (node (lf 132507192090831) (lf 972885282792177702) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 5435957261) (lf 14630469639) (lf 5435957261) (lf 5435957261)) (node (lf 7449468971) (lf 8855491114249139077204) (lf 7449468971) (lf 7449468971)) (node (lf 132506252353743) (lf 7305703361494888349704) (lf 132506252353743) (lf 132506252353743)) (node (lf 8121147447) (lf 7305793463174249873470) (lf 8121147447) (lf 8121147447))) (node (node (lf 12416458903) (lf 1080949679992700956) (lf 12416458903) (lf 12416458903)) (node (lf 105015777091751) (lf 1103464381204840456) (lf 105015777091751) (lf 105015777091751)) (node (lf 69825498701915) (lf 7674593209172499939340) (lf 69825498701915) (lf 69825498701915)) (lf 3211535)) (node (node (lf 6375858207) (lf 119858310889516) (lf 6375858207) (lf 6375858207)) (node (lf 106115691372703) (lf 1103512761327796256) (lf 106115691372703) (lf 106115691372703)) (node (lf 135805324288199) (lf 1071957876451164182) (lf 135805324288199) (lf 135805324288199)) (lf 3457357))) (node (node (node (lf 1138699) (lf 94567060389932) (lf 1138699) (lf 1138699)) (node (lf 15637717129) (lf 9372062982216054931510) (lf 15637717129) (lf 15637717129)) (node (lf 99739700883462732043010058) (lf 7305541231908302716936) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8855513644349823500462) (lf 8191291210914331230250) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14027202705) (lf 16107266160) (lf 14027202705) (lf 14027202705)) (node (lf 11215908654132681342992) (lf 1080992560946430038) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14295916691) (lf 7453367386077380771848) (lf 14295916691) (lf 14295916691)) (node (lf 206716307161192) (lf 972888583474593862) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 972865490509791368) (lf 9371927859933582409756) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 106115288719541) (lf 1103463281961631756) (lf 106115288719541) (lf 106115288719541)) (node (lf 140202833862815) (lf 7674737324360576057356) (lf 140202833862815) (lf 140202833862815)) (lf 3244315)) (node (node (lf 106113677910173) (lf 7822239241346715402292) (lf 106113677910173) (lf 106113677910173)) (node (lf 4362477601) (lf 1103489671985922086) (lf 4362477601) (lf 4362477601)) (node (lf 66528037642343) (lf 7674737332057157451802) (lf 66528037642343) (lf 66528037642343)) (lf 3490139)))) (node (node (node (node (lf 1597573) (lf 3408241) (lf 1597573) (lf 1597573)) (node (lf 6644097059) (lf 8855392017465150701620) (lf 6644097059) (lf 6644097059)) (node (lf 13624729795) (lf 1103496269726875696) (lf 13624729795) (lf 13624729795)) (node (lf 130307900137643) (lf 8191237162221244547104) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 253969) (lf 1035927978913873974) (lf 253969) (lf 253969)) (node (lf 8633859947400709554314) (lf 9150639008433912496192) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5436465223) (lf 7231817306008113594376) (lf 5436465223) (lf 5436465223)) (node (lf 132506789224625) (lf 118760007991358) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 46732801122309) (lf 8633850931400998748188) (lf 46732801122309) (lf 46732801122309)) (node (lf 3691421747) (lf 131956428636256) (lf 3691421747) (lf 3691421747)) (node (lf 12618104422856248672278) (lf 8560289124092278980616) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 140203773386943)) (node (node (lf 2214830107) (lf 8264952087519248678956) (lf 2214830107) (lf 2214830107)) (node (lf 12819259547) (lf 1103486372243030036) (lf 12819259547) (lf 12819259547)) (node (lf 123709890961617) (lf 118759605043220) (lf 123709890961617) (lf 123709890961617)) (lf 3211569))) (node (node (node (lf 1409392645) (lf 3187075) (lf 1409392645) (lf 1409392645)) (node (lf 12148056197) (lf 128654940913716) (lf 12148056197) (lf 12148056197)) (node (lf 1630279) (lf 1103490773510832196) (lf 1630279) (lf 1630279)) (node (lf 62129856929839) (lf 828755801064947750) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1695883) (lf 14228185172) (lf 1695883) (lf 1695883)) (node (lf 792728653582860428) (lf 1117024657037197388) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14966972615) (lf 828753600028393480) (lf 14966972615) (lf 14966972615)) (node (lf 2023603) (lf 118760813297738) (lf 2023603) (lf 2023603))) (node (node (lf 47832447049751) (lf 8855256896282189807644) (lf 47832447049751) (lf 47832447049751)) (node (lf 99517816152213) (lf 136355146301546) (lf 99517816152213) (lf 99517816152213)) (node (lf 999920078253867210) (lf 8191020978444014092300) (lf 999920078253867210) (lf 999920078253867210)) (lf 3383707)) (node (node (lf 990878240020267148) (lf 8486367059599694495788) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 69823350956087) (lf 1103478676064174106) (lf 69823350956087) (lf 69823350956087)) (node (lf 15772442787) (lf 1044953870738718740) (lf 15772442787) (lf 15772442787)) (lf 3293511))) (node (node (node (lf 73735) (lf 136348502523915) (lf 73735) (lf 73735)) (node (lf 15637733541) (lf 1144014369366655030) (lf 15637733541) (lf 15637733541)) (node (lf 5436399625) (lf 134704671621200) (lf 5436399625) (lf 5436399625)) (node (lf 132507192058031) (lf 8191246172719034187814) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 3288604689) (lf 1144034160575987723) (lf 3288604689) (lf 3288604689)) (node (lf 11879702699) (lf 1080983764853276758) (lf 11879702699) (lf 11879702699)) (node (lf 131955422773392) (lf 891813890416492552) (lf 131955422773392) (lf 131955422773392)) (node (lf 7986798679) (lf 8560181067388035842110) (lf 7986798679) (lf 7986798679))) (node (node (lf 14564139159) (lf 116558702215196) (lf 14564139159) (lf 14564139159)) (node (lf 105015642841255) (lf 1103475376321282056) (lf 105015642841255) (lf 105015642841255)) (node (lf 52232909938767) (lf 882806691430170636) (lf 52232909938767) (lf 52232909938767)) (lf 3326223)) (node (node (lf 14966595743) (lf 8486511174787770613804) (lf 14966595743) (lf 14966595743)) (node (lf 12819292335) (lf 134702523777060) (lf 12819292335) (lf 12819292335)) (node (lf 127008828350631) (lf 8560172038198548529174) (lf 127008828350631) (lf 127008828350631)) (lf 3391829))) (node (node (node (lf 614411) (lf 1116987273641295883) (lf 614411) (lf 614411)) (node (lf 15637880969) (lf 954868679890862144) (lf 15637880969) (lf 15637880969)) (node (lf 129206509461699) (lf 8559919828922833928200) (lf 129206509461699) (lf 129206509461699)) (node (lf 1974385) (lf 891813893100847152) (lf 1974385) (lf 1974385))) (node (node (lf 1812111379) (lf 17046683655) (lf 1812111379) (lf 1812111379)) (node (lf 132503030849709) (lf 1144050653250650198) (lf 132503030849709) (lf 132503030849709)) (node (lf 186922681647172) (lf 8560172030501967134728) (lf 186922681647172) (lf 186922681647172)) (node (lf 136904835801273) (lf 1044953874094161990) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 972878685320413320) (lf 9371954881531346681884) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 12953526455) (lf 1103473177566429196) (lf 12953526455) (lf 12953526455)) (node (lf 1008928926708908190) (lf 8191291194421656813580) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3211553)) (node (node (lf 10805813393) (lf 8043645206227906461748) (lf 10805813393) (lf 10805813393)) (node (lf 106115288670369) (lf 134704671277094) (lf 106115288670369) (lf 106115288670369)) (node (lf 136905372803303) (lf 828753601639006240) (lf 136905372803303) (lf 136905372803303)) (lf 3375457))))) (node (node (node (node (node (lf 155659) (lf 3408231) (lf 155659) (lf 155659)) (node (lf 123708011454621) (lf 9371810779537410097204) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115221553312) (lf 134702523826218) (lf 106115221553312) (lf 106115221553312)) (node (lf 1925227) (lf 7231916398394055458848) (lf 1925227) (lf 1925227))) (node (node (lf 1155085) (lf 12080021515) (lf 1155085) (lf 1155085)) (node (lf 1044936280432230536) (lf 119859653066816) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 1053962173196812426) (lf 7305577260705321746440) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1657386792662138960) (lf 7674728336952530599984) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 12013707411) (lf 1117024657037197323) (lf 12013707411) (lf 12013707411)) (node (lf 11879686289) (lf 128657491050586) (lf 11879686289) (lf 11879686289)) (node (lf 119311307415701) (lf 8191246156226359771144) (lf 119311307415701) (lf 119311307415701)) (node (lf 2007277) (lf 8560226109981379395658) (lf 2007277) (lf 2007277))) (node (node (lf 10671595675) (lf 139648446742556) (lf 10671595675) (lf 10671595675)) (node (lf 12953526453) (lf 1103490769752735756) (lf 12953526453) (lf 12953526453)) (node (lf 1843297) (lf 828747003763834900) (lf 1843297) (lf 1843297)) (lf 3309861))) (node (node (node (lf 1335435) (lf 3424627) (lf 1335435) (lf 1335435)) (node (lf 11476983971) (lf 12080300084) (lf 11476983971) (lf 11476983971)) (node (lf 8338874188302428700867) (lf 134703329247300) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1071986469458690218) (lf 8560181050895361425440) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 385055) (lf 1116998269764829248) (lf 385055) (lf 385055)) (node (lf 26941055082509) (lf 14630469708) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731147) (lf 828750301493461000) (lf 7449731147) (lf 7449731147)) (node (lf 1085497268139327664) (lf 936856486981271620) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 14295408787) (lf 810733700605444124) (lf 14295408787) (lf 14295408787)) (node (lf 12148170915) (lf 8855491120846208843872) (lf 12148170915) (lf 12148170915)) (node (lf 136354476007636) (lf 6051198665889813790732) (lf 136354476007636) (lf 136354476007636)) (lf 1148553160883421374)) (node (node (lf 1946329101) (lf 9371756731943835041836) (lf 1946329101) (lf 1946329101)) (node (lf 12752076954) (lf 1103469879702585366) (lf 12752076954) (lf 12752076954)) (node (lf 1013431976714698912) (lf 8191237155624174780436) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3359031))) (node (node (node (lf 4630814725) (lf 3408255) (lf 4630814725) (lf 4630814725)) (node (lf 10846928735012479320070) (lf 9371981916323250487348) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 98531217821735768159698950) (lf 1103509465208782916) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 69826438324303) (lf 909828290939273254) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1695903) (lf 119852807929867) (lf 1695903) (lf 1695903)) (node (lf 1433647) (lf 123159530176596) (lf 1433647) (lf 1433647)) (node (lf 7583965263) (lf 8560036922513145774088) (lf 7583965263) (lf 7583965263)) (node (lf 2040053) (lf 1044949475108126800) (lf 2040053) (lf 2040053))) (node (node (lf 12282159251) (lf 8265006121918684200988) (lf 12282159251) (lf 12282159251)) (node (lf 1098979476296204436) (lf 9150639029324633423974) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 14832853205) (lf 828747003226963980) (lf 14832853205) (lf 14832853205)) (lf 3293449)) (node (node (lf 4228128799) (lf 8634031084182186917932) (lf 4228128799) (lf 4228128799)) (node (lf 96114251527134608588390430) (lf 1103478676466827296) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 61029808136231) (lf 7305658333195195957270) (lf 61029808136231) (lf 61029808136231)) (lf 3162443))) (node (node (node (lf 1237127) (lf 1008892084880637963) (lf 1237127) (lf 1237127)) (node (lf 15637880999) (lf 126456051843126) (lf 15637880999) (lf 15637880999)) (node (lf 7047094281) (lf 1103509466953613406) (lf 7047094281) (lf 7047094281)) (node (lf 131407411994799) (lf 882806693443436586) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 11879456909) (lf 1117015861950873696) (lf 11879456909) (lf 11879456909)) (node (lf 12819226795) (lf 1080987063388209238) (lf 12819226795) (lf 12819226795)) (node (lf 5839167571) (lf 1071957875511640072) (lf 5839167571) (lf 5839167571)) (node (lf 16712130743) (lf 8560181070686570725444) (lf 16712130743) (lf 16712130743))) (node (node (lf 14563844233) (lf 10469687324) (lf 14563844233) (lf 14563844233)) (node (lf 135801968320663) (lf 1103490769484300296) (lf 135801968320663) (lf 135801968320663)) (node (lf 105785658228184424664121374) (lf 1044936278015803404) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3211543)) (node (node (lf 14966579351) (lf 131952938975276) (lf 14966579351) (lf 14966579351)) (node (lf 140200551833775) (lf 134704671260708) (lf 140200551833775) (lf 140200551833775)) (node (lf 9076870068535266394310) (lf 972891878788300822) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3408215)))) (node (node (node (node (lf 548883) (lf 3457387) (lf 548883) (lf 548883)) (node (lf 123708011454609) (lf 1080962874132234292) (lf 123708011454609) (lf 123708011454609)) (node (lf 5033746499) (lf 1103503965905731626) (lf 5033746499) (lf 5033746499)) (node (lf 1630363545429098570) (lf 936849888300892192) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 95118293082253) (lf 1116991672963498036) (lf 95118293082253) (lf 95118293082253)) (node (lf 90068884478223274941366282) (lf 123158187999296) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 42336231399437) (lf 8559955857719852957704) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507192107217) (lf 972886382974910512) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 14161207443) (lf 7084324429206577840156) (lf 14161207443) (lf 14161207443)) (node (lf 132503030833297) (lf 8855491117547673960538) (lf 132503030833297) (lf 132503030833297)) (node (lf 9002984002601856041108) (lf 8560199052099731406856) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2089087) (lf 8781650092559614853200) (lf 2089087) (lf 2089087))) (node (node (lf 14698127515) (lf 9150638988642703196188) (lf 14698127515) (lf 14698127515)) (node (lf 16711622837) (lf 1103509461450686476) (lf 16711622837) (lf 16711622837)) (node (lf 1585320401457250336) (lf 828753600833699860) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3260711))) (node (node (node (lf 1597603) (lf 3375481) (lf 1597603) (lf 1597603)) (node (lf 1351717) (lf 119858847760436) (lf 1351717) (lf 1351717)) (node (lf 5704884293) (lf 16443441336) (lf 5704884293) (lf 5704884293)) (node (lf 16175177963) (lf 118759605174308) (lf 16175177963) (lf 16175177963))) (node (node (lf 1187979) (lf 119852807847947) (lf 1187979) (lf 1187979)) (node (lf 95119232770189) (lf 1117015860944044108) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448523) (lf 972865489569316872) (lf 14027448523) (lf 14027448523)) (node (lf 1666396739890462770) (lf 1071964475802632260) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 12147925125) (lf 9150395794262824747036) (lf 12147925125) (lf 12147925125)) (node (lf 12282388627) (lf 9372026976508780085344) (lf 12282388627) (lf 12282388627)) (node (lf 1558297154224275482) (lf 828743704692031500) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3260675)) (node (node (lf 121506572230805) (lf 100067101294636) (lf 121506572230805) (lf 121506572230805)) (node (lf 532525) (lf 134702523662358) (lf 532525) (lf 532525)) (node (lf 7181492323) (lf 8191246162823429537812) (lf 7181492323) (lf 7181492323)) (lf 3309887))) (node (node (node (lf 10000375941) (lf 100064618266635) (lf 10000375941) (lf 10000375941)) (node (lf 12282355879) (lf 981884780365316150) (lf 12282355879) (lf 12282355879)) (node (lf 126457193447558) (lf 134704671539270) (lf 126457193447558) (lf 126457193447558)) (node (lf 110621361578709332299202606) (lf 1044936279760633894) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1140957193) (lf 136348502523990) (lf 1140957193) (lf 1140957193)) (node (lf 7449485359) (lf 136353669906516) (lf 7449485359) (lf 7449485359)) (node (lf 7584096337) (lf 972870987127537672) (lf 7584096337) (lf 7584096337)) (node (lf 8523817079) (lf 130856380727406) (lf 8523817079) (lf 8523817079))) (node (node (lf 10134659209) (lf 9150449837458353291292) (lf 10134659209) (lf 10134659209)) (node (lf 65424633159703) (lf 9372063014101892137072) (lf 65424633159703) (lf 65424633159703)) (node (lf 14832803997) (lf 7674584201973245181964) (lf 14832803997) (lf 14832803997)) (lf 3260685)) (node (node (lf 6375596059) (lf 11543429164) (lf 6375596059) (lf 6375596059)) (node (lf 12953575583) (lf 134704671227936) (lf 12953575583) (lf 12953575583)) (node (lf 135805726957799) (lf 936849887629803542) (lf 135805726957799) (lf 135805726957799)) (lf 3342667))) (node (node (node (lf 1188959098322862084) (lf 1116978477548142603) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 15637815461) (lf 139650191573046) (lf 15637815461) (lf 15637815461)) (node (lf 1663051) (lf 5682227753418909384712) (lf 1663051) (lf 1663051)) (node (lf 140203773452463) (lf 999900283755282474) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14026940553) (lf 15704342539) (lf 14026940553) (lf 14026940553)) (node (lf 16040583343) (lf 16107044950) (lf 16040583343) (lf 16040583343)) (node (lf 5839151123) (lf 972881982243979272) (lf 5839151123) (lf 5839151123)) (node (lf 1144050661371723958) (lf 999917877686157380) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 14564139169) (lf 1144000075715493916) (lf 14564139169) (lf 14564139169)) (node (lf 9076626847213796245654) (lf 1103503963624030216) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 140202833862875) (lf 7305793435686459179020) (lf 140202833862875) (lf 140202833862875)) (lf 3326231)) (node (node (lf 10625756950164884652048) (lf 9371981911925203976236) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 4362592305) (lf 1103478676869480486) (lf 4362592305) (lf 4362592305)) (node (lf 9076870068535266164902) (lf 828753601236353050) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3391835)))) (node (node (node (node (lf 1138821) (lf 3309935) (lf 1138821) (lf 1138821)) (node (lf 2885984291) (lf 116560312827956) (lf 2885984291) (lf 2885984291)) (node (lf 13624713411) (lf 1103489672657010736) (lf 13624713411) (lf 13624713411)) (node (lf 13355938164155175485482) (lf 7305766425083811184672) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 774698310208405636) (lf 100061329932299) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 15772000427) (lf 131954281152576) (lf 15772000427) (lf 15772000427)) (node (lf 1495239061920055308) (lf 7674521149379438624776) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 132507057856721) (lf 1044953872617766960) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1220629) (lf 8043555121041219354652) (lf 1220629) (lf 1220629)) (node (lf 132504104607889) (lf 9372063002007264231514) (lf 132504104607889) (lf 132504104607889)) (node (lf 52232641372183) (lf 999917873659625480) (lf 52232641372183) (lf 52232641372183)) (lf 1720444884563509310)) (node (node (lf 1286173) (lf 7822230229749414133804) (lf 1286173) (lf 1286173)) (node (lf 16711688377) (lf 1103473178103300116) (lf 16711688377) (lf 16711688377)) (node (lf 123710025179345) (lf 7674638249566820237332) (lf 123710025179345) (lf 123710025179345)) (lf 3195179))) (node (node (node (lf 1409359877) (lf 3473785) (lf 1409359877) (lf 1409359877)) (node (lf 12148056227) (lf 123157382692916) (lf 12148056227) (lf 12148056227)) (node (lf 116561454579844) (lf 1103489673596534846) (lf 116561454579844) (lf 116561454579844)) (node (lf 1957999) (lf 8191246171619522560036) (lf 1957999) (lf 1957999))) (node (node (lf 1695889) (lf 116557292945492) (lf 1695889) (lf 1695889)) (node (lf 130304007577765) (lf 17046683724) (lf 130304007577765) (lf 130304007577765)) (node (lf 13893198023) (lf 7674584199774221926408) (lf 13893198023) (lf 13893198023)) (node (lf 2007219) (lf 1044943977549987910) (lf 2007219) (lf 2007219))) (node (node (lf 117110136348821) (lf 819740899860201500) (lf 117110136348821) (lf 117110136348821)) (node (lf 3557187605) (lf 136354877866086) (lf 3557187605) (lf 3557187605)) (node (lf 122610245066955) (lf 7453151215494289850380) (lf 122610245066955) (lf 122610245066955)) (lf 3482023)) (node (node (lf 720662262378037388) (lf 8043645201829859950636) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 368669) (lf 1103509462121775126) (lf 368669) (lf 368669)) (node (lf 15504007363) (lf 8560226080294565445652) (lf 15504007363) (lf 15504007363)) (lf 3211591))) (node (node (node (lf 13221666949) (lf 9060401163) (lf 13221666949) (lf 13221666949)) (node (lf 11879637157) (lf 1008906378532274230) (lf 11879637157) (lf 11879637157)) (node (lf 7047012421) (lf 1103503968053215306) (lf 7047012421) (lf 7047012421)) (node (lf 132507192090799) (lf 8191237165519779430438) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 2214731785) (lf 14630469643) (lf 2214731785) (lf 2214731785)) (node (lf 4228243495) (lf 9371999948313946046548) (lf 4228243495) (lf 4228243495)) (node (lf 132506252353681) (lf 7674638242969750470664) (lf 132506252353681) (lf 132506252353681)) (node (lf 8523800679) (lf 8560172060188781084734) (lf 8523800679) (lf 8523800679))) (node (node (lf 14563942551) (lf 1116978477548535836) (lf 14563942551) (lf 14563942551)) (node (lf 105015777091735) (lf 1103469878763061256) (lf 105015777091735) (lf 105015777091735)) (node (lf 69825498701911) (lf 7305676342096147333132) (lf 69825498701911) (lf 69825498701911)) (lf 3244303)) (node (node (lf 10805829787) (lf 8486484153190006341676) (lf 10805829787) (lf 10805829787)) (node (lf 140200686117047) (lf 1103473179177041956) (lf 140200686117047) (lf 140200686117047)) (node (lf 128108608413863) (lf 7305793441184017317910) (lf 128108608413863) (lf 128108608413863)) (lf 3490125))) (node (node (node (lf 106507) (lf 11543085063) (lf 106507) (lf 106507)) (node (lf 12416589961) (lf 981890277923455040) (lf 12416589961) (lf 12416589961)) (node (lf 99740291179273090748661770) (lf 7453115184498247565320) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9372026984762365821102) (lf 8560226092389193351210) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 7674638256168252833928) (lf 16644104312) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11216124826914795126800) (lf 1117021358502264918) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14698569923) (lf 7674728314962298044424) (lf 14698569923) (lf 14698569923)) (node (lf 25233924214) (lf 972891882009526342) (lf 25233924214) (lf 25233924214))) (node (node (lf 972878685320429716) (lf 123155772080156) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 12416639157) (lf 1103466580496564236) (lf 12416639157) (lf 12416639157)) (node (lf 140202699612367) (lf 972886380558991372) (lf 140202699612367) (lf 140202699612367)) (lf 3277083)) (node (node (lf 123705863954589) (lf 100067638165556) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115691389105) (lf 1103490771497566246) (lf 106115691389105) (lf 106115691389105)) (node (lf 7584161895) (lf 8560181047596826542106) (lf 7584161895) (lf 7584161895)) (lf 3244383)))) (node (node (node (node (lf 1204359) (lf 3457393) (lf 1204359) (lf 1204359)) (node (lf 11208532131) (lf 9150539922645040398388) (lf 11208532131) (lf 11208532131)) (node (lf 14161600707) (lf 134704671359024) (lf 14161600707) (lf 14161600707)) (node (lf 131407411962059) (lf 8560172043696106668064) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 385041) (lf 12885426183) (lf 385041) (lf 385041)) (node (lf 1417261) (lf 119852807929932) (lf 1417261) (lf 1417261)) (node (lf 6376005711) (lf 7305604282303086018568) (lf 6376005711) (lf 6376005711)) (node (lf 1085498367919587536) (lf 999903583229689918) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10182836931262867980292) (lf 9150359765465805717532) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 3557187619) (lf 136354475212896) (lf 3557187619) (lf 3557187619)) (node (lf 136904298930389) (lf 8781695088973470040072) (lf 136904298930389) (lf 136904298930389)) (lf 140204243271902)) (node (node (lf 15944730714125) (lf 98967589650476) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819194011) (lf 1103489670777962516) (lf 12819194011) (lf 12819194011)) (node (lf 123709890896033) (lf 7674701299961603538964) (lf 123709890896033) (lf 123709890896033)) (lf 3244337))) (node (node (node (lf 2483134469) (lf 3219847) (lf 2483134469) (lf 2483134469)) (node (lf 99517413499013) (lf 131953475846196) (lf 99517413499013) (lf 99517413499013)) (node (lf 5839052867) (lf 1103492972534120516) (lf 5839052867) (lf 5839052867)) (node (lf 69826572574823) (lf 828759099599880230) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1302663) (lf 14227767307) (lf 1302663) (lf 1302663)) (node (lf 1062946280693907620) (lf 1144050653250650188) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16040714439) (lf 7231871349203642138632) (lf 16040714439) (lf 16040714439)) (node (lf 1859795) (lf 999910180299456586) (lf 1859795) (lf 1859795))) (node (node (lf 10256632915856606773254) (lf 9371765730346996776988) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1098979476296319140) (lf 139653681234026) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 999920078253867162) (lf 8559955859918876213260) (lf 999920078253867162) (lf 999920078253867162)) (lf 3178761)) (node (node (lf 990879889489035404) (lf 8633941012189639344172) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 69823216672815) (lf 1103489671180615706) (lf 69823216672815) (lf 69823216672815)) (node (lf 1892455) (lf 8560289130689348747284) (lf 1892455) (lf 1892455)) (lf 3342663))) (node (node (node (lf 188423) (lf 85767007469579) (lf 188423) (lf 188423)) (node (lf 12416589991) (lf 119858981978166) (lf 12416589991) (lf 12416589991)) (node (lf 7047012361) (lf 1103509466014089296) (lf 7047012361) (lf 7047012361)) (node (lf 140203907735759) (lf 972891879862042662) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 5436088337) (lf 15033491552) (lf 5436088337) (lf 5436088337)) (node (lf 11879702695) (lf 1117012562409111638) (lf 11879702695) (lf 11879702695)) (node (lf 1080987069898670224) (lf 936849886690279432) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 7986798647) (lf 972891881472655422) (lf 7986798647) (lf 7986798647))) (node (node (lf 10805747849) (lf 8486457122796149047324) (lf 10805747849) (lf 10805747849)) (node (lf 105015642841239) (lf 1103478674856214536) (lf 105015642841239) (lf 105015642841239)) (node (lf 69825364451415) (lf 891813890684928012) (lf 69825364451415) (lf 69825364451415)) (lf 3195157)) (node (node (lf 10671579287) (lf 9150593961442522431532) (lf 10671579287) (lf 10671579287)) (node (lf 12819292319) (lf 1103486373316771876) (lf 12819292319) (lf 12819292319)) (node (lf 135805726941383) (lf 7674737329858134196246) (lf 135805726941383) (lf 135805726941383)) (lf 3424597))) (node (node (node (lf 1155211) (lf 98961147199499) (lf 1155211) (lf 1155211)) (node (lf 828759099600830600) (lf 116561118134336) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 129207314768067) (lf 5903624711100845686792) (lf 129207314768067) (lf 129207314768067)) (node (lf 62129856913489) (lf 936849889374634032) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 3422724115) (lf 17046683659) (lf 3422724115) (lf 3422724115)) (node (lf 12953460911) (lf 123159932829786) (lf 12953460911) (lf 12953460911)) (node (lf 186922681647124) (lf 8781532959386884407304) (lf 186922681647124) (lf 186922681647124)) (node (lf 1121531563521933496) (lf 1071975471858434118) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1269787) (lf 126454307012636) (lf 1269787) (lf 1269787)) (node (lf 136902151184567) (lf 1103475376589717516) (lf 136902151184567) (lf 136902151184567)) (node (lf 1144037465621479582) (lf 8560226075896518934540) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3244321)) (node (node (lf 12953329821) (lf 8265006135112823734324) (lf 12953329821) (lf 12953329821)) (node (lf 869299194036617376) (lf 1103503965637296166) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 16175145191) (lf 7231871362397781671968) (lf 16175145191) (lf 16175145191)) (lf 3408225))))))
set_option maxRecDepth 524288 in
private def p29859 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1aba398c8290d5d104e3d9841280271cc4009472f8e5e004a396c72d00251cae39580128e531ca40094fff81ae01747ff4fa380c23e8a7ddc10100be3eea827c1c3209d408e25890229ed7020c7b54f418d8e3d02797c06b1e5d3cce0778f329e7703cc79d4481810a120204dc07f0135025e03f809686871b2c1a143458d960d12794c0691e51120e0428482890f0214243425580d2095214ec08305391436364850c8297019c0a5409380fe024a04cc07f0131144e36485128a1f1b24287450b8d92142a288c6c90a210d063658340868f1b2c1a3433f8d960cfa37fc6c70dfd1c0e36387028e031b1c3804f1f81023c7a0cac0810329113e035844e88a301ac2284f498d963d227a3c41d1e8d3c660348f18a0a31dfc0f64fff9ffe01ba827c07901fa06640c0504d8b7600c27eec0d91fb9412e31786a6a093039404ac07f0129411e16680dd07e60bd23cac795052141162d084e088a701ac22950438ed21eb2820c59903ba160a81fc631058140f63298724a07703cc26e47af8ff21eba81cc6bb0e451f3e3d887ce9feb1d243b8c83d0ee11e460098ff50f2140de07d813ea06b02040f190308eb300b400c8436887300bc21c424980c20922056c759015940ce07a84b1019540c607a902f8966032a816cfd1011940ae17f80caa0530c040654763902a1d8a813c07b0f391ede3b987b6a04b0e041b5502380d2175c228500d881e40327decfbd01593e8e1688fa2a04303d480e501f8f6e1f2641f87c8a03b020c16e80ca890b0214242430f861e032a7dfc0ad1f7e0502244c0850911406e03482df0195405e0e68079202d08c611883ad05e940661a68fb0a02f040480ac34d0f39404e01a808c8f331d0c3cc475d8eba02b2808c7110791403e02e8140a01b182c23c47538ea602b27d2cfa50491209642088250d5d402602e9008a0171d0c3cf5009807201ba803c0d705963ec2802c05d1f39400e1f982f89f6301747e387f90f22091c00680051f613f1e02e87470eda3f1a7decfbd049540063b487749f6f004c0568fb70e551efe3d887be9fa33f4405647558eaa02b27ffcfdf03d93ff63a1874c9ff713ac2a9852e9ff3154c590428d80f60a327fbc7d90f621d427edc5550f510ad603f80e7056a3f6a39ac7350fb13fd63fc87309fe710040b084049fe3138c2c64fef8d9e1bd27f6c8470fdf21043f74833906a20ca3adc75b01593fae3f5880510991f7642087dc9ea717fc35347958f2a3d4c17a4fe9840e10127f3c6d90aae1c5a421c84510863e527f2c4b501953f3e0718fce9fc720f43ca4fe18436171c126478d905a1e327efc77f0e8720b43a14fdd80c23f723cec05f015a3efc0a247978f2e1e7417b4fdd806e01ba3a5c83f0e953e7e7cf82f69fb701440494fcb80f6018410d8fcb051e1e2c7ecc83f0f2d3ef67de878c9faf081c2034fd580c23f2a7e9c1c3033602b40458fd18ea620f43a44fcf80fe01240494fcd8c76263239ac0ad0e6a1d723abc75701591ee641687b89f97086c1244fc9881e145c2234fc780de000c09f4fc581120bd43a5879d907e1e727e1c0851f8312bc06547a38f4602b23b4c82d0ed13efe3b48fbd905a1d5a3d1c7591e9a04fa399c7330f451d9641e87649f5b017c01c80d71f3b01bc0568f9d0e7d1dde40a87768f133eb43c44fbb839604fa7dcc83d0f111dce41f87728f6b20f43da4fb7907e1d527dac77b03dd3ece06e81ed015a3e743bd476b8ed620543c74fb1827e01bc7d7c7651f5b20f439f4fab8efa1d7e41f875e9f531ccc3c84fa7908e202e420880a9f4b1e4405687330eb53e8e10d82469f430bd47cfc0ad0f363e7641e8752903f09bc20347378e6e207a7cdcf230de53c9e3678f269f33196439047a9899e17ec7b3473b8e761ea239cc7e30dee1ce441c473d8e7a210a7cbc6d10bf21bca7cac6cf0e2d1e9642087a49f1f1b2c7c7473d8e7a20bc37b4f9381e608427c8c6dd088a146a7c7c32306813e3606485829f171b9c363837f0e013e2636386030dfd3e1e36786f69f0b1b6c38b4f8382563e023d3c8450f4d3e06363832507220d027bfc7dd10821ffa7bec38d1ef13dee1da89189ef31b24192813306813dde36383950e01209e41386ae8fbf20d43ef4f758dc61c827b9c7db0fdb21143f64f718a361f6c3f2c8450fc93dbe1d283a706620a727b6c3170606032a7b5c2e505393da638986871086211440d4f678de63d962c584e3906620d440044d989b202dc2714f6389ce13f27b0c3a507523d7e041822105ce0a727aec3d107493cd620e8f349eb7021425b841d09113d663658387067d3d5e688845b1a093d563c48f53907a1e6a7a8c0b3016e15f27a7c4bd03ce15f23d5c83d0f55112e035844a9e9b20543b54f4b8b9a17543624f49864a0cfa112c0bd018600c2111c223044a1b127a3c06b096e112a7a2c4c101953d0e0ee857c9e831b943814f3f8936134a382c6c70e093cf636386e30e013cee2cd8f398966138279bc2e30cf13cd604284b709013cc604284171e6115fe258844d80d61054226457b8afe031c2bd4f3389621382798c4af09013cbe258844a9e5b11c43094f2b88e214ca794c5e31e313c9e37a8f258e2a3c8e4178f21908a210a78fc11303293c7636a86f69e3713cc27a80309e33089c17282549e2f154c78ac4eb0a593c4e26584cf155d) (ReplayFast.packedGroup 6 0x46ee75484631d8546e625f8450a36f1a748dac4b109b946ce1d78a94a3632a4c1d789e2a35f0ebc54b4843908620ba8d6d197019602041d451ab8daa1bca458c42f11611a2634491a98e6e20da8d3c5af14d13fb67f6852ea34b03cc0728d38a3470a8414651a18d06182c3cb519f806a1234045519d8a5611d28cdc5e304a942560e59094a33340dc3a64ffd9ffa02228cbc08305ce032a8cac0fb0202348a8c9c72b0e813efe02f8fbe8f331e6414651918546463e10d828ca31b16dc37686c4a31702dc05a871d0ced0a3e164821705420a3a8c4c1df0216052a8a8c4b722a1461e30883b9230b0a2c1d147f38fea21343f988090c76183c354c6a90e25460e1e5918186560e8a8bfc4dd0b4d45f68be8406a1cb0ee4872514f841a152c8a7517da11e16aa8bdc1eb0b1945e627384fea2e3139c8b851778aae3f9c8bac58d22e7200c42651719fce13fc3ef8848a2df0c14203516d871e0d028b5c3950e0945a60958340a2cf08e419f51658256458e1c68340a2c30e241a0515f8a961c328aec54b0a15456e31d8714a2b30ee4201515785ce0faa882c8110fae44128aac4f10a15454e317870ca2a31074229514f8b561694203908f0805453602b8434886310c400e843aa297014c8a4c4170865451e2aa858ca28b151c278850ca2870c941d4514189e2144289fc325068944f60c781bca2771f4c3ff513986261a823e8c7d1226544de2ab858ca26b0a5c1d451338c76184a898c6b70e1944be1038402a25b152489347d18ff61f42895c7dd0aae44a63ff858aa24f063c29f51258aaa14c2891c8390ded4486318870ca23f0c4c203511d90621bda88dc4f10a79446635d853ca22f01f403d8612861f0bf418751158d621c32889c6610cbe032c886911189ae169a887c6610195443610281f70195442e09b8344a21304b428651078bf61bd224ac8110fae1252882c07d00ee12562658494a2071acc3125101852e189a87fc169037143f614b83a2a1f71f543f950f9864a0e8a87bc30d0d4543d6110829ca1e701f403b90eca1e320cc40650ef860a1002876c4cd092943ae38d83a4a1d33fec873d0e30fe143960f58402a1c720cc37b50e187a21c8286fc4b309ae032a86ec4e90a65436e03087bd0f723ea486cc7570012092286bc07d094e1d4a86ac0530129434e0ee80f3205d43460d08088a19f0b341f983c2a19b16d431250cb859a0fcc3ad87af078543262a681bea18f3a3c744c4591d1143160248094a18712d433a50c1810215cc2b780cb003e065278fc5391e3d42fe1f981c71ffd42f60e8834d027d404e06c82d10436404a3cbc2a1042e1e5a85dc59d0e1942e634a84e0a09b16f482645df8a5215f22ecc5d90bbe1b1285bc5bf08a142d60278094a1671b2438650b18a9e1c32857c2e106311086210841f0d8942b60da8094a1570d3407d8fa30ed604fa15cc2b9012d42a640787f10a59429e32f871e8f1308548048789048d4296191833ea147127c3a950a1882a3cba84fc06703ca032a84ec6530c51426e34d870ca133033c01a806ea12f032426d509582020602849c3eb06560ea2848c3cf0195423e17081e9206142360f48f44a11719e433b85b50c55422632a80caa10f040c0a55085805a112a841c1ef01161d2c3be5081a00e10da83ac03503363ffa398c4c120e9104e20987309e8b0bbc7a2507f897a114283ec7610e9941ee2da85ec9fbf3f7c0f75079882a41de25e844aa0eb1c7483050738922022a838c1411e9a1cba836d06b20d941be25884daa0db039426e506b8d2e1c32148c2c905223f72834c4150895419e017843485230a4439f50658d8e1c32831c51702893ed63a98fb4a0c30bbc33c505f885a0482800c1412002060a148c21b0521404e15180352025417638e8584a0b712fc22642919fc60a4282cc4b108a5415e25f80ca8f2f0b243cb828ea0ab1c7417783eaa0a71fac3574fc99f921d22824c005206f1d0c0375033882a10d2816c0e9012d405e20a8436a0270a3c807c79900dd1e5603d82a1042e1e52806cfaf00dd401e20d84190d890aee02882bb012d400e0378faf1f753f86401858a9fa7153c0dd4fbd81a600fc1538fbc9f9703cc26d4fc98ee206020d9c04f036641221b8c78b1fb20a421b4c3690d7a0dc27e2c29f012d1e5616487949f7b01dc7e24fad80ee40b27d2c0611f4921160308fbc908303447e9483f838a3eb241ec2cd200520d603e900c905b0b5c80b482b80c63f82414c4a51f91209e0e29036904301ac8194819838a403a40bc1c5200d205603b901290270b447e5406f80ba01ba0c0c0790301091e0308246811b01dc046428f80f60a3a0c1c0790305061603c8184811301dc044447780fa11da223c063088d0936030824c84970184125414580be05120a0c05f0281050e02f8142827f017c09f447580fa11d2045c07701150a4603d829088f301f423c480f906a209a3f4c8350fd11f4e42087d28e5b20b43964761905a1d823a9c83d0ea51ca641e8728900b20f440947c7907a1f1a401c80510051fd640287f48fd720143f547e3900a1f8a3ebc8050fad1f1640287c48827208420948099042203a3eac8210fa91f0e41087c28ff7211440447b18f6220623fcc7b10ff51f663d887d88f671fe440b47878ff21e1a3c0c8150f011cae41f872a8f0b20fc3c246af9056)) (q (ReplayFast.packedGroup 6 0x3ad40338dcd00d2391426484d1099e1b7c05f8117006e03ec6f6873f0e821d1c3b2874b0ebe1ccc85e8e99102a357c71281732476065c71bc12109f6149a712c06b00d2391405880151cfa0b2c6f8cfc505ed2056032806b19ba00dc08b80bf00ce022c40a81970342067c7068df1073e48ec73482a31cf937b6032806b19ba00dc0374763a4ca01ac03387631bda378a3b1d2790ec633449304d798162005404a47638dbe13442649265098a414c29384fb02de02c40358015006e03ec6f68e25113a35e43b1819701291d8e034806b1cba00dc09087630e8a40247ee8e3704d63a4244ec1a1113937b626286df24ca49e48298527018602fc2be84f10a8e33442884d499a9237b40cf8d4c9a9306840cc8d48a4f313140b4926520a701ac231900199a23b92326c6cf0e25131626784c924ca01940358d0710a601a46608067192a131426880c3017e016c0118d0502d205bc6438cab01f60714800857d0b0614a438792790f461d543ae834b069a1f243d88ceb0e3a342c326864f0c0e16bc82984ed08ea120c680527980d201ac0328cc105b20b5c685871d19d54006032806b00ce32540e280fb00d2330406180bf1f7e0b6416882d71a16332c675871d0b0214a41cf9001193d49de302827904e616fc6698cb524eb085492652598dd24962932c45508ba1b7c06180bf00ca334467c8cdb19f649942be84f10a8e05a428852738186008c44a526580ca115422e852719f1498e2078474a3a3072c8e848d380d20194662805b1a36234c16c91f0a0fb151c3864cd18046005421a489d811641f409048958c5e120a349c2d90596339c3498cd08dbf1b7c44e88950dfa148c035806500460054931926519b9498e0328023002a117422a9262a4e33b7c66e526f86560dba936c38324b922561cc8894a4d71b8c37f526983d605ca933c30d080d499621b8edea4c710dc66d526180d6498422e84631b4149860358065190e11546424f0d864a0d0276fc45d08c63a8a74fc023002a10da731c6e706fe1bfa44ac6df00ca1bfc44a926308ba116c68e490180d6019468b845d1df522761cc889c8dbf0e6436f48d380d6019468d85c71a09230605f806b00ce379c77b834d0b8e3b7c82a8f0c912b030c05f8894914b019468b46df8dbe227606180bf1d961c0444ac6e30b05224e126876b0289222e05884da90db02c406184da8dbf1b7c37e8895018602fc03485831c9a1b7c44a886d017e030c2c186fd00d63b148fa8eb50b8e3b42436c6df0dfa225406180bf0b06030c0588ec509c217f447546df8732148c92e91f90dbe224c44e46df912a47e492e80bf0186160c060926310da0fac74f888b0dbe1114469488b914a0ef4480486d817e2254061858324c6148c37f86bd0d9a1b9493088d3088a238c460858b0ffe100c3ee81ff02c645e4436916d0236222a469c0bf0186160c03488d31192232c2c587fd1e421c4c2e385c11cc549861dc9265088a234c93088c8a4cb240493088e2a4c701ac75a52618d9a497e38b8fe19fc2213292ec6e70dfd496e2a4818f0371496603580690cb217ba929c3d1080949462a4870c86e701a403383e106560dca44ac5230732494a449c899112a49444495253818602c4011801524a6138421b806519be01ac92bceb124ab116475352538dc63e22829c6dd20a63e42928c4e71f22162c3f287fca3eb030c05891f4a49f030c01185350901433e0e390cea49b0b2c7d2524b86560e927fac0d5039e067c29590731fea48e2924c215248f0b6412452458a9e142a921c22508a5490625f8452a47f02dc05a871d0cf548f620b8480a47703c41fd82110b3205e291cc0fd033e060a91bc6eb0e411f3623b864b0f661f3291ac52b030948ce03d8079199a0e7c650501183aa0b6c8085231839604040a2522f884a1b12916c53b1e6948ae168824ca453043c0a55001839604040cc9000a44f171c179c07d0c16086c7d2824910261e4c17987b10c9547be8f7864aa44b12ec30f84250905488e8869212a4430dec201521f80ce01941068174a43b196490dc6e90e3d486636886f2a42f13cc21a52158dce0e0c38052138a9a169a908c3791f1d1fce37583d70e451aae2aa87f30d5a1aac3078fa70e251fce2aa87f32411483e1ca86fea41b1c2c905c1bb0372013c04b52098aaa14b2903c52122893abe7578ce708b23ae2902ccbd1c86480e22c8e44a40308e41a351ff8a461c028fec07f010207fc0db4f998dd23e628fdc4cb0d0d41d60e19074a3f31b9437f51f7881e3eda8fac69109c1362610684068e7718bc39d46af8d5e1f8c27e4d879b12361c0cd8d2ea3db15148f6483b80fe020c186883aa3d701fc04091eaa3e7129c8f8c64f23df1ecc3ad51ed810a02042b78540a3d7153410381baa3d311c429651e789d213fa8f2c4710c29478e2788542a3c31c2c0dd509d89d63caa2e5c5cb0d8920ee31982c08e770214041909c86a71b541a986f70e7620ea8efc26d080d47762aa852ea3b707fc20151d980fe02042a682010375475e4078848a3ab014c04b422d8d8a08b41d4501f8946103c223901f08f11ca603082150e51474e253840f0b8e111a8e8c1011f7d473e03e84a50ea5473616b81d50ead472e1c4812f068d472602791c781ce0ab404b51c58c0e0a728e1c6d70e2947060ed80caa37f03c48dec1dd0195) (ReplayFast.packedGroup 6 0x320c65781691b1932be0338d830a2e32ba6c6cc8308ba11646688595018602c4035806900ce495c6e58e4309ba215c34e8e7a995f12a406180b100d2019c02d8e911b46360c6c8886d09ba074c2ce869d1b0a365469980770005320e22f845919a21a5c0358e2502d236a239ac73509a522f63e284688d331dbc3fc85688d2f1a6434b806b00ca36746708eb3117a116475446998d2e008c00f80150d3215342a5843319060e3409c4c8b8da61bda34cc86d0d31320e0358065191636b422c8da48d331a5c2ca806b004600546cb8db31906363477b84630d323b92641c5511906058430e806900ce32bc22e8e5f1bce215c6c94c8382c216a234bc5950aa23bd434b8d971b66320c6c685a302c232ba641cd971bd201ac63f8c830aa2019c77b8e8f1bc2127c16582731c6a168c0b08e230b12216441f4de980d2019c22e8e5f1bce215c74a4697818602c4033928b0d2e116422f90011d2e369c6f44e978b2a3bd4945869708b2117c946928f10ae3a5a947c697251611648008dbaa51b01a46688e548d2f4a2c0358c4f0e1a334494086972505215e254805b03a6145c42b800381b20b2c3a98fbf0e7e000c037528b80ca33844368595251615440b085a49deb019477a8c8b1dea4a3422f8dbd04f23672946c06b1b5936ce035928b1b5a11746d9528b80ca322a77ac0651dea4a1e9438ce0a513334466d528780d63acc22c8cd11d51365e0358d971d664a1622e8ec28c3b17bc30e4ef59dea1652941cee508ca3bf293bc45908be3bc27e2cc4d08c630f277ac55102c216944368d8a995f019c0328caf1a2232642c485171191363603580651a09362e17882790c3a17bc93b461d80d601947ab8d188bdf117422f8f0a8b2b17bc7e2861d1b16363422e84590b2a3bd293fcea904f23bc22cac8bd1dde16547744ef59b16363430e8ef49dff086c7d24ef588b2400477f8ef4a00333d46214eff88be116406180b119a2369c7784ef588b211740118015086a3ba26c6c61d1b1636340358023002a3bdc23184351dc9363630e8d8b00d6363477e846520013b6e1688fd49b1b362c30e806b1f8a49fc2cd8e2301ae3acc6c68cd11dca00ec037806700d637842cd8e23038a035c0348e5b0186030405f805b00461cfc3a2878103e20fb413c8e8f0596205c1f983491db60fac82a856f1dfe435c2408ef4a50302c406184dca4ff01ac77d527780d631fc13c8e8e9bdb074480c4d8b8c3a01ac0328d8b1a0a019401180151a22115421a8cf89b7f210c7f74d9780ca33826c5cfc50c3a229405880c309ba16540328b6d00d634148358d1919a2115c67c4d85802a40b467fc6330e1933d601180150d9210da45ec023002a1a6628484328c3b3f142f7806b00ca008c00a8d8b0c3a165c2ce8d07117a347422b8698917b01945b78dba8d33365c67d461d8bde3f146c58d8500ca22f422a81690a423a7c66d42b3893a01941598cc900f60b4493b868d24e61a6467f8cf5244e334a159c0c100ca0084159829d0c5e187493b807d19e90ace31982b324ee01dc63948bd9b1601946f685ee916322c445e4d8580ca362c0358d850bdd362e7e285ef1b1636fa93ec0c3016249ee34b84dc9b17116423284630852030c058806b1b16165c2ce8f0118a2369a6c5c06b1b1536fe7e285ef00d636fc2cb81690a423a7c76f8ea6a4f3386422e8e1a9b7f01ac6df81691d6936fe22e845f1b7e167429092789d1709e47455279818602c474f8ef3188a369a6dfc1691d8936de75385971d5536be672845719b5365e28384369b1705a492b4d8582d23372641c06b00d2396a63fcef708ce3bf22f7c06b0046005463f85ef1b5610d493045ef80d631fc5d08daf1b1a030c05885ef10da16546d345ef80d636bc06180bf016236c46d685970dbe239c27085f90bde238a63fc0c3016231fc22e845f190636f46db8dbf191b165c26d4c8398fe1174641886d1b6a11746cd8db31b160e4c13c8d851b2d320e63f845908ba323493c8da3190636ca93cc06700ca165c2cd81749b77030c0588da7a0d61372646cdbb1b4e320e01180150a4210ca63fc0651906323463f816f191532360328c8d00ce07ac0ba8fc50b2e14846448e9f24c13f1646f8d8d818602c403285870ec636347e284db19113f162c38fc4a4cb115c67b523b9a3e115c67f505384e632da475c5f911d53f1606180b11b1a136c7e247c58f8a20e27e2c76300ca344403287631bdb05a466f484180f221026dcc7c90f15367e16b90189b2709e474a4d8d9b1a1d8c36f88f70be63a626c6cd8d1bda1d8c06180b100d6364c0b484db1ded364e6f68d8d02d2117c06180b10ec6136c78545efa4b2160a2f5c5ef0d7217aa6c6c763018602c40358d8d09b636aa6c6c7630046005422c886d086a368a6c5c2731b1936160348d930596036410a80671b0a02fc0b78d8b038a205c804901906921cfc6cf8fb920aa09242e38db89d333d9437c4e91804600543648437173d397601a8f9c9bdb1d8c06180b11bda136c6cd4ded9bda058c3b180c301623972734ceb308be3b326f6c06700ca37b40bd4e5d89b63b0a6f6c6df0a4e141c6f64e259c4a119422c8eb69c4b3a8c22f8eac9bdb01ac3b1886d24ad2056835909b050d1d8e36f806b00ca49943b18cdd1dbe3acc40a8d990a0e149a40ac76300d649940328cdd1d66))) (q (q (ReplayFast.packedGroup 6 0x1d4c27684730b62104a472c06b05960b5c1688e85073e3992471c19700d602c400a80951a91237e168883e919b07146d048cb8a361fac8914875838a035c6d044c7898e0714033806b0392378c0d98065022e21b42cb8174898f030c05884c709b5217601b9036898f08740d980d7006e1a3c26348598b3a3612347d0370efd131e2c3821d01ae07bc05f8197003e01ac0d9821d098e35240ca854503421a3c6688d6f08ca35dc6bd85971b2d1a3e0358b870e19131e0cb8d78843b01ac03281b300ce2d9c66e8c9501f608746828875195607140a087690efe131c42c8d030b3a2174068868e90bb16742c3806500d6019c64a81c516ce07bc0d0868e90b3161c032806b00ce32540e280fb02821da43bf80b1002a037c42e81ee898f01940358067192a06cc66e821d10ea32ac0e280fb02821da43bf886d1a06037c3b181ef032e06842638c748ec716243b144c781be01940358067192a071407d81410eda1ccc7a68069198202c402d801501260a7c4668ccb11960ab426784c719aa216416580ac919b01940358067192a071407d81410ece3f640348cc105a2463a465c0b1002a024c14f806900d6019466082ad19aa0b2c06e82f69117068444548ab816200541578092913b01ec10d872a91170344045487580d601940b78d04843b0194035821d1a09165601e819f0241164e3b0877488d7008c00a854b08650876032806b0b2a340c2358cdd0366030c05f80b10046007c00a85210a4a05bc10e85930a8a153468381950866120404a8c9f19e6340463a80451fe908760d9806500d611ac6558595016200542d3855110ea3a7c2f98cf3043a21760cb81a1012a31d210ec1b3008a019403585951a06037c0338c95038a11ac2c380fb00d2330402d81ef0efe1d843b48121104e139c216834b069e146c3f387eb104a20e410e86f910ba1cb243ac023002a10cc30d469b8342420a2cac46b00ca01ac0d98117004600542ca8521086622c46794697807a034444e45958b2a019403381748b2b019403585a11a0911ae436806500d6340c66e8d0502de32ac235858911bd11ae03580651a0a06cc08b80c3017e341c36f87630b0615f429388e709e2151c369851108521654472846b0be617e492c88e28b2b17ec235c6f30f8a11aa0d9c0c3016206cc26d85948d27171416580dd21b6111c0058011249916564458cd100d601942ca8cdd19b6115466f459599a2222c2ca468d80d601946548cad08aa32aa30dc06b00ca186c6798d0308c2342230dccbb19fa115468945959b2632222b4c45519850bce63c845518e50ace669845519ad06ce4458cd10d2e1654060806b00ce019402d80210b0e320c1798693190236ac1598cf31956325464385a10e1a074c68181b3093e118463a8d0900ee010406a849104f2335416587351f5a1a0c14f82a31a16332c30d829c856736ac640806700ca15a46428c931952074c28b85a10e1a32ec67b81b3115633f463980d5056515a603285690b42115c6588dab19021a6a2b4c457081611542548dab1902161c06180c100ca016c6448c97195a344c0e985170e1a06cc63c827919ae21d43df87f9088e15a42df85c70e1e3454346867890eb01dc16580d30eb91a4e179888b19a21a5c035806519ba336c65384550b42337a179cc830b0e222c66886970b2a01ac03281c905e62d8466e8cdb095236bc22a840b19be167443a86931b0a31c2349c0c30162019402d807701a21d7434984dc90eb01940358cdd00ce324428b84a9018603043df87f9088e15a42df85c70e1e369467342f39906222c66886970b2a01ac0328c811b5621d467982f31a1207ac34dc5511b76169a347cd8518e90bce032806b08c2340c0e4870d018201ac032802125021a6c31786330d1e49cc66a829d1a1634041658ccb095a170c17948758d2e33444458dab0b2a07ac641855100d601a46d485a71b5a147c43a8d830be6171428b88cb119e17ac2fd868f119921d634b888b190233446d585950aa207ac2d388751b0b030c0588d8509b921d66d9888b00ca21d463e4db38d2e16542a881eb19a2222c6d585a7190236ea6d6ccd1111601946c988b1190936ae2ce8169191136a634b888b19021c3264bc06700ca324c22a8c969977116c9324c8980ca49846444c8180ca05a45a948b7a3521a1a455c0650dfa147c67e88b7085e22aa43ac69719a2222c032887502d2321243ac5950d2e33444458c8300ca21d41398c8090eb019443a8c8182d2323a43acd830a2e019413c887502d2320243ac40b08aa034403b84a9039207ac2c3855101860304032805b05961d743df87f9088e15a42df85c70e1e365c1628875054e32dc65d8da58d2219e26cbc0c301621c1c3858da70b4d360e06180b100ce01945aa8c9308aa115c64b8c9b0b3a369a641c88b19a21a5c035806900ca330465f845508ae330c663859d00ca01a45ad8dba9117320c34b806b1b2e360c445859d1b4a30a43864da58b3a01ac0b48ba10e19222e061888b1b07360c2318c830d2e01ac75881691b55368e1a688169b433f7c0374d979b0611942318c831b2e364c0358dab24fa36c26cbcd8308c6334406180b100d6495c93d8e249b2b1cfc0374d9382d21a5a6c8c2a7011936362d0886c9b07320c668869700d63a8c0b48da0995f09e47434c838b2a1a5c668845908ba) (ReplayFast.packedGroup 6 0x2b60d980fb043a03fc08b8069015a1174060813d0c3a397c90f82791d2a03647ee82cb0e7e1d947dc82731c721e2410a834904921d8c4608f08827b06cc08b806700ca05d466880c10b3602b407f845f08b201a472a8eef24fe215c74440c181fe087409e81ab0a2e03020d5c0ff027a02b40d9845d006e03ec10e8117017e02c4034806700ca1b7c0ba886d0c3a397c1c988a70422065c13c8e951fba131c3a0413d818602c426d80ff015a117422c8ee90366045c06180bf0046005409e85171e1213b42be413d836602b407f845f08ba045c033806511921be40ba883903d6200c2c840c18732233a056c1b3022e019c0328175043a03fc0d98065085a18746888455093a33e41fe813d0ac603040e880ad19dd030607d806500b604fc3d1876700ee00043af841318f502b610e80ad06b20dcc03280ff085a344422a8cf90366045c06180bf03a6240474f91450b0902b609e806501fe10b4688845519f202b4235821d036603ec24e83f9018202fc058884f07d60804262870f0b46430466c90551946072c0d5413d80ca03fc2168d1108aa33e4056846b043a06cc07d849d07f201a466280c1017e02c41a4834d19de0fac38785a320aa04f48608ca300f213140e581ab19b1131607f842d043a09e430e41ab80ca346c070868311a504f610080ad843a03fc216861d07fa06cc07d80651a2212741fc80c3017e02c402d8211032e06ac2b1813d015a3efc3bb8517114a42547a1818f194504f6032821d085a34443b781d3027a1314464476f843a03fc216861d00ca34440d980fb093a0fe42b180bf016208440d583fd00b61e8c0e984c5070222621fec06900ca331416583fc8ac7019407083fd84f233620d5c07700f231ec0d58ca287f301a40328cc500b60ff41fc8cd919de0b2c070834d03a21e8c1be884e885b03fc0d980c3016210b426d44c78ebe0eb408f442d81f602fc0588065003e00542c3859b1a2e074c25485170ec61dbc10087f910c6158c29481951946067c04a8c7a843b019410e885d19be03fc22a9288843b03fc06180b100d6117422f821d01ae131c7348ec7085a384a263c21d01ae036406780ff08ba11643c38e7f1cf635642638e048f0f030c05887870d3a13723c3c06b01fe1174668925684671e1c119421d836600dc03780ff08be117406180b100d608747348ec7085a201210eccd10439217640280c3016210b442e48cd9da23afc3058e6e90bb019494348058366045c033806502e51e6685d84da8ec7074c148c5170281087639f876501fe117422c81b300ce3aa47538dcb01f608742d08db71c16145c40c421d81fe11640348e4308ba3a9c3a387330e7e20147dc80c3018202c40358065004213848fa867d0d3a3abc73d84ab0b8e0b3c17b8fd50c960a7c8e28e6681ff030c058806b043a03fc148876319a23b7c2168eb08ec706cc033829100ca045c0bc429199a20a422d8c7410ebe104e0588023002a02542198197082513b68a28432898f33d406180b1002a42b4836442b859603646f6429181fe08740358291250636341a7429181fe0874035842b02de0a42215c0c3016249ec436859f00d610ac386442d8b42136a215c16f189d0d3e1a7846308ca3be21a7cee308ce3b9a148cee508c63bda146c465187903fe10e81b300d603fc70682911c120a341a7806b179a030c05884671c46388442c84da869f09e4713428d80d6019c6e080fb00d2380401b805b004600546a68077019e0a341a7874d011609ac6fd9009042a1d04395875f0856048470c835389f610ca1a7c06b1a9a033c42e428d80d6353406780671b8201a470080371a920a3470b834b83a2367a146c06b073e380c14682a504d637ea146c06900d6380410d82d1019e403c1464291836601ac03380ff1b8203ec0348e011c1a08747ee82cb0e7e3f8c3b290bd1c2e0a441a58d4d1a920e7c8c88e02869706cc10e80ff00d63834148819700d238047ee87470e660b2c06c80b1002a024c14f83b105e90a4603580671b8203ec0348e011fba1cfc3a0875f006e048427d8e9f1c321194217842d1c4e09cc6fd88530e5103fe0d9821d006e01ac0348067098e0a441a7834b014e07140e38dcd1b8e377c6e4846308ce11cc7ee8dd71bc2379439f87410dfa3ee43af8e9f09f6048400680ff048e0d4c29088e6869708740d980d7006e01ac034806709da3ac472c8ddf1d1a03ec7ee87411b421d7c2c3812109f60d2c77b44ed843a06cc06b803708e63682209c4fb02410d3e148821d01ae06cc01b806b00ce0d3c2398413119a3732209c34f08e6087423382910366035c01b88cd082511ce2c38762882701ac03382791bc90d3e14884c7043a06cc0358eb100ce01ac6ef81c501f6035c01b8d8b00de36843a085870ebe048427d834b8732149a148c4c7043a06cc06b80b100d601a40338015032e06840cc82911cb2377c6ba8df5038a024c14f834b056a0ab47198e732012085416887988697019c0358ddf00d2396474688e51fba406439f8ed91fc60e7c8c78e72852306cc0d0819700d602c40338015052202546a14291832e06cc0d0806b016201a400a8291012a354a148c1c5036603ec0cb821d08c6119c47181a101ae00dc035805b1af2357c6bd82791ab623947ee881720321cfc3a0834f069635ac3b2839f1032355c03d8291113a)) (q (ReplayFast.packedGroup 6 0x321600a80ca99072f3c2c48c6099033d4c33d47cd894e1f3263fc2c9244d31f602c8434817f034405f4c7b80c2473263cc1d1215516c626185b0898f01fc26340ff8c6203fa2cac0fd0b2931de01f8d90913b018444e4c7588be32ea639d27725051aae31d86aa98df073c91a490181aa41ca47bc0f5236d23ae01e90d0907b037441e4835894620d2415c2d5105520a603188289157152445544418a8e110202dc1e300b5222e01e888a91cf0bb48cd48e5877a3e12471c1e920a90ae607482b8904f017c41348df82564842469c1e31e3d026e319862f119e026c05b8099012e229c00e8486813718cc31788cf090a120c453801d0135233e43188b1012d23260288240918312142418423224d22c600d801d0ff70a7406484828a6701e403e807b0fda1fec30a88d70d5a14ca455c18f0a81229e38588a5831e14fc36183a890c702d405b829d005e120a24ac49510c6221a44cc4c110db0ba40654863876621e431988f2892b221c1d9849490bb13342c54495892a184a42dc6bd0745184e43c863111dd125624a861300fa01ec89988fe8c2744144594495875a22cc03e807700f6184c24a86149023081c9094441831e11023ebc6bd1eb9184e03c807d00f61ab42d788ed11421ba41e887210e4618dc30988110fae1fd4879853311c215bc46b485986560daa42bc3990e09215628f870090a7439c78b48518dca483a427c6e921c120161eb92368f331b042f647878d1646a437c476f83d6163a394c037217d1b7e19283a48d37421c0be468d8542411a339c4bb05d2188433a4671898207a438e85808c3b086c915461b80aa04e22f7cec11da6182c73845df876a0edc4d245b98bee17ec59b45b188ba0d3a276c4ed1ead15a61d482ab1ec1158e68c84ed8bde31fa1b9c03506e5131e03280e31e8913163b5814288e7085416b824688d7038c862444189e214fa21fc6c5200e10b62dc803088271b3c7cd871287fb174492043f9844e3daa1b9c0cf1ffa01ba1acc3910dfd0bce2a68cfe8567087c12a421d8ce2032433940ff852e0afa061c5c7248d0056061801501fe019c10e845919a2376a10ec06700ca3262061c015018603fc436821c8187005407f82b305e6116422f83590b3a019c06180b10e1a334493d8ddc86b3019c67a8bb085e7005407f8cd11b050ace07f8015043b33440338c9708b211746ec41b389d213f20d5c73d0e2502fe01e869a815b1e2c12440a78b2e177a00accd10029016e29d8194802b029c056821d036603fc06180b1017e005426d816f00b606ac07d85970a4222c40e2806900ca32fc6698cfb0596037428b84a91f7d06ae0328b571952115c658927d018602c43cc41758b0e136a09ec1c501ba3efa060c6c90d8e149a02dc05b018602c403284db10a6148442c8855085e2d9202dc07900fa01dc0328b5118e631bc63b8457249e36ec63e401581fe029c0608065017e0acc16580ad043a05bc34680dd038a06cc07d805b002a33dc205804503560d640ba813d03da227439581970342333410a82f3115632da1acc06500f601e44288ccd19420e7c20241ab81820b2c06e806507e633b4919806519ee011420581c50182186c07d805b027a1cac10a9052827b1d9c09e8754802b03fc05380c100ca02fc15982cb015a08740b7868d01ba07140d980fb0162005422a847306b20fcc67481ab03de065c0d0809505e50d6616580dd038a019402d81f10efe05d43b4807b00f242f46648c9d073e33a2156c7af219d06ae0e280fb00ca016c0ba807b00f233241cf8c9c82eb1dfc3bd87690ea604f62218140817f029c10e80ff036602fc13c861a818301a40328569197d02fe032827925021a5491d806900d617ac1cc806501f601a402d826b017e331c67e8cb90b8e102c022821510b61e4492440bf91d623da053c0ad043a05bc07f81b308b2117c05380bf19a2387c06082791c0d03060348cd11bfe03ec06180b11fba1cfc3b28763191a387205fc0a701fe117c22c81b3015a087402d80c1017e21b401b80fb0b2e035c668900d0ec63a2c77940c1814e03fc22c81b3006e02b407d806910da165c060876319a2395a060c0d72019029e07f81b3006e02b410e816f018204f406b80a702ea01bc22e845900d206ac729417581ae116422e803700b602fc0ba806f195e06ae01b80fb0b6105d622f845d08b2334477540bf838a035c07d8fdd05961cfc3a187651f722064222844321b1029e22e845f014e02fc1398d7e817f035c01b8174814f035c22f845d006e03ec034805b017e06ac73080a71c7502fe06b845d018602fc0348d551a9e402439f87651f721d8c40c90bd1afa11146b6858324921c746c041ab8dfa035c01b80fb034201bc3a0875f1c6d05d603781a1038a035c01b87410e8a1d2c3c08089075e07b2053c077014d04f622c806b19a249e2053c215014e402421f9192814f085403b80cf20121cfc3b28fb90e52050422080a704910306290858708b2117422f816f018204f40ba82791dd505d622e845f016201a400a82791cc238a40ba8197034235fc8a5809304d63c1c1568e3b00fa128c46f8e7682eb071406b80371b4104f60118015086e3a1a060c52108be117422c80c11d3e3baa060c52102de09cc06c803700de1cfc7dc876501f601a474f845d08b2394c70d8e310596206410a84450491) (ReplayFast.packedGroup 6 0x46230bc6171022245a30bc5ff0c2d1cbe2b09213040e270a2b0c3b3124114ce4cd8d91004612142578929066f0804909411d804627fa08cc4e90d9e0eb47f790e3106220bc3f887dd0a6614b486e84ff0ac2047408c8337030220943bb85b3113e1cba4ffc48513af0c2442849178766245a4d6c5af09d21fbc405882521ba37d4661461787661b3c4db89d70b5e191437b8831105e202c79086171aaa1c5414589ad077246024cec99d13fd382632286d70e25362e322842f09923bb24cdc0231b16266a701c3b313d135266ff8d490766276a6ffc3b313a936061298d8093e70ecc4f94cd7876627aa4ecc3b313b1266e66b802308de281c6ff899a93830ecc4e04dff9bfe0eb41d989b91a9227026ffc3ad076626da4cdc99b140226746a489fd875e26924cec3af1339266e4fe83af1335281e50389c3875a0ecc4e14a07934e0ebc5034cd78046335c18688510909335e0118dff19ae380a703c3b906360e8a66bc46f1ab2335c702c3ad151d335e3678cd71abd380e6ff802308de38065208a370d9e335c5174dff9ab6290a6fac28b1be936461da8d909bf71ac435985e69b23008c6c58d909beb05fc18d83a89b1722c424248a7832a362c1d348638a2e34f2011c023114e1c2c0c8886307a237d41d98633075a26ea6fac70b0322218c1e886331bcf267c1d78a0090c749cc31980850e4a216c25d866110c6032a6f2c3b71bc9229e6f383b3004618cc4538f7b1bcd37b618986a49bd30cac8c183cb0dce0dfc1fc836a9bcf008c31988a71bbe008c6f2c633133d378e2ab8712914f1c2c0b088a692570edc4954de18dce0dfc1b54ddf876e24a20c8c19107ca40e429f4ddd8626100227ec8030fd61f8c36c84e70aae13f26edc3ad1481376618a80ca94070ebc5014dd786261a8a6e6c5fd0dfd286e18a902887071b9c30183830dfd248e371871e921f0ecc487490b92160ebc49149c7938e0ecc50d4dcb898618dc3514dc98766247a452c54911492306211922e91630c4c42847fb8bd6095c35246158b5e1914307422b87621fea0b0c6151162233c1fc80851182063c0dd80c9018e11ec112853f037a3dbc11586bb029a05840ff836f07d5371e1d683b3136532861db89968047008c6508caf1b7624a26e0c3b3123936ee1d989189943008c6504d938976032a650c3b519413606376885899430edc4cf4c81940226561d989ba929f0eb44a5c3af133d250625784bb0c061a7a3fdc3b713291856015802d0ff50bf6028809480470214657861505fa25048328535074e0ea4195894b129e158c2418023061e032c16080e90c061a9a4a7c2fd19020faa4a5c0b3018e120c00e80951b0125064a58caf129e32844a0494f929632bc30a8c811281252e6578d93194232246578d931942368490e8dbb1b82253c491894b126616bc368831d0dee20c441284e7128537066578dbb075a24a26ddcd93194236ba6c9ccaf0c2a32046c942fd816a032417e8483058236de00e809499030c3442882bf0582014404a80b501d232026d9cdaf12520eb44a44daf87620ed45004dad876a257a665c28908d60b12655c5450e1921462578cca901313e40c9853e8c2b364c6508809195e18541da89808c2b364c6508809195e18541da895c8c2b364c6508809051632bc237861520ca14d46838851076a261c49c897f063a32ac27389668c2b364c6508809051632bc2378dab076a261430a89869b570ed44a84ca187a2328439185350fad36962578482901311bc6c98a0b142e290c6d28a4120ca151451b8809147621462fe8850901328f4145864519861b5c404884b0e2636a62ab8a269b4b290c51e828b08de1856367842f0c2936861f086eb0e45364e6c98caf075a0ed44a44ced8bfa33b26cbc3090d4d364e6578c969b230ec45004d8d883a12dc2414caf8a92063c6574d8b832a424a6c2c6bd0751216e42d87229b070e8c0f081949b030c241604c81990243da6bfc4af0b45342e68a8d0a9af3031c1f54d778aa61ea26bac55715b535be36790e29adb1fbc8944d6b8c8a2c12540c3ad1501357e1d68a8695130eb45444d5b875a2a6a6acc3ad15310cee18e833a9aaf0eb453f4d5389d2354a6aac6db077a1c520f9c1f30195354e37b88310fba1fbc27f90dd022e05fc0de4d4f81e606ea655c5af0dae32aa6a6c6e90be125962ab89649a931b3c66bd0e719ad350e0ef810b032934561da83ad129d342e49783b11409341e1e5924a9a0312ec33b4cfb877205fc1d24c95876a260a644cc89192933de405881d0d0d33d636b863f0e2533be1da898699db1b942f34b238c7619145914cd789d2482227ec4fd0a3611542c545638dc6429a276c4ed0ac5335627490dd1ee613f2669d115214d334602c8436999b0f8492547fda37633823f6c7ed0ff9332e25d86a28d371a6c0bd4cc986160b12271c59109c61be2655ccab1985210e42186f68b9311142e44cc38b5e191430b47398e7245e265dc7e90a3532e608d9178996f0c141624caf8a7e1ad43864cad8c763c9a39ec73d1fcd32ae407880c995308342d34ca38c7e470a650d1150e45185688e87dd101613f43568614993f0ba43524c9da1e244ca64bca0113f70ec4494494193f60ed41d6894093f724941d889fa992b24b41d88a0299271b8c3914c9183ae0842644c3ad076a2532643c2e90ced)))) (q (q (q (ReplayFast.packedGroup 6 0x5f26fac39323b537b621781b29bcb1b3c2aa84c91b8f3d9437b40e5837206f407280969b8313a47954dbb899a364631d86868873006c21c49c1a3060fe437589c0928b13a48ee46178c2e25124d6c0b91359362e67683a29aef112c2f54ca18dc60f4450a8f75098215f405c8ca09aeb11c426489fc8fdb16bc31c86108a63162c3f685309adb12e42c14cbb997620026a9c471138d35261d283a7010633b268ac6d31aed33ee0408083074d33b619883330061335e040807f03792c5e1d383a501061af458b47d78fae2852669c3d10805330e16e829c9943078c4d64b1787a23dbc1d382e90e412a2e2be8a6189821c8250fc1211f5607ba50ac3d10e45284e36a87a8940f105c2414a058c761932501c4710d5527f62a98d6d1e2d272e2d78645230e470a4e3c4c91e09270e1018404901f04b440749c187960df442c46898d123fba4dcc5ed0bd226ce25f844a935b03140f48f6e9343133c2fd88b7916e3fba4a0c3b3075a26e2498c6d90e29229e30091f8902318047a0472f822e07ac0dc456386560f841d145338a361fa43f8411d8bf62cea011c563147a270c24285330ac6270c01189a10239185631b86a08ac7008c30a85630a96147c2d184af0e5e120c278841722b9158e4d98615090a121c00e8423005e12ec4a08633048203242128f5b19da204412a8563135a229a496c3b31395229e2378931125a356c4da88a7136f0eb454949b58aaa35d24d9c0230c2a148c4e04931948628dc51d8931144d269e1de8fe6925b2c845478b1914c60ef449649318aae229a30ac6151482270c24384170846008c4198930928f16bc59b49319386121425d84af128e265c49849479386008c4a389a1890e108c20b8832928f18544e3494593fa28124a1ca6115160ef458b49318c2a3452458c55f0aaa2ba230ac9c30046185424284bb11621c941e88487082e108c4198c969163270c2438417084618540118943106612140648487005e12ec2578997084a00b40638f5b010a11bc0ca8f6f11620ee4498892d125724ac4d04931934e0edc49849439386121c20b8423004620cc30a8c96922f0fe41d148b1922e214e1d483a50eef0b9c14e46159386008c3bb86149067153c09685108eef1214243841708461ddc38588b08eef1444285816902c6447a30ac9c300460ed424286151366429c366846f0eee153c6698633075a1bdc41883b30fde26e44db8f1713691dde23783ad128e251442989428c2b270c24280231366270c243848509763d6c1d68a8f08de2a6c36786f7106220cc4058615084a11bc5438a93122e1dda4ffc4c90b1526ce2a589b293e7157c57149d98d820e8a4ebcff10ded24be2ef892e938f0ed46e449c3804611044e189291386008c2a386c91bca1c324e1c0230d92151c3868633088208aa4e0c54709e2142c8a28417229926ce25785210b4526c606e9274887f1bb421f49a38d9218cc83e492580b2242e02a85108eef15543f88849224a026e67d8f948047026c011890b138d008e3bb8023134624924d6c603072a0c4c14049a3890a12ec25786031bd924b632286151f4e470a492c023090a1ddc2b18487084a12ec7ad8ced013611bc2998dc71426288450c8a110abe229a408c6c706561b9c3624777925a1ddc04d8023090a11bc25784bb102212bc25d899707662712408c9971426287c51086cf194224944088a1510a628424cbc63321ed24b6011809b125a265c24283b30a6626ca4cbc3ad1259252e1f583a287570cac1d5492d8136285a487c3af132d229e30a8fa71c1104661d68a3c813704643bb809b0046158c242477780460f4445387248137008c04d8119090a121c06480b7005e00b400e890b012e0a743bb480d8a9a06541d44777a14e1b3435e80c708de379c3bb870b10191dde3bb854d19a5242e01185330909229e25d8484835b06b43bbc3ad076a243a115c3b51b7506b6115890a81370464011846f090a121c06480c70976429c2b1802f005a1c9435e86cd07a21ddc0d6870b0c66026c14e880d875220340ca489f87662732406c3b313d2354c4ea41ad8046046424284bb090e00b4017801d095e214434f8da1018e052c2b180c906120a7413c827b0a4e05e46d080c7214e052c35e813902f6334c0d683a88eef1214500894b0a6718cc4eb411d87660ed448e4119804604643858633023a121425785a70192121c017829d005a031c1068201114d047608c8633023a28f41d989e4823b008c08c8487084a121425d8f5b023a33b431980c9005e0a7420b84af08de24b42998777113e20344cdc3b313c524b6319892199ae290a407c1ff037d04762378023023218cc04d870b023a203c70049178d7a17fc2f3480f9a92380a2b0c5f31bd904762378a43090a0324243802f053a0474503918313b227cc2b083b313621b546a9411d876a0edc4d341198046203c6c881191336008c08e872f122e24844088dc092431cbc19b8c88922f24b44d188111405046608c8023101f2504242480d89d216bc32286d70c2a26b44068847101e381c38a489f95fe362c5824777954e2ab455885550dae26b44238e088a67290c51b8a0b145e28ec2aa84c90c8a3c3a08cc02313361cbc6c8811d023214ca397c4af090904662378485090e12ec42884090d3e1cbc08c86171022372230bc3ad138104662f986170626) (ReplayFast.packedGroup 6 0x3e0c3504fd58dda0cb43624fab88b6119c66e4f7b864e0ca4018432d865a3dea7d3c05320593e6e05a80b70cf53e0e25a84da9ef70cbc0184f738966136a7b5cc9b0a2e3422732c6cf1cc906ae36781aa800701840014f65899216427abc55715bd3d4e09583469e8b3a7474083f31c2118462a481890a8507f6367861083e707f40f94f418376058c0de4ed9811e06ea768c4c9141d3a5e1e690909d23061c1d34e8b8c623a262a6870c9ccf023c18582c09cb313dc2414e578c763da271cc3ad142137a687a90f89bcf063c2a14373854e0dca6ecc6bb0a151cd63418734959702d405983ea93d7168c2d585732219279620a844e935b135426b91ac932b11c45524945840e216248bc2071ccd21661c3911e8fc748747cc85ff0fc60f8c86f47e3a43a19647cc85730d4a0f8c6ec473d93820cfa39cc56f2259172631c85c88db73fdc26946a98db23abc38946118db21b6c52d452f8db2157c2758fed0e250d1605b8584845b15cc39241618a9e143204dc7e301362794116809b02c227941928ed1236505860b0809b167a1ce459f8acb13ca0d140b0809b167a1ce459f8acb13ca08b41928858868b2c1c4a2822d876628f204dc34501360c9435e831b0d863b644d68e571bfe248435486cf136a1bdc2758831105e1fbc40588251e423c5c30686090c21026e39e809b068a08b476c8dff0d521b4c6f4855309d614bc49046a99cb2273a04dc6a91db21ce439e8921136a37fc04d86cf142e289c273852e81371b3c1d986f7138a273c273809a8e7b38e41a246a99db21ce40c78549074a0ee448b89210d9e1aa41d9873d139d1aa650b86a9144d245e0c78917068b3a5c4a78345132a3b646f3894f1d223a2c1d789c5128a27aa6f3cde7129d0d161168ed9026e0d147b0817f1d113a4653f8a9b128a2a1a6f3c9951db2379c4e2885913d5379e1d78a7f10b22a6a4cace97132a379c74887389d133a2c7308e889e4b3db42034f1f83fe26ba72bc3d1162e285472b8720935b063c58b89ac885b16dc2164f07831e0e9277ac4e91da7157c04d4ed1826e4582757cfeb0a393a4609b91629ccf0f2c910452f8dee026e418882f0fde3c8404d852e9bd31b4c7ae817f21d135be31b871e90871b3c42149d5859a03847d0484986f63772220cfe71ade2122116c18f074a1b242788441135a1c6c11649c1846e08f401848598d9e063c1d28f6107720d1408b86f7106220bc3ee8f2109fe21647ca49af8726447a1bbc3771e91245e7b08f5890b31544272912c8e731ce43f1c9db1bd20c9471c89168e733b6439c8b1702fe063c0c388590fc6270473389d5135e1b5487489ce9383270439c4e679cce297c7308a589ccf1b546ff90e91cb30ecc51347e387a20c9487c8e5904423d241a28375022e399c3f188390dee1b4c36a8a589ccf13fc8bc84e915b521664e288590766285a42ccca10e733b6474887391d5e21644d78f1d10621f743f78e6713aa3b4c4e74e67864a063c7b08ed1139d1ce676c8e910e720ebc7334eed875a27da733c3b314011ce61d78859064a292c36a8739150e438c3f88e671ec205fc7fd8a849ccf0c947334739864a063c7b08a85068a045c39c4e919d2229fa42cc3e10dd6216276cc16113d23b64773c3b314813b661928e3902c227a41d78a989da70c948bc8ffb022e05fc7b083449da30d1408b91789d83196490e86a1211e1a7a751c7c70e9138de2a886370e4d37360708683059e3e7a42cc37710b132861928e38928318d438644938dca37320d7d0fb092505860b081af13b637a40d78aff12820c941c58e3715c632841a0817f164206a48ac899c9bd30ecc51b491793b60ebc54748598656245c42c4b25939a0ecc51249e193c20ecc51c499d8db213ac2af8fed0e2d25060d78f8312822672591cb23164a2cba0d7cec11bd206bc7c189211d4605844da8dff072e07fc20183b90e2e211c3f78ed1076627944e789af09d60c7441285af0e5e278a768ca27147a3c5c2388a0a9bff37fc5174e69a2ea1c5a397c395114d058676081af0d8e063c2a489ad0e1a1b0c1d483a5079e39a40b046a9a2ee1cbc8b846118d521842760c9951f06379a75fcfe707e21632757c995133d2b762aa855715b93a8e36c86db14b13a7e1d68a429d2f0c944a7422d845a214a0b0c549031e05842a049ad8a92063c8968543135a35b274ac3ad152d3a461d789c49d1f3dd42608c929d1b12e42be4e8b950e0ebc4ea4e89950a0ebc4e74e8780d6415a0d7c1af162e063c65041af835e253a4cac3ad132932062a7818f23c5253e4a78c809d0b17cc73dc39924d506be1c7926b064a1b1c1c78603067e0d0431a8f61035e1c3273bc5530b1939ce21084529c6f0c941c58e369ce31b7427386ae9cdf35b42a14e698b0602dc0ff920c9ccf04ac1a24e659e4a1bda730c6d321d1397e06384da9cb30f4487c829d01920ba47294e57830e13042be4e538afa1c9271dc32522c938e61c491688d1318ec34449458aaa1b3c87187f1109225147ca817f07721b7a71bcf61067d38d68958f629c670e5488f4e318aae33d2411c803104503960728053037938a61cc86fe8e070e143814e258752455c1d24e2182de43fa592c6391649387616e83a29c3702dc2c14e198c761b6c3894b1787a22c5a70bc4b90905381e2178f629c070f446fa4e018726)) (q (ReplayFast.packedGroup 6 0x4b661d481e1074502e62c080b901953f264e08342820304047e452d788ba115467e52d588c23bda43dc313051121c68a1888910e20eb44514871a2862224438883b076621ea907c253050d3f4e266859091eb01fc0408fd290e323d42fd8870a01b005c0138309048102e605e80b9010a02048064d8585a61e8a498c3090d4122a67908930911f1af436085e690e3450c6c2888f11523614447887123c30e4c67d80bd0176021403f8083010247ac0ff911f23c2101c18283d10136422e845862890e30ed44384d858be6361473d80bb0172020c040903707d60e9a1a7c5f308be0d3a6c2c0830102361490747038dce1c0a8fbc4a323ed1e6635e8798a5a71c140b386ff25a31af48b652cf8b0615142a15037865640da65fc457197d4b360cd81eea59704043db52c984a617b4360836aa58f165c79c5143810602048a147b790521edc6374e298dca38a27a9c2391ea54b1614b80ff0586039c04a52c384720afa960c5a30e161a7a95fc56d0b4d4af60e48ffea5771acc35886c70c0a098c2f852af96e24abc62f52b98976418294cc45d08c64a6295bc45d17c54ad636382530c094ace2f886049457133c51552b1841a149a94cd29918a54abe22e8c52a55b117462752ab8a763d0a954c0db01b23072953d00b05f14a960c78d06a547265c04d52a181d24a7e25784dca53b081c2d2529b852e460a94ccc4700b2499294bc27b080d4a5616c82cb18494a4e10a929185960922947c74b11154a362188c3ca5171b24944c431184d4a1e258928381d21372940c27316c149fe2188b649c0b381451b527d8b0e137a71cc6c70d96290408d898494fb38e453e527b841a26ba93cc6b7206d49de3648430a4e7013480b52658d92405a700c1ff1c013a8631885b50c4d374e7278dd3069a3a82855c3871bb93dd60ee81d70fad3a3e1e88e8f192642ac7ba50b1872a43ba855d0ab19a514de36490b08847108c29b8488a4c30f44200525787c23602927c6371009419e00d9066a12b036480450298982425221fc1e320510cb6196843e8b9317dc2e44fbd87e60b347de524b805e009c010801b1b15487e90f9008a0fb1b2483e4f678aaa1932757c6d30aa63d9a38bc6d91d5e1c5a919c4e70db23f9c2ab8eae943f03ec0e28a1ea44f15142a68194a0ab012482a4f719ec6139c7b851e989d647a26a3c631052e0e9c1d186c10222016c31547858982489a0cfd233033e351a118c78b0f1a1e143cf8230a48f0414084853ea477153c28850cd8ca2433291ac709037148ce0d08d46a45f0b5c125522b8c420a728b5c4b108a141ee1bd8253050137ae301916a9a9719dc83d86789a8f352c0cc8d46833f067c6f55125a24a1a2a913c2ef0ced1e863c087a0a167152c8594089806a0222347c0350d1d413e3be8773209d36f622f8dbca44314a40ca441b883610d290fd00b05e9484607a84dca41b02cc06384dc940f12bc50351f3803247ca6a2c07b00f235128fac7730ef902b616880aca3e700b421a51e380f60b241508fa08017002c008c0111f49227625684a10b1502b644e80aca3bb18cc15f47138a8a15bc29f464195a2148459045598c8215643894d7f8ada35fc29e50f99d2e43e480e8400a3af016412051d18cb617a28c9cf7b006204941a0436d86f21bac191919307ae0db40a68402884b1afc29f8543084a385a8e6d1d70e2d47162da85e890a3214432a862493ab127c0ea89d4a38707e41ea83fe917b22f437951bf860a03fa8ddc47f0a7943161c390c4a36f0c4c1c98400a3670ee4200519b874e10140eb90d0a3270dd47c750a586ea42928c8c0e1093e3e828c7c30d080933de67b860ea30f0a64149809a9f83075c04080f31f8140be077806503d240ba8c0c08305ca032a8bac0fd0386060a8b4c10b00b5418e0e99062a2cb03bc8b1c5971ee545863108c86a2b3194c35051578ca6189a3e0c7dd0f814556725834d1d3945362da9100a1d71af435d818f21d644b2277c0fb09de1472884c54f221144ae3108482a253139c28d4eeb88b23baa893c39302f544968d486f4a247391488ec5171c994456319830d0d41443e880829713b144063189100a20b0de41a04791842a1e442394de78a92379a263c1e9098d31de0698c7691d7034447550ff8a8e4552871c6e7070a438a87dc07d23e51e8e02f87a2a197071c86550f7838a40023c7c78f0e8a01bc0028248861701e48e842fb86160bec06550918a8a424258bc3d1080a0c2c58b50f1888a3aca874c0ef09b9439e37190e38a4a1c02870c05708650ca60a58329068143662ba85a6a1a303cc7f250c584723d22860c65f221d42b684987210e46100c855c401212b0b8c8df509387b60f6406550918ade169a664c08f199141ce05a80b70ced3fc606280c70ced31ce6398cf91fe23462788cf111df6117c68b506d828e0dba08ac6bb0d7a0452180c3010cae1a9282bc6ed04a626e282ac0e3012d22a61d688a8a0a706dc8c48172a0731dcc3a045e18bc21b127abc16902ce0a1a581c6ed0bd922c64588f5716053526018818b1a9140de0408083075140a60f483a4a01f1aec4dc500d8b06150272fc0b31cbd24060208900932b2b7c4ca8af6a00303ec0a04ffd861a0b121a2c0b306893fde177867a9feb145c8e84ff188ae34127f6ce9d1fbf3b2c3888ece9fbb062429f4fd98d4e) (ReplayFast.packedGroup 6 0x35c0ef8d2300f2079c69e80211a520b5c03081c10ef61e043a9878f095216fc1488d34855b0084694834d05ae400c69f83bb1f76349406b8da30f120ab2239c26f1a4d0eee3b68fa9004234a41a690031a7e07046cf847301b20ab6693826f1a590a4625291511a6d00869a08021044f037406c81419dfe3492010d33903820314697826504ce09646368d3f1a4e017491893490e8e34f439980211a620b348e78d37028234840ec8d2507e61a34823933b1a560a7c6a08227245505066978265004234c41668c6d24621d1c39982671a7e4d2469e874300ba1c6c12c8d2726721dc43b28863055a350469281d70776465417a8763054234d47948d2a80434ce43b2871b038207940f082911a42465469a88630282350401088e6877707040ec81d703b63eec6908d23232a34c41dd814100f206142ae8756852307040f281e103d234848ca82911a794ce639f923126714cee167933aa463400c69f826304ba34b484a8d26a007031c2328d3308be41a469a471ba5ea349c38d93409f7707640eb8fba8e3748c4636803906920364037873f0eca4d34697826706b634fc6909003055a1c6c691534d83ca07847ddcfbb1a414d2e3248d30a693079c0f481dd1a420ab4692534784ce34a299bc54b0a2142de85b8d34a63b12ac253931c90c74cdc0ed88631a494ce69188c6ca66f48c499c80791a46075c99b8d24a67331b469882db266e34940eb81dd1a4634f425693470072349c12b933901b234b29a3c1dd1a7a12b416d805f03823e7406c9341a67a34b299bc2ad262f4bcc69f4863a46207a469e84ad03c2348c03c81c1018e31b406b8863059e4cdc98b42ada67a0ab27ddcfbb1a450ab69a08d4118da035c69881c11a5a4d141a482ad1f8d4d166368d3107e60b3406b92f51a4e487c1508d2b1e524d0e22f8d34a68331b406b8d31267a34b4340883d0f3e4bd43a1933fa012349a99ec25f1a5d4cee34082f8a67301e40e09327a64e4012431cff510c634d299bc0c718da027c16d82cf1a6234b40f281e103d234848ca8d3d04ae349c01c806f0e7e1d943b18d3520d239ce2328d3290c701e4802803b05a741a46994021844e34ac10f8d27004e008416985e31ce6218c69a42d3844e34ac10f8d27005e009c01092411a6a145c69e8d3b0982423438e81e905a6410498f80f6a667178c920533183ca052a993c039264d4cbe16682db1a5a350407a84b520354cae24d840d08ed4c5e69f82631a594bfe134845b1a7d48c61328d2e9eab34b4449c2791a5d09362328453082a34ca006c1d100be0d3444987570f3a1e34006824c9127001c004889285ef1a0c07082c705d60b9c6948d2b25fe349c76d8f5505ed3e7e126876b24610d8e0e281c71a420d8c6984e7380f6178c69a80630ba634fc06680b7016602d40578e7318da03bc07580651a723494696849d0d0a0b241508f9f262e34ea739c5e326550b4e07a8d39266203340768c6d01ea34e40788d25265e34a403d80b7016a2dd499b8d352666095441f82d31a620d741b28e72a66f03b463680f5266b117469c5333805e02dc22953318936127469b91511a694cbe03d81c505a21e2441f8d9f0692127c2508d2f1a6234f46a0932d87ee238a8d1c2c923454cae69a85d32653117c69f52cf83d21c7431092cf0b094c9e69782591a4d1ef697e8d268f771eec3de8f4d1f520504006824880cb019407680caa64b117469c85971a754c8e0e382cd0ea54c8605080a9093a126c24f84a11a6a34dc69e8d41010a454481492f91a59408616582d11a5a4084695531f896a1c742cb8582a63b4bdc69a531b883a3cba98cc06916ea40240378d270066087c01d8031200e34ca98bc1c502b6348298ac45b26274bb469f53119a42056c69d530f854234aa986d2ef23494c2e0a58d2090c74234431502f895240bc69e5309801a091a983c2cd1a614c1613b8d2ea5df117477fcc6d090b05b469d448385d212ec310867309061214017853519fe0a7217bc2a105ed108e25c84228e37075c692464986aa34ba111c39b0e1e02dc17382ab0ad20c6430386690cfa19246a0410b80f63bfa033c05916ea07040e481c7038a070c69e8d311a42348c259859700ce020408585830afa462438d853906be088c9774d95849621147dc80011b294bfe22e92fea60734ec0b88d2e90270a84409502f8946127469b8d39010a40ba980c07b00f234ac429c39f1a45084e16580611f4a1d6c7cf821304361ecc14f8d2b0c960e7c303839b10a54bfe63692fd84e234ba97dcf471a694be60ee84bd00d6174469f887125f2434c0658d3901d6119c63652f98bc634a416585bf05d21974695807b04363e9479d8d3909364bde7a38d36a033406469052f584b234ba979c2671a5d4bc6697815d1a75489625592251a81055697881551a494bc60e191891a454bbe8038030a5db09f469752eb90e219fc3408d391a5a0b844104df18b8e102c25584468b9f03843418df08b97173c2e552c3a58633e422e8ee8a587115422c8d109b0f18cc18492c2833f067c6c352e985660a22973cf1d14dd3f762a48fdca5cb178c8dc4d8580f63612971c573214d4ab69568c5ca5c312b43a9443b80a61b2421d52df80ae04e2806d00d05854b7696e85c30b8a315296ecc030b822fda932c05324c94b6e957845b08ce2d9a8e2c6512389))) (q (q (ReplayFast.packedGroup 6 0x34c41288499093a40bc06591a518da205c69242519a5a084c6988227014e35049788d21039601e40888d3500ca03e400f802500421e7428b8d3d1a76130484687310e3a48fc98f862f208203dc97686a68427088c11381131a52084c0888d3525e2348400f80250042126424e80cb1a7203bc8d28c6d1b463492111c227014e35040898d2925e234840e581111a6a019407c802d0042032417782e91a6234ac1a685dd0426061425484a30a5234f469b84890cd61612053c1131a524bc469081cb022234d403285c7095609440538d2d044e088c1a6882d1a61029e12880c9022234d40898d2925e234840e580f900420b741708d2b1a62086c1a6830b1056088c69e8d3b0f1605043b98d39014e0612128c1111a6a044c69485c725e2348407c801f004a008412880cd0282032c69c84b3095e34f43db8d3684a3044469a84ab022634a49788d21039601e402f80650eb63ea41288d2d08f2030c636830f800a3e72128d2f11a42044c6948d2f022234d425581cb00ca01e402f875b1f52171c13592491a4d088e0888d3509564bc469081cb00ca01e40898d290b8e2112089c113262d084e9788d2100f2072c07c80650f45044e0888d351a5e09942ed4111a5e2348402f806516ea19ec38d85bf0f7a084c69485e30bae350469f81111a4601e40e581130eb61ccc3d982231a624cf4696868126760ef43274223a5e2348402f87bd16ea1c6c1098d290222348c0e5806500f2044c3ad87b30eaa1dcc2eb8d3f0bc635042df80f9005a006400f802500424bac676831509f20614327864b0bc2181c7ad870f0b0a0c3a089c71b042634a4128801f004a00840668141019612c469c41118222044c18a4213a5e23484016821303a641dc69e4213805a00949788d210cf60d3469880650e3616fc3de882d0692008469782131a5a0fdc4108d3902820fac02f810b1a560e7c69180791f4a1d6c10a87b31a4e088c2254213842612fc842421380ca089c3de871b0b7e042c69592f11a4219ec1a68d311a82218c109807910a5218e6a0802d0d063cbc69c482d85c20b9c6968d2b044e042a3dec02d0932112a3bcd2f11a42007c0128021211e03d4698901b069a34a23bac39f1a551c6e016844e8cf7421425e8d3d25e2348424c81d3096234e40a080f900ca12dc69b807d0f45179699e8d288bc312f425b8d3d0a5634da2eec7750f1a086c123c34d048d11e611385c724ea1ef2239c01f004a00840668141019612d469c40118022111a18ac5dd0bca1b12051c25d1a4d019601282c7003e008405183151a8200ac032847904aa199406585d31a7e11cc69a845b1a7203bc2edc45f18d911e6032933d1a5a0b349a5447380ca11cc18a8d4088e700b49994315862a0192051c0650146350418ac2cf26810c3e69e82d198de34da051c0a3096a12fc69c8d35021f117423940a3804a0b1c00f802101960194016801900562dd467680a3021e095433a867b062a0f849838d2c821f176c2f040a3805a009400f801919da019416380f90056008408784f9022634842448d231a6e028c2df85e31a6a0e943db905d1a79028e12a8ccd0cf5019604f82c701f200b400c801f004a00ac0108d2905b20b5c16582d11a8234c46968d2b0146032c0328c6d19da0e7c6918479053a15a41878d27231619d469e871b09f2122469b9009207231ba38dcb750bb2172c346d3291a6911e669482d11a560b5c698839f01460b646a0802108f234f42aec71d259e13e42c244799a520b4469582d91a82188469b860705ae34c41cf8d23015603e4016852b18de1de43e78479081e26cc69a40a39a520b646a084bb1a6e12fc69a840f098234f400f83c71a720b4469582cb1a5a0b5c69880ab014a028c07c802d00320094676839f1a4614ac63787750ef21f3c23c86070ad2349c10a872d007211ce98a8c6c878f0b646a08021096a40821ddc71f06af1ae4312415583aa05541ab8d3086170b6428b85c71f3d0b4e25084ab094e34e469a8d37010a2082156c70f1a4a07141a480cd015e34b4010806d01ee34bc1aa8d31265e0fcc1e387ad0e86096499f429185c63f920f3cfa90c390086010930318d900860f38d39004234d406381dd88c60b4a0a0c0db01be0502010c1e71a72008422e8c6c80434c440f38d39093a008469481c103ba349406f82910a2e34f40f481e31a62348c8ca82d7069a01e43d1429183ce34e40ee8d2501be12741488d3103c2348c18580211a520b2c69681e71a721174156429183ce34e40ee8d25093a037c22e8c6d004234a416b800d0b8a4c4a0eec1e71a7212740108d29090a075c0ee81db18da348c69e8d3101b6145c41641e7852234b40f382ada60a31b2148c1e718da4bf401082f105220a040f38c6d02e234ea148c1e725da31b20f3c0211a5201840e090031a7e079c69881db03c207a46928d231a7a035c03c82ad1a6a0a446978279214234b469982cb00763e72148c4ad094a35041488d36855b079c69881e11a4601e40ed8d2501ae07a469e81e51a4246548018d3f004234a40e084a90a2e1d8c0018f4d1a5a1d14804847283cf400c69f81e71ea90a4620e83fc83cf0ab469081d91a4a035c0ef8d2300f2079c69e90031a7e070406380b307e60a440f8858709c2008469482d700c2070433e8691107a3504970879a85230ab469081d91a4a) (ReplayFast.packedGroup 6 0x50469c8465214234ca012c1c9239d007e1f981f0802f03d4148400d802a0032008cd9f1a5100360088021001a0b8c81840118016009c00b8029010a21c469b8d3f094634d42e89242801b34946368d2d001a126401080cb002234a40128065055a02742cb90df003e19e204ec4990042160a032cd3107e631b405080ab268a4bd469f8d270ba6487c78c930e804b349463680111a521264010800d0e3a160c63680210b2e437c398801f8bc6174c6de8d348023003405080a90156008440b8da3069234c447183ed0022161c86f81f10e621e042df878e80231c7424c8582801b0bb41778d291b4634c2005c02d022234d40088d230016126425484a3013a34f2005c0111a464bc4690806501f2007c0128021014e34f40c6800d0016350408a84c10196044c69c91a5206a349409e8d2c822700340538d3d0016350408a8113031a4bc4690806501f2051469281c51f7d051608892ef1a6902761098d368017044469a81851a52171c0538d3d001a044c0c692f11a42019400f802500160714692848521a64cd4636400d831a061469481111a6a4bc46908065044602741688d410b8e003469882e105ce34b469582f71db634e43c987bf23a637c469b8f311a650276064818d030a34a40538d3d022234d49788d2101f202740a082271a7234b43bc82e305ba05146a08d2b0eda171c0f342d1831a061469492f11a42019407c82ef05d234c469581d1069a409a111c18d030a34a40538d3d0022348c9788d2100ca03e429d8d3700fa088c1688d4105de34c40e8901485a3088c0088d23014e34f429d8d370a5206340c28d29022234d49788d2100ca171c006901f1a62182c1738d2a844703240c680a71a7a4bc469080f9013a05041138d391a5a1de417182dd028a350469587670f920b420c6c1851a52029c69e81111a6a008469d818d0282089c0898d391a5a03242cb877905c60b742be8d411a56171c30e8db905a106360888d3525e2348469d80a71a7a0044691801f004a088c0e281d11a4a34c42428c6d031a434c99a418d8b3202d406490411e860f640c68c908447088c69881111a6a11140c28d290022348c032810b0ee9088e0888d3525e234840c28d29069a088c6a08115088a01940c288451a51088e11181851a52044469a80650b8e21140888d35030a34a42e38637014e34f40088d23005a007c012802100f601f44768d2b1a6e12e429d848901960d143118d4c8447061469480a71a7a004469181111a6a00b401080c9044601ec03e8d2b1a6e0ba429d84891a82161431185c71a9a23b2111c1851a524bc4690805f00ca1d5c3c682231a820ba47d18d2a8447044469a80650b8e092a0c2c0a71a7a06141728d2b05da350403d806505be34b411392f11a42017c1758d3103a21d743e782d10ea61dec0648021044634941f981d10afa161c0f842d18022348c0888d350a5214ec41a8d36844706141728d2b00f6019416f8d2d044e4bc4690805f05d634c40e8875d0f9e0bb46a080c9014e34f40088d23022234d469d859904463d0c69b8529106906160c282d118da044497f8d3485a3044469a845d0309094622e8d34844712e495542138a7612020c2c0a71a7a044c0088d2325e23484032802d003e00940108d3921a612cc69280cb038a03bc6368d3b0b2e15f429d8d3700fa401401d80391a6631f46934113803e009401080cd0282032c2598d38814f029c0898d28814f029c69281851a5a044469a82231a82171c9788d2100ca34bc12880d7042509460e985170015029e1118d41030a34b40888d3525e2348407c80a705c234c41a690112086418a053c1111a6a088c6a085c725e234840e985170022348c032801f014e050469c8fc11a6e1eec4144223830a34b49788d2103a6044469a851700ca03e417184731f7e04560088d23005a0452109c27718d9072e2e3800a830b089c053d2f11a42074c0888d350a2e00446918065005a002c2e38d41014e045603d807d1a5634dc25d862103261222053d2f11a4201940e981111a6a145c07c8fbe8017436c00584468023044469a92f11a42017c03280790396044c69484791a5a094411385bf014e34f428b84a90eba1efc00840a7842634c40128479003e0b4412880a71a82044c978817f022a044469a802d00321c740c284a3093a34dc69c92250bda1a448b0830a830b029c6a082131a621c7401284791a5a088c00f8021044e0b4406592f11a42072c03c805f00ca03e43aa8773030a14a41a2421388f234b40898d2925e234841a6821288f3029c6a081131a524bc469081cb00f2044469a806501f2007c012802105c611cc16880cb01ea34e424e8d2f1fea1e8c69e8349069a4cb469842d1814e350408882d11a6909460538d41022234d412882d1896a043c69c425182fe00b400c801f004a0c2c0888d3525e23484010817f014e3504696822304a2044c694834d1a62157469e8517004a007c06582270396019403c805f08f21d743fc87550ee603e401682d10e1e15ac294852b1a6e188424442d19f361884168455d804a007c065802d003248fc676855d075111e69788d21022634a4128834d1a6234b411180a71a8205fc0888d35005a006400f80250042126425484a3019634f469b923f0c420c2e67683a884a334b411181131a52044469a92f11a42007c01280210426)) (q (ReplayFast.packedGroup 6 0x1c00080651a5a03dc16780091a82061469a400b9a5e000403280b1078e34e41658d2d260631b413c8154800f01940788d2d000e002600082cd1a620b2469582cf1a820b2c69486491e51000603280b10002002499091a480130004981800d00ca03dc0048d3700164bea004d2f11a424c0c25384a500110036008800101524bc46908065019a02d49818c6d004203d41698d391a82127c0068d3d1a5234bc9968d9f1a61004600080a925e2348403280cd260631b41a480111f6234a2008c349001634d405492f11a420194066930318da4bd4693800d1a72469407a8d2501463f1c0a091950e66408c69f801125ca3502008c065001a34e407a8d2d234a3494340883d073e34c2006c00b1a6a127c2508d3d1a82178c83f400ba5e234840329303093a12ac2548d39234a00266a0800d1a79001e9868d348003002400080071a524c0403280cd26064c9c636400780024c04003800980ca4bc469081c51a4a46940e98d3d260631b42318d3325de41e469a4007800e34b49788d2100ca033405b930318da01743ab8f9d00061e340028249088a42da003c00126024bc4690806501e234940e280f51a72033405b930318da01747ce803b00cd00069788d2100ca03349818c6d1a620744008934100ca03349818c6d00ba4bc46908d3103a200043a9873f016e001c69980091a520d34422809d0b7e11742268d3480134bc46908d3103a24c0c636805d00ca033400087530e7e001c6998009006600e4693821f00ca02c4057930318da002c018841504ba1a32004d2f11a4234c40e8930318da017403280cd00023e72003d30318da00ec02d40019a624bc469080010012001c693805b0e7e3ee412392f51a51016e03280cd260601bc636400780fa34dc6988065000e349498692fa800f4c0c63680791a4601f469b800700024bc469081d100ca033400583f3217e40240cb873f0e8a016c3d587650f0234f440c81f10aae0f12051c13f1f5e402204ec065019a4c0c636805d1a72469407a8d25219634b2033cd3320d20942032c0671a6a028c03284bd013a34f2032c0651a72019c69a930303ba31b2051c0651a724c0c63680a308c634ca051c0671a6a10540338d350896019c69a84b71a6e01f422785bf0395019608780671a6a01ac03280a31a520b2c9818c6d044e00842588113014e21c406582e91a56063408585bf08ca04420c6c11300ce34d403584b10042029c43880cb05de0632089c0671a6a079c0898d371a82019c69a84b1004201ac109818d232e34ac30580a31a52086c03282cb06e23b6a109c1131a6e01f40e580671a6a079e2df916a8397043c03280a31a520b2c9818c6d044e01740f3418d9a6212c401081d5038e34f4692907f1e76166c7cc85828227019c97d410f80ce34d40878d41094e4bda087c113021e34f2089c065014634a41658227260631b497881131a62019c69a806b0042127c25684a51a72350469b82ef1f85043e9788d210152019c69a8065044e4c0c83c8d33021e34e400692f92371043e981846318d9019e03380a925e20632033c00b0042019c1a4930b042634ec0e28d2502de34ba033c0a31a52043c69c81cb260631b403282cb04961e4c3d88213044e117c0538d4108b234cc69d87891a4e019c69281571a42074c69e84b31e76410433e870f0c9d084e0518d29021e34e40e5806505964c0c6368227001600840c6814b069236520e5c5c70b8a029c6a0418d821e34e49818c6d031a06146a0418d831a16fc03280a31a5234840878d390596089c01084ab0396005408585171a7634ac69e859709663ce42c191971f31063603280a31a520b2c9818c6d044e01740c68d410b8e12ac47681e7861e3e920c6c10f1a724c0c636818588be029a051d2f3014634e4981815518d9028e05182e51a560bb46a08065044e4c0c63692f31a7e1a0497a8d270f2e181c3058d37140e39ca051c0690042061469c8fc31a6e06340518d34831b061469c8069004212c4065802910e234fc2eb90588147061469c806900ca00840c68d3d096646040658d2b10e2029c6a0860b014612cc9818c6d264a1382051c8711a7e34ac113867d0f2e028a0c6c1851a7201949818c6d08be34fc0538d3b1a8206340e481d31a4a055c690418d859e089c9818c6d00ba435c39f825d267d027604e8d2e830b4c0c63692f302ab119c69f409d82aa074c69040659a5a02742f2806510e200842e185c51a8234d41718e8680cb4c0c636806500d64d0a032c18d1a8221c42f993030042084c0c28d290bd6079c80e80cb1a560194170807b1db634c43c6930318da11946999079263a31ec69e4185a60631b49a1930318da0b7c43880210309084e9818c6d03ce4d0c981824d18d9079e438930318da0084064845f1a6a06164108184831b21c49818c6d0042005c0c2c4671a7105161678756828334b43248d31028202041d5414186c60d24113800b0656433c3d687af0e863f1c98c83671a410456114836104a9044e69081d1203104462bf8d3281573ee439f9008814f34bc69f93471a7e02746968d2f014e3494113869100c20b2c13e827318da349c01c821520121cfc3a38fe31f721ccc12480ab0b7e34c439891a31a7a34ac01286731a6d02ae82383b7217d029e69d80f30d2212d482240a1882a0ff204ec8931a7d0196636934318da) (ReplayFast.packedGroup 6 0x32ea299c99515fa2a9445889c6865b154c1968d75157d0cb627586d9055a146c53d87eb109a23941958a5285a73d1c22584bd061610f41968b2915d20a2e14582d3155e1b64156432d887a0cb45958ae50abe1b3c27588ca865b0cb454183ad064a2892196caad0da613ec21e82ad0abe1902156c4eb0a6647a2088c553099204420eec13108963d1c25e852103ba0c2c57f41dd9e8e112c25e830b00d6148c79789b3017a049c196844f161a07743d582ad018e032418587ab0a4215822cad1d5106602622b0c32b066616544cb809b032a20641dc85611b7d16567c3882f10723c8440189ff153e293c4d38a76855b0c2c0648b1115be1b641568aab0992497c782860b1cea0a74195899712850ab678784c9155507767a3844b097a0c2c05b89b31e5e16540ee8b111626133c31d8f0e83bb3d1c22584bd061626cc79781dd055920a62fd84cf11790ab618582ad1e1e20a431d8b0890531ea4587459586161b0436184fb0c4a18c4316870b055a14446da839b074247547708df91afa07342ca432d9e8e112c25e830b0a420cb4098c44b097a113c4d9921a824f049c0988030865b2bfc56d85571619051e0a3832c903333ec7b7475d83861d72122c0f304890b462a782d0902f180c498424785ae091a406c6d91bc5201622d92d68ff315146bf47cf8c5e21423c6c6bf0f191e2e3c58f988f7f128c93147bd89164caa30ec54b0c391c9e3598726828703d40a1400b81ea002a3c2c38d1ea51c7638e87848f770c348ee47b7897645823dac19922e91ece317915686fb0df48e147b18c663ff2185c547223506a60d4830a8f5718bc866479d80ee35123cbc0e921a91e4e2a691128f2312846e6478f8a42453a3c6c4f7201d1e2e92c8ec08f1315144064779895631fa0c8c57903211dd625885048edf189431584bf10d91db697482868b2b48e42c98594828b14ec0a2475d81a24b322e7c7690f1a4c2485e408985460222061c0c30b9e3592061c21501860b6422e8ce108b63b34069827b1d01173e10a80c308aa3aa4029878d0f3e0b6422e875d19c23a0407185ce8ed7014c3b2c41708691d7622e845b19c209ec7664419809a11ac21a8431083244223a3c1e1232d1c460ea871123e104fe961813f1dc91cce9388eb08e4f1ae436082f68e37008c45544e387ea138a346c55724bd19ee31985368a731b0c35d8a150a723d722b9d1150ae6088a327c6591009192e2bb90a689df139c36986f713ae20c441788390fba1f9440191791ec61474277858b008a071408f80df0ec24142324c997231e130c3b746238732439a30ec51f0a19179691490870a1917862a6917d225d177629091088bb70e4c87745b98a9a4a722cdc6e51eed091625a805a827f04fc77b423180ee01740678e5c828712d485c400f819e00d4037873f0eca1ed403b805d03a612a43b185171f3a003c0a18245088d034e10a82a701a600fc11845998392071c6df40cb819615dc33485990e160eea2ccc5410a7a1aec35f8727073e18b22b9c4b51bba447c079805a8ad718ac312855d85d219e2282c5a11f9513d613f821b85d60952056c21b015913ce1c584b7867e1af4380449f8c7e08fa242c3d1078a285223cc20908e5019603285e888e70c4420343d983d21c741ec81bb0982063c2c2441b838a07ba1ecc5490a9a19c21e3c6e90ae619b438f43c5880610048148720808300d401f804119690eae210844a871f015c84043798dd21c8a1bbc4af09010dc6252919c86cf06ec02781b8837b015402881bc86c701f48fb436180ba0b2c7ce4345871a152c099850d0d8613cc27a8fc886870e3c8b3430f820a0652185c10503ae065217bc421089d0b4e2918b3085a32cfc16882d3156e11c42a38505076a28d41d88a8d05cb0e1c78642d3956e151c17282d316190b962a58b2085bf2a441d68a3885a713244fe8af285a326444ac854b12fa13242a3897508e227f44b742ad899e1324554429194562892145c8b1166109462dc82510bf22cd2128c5b9168109360c7925b239206ea125c5711fb909263188297058508fe2668686835f2c346b58b06826b04d40d742298ca61c82113c6512299088e319830d0d4d087e32b908884270c8c1bc812f0685079e02a804b02f1077636786d315c1072e11c8376835f08fc89f4069810a01a41768d92831b021425c91bc830b154c57d415596022b7458a414583c63a320a0c30d080104fe96184631a0904de7318de104c61002089c63309b9044623881af23d1043e317841b0c49042e25e809c816303d479c40a78656029a051c0b10d7a028c7c380f10d761af437480a715fd03c62758ed281631af4078810b144a442c0588239139902c609b8341070e02c2085c6bb0d7a1ba40538ad901e2028c36686b10dee20c4417880b02160ee41d1889f0516153c14b8cff15ca2b9c31d8f2d1541042e078854f01463c8436687150c6e1ac41d989cd229a33fc572915b15cd03c637486bd0d76029c57180a30d7a3e1c5638ef515fd02c61d78a82815f0ee473240a9812e06da053d12d1bce10fc6b640a38dd22c8204ec1e90b05019e31882970c55019636086b906d5016e17791c0806703740a2402183423ef2008c0fb069a1e42006c34d104e1dac917400b85c61a5418c400981be428a003c21d0cf212ec3154001801634a499e930318da))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8b20f3c3d115162852065c9df07a233ec19283750b2a1b7c1c48f59231249846698f0d0556079c11082dd03f2082409281a900620a7423f80ca955f0c445a649eb8b7227ac2ba8aae890715bc24149eb8a9a27aa3f1d21d0aea1f8a04cc0e7013125b604d81ac802b00544b647cd802a1f3263ec015215913e600a84f8890b00542424863802a218a0fec01503f9049e00a8126828f00540a3476f802a1dba065c015019531ee00a8e8e848b00541224747802a1d1a2f0c0150bc115ce00a85729437005450d4345802a0d120c6c015031931be00a9222885b0054216421f802a087a636c0151f85005e00a801680b7005402d4b75802a3f5205cc01501712d3600a902a965700546c542fb802a0bea594c01521252c9600a90d0962b005487c4b13802a464a588c01521812c3e00a919a95fb00546a441f3802a07ca57dc0151d2d1f8e00a87e295ef00547bd49ad802a26b2574c0151e49270600a89c095cb00546764ae1802a465a56fc01523591e3e00a878e95b700548864793802a1e4a56cc01521a52afe00a908c957700548474ab9802a40d2557c01520612aae00a8f6c806300540184aa9802a3c6a552c6330f15201e4058806954309bc3514a9f831e3332548c325071a459a546ca57220127ae00a89ea950715bc3898e590a811ece329903d0e3e1aec35c853f073e1eca53dd119114929de329856f114a187c81e86bb0f660e7c3894a758d960c8c1d548178c66205a39dc0e703750eee00a862f0ca61a7c3eb873b0776189484786b904510dd600a86eb06e9276614b89d900cd297600a84f9237600c230fc5450ade1afc35c853d0c3e229252bc0152099294e00a856f23da218c45246638cc64532452c56f0e3d04d609a88a48e7b005439e4a4f84221a6a51cc08f0fe51f5e31791588907285435886bb07a20de4392885b0fae1514241853c9047208c11f4a358ade1692091c18b0245229600a88a5225a0a5427c4a2b8cc6486a2e4c5af0b9128961c4820d080527f60ff840693e7217411f85511add27868bd840293bf0e24786816319a5275e6538ce30b12337a4e9d1530135273631886268b2b0c942ca49c78a8e45024d5c5290901265e11c913e932b08e4885499182563c324bed1551ba125ee1928f0692eb130c892496f84063b624b6c6c309f20a6c1d449598c6244c489a49578456377c4cf448587a233ec24249378da61b544d583b7126d11e61c984788b6316c46898eeb1df1255612e92b2900b0e247bc45b18b622014684494382660e2490049038a9e144a0c0c5930301047608e8b3c91cb285c2178a0a9197149c76648bd894212b42538f049163115c96a48ab9de23bf422a8f0a90db03ec436489f96762c245668dc115650a2e369828a8d572c7c5a28b41167a1aac58544f989f213dc01848999d9e1a0c74045858e421612449c38907fd21b60e88d8490c71c8c2d282450b450e161c286e723fd214e03384bb22010b4e88082d300cd03de039820b01ed214626b86a2906b18141444833963a2bbc2ab8b42905b0ed451f479f869a411c16685cf0f3d1e561f9879490571ed481c83a090533dac68e48259e32189a40cc59709b11fce14b903e8fcf1e242d344c5897644aa123c1d1069a131412347cd81062262320c0d900ba0b3c2558f9c8c1b29942228a568c1327cc590459587a20e8a2b0cf1d1e463552299c023061510460e481d31b85048e09181b687af15bc90d43c5876a24521d0c03701ae01ba061cecf1c5e3b0c75980c31c950dd63f983d706ea0f12198c6bd0d8217a2196c6eb0ade1c8a18dc4b509c10b4e25d8480827300b400e8138855b016480b41fd846a08ec01841dd81ba0bd43d081f0833b2a5c1d68a3e821b043499841318e161892035c33100d50446275855f0a3501ae7a3844b016e02f422789b30a46148436086c3087a01ac09381dd0262044431287ab0c6218b43858595074214447a08325065610a40ce81fd13be0edc4bd41fd855a13ac0fe85530a361fa440085df0b1613244ab42ad93a60edc4b6419d833a2c94145882915dd0a2e36a86cf14b9067636984eb033a0a2c41787e50a36157c4f0428ba20e2c720cec4eb0da6154c414851b0fce1fa43f788011ff639dc4ff819d12a904460ee85210a4601ac22580bd024e04c4169811108221b4c14584bd019226cc797831b087a14cc2a9832d0f520ab414e8997156514ce0ee85210a4601ac22580bd024e04c4088841105160c6c27d843d0c8213ac369855f0a361f9c3f587ef104a213432686091e2910461458ae3089612f47978f4710550a2e576844f0b7e0c6c21e8b1b09d61b4c2a9851b0fce1fac3f487ef104a20e442688011e2e1044379858b051627fc55d428b9f2a203416d867f09921f32088c44f0b7e112c24c843d0222241457b890316522d3427585530db2146c3f387eb0fd21fbc42688011ff63f9c40691470b160b6c0e680df099e47ba088cf47089612f41858f2f087a14cc1458f471e5e112c25e85330ac21b0c36c82d10a2210a40888abe8ac3154c21e82ad156914ce185853315d107f60fe86e114e90cb627585530a361f9c3f788251e2e18243068e7885a73d1c22584bd06163cbc21e82d3065a20642b0882b95e62a8c2aa8d52903310f457685618da613ac2a988ca865b14cc2758553065a2ae45a689ff0db2) (ReplayFast.packedGroup 6 0xe4c2f98281048646cc1a84127814617ec4f3809b0ae5028e09a86c90752028c2a58cfe81470ea405182390a65028e16883a9154a04d4032828b0dee20bc41c8f21100614cc11784350b02045c05186371ab6193427e8e650c9a0df41de8560814708d4438823b15520c2436480650be602bc35284c30a22428444785eb024e401c12c825b005a397c0a5817303d627ec2c880a28b031bdc41887a5075a0cec525443580ca27dc5008a43146e269c5134127861217cc057823510e208ec5548127086a1442299c3a9061218cc2f982c50a661a9a2b0c9b514c514ce0748fd8869f0d3c63a8cf308c2340a1fbcfab19be117c75842d1875216542f98223222a196c1868135134618cc55286c910e214cc67f8fd91cbe3f2c07480ef0b02463c11a823b05820e6c55485d905a20fdc7888b21161a154c57942d187ee0b42299d1150cb6088c3d880e909b50ea609a83a90b56026c1d4c65d0752201409a43a9826a255c2d583a889fb154429943a98136255a18ac0c5079e37a209ac0650bf604d45778acd14d63c7441887dd1c0e2aca09ac1350dd21bc443885f30f16196490e8aa50e0e16dc21883f90fc6149c04d8957064a0ea4469831518e6099412d8f48826b019443885610bf62d0c5778acd14d6185427e8a97077a0eb44218a3f0abe2c241d88135130513f618284fd0f1e2c7230ac5610bf6279c8d785610bf6279c69685fb13ce17ec6508573876e260a2b0cae90c6601942f985730c2a2954568856114fd1856032861515e629bc78e88310fba381c55b49319c0e29e230acae90ae624c4548863300ca0a2c2f983090dee20c43ee8a591c0e185453c4a59950a0eb4513493180ca296464588310fba381c52845618ac218dc4984ae995d234bc698ce3b0cb92ba66978389064a3d245748f609a5f253c78f895695d321c41c48325067e3c3402a8125085a42ac42c873d15d206a427b844908f6109a552c8710be62a92696c3b3147d34ae1d889829a5310bc5594d27875a285a2b9c8710be615ca30ac6150ac134967768a4a95d30e241e78afb04122ba2691c16302d2100a64fc05100aa06fa330c1f3037d0d56144835505050f9e1f38661246d2d36191813322090c6e839831a96070a7416e8c9e93f7397c7c943f787720fdc30a8e648b2b499c43885f30283445411182450281084605b80c704210fa637583e90b2916ae2a586c9025a080429089030b5633fc7d381be91bf0eb4505465d91be197248cc5f91525237e1d883af12311c5e1d689fa8397155c273871722e239a408b813b24d101962fc806511be26dc51d81cb2361237e46f884987962122304c5f9167107d63048afe831307d42a48189241525260598e1a8f1b1b2427886c48b0714f438486c48ae30f741ef8c8486fb2a3c7b38a8686d71c1c353432f8b06078c2a14213990a489c88841498d9e15546e340af8e161a82032c8df12920cbc03285f3015e0e0412986ed066217ac1be836f09aa12f434f870b2582055c2d340af91be25241b58213148602bc0a4436b91be0cbc1d68a8512922a6c19a806504a617cc1c0836b150e15143c685710bd60df47a384bd0a7915c632d8149070217cc3768253238a21c42a2878d07a615c45818abe87a7008c29e437d84a61bb419885e90bd61acc1d5432f86f617cc189920f20f6012c12986ed10e20cbc0a4837d00e610b41e991d11909252612986ed0be6196490e85b78bd217ac2db907680cb252412983810426290c5138a370be60192057c637015d26ee237830a92930eb454d88df02920ee45478a850aae3f9c426880313fe29e232ec949076e26ea27ecf8709fa20e20a4c38104a61bb443885f3204a4b241b48331097e052432e8c851607286c039920e84270e0412986ed065e21c42f982128a3707a464242138d960c8c109842d16990dae27586ed06d6157c360851a89df155c277451b8d9e1bb458185e9087a18dc28d8feb0c992a065408a1c9a43082c02d4d138de20942529c54514a533b61e5840299a70ed4521436b8abe13ac1b5836f077204ec38b4cb59b5e252264bc3ad192d0cbe197906c98ff355c50b48df996a237c63f4cb58de232d41284cbb82fe063c7308b08996b17ec51f8c910bf63a52032c6ed08822a2c31b83b900c932461e5837b1b0131fe2fd898318fe072c1db89e698ff17ec4164c6f876e278a5a6cb030842415a109c23d04252aae2fd8b1c9517155c0d549fd94760ed44bf482d905a260a239c977076a28da107c20f08e5226644c8ec292f70e4c4fe478f87263622332c631052e453473386648ccf0e4c3c746658cca199c57d8e91190904d60c7832512f604d40f48e24942b194489c45e1a54243222dcc20723d617842dc44278862109a4f5c6650cce32122b9c3930ae5274e33d86c90a9e274a1a2c5210689121637183950909176e1e885da93bf03fc51e49c3955214324cac70b0589218e290821085f7061c17d4203840607d47a187cd031e0e9a36fc6df10c612342458d5c90c73a942488d608dbf358c75d848f1d4d16562ba872286eb0c944ca42ab8dc6218c491422d98de2b6c64280e92191079e116831307a233ec20289c303ce07d48758b110e41079e1e88cfb080a270c0fa8b1103ce394c39286b909661f3c951422d87a233ec103854d225e101418b830313d638840c38aab1622)) (q (ReplayFast.packedGroup 6 0x2c61c480b1019604bc29382b7166218ec767831b1e263b0a15bc12f0a4e0ada097c527169e2cb457c85571d96252479c8ec309922af2058c38901623cf42cd821d025e2c8c767412f871202c479e859b043a04bc15bc4cf09b23b0a097c38909e63ddc35e83410cce04bc382838908f208e4137825d0126072e7678ce11d02392c6b282d901b24a9c84c40b18712032c0e580b123f217cc4c18977099e261c31d868710363c844068966816314d4065821d03960e247c083251e920f3c092816302ce05442038569056a0e7c0ca826f01620adc70a8ce71baa35a40e280351ffd0ade31c8fcc83971cbc0e5415595ce2cbc2af8154830b2b740c281548397032c10e81cb16460adc21645359a463e02216c3890dfe1af47ac834102c6059c0a884071c2a339c6ea82b501ae07146b4868f03e10ade1c48f811e92058c40f41cb87123e041928f49024a058c0b38d23080e0ee41e78569056a0e7c0ca826f0dfe1b3405882b70bee2bac56481cb16710ade70981a51acd02c6203821d016214d483282b70c6902c62f780b110662332058d07f01620fda1a2cedf08aa336a1a1ca3d068a0d0c4c78a9108590d0e4028389068649ac38286ff0a4a1af41a081171a460ee4296838906861c1437f86bd0682058c20382f11a460ee408b852523f213a627485f716650d0e2d583428ccf057c8ef465999c21164759434387123ddc35e8341025e13cc23c834304de097413a823701263a047f98e4b19c2359480987771cd916ae7c083890a4a17cc08b81631a46101c1dc82f1167613a62748b1a8a5b2c9c57a8ad522e22d2a274c4cf0d16207440d87dd1e422bb48bc8fe701962b5a272c98f085b0edc4f8437f9d8e337c2328ea6868b2a7419283430cb10cb61f0832c839f1bac4524181a31a10b45ba4119830204645344181839e0d1427281190146292c52883b10df224e4418820102561f743f7925b03010d1627281cf023224441a2837e89cb139408c8a4b076224e2272c09b0f0a073a0c0c33514aa060452f41cf9a4a04660e784e50cb238ec08c41cf9522073a212c5451469073e27281cf19110b062a4818f0849073e3c28119839e139408c423f899a08fc7e9885d0d16227416781c91f65073e2728a94836718cc041807f201a0b020c0c4e923ce06cc6e084710a5a011407e81cf0302047a272c9130b56240c27280a30f4e1b5437a88310fba0ebc1d886671c0e24522d5ce3b0b55244e54885aa92073df42d5467b9422111450c45ab920616ac36a80a30dea20c43ee8a27142e381c50545ab929e16ac2728c970bbb04b42ee45ab8b5613940518903146e28fc36a867a92070eb4272467b899e138c89245ab9b6616ac33d896c89cb139405186d51225139648184e50cba24460998996920713946d9466d83463f4a1a2d1d906891776100854d037e02442ee8521242e240a272c6d501461bd441887ef0cda24442a682010bba04b490384e5037205fc5438f2b14f119b605186d50cda244e379883112231f7453f8931150919b654786d501461bcc41c88030a9e04b4542809b0cf62a5c26787a90b223abc2a881eb150e06fc4e3876b06150dfe1bf866c921b18ec3448cad140a275434348d3899e2ab2447cdab14151f8e1d689f48f4f0ec41d7891286ff0ec41d7890c82231b640884089819e0222117c6bd045d0d7e2a4913c821b0d7c08640d38596034a09bc37f026d0046030801086c733ec587424d8a9209321b0c06306c5073606c83608203073408047a5a2862c523c5c0dd264500260e480088e7b119c94c47118c624b12353ccfb1655172636e85c88ae73ab475b84551d8d0df63538c910d4e32843538805070e028c8628f0d126e045c37988310fba15cc1be9179076e273a353ca911a6119b649983b71351199e1d783b11221196632c89bf076e253232cc3af07622472326c2f112e9185696c894a8bb33bcc78084591a3916de76e8cf108b23b5a117c6c3045e1c4a2cac66d18f913e627c847b15b214f21c7c6cb21020e3c11e913e8b030f941f18ade82f70e3457b817a824707fc0914573938a0edc4ae4189816606222b0c1ff20a611e404b417b962600ac39e410382f6040c99841e5871a0834512869b03ca449a299c23d239514463748a5289fb08340be4435876a25aa1d4c3050f1d0df64ae917912cd0dd61da893c86a318ec59c410382fa040c0bd41f5936a07d219dc52b1055008e011854085a30c4c144828705660bac20041e783d2100a09ac4ad0e21028e0518d13014617e409a833b13c6079c1a8894505a10d4605181350676026c0f3433b80ca17cc6c3823906123c641c6828085a30ebc48c41e78bf2028c637897e826b028c2fd85f9166a17e416880a303ce04d451d8633014621c42f983090d421a9c26b84d5075a24647f48b291fed079e16885f901460cec51d85f9014617cc18489b70c6644540f38f9b1fb10cee051813485a317e40518a3b0bf2028c4cd4235885e2ac209ac5f913f9049e50291330aa226ea051c2d1026a049c05185fb046a21c4333422f8ade08ba168c0a3026a1b24093854b128108be1ce8722824f028c2fd81351556049c1178235952e0eb451f83751a5508be05181350bf60c140328a6b0daa250c51f86f7063a20c441787a50f4e08d4117833b022e0ed457789830a9e07fc65d81b8846b) (ReplayFast.packedGroup 6 0x1f9a240c3770d3d11f631386290b76120223dc5791fb911e6388804f049110b610f8626871b113c6394347871a0d1a213c0c904a91086258921087ef03d48578e1d06310e3e8dc916b0d3d0d662db835919d2117c76a435988ca115c675423586460d642fc8234871707642f2434793220d1a1c4c18f0a9213dc23f8542870f03246bc437d8ba218121b2d05502da06fa1acc5f915910d4623687c50de50d1e54880930cb90cfe19f88aa8687149c639433f91623ba422d8ee4867b10c41a7433188a202dc0638a4e865313640584125824a0a22191cacf085e2ad217ccaa10d3d0b963018704816703140598318856b136419242399ff22c3211bc9470c1d072e2bd81ca841f18e41a841e59cde14fa0e5c1551d9506a6267858e830b34a4566417b958e10bc556414d8512175c13f41419b9e3a6c1a68e48826342ec26c412ba47a15aa049c2e50256024a097c1e5025e11842318d18825f34442328f0a8127201404941258ba609fa08ec4d9064d04360a0926681970c8c65e4093870e3d240658092815f02bc2e185c51d7102be72285c11ca1024e1c38f49015e024c317831324f611e47ec885903f211e493d83130c5e14cc1c386030a4e083c0929143043e295c6eb87cf1f95024e11b8533070e02bc049810d1b120a1c08e8527025e0df48a1820903f205ec20085bb05d6086c64289eb089211f42f386bb084d04be1c38237023a483c098411d9cc61cbc27f410d812614cc08e810d025e08340fc914302f6136418884ed0b36279412885ee8263094433b412f870e04342018ced0205043608e82ff04ae0c4404982370a6602bc29392b1144a0434218812502a2450c0bd8a5707da04bc128814d069e3d1c83f91b90262169a0a6c2b509ba45ac40c859d241a12d423e85d914ba0c3c0d48185029a342464d8d0f1a3e32942e392ca830b11647138df720ea35ea097c12f069e112457d412f89ba483441084b50bd50476097809309b20e1c397837f13ca0612049c2370a660e1c1378d890126181429381cb080e07e410785690239072e1c3826f1b121362049c38704de097411c853309ea1cbc23c82f90862024c1f685b1237222640e542f984de0fdc17c43279d664a1467043239c8a11747244007800e189a112c3151e6e001c2dd8224862b189c314808514ad0be61c58406847b17fc27941e59de23ba42338cf8823b10c409f40b188620c92057c0b1071202bc08e80cb8712199c78640af81960e2405880af10f506a670f8df31ae641d467e40af8162032c0f281250712015419e91b710b20c4c11b8163050e02bc27f836506460e3c63940afa36e0e24189828705d621640fc823708f20cf48b38055024a450c4e08c851ec2112432d81a90ff602bc27c41e587120d0435e8359021a07e41068527041d04361c4810d0805050641d8140829b331c65f8cc081970e2405880cb04ea04761a3815f223d032e1c480b124f6216418985ff0c06149c0fc820f0196429419f832709e5032e0588859029a0cf4092853308f208e404991b71ebe097411b860324f6149c0fc85ff06260e2433e83ed0d9608f404081a91382032c1e587a508f61bbc1c7842103ca04fc08e86910966336464c8d051a1a346c6678d1703a61de211ec33d04723d82107cf8f0651047686382cb023a00d421641e5847a3312007c00f1d95047606c82f9201601ba058c11d01620e240f2820f1b1209ec1d4865909c9083e08e81e5071202c429383430a6601cc1078f59068e450c0af817b0806101c17082610cb20cc47668b490bee2d1a107c0b1023a07941a182390c6a13920f2c389096e4b4a08ec3871e9204741c38a25041a0434092820f07523d7c67681e5067a1b2c18a8f610f121e941ea92bf061d047605884e90a4e0d0c08e867689d30d0c1c380b11cf61c1437f91f91cc61af419f916d046e045c69184ff07720bc4274852c86870fb419a80b106850ca61948178868716ac1a145698d960cf409285688cef0e1c76645ef9de23464639846322d63c2a11ece5508b2396a058c0b1047a17bc32cc3891e9218d61c480a30de209b46c488ca8bdf08f41c485ef068e057c94b45ef84ea08f22d8ceb31d861154754437d871236244498527020508f61c4823d1e910db60818402847b0e2405880a30de216ac11e820d119508f605885ab0712028c7668239046e08f405883890de2149c512810d1ebe0cf421883890de2149c512810d024a362417f820f06fa16ac365836d07a21bbc210834f07ab18d485d436d87121bc42938a25014616ac1b683d5043a0dfc63685ee8b571bc41be860481630fb405843318d7a0cc43cc8595089219da2cdc2ff04ae321422485eb028613b22b4c5d50843108411283aa86470c8c3658a7508420892086c341021a05ca29ac037006a000227fc2870436100227ac12f09b107c606b81f0869f0d3c2d844f389ea100225bc27509e6059c1a3442d807635c21fbc1631f010dfe1bf83f708ce118466d43f799ca118c756434595e22c2c2af8b44830b0fdc0c243258e660d1492a8cde81a708540699290830b3394763845d1d6d05560c28154863741fc8dc892285b3196475442b78a8a2a0a058c0b101960adc0978a2507122b3c1dc8f0d022e0b6427f8af1168a1f6c31d88a885b3139c57842b7968204be1c48d8921c6149425b826d03c9))) (q (q (ReplayFast.packedGroup 6 0xd403b80f31bfa03341c6878b0ea639040e28dc5011a123c7239169032e02241ec408d811a0a8c1ecc39f1c790e3625584a71c8a48b4723437f9c96428472284ab01ea38fc16780ef197a03a46a8803500ee033480280f31bfa07240e381c3038a39347208def1b8a165c8c483e112910dde5d2870c86e3063c4ac4363868e285a1afcae10f9a16121abc3d1061a088c88a84b515f63fdc07487f2869f195c1b142ed81ae3ed2003c21d05da3c640034343876a2612188c5571fc2203217fc17706d21e5a174c74f076623aa0f3c40d091e0dc4751808a829f140c21b40a986260bfc188839303fe0ba41a1834f00e209ec13081e706ee02a4260835706be16546a58aaf225e1aec308857a81530c4c188839305d20d3c13d81e7060a02a419f90550af210c2054c34f06260c441c982e900e209ec0f38305068602a40ff83650e161534201809b073e18a2054c1ff029e0dfc0b380a886ff07fc0bb8369067d0dde0ff802911ea47f42198167067d0d3e0f38df507960e4c189831103fe0ba41928df503d20c141a7817306d304b421842e985d244bc79c42e9957647ac17441e7a3c2079a1afc4c707b10d5e39891da83cf07fc1c984bd03cd0d3e0a59087003215821a1c1ff0726021425c81e783ce2aba180c5290af5053e0a785b685f309ac04d42e9817a137a135c37b0796100c0ff837b079610041bd83cb05d2095c1378369080609ac0ab80651d990ba607f826b868e4a6c09b826a85670f744d2429981463c9a135c3df125d08e6275855f215108861dc90b0843f37ac3018e3302da0b420fbc0a30d1107d629a806e83e7171c255924c837b018c03e84a30ead060681b818080ab08e40fa8af2809708840de854d0d82007402c804b00aa014464f835f040a07dc0f983f921ea2c0c06482e90b4235dc1c641f3810618bc8a98299043e440a0dec09b068e07cc11086c123ae1a3c464801d00960d7c0de854f05321eac293838c837b088404d834711921a3c1af86c1009600740f991d7230e020c64f81bd03ae0acc135865124820d3a135c2210d82012c1a386a504d6475c1bf42b3868e475c31783771f962c9431284b10d7e196c1a142998c5e188424041f38d820154028879903e60e0c360805100aa012c00e809b05320d7c1bb87ab056618bc3018f1f07320a1c7c4800b06ad07ce1c186030d82014402a804b0442020c581862f20960c0417c826b0caa07ca360c221068e090217dc3d105f611e2033d1350d82019a3d2c39322dd1e6610090c88f1317448dc423983ea08e23c2c8c11b491de605a90968eef12b42558eb48e6b1b9c380473384f609d416246aba0fe46e438f4679896a19e20f2c54903c915561da85548be320842f8451f8a3e1aaa2aac55512c903de1f380f68e2f41fc8a8844f083e14f2388c03b1ffd1c0e2ab858b22e633d232dc24123ae242a2efc4c9156510b64c3842d148516ee31f8b3e885b046c56843df8bbe37221eec9c90236247a0fec32b061218cc3f990fd226a0a5c04783df03fa10b2124c32b21fa1a9c89a83dd03fa196c1838a3883fb16ec0c58a5703fa0244124413786560f2c09b44879182121a377c4c91c691a9e19583e121f91a7e29187028d1f015412041818656060214ac29524951a3601f80d1210519b607080d919bd0bee17d87f2862f0c5c627423f9072200c41b873710621f4c879823e802b063c2a4912d06ce0052333cafd05361a9a32cc3b51269189e1da893e8ad311bc90440ff868e1c5c1a38cb501fe0c0e1a385db12ad07662f98303014503fe07f80a3068e199a07fc3470c4e0d1c447834712ae0c1414f80ff0cda0fb47f78837105e1cdc790856903b2221c51f8885121a277a0ecc3b503b219622b4cfef105e3c841a389570cda03fc4d1823d0c660c141a3814908e508f651783b512e1043631785ff142903fe1a3839301fe17cc0518957060a18c466540ff821a0d1c336823d076a255c4a88987060a03fc7f791a90cb108f6086866d068e28dc5218a3f141624a450b8fef11ca15a2086c393068e0c4c4ab91b70f761ec408683cb052a11ac11e467793320edc493466d87520d1c4ab4667a37e255a330c3b513250eee1a683ba8ac30e4c2b042138102084a101c4c10405165637485948b9f335c330413585b604d2008c04300210f6e36c868c87770b5c2e740a7953e029a18bc45918850c0e1dd87d70ca618bc18183170d3e31b41ed8721207a1af455c8f5c88f30a5c6a3885a85a718c407f8249199201fc04882fb15f6214c3608a57031644d20ecc2970e22076423c8019003a271c16986c11b0644d231ac6c90c690bee14b89d9074e443c25d82fa8cb718c414b910125b227ac00341499ece372c0a4465992ee260c6dd89808c6b18c48af462799a6261a307c2cf0e6917be87291468bcb0d3c0b885728b6f41540db45b19ea21f322d5c34712d9166e38f90c32425163e1bd83cb21dd15e62a7880e86cb059c1b2456b88ba33822b4c839100620c43ee866d0a0114fe13d878e83bb0b341f981dc83b31c44029824882fb05f40bc81d9029514ce0478d4e8a5b2bc45858b3d23d22ad228fcab5161611c459e44ff8cd619a464244f98ffe20744f944f590463f4a276c51f242907ce0f9905289d3132c46944e584b60da207bc6eb07d24b8c50d8c8509ae03da25bc3a3135a) (ReplayFast.packedGroup 6 0x424045c28f0852392406a80351b1e01340b68dfd02b6371419c8e45093a047c7238417011600f41a98a1e8117021472480d50b0e162472684b9028a37bc264805f006a363c01e80090116210408082c70a36390208fc49d00be035401e8077091a103c04586970e9a1d243b087690e5a1f1c08f90f7063e11dc28a85190b661aba19cc28f02da37f40ad8dc5038a392401a8d8f20f239347a385891c8e123405f428f9c9200d46c7803d1c86118c4808cbd0e9a1d842308e4b1c9e0a3c13a811f067238aa147c0351b1e03ec147406b882a149c281806b0d890da60048f4701961a7494f430f997a38ac1b98e3e85d312bc0ba85051bf90aa665e8e4308c6392472584af0a0907c66e281c3038a00d46c781eb03e2390c24780bf0b0e07720f8cdc5006a42840bb8e4522ca44720eec00920de3dcc89141c3806a363c07d81a1007a43dc3b38f4d0ebe0ba408f41b9a1ee37120bace45095e00245f88175037232f48b284dd09b639340ee8d510092025c179846a837300d46c7806d01ae060c3a287810372065c0d08d510f2e48120dcc4af0012136c0cdc5870b2e07bc0e48e4c830700d41d08d8e82eb07ac01a8d8f1bde03f40cc81c3033605d43be8773030607c4902417583d6066c65e80d7006a363c6f781c3033212bc004817503dd066e6f784af006a002426d859d0336354402481b9012907c62948f3083cf03ec28b86990ec507762c381dd1bfa168472541dd80ee12a403180351b1e00240e480d103423ed40f782c70efe31b43b481df1b8a145c800419b806a363c2c38e4b0b4237f4827875c829f00240418abf1c9a00d46c78245096a37f43a380dd039237bc0cc852b03de47d43da40f39b8a03ec3b140ed806a363c004802103ba354414f91d481d7145c059c28f1c9502362188e491c86392c04680e30382390c2c38e49006a363c7a38e4700fa126c245816d1bfa056c06f80bf1b8a354402f846b032e153420d8fb521b21df43c187c90fb21ef426986070c7a19f47f88e50811b392c7218e49011a118c0b68cbc811b392c7218e491bfa038c7a3828f1c863924723848b093601f406f8587006a363c004805f038a02fc6a8807f08d6065c20d8fb50efa1e0c16387c90fb232143de84d3097e18f47284035806a392a02bd0a11c9100d60a780351c86141c02b4035811a02bc0b38cbd0552354401a80cf0b0e03ac72485a10b3a165c6fe8e4d039203b472384a5081a123c0cd8def06d207c405981e70f9502ce1f68e4701e62fc423a8529061e078472083f31c7e426c05943698efe079e3a190988337066c0f340ed9e8e053a046c3691c9203cc0b38cbd029e118c2338e431c9e141c04680ec86d30024057814f17e212c408990ba8553002407990b4829f053c1bf8e42829f059c9018cbc821f0ae485d41099e8e032a079c0f306d2390a083ce51059e38fa079ce4b085202bc2a6800917e2059c65e84631c9211949028e4f0962369a057ce4b02ce32f40578e4301e6118c72440f3815e392c0b3800920de4812057c0af086102360848107082a2fc404640ed868e4b7a02bc057202d02be72585071c8602bc72480eb82ce038e2318cbc815f0024057906f1c96059c90240af801241bc283850900ae2fc472f877909b2136c63684b5021e41ac72787050bd602bc0518b36811b3d2c22740899c820e6c71e40099c96022472480b700120234727846101c502360048789001202dc728808d01c741a4721408d811a39340448e49094203342318cbd01da038c0758e3f1aa237f434184910552162436d408d811239242508009019a41e47a38e431c8e118c03e848b197a05b407680e302b637f471f8d511b8a0aa4167805f038a3f42004c0891c9203340658e4501da038c0758063093a115422d8e3f1aa237f47218e4f00ee0e343a580091ca20b3c3aa803f838a0a3a004c0ed1c7e018c0448e49093a03ac6fe80e31aa201dc1c687490f1639043a887d90f8e013406680f3011a39340048e47081e1efc23b85290c0e19c438e85870cfa3cfa004c0ed1c7e03ac6fe80e31aa201dc3c58e4117e2105c01f8e3d0012053a147c15b1b8902360768e3f01c6354402680891c9203ac6fe838d01e61d443ec849d019a16240e484d30cfa023201fc6210736108c2e5923e801300fc7f180770112392405b82c9051e210400486071bde393429d848881e702240798e48871b013415480f3891a03ca154cc77029f09d4715408d809a0234079c7651c8d023602680e31aa201dc0758dfd01da38fc0448e49093a018c06680b7016a2fc4246840f04ea38ac01f8c77054e1d247d687c70f160b2423b8e411c7a181c643867507361c642e59007029d022607480ef1aa232f484c80891ca203bc65e80f31bfa03a46a880f51c7e02dc05a873f0f8e392c0468d8f055239341c690a11c86119472786910ba20ff48a886750812391c303848f094a11da1c6d20506ff141c21842a9997a392c2cb82a91c8a117c727869109b10aa683c8e430f121194727408d8e821d2c15488ea811303bc1bf9205011a39341bf8e4301ea38fc16780ef197a01740748d51006a03cc6fe8f471c8e129c24788411bde022484c408d81ea38fc16780ef197a03a46a8803500ee03cc6fe80cd095a072480240898e821d2c39f837f1c8603d471f82cf01de32f402e80e91aa2)) (q (ReplayFast.packedGroup 6 0x14cc3514089876a25da035c1bb06ce03a40594057831e06240f2405385260f341d3404b8c7622da01fc55f150d00f6017801d048100de2a48370806b2b6c014c56f114a0bbc3914009806a392400480291bfa1dd47254035806e390c01a80e2806f00f4004803717e227942ea85cd1c961804035403d807a002404685211c9500f68508008806f002402b8e4f006a119c65e4009805237f400481571c9500260049205006b00a401e8dfc8013371401b8e491c8a00a46fe804b1aa200fc72580cf006a363c07d81011c8e128c0148dfd00fa00242d084d91ee6077472681d308be3efc0458e4e809700dc72480291bfa2fc43cb81b50096392c2d0881509b1012e0b68418807f32f401ec16d1c9500de26180291bfa051c7254029806a363c004803f039200a4724803d01be16246a880371c8643540cb81ef0efe1da40298e45009603ca029c029007a354401b8e4300a640ca025c02901aa032a01bc029007e39242c480df0202391c25281c900fa122c2318cbd08c211547258e4f1c8a056c13d8dc51c7e017c30787891ca100a67258029006e390c01f81c90202391c01a8d8f009602246a880d1091e222c05f874d0e92154c3b4802521ee047a044ce4b005200dc01f81c90202391c01a8d8f012a391404f81bd0ed20294902404b8096040472380371c86103401a8d8f007e12940758d51012a391404487c9085e11d204ac00917e20252075c40d091e222c7518474812b3cbc00e84b1016641bc74480948167044c816408980520404723803f094a072403e8063013e1d52025c0351b1e00dc7218045007e040472380891bde03f40cc852b00960482044ce4b006e390c01f81c90202391c01a8d8f17e202242c380bf1aa202cc06b80dd197a38fc024810e8167022472580b31b8a056c07540bf891e02fa075ce4b0b3a161c01480370202391c01f84a50392154403e8cbd00ba0bb40cb8d430a7a481427b8f2e816702242c38029006a363c01b8e43008a0404723803f094a072403e800901f6287c0a28fbf032e354428b8e451b6e3cba044c08909b102960ad80eb0371027e01b8e4301ae037414740899cbe392c01b8e430112027c0528cbd08ca481472784b108a217f429340a5814a11ac6a840a59c9600a401b8e430202391c01f84a5039201f401a8d8f01a2123c15480ec813f390c0808e47006a363c00489c7032a006407c809502e9022604f89d30111027e01480351b1e00dc72180450202391c01f84a5039201f465e80d72009022672580370202391c04484b50962027c6a8815b03e1027e7218bf10362415483588171c9e17ac11a40898012136a025c5930f6900a67258089197a012c00480a51c8a3cbc00e82c7096200a464281011c8e2fc40ad809f1bde07c40f08d511c820b3416d8e3f1ca2043c0a1409f811232f401f804b02b6371404f81011c8e00d46c781990a561ed43b8877b03360772052c0eb007d022603680371c862fc423292051c9e12c422885d10baa39441d582db05aa0222025c0371c86012c6e280a5197a4814163800909623cbc228802908ca427c7278e410ba20b6c72840a58166012e05281011c8e00dc721840d006a363c022803f039201f407d90f720e2041c65e81c31aa2053c71f82c9026238f40458281055e012c7e7414f809209b4715821705d104c60808e4700120b3416482cf1c8238f4728814f096a49f2083cf4d0e8a060a045c69d0d22041a01bc0371b8a00d46c7803f011643dc3b4877f043204c404f841b0b0e00240e18d511f4e136426d8309096a041a098c03f006e371404580351b1e03ec0808e47094a07240f5807d17e23efc09e80d101ae38fc6a88cbd00923e9c17f82b9061204c2045c517011500de0808e47007e12940e4807d006a363c06a8cbd006e035c18f8def03be40140408009058e321425a8e5105b60b541ec8e40863f32f401a8d8f0202391c19d803e843300d46c7819703421e5c6a841759aa20516247869681db4a3c3aa403f9c9639340808e4700fa00d46c781451c8a018c251840f02ea392401e80cb01be115422d8d51007e390c727827b04ea056c71f8e2b1b8a010c07d80ed1c82131c72882cf0d061e8c09e8fb70dc2111428a83210432473487d40ed8202391c03e80ed099e0c3e41e878b0f3505d60ba8e4c85d3471c71e403d806a363c0d0803c82eb00248b1414583d6002401a814520f212f4225841f02ea4cdc0464175a0fe229c0ba419f865e15ea0bac4bd0896107c00e8009006a051483c8527138e48ec7a7857d012a05cc0f18d51033e0ce20a2c4bd191904067a381011aa205146fe80351b1e068401e81751c950aa602f811f80ba37140ad8cbc820304040a28dfd1c9600245f884af02ea107479a92a1023e41ba0a2ce4b028a05b4154428f997a38fc22b827b1c9d04060a28e431c92115408041459c9600d46c7876b1aa23d1c0a2803d034237f40a3c16d019505167258f4705d1047e44a8caa82131a54906408ba142391201ec109051e00f401a8d8f011603f46f780fb1b8a01640408bf1019610541568e4b089e46242818146807b00f4084c0351b1e022c07d80b281ab056c725403d850a0c3c65e80351b1e392406a803d00de1d043a5919f06d2391a045c08b1c9504067a38e448117392406a80351b1e00f40458cbd0202391c8cc919e8203) (ReplayFast.packedGroup 6 0xed41d9891b13da27444f780570aae133c26c857b1e1104ee1d989dc8257027c4088f3d1bd645bc87781eb07722c645758b3516723f9c2ab884d100606a208dc81102070d1c51d409f841a1c147c5840704f60db202dc1030e021af408b8341102228ec095810310223cf402d809f02e9016e0958103102205843828603023604ac09d814502061c142f987010d9a204404f898b00b6254c26685571cae3da41ed89890c6e0ecc1dc910f123505d64c6811b15a5016e02d897882c3027c6d6412b8e0a180c08188111e7a045c38086bb0c3a4514286870b0a1e058435e83410d7205d45238a37146228345228a03147a04ac429892a82eb1c0435d81170a1a1c2c28791450c3a058408186b910223cf41da898d12f2254c4b9898b140626241d9812b10a6246a0a2c1030e021af408b83410d7620445148145158605841da8968828b1c0435e8117068220440818a290236027c4b441038e0a180c0ba81030e021af408b83410e0a1aec4088ac102c21874286850f0e1613644f2832704ea11ac65b814482eb04ec6f581031e7a05d408b88110e021aec28789e521e105d65638acd01fa2b42081c1030e021af408b83411e7a027c27d842c829f3cf45214103820604ee08b87050a7e13f2081c7010d7a045c1a08103144e040c08d809f12cd040e0a78103023637ac04f898282071c0435e8117068228dc2ab84e702061c0408b86cd0e0a04ec919851d07721fa440089e0827704ec0bb817903d639a41a682691c95053e27387010d7a045c1a0863f029e28dc2ab8e310d52213409d880322f605da0a7c11b013e03f44bb41039f16027c08187010d7a045c1a081468207027c081814f1f161962081c14f022e1c0435d88111f16058408183b51275040e38086bb022e3e2c8a2861d02c2053c17281030d9a1c1453183750be605d407e8a4c82eb18fc26685551ed1053e08b8f8b0e021af41a089f682073cf438086bd022e0d047c589f90c4e027e3828f8b013e07fc94b8102828f27dc08d8938828b19dc1d983c482631bac66683e10ac636840f185b10e41048631986031b2d047e1d68a36821f0d1c50c41079ab22902080c5571d7d03f6267870281cb153c2788c81225a063c20b8e1712b2039207cc60703ed03ce21786ee81c700e480240d18bca0cfa066c207040502ce1cb85250b71027e1cb91da80d301947f7405b82362b1a01ac39123fd00a62b780291456120c0598069068e00d42418d0a806b016c01486e923da0f1c01a925a80b715142b79247068e00a41eb866f14560de428883c7243a47b40b185212122016c2a0853d03c20e7c35a8c85002e03a40c7861b057a0f5202dc0290a22058c848856f14561ba402d86b50d861e1202dc347005215bc51585110e7203ca014c02900b6149421240298a8a0644080805b212247b404f91ed0202016c84880170a8a109438b80e3240e03f42b7870f0a5200a435d86eb0e3214f438992a123120944302810f02e2161c8bf8431019a0d642ec81d501a236c47498e271af634240d0872881a312a42b387f70e8607d464781e7193500a608391ed0202016c848801701fa00a407c8c8501d21fcc0684113870230ca083c1010ade47b43c980e300b642442a281070e461aec2f0853c821f05cc077917e820f04042b791ed01c6016c84880fd05de08b2080c56f01c6481c02d8725039e229435d8713073e07848c485450a7a454435e90910b0e14a440483e3096e31b495080cd01de248c387860504a210c42ec841102021fdc3a1876903ea20a46588c9b21ee323a080c5670aca110c2568f0281fb15bc2a284af096a29ea071c0e3020219ac02d90910a8a15bc3d9842502ce47b41968191002e149407e41018a8a15bc24180e30f66187c117805b084a42440b38923039e229439286bb0e260e7c4e683e307ee03f630281690ed903e601486751149038e07185450ade491c02d909101fa229425a80f9056d03f684884250ade151435d853d068e03ce0798da481f3016c2b78723005222940f082130ce903ce290813881c743ac02d84252122059c2a2856f248e00a445284b501c614f4389824b0426166c8a8847f0c323a2483290b304a2181487080ed96e203ae6298459188d038e0c786b500b6424445284b5005215bc2a2854101c6166c30c8e8881c729dc15b40698a8a15bc8f685250555016e2b78da100b601a407180eb00b501a61a38a770ade151403488a481d747b432f8d2081c70d1c02d8a770ade151439180698d760f4a02dc48323da15bc2a2805b19261c8c39286bb0c6e14f4389846f2312075c10584ff00d2038c07582510986046459b80ed0c0a374a076c11914d229cc8d38cf681d7281c2d08c9322a205ac3028c7281c715bc64984830e4a1c8c35d871303ae47b427f81190a8a14f4034918908de18dc2d182510c0a038c0b78dd281c72cdc5348a7314b61724403823680b7082c02d40d18906197202dd1ed0ade151407180d100b5038e0ed83e30a8a15bc45286bb0a7a4544491848323da321463690eb0ff2218c07140d1848a034425f85a30c46038e0b686050679035631d831081a315dc25d830a819f13fc54640cb95f615c408c40b39b420462052c31d1ce1027e26b8b10812b0f3c202408d8e1a1adc1d1408b8c66063c2a48cff199a43ac35b83090c9632bc783858111c6)))) (q (q (q (ReplayFast.packedGroup 6 0x34403280290de203da068c1cf03b207940e18669014a073c01481d9036615340f291210cc61bc430286ab18a610c462380d108b243a45b841c38a9a44843599100836707943318d1281ef0e0405280f718663b3421883e11b420cac0e18597075615ca07bd2570c0900a60e780a5005207641f383e9014a4b8c1a381b3190a023c07b4029a5c6153401481e50ca608a4317871f08fa15d41cf835f040a1cec42840138466004a0e7c347039a36ca052c0a5039e07660e68347129d029637581e503b21b8c3748b3703b6078c1918a6d014a2bc20ecc6e30dd607640f2c1cd0231078e0e68a7f068e349a0efc3ad14f106760e6819c83bb0d1c70241cf8d721af40e741db8b5e2cf20ecc3471481073e87e871922010736701830283972bfc5568ae3213a2c6a0e1ca610e4502a6054897a828b074c0a240cd819a0f0a0dec0650df103363d780cc83771acc959402380460c3a0dcc02320e106d601182ec8363008c0f940e38046038a0d4c0231219066e01186408333008c4d84135804604d20cac02303990646011878a8067008c0194011804600420c4c023200906160118fb68307008c8c8417780461e420bac02324e904f6011813c8007008c001416180461e8a0a7c023249905160118fbe8277008c395413380461d5208ec0230ea5046e0118756819b008c3ad40138046004a065c0231f4902760118844811b008c41f407d80463e8201fc03f153501ee2678ed080f30e1c04e4035806a04cc96840778a46003a03ac34714662a242428b0c80d33dd4929405780ae0a941538c0480af2f641518bda80a3014474186851d91014633f86811cfd008e01183470199008e011805100d2028c02b91ab113501a603a80511142008c03b88ff00d23fba03bc02300ae226c36a807500a222840ec86f280d304342fc88ec80af008c028806900ca01d4450805711fd01d6479802300a2441c01186d30daa225c01186d111da324445040578c9e4864476405191420144479808d068e008c03a807900fa01dc03d8887076a21ac2a4818f092a1c345bb8caf00ae1adc5e08bbb09720e2478388cf01960abc664408d90621fbc03c807d011a047446b408d90621fbc405808d00f201ec46b88ef11663cac35691e4811b0d1c3178537110e0ed443540519062228408d813b028a014414f861300ea23bc1e882fb052e11e41d381b101190146418813b028a008c4178f210fa601f403b889b11de23fc36a829702c2053c1dc805111c243b4459414f8e2a328c0a7416190d60d1c1da8886829f18dc75088ec828b202c03e807b22661fb488b88ed0c6e213c47f413b90f20ecc1a3888682372284418880b04d623bc08d9117249e23fa08dc02300fa01ec64e80688047008c08d411da1ba22fa08dc347019a2282088d135052e0ccc1d383e5019d03361d688868047008c47c80b98a4a003a028ce8b0d6e43f2011c02311c2014405c834707a222341da8df510dd02e601188e100a2242446888e100460144066807d00f2236c05c88c321ba1fc43f487df1ec614c422a8110819b008c470805111b6154c46840b9804623840288805111a125429b83b510dd014603a839700a231ec00785231176231c46e80f3115d0146007852300f201f402888b9023a3352028c075072e003c291805118f61fbc3ff8079017223142f7899c8173003c29180510fe21f7c70388b280a301e403e90dd1e2e22e2011c0cd00461b1c1a38051146e1254928811a80a30d1c36380b900a24194928813b10e6217c0798864827715242a388608173125483e83b50171047621788ac81732244440887f01e6220a028c3470929008e0288905068e0474437854911d2033403c807d0136063c029896f0276241c67f80230d6e2f0421f84b9017104ee484813b116901461a3888d023a21bc03a8389031e0ecc43e829705a644d43ce805115c9015e0c7854900ea01e403e807700f61c3465786b717762f045bb84b900ae131407380e90d4504ee03e807700f61f44876411d876a0d1c44640cd890a0d1c1e88539023a21bc0c78de721d644b423d83a70e421f340668621162d04761da888c82370ed443340839076020a087c3ad021d039607289c681771a1c71b858a8107020c04280bb017a422a083c347020d02be13884e4813f0a5404d405b97361c32026c513009a270a02bcafb0749003e1ca87050c060d1c0078a27015e016c02b800f01fa027c51b40af801e053a02dc00f068e28fa007c2e5001e2bbc02b800f05ca1114057818505ca016c00788111e7a3b9483f809f10663bba057c2e500b6003c38086bb1e7a457487f81ca80b71c14301800f00ae204479e89e515de111404f8b1d10663bec4a48f390bbe3bda007c00f00ae18fc09d805b0e0a17cc38086cd0d7620444f2811b04f610041dc871510961cdc8fd840702be10c428680af088a2a8a08dc13b013e20444f2867d023902be2848d98801f3e2c08d836d0236027c0a2813b066a07fc10481f910223e2c36391f302fa052c96f8509001e1c14131825d1f16204483384f2801f279433e897d0e1a0fec13f82bb09b202bc7598ce11ba222646b28731001d051679e8f8b14dd04ee408811b05b245ac3fe412b889e1144017842682371c1413d805b080e057c6ce40578e0a180c095809f0236204409d809f02361c0435d88111e7a) (ReplayFast.packedGroup 6 0x10bc53c40ad98c60266363860480df2dc401c800b18460b3438486c90e0e2f4c0e3806f0946316421d8417171e4384010837680df2dc40058c2301b20622012d277004901b63658db2807b002c0b4815d16a62e645cb8b9d08562e4a012c06d04e603b40368273004a00f45b880db04e612c435986b104b201bc2f4845080df00ec0ae8bb7008b002c6118c010596036402e838102de0e4c1a5806f17a630ec39f81c511c6047463384a51e8e316201ec02500da09cc00586c708ca094404c82590b7e2db45ad815d16aa3d5c0b78b5316ae03ec0e284d9008a1b2c2c389b31e8e102401e8b69015a02fc5ae82af16a10096036827316ca311c04c83930049026635986b10d8e17cc12882590bd1009600b8c4304b205745d8800b182e2fd41658c4300ba03641c08f5702de0d2c5cf8bcb186e0e84471873f188a3d1c0128c3e80db4a2c5b0806d08ca30ca036cb61007601b461a800b18261b1c364825d001202646178f470a4e30ac2cb85a1094e30c45e481c90329026635986b10d8e2552036c06d16c2021e22c8c2880db002c3638017050e178c04c40178d8e0df2005d279002e002c171808700da12fc83480eb16ca07dc084882081d7002c03684bf01d61a5487440eb84ee30b4005806d04ee12fc83481cf010d01b603680870be6002c35986b10d8e17b4128869503ea002c363808704a21a5400b845b01ee2daa036c01700d9021e00b81f08017005c005806d84c2097c5b0400b810e1b1c383806d04f609dc005838f01330944619400b810e002c363809904a24b7418489e2813301b413b827b186501b604380170d661b1c383806d01d6189407a809916e103d600b8f4716ce1b24218812e81d7005c0518b6104f22dc2043c01703b21acc35885e9010e37ea036c0170d8e1b2403640878e0e1acc7a38625002e1b1c364826116e2028c036c43106462d9200bc6c9086201b413c8c27002e01b447b827908c630b2036c6c90862005c03680eb0842021c23381f7188103ae00b8f470d8e1c1c365830906260e3c3d581130c2d021e0988c5e802f021c13c8c29010e09e422e8c2d010e49e434e92bb241a005a043c6c9009f10c4024c06d031603aa005c6b30d621b24365829f001600f41368cd104de095c4dc844f01d9002e14f8087009e01240058f2f003a03d48168b5081eb002c797801d214223dc07a8465205a2e3a07ad02d1709036e621846518c5002e02480f524f2036c13c869d2576005c00584b5028607ec57d840281b7036c7d380ed81da062e097828d16cd04be22b845f16c9036e5c78b8708be2d42024c27717060124816404f81b6013c07bc2771859013e06d808701ee0a7c0278b6b189a117c62f82791859036e04380f7053e415402792db053e021c07b90550d8e09e413180db0133062c302404f81ce499404b8099003a013c22790770896032436386c9066e149c0978e010bfe0c6207bc6c9171203dc2188b8481ef11842318b8f04f62d42043c1db053e1b240f181c303e610c404381f701ee2d920fbc46508c22daa043c6c90e12021c14f81db03c6070c0f981f5086217cc16e86b30d621b1c1308277184e118411a832318ba26e407f81670892173a0fac6c9189a118494641f38be61acc35886c70d9207d493b8c3d08ca2d9c13085ed0469070e0f181f303ea070c62941f585ba49e47978f47104245ac017920d0f560a720e1c2dd0d8e098c34e8605241a070a0f9c7090d8e1b240f98c5f0862311c231832316e203fc1b28c6283e7078c13c827b24ee2d8416e87090d661ac435b86c70d921c1c35a8fc51e8e1e243128cc3005e113c83b844b0bfe160c38f80b7063232a4293805518c1078e364843d03c6117c22c845d03ca0b7493c80f503e609e434e83192576005c0a181fb079e100a0f9d277188d078e0f181f183b22dc413b8c3283df11540f3c431188d078e364845708b6078c0f2c4311881078e22b85f3087a021c38486b30d621b1c364927716ca310c130852702ce16842f68bf5173e06fc5e585c5034225fa0edc6c90862076c35986c70d921c1c19181e503c63d1c31580a303ce0a946088279180d079e5f5827917b9079622c829f0e121b1c364832301fe07941528be706ca2d620f2c709181a0d945ae41e397c60a9460541db97c20a9460441d984f209ec5b041138232028c08941cf88c2309a06dc5bf16c200245ee80db08ba4024614873f0ba23ee49248c34838703d40e180bd09b9070e35986b1002e17c20d9c6c704a106960d286450c722d0a0d3cb33041e2cd20d2c5bb1675062e13782790315061e62f818716e1062e364828516c21a7461684632511061e957905b0263118c62341118c1217e47328a67077a2a4a07bc4671881033e5ad8b670b8e2dca05dcc2d08ba30a2052c4c9085e029428087e10fba1f543ff8497034a1642052c4c90346069c7b2913b092d024603d8a36811f3d1c3b785b50e4d00a60e6802901170d1c6d940298052076403fc1e5052e18c403f82c30fe60c1c11d808b00ce0214088408b852e18c403f82c304761fcc1838081011501fe03f808f01220444045c18b030e033a014c0290d4e0762014c1bd1072200c41b873710621fbc0328029039a02941a3808b07c2333454f817f113e381405d84cd01a3237c53c408b81a200a40e6808b026103460e685ab0053)) (q (ReplayFast.packedGroup 6 0x36493b8c45007611640c48c51094e315c02bc5ff22a1013e364846501d900f6012801700061b2461780c109aa10c4613845908ca30a461985ff08a100e636386c90a4e30ba012cb6d16de009400b8b550d8e1b24293803d16ce145c01c8b60807b1b2400186c70a4e10c45b2832300521354261843d08a23d1c01e87ab0516028c1a8403d80ca06f43e2846c80732d9c254806300162d7c00186c90b4210c45ab818b16ca07245b8840b0d222dcc01987b9088e099c067402596c205745b640178006002c38386a306d61e2401280bb255a1c2436386c9002d009638486c70d922db45b080178a4e05bc2d34007987a310422e8b6480071b24012927f000600945b5846116e24a04001802516d611545b3846116e21b1c30285d116e612842df8b6d002e03840038b5b001609fc5ac815d02ea2d540e2816f16ad009600b80070006002c36392a9004a2fec93b8c4103ee317c30285bf185a09cc01c8be4804b001c3648463004a10c45fa402588ba118c012873d04e6309c36482ad1851009600b82cb08c6001c001800b0d8e0a0c13f8605007a00945f08be724ca028483c815d16f62fb45f48ba90942074c118403d8b7e002c954803981564a4a00bc0030016307400b8b5e803f1b1c3648e39159d005e005846324ee305a003c003002e1b1c003801f04a2317a00fc2671859001e00b8039007a001c00f83811e31007e13381b30016308c5f582a11821001e01e82670072002c00f8017000e3c641aa835b08ce002c001805d184630ec5db81d102ee061c6354007807a099c01c800b0006007c95480170e0e0afc0038c2317d63044957818722a231ac8d08c58800f1b1c00389e8807b00e400580170d8e20d201cc01f04ba1cf200bc0170006007c01c85d718be1b2423181e68073000c00f8017255e099c05d4025a56e2f9200fc087002f005c00186c903ee119c0f2401780061b240fb927e800f1acc36487070052019405180071049000e00185f3004a002c363828304a2007c35986c90e0e10c463984b10bc6137407480171e8e189200bc70700160b1436380a307f2005a00fc0030be600940058289050649dc0c586c704a2178c25880f500161c24359870702d213740748f47058a06fc31283f901fe005e4f4800b00ae2e045bd82a116fd000e0018b6d004a000c5f380030d8e318c30285bf002e175c258800b183e2ff406992831715005e36480ac800700f400f802500161b1c36480030c0a0d54141821b005e10e482c80488007000c04c8551007a03d4012800b0b7e005c0278bdd1792304c0a68c350072035c0e482cf0eee0622027c0f50016099c0ae804f17b62f1c6128bef175a12b494a808c809f017406c804f17862fb45eb81c9095a00cc824814e809f013c25684a51806316c06992a11721013e06c804f178a2e9c0e98174809f03640e4817518062eac167808c802f002c6118beb17a60a24635815d059e12b40468bb6800702d404c801f007a009400584b520c204940018355009d000e25a90610d8e1b2400b85d30a4e0e040ae84b520c216fc17780f500161adc3c783eb0c2a0e7c0e087b7017e000c5f18bcd17ee312c2528198800703642548003175205d45d540038952145c0018bf925962ee205fc00b18322eb45de92cb183502d604c8551003e009400586b10d8e1c7c05a83550c0a0e0409240b581321544358871f007a009400586c70d92013c30280170ba602d460c84590862305a05ac6c90b7e03d407580d90aa21ac438f84b50d9200a4941800b0e0e0b1405a82a716fa2de45c382cb042a072425480ca816b1b1c4f4404f896a002c3648283009e178c473802f08a5026600f803d004a02fc05a809910321ac43648c670e3e005c628845901db10c462240b5803e009400586c7016a032417782e705d6138414185970c0a2fa46108bff18d2303c2df80d310262e3430592a118ad02fe012800b06aa4ad41c0827e813303d400586c7013202fc6338be91842181413385bf17fe4a4c7dc873f212902fe0f4839307d502660058407186201be0f483ea807b03d45b88b570182165c5b7803d03921b1c5b886050b7e00945ac800b16be2d6c069819916a212949508b68803f026407a8099003e00945ac8b6300162d7c03785bf16ae071c0438b5b01a606645a8849901d24a842708b690b2e12945b7408796e200f61338b60803f007c05f8099004a002c144816f0016308c61d80390e121c1c5e981c707e605a47ff81a306ed007e05f809900de16fc01280ed010e03d406085870b2e05cc133803d01ee036484a873f0e8a3ee43c0929317fe2f145f981d5003d03de0058c15178e2fbc0068bac81eb1b1c36485a10a4d021e0b181170016021c2eb803d0299021e0058169024a021c07a9277187903d600580f5182a2f1c6128bad09560b6c04640f580ba425439f9277186e2f2c62484ab032103b605f8039013201bc012800b02ba055c0a6812524ee30a422c8c37182e31245e581c7033502fe04c806f004a1b245f58bdf017e03ae5f1845908622f8205fc00b17b603642eb814d17ae05741a58ba8813302643648b6d015b313c22c8431188502660128be7001601bc63185d70b7e307c5fe80d3250e2e2a037c02509b202645b88beb1876002c61180ad0b4210145e983f3017e314c0378048817f1b2453f857f188e) (ReplayFast.packedGroup 6 0x290c6f68a170a96379451b4025800218cc65580070c6a282c6f68a16802f0004186863302924944003400b800218bc29b9251142e001c6f68a0a800f009400b800b0126001c0ff803914461e944964039800e005c1cb81ff154e10bc27d80390cfa10c401e403980722a9c00b804501e638cc5804045802e38cc03a403d80722a9c26c8ea70992132c5804039802e02cc003403387e244da012cd5f068e28ba00bc347002e0eb45174017950e236458581cd161a005c0518fef105e3c840198025060a001c58281af160e382479383b91fd2015200bc001006600941828b0b039a2c340038e8b160a2bfc55380391fde20dc39b8017093e2c2201ccb05052e18c42f985f516121a841118357069d00ce0128b0b192200cc58380a314be0a7c58581cd161a3fbc4178f21106e1cdc46a86cf07da00e43198b0922b603e46c88e1907820efc0c140398002001c5538e8915fe36ec78f8b088067001c3328025868e37fa011c6cf1fde20bc79085591072200c26789a10f5244942c886430ab6037403e401f87263f5c054864d066d005e78f8006801701dc5624007868e08f2001c34714850006001800702b600040058707002e007c3504017800e000c00b827d02b630ba00bc0070006056c00080030d661ac43638024800f000400186b30d621b1c00b80070046009663182510bd209946174023802e007a003c001002e002c0018707000e1a8200bc0170002000c00587070066008c3508025000237ec00587070d421b1c364825118be07bc629402581de4b1a011c033002e000400586c70d921c1c01280230d45009600080248067005c000800300161acc35886b70d8e1b2438380c120f23d1c31281711b1200e4134836f023200ca01cc00b1b121c1c00086b30c4a1b1c364811300670c8c6134017807a0004005870700661a8400b80030e1205c40b5803918ca307c5d98c61179e169407d82cf095a3ccc09e8517189d00f601980170002002c38386a1000603bc35986b10d8e30cc12891b50bcd00ce001827504fa00f40198bdc807b000c0b38c2e8067000c13e803302da30ba019c00324ee09a413e800b080e01b40cb803d00021c243838c35175e30c4613805b00122f24167805f03a612b402380fb042a0374019813302761d8482f403d8016304a00bc017007a000400587070d461ac438f87090d661adc35a8c65183e168c6308c5d189e1a0c0aa8f470b0500f6000843d007a37ec00b8c651766318463185170b822baa00bc0030e121b1c36480170a4d00f621e800100161c1c351802580061ac436382690375007e001800784fa30ba000c0070006007c383800b00020e4c13282bf053e05940ac8171007a009436386cb179e307c5d98bfd0f3e30e41cf92351a15007e13880028003000c82a8003000e05940b8803d004a1c240df80450002000c0038165007a1c240df8025003d00060058b9517320a9c00040458d8e1b2436582b3174500f6003816b00050096003800302d600942a886c9005218dc01e81ab0bf6028c3048651168500f6003800302e209f46314039800605c40b28ba2804b00e401286c90052001c31b800300161acc35886b70d6a01144bd8c6104fa09941c0811918c60154088858308fe26e201cc025000e00e401e804582e2000a01ec6cb18ba320c2394039800603bc7c14025800e000c38481710b49001e01c80030d920094616800708c2116c61392731851001e0058c13004a30b4070800700061b1c619860504d209d42df85d100122f7461482cb042a12740658c2f02da056c5e481c5175d009625a800301de1374003c6c70d92001c3488c330862309c11a83230ca2028a003c00300161c241b58c2f000e30a42e8907f002f05b42d34007985a1b2422a92888007001c5b680170d921b1c0018b6724ee2d9422a802316d5001e00b8007004a000c83c8c428007005c001800b0e0e03042cb803c804b001c012800300161c1c01ec36b0f121a8a012c6c90d8e0c8c0148017000e000c01e84bd0e121ad47a38597033d001e00b85510d8e1b24218818b062e001c2318459064631342cb8e9902f5001e3648431062e005c36380070047165c29340178d9200940118017015900f636484310089005e00b8023004a000c01e804581b617fc8b5403da142005a011c6c90862005c01e816f009e0094001800b004611940608045178e2f4c0ae80d90d222e9c5ea81d3059e12b402480e317850126232827317a5011636486c70646161c23284590076002c38380490d42314c0ae8bb710ea065c07f825900890126348803b08b2119402481c901ae135c2c3805d00ae315416784ad02d2038c0da8ba117c6065c0d082fd170d015e01d8065095a129402b8c5a80cb07240ca8065059e099c60140658392035c0c440498392035c0058c230d223094256818900164a541338bee80471b1c36485270092008c25684a5189230fc8a886511b19008e0b78bcb0092135426b800b182e017433e806518921a446238871004630dc1778c8503c22efc98d8c3f0a5620ac0b48b9e80cb07240058c1701b21c1c31b82cf0d42038c1398be0809305bc5e581c90016305c02e8049187a1a442548c4900661da40ae8bb10a2e05a48008b9e809f00f401280170006013c5da815d18c1013e630816f17a207140058c21009e319c3488c69059e))) (q (q (ReplayFast.packedGroup 6 0x12e22e8ec6800f150c00340498ada001a023c18f000d00fe2a48006807b151c0034029872600a2019c05f037100a6397821e802b00543018000803f383437e8e22802b39ec0004003877a0f6a000c015000600040454017834a069a005c4f1000d000e001801709e2002c0008347129e17740534017800e000400581bd068e0cac52c80f1002e05fc666803c802f000c0008347129e296473085dd1c0900060278017060a011c00b8003000242cc07f82b12306002a000c00b002e0c140e6800309f606f41bd826b079600cc41c83ff0002200c0f58b3f163644dc5764017868e255c005891705f1000e00b829f000600a41a383b5075a00fc4c388691b661b3c37b8837105e1cdc790801f014626040d4804f1059007e1a3801e807f005c014803f0c62012c0418048809700fc00183ad002e228c024c00b03fa092201fc003075a00a41a380a300922a6c54a811906561b3c7f78381106220bc4058f2113962a4c6c083b9150a36fc8ad8551007e1c6c54b4049802e0c14023c39303fe0ffc1e5800a802f002c00b8047068e245c4a740478016005c1a382f9129d005e1158003868e000c00b8956803f011c00540178006022c2c7800a800700a41a3819706c6000c00b8a37003e0fb42778a26803f000c1a38049146d005e00f80290006012c00b826b0015005e1a3800300962224500894f0492005a025c347147e28f431d80f905320bc41dc8fe907de280200fc04b0a9a007c1a3894f009f2124005404b9e3e0d1c0148a37000601265008f87105e20e4790880302022962023c26b1b6500f654d8037875a000a012c53d000d00560238347002a00dc1a38a41004a0d14578803d163e012454c8b450a3e14b43fa87ef109a1ffc7f3880d077218dc324403d80922a640258342806f0d1c5208af100922a641358a6d063a00541d480070c620a5c0128b450db22c7c01b86370c5211bc88085ad047100de275880d0a5e211c0bf87ef0ad2019a012c347148235642ed8046802b00540838047004a012c58f854911f607fc027818f225a379c029896f09722bec642803d00d200da027c04b163e009429c80368097081c3d24049868e376a01bcb41156a13345a28037167a0354578404793d20d1c77340258c66009201ec18f049a0e9a000c03d00020d1c0238a43144e282c31d85570db213347b485f30d3d011e01e8001026e356c09b8047000e280c0ef4047868e04dc27880a71b6500f6023803d026e0772023c347199a28dc0bf8047070a2c7a023c1bd10621fbc1da81cb153e25da01ec32b00022c7c59080a3037a18ec2098831105e32b402a880b1e420ee48c28126800300f45a28af3156e028c0de86d3099a20dc3c384e31b8e1cdc54d80550d0e341c95284f10a8e083c0c980ff124a000201ec03d0a3e13c40538985076a2d34520403d8c76028c5458aa3099a012a019cb3b159a00f41a38a3f009e2d040518032807b00f42768048807b1bb41a38a3f065600f4003878d0582325201ecab3065614a4238803d0a42011a027c1371d29011e1a38a3f075a3af41bd8a968067011c58e81bd1072200c57786d311e20d245a1883308822a2c89b8dc705b600cc32380df0b320332024cb3506562d040de8831105e202c79089cb1686011e1a3819c808b003c0d640018002060201ec001090d00e600082f6804b000492840238002420200fc00119fd00561a18a408017002c0118a850016008c52586d5003e2a3c37b882f0fca20c43f7808b002a0464096802501ca001a012c55309d63c5c7c887a908de2a4c3d58a9680470ebc00f800b0116005c00a812d0116274c03f80e513b6273c4f38d15000d007e000800b068e022c08c8e8b129d005e0058347129e002c1a38db3068e3bb400583470232005c2fd8037003e18241138b42803f0ef4000884300aa0eb41798a3e802f0a2c00583470232005c1a383bd1d3d005e37a882f1e420eb452c80371486001c2af8f84802b002c1a38029023231fc6d9894f006e005400388310fba37b406840159f0e4b9a005c093002a255c00a81cd0126248400a800b0d9e3c7c1f683b310ee279c2fd801f0046276a00ac00b075200540e68cef076a3e1c41c880312ee25444ff855712cd00561d48197039a0fb400a8a6f164223f455b86d50dee3c7c5a185fb047d005678f86cf0752073400a85fb163a2acc26488331b8d00561d484d9039a3fbc41c8803002a2c74559883313fd00561d48305053e13a40cb83ed03fe0e4c1ff8e0f1cfe0ee406e8dbf1e4e072432181ed0f420bd2005c093001600541d48a3f146e07345218da9146e284c4fb4015812627dc36a800b147e441c41c88030bf607345218017146e133c0258a3d002a3f6c0034015933e0edc4948889141621747e9855103d6005200bc093001627dc36a8a3f220e20dc39b85fb1416132c34582f10f1d002e0008093002e267c00580250c5e3a246ef402580020c4c04981cd1486028c1db89291d12081c2a68fe9012a0ee41e68dbf0aa2169c4d684d5073a01aa005c99f00160edc04d89288017043451d8f9710621f740058dde802f024c00b810d14763e5c41888390fba200c0128a3714163d940f589ae802f024c0e68a4301463fbc418882f1e4249ec51b81cd1486005c5058001125218cc3ee870d0072001c4d18cab142e029451b4039839a) (ReplayFast.packedGroup 6 0x53c04e8005028206240ad8cde80230004007800d04b6337c02e80110b7e094c12b8e7f0cda097473d8ec7008a11949728ea71d9201448349079070e3b1409a8e9a80230004008825d24d9004612d812b04ba0112006c0011d86003430184930706004c0ad816702da373c6cd8e0f038a03ec008802104c239fa008c001001e3b0c009815b1b9e059c6cd80fb1c5a010c0b68e0f038a00341c18603002a1494004821500963aec00b8eb1081e00440198e9b007f145c03c8ec4802f000400780091d86004c0ad800d0c063b1c1c18493002a14948dc907f08a23b2476283870b86050402f401380020034301804105090036000800f008e090c02c800d04fe0a1430080130f12114476480bd019202dc00b40138002003402b8ec2801b003c02c804f1d7638b4023821500c23b0c0ad816702da373c6cd8e0f038a010c07d805b001a3ac42078011027600cc74d87670a2e0b844138ec5069201ba006c001001e016c761815b1b9e059c6cd80fb1c5a010c0b68e0f00e201cc0278ebb008e08540308523007e16fc00690171d363a9c857840d053e004a01fc00f00b609ec763887100e601648dc8451007e3b2400bc0c70632005c318808e80b70004761815b1b9e059c6cd80fb1c5a010c0b68e0f038a013c75d8047042a090c0308e7f05020b2c06e860106c23ac48dc907f089e3b2445e840903090166000804f1d7638b402382151d861b8c93586010d563ac402c815b02ce05b413d8dcf1b36383c73f81c5008603ec06e82cb06c1016600086e31d8649ac30086ab00af148c058404f800238b402382151d86148c7a3804f24d602c400086011d863d1c758808502b6059c0b6807304f6373c6cd8e0f1cfe03ec0e280dd059606c476486731cd631e474d8abf1d8a12a428b8144809f3b0c7a38eb11c5a011c10a8243009e012c02b8e7f04fe056c0b68dcf1c1e071406e81b11d92087495c86730c0e3a6c3ca8e6a809700047618f471d62148c763804b08ae01c48a48ea680af00047618f470a4609ec058404f80021b9430082810bd617b417185b51a01011e0008009008e09a47148001008e098473f8ec302da383c0ad8dcf038a059c6cd80fb04d249b4010c00101ba38b40218ec71d86148c78c812b1cd63ac410b82c908ae0d847538ebb0872452c10d8d6300423a6a023c0011c5a3b0c2918cdf00ba010437d82630c0239fc33690950e7e02c48dc8f47025600e47648ebb049e04541ae82cf21ae373c0e88e9a8083000466f926d008a38a4095403f81921142005c0c7016e0324259800a807b0d1c00782de803f000418d8445003e389a015c855000100a60078a7c803b003c1d88a7e801f00041ca806900ee00a40078ac7076a00f2007c02b001e00a400e8435003a011c02081eb0056003c014803f0aae16343ff87dd1972260a01fc0771639007601f801d008e01f4575863f0bee01040f584f5154500fe0008047008207ac03b807d009e2c6401f822122ed013e02380fd0039011e03b81cd008e015c02c804f085e2ada02cc1cd15e5013e7b1804f0fc1015e03e81cd1671013e3e18057099e2c82023c02b039a003c3308028808345bc01fc00f045600a201ec02b00d201f40e6800f12c2258c4af80fd12b500ae0278000803b00a400780770111006636b86d915d5001e01e8301007e011c1d286c3000d003e0ff8f1f00ee136403b8001080e003c13680690e5e0c1413786ff00961ae400c801d202e01aa00ec3250d823d1c8dc862d0135003e20383050002100c20382e11e3e003c00e905502ce43240df81b70e5e09ec385803f010249ac038839f0246026c0158224803b00040548f1f00ee13643978407003a065c03483ed08620c948a886df00b601646ae8e0b1d56010495e405988c6016202dcce31966329c4eb8c7103921a3202cccdf1d8a0164707401980020064201812902e604dc998401d8002039c04b91d5003a1cbc03b84d900cd01660e4871080530d1c5138001068e02e451b802900f61cbc034807f00b6283c5048059141900a60148000809f003c189804f02da101a02dc001068e02e451b84c900fe1cbc034805b143a29147b186dd088a1f847b887c30aae11a47428a4880b7000405c84d9068e28dc264807f0e5e01a402d80750dc639ec18d85f3086213e477187dd1ec6020a03ac0010e5e0d1c05c8a3700d201d4510405b80020d1c05c8a3700fe1cbc03485570e06162c02d8a1881070d1c034867a80ff0d1c03488e480fb1cbc00040778172000203ac347145a292452384cf00b100a61c1802880db229c000404f80020e0c000872f0c06013a005cc6d001501ae66e80458096011475b406980ee0002033c44f0649017e5758a650aae29c2022c4671d6100d6000885700020e6400080350e021aec02f8509070a153c38591f302fa11ac3994035800200d42a7804480bf00048ae850b248a019c1cc80010e021c1440886e700be11ac13a827b1329019e000806505ca1362032c3990001017e000800f066204fa01ec05f0319002e005803c80bf03147c6405b9efe3d8a02ccf630f82015e22285f708d1008e19580590dce0e14011404b8096117c22d8cde8097012c672405583ae4882018cea719be1164758402b805600bc2de803105360c5431584bb1355012602485a280a70414910403d807a0092027c39505a1)) (q (ReplayFast.packedGroup 5 0x384422a8eb308a241fc25f800f1d9616a47f685890079001e02c801300e61364002800b0026001c039834701220eb402240079d52017c016800f1d3a0324033800b0872095400482d700c21d6400980690932031c05b807313ca052c7598dd112fa07441dd860d0f5a046c00383c909a23f7c33c80048027017c016800f001601441a382010026005c0bc82691b3a25f40a3801c802f0804005802d018e019c0a9814b004e47cc16c4013868e002c00b815f00761af435d802d018e019c0398201004e04fc79d859f095e00940298012802f1d6410092de8017016401a802d005e005c0bc801b0056002c6ec401b825a01a2005c02d005e05e4063802b0d7a47cc096801300364884005401380be00b40638012802f017c016800f006a02f40af804d0a1a1aec015801700d100be01a838a805b01cc81d805100ce0014016815302be09ec13a82691d02367407084511ba20014033807300be030c75990610aba127474e897d10da39b2016cce108c61174754844d1d65009e03b8347089e00b409c817c8037031c91380550091005e01780270036005a022c047085e0112000c121000101e692e800080ef1cd4000400f801e0e1a03acf89000101ce172800080e30c6c000406f801e2962035c00f150101a6007821080cf2044000405f9e7a000202ec00f1595016e935800080b3485400040578a4a0002028c7050001013e37380008097003c5424047801e29fa022c00f14f1010e0078a968083003c547403f801e280201dc701000100ce00789bc8063003c54d40238a460002010c00f1aad007600e8934802f199c04f4013801e3892008c3db142100360078a92800b000400680050026004401180308023000400880050dce3b0c0ad926e802700040028349002200240068ec30a4a3d1c75d80331cfe0b2c009801719be056c0b3816d04ea373c0578d9b1c1e39ec07d810b038a05842528ec4802f00040198e7f0026004400482cb000a0034761852324da1804156845120fe3a9c24c8ec50076062476181d30392005a002c001001a010413a8e290002003c761804102b6373c0b68e0f038a003413a8ec71cf600cc73f80130042004400485250096114475d8eb109461714349803f000901060008033004200447618523050e180422880b0806700040068ec30a4609b41378cdf1d8e011423282ad1d4d008600780010932003476185231cfe008474d83870dc649ac30082750d5602c2010c0130022002416580611d86008408e811b0e7e0eec6e7815b02a2055c66f8d9b0742383a010cec303a2071c00bcdcf02ae383a009cec30cda03740b68e0e800b004400482cb1d86) (q (ReplayFast.packedGroup 4 0x1b400c83470016047c0058557000603f422291290fd629ac42689a680072cd453384cf0005002e020800d01fa010a000c00900da001400c800f0026002c0258011008201142ab8e351ee2130c1d98445000200ca008c347007d002e1a38eed001201b40028019001e0d1c1d68a371476289c2228557134e3fac8944009801e004c0028ac70012002c02383470fc5002e0238347077a008400884c30002243a004c0050026003c563806d068e00a400480fd00d50016007801b002a002c00b801b000a003c00a8347075a0a4200bc01b002a003c26c8017088a006c036807100b617cc00e801f000a009413d83f51cf900960038023016100760038023003601b40388015001e05b4194401b806e001200bc00500da0eb408140058062003c00a80410086133c002801509b1004e0118006801f015c0034009821e011a003c059000e019c006800700960024002806722d643c2003c07300be001c02e8009000a003c26e4007800e3d140048005000e01cc906805104f61a6a005c4d90009002600380670016279470880df00b2130c039805f1d66018c22d849d0ad63b3413d827504d23a0471780c3001208548f9801320c2157474e8f451cda071c8f1401380be031c260800f02963b2c74e8dd10a2e091a005c0590986001c033805f1d52) (ReplayFast.packedGroup 1 0xca003c03680030002013c03a8007004610c415a832b0071000e003815b0002013c195836f04d201e2000c34700de003c00280010012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29859 : (runProg 6 (evenMask 217) (s29859,get4 s29859 0) p29859).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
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
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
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
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h36 h44 h50 h64 h76 h84 h93 h100 h102 h107 h114 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s29859 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3760,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u76 Z797 76),(R (R Z5346 u50 50) u114 114),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R (R Z1654 u94 94) u128 128),Z6442,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u84 Z2701 84),Z7416,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4275,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1018 84),Z5614,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1919 u102 102),Z6737,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2885,(R (R Z7693 u28 28) u44 44),Z2885,Z2885⟩⟩,⟨⟨(R u1 Z398 1),Z4706,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1215 84),Z5820,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6863,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R Z3120 u128 128),Z7830,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R Z620 u29 29),(R (R Z5043 u50 50) u114 114),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u84 (R u76 Z1428 76) 84),Z6058,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨Z2451,Z7030,Z2451,Z2451⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3830,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z843 65),Z5381,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1701 65),Z6522,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2761,Z7469,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4447 u50 50) u114 114),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1077,(R (R Z5718 u102 102) u107 107),Z1077,Z1077⟩,⟨(R u7 Z1987 7),Z6774,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2926 u128 128),(R Z7739 u28 28),(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R Z462 u12 12),Z4936,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u57 Z1250 57),(R (R Z5842 u50 50) u114 114),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u76 Z2281 76),Z6884,(R u76 Z2281 76),(R u76 Z2281 76)⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨Z663,Z5203,Z663,Z663⟩,⟨(R u93 Z1490 93),Z6142,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2498,Z7145,Z2498,Z2498⟩,Z3548⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3875,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z915 u114 114),(R (R Z5406 u50 50) u114 114),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u36 Z1768 36),Z6610,(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨Z2833,(R Z7588 u28 28),Z2833,Z2833⟩⟩,⟨⟨(R u71 Z328 71),Z4570,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1126 u94 94),(R (R (R Z5755 u50 50) u107 107) u114 114),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2023 71),Z6811,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2962 121),(R Z7757 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z515 u12 12),Z4981,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1337 u94 94),(R (R Z5860 u50 50) u114 114),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R Z2345 u125 125),Z6900,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3352⟩,⟨⟨Z705,Z5245,Z705,Z705⟩,⟨Z1572,Z6270,Z1572,Z1572⟩,⟨Z2619,Z7195,Z2619,Z2619⟩,Z3653⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4083,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1002 84),Z5486,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u36 Z1830 36),(R Z6690 u44 44),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2860,Z7625,Z2860,Z2860⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4651 u50 50) u114 114),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1163 71),(R Z5795 u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2081 u100 100),(R (R Z6844 u28 28) u44 44),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u57 Z3034 57),Z7788,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u76 Z584 76),Z5018,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1381,(R Z5990 u28 28),Z1381,Z1381⟩,⟨Z2417,(R Z6995 u28 28),Z2417,Z2417⟩,Z3415⟩,⟨⟨(R u71 Z745 71),Z5297,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u93 Z1592 93),Z6370,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2657,(R Z7274 u44 44),Z2657,Z2657⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3801,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u76 Z801 76),(R Z5363 u102 102),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1659,Z6462,Z1659,Z1659⟩,⟨Z2731,Z7437,Z2731,Z2731⟩⟩,⟨⟨Z268,(R (R Z4292 u50 50) u114 114),Z268,Z268⟩,⟨(R u84 Z1022 84),Z5629,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1923,Z6743,Z1923,Z1923⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z7708 u44 44),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),Z4731,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1221 84),(R (R Z5825 u50 50) u114 114),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2180,Z6867,Z2180,Z2180⟩,⟨(R u126 Z3205 126),(R Z7843 u44 44),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z629,Z5047,Z629,Z629⟩,⟨(R u76 Z1432 76),Z6082,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2463,(R Z7072 u28 28),Z2463,Z2463⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3839,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z851 65),(R Z5385 u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1712,(R Z6542 u28 28),Z1712,Z1712⟩,⟨(R Z2769 u125 125),Z7481,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u7 Z315 7),Z4464,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u30 Z1090 30),(R Z5729 u102 102),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u7 Z1995 7),Z6785,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2939 57),(R (R Z7744 u28 28) u44 44),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z4946 u50 50) u114 114),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u121 Z1271 121),Z5848,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2295,Z6888,Z2295,Z2295⟩,Z3317⟩,⟨⟨Z679,Z5209,Z679,Z679⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z6178,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R Z2505 u128 128),Z7150,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3883,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z940 u20 20),Z5416,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1803,Z6626,Z1803,Z1803⟩,⟨Z2847,(R Z7592 u28 28),Z2847,Z2847⟩⟩,⟨⟨(R u71 Z332 71),(R Z4594 u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1132 7),(R (R Z5774 u50 50) u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u36 Z2041 36),Z6821,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7762 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u76 Z525 76),(R (R Z4985 u50 50) u114 114),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1341,Z5869,Z1341,Z1341⟩,⟨(R u126 Z2384 126),Z6925,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3372⟩,⟨⟨(R u7 Z714 7),Z5275,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1579 u29 29),(R Z6310 u28 28),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2634,Z7241,Z2634,Z2634⟩,Z3663⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4097 u50 50) u114 114),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1006 84),(R (R Z5495 u50 50) u114 114),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R (R u36 Z1839 36) u44 44),Z6706,(R (R u36 Z1839 36) u44 44),(R (R u36 Z1839 36) u44 44)⟩,⟨Z2865,(R Z7645 u28 28),Z2865,Z2865⟩⟩,⟨⟨(R u71 Z364 71),Z4667,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1171 71),(R Z5800 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2089 57),Z6848,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3055 121),(R Z7808 u44 44),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u76 Z588 76),(R Z5024 u107 107),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1388,Z6006,Z1388,Z1388⟩,⟨Z2426,(R Z7000 u28 28),Z2426,Z2426⟩,Z3425⟩,⟨⟨(R u71 Z751 71),(R (R Z5301 u50 50) u114 114),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1598,Z6390,Z1598,Z1598⟩,⟨Z2661,(R Z7288 u44 44),Z2661,Z2661⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3808,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z808,(R Z5373 u107 107),Z808,Z808⟩,⟨(R u1 Z1678 1),Z6486,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z7449 u28 28) u44 44),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z290,Z4311,Z290,Z290⟩,⟨(R Z1049 u29 29),Z5637,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1937,(R Z6754 u28 28),Z1937,Z1937⟩,⟨Z2910,Z7715,Z2910,Z2910⟩⟩,⟨⟨(R u65 Z430 65),(R Z4926 u102 102),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1225 84),Z5833,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2187,(R Z6874 u44 44),Z2187,Z2187⟩,⟨Z3231,(R Z7849 u44 44),Z3231,Z3231⟩⟩,⟨⟨(R u93 Z641 93),Z5053,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u76 Z1436 76),Z6098,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z7099,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3859,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z885 u20 20),Z5392,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u114 114),(R Z6558 u28 28),(R (R (R Z1759 u100 100) u102 102) u114 114),(R (R (R Z1759 u100 100) u102 102) u114 114)⟩,⟨(R u126 Z2807 126),Z7541,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4530 u50 50) u102 102) u114 114),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1109,(R (R (R Z5738 u50 50) u102 102) u114 114),Z1109,Z1109⟩,⟨(R u71 Z2010 71),Z6791,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2949 121),(R Z7749 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u76 Z481 76),Z4951,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5852,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6892,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3325⟩,⟨⟨Z687,Z5221,Z687,Z687⟩,⟨(R u62 (R u30 Z1516 30) 62),Z6202,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u57 Z2524 57),Z7156,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3923,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z950 84),(R (R (R Z5458 u50 50) u102 102) u114 114),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R Z1816 u100 100) u107 107),Z6642,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2852,(R Z7596 u28 28),Z2852,Z2852⟩⟩,⟨⟨(R u7 Z336 7),(R Z4615 u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1141 7),(R (R Z5778 u50 50) u114 114),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u36 Z2048 36),(R Z6829 u28 28),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u57 Z3020 57),(R Z7767 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z576 76),(R (R (R Z5006 u50 50) u102 102) u114 114),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R Z1363 u28 28),Z5954,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2401,(R Z6961 u28 28),Z2401,Z2401⟩,Z3380⟩,⟨⟨(R u7 Z722 7),(R Z5280 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u93 Z1583 93),Z6338,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2645,(R (R Z7253 u28 28) u44 44),Z2645,Z2645⟩,Z3671⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z4116,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R u84 Z1010 84),Z5502,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1879,(R Z6721 u28 28),Z1879,Z1879⟩,⟨Z2872,(R Z7650 u28 28),Z2872,Z2872⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4681 u50 50) u114 114),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1182,(R (R (R Z5805 u50 50) u107 107) u114 114),Z1182,Z1182⟩,⟨(R u121 Z2115 121),Z6854,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3071,(R Z7813 u44 44),Z3071,Z3071⟩⟩,⟨⟨(R u76 Z592 76),(R (R Z5030 u50 50) u114 114),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1392,Z6022,Z1392,Z1392⟩,⟨Z2431,(R Z7012 u44 44),Z2431,Z2431⟩,Z3441⟩,⟨⟨(R Z783 u12 12),Z5308,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u30 Z1609 30),(R Z6410 u28 28),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨Z2665,(R Z7355 u28 28),Z2665,Z2665⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3825,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z821 1),Z5377,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u65 Z1694 65),Z6506,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2748,Z7461,Z2748,Z2748⟩⟩,⟨⟨(R Z297 u102 102),Z4342,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u93 Z1064 93),(R (R Z5641 u50 50) u114 114),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z1977,(R Z6760 u44 44),Z1977,Z1977⟩,⟨Z2917,(R Z7734 u28 28),Z2917,Z2917⟩⟩,⟨⟨Z450,(R (R Z4931 u50 50) u114 114),Z450,Z450⟩,⟨Z1232,(R (R Z5838 u50 50) u114 114),Z1232,Z1232⟩,⟨Z2209,(R Z6879 u44 44),Z2209,Z2209⟩,Z3255⟩,⟨⟨Z653,(R Z5199 u107 107),Z653,Z653⟩,⟨(R u84 (R u76 Z1440 76) 84),Z6126,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨Z2487,(R Z7130 u28 28),Z2487,Z2487⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3863,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z901 84),Z5402,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R Z1763 u102 102) u114 114),(R Z6586 u44 44),(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨Z2826,(R Z7557 u44 44),Z2826,Z2826⟩⟩,⟨⟨(R u71 Z324 71),(R Z4555 u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1118,(R Z5748 u102 102),Z1118,Z1118⟩,⟨(R u71 Z2018 71),Z6804,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2955 121),(R Z7753 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z491,(R (R Z4960 u50 50) u114 114),Z491,Z491⟩,⟨(R u30 Z1305 30),(R (R Z5856 u50 50) u114 114),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2334,Z6896,Z2334,Z2334⟩,Z3337⟩,⟨⟨(R Z701 u94 94),Z5240,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1553,Z6242,Z1553,Z1553⟩,⟨(R u121 Z2548 121),Z7166,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3947,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z998 84),(R (R (R Z5475 u50 50) u107 107) u114 114),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u36 Z1822 36),Z6666,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2856,Z7613,Z2856,Z2856⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4628 u50 50) u114 114),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1148 7),(R Z5789 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2077 u100 100) u102 102),(R Z6835 u44 44),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u57 Z3030 57),Z7777,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u76 Z580 76),(R Z5011 u102 102),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1374,Z5974,Z1374,Z1374⟩,⟨Z2409,(R Z6982 u28 28),Z2409,Z2409⟩,Z3386⟩,⟨⟨(R u71 Z736 71),Z5291,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1588,Z6354,Z1588,Z1588⟩,⟨Z2651,Z7267,Z2651,Z2651⟩,Z3696⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4231 u50 50) u114 114),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1014 84),(R (R (R Z5602 u50 50) u102 102) u114 114),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1897,Z6726,Z1897,Z1897⟩,⟨Z2876,Z7686,Z2876,Z2876⟩⟩,⟨⟨Z387,(R (R Z4687 u50 50) u114 114),Z387,Z387⟩,⟨(R Z1207 u20 20),(R Z5814 u107 107),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u121 Z2128 121),(R Z6859 u44 44),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z7825,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z596 76),Z5037,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u76 Z1423 76),Z6042,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2443,Z7019,Z2443,Z2443⟩,Z3449⟩,⟨⟨(R u76 Z790 76),Z5326,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1638,Z6426,Z1638,Z1638⟩,⟨(R u36 Z2674 36),Z7389,(R u36 Z2674 36),(R u36 Z2674 36)⟩,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3762,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z798,Z5348,Z798,Z798⟩,⟨(R (R Z1655 u94 94) u128 128),Z6446,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u84 Z2710 84),Z7427,(R u84 Z2710 84),(R u84 Z2710 84)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4279 u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1019 84),(R Z5618 u107 107),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1920 u102 102),(R Z6738 u28 28),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2888,(R Z7696 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R u65 Z415 65),Z4713,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1217,Z5821,Z1217,Z1217⟩,⟨Z2164,Z6864,Z2164,Z2164⟩,⟨Z3121,Z7832,Z3121,Z3121⟩⟩,⟨⟨Z621,(R (R Z5044 u50 50) u114 114),Z621,Z621⟩,⟨(R u84 Z1429 84),(R Z6062 u28 28),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2452 u107 107),Z7045,(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3475⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3831,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z845 65),(R Z5382 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1703 65),Z6526,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2764,(R Z7470 u44 44),Z2764,Z2764⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4448 u50 50) u114 114),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1079,(R (R (R (R Z5719 u50 50) u102 102) u107 107) u114 114),Z1079,Z1079⟩,⟨(R u7 Z1990 7),(R Z6775 u44 44),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2928 u128 128),(R Z7741 u28 28),(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u76 Z467 76),Z4939,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u121 Z1265 121),Z5844,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u76 Z2284 76),Z6885,(R u76 Z2284 76),(R u76 Z2284 76)⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u30 Z664 30),Z5204,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z6154 u44 44),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R Z2501 u128 128),Z7147,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3880,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z917,(R (R Z5407 u50 50) u114 114),Z917,Z917⟩,⟨(R u36 Z1770 36),(R Z6614 u44 44),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2834,(R Z7589 u28 28),Z2834,Z2834⟩⟩,⟨⟨(R u71 Z329 71),Z4583,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1127 u94 94),(R Z5756 u107 107),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2030,Z6813,Z2030,Z2030⟩,⟨(R u121 Z2963 121),(R (R Z7759 u28 28) u44 44),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4982 u107 107),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1338,(R (R Z5861 u50 50) u114 114),Z1338,Z1338⟩,⟨(R Z2346 u125 125),Z6910,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3353⟩,⟨⟨(R u7 Z707 7),Z5246,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1574 u29 29),Z6294,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2620,Z7200,Z2620,Z2620⟩,Z3656⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4086 u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1003 84),(R (R Z5488 u50 50) u114 114),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u36 Z1831 36),(R Z6694 u44 44),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2862,Z7630,Z2862,Z2862⟩⟩,⟨⟨(R u71 Z361 71),Z4654,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1165 71),(R (R (R Z5796 u50 50) u107 107) u114 114),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2082 u100 100) u102 102),(R Z6845 u28 28),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R u121 Z3045 121),Z7798,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u76 Z585 76),Z5020,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1384,Z5994,Z1384,Z1384⟩,⟨Z2423,(R Z6996 u28 28),Z2423,Z2423⟩,Z3417⟩,⟨⟨(R u71 Z746 71),(R (R Z5298 u50 50) u114 114),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u93 Z1594 93),Z6374,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2658,Z7275,Z2658,Z2658⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3803,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u76 Z802 76),(R (R (R Z5367 u50 50) u102 102) u114 114),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u1 Z1663 1),Z6466,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2735,(R Z7445 u28 28),Z2735,Z2735⟩⟩,⟨⟨Z269,Z4294,Z269,Z269⟩,⟨Z1023,Z5630,Z1023,Z1023⟩,⟨Z1925,(R Z6744 u44 44),Z1925,Z1925⟩,⟨(R (R Z2904 u54 54) u64 64),Z7709,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),Z4921,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1222,(R (R Z5826 u50 50) u114 114),Z1222,Z1222⟩,⟨Z2183,Z6868,Z2183,Z2183⟩,⟨(R u126 Z3207 126),(R Z7844 u44 44),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u93 Z631 93),Z5048,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1433,(R Z6086 u44 44),Z1433,Z1433⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z7077,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3840,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z854 65),(R Z5387 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u36 Z1713 36),(R Z6546 u28 28),(R u36 Z1713 36),(R u36 Z1713 36)⟩,⟨(R Z2770 u125 125),(R Z7491 u28 28),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4518 u102 102) u107 107),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1103,(R Z5730 u102 102),Z1103,Z1103⟩,⟨(R u7 Z1996 7),Z6786,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2940 57),(R Z7745 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u76 Z478 76),Z4947,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5849,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2310,Z6889,Z2310,Z2310⟩,Z3319⟩,⟨⟨Z680,(R Z5213 u107 107),Z680,Z680⟩,⟨(R (R u93 Z1499 93) u125 125),Z6182,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R Z2506 u128 128),Z7153,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3606⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3884,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z942 u20 20),(R (R Z5437 u50 50) u114 114),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R Z1813 u100 100) u107 107),Z6630,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2848,(R (R Z7593 u28 28) u44 44),Z2848,Z2848⟩⟩,⟨⟨(R u71 Z333 71),(R Z4602 u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1135 7),(R (R Z5775 u50 50) u114 114),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u36 Z2042 36),Z6822,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z7763 u28 28) u44 44),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R Z545 u107 107),Z4986,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1355,Z5870,Z1355,Z1355⟩,⟨(R u126 Z2386 126),(R Z6936 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3373⟩,⟨⟨(R u7 Z716 7),(R Z5277 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u93 Z1580 93),Z6318,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2640,(R Z7249 u28 28),Z2640,Z2640⟩,Z3665⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4099 u50 50) u114 114),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1007 84),(R (R Z5496 u50 50) u114 114),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R u36 Z1842 36) u44 44),Z6710,(R (R u36 Z1842 36) u44 44),(R (R u36 Z1842 36) u44 44)⟩,⟨Z2866,(R Z7647 u28 28),Z2866,Z2866⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4674 u50 50) u114 114),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1172 71),(R (R (R Z5802 u50 50) u107 107) u114 114),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2095 57),Z6849,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3057 121),Z7810,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u76 Z589 76),(R Z5026 u107 107),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1389,Z6010,Z1389,Z1389⟩,⟨Z2427,Z7002,Z2427,Z2427⟩,Z3427⟩,⟨⟨Z758,(R (R Z5302 u50 50) u114 114),Z758,Z758⟩,⟨Z1604,Z6394,Z1604,Z1604⟩,⟨Z2662,(R Z7297 u28 28),Z2662,Z2662⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3818,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z811,Z5374,Z811,Z811⟩,⟨Z1680,(R Z6494 u28 28),Z1680,Z1680⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7451 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z294,Z4330,Z294,Z294⟩,⟨(R u93 Z1051 93),(R (R Z5638 u50 50) u114 114),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6756,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2911,Z7716,Z2911,Z2911⟩⟩,⟨⟨(R u65 Z431 65),Z4927,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1226 84),Z5835,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2188,Z6876,Z2188,Z2188⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u93 Z644 93),Z5055,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u84 (R u76 Z1437 76) 84),Z6102,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨Z2481,Z7102,Z2481,Z2481⟩,Z3506⟩⟩,⟨⟨⟨Z35,Z3860,Z35,Z35⟩,⟨(R (R Z887 u20 20) u50 50),Z5394,(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z6562 u28 28),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u126 Z2813 126),Z7547,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4531 u50 50) u102 102) u114 114),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1112,(R (R (R Z5740 u50 50) u102 102) u114 114),Z1112,Z1112⟩,⟨(R u71 Z2012 71),(R Z6796 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2951 121),(R (R Z7750 u28 28) u44 44),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u76 Z482 76),Z4953,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R Z5853 u50 50) u114 114),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6893,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3326⟩,⟨⟨Z689,Z5237,Z689,Z689⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z6218 u44 44),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u57 Z2525 57),(R Z7163 u44 44),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3627⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3931 u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z952 84),(R Z5462 u102 102),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1817 u107 107),Z6646,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2853,Z7607,Z2853,Z2853⟩⟩,⟨⟨(R u7 Z337 7),(R Z4618 u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1143 7),Z5782,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2054,Z6831,Z2054,Z2054⟩,⟨(R u57 Z3021 57),(R Z7768 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z577 76),(R Z5007 u102 102),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R Z1364 u28 28),Z5958,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2402,Z6964,Z2402,Z2402⟩,Z3382⟩,⟨⟨(R u7 Z723 7),(R Z5283 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1584,Z6342,Z1584,Z1584⟩,⟨Z2646,(R Z7255 u28 28),Z2646,Z2646⟩,Z3672⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z4119,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R u84 Z1011 84),Z5506,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1883,Z6723,Z1883,Z1883⟩,⟨Z2873,Z7668,Z2873,Z2873⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4683 u50 50) u114 114),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1198,(R (R (R Z5806 u50 50) u107 107) u114 114),Z1198,Z1198⟩,⟨(R u121 Z2117 121),Z6856,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z7815,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z593 76),Z5031,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1393,Z6026,Z1393,Z1393⟩,⟨Z2435,Z7014,Z2435,Z2435⟩,Z3443⟩,⟨⟨(R u76 Z785 76),Z5312,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1614,Z6414,Z1614,Z1614⟩,⟨Z2666,Z7375,Z2666,Z2666⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3826,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z823 1),Z5378,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1695 65),Z6510,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2749,Z7463,Z2749,Z2749⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4347 u50 50) u114 114),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u93 Z1067 93),(R (R Z5642 u50 50) u114 114),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u7 Z1981 7),Z6762,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2920,(R Z7736 u28 28),Z2920,Z2920⟩⟩,⟨⟨Z459,Z4932,Z459,Z459⟩,⟨Z1235,(R (R Z5839 u50 50) u114 114),Z1235,Z1235⟩,⟨(R Z2210 u44 44),(R Z6880 u44 44),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3256⟩,⟨⟨Z654,Z5200,Z654,Z654⟩,⟨(R u93 Z1484 93),(R Z6130 u28 28),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2489,(R Z7132 u28 28),Z2489,Z2489⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3864,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z902 84),(R (R Z5403 u50 50) u114 114),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R (R Z1764 u100 100) u102 102) u114 114),Z6594,(R (R (R Z1764 u100 100) u102 102) u114 114),(R (R (R Z1764 u100 100) u102 102) u114 114)⟩,⟨Z2827,Z7559,Z2827,Z2827⟩⟩,⟨⟨(R u71 Z325 71),Z4559,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1121,(R Z5749 u102 102),Z1121,Z1121⟩,⟨(R u71 Z2019 71),Z6805,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2956 121),(R Z7754 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z493,Z4961,Z493,Z493⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5857 u50 50) u114 114),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2336,(R Z6897 u44 44),Z2336,Z2336⟩,Z3339⟩,⟨⟨(R Z702 u94 94),(R (R Z5241 u50 50) u114 114),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1558,Z6246,Z1558,Z1558⟩,⟨(R u121 Z2550 121),(R Z7167 u44 44),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3647⟩⟩,⟨⟨⟨Z88,Z3955,Z88,Z88⟩,⟨(R u84 Z999 84),(R Z5479 u107 107),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u36 Z1824 36),Z6670,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2857,(R Z7614 u44 44),Z2857,Z2857⟩⟩,⟨⟨(R u7 Z341 7),Z4643,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1149 7),(R (R (R Z5790 u50 50) u107 107) u114 114),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2078 u100 100) u102 102),(R Z6840 u28 28),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u57 Z3031 57),(R Z7778 u44 44),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u76 Z581 76),(R Z5012 u107 107),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1375,Z5978,Z1375,Z1375⟩,⟨Z2411,Z6985,Z2411,Z2411⟩,Z3388⟩,⟨⟨(R u71 Z739 71),(R (R Z5292 u50 50) u114 114),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1589,Z6358,Z1589,Z1589⟩,⟨Z2652,(R Z7268 u44 44),Z2652,Z2652⟩,Z3707⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4232 u50 50) u114 114),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1015 84),(R Z5606 u102 102),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1908,(R Z6727 u44 44),Z1908,Z1908⟩,⟨Z2877,(R Z7689 u28 28),Z2877,Z2877⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4688 u50 50) u114 114),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1210,(R Z5815 u107 107),Z1210,Z1210⟩,⟨Z2136,Z6860,Z2136,Z2136⟩,⟨Z3105,(R Z7827 u44 44),Z3105,Z3105⟩⟩,⟨⟨(R u76 Z597 76),Z5040,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u84 Z1425 84),Z6046,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R Z2448 u107 107),Z7020,(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3469⟩,⟨⟨Z794,Z5342,Z794,Z794⟩,⟨Z1640,Z6430,Z1640,Z1640⟩,⟨(R u36 Z2683 36),Z7404,(R u36 Z2683 36),(R u36 Z2683 36)⟩,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3763,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z799,Z5350,Z799,Z799⟩,⟨(R (R Z1656 u94 94) u128 128),Z6450,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R (R Z2713 u100 100) u114 114),(R Z7434 u28 28),(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4289 u50 50) u114 114),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1020 84),(R (R (R Z5619 u50 50) u107 107) u114 114),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R Z1921 u102 102),Z6740,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨Z2897,Z7698,Z2897,Z2897⟩⟩,⟨⟨(R u65 Z418 65),Z4715,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1219 84),(R (R Z5823 u50 50) u114 114),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2175,(R Z6865 u44 44),Z2175,Z2175⟩,⟨(R Z3123 u128 128),Z7834,(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨(R Z625 u29 29),(R (R Z5045 u50 50) u114 114),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u76 Z1430 76),Z6070,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2453 u107 107),Z7048,(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3835,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z847 65),(R Z5383 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1704 65),Z6530,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2766 u125 125),Z7471,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u7 Z312 7),Z4450,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1082,(R (R Z5723 u102 102) u107 107),Z1082,Z1082⟩,⟨(R u7 Z1992 7),Z6777,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2929 u128 128),(R Z7742 u28 28),(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨(R u76 Z469 76),Z4942,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u121 (R u93 Z1268 93) 121),Z5846,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R u76 Z2287 76),Z6886,(R u76 Z2287 76),(R u76 Z2287 76)⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u30 Z666 30),Z5206,(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),Z6162,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R Z2503 u128 128),(R Z7148 u44 44),(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3881,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z935,Z5409,Z935,Z935⟩,⟨(R u36 Z1773 36),Z6618,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2836,(R Z7590 u28 28),Z2836,Z2836⟩⟩,⟨⟨(R u71 Z330 71),Z4587,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1128 u94 94),(R (R Z5762 u50 50) u114 114),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u36 Z2035 36),(R Z6814 u44 44),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7760 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z519,Z4983,Z519,Z519⟩,⟨(R Z1339 u94 94),(R (R Z5862 u50 50) u114 114),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u126 Z2377 126),Z6920,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3355⟩,⟨⟨(R u7 Z710 7),(R (R Z5271 u50 50) u114 114),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1577 u29 29),Z6298,(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨Z2623,(R Z7217 u28 28),Z2623,Z2623⟩,Z3658⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4087 u107 107),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1004 84),Z5489,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u36 Z1834 36),(R Z6698 u44 44),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2863,Z7636,Z2863,Z2863⟩⟩,⟨⟨(R u71 Z362 71),Z4662,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1167 71),(R Z5798 u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2083,(R Z6846 u28 28),Z2083,Z2083⟩,⟨(R u121 Z3046 121),(R Z7799 u44 44),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z586 76),(R Z5021 u107 107),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1385,Z5998,Z1385,Z1385⟩,⟨Z2424,(R (R Z6997 u28 28) u44 44),Z2424,Z2424⟩,Z3422⟩,⟨⟨(R u71 Z748 71),(R (R Z5299 u50 50) u114 114),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u93 Z1595 93),Z6382,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2659,Z7276,Z2659,Z2659⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3805,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u76 Z803 76),(R Z5368 u102 102),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u1 Z1666 1),(R Z6478 u44 44),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2738,(R Z7446 u28 28),Z2738,Z2738⟩⟩,⟨⟨Z270,Z4307,Z270,Z270⟩,⟨(R Z1044 u29 29),Z5631,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1928,Z6745,Z1928,Z1928⟩,⟨Z2905,Z7713,Z2905,Z2905⟩⟩,⟨⟨(R u65 Z427 65),Z4922,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1223,(R (R Z5827 u50 50) u114 114),Z1223,Z1223⟩,⟨Z2185,(R Z6870 u44 44),Z2185,Z2185⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R Z7845 u44 44),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨Z632,Z5050,Z632,Z632⟩,⟨(R u84 (R u76 Z1434 76) 84),Z6090,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z7090,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3854,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z856 65),(R Z5389 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u36 Z1714 36),(R Z6550 u28 28),(R u36 Z1714 36),(R u36 Z1714 36)⟩,⟨(R Z2771 u125 125),(R Z7526 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4519 u102 102) u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1105,(R (R (R Z5732 u50 50) u102 102) u114 114),Z1105,Z1105⟩,⟨(R u7 Z1997 7),Z6788,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2945 57),(R Z7746 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z479 76),Z4948,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u121 Z1276 121),Z5850,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6890,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3321⟩,⟨⟨Z682,Z5214,Z682,Z682⟩,⟨(R u62 (R u30 Z1513 30) 62),Z6190,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2507,(R Z7154 u44 44),Z2507,Z2507⟩,Z3609⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3885,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z943,(R (R Z5455 u102 102) u107 107),Z943,Z943⟩,⟨(R Z1814 u100 100),Z6634,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2849,(R Z7594 u28 28),Z2849,Z2849⟩⟩,⟨⟨Z334,(R Z4610 u107 107),Z334,Z334⟩,⟨(R u7 Z1137 7),(R (R Z5776 u50 50) u114 114),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2044,Z6824,Z2044,Z2044⟩,⟨Z3018,(R (R Z7764 u28 28) u44 44),Z3018,Z3018⟩⟩,⟨⟨(R u76 Z573 76),Z4987,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1358,Z5871,Z1358,Z1358⟩,⟨(R u126 Z2390 126),Z6939,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3375⟩,⟨⟨(R u7 Z719 7),(R Z5278 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u93 Z1581 93),Z6322,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2642,(R Z7250 u28 28),Z2642,Z2642⟩,Z3668⟩⟩,⟨⟨⟨Z141,Z4102,Z141,Z141⟩,⟨(R u84 Z1008 84),(R (R Z5497 u50 50) u114 114),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R u36 Z1843 36) u44 44),Z6713,(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,⟨Z2868,(R (R Z7648 u28 28) u44 44),Z2868,Z2868⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4675 u50 50) u114 114),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1174 71),(R (R (R Z5803 u50 50) u107 107) u114 114),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2097 57),Z6851,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z3059 121),Z7811,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 Z590 76),(R Z5027 u107 107),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1390,(R Z6014 u44 44),Z1390,Z1390⟩,⟨Z2429,Z7004,Z2429,Z2429⟩,Z3428⟩,⟨⟨(R Z779 u12 12),Z5304,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1606,Z6398,Z1606,Z1606⟩,⟨Z2663,Z7300,Z2663,Z2663⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3823,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z814 1),Z5375,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1689 65),Z6498,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7452 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4334 u107 107),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u93 Z1054 93),(R (R Z5639 u50 50) u114 114),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6757,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2914,(R Z7723 u44 44),Z2914,Z2914⟩⟩,⟨⟨Z436,(R Z4928 u107 107),Z436,Z436⟩,⟨(R u84 Z1227 84),Z5836,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2204,Z6877,Z2204,Z2204⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z647,Z5195,Z647,Z647⟩,⟨(R u84 Z1438 84),Z6114,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2482,Z7120,Z2482,Z2482⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3861,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z891 84),Z5396,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R (R Z1761 u100 100) u102 102) u114 114),(R Z6566 u28 28),(R (R (R Z1761 u100 100) u102 102) u114 114),(R (R (R Z1761 u100 100) u102 102) u114 114)⟩,⟨(R (R Z2821 u102 102) u114 114),(R Z7548 u44 44),(R (R Z2821 u102 102) u114 114),(R (R Z2821 u102 102) u114 114)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4547 u102 102),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1114,(R (R (R Z5741 u50 50) u102 102) u114 114),Z1114,Z1114⟩,⟨(R u71 Z2013 71),Z6798,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2952 121),(R Z7751 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z483,Z4956,Z483,Z483⟩,⟨Z1288,(R (R Z5854 u50 50) u114 114),Z1288,Z1288⟩,⟨Z2330,Z6894,Z2330,Z2330⟩,Z3328⟩,⟨⟨Z693,(R Z5238 u107 107),Z693,Z693⟩,⟨(R u62 (R u30 Z1519 30) 62),Z6222,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u121 Z2544 121),Z7164,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3935,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z969,(R (R Z5467 u50 50) u114 114),Z969,Z969⟩,⟨(R u36 Z1819 36),Z6650,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2854,(R Z7608 u44 44),Z2854,Z2854⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4625 u50 50) u114 114),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1145 7),Z5783,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2064,Z6832,Z2064,Z2064⟩,⟨(R u57 Z3022 57),Z7769,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z578 76),(R Z5009 u102 102),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1372,Z5962,Z1372,Z1372⟩,⟨Z2404,Z6966,Z2404,Z2404⟩,Z3384⟩,⟨⟨(R u7 Z725 7),(R (R Z5286 u50 50) u114 114),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1585,Z6346,Z1585,Z1585⟩,⟨Z2647,(R Z7256 u28 28),Z2647,Z2647⟩,Z3675⟩⟩,⟨⟨⟨Z194,(R Z4218 u107 107),Z194,Z194⟩,⟨(R u84 Z1012 84),Z5508,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1893,Z6724,Z1893,Z1893⟩,⟨Z2874,Z7679,Z2874,Z2874⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4684 u50 50) u114 114),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1203 u20 20),(R Z5811 u107 107),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 Z2119 121),Z6857,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7819 u44 44),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z594 76),Z5035,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1421,Z6030,Z1421,Z1421⟩,⟨Z2437,Z7017,Z2437,Z2437⟩,Z3445⟩,⟨⟨Z787,Z5317,Z787,Z787⟩,⟨(R u30 Z1620 30),Z6418,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2671,Z7378,Z2671,Z2671⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3827,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z827 1),Z5379,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u65 Z1698 65),Z6514,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2755,Z7465,Z2755,Z2755⟩⟩,⟨⟨(R u7 Z304 7),Z4350,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1072,Z5648,Z1072,Z1072⟩,⟨(R u7 Z1984 7),Z6771,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2923,(R (R Z7737 u28 28) u44 44),Z2923,Z2923⟩⟩,⟨⟨Z460,Z4933,Z460,Z460⟩,⟨(R u57 Z1239 57),(R (R Z5840 u50 50) u114 114),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2212 u44 44),Z6881,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3257⟩,⟨⟨(R u30 Z655 30),Z5201,(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u93 Z1485 93),Z6134,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2491,(R (R Z7133 u28 28) u44 44),Z2491,Z2491⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3866,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z904 84),(R (R Z5404 u50 50) u114 114),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1765,Z6602,Z1765,Z1765⟩,⟨Z2829,(R Z7568 u28 28),Z2829,Z2829⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4566 u50 50) u114 114),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1123 u94 94),(R Z5750 u102 102),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2021 71),(R Z6808 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2957 121),(R (R Z7755 u28 28) u44 44),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z512,Z4963,Z512,Z512⟩,⟨Z1322,(R (R Z5858 u50 50) u114 114),Z1322,Z1322⟩,⟨(R Z2342 u125 125),Z6898,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3341⟩,⟨⟨(R Z703 u94 94),Z5242,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1560,Z6250,Z1560,Z1560⟩,⟨(R u121 Z2551 121),(R Z7168 u44 44),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3649⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3967,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1000 84),(R Z5480 u107 107),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u36 Z1825 36),(R Z6674 u44 44),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2858,Z7615,Z2858,Z2858⟩⟩,⟨⟨(R u7 Z342 7),Z4647,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1158 71),(R Z5793 u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z6841 u28 28),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u57 Z3032 57),Z7780,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z582 76),(R (R Z5015 u50 50) u114 114),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1378,Z5982,Z1378,Z1378⟩,⟨Z2412,(R Z6993 u28 28),Z2412,Z2412⟩,Z3390⟩,⟨⟨(R u71 Z740 71),Z5293,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u93 Z1590 93),(R Z6362 u28 28),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2655,Z7270,Z2655,Z2655⟩,Z3708⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4247,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1016 84),(R Z5608 u107 107),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1909,Z6729,Z1909,Z1909⟩,⟨Z2878,(R Z7690 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4689 u50 50) u114 114),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1212,(R Z5816 u107 107),Z1212,Z1212⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6861,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3117,(R Z7828 u44 44),Z3117,Z3117⟩⟩,⟨⟨(R u76 Z598 76),Z5041,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u76 Z1426 76),Z6050,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R Z2449 u107 107),Z7028,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3470⟩,⟨⟨(R u76 Z795 76),Z5344,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1649,(R Z6434 u44 44),Z1649,Z1649⟩,⟨Z2697,(R Z7413 u28 28),Z2697,Z2697⟩,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3786,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z800,Z5351,Z800,Z800⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z6454 u28 28),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2719,Z7436,Z2719,Z2719⟩⟩,⟨⟨Z247,(R (R Z4291 u50 50) u114 114),Z247,Z247⟩,⟨(R u84 Z1021 84),(R (R Z5626 u50 50) u114 114),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R Z1922 u102 102),Z6741,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z2899 u54 54) u64 64),Z7707,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),Z4723,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1220 84),(R (R Z5824 u50 50) u114 114),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2177,Z6866,Z2177,Z2177⟩,⟨(R u126 Z3204 126),Z7835,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u93 Z628 93),(R (R Z5046 u50 50) u114 114),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u84 Z1431 84),Z6074,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2454,(R Z7058 u28 28),Z2454,Z2454⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3837,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z849 65),(R (R (R Z5384 u50 50) u107 107) u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1706,(R Z6538 u28 28),Z1706,Z1706⟩,⟨(R Z2767 u125 125),Z7472,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u7 Z314 7),Z4462,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1088,(R (R (R Z5726 u50 50) u102 102) u114 114),Z1088,Z1088⟩,⟨(R u7 Z1993 7),(R Z6783 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2930 u128 128),(R Z7743 u28 28),(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4943 u107 107),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u121 Z1270 121),Z5847,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2289 u100 100) u107 107),Z6887,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,(R Z3263 u125 125)⟩,⟨⟨(R u30 Z669 30),Z5207,(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z6174,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R Z2504 u128 128),Z7149,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3882,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z938 u20 20),Z5411,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1791,Z6622,Z1791,Z1791⟩,⟨Z2839,(R Z7591 u28 28),Z2839,Z2839⟩⟩,⟨⟨(R u71 Z331 71),(R Z4591 u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1129,(R (R Z5768 u50 50) u114 114),Z1129,Z1129⟩,⟨(R u36 Z2036 36),Z6816,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7761 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u76 Z522 76),Z4984,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R Z1340 u94 94),Z5864,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u126 Z2380 126),(R Z6922 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3357⟩,⟨⟨(R u7 Z713 7),Z5273,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1578,Z6306,Z1578,Z1578⟩,⟨Z2632,Z7220,Z2632,Z2632⟩,Z3661⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4095,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1005 84),(R (R Z5494 u50 50) u114 114),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u36 Z1837 36),Z6702,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2864,(R Z7644 u28 28),Z2864,Z2864⟩⟩,⟨⟨(R u71 Z363 71),Z4666,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1169 71),(R Z5799 u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2086 57),(R Z6847 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3048 121),Z7801,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z587 76),(R (R (R Z5023 u50 50) u107 107) u114 114),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1387,Z6002,Z1387,Z1387⟩,⟨Z2425,(R Z6999 u28 28),Z2425,Z2425⟩,Z3424⟩,⟨⟨(R u71 Z749 71),(R (R Z5300 u50 50) u114 114),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1597,(R Z6386 u44 44),Z1597,Z1597⟩,⟨Z2660,(R Z7283 u44 44),Z2660,Z2660⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3806,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z804,(R Z5370 u102 102),Z804,Z804⟩,⟨(R u1 Z1672 1),Z6482,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7448 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z287,Z4308,Z287,Z287⟩,⟨Z1046,(R (R Z5632 u50 50) u114 114),Z1046,Z1046⟩,⟨Z1931,Z6746,Z1931,Z1931⟩,⟨Z2907,(R Z7714 u44 44),Z2907,Z2907⟩⟩,⟨⟨(R u65 Z428 65),Z4924,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1224,Z5832,Z1224,Z1224⟩,⟨Z2186,Z6872,Z2186,Z2186⟩,⟨Z3211,Z7847,Z3211,Z3211⟩⟩,⟨⟨(R u93 Z635 93),Z5052,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u84 Z1435 84),Z6094,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z7097 u28 28),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3858,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z864,(R (R Z5391 u50 50) u114 114),Z864,Z864⟩,⟨(R u36 Z1723 36),(R (R Z6554 u28 28) u44 44),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u126 Z2800 126),(R (R Z7527 u28 28) u44 44),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4523 u102 102),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1108,(R Z5736 u102 102),Z1108,Z1108⟩,⟨(R u71 Z2007 71),(R Z6789 u44 44),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7747 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u76 Z480 76),Z4950,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u121 Z1277 121),Z5851,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6891 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3323⟩,⟨⟨Z685,(R (R Z5216 u50 50) u114 114),Z685,Z685⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z6194 u28 28),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u57 Z2518 57),Z7155,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3611⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3915,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z948 84),(R Z5456 u102 102),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z6638 u44 44),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2850,(R Z7595 u28 28),Z2850,Z2850⟩⟩,⟨⟨(R u7 Z335 7),(R Z4614 u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1139 7),(R (R Z5777 u50 50) u114 114),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u36 Z2047 36),(R Z6825 u44 44),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u57 Z3019 57),(R (R Z7765 u28 28) u44 44),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u76 Z574 76),Z4989,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1361,Z5872,Z1361,Z1361⟩,⟨(R u126 Z2393 126),Z6954,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3376⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5279 u50 50) u107 107) u114 114),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u93 Z1582 93),(R Z6334 u44 44),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2644,(R Z7252 u28 28),Z2644,Z2644⟩,Z3670⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4115,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u84 Z1009 84),(R (R Z5498 u50 50) u114 114),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1871,Z6715,Z1871,Z1871⟩,⟨Z2869,(R Z7649 u28 28),Z2869,Z2869⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4679 u50 50) u114 114),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1175 71),(R (R (R Z5804 u50 50) u107 107) u114 114),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2099 57),(R Z6852 u44 44),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R Z3069 u107 107),(R Z7812 u44 44),(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R u76 Z591 76),(R Z5028 u107 107),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1391,Z6018,Z1391,Z1391⟩,⟨Z2430,Z7009,Z2430,Z2430⟩,Z3430⟩,⟨⟨(R Z780 u12 12),Z5306,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u30 Z1608 30),Z6406,(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2664,(R Z7322 u28 28),Z2664,Z2664⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3824,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u1 Z817 1),(R (R Z5376 u50 50) u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1692 65),Z6502,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2745 u61 61),Z7454,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4335 u107 107),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u93 Z1058 93),(R (R Z5640 u50 50) u114 114),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6759,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2916,(R Z7728 u44 44),Z2916,Z2916⟩⟩,⟨⟨Z440,Z4929,Z440,Z440⟩,⟨Z1228,Z5837,Z1228,Z1228⟩,⟨Z2207,(R Z6878 u44 44),Z2207,Z2207⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z652,Z5198,Z652,Z652⟩,⟨(R u76 Z1439 76),Z6118,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2485,Z7123,Z2485,Z2485⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3862,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z892 84),(R (R Z5397 u50 50) u114 114),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R Z1762 u100 100) u114 114),Z6570,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2825,Z7549,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z322 71),(R Z4554 u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1115,(R (R (R Z5742 u50 50) u102 102) u114 114),Z1115,Z1115⟩,⟨(R u71 Z2016 71),Z6801,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2953 121),(R Z7752 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z485,(R Z4957 u107 107),Z485,Z485⟩,⟨(R u30 Z1294 30),(R (R Z5855 u50 50) u114 114),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2332,Z6895,Z2332,Z2332⟩,Z3335⟩,⟨⟨(R Z699 u94 94),Z5239,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u62 (R u30 Z1520 30) 62),Z6226,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u121 Z2547 121),Z7165,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3939 u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z997 84),(R Z5474 u107 107),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u36 Z1821 36),Z6662,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2855,Z7609,Z2855,Z2855⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4627 u50 50) u114 114),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1146 7),Z5785,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2076,Z6834,Z2076,Z2076⟩,⟨(R u57 Z3029 57),Z7774,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u76 Z579 76),(R Z5010 u102 102),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1373,Z5970,Z1373,Z1373⟩,⟨Z2407,Z6975,Z2407,Z2407⟩,Z3385⟩,⟨⟨(R u71 Z733 71),Z5287,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1586,Z6350,Z1586,Z1586⟩,⟨Z2649,Z7265,Z2649,Z2649⟩,Z3677⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4229 u50 50) u114 114),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1013 84),(R Z5600 u102 102),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1894,Z6725,Z1894,Z1894⟩,⟨Z2875,Z7680,Z2875,Z2875⟩⟩,⟨⟨Z386,(R (R Z4686 u50 50) u114 114),Z386,Z386⟩,⟨(R Z1205 u20 20),(R Z5812 u107 107),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u121 Z2126 121),Z6858,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z7823 u44 44),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z595 76),(R (R Z5036 u50 50) u114 114),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u84 Z1422 84),Z6038,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2441,(R Z7018 u44 44),Z2441,Z2441⟩,Z3446⟩,⟨⟨Z788,(R (R Z5321 u50 50) u114 114),Z788,Z788⟩,⟨Z1637,Z6422,Z1637,Z1637⟩,⟨(R u36 Z2672 36),Z7381,(R u36 Z2672 36),(R u36 Z2672 36)⟩,Z3753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3829,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z840 65),Z5380,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1700 65),(R Z6518 u44 44),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2757,Z7466,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4445 u50 50) u114 114),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1076,(R (R Z5717 u102 102) u107 107),Z1076,Z1076⟩,⟨(R u7 Z1986 7),Z6772,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2925 u128 128),(R Z7738 u28 28),(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨(R Z461 u12 12),Z4935,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u57 Z1244 57),(R (R Z5841 u50 50) u114 114),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2280,Z6883,Z2280,Z2280⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨Z657,(R (R Z5202 u50 50) u114 114),Z657,Z657⟩,⟨(R u93 Z1487 93),Z6138,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2495,Z7140,Z2495,Z2495⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3868,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z907,(R (R Z5405 u50 50) u114 114),Z907,Z907⟩,⟨(R u36 Z1767 36),Z6606,(R u36 Z1767 36),(R u36 Z1767 36)⟩,⟨Z2830,(R Z7578 u28 28),Z2830,Z2830⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4567 u50 50) u114 114),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1124 u94 94),(R Z5752 u102 102),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2022 71),Z6810,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2961 121),(R Z7756 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z514 u12 12),Z4965,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1336 u94 94),(R (R Z5859 u50 50) u114 114),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R Z2344 u125 125),Z6899,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3351⟩,⟨⟨(R Z704 u94 94),Z5243,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1571,Z6262,Z1571,Z1571⟩,⟨Z2613,Z7170,Z2613,Z2613⟩,Z3651⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4079 u102 102),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1001 84),(R (R Z5482 u50 50) u114 114),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u36 Z1828 36),Z6682,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2859,(R Z7623 u44 44),Z2859,Z2859⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4650 u50 50) u114 114),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1161 71),(R Z5794 u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2080 u102 102),(R Z6843 u28 28),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u57 Z3033 57),(R Z7787 u44 44),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z583 76),Z5016,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1379,Z5986,Z1379,Z1379⟩,⟨Z2413,(R Z6994 u28 28),Z2413,Z2413⟩,Z3413⟩,⟨⟨(R u71 Z742 71),Z5296,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u93 Z1591 93),Z6366,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2656,Z7273,Z2656,Z2656⟩,Z3710⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4271 u102 102),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1017 84),(R (R Z5611 u50 50) u114 114),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1914,Z6733,Z1914,Z1914⟩,⟨Z2884,(R Z7692 u28 28),Z2884,Z2884⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4691 u50 50) u114 114),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u84 Z1213 84),(R (R Z5817 u50 50) u114 114),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6862,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R Z3119 u128 128),(R Z7829 u44 44),(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨Z599,(R (R Z5042 u50 50) u114 114),Z599,Z599⟩,⟨Z1427,Z6054,Z1427,Z1427⟩,⟨(R Z2450 u107 107),Z7029,(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3471⟩,⟨⟨(R u76 Z796 76),Z5345,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R Z1653 u94 94),Z6438,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u84 Z2699 84),Z7415,(R u84 Z2699 84),(R u84 Z2699 84)⟩,Z3759⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29859 ok29859)
