import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s17647 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8634040108973627719756) (lf 90117) (lf 90117)) (node (lf 129204227498147) (lf 972881984257245222) (lf 129204227498147) (lf 129204227498147)) (lf 15369789635) (lf 98967590469656)) (node (node (lf 112710479093893) (lf 828744803935240200) (lf 112710479093893) (lf 112710479093893)) (lf 9076626847213796245654) (lf 202317723713616) (lf 125356809093220)) (node (node (lf 7896026205551489900678) (lf 891789696731086860) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 58829979623499) (lf 3227925) (lf 125355869208676)) (node (node (lf 15235113123) (lf 828750302432985110) (lf 15235113123) (lf 15235113123)) (lf 47834326425623) (lf 3408241) (lf 12080627824))) (node (node (node (lf 1335435) (lf 116556689178708) (lf 1335435) (lf 1335435)) (node (lf 96768634421388) (lf 127557845778480) (lf 96768634421388) (lf 96768634421388)) (lf 56631493189671) (lf 819738703118647320)) (node (node (lf 1695883) (lf 8191075019440519381000) (lf 1695883) (lf 1695883)) (lf 860289795624386718) (lf 8523817079) (lf 125354795581540)) (node (node (lf 102815008792731) (lf 118759604977676) (lf 102815008792731) (lf 102815008792731)) (lf 14027432139) (lf 3309861) (lf 1053942380443287606)) (node (node (lf 12148056197) (lf 936849887629803542) (lf 12148056197) (lf 12148056197)) (lf 9076798001593970114710) (lf 3219847) (lf 954863184077553718))) (node (node (node (lf 1155205) (lf 125352782266468) (lf 1155205) (lf 1155205)) (node (lf 8781505959783715651750) (lf 8781541996272953114686) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 9076870067985174806694) (lf 1053925883742339096)) (node (node (lf 5436088337) (lf 7674638242969750470664) (lf 5436088337) (lf 5436088337)) (lf 1859779) (lf 3080313) (lf 12081004664)) (node (node (lf 2214846487) (lf 792721498568917012) (lf 2214846487) (lf 2214846487)) (lf 14966972619) (lf 3457353) (lf 112162266611788)) (node (node (lf 11745419427) (lf 7305658338692754096160) (lf 11745419427) (lf 11745419427)) (lf 120410617757850) (lf 954846692946640920) (lf 1053942376819408950))) (node (node (node (lf 352267) (lf 720650709317615624) (lf 352267) (lf 352267)) (node (lf 12550824099) (lf 999917878088810570) (lf 12550824099) (lf 12550824099)) (lf 1957999) (lf 12483723420)) (node (node (lf 14161240211) (lf 7674737322161552801800) (lf 14161240211) (lf 14161240211)) (lf 5839052867) (lf 3178761) (lf 112161729740876)) (node (node (lf 1318945) (lf 114361557975060) (lf 1318945) (lf 1318945)) (lf 6107603027) (lf 3162463) (lf 1053962171652587610)) (node (node (lf 12416491657) (lf 1044949473497317408) (lf 12416491657) (lf 12416491657)) (lf 14967054497) (lf 12080734328) (lf 117660227338326)))) (node (node (node (node (lf 548875) (lf 8634103159368411021388) (lf 548875) (lf 548875)) (node (lf 129205167022243) (lf 972891879862042662) (lf 129205167022243) (lf 129205167022243)) (lf 15504007331) (lf 94568201519128)) (node (node (lf 7526974222789667537028) (lf 8191029983444245594120) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 12416622745) (lf 974931) (lf 12483526782)) (node (node (lf 13745439023113) (lf 6125039685380314759180) (lf 13745439023113) (lf 13745439023113)) (lf 129206509478091) (lf 3227927) (lf 128654404092010)) (node (node (lf 160535408844834) (lf 1044923084546768918) (lf 160535408844834) (lf 160535408844834)) (lf 12618104422856248672278) (lf 3359091) (lf 963872587053187126))) (node (node (node (lf 1597603) (lf 1035945570495938646) (lf 1597603) (lf 1597603)) (node (lf 3154468903) (lf 118760544862278) (lf 3154468903) (lf 3154468903)) (lf 13208400242012121219110) (lf 8412670144302153367576)) (node (node (lf 1433759) (lf 6493992579054663139336) (lf 1433759) (lf 1433759)) (lf 105015575691422) (lf 8523800679) (lf 10470015088)) (node (node (lf 120409073885339) (lf 1044957168736649228) (lf 120409073885339) (lf 120409073885339)) (lf 114362968260748) (lf 3309863) (lf 119859251150938)) (node (node (lf 125906229502117) (lf 1044939577221431318) (lf 125906229502117) (lf 125906229502117)) (lf 14564368537) (lf 3408255) (lf 963870383332311094))) (node (node (node (lf 188423) (lf 126452293894246) (lf 188423) (lf 188423)) (node (lf 1369155862660497424) (lf 8191291221909447508030) (lf 1369155862660497424) (lf 1369155862660497424)) (lf 61030076604459) (lf 12081004700)) (node (node (lf 11879456909) (lf 891813890416492552) (lf 11879456909) (lf 11879456909)) (lf 15369609411) (lf 1720444884563509310) (lf 1026920782142144566)) (node (node (lf 4228112407) (lf 127554086502420) (lf 4228112407) (lf 4228112407)) (lf 16040845519) (lf 3342667) (lf 1053958873117704276)) (node (node (lf 15503581351) (lf 7674638256163890004000) (lf 15503581351) (lf 15503581351)) (lf 69825364418591) (lf 1035911486239457304) (lf 963882482926272588))) (node (node (node (lf 1400971) (lf 101164196724744) (lf 1400971) (lf 1400971)) (node (lf 101167217918116) (lf 127558248759390) (lf 101167217918116) (lf 101167217918116)) (lf 69826572574799) (lf 128654941323370)) (node (node (lf 30238247673875) (lf 1044946173351772168) (lf 30238247673875) (lf 30238247673875)) (lf 6912925767) (lf 3178765) (lf 116559776186452)) (node (node (lf 10805813393) (lf 909835981346619412) (lf 10805813393) (lf 10805813393)) (lf 14295916739) (lf 3514795) (lf 1053967669210726500)) (node (node (lf 15637881009) (lf 972881984123027492) (lf 15637881009) (lf 15637881009)) (lf 1777873) (lf 117656804786262) (lf 1053967669613379684)))) (node (node (node (node (lf 1106053) (lf 112158642733132) (lf 1106053) (lf 1106053)) (node (lf 8633913990596238000266) (lf 1044957170481479718) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 23891583074) (lf 1026919681288339480)) (node (node (lf 647215) (lf 6051252706886319079432) (lf 647215) (lf 647215)) (lf 104466155454618) (lf 2023651) (lf 1035945572509204566)) (node (node (lf 119307817394313) (lf 8191075021639542636556) (lf 119307817394313) (lf 119307817394313)) (lf 129207314768067) (lf 3522841) (lf 11543756920)) (node (node (lf 11611185315) (lf 7305658333195195957270) (lf 11611185315) (lf 11611185315)) (lf 135804250415303) (lf 3375481) (lf 102266796113974))) (node (node (node (lf 2483101701) (lf 119854821408858) (lf 2483101701) (lf 2483101701)) (node (lf 11879702699) (lf 118761215950928) (lf 11879702699) (lf 11879702699)) (lf 131407277777063) (lf 954846691940007960)) (node (node (lf 1140957193) (lf 828753600028393480) (lf 1140957193) (lf 1140957193)) (lf 175926021586976) (lf 7986667575) (lf 112162267037772)) (node (node (lf 8043492070650799079562) (lf 792716001010696212) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 6375989323) (lf 3522871) (lf 12483723376)) (node (node (lf 1368103) (lf 1044949472826228758) (lf 1368103) (lf 1368103)) (lf 1558297154224275530) (lf 112159246352395) (lf 981884782781349942))) (node (node (node (lf 1237127) (lf 630578715964833800) (lf 1237127) (lf 1237127)) (node (lf 1466419) (lf 7674755370644922777670) (lf 1466419) (lf 1466419)) (lf 131407411962059) (lf 117659288174678)) (node (node (lf 1812111379) (lf 999900281473581064) (lf 1812111379) (lf 1812111379)) (lf 15369609349) (lf 3293443) (lf 116560716202068)) (node (node (lf 10805829783) (lf 792724797103849492) (lf 10805829783) (lf 10805829783)) (lf 7583965261) (lf 3375445) (lf 1026938374865059926)) (node (node (lf 11208532105) (lf 936849888300892192) (lf 11208532105) (lf 11208532105)) (lf 14967070927) (lf 12483526795) (lf 112162669199436))) (node (node (node (lf 9887797105876965343236) (lf 118756382769160) (lf 9887797105876965343236) (lf 9887797105876965343236)) (lf 1499191) (lf 131407411994831) (lf 102266796474422)) (node (node (lf 84023517438318590189256710) (lf 999917873659625480) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 963883583311200390) (lf 3162383) (lf 1026938374328189014)) (node (node (lf 2886000675) (lf 127556636950548) (lf 2886000675) (lf 2886000675)) (lf 14430134419) (lf 3457381) (lf 1053968768722354278)) (node (node (lf 1044931881714614408) (lf 972891879727824932) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 122060287901856) (lf 9060679792) (lf 126456320360550)))) (node (node (node (node (lf 1597573) (lf 963886876006727764) (lf 1597573) (lf 1597573)) (node (lf 792728653582860428) (lf 972886382974910512) (lf 792728653582860428) (lf 792728653582860428)) (lf 15369789605) (lf 98966248079384)) (node (node (lf 1433745) (lf 7305631303900850290696) (lf 1433745) (lf 1433745)) (lf 8523341879) (lf 1859763) (lf 1035953269090599012)) (node (node (lf 972878685320454294) (lf 8191102043237306908684) (lf 972878685320454294) (lf 972878685320454294)) (lf 8634058124478159274122) (lf 3326241) (lf 963870387895713846)) (node (node (lf 125906229436579) (lf 7674638250666331865110) (lf 125906229436579) (lf 125906229436579)) (lf 8191327264458147414166) (lf 3473785) (lf 7896161326730020814902))) (node (node (node (lf 9463472261) (lf 1035953267077333092) (lf 9463472261) (lf 9463472261)) (node (lf 16040452267) (lf 130856380727406) (lf 16040452267) (lf 16040452267)) (lf 9076870068535266394278) (lf 1026904285441196056)) (node (node (lf 2214731785) (lf 8191102041038283653128) (lf 2214731785) (lf 2214731785)) (lf 6644359235) (lf 135805122822326) (lf 125356406571108)) (node (node (lf 87971467575436) (lf 118757322309652) (lf 87971467575436) (lf 87971467575436)) (lf 14027448523) (lf 3162439) (lf 963882482523619404)) (node (node (lf 10846928735012479320070) (lf 6493992592248802672672) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 122610245001371) (lf 9060679691) (lf 1026920779055136822))) (node (node (node (lf 1677860873) (lf 828739306377019400) (lf 1677860873) (lf 1677860873)) (node (lf 12148170899) (lf 127557845958726) (lf 12148170899) (lf 12148170899)) (lf 130857656139946) (lf 128654404452458)) (node (node (lf 5570224147) (lf 972881982243979272) (lf 5570224147) (lf 5570224147)) (lf 125358017364100) (lf 3482023) (lf 128655344107626)) (node (node (lf 14966579355) (lf 909823886718533652) (lf 14966579355) (lf 14966579355)) (lf 14027432081) (lf 3359063) (lf 117659824750678)) (node (node (lf 12416508041) (lf 8191246169420499304480) (lf 12416508041) (lf 12416508041)) (lf 122610245099679) (lf 125356406300772) (lf 116560715710548))) (node (node (node (lf 112709673787525) (lf 5903633718300100444168) (lf 112709673787525) (lf 112709673787525)) (lf 11437512784544503578662) (lf 131407344681134) (lf 100066028027958)) (node (node (lf 118209782210711) (lf 675616911396077580) (lf 118209782210711) (lf 118209782210711)) (lf 22012362822) (lf 3293455) (lf 119858311135322)) (node (node (lf 11476967587) (lf 127557308121108) (lf 11476967587) (lf 11476967587)) (lf 22817710162) (lf 3441003) (lf 128654940962922)) (node (node (lf 10994736874783047434250) (lf 8191147093527231856678) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 6778806307) (lf 1035913686403563544) (lf 12483231856))))) (node (node (node (node (node (lf 155653) (lf 963882477960216652) (lf 155653) (lf 155653)) (node (lf 129205167038635) (lf 1044939578295173158) (lf 129205167038635) (lf 129205167038635)) (lf 15369789603) (lf 954857689203769368)) (node (node (lf 112711552835717) (lf 7305586267904576503816) (lf 112711552835717) (lf 112711552835717)) (lf 9076653868811560468630) (lf 202317723713584) (lf 128655343976554)) (node (node (lf 7896026205551422750854) (lf 909804095509004300) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 99739700883462732043010058) (lf 3293461) (lf 125355869274212)) (node (node (lf 8338730055520019054755) (lf 7305631311597431685142) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 52232641372183) (lf 3441009) (lf 12080627832))) (node (node (node (lf 1597579) (lf 8634103164865969160278) (lf 1597579) (lf 1597579)) (node (lf 1433647) (lf 118760007991358) (lf 1433647) (lf 1433647)) (lf 61029808136231) (lf 819738703521300504)) (node (node (lf 1302663) (lf 1044923083607244808) (lf 1302663) (lf 1302663)) (lf 105015844192430) (lf 8121147495) (lf 1053968767111741542)) (node (node (lf 120407194837147) (lf 1044939576550342668) (lf 120407194837147) (lf 120407194837147)) (lf 114912724082829) (lf 3162407) (lf 100067638640694)) (node (node (lf 15369412773) (lf 118759605059606) (lf 15369412773) (lf 15369412773)) (lf 14564384981) (lf 3416479) (lf 8412679167994082541622))) (node (node (node (lf 1351813) (lf 1053968764158951526) (lf 1351813) (lf 1351813)) (node (lf 1450033) (lf 972888582937722942) (lf 1450033) (lf 1450033)) (lf 15638257893) (lf 1053925884144992280)) (node (node (lf 5436219409) (lf 972874285662470152) (lf 5436219409) (lf 5436219409)) (lf 13624729795) (lf 69826438225983) (lf 12081004670)) (node (node (lf 4228128799) (lf 101165807435796) (lf 4228128799) (lf 4228128799)) (lf 16040714443) (lf 3490121) (lf 112162266660940)) (node (node (lf 12282290339) (lf 7674593220167616217120) (lf 12282290339) (lf 12282290339)) (lf 1826911) (lf 963853892201398296) (lf 100064014762038))) (node (node (node (lf 614411) (lf 738665108095533064) (lf 614411) (lf 614411)) (node (lf 12550824083) (lf 127557846040656) (lf 12550824083) (lf 12550824083)) (lf 62129856929895) (lf 119858848301146)) (node (node (lf 10182981044251920580612) (lf 972886380290555912) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 6912794691) (lf 3211529) (lf 963886880033259604)) (node (node (lf 1297054836638023696) (lf 14497021972) (lf 1297054836638023696) (lf 1297054836638023696)) (lf 6107619411) (lf 3277151) (lf 119858847940698)) (node (node (lf 15637880997) (lf 127557845647392) (lf 15637880997) (lf 15637880997)) (lf 1827025) (lf 12483387518) (lf 117660227453014)))) (node (node (node (node (lf 286739) (lf 1026932873683042380) (lf 286739) (lf 286739)) (node (lf 6862972516324592599178) (lf 8191291208715307974694) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 15772442819) (lf 94568201568280)) (node (node (lf 7527046280383705464964) (lf 1044917586049024008) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 101717040857240) (lf 811091) (lf 112160655933516)) (node (node (lf 18143619768329) (lf 6493974566855176880140) (lf 18143619768329) (lf 18143619768329)) (lf 129206375243971) (lf 3277079) (lf 128654404157546)) (node (node (lf 1315106069256880132) (lf 7305649325995941199894) (lf 1315106069256880132) (lf 1315106069256880132)) (lf 12618104419007622332438) (lf 3391859) (lf 1026922981836488758))) (node (node (node (lf 7158066364012550996100) (lf 117655798153302) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4228243495) (lf 127556637884486) (lf 4228243495) (lf 4228243495)) (lf 131407277777123) (lf 8486457120597125791768)) (node (node (lf 1695903) (lf 828752500516749320) (lf 1695903) (lf 1695903)) (lf 516145) (lf 8523800663) (lf 10470015096)) (node (node (lf 120409073901723) (lf 720658405899026452) (lf 120409073901723) (lf 120409073901723)) (lf 5436465223) (lf 3195179) (lf 125356809289828)) (node (node (lf 125905692565637) (lf 972886381230080022) (lf 125905692565637) (lf 125905692565637)) (lf 119311374647448) (lf 3441023) (lf 963870383869182006))) (node (node (node (lf 319495) (lf 128650914431082) (lf 319495) (lf 319495)) (node (lf 11879702701) (lf 1044949475510583358) (lf 11879702701) (lf 11879702701)) (lf 1630363545429098570) (lf 100067102130230)) (node (node (lf 14026940557) (lf 909828288926007304) (lf 14026940557) (lf 14026940557)) (lf 15369674947) (lf 3162371) (lf 1053942379906416694)) (node (node (lf 6375596055) (lf 792723697592205332) (lf 6375596055) (lf 6375596055)) (lf 8781650092566125297862) (lf 3391821) (lf 116560313057364)) (node (node (lf 15503646887) (lf 8191147090228696973344) (lf 15503646887) (lf 15503646887)) (lf 12913148743045081579550) (lf 83571944325144) (lf 981896881435787340))) (node (node (node (lf 1663115) (lf 891787497707831304) (lf 1663115) (lf 1663115)) (node (lf 12349513906) (lf 130857454731374) (lf 12349513906) (lf 12349513906)) (lf 69826572574767) (lf 12080873584)) (node (node (lf 30238650343447) (lf 972891877848776712) (lf 30238650343447) (lf 30238650343447)) (lf 98531217821735768159698950) (lf 3195149) (lf 116559776251988)) (node (node (lf 2617548835) (lf 936857579513495572) (lf 2617548835) (lf 2617548835)) (lf 14295916691) (lf 3375461) (lf 125356406079588)) (node (node (lf 15637815433) (lf 1044939578160955428) (lf 15637815433) (lf 15637815433)) (lf 14564335777) (lf 117656804851798) (lf 125356808732772)))) (node (node (node (node (lf 1138821) (lf 8412679184486756958292) (lf 1138821) (lf 1138821)) (node (lf 8633913991695749628042) (lf 1044939578563608618) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 195719848542244) (lf 1035926880543096856)) (node (node (lf 81605370723245044590002182) (lf 6125039683181291503624) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 104466155389082) (lf 2023635) (lf 117658214072406)) (node (node (lf 119309428072601) (lf 1044923083875680268) (lf 119309428072601) (lf 119309428072601)) (lf 8043708269824413548682) (lf 3178785) (lf 102266796671030)) (node (node (lf 12148056227) (lf 7674593214670058078230) (lf 12148056227) (lf 12148056227)) (lf 119311441649815) (lf 3408249) (lf 102266796179510))) (node (node (node (lf 1409392645) (lf 119855224062042) (lf 1409392645) (lf 1409392645)) (node (lf 16040468655) (lf 127557308973136) (lf 16040468655) (lf 16040468655)) (lf 131407143526599) (lf 981868289704280088)) (node (node (lf 2214731789) (lf 7305658325498614562824) (lf 2214731789) (lf 2214731789)) (lf 1597507) (lf 16577781975) (lf 116560313548884)) (node (node (lf 8043618172539944263818) (lf 101165136265236) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 7449731147) (lf 3350935) (lf 12483723384)) (node (node (lf 30239724199971) (lf 127557845565462) (lf 30239724199971) (lf 30239724199971)) (lf 1558297154224275482) (lf 117656804573195) (lf 8486529194683838267446))) (node (node (node (lf 1368199) (lf 5903588682303826657288) (lf 1368199) (lf 1368199)) (node (lf 12282405043) (lf 8191264204709729747014) (lf 12282405043) (lf 12282405043)) (lf 131407411765419) (lf 119858311430234)) (node (node (lf 3422724115) (lf 127555697967112) (lf 3422724115) (lf 3422724115)) (lf 15369674885) (lf 3318163) (lf 117660227829846)) (node (node (lf 12819112095) (lf 891803990382395412) (lf 12819112095) (lf 12819112095)) (lf 7583965201) (lf 3391829) (lf 1035945574119817302)) (node (node (lf 15637733541) (lf 118759605141536) (lf 15637733541) (lf 15637733541)) (lf 14967070879) (lf 117659288002646) (lf 112162669264972))) (node (node (node (lf 9887797105876965343236) (lf 999873890375335944) (lf 9887797105876965343236) (lf 9887797105876965343236)) (lf 30239992635415) (lf 131407411994799) (lf 1026920781068402742)) (node (node (lf 84023517546408279848181766) (lf 127557845450760) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (lf 1035941177349128326) (lf 3211535) (lf 1053959972092461142)) (node (node (lf 3422871587) (lf 936859778536783892) (lf 3422871587) (lf 3422871587)) (lf 14698569923) (lf 3506533) (lf 126455917707366)) (node (node (lf 1044936280432230536) (lf 8191291207615796346916) (lf 1044936280432230536) (lf 1044936280432230536)) (lf 1859683) (lf 94568470216728) (lf 126456320475238)))) (node (node (node (node (lf 1204359) (lf 1026937271729553492) (lf 1204359) (lf 1204359)) (node (lf 96768634470564) (lf 972891880533131312) (lf 96768634470564) (lf 96768634470564)) (lf 15638241445) (lf 837769596450029592)) (node (node (lf 1695889) (lf 7453205256490795139080) (lf 1695889) (lf 1695889)) (lf 8523341855) (lf 1728691) (lf 1053967667600113764)) (node (node (lf 972878684850667656) (lf 1044926382410612748) (lf 972878684850667656) (lf 972878684850667656)) (lf 1679437) (lf 3178789) (lf 981884786405228598)) (node (node (lf 12148121765) (lf 972874286601994262) (lf 12148121765) (lf 12148121765)) (lf 9076798002144061571222) (lf 3506553) (lf 8412670160794827784246))) (node (node (node (lf 11074084997) (lf 1053967664647323748) (lf 11074084997) (lf 11074084997)) (node (lf 12819226791) (lf 972886383914434622) (lf 12819226791) (lf 12819226791)) (lf 8781695141208057757862) (lf 1026904285978066968)) (node (node (lf 3288473609) (lf 1044926382142177288) (lf 3288473609) (lf 3288473609)) (lf 1630403) (lf 25233924214) (lf 126455918198886)) (node (node (lf 10537353356) (lf 127553415331860) (lf 10537353356) (lf 10537353356)) (lf 14027448519) (lf 3227975) (lf 981896881033134156)) (node (node (lf 10847144907794593103878) (lf 7305649331493499338784) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 122060489244874) (lf 9060728843) (lf 8634112154473037873206))) (node (node (node (lf 9739988966106397196292) (lf 7674476113383164837896) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12550856883) (lf 1044957172628963398) (lf 12550856883) (lf 12550856883)) (lf 130857655943338) (lf 11544002672)) (node (node (lf 10403111059) (lf 8191210127429340741640) (lf 10403111059) (lf 10403111059)) (lf 125358554235012) (lf 3514795) (lf 12483657840)) (node (node (lf 12819095703) (lf 936845484885409812) (lf 12819095703) (lf 12819095703)) (lf 114912791199888) (lf 3359067) (lf 117659824799830)) (node (node (lf 15637880999) (lf 1044943975939096608) (lf 15637880999) (lf 15637880999)) (lf 1004422578034032798) (lf 128654940913671) (lf 116560715825236))) (node (node (node (lf 95118293082253) (lf 6051207670890045292552) (lf 95118293082253) (lf 95118293082253)) (lf 11437512784544503578646) (lf 131407076245678) (lf 100066028142646)) (node (node (lf 6715326495144419672198) (lf 720652908340871180) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 22012280840) (lf 3326223) (lf 119858311184474)) (node (node (lf 15235063971) (lf 122060286967828) (lf 15235063971) (lf 15235063971)) (lf 14564368595) (lf 3457387) (lf 128654941028458)) (node (node (lf 102816082665643) (lf 1044931881713664038) (lf 102816082665643) (lf 102816082665643)) (lf 7181492323) (lf 85772108431384) (lf 12483281008))))) (node (node (node (node (node (lf 286725) (lf 963882478899740748) (lf 286725) (lf 286725)) (node (lf 129204361715875) (lf 8781505954281794551846) (lf 129204361715875) (lf 129204361715875)) (lf 15772475619) (lf 1026915283241828376)) (node (node (lf 112711552966797) (lf 7674521149379438624776) (lf 112711552966797) (lf 112711552966797)) (lf 12416639157) (lf 202317723467824) (lf 12483526768)) (node (node (lf 1253401) (lf 936825693675880460) (lf 1253401) (lf 1253401)) (lf 99740291179273090748661770) (lf 3162391) (lf 125355869323364)) (node (node (lf 1351717) (lf 7674566193072293806102) (lf 1351717) (lf 1351717)) (lf 65426780905495) (lf 3457393) (lf 918836590779400246))) (node (node (node (lf 1335443) (lf 1026938370301657174) (lf 1335443) (lf 1335443)) (node (lf 3288719399) (lf 127556101013566) (lf 3288719399) (lf 3288719399)) (lf 65427854647335) (lf 1053944577587494936)) (node (node (lf 1433735) (lf 8781370829800298774536) (lf 1433735) (lf 1433735)) (lf 105015844192414) (lf 8121147479) (lf 126454307094630)) (node (node (lf 102814874558611) (lf 999917873928060940) (lf 102814874558611) (lf 102814874558611)) (lf 13758980237) (lf 3211559) (lf 100067638706230)) (node (node (lf 15369281669) (lf 7674701301061115166742) (lf 15369281669) (lf 15369281669)) (lf 119311441764505) (lf 3359103) (lf 8486466144289054965814))) (node (node (node (lf 1105927) (lf 1053968764695822438) (lf 1105927) (lf 1105927)) (node (lf 7583703087) (lf 1044946176975650878) (lf 7583703087) (lf 7583703087)) (lf 15638249700) (lf 83570937692184)) (node (node (lf 9731940489) (lf 1044931879700398088) (lf 9731940489) (lf 9731940489)) (lf 15235342531) (lf 1720444884563640414) (lf 102266796605494)) (node (node (lf 6375612447) (lf 891800691847462932) (lf 6375612447) (lf 6375612447)) (lf 14966972615) (lf 3195211) (lf 1026937275353432148)) (node (node (lf 15503515811) (lf 8191102054232423186464) (lf 15503515811) (lf 15503515811)) (lf 69825364451415) (lf 981868290710913048) (lf 100064014827574))) (node (node (node (lf 1155211) (lf 747672307484491784) (lf 1155211) (lf 1155211)) (node (lf 6863008549520194945170) (lf 1071975472529522768) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 69826572574827) (lf 125356406440036)) (node (node (lf 1243039678253408260) (lf 7674755336560062316552) (lf 1243039678253408260) (lf 1243039678253408260)) (lf 5839118407) (lf 3227913) (lf 1035944474071318612)) (node (node (lf 10805829789) (lf 118760006991892) (lf 10805829789) (lf 10805829789)) (lf 14430150867) (lf 3318163) (lf 119858848006234)) (node (node (lf 15637717129) (lf 936849888569327652) (lf 15637717129) (lf 15637717129)) (lf 14966988961) (lf 963882479503720524) (lf 119859250593882)))) (node (node (node (node (lf 548883) (lf 1035940072937799756) (lf 548883) (lf 548883)) (node (lf 8633859947400709554314) (lf 999917875672891430) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 15772442787) (lf 819754098428919832)) (node (node (lf 7527046286980775231620) (lf 8781325793804024987656) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 105015911211163) (lf 811059) (lf 116558702510164)) (node (node (lf 18143619751945) (lf 828750301761896460) (lf 18143619751945) (lf 18143619751945)) (lf 129207314784459) (lf 3293463) (lf 128654404206698)) (node (node (lf 1315106069256880132) (lf 7674584207470803320854) (lf 1315106069256880132) (lf 1315106069256880132)) (lf 119311441748167) (lf 3424627) (lf 1035930181091246134))) (node (node (node (lf 872488965) (lf 117656200872022) (lf 872488965) (lf 872488965)) (node (lf 7449468967) (lf 936859785516154954) (lf 7449468967) (lf 7449468967)) (lf 135805726957799) (lf 8634031073187070640152)) (node (node (lf 1695919) (lf 1044925282630533128) (lf 1695919) (lf 1695919)) (lf 4228259873) (lf 8523800631) (lf 100067639132214)) (node (node (lf 120409073868947) (lf 738672804676943892) (lf 120409073868947) (lf 120409073868947)) (lf 6376005711) (lf 3244337) (lf 126456320917606)) (node (node (lf 125906229436549) (lf 1044943975268007958) (lf 125906229436549) (lf 125906229436549)) (lf 1794139) (lf 3473791) (lf 963870384271835190))) (node (node (node (lf 581639) (lf 128651317149802) (lf 581639) (lf 581639)) (node (lf 11879686289) (lf 127557845893182) (lf 11879686289) (lf 11879686289)) (lf 1630363545429098538) (lf 12483657884)) (node (node (lf 10805715081) (lf 936849886690279432) (lf 10805715081) (lf 10805715081)) (lf 15369674957) (lf 3195139) (lf 100067101769782)) (node (node (lf 6375858207) (lf 891802890870751252) (lf 6375858207) (lf 6375858207)) (lf 1712209) (lf 3178833) (lf 116560313122900)) (node (node (lf 8486322024707295297670) (lf 1044931881311010848) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 12913288357382309134366) (lf 83571944390680) (lf 1035940076964331596))) (node (node (node (lf 1155085) (lf 909801896485748744) (lf 1155085) (lf 1155085)) (lf 12148162724) (lf 69826438324327) (lf 12080873592)) (node (node (lf 47832447000599) (lf 8191291192222633558024) (lf 47832447000599) (lf 47832447000599)) (lf 118211393151171) (lf 3244301) (lf 116559776301140)) (node (node (lf 3422855203) (lf 118760543928340) (lf 3422855203) (lf 3422855203)) (lf 14698602707) (lf 3391845) (lf 125356406145124)) (node (node (lf 15637880969) (lf 8781505953182282924068) (lf 15637880969) (lf 15637880969)) (lf 1777825) (lf 117656804900950) (lf 125356808847460)))) (node (node (node (node (lf 1204357) (lf 8486466160781729382484) (lf 1204357) (lf 1204357)) (node (lf 97318390292645) (lf 972881984928333872) (lf 97318390292645) (lf 97318390292645)) (lf 195719848542244) (lf 98966247964696)) (node (node (lf 1187975) (lf 6493974564656153624584) (lf 1187975) (lf 1187975)) (lf 102816283967642) (lf 2023603) (lf 117658214137942)) (node (node (lf 828750302635278472) (lf 6125057699778824273932) (lf 828750302635278472) (lf 828750302635278472)) (lf 8634004080183119200394) (lf 3211553) (lf 918834391621926966)) (node (node (lf 15369281699) (lf 972868789043773462) (lf 15369281699) (lf 15369281699)) (lf 135804250415255) (lf 3424633) (lf 102266796228662))) (node (node (node (lf 2483134469) (lf 8634112179761805312100) (lf 2483134469) (lf 2483134469)) (node (lf 11745452199) (lf 122060287705182) (lf 11745452199) (lf 11745452199)) (lf 135805726941383) (lf 8486529178191163850776)) (node (node (lf 3288473613) (lf 7674593206973476683784) (lf 3288473613) (lf 3288473613)) (lf 5033746499) (lf 16577781943) (lf 117659825176662)) (node (node (lf 8043618172539877081226) (lf 891795194289242132) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 6375989319) (lf 3522881) (lf 12483723390)) (node (node (lf 56628540137507) (lf 1071984264730230806) (lf 56628540137507) (lf 56628540137507)) (lf 1558295504352788506) (lf 126452897726475) (lf 8634103147273783115830))) (node (node (node (lf 1630343) (lf 6124949611188743929864) (lf 1630343) (lf 1630343)) (node (lf 12550840499) (lf 1044946177512521798) (lf 12550840499) (lf 12550840499)) (lf 129207851638955) (lf 125355869569124)) (node (node (lf 5570207763) (lf 7305766411889671651336) (lf 5570207763) (lf 5570207763)) (lf 125358554316994) (lf 3326211) (lf 125356809224292)) (node (node (lf 10671579287) (lf 936839987327189012) (lf 10671579287) (lf 10671579287)) (lf 12396716465226540220432) (lf 3473749) (lf 1053959972629332054)) (node (node (lf 12416589991) (lf 1044939577892519968) (lf 12416589991) (lf 12416589991)) (lf 14967038111) (lf 11543863416) (lf 112162669314124))) (node (node (node (lf 1207006482650996746) (lf 127552475791368) (lf 1207006482650996746) (lf 1207006482650996746)) (lf 34638307581975) (lf 131407344877774) (lf 1035927980323160118)) (node (node (lf 84023517546408279781031942) (lf 1044957168468213768) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1035945575395639430) (lf 3244303) (lf 117659287879766)) (node (node (lf 6644097059) (lf 118761215098900) (lf 6644097059) (lf 6644097059)) (lf 14698569875) (lf 3457383) (lf 126455917772902)) (node (node (lf 1044936280432214152) (lf 999917875538673700) (lf 1044936280432214152) (lf 1044936280432214152)) (lf 6913040483) (lf 98966516727832) (lf 128655343616106)))) (node (node (node (node (lf 1335431) (lf 1035944470044786772) (lf 1335431) (lf 1335431)) (node (lf 96768634470540) (lf 8191291214212866113584) (lf 96768634470540) (lf 96768634470540)) (lf 127558718603428) (lf 7896026202248525037592)) (node (node (lf 1302667) (lf 7674566185375712411656) (lf 1302667) (lf 1302667)) (lf 105015911309487) (lf 135255098540210) (lf 125354795466852)) (node (node (lf 7969822190145161576584) (lf 8191147079233580695564) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 182524299550794) (lf 3195173) (lf 1026920782679015478)) (node (node (lf 11611185285) (lf 855785094336987158) (lf 11611185285) (lf 11611185285)) (lf 9076770979996205891734) (lf 3539321) (lf 8486457137089800208438))) (node (node (node (lf 1122437) (lf 1053967665586847844) (lf 1122437) (lf 1122437)) (node (lf 16040452263) (lf 8191246185913173721150) (lf 16040452263) (lf 16040452263)) (lf 9076843046387410583718) (lf 1026904286380720152)) (node (node (lf 5435957257) (lf 828759097586614280) (lf 5435957257) (lf 5435957257)) (lf 1663171) (lf 25233924214) (lf 128654941454442)) (node (node (lf 10738704524) (lf 738678302235164692) (lf 10738704524) (lf 10738704524)) (lf 16040730831) (lf 3293511) (lf 1053954475071193164)) (node (node (lf 10847144912192639614982) (lf 7674584212968361459744) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 122060489244826) (lf 85772108619800) (lf 1035927978309894198))) (node (node (node (lf 684626317392527492) (lf 1044912088490803208) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 12282388643) (lf 8191291228506517274698) (lf 12282388643) (lf 12282388643)) (lf 129207784521898) (lf 11544002686)) (node (node (lf 12013723795) (lf 1044939576281907208) (lf 12013723795) (lf 12013723795)) (lf 125358554316932) (lf 3547567) (lf 12483657848)) (node (node (lf 14966579351) (lf 104465953177620) (lf 14966579351) (lf 14966579351)) (lf 1728595) (lf 3391835) (lf 1026940573888315482)) (node (node (lf 12416589989) (lf 7674755349754201849888) (lf 12416589989) (lf 12416589989)) (lf 14967054545) (lf 128654940913675) (lf 1035945574522470486))) (node (node (node (lf 112710479126669) (lf 6124994647185017716744) (lf 112710479126669) (lf 112710479126669)) (lf 105015777091735) (lf 1076488969238724782) (lf 112162669559884)) (node (node (lf 7895918115861830975622) (lf 747674506507747340) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 22012362760) (lf 3178773) (lf 1035953270164340836)) (node (node (lf 11476983971) (lf 15571025940) (lf 11476983971) (lf 11476983971)) (lf 14497259730) (lf 3285391) (lf 128654941077610)) (node (node (lf 129204361732267) (lf 936849888703545382) (lf 129204361732267) (lf 129204361732267)) (lf 15504023779) (lf 85772108496920) (lf 12483281016))))) (node (node (node (node (node (lf 286731) (lf 8486529206778466173004) (lf 286731) (lf 286731)) (node (lf 129205167055019) (lf 972886382303821862) (lf 129205167055019) (lf 129205167055019)) (lf 15504007363) (lf 1053936881006100504)) (node (node (lf 6346382602072256233604) (lf 972859992011096072) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 12416639129) (lf 974947) (lf 12483526776)) (node (node (lf 18143619768341) (lf 972859992279531532) (lf 18143619768341) (lf 18143619768341)) (lf 120410416455883) (lf 3211543) (lf 126455380836454)) (node (node (lf 160531180961796) (lf 972865490508840982) (lf 160531180961796) (lf 160531180961796)) (lf 12618104422856248672326) (lf 3482023) (lf 954865387798429750))) (node (node (node (lf 1597587) (lf 8634112172065223917654) (lf 1597587) (lf 1597587)) (node (lf 4228259887) (lf 1071961177267748926) (lf 4228259887) (lf 4228259887)) (lf 13208400242012121219142) (lf 102264782962712)) (node (node (lf 1695879) (lf 6125057697579801018376) (lf 1695879) (lf 1695879)) (lf 105015844126878) (lf 8121147447) (lf 128653330464874)) (node (node (lf 120407060603027) (lf 127557845483532) (lf 120407060603027) (lf 120407060603027)) (lf 14027432077) (lf 3227943) (lf 112162669756492)) (node (node (lf 99517413499013) (lf 972881983183503382) (lf 99517413499013) (lf 99517413499013)) (lf 14564384921) (lf 3383707) (lf 8634040096878999814198))) (node (node (node (lf 73735) (lf 126451891175526) (lf 73735) (lf 73735)) (node (lf 7583703057) (lf 972891881472655422) (lf 7583703057) (lf 7583703057)) (lf 1925227) (lf 83571340410904)) (node (node (lf 10805715085) (lf 855785093397463048) (lf 10805715085) (lf 10805715085)) (lf 14295867587) (lf 1720444884563640382) (lf 963870387358842934)) (node (node (lf 2080595991) (lf 118757993480212) (lf 2080595991) (lf 2080595991)) (lf 16040714439) (lf 3260747) (lf 1035944474608189524)) (node (node (lf 12282355879) (lf 7305703374689027883040) (lf 12282355879) (lf 12282355879)) (lf 69825364451359) (lf 1026904286984699928) (lf 954875283671515212))) (node (node (node (lf 1269899) (lf 792708304429285384) (lf 1269899) (lf 1269899)) (node (lf 101716973740197) (lf 1044957173300052048) (lf 101716973740197) (lf 101716973740197)) (lf 69826572574823) (lf 126455918067814)) (node (node (lf 1237015) (lf 972888579313844232) (lf 1237015) (lf 1237015)) (lf 6912860231) (lf 3293449) (lf 1053958872580833364)) (node (node (lf 10805813401) (lf 127556100014100) (lf 10805813401) (lf 10805813401)) (lf 14698586323) (lf 3342687) (lf 119858848055386)) (node (node (lf 12416589961) (lf 118759605174308) (lf 12416589961) (lf 12416589961)) (lf 1826977) (lf 116557293224020) (lf 1035953271103864932)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1053954470507790412) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8633913991695816810634) (lf 127557845696550) (lf 8633913991695816810634) (lf 8633913991695816810634)) (lf 1876069) (lf 102266662223896)) (node (node (lf 385055) (lf 5903651732698609958920) (lf 385055) (lf 385055)) (lf 104466155454634) (lf 1666396739890462770) (lf 1026938373254447190)) (node (node (lf 1261025489527668744) (lf 7674566187574735667212) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 129207314800843) (lf 3326231) (lf 11543707760)) (node (node (lf 160535408844804) (lf 972867689532129302) (lf 160535408844804) (lf 160535408844804)) (lf 135804653084887) (lf 3252619) (lf 1053944579600760886))) (node (node (node (lf 1409359877) (lf 1026940570264436826) (lf 1409359877) (lf 1409359877)) (node (lf 7449600047) (lf 118760813297738) (lf 7449600047) (lf 7449600047)) (lf 131407277777095) (lf 954846691403137048)) (node (node (lf 7600842271574581133446) (lf 6494001586253917896712) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 401441) (lf 7986798679) (lf 12483723436)) (node (node (lf 6862900449933387776138) (lf 747680004065902612) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 5302214727) (lf 3359031) (lf 128655344173162)) (node (node (lf 8412526040113556504708) (lf 972891878788300822) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 52232909905995) (lf 83571943604235) (lf 8412697182392592056374))) (node (node (node (lf 1122439) (lf 8456700016) (lf 1122439) (lf 1122439)) (node (lf 97318457409680) (lf 1071984267414585406) (lf 97318457409680) (lf 97318457409680)) (lf 1630361895557480490) (lf 116559776546900)) (node (node (lf 1543675923) (lf 118759604944904) (lf 1543675923) (lf 1543675923)) (lf 14295867525) (lf 3227907) (lf 100067101884470)) (node (node (lf 10805829787) (lf 936838887815544852) (lf 10805829787) (lf 10805829787)) (lf 7583965263) (lf 3342673) (lf 116560313172052)) (node (node (lf 12416508069) (lf 891813892027105312) (lf 12416508069) (lf 12416508069)) (lf 14967070935) (lf 83571944439832) (lf 1053954475473846348))) (node (node (node (lf 1206973497100812292) (lf 936823494652624904) (lf 1206973497100812292) (lf 1206973497100812292)) (lf 12349513892) (lf 61030076833839) (lf 12080873598)) (node (node (lf 84022336846697872777953286) (lf 1044949471886704648) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 127008023044291) (lf 3293453) (lf 981902378054402134)) (node (node (lf 6644080675) (lf 999907975236206612) (lf 6644080675) (lf 6644080675)) (lf 14430134467) (lf 3424613) (lf 125356406194276)) (node (node (lf 828759099600830600) (lf 972886382169604132) (lf 828759099600830600) (lf 828759099600830600)) (lf 1712289) (lf 128652189565034) (lf 1053968769125007462)))) (node (node (node (node (lf 1335429) (lf 8634040113371674230868) (lf 1335429) (lf 1335429)) (node (lf 97318390243469) (lf 8781505959779352690736) (lf 97318390243469) (lf 97318390243469)) (lf 23891583012) (lf 98966248030232)) (node (node (lf 1302673) (lf 828750301493461000) (lf 1302673) (lf 1302673)) (lf 1564735) (lf 1859795) (lf 119857237393498)) (node (node (lf 972865490711134344) (lf 7453232280287582666764) (lf 972865490711134344) (lf 972865490711134344)) (lf 8634058123378647646346) (lf 3244321) (lf 954863188640956470)) (node (node (lf 125905692565667) (lf 7305703369191469744150) (lf 125905692565667) (lf 125905692565667)) (lf 9076798002144061571270) (lf 3449251) (lf 918834387998048310))) (node (node (node (lf 2483200005) (lf 1035953266137808996) (lf 2483200005) (lf 2483200005)) (node (lf 12819226795) (lf 15571026104) (lf 12819226795) (lf 12819226795)) (lf 9076870068535266394310) (lf 8634103130781108699160)) (node (node (lf 5435957261) (lf 972868788104249352) (lf 5435957261) (lf 5435957261)) (lf 5570617411) (lf 16577650871) (lf 119858848432218)) (node (node (lf 10738704538) (lf 936831191234035732) (lf 10738704538) (lf 10738704538)) (lf 7449731143) (lf 3547567) (lf 954875283268862028)) (node (node (lf 56628540203047) (lf 972881983451938842) (lf 56628540203047) (lf 56628540203047)) (lf 122610245066907) (lf 9060614155) (lf 1026920778115612726))) (node (node (node (lf 1677795333) (lf 6493884492663606050824) (lf 1677795333) (lf 1677795333)) (node (lf 12148170915) (lf 972891882009526342) (lf 12148170915) (lf 12148170915)) (lf 130857656139978) (lf 126455381196902)) (node (node (lf 3422740499) (lf 7674701293364533772296) (lf 3422740499) (lf 3422740499)) (lf 116561924341892) (lf 3350935) (lf 126456320852070)) (node (node (lf 12819095707) (lf 891809487940616212) (lf 12819095707) (lf 12819095707)) (lf 14027448525) (lf 3490133) (lf 117659824685142)) (node (node (lf 15637815463) (lf 972886381901168672) (lf 15637815463) (lf 15637815463)) (lf 122610245099727) (lf 119858848161882) (lf 1053958873520357460))) (node (node (node (lf 1207006482449645572) (lf 1071931485487005704) (lf 1207006482449645572) (lf 1207006482449645572)) (lf 65424633159703) (lf 131407344877742) (lf 1053942378832674870)) (node (node (lf 118209782145171) (lf 1071984263790706696) (lf 118209782145171) (lf 118209782145171)) (lf 5436399625) (lf 3260687) (lf 117659287928918)) (node (node (lf 11208532131) (lf 999913472794427412) (lf 11208532131) (lf 11208532131)) (lf 1744981) (lf 3391851) (lf 126455917822054)) (node (node (lf 1400875) (lf 127557845680164) (lf 1400875) (lf 1400875)) (lf 7181475939) (lf 1026906487148806168) (lf 128655343730794)))) (node (node (node (node (lf 1597575) (lf 1053958869493825620) (lf 1597575) (lf 1597575)) (node (lf 95119165653132) (lf 999917876343980080) (lf 95119165653132) (lf 95119165653132)) (lf 1892455) (lf 8043600154838469885976)) (node (node (lf 1433739) (lf 972865489569316872) (lf 1433739) (lf 1433739)) (lf 105015911309471) (lf 2023543) (lf 125354795532388)) (node (node (lf 1269787) (lf 936849886958714892) (lf 1269787) (lf 1269787)) (lf 182524299550732) (lf 3227941) (lf 1035927981933772854)) (node (node (lf 15369347237) (lf 891813891356016662) (lf 15369347237) (lf 15369347237)) (lf 9076798002144061472918) (lf 3187075) (lf 8634031089679745056822))) (node (node (node (lf 11074117765) (lf 125352782200932) (lf 11074117765) (lf 11074117765)) (node (lf 16040583343) (lf 1044943977952362558) (lf 16040583343) (lf 16040583343)) (lf 9076870068535266164902) (lf 1035911485232824344)) (node (node (lf 3288604689) (lf 7453277314084833198088) (lf 3288604689) (lf 3288604689)) (lf 1728707) (lf 25233924214) (lf 12081004656)) (node (node (lf 2214846491) (lf 747685501624123412) (lf 2214846491) (lf 2214846491)) (lf 13893198023) (lf 3342663) (lf 112162266546252)) (node (node (lf 10847144912193109417990) (lf 1044925284241145888) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 122060489179290) (lf 918817895927611416) (lf 1053942375879884854))) (node (node (node (lf 106507) (lf 675614712372822024) (lf 106507) (lf 106507)) (node (lf 12282388627) (lf 1044949476315889738) (lf 12282388627) (lf 12282388627)) (lf 1071985919098699946) (lf 100067639001142)) (node (node (lf 12013756563) (lf 8781505937789120135176) (lf 12013756563) (lf 12013756563)) (lf 1630279) (lf 3383707) (lf 12483657854)) (node (node (lf 14966841503) (lf 108863999754260) (lf 14966841503) (lf 14966841503)) (lf 5839167571) (lf 3473755) (lf 1035947773143072858)) (node (node (lf 15637815461) (lf 8191291205416773091360) (lf 15637815461) (lf 15637815461)) (lf 1827033) (lf 12080734320) (lf 1053959973031985238))) (node (node (node (lf 95118293049477) (lf 6493929528659879837704) (lf 95118293049477) (lf 95118293049477)) (lf 9076653869361651925158) (lf 62129856716849) (lf 116560716070996)) (node (node (lf 7896026202252887867526) (lf 792710503452540940) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 1663051) (lf 3195157) (lf 1053967668673855588)) (node (node (lf 12013887651) (lf 130857453862932) (lf 12013887651) (lf 12013887651)) (lf 1761367) (lf 3375473) (lf 12080578672)) (node (node (lf 102815948431523) (lf 118759605190694) (lf 102815948431523) (lf 102815948431523)) (lf 15772459235) (lf 85772108546072) (lf 8412679180088710447180))))))
set_option maxRecDepth 524288 in
private def p17647 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2ca62268b27852e07dc1474b2587460b5a591c0c901152c86042813c963f0fd42094b1d833609a258dc465098d2c6611b82a8962f0b0c17942dd8822152c2bc42d585aa006416e4b158196022a589c041064a2c4615e82d6961f0d9c1be4b0d861a04ca585c25505292c262a9856d0822122c1bc4b0786be2c162a98378960706a41364b0184aa09b257fc12902752bf61b2837c95f7080c14a4af987fe115a57bc30d07752bd609483bc95e7100c0154af1833609b2200c403080200aa577c36707752bb60b48165015d2bae101845895d30ffc20e4ae784060a3a572c255051d2b8e11c8ae182f2083256fc4bb15bb16542bc444f87ee113a1dac361076914f6025853d0a76134c003c4f5000e06ea556c2bb05e12976020808886330af418c4a538a0a13a228ac40508ad0f5e1eb836d077501be037851502c505260a4827501dd04ce1b683cf077504be097813301c20eea268c4d1037529462068aac886b10d4196833514a110d652e832b14a510ce219843509392b6e16082d695b307a4474452382d6161429181b895af094c134415d82ba03ea56ac50515750a9e1538ad38552096c14a4ad188f611e4567c40508b92b360b180710a2b07e428a4ac785820b6a561c3490b4d2ae61ff845c8a5714ac0b14aaf86360b5a545c4f11575169e11f847a8b4711741ff840d035d16861a38a8a807700ec02e459f8a3e061a2cbc23f054d163e20d82da8b1b1394023458981960c9c045458785760b6a2becab7008d0b0616082bf093915ee11f82a88aeb017c563457180962aba049c04b012515be1988ac28a1b0504566422982822ae2039c1410a19018602f807280b708a40304047808e016a0dcc04b037101de02f807680df017c037430580c60c12175c04d05d506f602581bc81e3012407840f3809203ca077c04901dd0c0e031830280e3017c038407580be01d22b4c5970b19152e2cb856e8a6f168c2a544cf8b1e133a28fc58f0a3d14062c7850089e3167c27844cb8b3e132a29ac5370a69144629b85108aaf15a42ab45438ad2150a2b3c5870af515962c385748a83161c2a045638b0e15c2247c5a7091d14ce29985668a9f14cc2a745218aca148228ec57d0ac513362d084cc89ab168428e448f8b12123a007c4d5001d133e267800e899b133400744cb8996003a19dc05506750c4e0358312811b0194046408b80ca022a18ac06b06290c5e0358316839b014c0e6421380d2084a105c06904150836034820c841f01a41074a8580d22a12108c06904210bce02a82f281f7014407d410180a20402081c051020502260328088810f019404340ff80a203fa07ec05101f929d60338a748263019c098412f80ce04ba17ac05505e90bc602a82f082230b0c0884a6f80a629ba556c40b005513ae05d84ea8a9300e40278aac8a5314cc2a440b580be02d401a806e89a3003c2688528959b033c08380ee8377012c0dd405d809e0172565c2990ce114e61f0839c850f14e427041bf850e09fa049c1bf012515162d08544959301a411880ae956b024c55a80f0863301ac18c4ac184ea139a039c02d00e513ee27d80929573011c08580f089e313c40494aaf955e06ea2c5c5a30b16123a2c2c0470062016a286c10b01720894273450b808e1612273c04709ce159429481b90016001455c44e7808e139c2868ac0837f142c0df4abd801e024c55e84cc8a7f14cc29f44f389e6024a26bc4d70a9d13462b284d089b7136c2ab4ac58b5215762d1855c8b2b165c2ca44f989f2024a2a9c5a30aa516962d385a51551149e2c785268a57145c272c58f09c913ae02584ea81eb01240498ab501e913ae017805a83f31684275417194f215aa030c061009605c456281f90a4a1684295450b8a16149a563c09300e213c42cf84e88e0f119438344d78126135c27d44f589ea024a29dc58f0a752b160b881ba95870ad41c182ea9583016c00180ee89ef13dc04945098b1e142255ac5090a17163c27a44f789ee142c07745058b3e14122c2c05b012616142704523956a148a55fc59f0a4514e62cf8538957b16842794abb8a26058a099c06702652ae6077805b156f141455ac59f09c12ace28a84ff8b4213fa269c4d30a512ac62d485778b4615da557c5290126134c27c413580ce036c09a45858b3e13c226cc4d90b092ab6062805c94f7019c09a4531894229ea152c5a9098d0a8e15280a90545137626e853089b7136c2cd44df89be1692555c4a309752aa625084c889bf137c2c884be870f12bc1748386954f094c1354aa5894212fa551c4ad099114be2d3852e95430d941d2837c953f0a2454ec25504d52a6e076827a8b1b163424745518aa2156e2d3855a8ab3169c2ac4a9980fa05a409c4a9781da0e2213cc4ad053209e254ac35f06f12a4e00a802705ad2a46148829500d205e411b820c873f0b0c1cf450b8afa142a547c0a1014e00aa088c055067e0bc2066c0cd009e044402e45618b3e1582546c23308f50e7e035833f06250e661cf849307312a2603582bd15112a2e02a82bb05e52a26190833906250cee19d82f0950f06b40cc802a950b05f41054a83897a104c540c5930adb168c2b64a7f86020ed253ec4a10882118453dc4bd098e164453cc5a70b4929de25284be94eb03840984a73894e12fa538c36906d600aa537c17d046a0732536c2e905f1) (ReplayFast.packedGroup 6 0xb449d8053125e011417381e31259015e11280bb008a000c27a810500ae14ec06b82eb001606d407a4273816200b40298955008a0b9c4a74009856e0cb419a890700a2013c17b885f10ea0e0c004804f079a106c431827700a2217c0a5831b008a13ec26b80c304e5135e26b835489f70d4c08743cd80be018c428832510d9043e027805310ca05ac13b805110be052c02284fb0a660f342b880a7014a013c20f846708f621da004c32d05ee241c027887504ee047415b805110be0e0c0a5805310ca0c6c19a801f00220b6c0878353088a107c0f1853d10c60bac0b580090ae1043e027887504ee014442f814b014e0114087886101820d542a68561169213c41e5886d00be0eb45c18850821f058408983a30b8617ac08785110b3a1302196c907023a0adc02a895f12d60154027886b12e2255c028893502960cb405e805312a601142df897509ea147c2938901088a107c0f181bb02d62532480c40f08362534018818d82d606322dfc055009e21ac4b88051126a0fb44a2810b0b7e01540288935009e21ac0858957029602f41e180450636281c480832512d20eec5a4836709c2163c2c2894c940f01540288935009e21ac4ab814b065a02f4022802d0ae9275e0b581b892af014c02a8953044a07a44ab4975814e015402f806312022e0c4b4496d88ce109a4b0c46705322d124afc3e90239241e08e83e912c2241c02782f710d1241e02a895e89cf126c24a83a089b7136c1bc411d92da25d415b80a7012a01440228a31023a139c50389d7133626cc05d81e307de263c1ad898700620c6c193814505ce241a4ebc2b712ea28c408e84e7140e0f0c1cc89d714422ec41f7810b13c5275e15b84e712ea04741c183c30732029c04a89d6940f0f0c1cc80a7012a014c0288995141e0e0c4eb44e780aa014c503805500a226ac4ba805509ce28624ebcb8b06b5139e518805509ce042c1f789d689cf089451880bb056e052c2738ac104e2015451d8bb3814a028c1544bb1866a01140a583830b66000e05d822509e22ad42708003008d04765188055056e04745144b8b83c60c9c11085d292eb25f40f4896292db0154518896d05ee25d2518c04f10e104764ec83c30732014402789a307060fbc08e8bb10b85276602a89d914520bdc5184a63943e013c4794a1f85ee298a4efca3514d207a450f45a58b4a2a924ecc04f119d0b9e112816b0aea01c417384ed0a4e06ea4bdc29712ef04a45c5496f93a20bdc4e7487393be0bdc4ec45cb80aa014c50342b7856e01544b683df12dd16fe02a896d003e004416b83a905f316fc1a885ca857312ec2cc854105f10ade15b82f70571219e00f80110a87110c16d44f9814e02541ad42b9857225ec1f4897685730f8c1ef8974856f013c439804f07be21c213bc04f00a62194112827383d2219a0bac1410ae105ce0ba8173091d0036211822d09ea14ec175800d05720adc07a827704e6134e25d848f0b2110fe26085cc884b0ff420e40e989820bf406cc5430b35035e112804509e613e45c684cd09a6109421080d701b206e424780e90b2212ec2e6443b887e124421d494f83c6253a5d8c9a30216274a2c7c01f0022163a5d7c02f00e12eb62608bab89b62a525d4c05500a2260c0848944974f0fdc5be84c0974b12842624ba387e610425d0c30d08ad2e7e2c2816b09c613540c54b9d82d62e322d8c04f00be018c2d88859064a232a1d2cab50b660e942d74b9b809e234a5ccc04f10e92af6028804f1115299602788a292870fd420840eb80a2013c4a140e981d603a455e48f585ee23d20dbc58509c206dc2784a578146015402889af14ae09d42118a470af629925cbc2970505250e499894310d201440278981820e22024a1c0511266013c44b49339286042c08689329287250c0848980972b04a409b4b938216043449d4b918216043449b4b8f8b920ba42e14ab780aa014c1fe843c81e72adc0794b8d844a15c25c5c25b05212e261a382f2970f101422f4b8588e2101421b4b83864a2e0615e8312876f0edc53d40498092052c27c4b7f860e0f5a2afc5670abd2df62c98b7b8ada10425bcc365096e12725bbc36905b12dd61fb8410962310740218b1096e712dc1cb4b7186120ca216ec46507ee0b742254b6f84b209b25b6c46307f6112a5b5c08504392da61d48b0e811b01040464acf80d601a456745838486120a2a5c54b0b052d9e03280690352087a5b2c19b04dd2d8e035806506512d861a8848096bf01ac03383be96bb0ad455e4b5b94f2131a009c06b00d22ae4011801305b52d662ab837896af0c042254a9b80d6019c5ab44b189622a6a5abc36707812d560328069043d10ae215849c89bb1364240427b894e09ec25f84dd0b392d4e032806702ce04e22e8c5d116a30194033813a969f01040454b4d82fe060424e4b4b893a060414a404b809605ac265433386660ad421182ea9693018c19884f0968f05ac0c34b458952131a5a1c153015d08561188215168305e410545a58b4a164259fc36107652cf620b8b3b950212f21ccc05107312ce61b68af4966f0e8c57e441587ee105259ac483166713642cc4ac5958a0eca1ccc0550731018602384e303f202c40304b318afa03c206fc0df14f52cbe26684e2956b012455a4b2d808600aa595c407096a1272081c15501b6040a58bc33f162d)) (q (ReplayFast.packedGroup 6 0x16bc0a0804f019e011407a84f7017e03aa07ac053009e22dc11280eb918607a447940d9809e000c083889f00e30fbc005804f11d60cac5318053116e000c067800103d20f9c461839911e20894061814b070617a42d985eb0bda11fc07a82750a610006001804f000201c406c8109119d03660388051134501c600083ed01d50006005800300a2013c06c8881019e046c4ec88cd06562e6c0d9814b070606e445e81df05ce0c6c000804f01b2000c0288881019e046c466800b056e141c27f81f91736014c4588045055a163c455816b099a0ad4465832510b202dc03842ad809e014444080cf05590bee59b83a90b850b9e02780d90006014444080cf056e141c27f8b9b003e004416b82d906ee106c455803701c5000615b850709fe0364027800300a2220406780010b620c6c17d41b9809e014444080531162007c008822501862ad41d28aaf0b6106ce0d980d9009e046c0dc89d8856f06cc06c804f0016046c4ec800300a22204067818d03730f8446841b381b2013c08d88cd1736002c195800300a222040678045022a225c2d78141018206e4284850d01e20b8454585af009e014444080cf00a622c40228225036622f426781df806e077c45541b9809e014444081410a2e058a077c03300be033c0a08273016613b42748509099e13c40d980ee82370adc18d8003009e036404a88590066014444080cf0236225c0dc814104e60dfc276850901e10ade06c804f003e004416b8b3703720fac46741b9809e014406c8881001604542e188cf07060f744684095814e0254193835a81b3036405c80b1014e02540dc835b064e24341f589208373276402a80d901720fb44b7411d803e004416c82fb081e140c290818a81b3000c017804700160bdc08e8a3714660fac06c411d89c606e408e800300160bdc02889a1019e13fc0fc802f003e0044173831b064a01c448f411d8006002c17b80511342033c02989fd09c613fc270802f145a018c15a804b023a27920dcc0d90237014408d83eb1345046e1f5804f0016014408d83e5073228d41c185c281b3138428284e3000600bc005805300a2013c02281150b5e06e41f489d3134627fc143850d0282033c517832f056a03620dcc04f0006014408a85af09c21414271800b05ee00bc029804513a226844fe850d0282033c07882e105ca036606c84cc831b052c1c180f081b306cc278400b80160fb406c411d855a163a06cc0551452002c02a811d031a28640c6800301b200bc02a801f002206e408480cf056e172c27584e309fe13540f189ef02d60ab416d840f03150bee00f801105cf0ab416b42b780aa2962143c01f00220c845448b0f05ad06e602a8051135506361f6800a823b07a402a83ed14b1002e02a800b139e04744e381e913b50476001800b01b201540288983019e2ea402989c109d6138c26a84ff005e038c1bb805300aa270400f801113b6163c16d818d1375002e00180d9005e01540298051021a0a1c08e808f0282050c4c8899709d626ac4d684e109c62afc27f84d5056e0ddc071800b01a606e413d83a90b990ade028805500a6264400f80110b1e0b6c4c5818d881e0632156c37701c50a1e06c80b9000600bc02a8051055a0a1c4cf42ad81b2000c05c802f050e015402881e91359035e0a080b9005e035a143c14101ad06de0a080b901ad047606c8003021a02e4017811d0b1a145a08ec0d90006043405c816281b30154027800301b2238c0db8899023a013c02a805111060504067810701e2142428b80c102c509de0198273816601c20dbc055009e0fb447140d9809e015406c88e2836b00cc07140d9809e015400180511106036408381b481b306dc06c85cc836f000c0278055119206dc08988e11132030402888830282033c02988b3008a058c28b85090a1a05241388bb311a906de1f4804f00aa238a06cc4a50976036417d41b587da226208ec3e911c1043e599848081af042c295804680b311fc1568530801b16642604003823a0adc028801f00220cb400182d7001a2e6417b893b12f20e0c59283a907d6170c0858948801b047400f801100060b5c1d48003056e0cb419a80a7012a014c028804501ae043c17b835b126e25540a583830b6617ac2e185e9098201642cc800d09b9043e06b8003009e0cb415b805110be0e0c2f280a7012a013c1ad85e906a221ba06bc011003e000c08e890705ae0dec15b83c300aa01441d084b701ae0a2a079c225084616d42b840d7856e0f0c02a8051023a007c008800305ae0dec1d0849505b2106c136405780a2013c0a2814b10f100b6029804f116a0304449400982960b9a001c11d0012000c1f4897880070adc196811d120e002406b8383066a013c001886f079a0bf419383eb0a8221444308599016613042f885eb021e2cdc2c788628007047448382b7065a002406b838302960cd402981e9005a000c193832512aa256c4b98063056a015a001c053008a241447e88ff06420fac48188fb00c6042c001402d866a0c6c06b814b03d20e0c029804500be02c40da832107d6078c01689511282252c139810b0b0a06dc079402d816200b413b810b00c109de0298045127e0b9c49e4273808a25044ac894b021615bc1438584836b09cc4ad40d78636014449b832707d624ec47c892b028a035c0f4893081af0144027885f0162) (ReplayFast.packedGroup 6 0xde24f84a3156e1722016c00700e2000c08385cd00360eac1bf85af02820024067800b097e16642c8854114f2173c26484c5066e08bc55a80b905f9006e0038071001601540298b3705f62e3c1c183850876118425d859114f213142e7400f89be1312004c0070006002408382f90006002408380c10282002c17b8001009e0c6c00d800f10ba0c9447482af118a00b401b81dd115900b600582b5009e0bdc02988bb0006041c0a080c1000e16bc0678001118a0774456804b1575006e0198acc801f01c400380030012041c0608141019e003c16683ab06fe0242007c0030012041c0038071000217342d780c100160cac17b80cf003e004416d837705f60ba41708383070a0e0425d859103c6003c01b801b005a012c27e80e2805b014c02780ee80370504029804f173a028a007c053009e229c0f48173115208940ba40098012002c00380710002000c1f6832b05ee014c027801f0022224c53281e9112a030c112800f05b22c94207841b112200dc0b583df0316228429083830b660122007c2f7009e29940078037011d003e02782f710a60c9444d82b500a6224c53280cf00360b341d5837f001d006e031804f00a6224c0f48895044a013c0298893008a111420f81e300c22242004c00b00e20bdc00d807107da01c4001800b00020bdc0048b3700da013c1ef81e91142078c11083830ba5002605b803305ee014c0278045003e004416b831b005a163c1f6889311220f7c0f488a100122252016c2f700370fb453240078016000c0008071000e006c02f834d022601cc01680be81df07a445740bf809e014c0898893028204140678091009e014c1c180a387be22e2039c0030016000403880070036017c08980cf009e01141d48073113629940078063056a163c0f482e91122225401b816b044a1342039c0a3055e000c005800100e2001c00d805f0182050408280cf008a02fc0318072817f013c56c88be8147002c00180cf00e2041400080070036017c00f801107520b5c051838501820504112822d017e14640b140bf8016030418d832b0a9e0d5405885e709062c1c2c040b1966a12ea051c0c10282024656a80f0801f007c00882d706360cac06780a7014a013c022889b14ca018c15a858f112200dc0b5800f0a7e14a419982eb060a229420f844708f901860b584d080bf0fa4089804f113a017c46081e911dd017e0a0804f11ca0cbc0318053116a04140678045017e089427b827104ea2ecc46b401b80e2007c008816d00e202c400380010226041400180cf0016014c027804506360c9400d805f0146047445a889d028202cc13b84ed03f2142403080f101220b84077411d800600cc00380710002044c08280b703d229940a08acc8147001c000804f0145017e027805f014707a442e401b864a01c4003800b009e007c008801b00be21741d483a705b616cc17484430b69006e192831b00e202c400380010226002c00180a3009e006c08e889d112a214c19580c302de052c0a388a1111e0ee409e813082df00cc0278053112608940228574823b0c9418d80710162001c0828003019e002c029804f008a050408e885b10aa215c060822500e701cc0b1411d82820414001803301662b32058c32102dd023e0f1889080c3141c03084f280e7145c289850909e2018617280f0800f01cc04a8007000600bc038800102260414029808f121205bc058831b00c1023e003800b000600bc0388001019e04740898105008a07a448980b1011e07744df411d800e01cc03880010226002c001811d016202ec485411d82de0c6c0898105019e047427584e10a0a06340a483dd122105be00f801102db0ea416b414989d6138c0fc8bae823b00bc06780451216273404781e31371001e039800b000604140388001008a04740038141017200bc08280cf003e00441ee83a9012a0b5c18d8acd0292063449481e91239047605c8073000600bc082807107520e9c04a811c829302e42be411d80e20f740a08003019e002c0298045003e004416b831b064204740a4858f159a245c48c8915065e0ad41c1818d0bd6141c28784c10a8a133429f8593060605bc0b6856f075e128c2c54149819e246c508827314a6063208ec05f00c6245a039c00b000601c40398000800f050405c80cf09d6089427084e50a0a2afc11482e905ca001a047c05f011d046e17b802f019e014c02289c313c2046c487805f0162078c4de808f82d6023c2c282e1165d046e08d81e31379046e02989c3005e01140b5811d064a07a44ee89c900c60ad459784ea811f05ac02f80b10b0a13842828abf009603c4171808f037503ae26080d986c2136a039c2f7022601cc06c82f703d2035c4f040d9805e06dc4e44073820a044c06780bb005e011c2708505031a0bdc029807307be282a039c18d05ee05241ef805510e629240398271176501c600180010016014c03882f7021203645318a0903d2286c05d84eb044a138455f81e313e2148c0b5827114ae06ea06cc00b0006033c0388109009e01441f7811701d60f8c143809501b103ae1e183830732170a06cc00b000600bc000805314d228344928a6113be017c15a84eb09c2012c0f189f480e3002c027807106560cbc475828711cd01c606c804f000601440388117113e014c45b800101d609c413a8bb311b103d609e85bc81d7))) (q (q (ReplayFast.packedGroup 6 0x2caa2abca7307170e2c2c9400d8ac60032089c1130975154628986f88a9f068413645438a8613022a6cbab14e5151625d85439502105229fc56d0a521052114c229082914f65ad857e8a7712ac1b183c5158a132223ac02508e914ce040813c8a57047c09b4529830a09b2293c3f70899148e23687068a332d2c1d74071825201c41df451386c20e02288c3b50a1f157c22543378c0a03b43784141860200dc0a08555023e159c19b8294863b0d4418e450d82521422271c4a509c51426548826c8a0f0a14135450586de1272281c465084511de1b08b04814b0954270802b08ee02941548ae4835b06b413644ff818e13f6020813a89f7119413844f986022db227bc29516320a4227ac465095a13121a0c341062913c62108b331555031e09b813b018e022a275c36114fd13a600b802905ad1396000826089c70fec2318334899f09841474477899e11da270c06700420eba26fc4a1094e128c3de44dd96da1c7a26dc255034609b226bc3fb08c61132268c4a7094a1c6213bc43d086e072423c410f86a2043a08ec2770b2615dc35d86bd0d860fec2368b290d761af408e86c2899f029410644cd81d21b0a0a9c153026d09de552827689970a44149806904c111f60338069052511de130802b08eb04941d7426184c2098c015444f9566058a21fc3fb08da2ca45a24427878a2e92211cb3515491086233848087cb10f421c83cd868e0bc2157c363055d02fe17480be8773128425387c0876f03ec1d043af852a0a4411b820c874b1264147439984b60a74147438b87ee2dea0bec17d15510c0e236830315622d121c2c2a9051d0e0e59d8b74862f0af418b435b86062ac41ad438196ea2d642b9435b88da12a426242fb83960bea1aac6cf0dee03b43054339841a0a3a170c0c7010d04c609882e105250cde0fb844e866b0ba425f85990aca109a199c3f509462a0a196c41d05a22bca195c36d16e50c0e1fd846d089501c60388afe85f712d402f42f9807e0222175c1850435035658480d485cf0dd409683bc85cb0ce418a41b5836a1df2171c2c3067e0c52170c13115a50ade12d829f051d0ad62598440855f0f141d842ad94e20df2143c06b057a00aa13fc0ab055109de555877684e7059c59040f186c203c2138c4ad0532131a11ac121027103c60788378845f049409d422d89660e5a114c5570ae5077e2518adf16d9038e0b680e30b5506e61d38396836f119c29841b585321c820d9c34308f106362c984c082fb0a5c08f829082ef047c14b856904a20a420bac57702df1604240416d8952119c262414986e212720a0c361076a15441bc411d88da14c208dcaab02272c242c94105803a029410940f585d2109a079c465001d03c62ab859b154903be221841c81d3119429840e38b2a2a92070c467168903562c98aa481a7030421d40d182fa08d410940c38ee611b43c040c1847211e2037c0b300dd02fe254896c80a3129402840b781a206d2053c031168d028e0af857a809305640244095846a2a12038c0710116005c00c820d015a0c52048c129077d023e0948073877a126c14a40718132026c1068029062901861a48239015d011e094804680bf096c13f4059893210f202bc48516661302029c255052101461af838a809f12bc25284ab1091012e4798a1f14b1012607083b6808f0d9c1de4045893a0b04204802a801f1284007402d88160c2c22b401b82ee0732008c475015a11da005c203043500260208086800f00f402e400389460fd45be84bc80030004003800b00060144004804f05ee26bc04a8011022e261c08680f48023002402882f707de26ba004c051009e221a000c3e900a2001c0278009110a00040058abd03d221fc029887d03c621ec0b580c30656013c028805310fa0fb41ef88791112015c008841f171a16e42db80590b750046027805100a621f405380a508f603cc44640098016001c028800300a6007c008802f05ee26c44c983ed130a2e4405c800907520b6c2c7840f173e2632004c0070016014417b89b10002173400481e9133100262d7800700a2002c17b8053132626c4001802f0002011411284eb09c2078c55f898d02d6148c0dd84a705c6108425d84cb0b260354069858a800f001c0018009005a041c2e680e9005a02e4001802f00e2006c00381070b9a16bc067800b008a012459b82fb171e0b841c284bb0b2615b4023844309c2171c26583f90821012601680b9000600bc0388007020e050406783ab06fe2cc2016c01b003e0044024854300e2001c0018009009600b402f82fd0a82166421f405f80e2000c00580010012006c025802d00a6046c04a81e905f60f7427c8383063627144e5891101760522025c049000201c400d8009000e002c00183eb03c6017c43381090b5e00bc067805307c20bec1708383141627cc02584e109d607a450e405f803601c41f580490012002c027801f00220bf42a0859907c223b41c1805f166e150a02fc4c10bd5012602483ed00e1012603880010012001c0058003003e004401685cd171e17241bf84a30976164c2cc85530a820bf417d8b250236170419081330b8a00de1b08378805b013c08483e91139006e038801b00120fa41f689e08037000c0838007028201c4067800b003e00442e6801b05b60eac2e0837f01e2143c2998037005a12fc19a80d90795) (ReplayFast.packedGroup 6 0xc8e30d82990c4d0b961918b1500320b9237cc01108f60d0c22e43098612145237bc29104251bd65a682128ddb101422984388a730b04596442d8a720e82215c42d0855138627087ed0fe6000c3fe44e189c20e44001869785321e2a1c8c2990f190e361c8838d093916ee2dd86de8037006c0fa469589c21ff2346ca730f710aa61b182a88b830a540ab828e8a1f061400543b1850a2a9a154c3010a1e0ec2033c09f013a01a40338517055116f60358069170d169e0ea82188b1b125424c84368a772b4422d452582122572154c2a905250cbe1978b5c8543027c04e82a080b3125402c451784b61702280c06b00d21172227c06900ce2c2a082c21f0442041456442dd86520bfc16e4327860e0f441dd420f80d201ac55c40898406002c10f80c90111058e0cd821a82b30d0c2d341438882111209fc32514b903961938a5c818b045c0f68118817b101422c40b98486083a05bc58d005502461868090816705642de406f817a02e44e4403386ee00cc037803301660394280851702c605142d280b7166e031429d869480df050c03740c58d2e1a345b485fc816f02cc05b813f089d00e601c80c489ab00fc58a41878a4a13540c346eb850a2b5a0b8c1710c8d148611c821289df1484277420588e6081422c46e1969a082a366c157051a04ba321c97905ee25c2132c01504c9159e021802b0596159a20cc4190acd099601382d881fb00a401382650581036e06d80fc80bb040407f8097002a01721a0c2bd068117c62f885eb103e0ea432140ef87fa03ba305c54903dd181618683c08be318f41d4881a8bdb056c0804567808606ba2b1c40705de10f22a5c3510902152c208452787fe03ba225c311077505c60708171163d083e1fb85630ace149c209417582ea112a0c0c20f0416060422b40c188a603022f5c3ff08b117a64ff82751445179e2028aea8bcb0bfc22b45d3830a2c7a083c109020e228a247c251091d149e293818503ee086a2e7caeb04060e92198c3c30661173612c826a8b970ea41be45c992c6233c08489a2873b026404d8478873702a40558478868b019c03583c081ef03dc1ce83450735163612f858c818b031404545c7819a04f2156c001055909762018195038609740c145c58386060a1ebc3bb07820f5c0ac80ae8b0b0b4c2c2441d8806065c20e414f829e29ea282c02b024a132a211c4b70a09013e02784228b8724cc44b898110d1052625981488b83019c03482948b7f0c4415f82368b7b057c14845bb85321b121eac12707a916e6118823308b103f60aa80fc8b6f05e4108443582aa036c07d410b886a251c438810b127110d621a8887021a261a21ac1070212227a198c33108690a9e1ff82a6868b0d1417945b5944628d42618a38862b0dd4093831506820f0218ac3bb077a0c540938a8e8b67048c1de45b18b1209aa2d7c4b504be12722cdc2bb0b11163e52d88f514cd163625b81488b17107424c826c8b13095c12c802a8b0b0b2c2b7425f84ba097a2bec3bb14f515d60208588854f0a9c22c457394d629342618a6884bf097c015456f96de09b412b802a86e312dc1b8825f09390e1e1b183c5070d15461e1800e8a33021419444cd8fe6133453687e28a270a643c4450d82ce0fc2283c35114d9138614c8792899b1f541a887fa898b12842b742a787fe11741a1819f054d11d603d813c87ab0dd41de40f987aa03e41d04423894620a2153c41d0436110c546407387fe080c22c8423025201cc149823f02be0a9a211c423040602140cf821e8847080c1ff845d08b20d0c5c043b3898a2c6a1d7c423055614c21c0c2990a6108365708ae482bb0e740ae8396803b083400e84c10b2615b45ba86bc85eb040c09b423782520f02106c01d0d81039e04c80970551029615d82f4803f12ac073401d84aa09ac142801d014a09541368a9102420fb400f813d007e064c04580990552083457240a584aa09b4548812104d611d41d9401f84aa09b4548812104d611d42708237003e029211bc2c70ac108a61e28380803b0ebc12a86bd04520ebc12d825504a2007411b83f70d6e1ab41b084cc846f08dc1d744d381da268a266c4a709a508a611483ae898b2c9c29343af898a0ebc35986bd0a261ada262c3af003a04a414882970d7e133435e43af803a143426283ae84d3158413444c5898a1c2426285570a0e1b32262c4c501aa1c32262c51301d21bea1d7c6e70dd21bb4074c46501d20aac211438186c62a5a00ec01d04aa1b0211bc49b02522bd41f381368453095435940f588c603d2038c3cf16710076038801c82df15b40b7407180e21c2a0a0c229006d01c637585190aa1007600e86eb00e21be437081410e1501c63858129052a0ebc01486eb00e20f4418a83c106ba0e0200ec70b0e22007437c870f08ca1bd425584c4803b04a41488295046e00740b281368adf12ac25687aa8ad30a7414f801c898b0f142b484c5023e16a42b782948ad312ac1e28363158a131200ec4e102520ebc54c801d015e0c1c1e880908a3304a41b685188993125c1b483e4808b12cc02240e78ab229e41b183c5071213240738b968a33146425b856887670df41b480a482fb0f142c985910aba29e40be83b28adf07dc2bb85268ad304a459c83d909ed02960c981a1050a02922b0c193034200aa11dc2a9047e08ec21d455f86de)) (q (ReplayFast.packedGroup 6 0xffc1b840f7896e03da10ec2f904390a7e4678963021a274a140c36d07b106060c0845a84a7094c140427d853a0a7c057405381b6014a129c25304fa09aa1b7c2cf0b6501e619483bb00f20d0a195c3cf065501162b0836f0089069e12a81a715f604942ce404788d2011a1a7cb51069d1c3e5a8834f06f904660b3813701ca0462385c47108e602ba366c2d505b60af4194433f88e22e1419f8514875f0ebc28a4211969a0842134c3a904d11a5e125824d015d053e0a7813a8c372c3c1be836b06d20b6430d8041029d010e246837d00862dda30dc4fd05b1056e0ad83a0889307943874233846621220a9c15702a50006000844880c30004030434380020d0a05bc001016d0d3e000834e855700041554261800209821ebc00107ad09a600082688bd70004428432d80020cb2022c001008914e600085388bd3000430d45af800216ba200c0010801159e0008566899f000426745b1800216c2282c0010a090a1e00082868b1300042c44585800216122b7c0010add097e000825e8ac300042b044cb8002132a2eec00115d9176e0008a86815f0004057402b800200aa2d9c00114e1167e12a8289163916762908aea8b03061420a457b84fa17b2097c12f077d15c60fb824316d5037e06f81368ac7021410f40b989b202e424143a584060e9438640c98b72032412745358a6a0a343024535861a1c2422d8405158514a657b8091092e14a2234c469161d14a618687090d9a0efa292c4431621112e0008343089600aa096c00105b21814096870a8a430004528450f83462ba2279c07b07a113c6000808f15ea07fc1a1414f829e04f2261c02503fe053a087c10f097503d61fd80f4895706a41104419883209aa246c41904d911fe0cd8b008163128c23180b088d70214110446987c22e52229c5e91345112624d834304120a5221cc20315f60a4c24c825b02be15ec575442386a6293a20cc49b06f9050e0e981428813115c22e82390dc1101e5278a450892284a1b9c8e914be0bdc52a40d181a2086a122c4a5048902de21180b686870dd41b9802a827f0ffc158859a801719843248203027e2bac00584070df1002e239800a86671c341a18aea827f1014005c66b0cce002c1ff8665027e119c337413f8cda192433084a301620ccc121850e80171984324870d15d60d0c23086670cd604fc3328409090616042b68b1f030a2a3400544098cc21924121800b030a0ccc33644078cc219242f3866f08c2101c12d865f04e216ac2ca84ad097a19b2203c6610c92179c337846104060a3c14b85310cd904fe3248661033e002c3c980c9027d0fe629288c687a3080c10e406180d201821e4cacb0d11052e5558add09ad05160a2814b13110f1e2228a368623102c188845e875f0444220430f861e0eba130c2a304c213da1d7c3d1077d0d4e42285b2869f126c1b4836b0ac209b2192c495093210e2004c00906510c561a1831285f71c1c3bb42b188e61452155c191033a00aa02dca0300b6284a14dc949020e2622148c1d701a208620e6ca6f039a08f42f542798d2e1fb2123c499092a126c5a680d10a4210e2122c4a709421eb20f9c02503e508a62598406840b0a245b2417b881208120aac17b083101be05d806e826b12cc2b140c186860302072c1550269032e06580e483f3129419a41f3802a0c520dac4ab0451013e250804e81f312dc07c418d812a07ca00dc01b03e5058602082bd064a0b6205ac23908a62b82049c529082d01d6584818c801f1dec007877c80af0d2423c400f8e5e1de402b83c3001e119c3b88aa50b2615742d28297036a096c3348291023e04a403a8761167e1d2203ac4b50396096c0df828305222cdc06d405780ea0aac3bd877900ea1af43be80570e7a024c383876909422a94298859308fe15b429b80b481271de40db877080eb015c39e877b10361de202bc77d0ef612843bc85dd02c2167c3b48aa509e2015c2c985990b22090c12282470ada1364297848108d2024c03a81f904f215c45ce83f9150507e6246841080eb024c3b88721039601d2049c77b0efa0a6c17d85a507921d5203ac6bd0636176c2ee84f3012607e4158866900ea021411081e312350bee3bd877d053616943978669078e01c43b042b193fa0fa44ff41618b3e1da43bc8353069e1dec3be8aa50b3a14d400183af08d611fc39782fb056205843348b210d790bee3b8877d0bba0a5c14d81b50532130c17d8093039628440f489f8875f1de43bd83af0ef9167e3bd877d0ef21af4383877108ce0eba05ac411063e2cf41fc80b5006a13b62cf84ec909308f40f9484785aa0b6c0208328908b2114423846d109521162328467108916ce424884f08c621320c3c16b006a061a1ebc3d7061e02bc1ecc3d90b6505be232816f16e9166e22e8457047211ea29ec53d0901060e104818280ab01542cd432d804a00a4274832d05b5214e01f813a865f018c197426985120df424d836906d609a2428c1a90add20a62208461001d207e22e821f06862e0a40dc35100ad1ee61e985b28f6300a41058211047200b23d5c28904dd1e4e101821e835b126c0d64407880e0bbc21b46fb89421d9c25084a70f621bec388c19b0dd5069e0d38b0086c70964581417d86c605f2387c2f502291c36101845c8e1700ac20682090e130c3422e4707833e03ba30dc23f1685) (q (ReplayFast.packedGroup 6 0xb7c18d8085124200d403b84ef031d0b7e14584a7152a17ac3a94249817e0eac1458a3707161112080c4a7017e0eac2a2805f07ea0b7c076821900ba078c0f681e903b6040437483350dc904060b181f70492037607f8101020617b406e802501521bda124c98f13362654443816b044a029c05d851b0a3e2afc29681bb029609222a2c0bf0a8a1aca19ac3fb08c60cd43714545817e0a2c1d58a3714e616642b284a70a8a110c0cf874b03621d1a2a2c0bf094e0a2c1c183ab0c52086440944d396021b1205cc6930d221a3c23180b887eb206440a814b01620a7c37142eb894e17ec2fc85f7029602c42a285f303ee090c17542df8c5618bc0a580b10c060a7e0fb824302c501764d9810100ba05444be88f3021a278a10cc21900ba134a10cc4d30202054414f40bf87ea086430582df094612ec2cc8565017e1c6407a87228caf164c2b6865196ea1c72305c3f5017e1c8210cc3f5017e0b7c38f40bf84320b7c25184bb0b3215942c9856d057202fc5ba84d0817f16642b280bf0f690fd632b860b0ca20fd416f84a3097616642b284ce8caf182c32883f504320b7c25184bb0b2615b42cc82b916ea159437880f50ee1194630583f504320b7c25184bb0d76164c2b682b916ea1bf2305c3f504320b7c35e85070572000c37f45078fde007458081a31069123e0cf81b087eb141c16f84a30976164c2b685990aca136410c83f5091e0a2c30587570ae217aa305c3fb0b32159407a80c303f117ae2f587568ae3052c2b880b08bd712ec2cc856508c606c40878185033e2cf43ff450785be128c25d85930ada16642b284d90b2208641fa848f14f21eb43b9448f96a22bc40cd8b01091e205c5ba87e70a0e03d43f54507904a1ffc2318b6089e3086c1108a6f0c150fd610c82df094612ec00785990a820b7c5a88af103362c0424788170fde000c40488230a0e20ea10cc21907ea1922267c6b501ea1afa214c3830ca90fd610c82df07ea128c25d85990cae10a42b280f50ca110a625d859114f2164c2bb868504aa10fc35443f58cb20866267828b07ea0b7c25186690cd6067c25d85990aca199c0d8c3fb0296118c05881f70852090c10c81b10c15133e1fa832d85960b4c19643f585be0fd4278869a87eb0b7c1fa84a3070619a21fac2df094612ec2cc8565099e0fd4268c7b70f661ed407a87a287eb128c25d85990aca164c2b68b75017f1eec3df87a707ea02fc3e044cf83360b7c26784d109e3128c25d85990aca1a3c34e80f50d31134658087e8899f0b7c25184bb0b2615b45ba84a30976164453c84cf0d46258435344cf8006210a0d3c44f034d12be5af84f0802f008400b41f3804e07ca197c81f08b10136026832e87af0db41eb432d96ce17aa00bc017065911f623e84ce81eb12bc07a438b808a0b7c1d5828b146e110c26085930ada003c5ba842485bf0114268838b059a1c1c34082df0d7e043c23286c287171a0402284c107161092340c045001d161600e86d88ac32e9c334454385321dba29fc66b0fe619ba212c76f0e3a1fcc3b542df8e7e1c543f987428573068c24740458572011436c82df030a068c2a186d485bf0ae4022805f166e1b4437586c5094e12ec2c98b0901de1b52022c2b900be113c12a82df16020684548812500890b7e15c8659160206140d185430ca90ae602f847f166e1c4438384c10b26164453c82b90fd21e2c3f584a705bd0ae63888b090fae1a0c3ec429180ea1a02129c3f704a5017e148805f0db20ec432682b90976164c2a984250daa068c24786d1152a1b4a247cb510b09109615c838284a70d7c247853e80bf017c1488425050a1b2c00e82530e021b243f98704884b109412a844f05221b2c13682c7152204942b046cb8522196432d805f0c9615363f9865c884b017c3c4428588861092129c6cb0de61534373405f84aa12d40e5828504a6017a3c4c255052209b40d181a1153a078c0e782d90576055c571843a857312942538788852311fc388870705220ae2341c7db0fe61e1a15cc2450976164453c82b907060b7c38042b9848a12ec2c985530fae2c2454a882285230ae4388824508fe066c3838af116a2205c25e859114f20a441c187eb05bf09e458d87ec852309143fa82910f9d0ae6388824508fe1c1c34083830d050a4624c84950976166426c85930a6e2d841a882b9063e118416f806d08820a442c643858b820e12109c221043e092c10944ed86360214493803509da01da428c5dd026d212e163877c9093153c56348458326068415645818b021eaa41fc1a104dd205e1638816906f095456381a116011de61778778902f0b3c2c4450984aa26cc08185088e93205c076862c8b630a242d847018e921c020fdc1fb0481206e0e483b78736015c1db47f388ca0e023d6c00f09f61dda3b8c83b106e20fc236c46d0701085e1e782808187030c00741f1842e2c8a095c493092e09da059c12b03e20efc24d80b283e304ac1e040d181a207c21c8c3910fe5128e25187708efb09bc0d085b085030a041b683d5076d1dee357801d0d711de624d825902b91dc625284a70f491da609283ed026d087610e821a8ec3068c3d54425834610923aac3c3069a14320abcae51522055c11d474983362c043f5473d8136093a2cec25b087d11a609982e306550f660d2819500550dc62d985ca85f3) (ReplayFast.packedGroup 6 0x128408f879716ea1e542b580710ab629fc37d41178ce609cc36440c384e60074362404580ba045c01f8035008a1e8c25284c10ce61e2c2c981670ada154c5ca80c283330814325404580ba00d402280dc822f00d408b803f040a05cc3254117806a00fc32f81530d59017601f805c81cb192c196865e808b011425140c381861e6c01b87ae81871054089818516021e1a01fc0c30202039401f8659018600fc01a8117153e1fa208bc4a7097a164c06180350ada039401f801d008a1eac2e987ee81cb00d410280c3807e003a053cbab154900fe01a80c30ec200fc05340c3894e00fc2148035094e00fc0618a9f07061b52061c77b007f00fc0cc80b90a7e00fc139803481730b240d48b6705a215ba021c167027900fe02184a7006a030c05c8b37007e039432784bd0b2611dc32940e5808602e401a80c3007e0e9c09983cf06da0b8c116865d0a460e0201fc3a702ce04f409b8039022e06b40728b01007e022c04c80e7041906b61d38133079e0b9428640b98186192401a804301860e9c25386c30d7e02e425e40c3806a06643b084a7097a164453c80c30cd613ec33740c38086066425384bd0b2229e40d88071035a129c25e859114f2164c2bb81bd04e213ec38380c2837b1e043b3830116da0bea0d8c73509f61cc20ccc035040a06620d6c74309f61cfa0ccc4a7097a164453c85930ada2dd40cc84fb0ed5066625384bd0b2615b45ba876e8173164453c859909b2119427a87550901010e0de80430a9a196a021c1b1006a1d840d8803502ce02e45908043153e129c25e85910b261b4c36882530da902e60d8803502ce04dc081813d037a00e41448114813b141405c802a808706c401a820500860b34253838302e61952021c3a90b960dac1b48b69062e010c0d6848d0332176c20d8a8f00d2027404f844f05422b442f183db0ae5010e1d48042837b00d410281b18362129c25e85930aa606f43f9875b152a1d3a0dec757152a1d2a0d8c1b1006a046c29f41b18aae06c43a88bad0e8906c62ab86b90aae00d40a9866483170f64077417396a609a20a9c167027a01fc5908b770b95046e5a981670b960ea409e813702060b4c16681170b6600e4062841c82031d8401a40dd8976164c2b68580817304940a9826080ef0a1c28c405f8e0e067c2784035806a017c03b80450f7602e40d18b010f1d02e626085930ada250c3da4077806a1c8402fc03500be01dc325405f806a017c022819b00ee19d433c8aab08c6052c2cc81f709b2160c10d4077806a017c03b80b90346134a05cc03500ee1b1400e86c880ef017c022803509be11fc3c6879108c615c4087878480bf00d4356828b006a13042cc856500be067c38384f104861c8c26f81b10a061ef202fc03500bb195c2604035806a017403b865880bb00d403b805d008a017c0d18b010db1017e25384bb0b2229e42c2805e80ef00d425384bb0b2229e402e8045033601dc58087ef12c21fda03bcb010fe9017e41d883512c220f202ec035001d0146580864c806b017402f80350346011402887f316021a2201ac05d006a017c02280b90346011458080768173129c25d85930aee154c29b81a30b1602e43f9826f03d212ac235816300da07dc26b880d017f0d4418f40b98346162c15c80b904de07a42558b13006e04cc58087e480bf017c05340b9904211b440e40a78d7e1fcc361405f8516129c25d859114f216642b2805d033e1c1c253805f018609c43c0405f83621eb202ec05f00ba017c2ab877b008a1bf4236870480ef1b5c23686de80bf00d42ab805f008a1dc43f988390d42077c2b882ff00ee0c04099882e80ef202c236880680bf155c212405d8aae1952028c6a908da1a9201ac051006a1e9c05f8bad0f3d014601a805d0de6017403b805f006a02fc3738607094612ec2c8855901da014417485070d45017603b80b9034600d402e8b010fbd017605f803500ee017c25180b9034604041d5805d1602189202ec35f097616442ac80ed00a2086402e81e903da076c0b180dd110e263c4cd8995044a05cc053851b157e0ba40dd410196021f5a05cc07700be00d405f80b90202209c08d8822820302fc01a807700be02e42518bab097502e61d5862d0e92111402e4077801e00d601a80770202068c269807700be128c25d85930aee154c01a80bf01722a543d487a501620a7c26b410180ee017c25184bb0b32159401a84a30706134203bc035017e0eac1458a3700ee110c08086c70e4613042cc856501ea1c7a080c3ab146e110c251840f098216642b2819f02021ea40d887a482030eac4f38a3709e207ac0eb88cf13fe00c40b5818b0a362afc0de89d707f611bc0fc40b98f321e7427187a080ef13042c9856d0ca200d601a805f00ee068c05c8a730b3215940808b010da5040658086db01ea1b5a05cc101006a017c03b8a730b26154c2bb81a30b1609bc0f4821b03ee2a541bc848b160211343ee84630fc101de01a805f094e02fc1d5844507060b5403b86d5066e142203bc3c7088a29cc2cc819b00ee0bac05c80ed00b901de4fb846b09da07540b58a0e806b29cc2cc8565094e02fc1d5828b146e092422180350cd6199c2478648806b02fc1d5828b146e09242218a730b32159401a84cf0d7500d605f83ab051628dc1248443081e04040cf89e7051629cc2c985530756))))) (q (q (q (ReplayFast.packedGroup 6 0x73c21d844f108a07740cd8b370512014c12a8181051e02d4037c3ed07be2bbc031c2eb005f041c2c7811b06e6053419881d700c6190c017806f0a1608ac11389fa8303118414b85310cb9051e00d804d0512051c15183c9030201340a382a3079229341f483ed01ae0e4c1754147807e042e00d804d051209545808837033606840e784b30b0e051c029804b07de042a0c0c3ab1499057608884330a29051e0fc83aa809b006c0f18b01009a1a1a0a0c4c50a7a0d443e940bb880a033c220404d803601340f180bb166e006c260859909b200fc20281e31602076c1368495019e1104230868516c219f2067c405085e0eba05dc03f058e0b3c567856e809b006c14481e303b6013405d826d09322c041d580cf056a11841e4869f0cfe19c458486ab095a0a92067c01b0512078c02681e904da095c580842f019e161c02082130c99033e1d582ef04b2095c58085bd005601040ae40bb96020a4433f4083905a0604323404d8036078c0f4848d010500c646c8a01142a27a44b289a7148626dc51d80bb0062089406781470099020e16a8b0107920a8c13681870282020a0c3c3c90546004c041c64d0442020c0658055053d0506034821b0281060607687c482e305ac0c381ba82bf0df457e849309910576110864c80b7101c02d4107841a041c43a405780ae01040a7415191ba2e4c4ea410b821617ca0a1c5b9049d037656380dd05a9022e008803f0546022a0a0c03f0ba904e61d5829e8233068c2934115880a0ac40de410385321e1206ec2db09220c7a054c279167a1a52045c69505c500ee58b8181058a0bb42cd402382e2188414c864680372a74011801b002209a401a82a30541006e135802304d21264280877d003202a401d820504de059c0a08199003500ee1348023093214043be801904de022c0cd82730346111401d81df06220dac10a818c815309a424c85010efa006424a849b027209bc045c19b00af09640a78273018e022c04b8a7a807700ec011ca9d004500e6073823b011608d2011c26b054602a41348119004608140b3813d026e040c08a803905ca00d434a8a248047046413480230efa2b3c050809f006a11e40c44023857609bc0d18119093602a4134858d00b208f40e880230736015c0d983bb01b9008e137805903a2163411e802304b203fc15184710bba170c19180d791ba27544d480d712cd046605482690282046419b414184de059c22441198576096405480ff0032008c2218499092a0a8c1348b6504de07940e98143023200d41ce814110960eac229815e8283022c09e83ed03bd037613480350d2a09bc0c28b6504b203fc00c8023054629ec063884b04620374318863b028218ca08cc26f030a096407f80190046126c238847304e61774428813d0b86022c1918097057a29ec1dd83c30c1209140d440a9953a09ac2598269093604e408c81f104d212cc24d80a904b208a41778275026a08f41db815d0a1e05420aec019004609cc18583e90a31054659b82d482730d1409983cf0efa0b0c0dc8280815309a419b80a90886126425982ef06bd02a6221849b096609a421781f10152085c1e781b8815302a408cc3a7023102a600c802304b2126c2598b3702ba0b5405483df074102a612c849b086a054407d813901520e6c04286e104a507c62e8877c831f02b413f403b85f600ec119418980d601a415185ef0d2a101a00dc13d00722d3c0f88099003500160c48005031d0dae01c85c686bf050c137433796a21df219ac40b063f1ec412442fb8132026c23d4233846611ec39e801a85e7144c3f142eb91ba292c17b8a3e83eb236c51e82f7149106b60d681f485c71114211419985c620fc0cc801304de16c40c9840b01c90b9641f8199080a09bc0c980e485c70ea420c40e588ba039422b42df850e10220b8c6450c7e05c431d4219807e1a1a0a8c15104310a8634a8353144d0a7e52388d905ee28ea14dc445149909d624a877884d32d94134427384aa16243d8825283030bcc5c48b17015a0602134ca9d0c99094e24c82490b11082e105811282bf1724310415b892a126c0af815a84930c2c22e4239903608a201dc03b04dd08c61fc899c845b0c2c55c42198b9a03ea06ac0d505b508365c9829a83f312cc202838d087907ae5c0859a83bf1c3c16a4107820e222a0ebc88b04ea22ea0decb4108b906c625c8538835b10c40f741a9967a169431e419980d60c2c2d8417382220f3422f411b8c3a188c1e2861e822f029405341138df21162080c09b0b35014e2bd805281cb08e410540dd8c8218dc1dc8b3c81ab0aec02540c3905620c41e2884e814f234c51982f714550176200825f16f10116235856304621bd201fc045007e19dc01ac045007e00d402e87b50ec2030a02ec045007e00d402e8aa10f3e03543e0405d808a00fc3e080350f4e037402e80a70f3d0376022803f077200d43da81130f3e05cc00740c3807e1c84022c0dd007e1ab401f865f006a059c59080450e0e00fc06184df097a164c2bb80e50e461c5438f84f90e350396099807105fe137439840c38186037608080448187030c01f8245097a164c2a98719152a1c5a061c045007e00d4072805d9542046a022c035007e017402280dd022e00d401f805d008a03740618383094219ea06ec0dd0f16167c36440dd8332059c06e81370912) (ReplayFast.packedGroup 6 0xbe21a81091369005e00d8289002e0024222802f03362c0413682a3093200cc27082eb07d20a6a019cb170b42115a017c01b00121114144803b032606840ee81cf04ce00bc06580510546138406e829b11ba0fac01940518036099c0c98009089e014416a8265166e06c2028c44f06ae0c841f4859b108a124441b402f808a00ec13384450096014c227805102c2023404382e1012e026c07383df09ee166c1758079086a125c24883a1005d014e15184e105d50146022844500961b341338b3709720b0416c83df0b1e0fb41bb8185088e113c2d98053093a04b4194845508a2041c011811b09be12fc2c88a79167a18d42f889610c7101160528b370b0d00ee2228b010546138446e896700720bac14d83eb13aa04342fc85fd000617da01cc03b0149002600d8289083e00240f6854903c2076401c8045006a2c0413682a30d2a0c9402c834708f2088c50189eb02e2248a022c549027a09b45a8816502d21c2c192403980360a24004801783ce07842a4822100a1002600d8009002e066c5a88b0104da0a8c24d8495093200e401a80450d2a0b5459b8057048e016c02a858d04ee0cf4175405b803201fc2d383e480af005c004819b04da125424d8b010072011416a801b166e00d434a849916a207a40ed822100fe0154220846100ae2104427884d10220fdc2a54057898a131c2d684d90fa62d843fc4039802e066c004826d04b2125400d8b0116a20a2401c833f00ae0b5430d8b3707da0fa407f8aad00c5015e2358b2102ca1a5a01cc009002e066c136825904ae126424a825100362c041518b51051207a40ed846b04420b5430d8b3700fe02ec1f483df019e03fc230844b00721a540fa80c30282020c4088351134900e612284bf0b2229e4297803905e601343ea810f0ff501360818427021e1f9201cca7d0fc6189c2588794802f002400d828900de005c1a7870f166e00e401a804d05461a540498057039e099c2db82eb083e10cc088805a80af2dbc07f83ed01ad013601c801700de02d201cc01b0512002400b8b37069e2d44037840500720a8c0268185039e099c0ae843b093a11cc238849f10a21774054843501ad013600d80390512002400b870f166e2d44037826d16de125412b805701fe013402a844b07ba0f84031c2a305d6041c191404d880a2d4400c804107ca04f40e480950bba05cc5c2403980360a240048017166e0d3c5a8806f04aa011c5808053032606840ee81cf013a057421d82c7057a11cc23884ff0bba048409e803907b61354031401780de002400d82890126005c13680af1091005e004804d0036005c01a869505460b545a8806f0512126c24a8259149a0eac060858900aa08e409a40c187da14ca026c2d500de002400d84050126030418f804d0a9e0b6a060c289106e2c04057c4b303420eac06a406f8012006c14481e903c6076c5a88b0104da125424c806f0e1e2cdc40b80af07da04f40208b4f00aa0e7422040af84b2095c24c849504a22d4402b80cf0176118423984710bba04f4020844b07861b7412284c11052164c2c8856d0ab202bc191827905e61044245838901da1e5c08787c2815f1b3c1aa827a80df125424d82a305aa013401a82110d2a01bc049c57507de04f2037c2590932125424d8b5100de0154220839b01f60a7c1d58217085a037a037cb5109fa01042998435029e05940b48327015e0904217842d0271013612c825709322d44072830d00ad005e01a801d0e050026004806f002e013459b80c10926125c1b4833b02560cf421b4009803601bc00b804d0012066c59b8b0104da125424c8247012601640ea816281270aec1f281d501a1002603780170126013459b80b505461a5406981a105d60aec0888aad05b2026c00440d3802e006c0268289012601bc05a82a30d2a060459b83ed16de03fc0a885fc816b2cdc00d82551602064c0e780b5155a034a05ac0ad031e0ce2037c06f002e02d424d80c187d20df205ac06f002e006c02683e9029901be00b8093009a01bc1518695166e02d424a818905d502d600b801b009a024c0c0837b166e01bc34a82a302ba0baa037c01b0512005c12a844f166e014c049804d160206040ee81cf06f6057421d8471016a0a3c060806e816b039c2f481070bf9005e02680b5028e042c065864d0336005c109410b85aa051c05a804d00362d8c085819b002e09b4068821303aa010402a8058828f055c05a82a3079201340a34157803602d41e482a3009a055c24a82670c9a2b3c0af805505d5057e00c8041108e087c11081d50dd9055e578810a828f0fa4526410b8c9a02d6026801b04aa2c040cd81a1039e02d408582d50b0e0d5c069c0d302ad02d600d8b0103420a2402680d5075612cc41b4093809a006c1448147166e091405a82a3030e12f41a680cb0b321504049849b04b20df407f83eb05fa041c19180328127006c0a38b37048a0a2405a84bd0b3215042c9856d009a061c065834d054605341f582fd012600ce4b389d51246043401985fe829b05340af418785462cdc122803f00360a240c084bf0b2615b40c3849504b203fc0c482eb06460fb4083418985760cfc1784187803606041bd82a3166e05741758093812609e20c0c37d02be126c0a6c1cf04d902d60a38b37007e01342278255160221140c981a10b6605741f4801b1602)) (q (ReplayFast.packedGroup 6 0xf401d827d0d2e071c0fd405d809e04f403684bd0b26154c2ae806f0a6e017202fc00500aa00cc02c804f097a164c2a9855d0072000412d8067006a059c0378537008601b402ec0bf00c500d6094829503fe00d427e83428073001401c86ae80b30164000803300aa0014357805d096e2a4c0a7807f05ae0afc15d80f914f604dc1f683e7072d0176234813307da02ba02cc05500e200e400084b70982164c2a9803300aa000412d8011000a2b6c03f84fd043e088409e828d04860fb41f3805900ba01e202cc57303d216d201cc00104b600cc002811c806f164c2a980aa80670ffc107805500020014019805905a60b2c01b805f0072022c01583df07aa013c25e85990a82133425e85990b22156426c85930a6e020c04487cd0f961ce41e280e281071f843f883870fc9017e00080550066008c01bc20f05960b4c12f83ff00e6017c049403380aa0264054803707ce0fb401c83ff0982166426c85930aa614dc000800500662a4c04d83ff041e0cac5b9814f0936020a054c005006e1aba04cc03700aa02a402a83ff006e13a41058099169e04f2057cb13027900de02a8001000a01cc05784c10b26154c01b40af80e6096c26085930aa60ffc25b849d06ba02ae1bc86b281532a4c1ff813d026e01fc58982d715f2166c15f80ab069215f204dc731009a02265b0831d08c2179201bc6c30d661afc35d8037152a06dc4bd86ee80b3083c17c8058810f0014337405f8386060a02ac001000a015426085930b2215dc53c805e8107010405b405f8cd219bc330859d0ccd017600780b10a061dda02cc2d300af0b2c02e403d814a0c5c1a5403587820d041de400180a200d402880010106001438982d30596083c03984e500ae024a000c051000200d2011c0050d5d00061ff808300a20014000803d0e62008c0188707152607ac26f80ab097a29ec2cc84fd09b20a1c57c846116c21c52011c03d00020ffc07784e9004500f60418051000a01cc356400180a20ffc1078005000200f4153803903fa1c1c01980870516017c044824d07da0f5c02c403d800a00f40284097855a1da4015409385a60b2c015808d824a13fa045c2d30559021e0b380888107014401a808700a201cc041408988ea04dc09e83d7024e01fc25c80fd0055020e25384bb0b2229e4002873101de020a043c051010e00d2037c7630e7e1d2c037800e810f014400280870d5e0b4c165820f09ca027402bc3ff030603bc02b4087810e129c25d85930aa6001435b80370d65021e028820f000a0004357403d841e00041ff80ef00ae2a4c274820b013202b42dc813f169e0a1c01e81ef00860a2a041c73512c21cb2000c1290b7e13f426580010f72098203cc833006e2082037c52b09d5018e39b80370e75015e1ff8a6f039a07040894051807e03bc02b804b07fe01441868ba10e1a166c1a480ab025d014601f83ff0096014402dc203065d01661518a2314520bcc174839080af00fc02ac04b00a2014e04480410f2501460028660809b1f1c54a87c880970014324403b87e20d2c2ee403984020a9a018c201065d00be42980c6800b0ec40024023841602b40f5401b8386071c105401788b2116c205831280130d242cd4005804600fc00280390ff100160118039002e00e415180090346006c011803f0d2a00c41a9801113da00ec15c840f005e162c00281e903b607b428d84ab08d6285c50288df157e01fc11289d7095a0b5c29e82bb05ee290201dc03900460862018c2850011008e01c80310ff200c401c87fb003600240d18ae9006200e40f480230a62118457c868505722c4c11086da8063006c01c803b001204640d18ae903da076c0f4828900620cb436e40318d2a0a8c1ff803300961b74255836308d62c4c03f82d715f2166c15f80ab069203ec1dd8a7b160612541d083ab006228040b589e880971b742558b1315f20bec05c8a5c808b2dfc186859a807700e4151800902320ffc019801b03462ba40f681e90512137c25e85930aa600ec02282b90dbe12ac1b1846b162601fc16b8af90b361f6c15f80ab067a0d2407d8a95160612541d083ab05e60a7a022c0090072011400d80090232068c574803903d2083c32684ab1626010457c82fb14ba0b242b7403b8036002408c84df03462ba425e859114f2166426c803907fe00cc0f4828900760ae4136849b092a095c12c804b095611ac5898af90b36118405583490a6203ec1d083bb009a0bca025c3ff05be0b4436b80e108420d44081403b80760116196864c80770ffc32684ab01722c4c0808a5c8073136c004402f807e1b72011c2990f21005e01f87fc8013006c1448009088a005c01c80350022022c1a98255160225fc0c281e103362a44011802f11ed00e600b801b051200e42a4813d02d2001a01cc447002e006c004844505122d4401d81850326066c0d082670072011404e805105660b0415e804b093e12e41ca838f06fe2cdc2c782d506620c6c1f68107028a0dcc0118305097e151c2c9851d0aa60f2c01b860280771114580826d093200e4019803b07d20fbc59081de80770a8c175804b06460fb40838435026d00e6151844509c200e4175829b0aea0fac09e4017803600242228017007e00440458353007623dc0f08b008077002400d801701160954144803f06a600442228b0112fe06140cd8a910046) (ReplayFast.packedGroup 6 0x258423080350e51023605080050bae01fc008872881170b2c166808d07b100d62f3875e80430ffc0458b41006a0082049c46108ce028a03fc0050cc501ce002876e803b024c00e405580d201cc02a407b80f601fc011825b04fa2bec19981250a4102b623285790b560eca053c1a5014d02ae002872a8153001439340a785a20002052c9770d5d028e05e80908143001435b409f800a1d9a04ec19f00c901d6002876480ab080c02a807481071c9c35880770e7501ae12a808280d301a4035809f014214ea04dc00b0cd90266002876c8117116418a845c80f3001402b407587fe116403c82fb0131015e012877e807b0fec5ab4035815a0c4a001c6170006184401a800300ae184201ac0350be9000e01e86190c02000c307403d807a185a001c0750006184a03ac203017a118404d40038006185a02bc001033e180201ac0190c0100ae00c8034804b1cc435f8057004a003c0cf8052804b00943b180570d7e1e04223803f04b62a940be87570b2229e42c985770bbe10fc335877300320ff40a4855f00560002012c6bf00ae00d403a8b0d0eae29dc2c88a7900ae016423087810e622e941e1802480eb015c398866b003200fc12d856912ed015e009874b00ea1daa01ec4c10b2615b4013cb75001d007e1c1800e8027004c3b18731008e19aa009c01f075a1e04009876b154a009c39885930ada096c01e817d0ead009e3c08723007e1afc39883810406118400b818f0b9d004e00f80010f02177c55286bf032e06ac1b8861500261d5c1d1808a803f1e0459b85df0cd6028c0138763154a16442ac809d0ed6007c0034027804e015c1678520803f1d5c25083870e621dcc12d81cb003d028e33580a30f01007e25a875709761e0400f8590813b027433540138b2215640da873100261c8a051c4a1001e02741c1876a813b006435f409b8c2e14c41c082970c1a008c3074093810a0b741a6816e80ef04a41018092806b067c0004027824e0dd4302402585ce0ffc384820905a200d200ccb210032083c04283ef054e2dc40fe85dc80330094014802700320fbc03b402587de067c04d8025010a08bc109409b810a0ca41688b6301360c1c0158a8f0ac6130c09d409b82d2059418c83e707aa12bc015810480ab01cc02a40998b72087204ac5210011024e21c808e805b0bfc386802d00d90246002877481070174573823f034d016e002800e80ab0ffc168803304062bac386822d08fa13940ac8afb0b82015453a803a80a70ffc039820300b61c240294081840604c2015c1ab032e00aa036cafb09321c32030c30d00da0244059849707c60182010cab900422d0203ec1fd043d01e61ff811280cb0b34000405987fe2e82018c2c905a2097a008c25b15ce2bec14e802d00220934279402d8816049429082ab00fe1e4a011c25b15cd002657b830d0011004e12d817c800f00fc0058007005a004c59083ef0a320b3c035830d055a064420680308027002c0038085007e004c590816507de2dc4011402d8016001c04283ed0279008e2ee869703fa2daa003c02d07de001c03c82c7007e002c0328081159e008c29982ad09ca05ec1048384805b001c03c82c7007e002c0328081080a2b3c00282cf055a00940bd802d02ca05a42ee870b061100b6145803f00160fc403e8059014600b203ec2a30b76288a003c03f001601942078081080a2b3c002828b00f2024c1f682cf027a01f406482c702c2027404181c5000d024e03c803f001601942078081080a2b3c002828b059e024c066816502d21c2c0a18405000a116404a81ef059e0262049c13d080a15240648161022a06b428a4081800a0a2c20783c701020fb41d18005051611141f4813d0a92045a040c3ed000a0a2c207844507d204f404085490b0e029a041c1af02f2168a030c32908ae117403e806080cb00fc005840f01262da41868013013602941ab83590106101428a806507a61c2a041c40f007e002c5b480a506ae0d341868b0d088a13042cc85410152166c24b806d0546020c52640a996d20fa4052c30d108d026e2df83348127002c0b3803f01262b3c20280791542172c1d482c709260dbc0e283e505ea031204cc179035d024e0058167007e103c03c85cb0752125c04983571512166a049c3f1027a0584004408385e629b41c84079800a01c2004c00908ad01c6260859316121aca037c3d5006900b60168459041200aa003c00703dd01b6186823680cb0c345d080630e16166a031c30d02460efa02cc0590a09002e002800a80bf192423084670bce199a005c00b007d0176101838480b3082423e4033861a1c341d284970065015e1b38ba115ee11842a840558406179c2398384801b06140068416809f001402780010cc9013e002800b0ac101361e282a8807b2e8c5bc403b880a16ba01cc40b049100d65af844a806714d42944021815a04fa008c20315d617043858112800303bc0008055006600440028039006a008401d8735000a1cc402784bd0b321364002872f0a061194121821b03ee052c5b087cc80770b2c1698365074603dc02b402180420194109403584b6019c16982cb012e100c0ff85c48023001402c80390066004402784bd0b26154c29b84e9042601b439880bf00990046002805f00b20eac01c803300aa000412d8067006a0c5c00880a500ba05940b483ef07ce))) (q (q (ReplayFast.packedGroup 5 0xa5c052803e8017000c0554007800600143958005000601cc00385d90d72004403f4007800a0094074800e80070144024800d0016001c027801f00ea13042cc84d90b2614dc2b68005000610441f980890e61002e024800d16a9000e01d8007006e000c01f84c104b6164c2ca856d0016105401c818504da1d0a005c00700662cdc0018801094a00fc12d8b3d030a09b40074003800e00cc0248b3700062014250805d001601ac39c4003881e1294001805d809201a40088007009e061459e403780ba001c01b405d80ba001c3e8405d954a164c2b6800700ba2dd4407405d800e00cc0248b3700ba008c14b85a50a621184575849706fa200c1f683c5006a2e54345405d8092002c035802480a3103c001403b800e02a201cc4a10159007e26085930ada10442438005003d00de00287428067103c00382d4804f158c0ff8015858e00da003c4c10b2615b4002802700a2001400380150a2e198200ac00500a2001c33080250982166426c85930ada0124101825b07320adc14a80330072020453a80150076044c1f98413030a086c121848300be19ba028c0790982166426c85930ada01240428069082e0614235807d048612141a68b710bba04f2024c00500e2001432486af008e00d43618aa50d5e103c59b86b502fa096c001404382520c3c0478b95040e1772020c439040601b457d8293073e126c24a825b04c6056c0dc80fb09cd00de1678096805f0214101879307a2004401c819d0496139402e4017801200140018017033e1922010c19f0011005e0018009007e0014107819f01161aba009c2cb041e159c045802f024e0082004c03f001200d4001800100ca004c00c800501d61aca004c00307fe01945748001002600640028061061a1c24072817f00120d741b68245006e12f2004cba108560022009c0510007001403f8003000e0b52001c00b007e0104009807f002e2a942c88559000e002c01f8b370e2a000c39c81b50105004e03f8017154a164c2b6859909b214dc20883f3007e0224009401780fe001c02184c10b26166429b84d9007e1cd436180170e86004c24c80888087002c023873480830ea42e5804302ce2d4c0a9849702c201042ba813708ba0dc41f88209009101fe00286b9000a1994002871d00fe2cdc1228005007e02340028542811b12f42c88a790e561d4403b876f006a0f14551407f800a00fc3a2809b0d721cac03b807f01b200d203fcaa50d19005e101828f070a063c11f801680f71194007407580f61e4a01ac07500fe02840158075006a13042c9856d000a003c5ba875c806b00143b18075013e2a942c88a79000a0284046871b0702) (ReplayFast.packedGroup 4 0x1d32004c0010f05001e000866c800700043c1807b00ad00060038001000a000c332809d0c91001e00080050006005c00380090d721cac28b802703220052004c007059a0002003c00700020014004802b00ca065400940098016001c0338001002e004400280030d72000400b800700ce004400280650012004a003c00d0002001c0028003008e1caa006c00703e6000454d8005005601940ca8566800f00d400680070002005c002802b0a2e1aba006c001002e0014006802b00ca06540d285b3001e006c357825b0939006e006802b0002005c260859114f2164c2bb8005092a12d435d86af0d8610fc35e400f80020194015800502a9003601a80078006000400b84c1000a1cac59b825b0ea205f40394001800200140018665000200143308001001a067c260859114f2164c2bb80210e0e001c002805304b6003c21f8666801b0004025400984120972003c08700030004003800500561b0a000c005000e00ac359800101e200d2000c007000a009400083c301c603cc007800908c20014003802b07fe2e8457c85250d7500260038551000300140128001001a003a000c3d516be00ac1ff8043014e01bc0148195031600040048031012a011400d8059061a018c24983bf0b2e0a0c0df80da801b2a942c88a79094200ac00284471636)) (q (ReplayFast.packedGroup 3 0xbfc1a881748033159407a401780b6007c2338013003200d400b8b370015006600f836d00320bfc11b800680330d6c1e18af5000d005e1fd84a9007a0c041b085790a2205dc18140118032001a006c057000e005c006802d0049003600485a90406005c010827100220032012c017004a00d42ae8009055e005459b800b076a047c017804080470d440048b610afe29e40b7805b004e0a5c138800f00460032013c3510a96121c29e402580ee009200dc0050035009600280068003000404c40218002024a00fc0010121006e00086c0802f00042f0401580021d62009c0010e81003e0008732801b0004392400b8002) (q (ReplayFast.packedGroup 1 0x4c0058001001a000c011400b80ae1c1c00780110012015400f805b07f6119c0098017002a013401a80190aaa16b40b683c300422a54005402195de) (ReplayFast.packedGroup 0 0x1b000a015c00780030012002c000800f001a016c00e80068007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17647 : (runProg 6 (evenMask 217) (s17647,get4 s17647 0) p17647).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1.H4 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h36 h44 h52 h64 h74 h84 h96 h98 h100 h112 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u34 := (R u98 Z1712 98)
  have u48 := (R u112 Z2454 112)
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
  have u127 := (R u128 (R u126 (R u112 Z3293 112) 126) 128)
  have u124 := (R u128 (R u126 (R u112 Z3302 112) 126) 128)
  have u120 := (R u128 (R u126 (R u112 Z3304 112) 126) 128)
  have u29 := (R u62 (R u32 (R u30 Z1504 30) 32) 62)
  have u26 := (R u62 (R u32 (R u30 Z1513 30) 32) 62)
  have u22 := (R u62 (R u32 (R u30 Z1515 30) 32) 62)
  have u14 := (R u62 (R u32 (R u30 Z1516 30) 32) 62)
  have good : Claims4 f s17647 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z5721,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1056,(R Z7601 u44 44),Z1056,Z1056⟩,(R u121 Z2541 121),(R (R Z4768 u22 22) u26 26)⟩,⟨⟨Z291,(R Z6754 u28 28),Z291,Z291⟩,Z1391,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z4973 u14 14) u29 29)⟩,⟨⟨Z544,(R Z6894 u74 74),Z544,Z544⟩,Z1879,Z3415,(R (R Z5300 u22 22) u120 120)⟩,⟨⟨(R u65 Z856 65),(R Z7192 u28 28),(R u65 Z856 65),(R u65 Z856 65)⟩,Z2204,Z3827,(R (R (R Z5416 u26 26) u120 120) u127 127)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5787 u120 120) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z7728 u44 44) u52 52),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,Z2629,(R Z4811 u124 124)⟩,⟨⟨(R u71 Z326 71),Z6790,(R u71 Z326 71),(R u71 Z326 71)⟩,(R Z1600 u96 96),(R u57 Z3019 57),(R (R Z5046 u14 14) u127 127)⟩,⟨⟨Z628,(R (R Z6997 u28 28) u44 44),Z628,Z628⟩,(R u98 Z1951 98),Z3495,(R Z5323 u26 26)⟩,⟨⟨(R u84 Z904 84),(R Z7252 u28 28),(R u84 Z904 84),(R u84 Z904 84)⟩,Z2241,Z3868,(R Z5470 u120 120)⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R (R Z5862 u124 124) u127 127),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1177,Z7781,Z1177,Z1177⟩,Z2665,(R Z4899 u124 124)⟩,⟨⟨(R u7 Z343 7),Z6834,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u98 (R u65 Z1695 65) 98),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R Z5206 u22 22) u26 26) u124 124)⟩,⟨⟨(R u7 Z710 7),(R Z7071 u74 74),(R u7 Z710 7),(R u7 Z710 7)⟩,(R u71 Z2018 71),Z3656,(R (R Z5371 u26 26) u124 124)⟩,⟨⟨(R u84 Z944 84),Z7416,(R u84 Z944 84),(R u84 Z944 84)⟩,(R (R Z2346 u110 110) u125 125),Z4010,(R Z5505 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z6733 u74 74),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1279 121),(R Z7837 u44 44),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2825,(R (R (R Z4938 u14 14) u26 26) u29 29)⟩,⟨⟨(R u65 Z431 65),Z6864,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u36 Z1767 36),Z3351,(R (R Z5266 u22 22) u124 124)⟩,⟨⟨Z758,(R (R Z7132 u28 28) u74 74),Z758,Z758⟩,(R u57 Z2089 57),Z3750,(R Z5393 u26 26)⟩,⟨⟨(R u84 Z1010 84),(R Z7481 u52 52),(R u84 Z1010 84),(R u84 Z1010 84)⟩,(R u112 Z2487 112),(R (R Z4308 u26 26) u124 124),(R (R Z5556 u29 29) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z5739,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1067,(R Z7623 u44 44),Z1067,Z1067⟩,(R u121 Z2548 121),(R (R Z4782 u22 22) u124 124)⟩,⟨⟨Z295,Z6761,Z295,Z295⟩,(R u84 Z1434 84),(R u57 Z2940 57),(R (R (R Z4978 u14 14) u29 29) u127 127)⟩,⟨⟨Z548,Z6933,Z548,Z548⟩,Z1900,Z3425,(R (R Z5307 u22 22) u120 120)⟩,⟨⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R Z7200 u52 52),(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,(R Z2212 u44 44),Z3833,(R Z5422 u29 29)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5810 u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1141 7),(R (R Z7750 u28 28) u44 44),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R Z2635 u52 52),Z4862⟩,⟨⟨(R u71 Z330 71),Z6795,(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R Z1604 u96 96) u127 127),(R u57 Z3029 57),(R (R (R Z5055 u14 14) u120 120) u127 127)⟩,⟨⟨Z635,(R Z7034 u52 52),Z635,Z635⟩,(R (R Z1974 u110 110) u118 118),Z3505,(R (R Z5332 u26 26) u29 29)⟩,⟨⟨Z908,(R Z7263 u52 52),Z908,Z908⟩,(R u112 Z2281 112),Z3882,(R Z5478 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5868 u124 124) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1205 u20 20) u22 22),Z7788,(R (R Z1205 u20 20) u22 22),(R (R Z1205 u20 20) u22 22)⟩,Z2735,(R (R (R Z4921 u14 14) u22 22) u26 26)⟩,⟨⟨(R u71 Z363 71),(R Z6841 u28 28),(R u71 Z363 71),(R u71 Z363 71)⟩,(R u98 Z1744 98),(R (R Z3234 u61 61) u64 64),(R Z5216 u22 22)⟩,⟨⟨(R u7 Z722 7),(R (R Z7080 u52 52) u74 74),(R u7 Z722 7),(R u7 Z722 7)⟩,(R u71 Z2023 71),Z3670,(R Z5378 u26 26)⟩,⟨⟨(R u84 Z950 84),Z7439,(R u84 Z950 84),(R u84 Z950 84)⟩,Z2420,Z4030,(R Z5533 u29 29)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z6738 u28 28) u74 74),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1336 u94 94) u122 122),(R (R Z7849 u44 44) u52 52),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,Z2833,(R (R Z4948 u14 14) u26 26)⟩,⟨⟨Z496,(R Z6872 u52 52),Z496,Z496⟩,(R u36 Z1773 36),Z3372,(R (R Z5274 u22 22) u120 120)⟩,⟨⟨(R u112 Z799 112),(R Z7152 u74 74),(R u112 Z799 112),(R u112 Z799 112)⟩,(R u121 Z2117 121),Z3763,(R Z5404 u26 26)⟩,⟨⟨(R u84 Z1014 84),(R Z7535 u44 44),(R u84 Z1014 84),(R u84 Z1014 84)⟩,(R u128 (R u112 Z2497 112) 128),(R Z4610 u120 120),(R Z5573 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5752 u124 124) u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1074,(R Z7630 u52 52),Z1074,Z1074⟩,(R (R (R (R Z2581 u34 34) u52 52) u54 54) u58 58),(R Z4793 u26 26)⟩,⟨⟨(R u7 Z316 7),Z6779,(R u7 Z316 7),(R u7 Z316 7)⟩,(R (R Z1496 u94 94) u125 125),(R u121 Z2955 121),(R Z5024 u14 14)⟩,⟨⟨Z590,Z6943,Z590,Z590⟩,Z1914,Z3439,(R (R (R Z5312 u22 22) u124 124) u127 127)⟩,⟨⟨(R u84 Z891 84),Z7220,(R u84 Z891 84),(R u84 Z891 84)⟩,Z2223,Z3858,(R (R Z5428 u29 29) u120 120)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5835 u120 120) u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u71 Z1158 71),(R (R Z7759 u28 28) u44 44),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2646,(R Z4866 u124 124)⟩,⟨⟨(R u7 Z335 7),(R Z6808 u28 28),(R u7 Z335 7),(R u7 Z335 7)⟩,(R (R u32 (R Z1631 u28 28) 32) u64 64),(R u57 Z3034 57),(R (R Z5197 u22 22) u26 26)⟩,⟨⟨Z647,(R Z7042 u74 74),Z647,Z647⟩,(R u7 Z1992 7),Z3579,(R (R (R Z5337 u26 26) u29 29) u120 120)⟩,⟨⟨Z917,(R Z7285 u52 52),Z917,Z917⟩,(R (R Z2316 u46 46) u61 61),Z3931,(R Z5487 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z6713 u74 74),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1235,Z7818,Z1235,Z1235⟩,Z2757,(R (R Z4928 u14 14) u22 22)⟩,⟨⟨(R u1 Z392 1),(R Z6845 u28 28),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u98 Z1757 98),Z3325,(R (R Z5225 u22 22) u29 29)⟩,⟨⟨(R u71 Z736 71),(R Z7096 u74 74),(R u71 Z736 71),(R u71 Z736 71)⟩,(R u36 Z2042 36),Z3707,(R Z5384 u26 26)⟩,⟨⟨(R u84 Z999 84),(R Z7448 u28 28),(R u84 Z999 84),(R u84 Z999 84)⟩,(R u112 Z2429 112),(R (R Z4068 u14 14) u29 29),(R (R Z5539 u29 29) u120 120)⟩⟩,⟨⟨⟨(R Z269 u14 14),(R (R Z6744 u44 44) u74 74),(R Z269 u14 14),(R Z269 u14 14)⟩,Z1341,Z2863,(R (R Z4952 u14 14) u29 29)⟩,⟨⟨Z515,(R Z6878 u44 44),Z515,Z515⟩,(R Z1813 u100 100),Z3382,(R Z5279 u22 22)⟩,⟨⟨(R u1 Z823 1),(R (R Z7156 u52 52) u74 74),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u121 Z2125 121),Z3780,(R Z5408 u26 26)⟩,⟨⟨(R u84 Z1019 84),(R Z7557 u44 44),(R u84 Z1019 84),(R u84 Z1019 84)⟩,(R u112 (R Z2502 u110 110) 112),(R (R Z4722 u120 120) u124 124),(R (R Z5578 u29 29) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5758 u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1123 u94 94),(R Z7714 u44 44),(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R u98 Z2596 98),(R (R Z4798 u26 26) u127 127)⟩,⟨⟨(R u71 Z321 71),Z6786,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u32 Z1560 32),(R u121 Z2962 121),(R Z5042 u14 14)⟩,⟨⟨(R Z595 u74 74),Z6968,(R Z595 u74 74),(R Z595 u74 74)⟩,Z1923,Z3475,(R Z5318 u26 26)⟩,⟨⟨Z899,Z7243,Z899,Z899⟩,Z2237,Z3862,Z5464⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5856 u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1171 71),(R (R Z7765 u28 28) u44 44),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2661,(R Z4891 u120 120)⟩,⟨⟨(R u7 Z339 7),Z6815,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u1 Z1675 1),(R (R Z3069 u124 124) u127 127),(R (R Z5202 u22 22) u26 26)⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z7049 u44 44) u74 74),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,(R u71 Z2007 71),Z3642,(R Z5364 u26 26)⟩,⟨⟨(R Z938 u20 20),Z7400,(R Z938 u20 20),(R Z938 u20 20)⟩,Z2336,(R Z3967 u124 124),(R Z5498 u127 127)⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z6721 u28 28),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R u121 Z1271 121),(R (R Z7828 u44 44) u52 52),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R (R Z2767 u118 118) u125 125),(R (R Z4933 u14 14) u22 22)⟩,⟨⟨(R u1 Z402 1),(R Z6852 u44 44),(R u1 Z402 1),(R u1 Z402 1)⟩,(R (R u98 Z1761 98) u100 100),Z3335,(R (R Z5231 u22 22) u29 29)⟩,⟨⟨(R u71 Z746 71),(R Z7122 u74 74),(R u71 Z746 71),(R u71 Z746 71)⟩,(R u112 Z2071 112),Z3716,(R (R Z5388 u26 26) u124 124)⟩,⟨⟨(R u84 Z1004 84),Z7471,(R u84 Z1004 84),(R u84 Z1004 84)⟩,Z2440,(R Z4292 u26 26),(R (R Z5548 u29 29) u120 120)⟩⟩,⟨⟨⟨Z286,Z6749,Z286,Z286⟩,(R Z1363 u28 28),(R (R Z2875 u120 120) u127 127),(R (R Z4963 u14 14) u120 120)⟩,⟨⟨Z538,(R Z6884 u74 74),Z538,Z538⟩,(R (R (R u36 (R Z1839 u34 34) 36) u44 44) u52 52),Z3388,(R (R Z5290 u22 22) u124 124)⟩,⟨⟨(R u65 Z843 65),(R (R Z7165 u52 52) u74 74),(R u65 Z843 65),(R u65 Z843 65)⟩,(R (R (R (R Z2157 u34 34) u44 44) u46 46) u58 58),Z3805,(R (R Z5412 u26 26) u120 120)⟩,⟨⟨(R Z1046 u22 22),Z7585,(R Z1046 u22 22),(R Z1046 u22 22)⟩,(R u57 Z2516 57),(R Z4746 u14 14),(R (R (R Z5584 u29 29) u120 120) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5722 u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1058,(R Z7603 u52 52),Z1058,Z1058⟩,(R u121 Z2542 121),(R Z4774 u22 22)⟩,⟨⟨Z292,Z6757,Z292,Z292⟩,Z1393,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z4975 u14 14) u29 29)⟩,⟨⟨Z545,(R Z6895 u74 74),Z545,Z545⟩,Z1893,Z3418,(R (R Z5301 u22 22) u124 124)⟩,⟨⟨Z859,Z7195,Z859,Z859⟩,Z2207,Z3828,(R (R (R Z5417 u26 26) u124 124) u127 127)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z5803,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1129,(R (R Z7737 u28 28) u44 44),Z1129,Z1129⟩,Z2632,(R Z4812 u127 127)⟩,⟨⟨(R u71 Z327 71),(R Z6791 u52 52),(R u71 Z327 71),(R u71 Z327 71)⟩,(R (R Z1601 u96 96) u127 127),(R u57 Z3020 57),(R Z5047 u14 14)⟩,⟨⟨Z629,(R Z7007 u52 52),Z629,Z629⟩,Z1954,Z3498,(R (R Z5324 u26 26) u120 120)⟩,⟨⟨(R u84 Z905 84),(R (R Z7253 u28 28) u44 44),(R u84 Z905 84),(R u84 Z905 84)⟩,(R u112 Z2269 112),Z3875,Z5475⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R Z5863 u120 120),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1182,(R Z7783 u44 44),Z1182,Z1182⟩,(R u84 Z2696 84),(R Z4900 u127 127)⟩,⟨⟨(R u7 Z344 7),(R Z6835 u44 44),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u65 Z1698 65),Z3231,(R (R (R Z5207 u22 22) u26 26) u127 127)⟩,⟨⟨(R u7 Z713 7),(R (R Z7072 u28 28) u74 74),(R u7 Z713 7),(R u7 Z713 7)⟩,(R u71 Z2019 71),Z3658,(R (R Z5372 u26 26) u127 127)⟩,⟨⟨(R u84 Z945 84),Z7418,(R u84 Z945 84),(R u84 Z945 84)⟩,Z2401,Z4014,(R (R Z5507 u120 120) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z6734 u74 74),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1280 121),(R (R Z7844 u44 44) u52 52),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2826,(R (R Z4944 u14 14) u26 26)⟩,⟨⟨(R Z462 u14 14),(R Z6865 u44 44),(R Z462 u14 14),(R Z462 u14 14)⟩,(R u36 Z1768 36),Z3352,(R Z5268 u22 22)⟩,⟨⟨(R (R Z780 u14 14) u48 48),(R (R (R Z7133 u28 28) u44 44) u74 74),(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,(R u57 Z2095 57),Z3754,(R (R Z5394 u26 26) u120 120)⟩,⟨⟨(R u84 Z1011 84),(R (R Z7484 u44 44) u52 52),(R u84 Z1011 84),(R u84 Z1011 84)⟩,(R u128 (R u112 Z2488 112) 128),(R (R Z4420 u29 29) u127 127),(R (R Z5558 u29 29) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5742 u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1070,Z7624,Z1070,Z1070⟩,(R u121 Z2550 121),(R (R Z4783 u22 22) u127 127)⟩,⟨⟨Z296,(R Z6762 u52 52),Z296,Z296⟩,(R (R Z1443 u96 96) u124 124),(R u57 Z2945 57),(R (R Z5009 u14 14) u120 120)⟩,⟨⟨Z551,Z6935,Z551,Z551⟩,Z1903,Z3427,(R (R Z5308 u22 22) u124 124)⟩,⟨⟨(R (R Z887 u20 20) u22 22),Z7208,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,(R Z2213 u44 44),Z3835,(R Z5425 u29 29)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5814 u120 120) u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u7 Z1146 7),(R (R Z7752 u28 28) u52 52),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2640,Z4863⟩,⟨⟨(R u71 Z331 71),(R Z6796 u28 28),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u32 (R u30 Z1608 30) 32),(R u57 Z3030 57),(R (R (R Z5056 u14 14) u124 124) u127 127)⟩,⟨⟨Z641,(R Z7038 u74 74),Z641,Z641⟩,(R u7 Z1984 7),Z3519,(R (R Z5334 u26 26) u29 29)⟩,⟨⟨Z909,(R Z7274 u44 44),Z909,Z909⟩,(R (R Z2292 u100 100) u124 124),Z3883,(R Z5479 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5869 u120 120) u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1209 84),(R Z7789 u52 52),(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R (R Z2740 u54 54) u61 61),(R (R Z4922 u14 14) u22 22)⟩,⟨⟨(R u71 Z364 71),(R Z6842 u28 28),(R u71 Z364 71),(R u71 Z364 71)⟩,(R u98 Z1746 98),Z3317,(R Z5218 u22 22)⟩,⟨⟨(R u7 Z723 7),(R Z7084 u74 74),(R u7 Z723 7),(R u7 Z723 7)⟩,Z2024,Z3672,(R (R Z5379 u26 26) u120 120)⟩,⟨⟨(R u84 Z952 84),Z7441,(R u84 Z952 84),(R u84 Z952 84)⟩,(R Z2423 u48 48),(R Z4038 u120 120),(R Z5534 u29 29)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z6741 u74 74),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R (R Z1337 u74 74) u94 94) u122 122),(R (R Z7851 u44 44) u52 52),(R (R (R Z1337 u74 74) u94 94) u122 122),(R (R (R Z1337 u74 74) u94 94) u122 122)⟩,Z2834,(R (R (R Z4949 u14 14) u26 26) u120 120)⟩,⟨⟨Z499,(R Z6874 u44 44),Z499,Z499⟩,Z1791,Z3373,(R (R Z5275 u22 22) u124 124)⟩,⟨⟨(R u1 Z814 1),(R Z7153 u74 74),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u121 Z2119 121),Z3775,(R (R Z5405 u26 26) u120 120)⟩,⟨⟨(R u84 Z1015 84),(R Z7537 u52 52),(R u84 Z1015 84),(R u84 Z1015 84)⟩,(R u112 Z2498 112),(R Z4614 u124 124),(R (R Z5574 u29 29) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5755,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1075,(R Z7658 u52 52),Z1075,Z1075⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z4794 u26 26)⟩,⟨⟨(R u7 Z317 7),Z6780,(R u7 Z317 7),(R u7 Z317 7)⟩,(R (R Z1497 u94 94) u125 125),(R u121 Z2956 121),(R (R Z5026 u14 14) u120 120)⟩,⟨⟨Z591,(R Z6944 u52 52),Z591,Z591⟩,Z1919,Z3469,(R (R Z5313 u26 26) u29 29)⟩,⟨⟨(R u84 Z892 84),Z7222,(R u84 Z892 84),(R u84 Z892 84)⟩,Z2224,Z3859,(R (R Z5429 u29 29) u124 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5836 u120 120) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z1165 71),(R (R Z7761 u28 28) u52 52),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2651,(R Z4881 u124 124)⟩,⟨⟨(R u7 Z336 7),Z6811,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1659,(R u121 Z3058 121),(R (R Z5198 u22 22) u26 26)⟩,⟨⟨Z649,(R (R Z7043 u28 28) u74 74),Z649,Z649⟩,(R u7 Z1993 7),Z3613,(R (R (R Z5338 u26 26) u29 29) u124 124)⟩,⟨⟨Z928,(R (R Z7288 u44 44) u52 52),Z928,Z928⟩,(R (R Z2318 u46 46) u61 61),Z3939,Z5494⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z6716,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u121 Z1265 121),Z7820,(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2761,(R (R Z4929 u14 14) u22 22)⟩,⟨⟨(R u1 Z395 1),(R (R Z6846 u28 28) u52 52),(R u1 Z395 1),(R u1 Z395 1)⟩,(R u98 Z1758 98),Z3326,(R (R Z5226 u22 22) u29 29)⟩,⟨⟨(R u71 Z739 71),(R Z7100 u74 74),(R u71 Z739 71),(R u71 Z739 71)⟩,(R u36 Z2049 36),Z3708,(R Z5385 u26 26)⟩,⟨⟨(R u84 Z1000 84),(R (R Z7449 u28 28) u44 44),(R u84 Z1000 84),(R u84 Z1000 84)⟩,(R u112 Z2431 112),(R Z4218 u22 22),(R (R Z5540 u29 29) u124 124)⟩⟩,⟨⟨⟨(R Z270 u22 22),(R Z6745 u74 74),(R Z270 u22 22),(R Z270 u22 22)⟩,Z1355,Z2864,(R Z4960 u14 14)⟩,⟨⟨Z518,(R (R Z6879 u44 44) u52 52),Z518,Z518⟩,(R Z1814 u100 100),Z3384,(R Z5281 u22 22)⟩,⟨⟨(R u1 Z825 1),(R Z7158 u74 74),(R u1 Z825 1),(R u1 Z825 1)⟩,(R u121 Z2126 121),Z3782,(R (R Z5409 u26 26) u120 120)⟩,⟨⟨(R u84 Z1021 84),Z7558,(R u84 Z1021 84),(R u84 Z1021 84)⟩,Z2507,(R (R Z4734 u14 14) u22 22),(R (R Z5580 u29 29) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5778 u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z7723 u44 44),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,(R u98 Z2602 98),(R Z4799 u29 29)⟩,⟨⟨(R u71 Z322 71),Z6787,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u32 Z1563 32),(R u121 Z2963 121),(R Z5043 u14 14)⟩,⟨⟨(R Z596 u74 74),(R Z6969 u52 52),(R Z596 u74 74),(R Z596 u74 74)⟩,Z1924,Z3488,(R Z5319 u26 26)⟩,⟨⟨(R u84 Z901 84),(R Z7244 u44 44),(R u84 Z901 84),(R u84 Z901 84)⟩,Z2238,Z3863,Z5467⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5857 u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u71 Z1172 71),(R Z7778 u44 44),(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2662,(R Z4892 u124 124)⟩,⟨⟨(R u7 Z340 7),(R Z6816 u52 52),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u98 (R u65 Z1689 65) 98),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R Z5203 u22 22) u26 26)⟩,⟨⟨(R (R (R Z703 u74 74) u94 94) u110 110),(R (R Z7051 u52 52) u74 74),(R (R (R Z703 u74 74) u94 94) u110 110),(R (R (R Z703 u74 74) u94 94) u110 110)⟩,(R u71 Z2010 71),Z3645,(R Z5365 u26 26)⟩,⟨⟨(R Z940 u20 20),Z7404,(R Z940 u20 20),(R Z940 u20 20)⟩,(R (R Z2342 u110 110) u125 125),(R Z3971 u127 127),Z5499⟩⟩,⟨⟨⟨(R Z162 u20 20),Z6726,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u121 Z1274 121),(R Z7830 u52 52),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R (R Z2769 u118 118) u125 125),(R (R (R Z4934 u14 14) u22 22) u120 120)⟩,⟨⟨(R u65 Z424 65),Z6853,(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R u98 Z1762 98) u100 100),Z3337,(R (R (R Z5232 u22 22) u29 29) u120 120)⟩,⟨⟨(R u71 Z748 71),(R Z7123 u74 74),(R u71 Z748 71),(R u71 Z748 71)⟩,(R (R Z2079 u100 100) u120 120),Z3733,(R (R Z5389 u26 26) u127 127)⟩,⟨⟨(R u84 Z1005 84),(R Z7472 u52 52),(R u84 Z1005 84),(R u84 Z1005 84)⟩,(R Z2453 u127 127),(R Z4297 u26 26),(R (R Z5550 u29 29) u127 127)⟩⟩,⟨⟨⟨Z287,Z6750,Z287,Z287⟩,(R Z1364 u28 28),(R (R Z2876 u120 120) u127 127),(R (R Z4965 u14 14) u127 127)⟩,⟨⟨Z540,(R Z6886 u74 74),Z540,Z540⟩,(R (R (R u36 (R Z1842 u34 34) 36) u44 44) u52 52),Z3390,(R (R Z5291 u22 22) u127 127)⟩,⟨⟨(R u65 Z847 65),(R (R Z7167 u44 44) u74 74),(R u65 Z847 65),(R u65 Z847 65)⟩,(R u98 Z2164 98),Z3806,(R (R Z5413 u26 26) u124 124)⟩,⟨⟨Z1051,(R Z7586 u52 52),Z1051,Z1051⟩,(R u57 Z2518 57),(R (R Z4748 u14 14) u120 120),(R (R (R Z5585 u29 29) u120 120) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5724 u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1062,Z7604,Z1062,Z1062⟩,(R u121 Z2544 121),(R Z4778 u22 22)⟩,⟨⟨Z293,Z6759,Z293,Z293⟩,(R u84 Z1422 84),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z4976 u14 14) u29 29) u120 120)⟩,⟨⟨Z546,(R Z6896 u74 74),Z546,Z546⟩,Z1894,Z3422,(R (R Z5302 u22 22) u127 127)⟩,⟨⟨Z864,Z7197,Z864,Z864⟩,Z2209,Z3829,(R Z5420 u29 29)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5804 u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1135 7),(R (R Z7739 u28 28) u52 52),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2633,(R Z4822 u29 29)⟩,⟨⟨(R u71 Z328 71),Z6792,(R u71 Z328 71),(R u71 Z328 71)⟩,(R (R Z1602 u96 96) u127 127),(R u57 Z3021 57),(R (R Z5048 u14 14) u120 120)⟩,⟨⟨Z631,(R Z7031 u44 44),Z631,Z631⟩,(R u98 Z1957 98),Z3500,(R (R Z5325 u26 26) u124 124)⟩,⟨⟨(R u84 Z906 84),Z7260,(R u84 Z906 84),(R u84 Z906 84)⟩,Z2272,Z3880,Z5476⟩⟩,⟨⟨⟨Z88,(R Z5864 u124 124),Z88,Z88⟩,⟨(R u32 Z1191 32),(R Z7785 u52 52),(R u32 Z1191 32),(R u32 Z1191 32)⟩,(R (R (R Z2713 u100 100) u120 120) u124 124),(R (R Z4901 u120 120) u124 124)⟩,⟨⟨(R u71 Z361 71),(R Z6837 u52 52),(R u71 Z361 71),(R u71 Z361 71)⟩,(R u65 Z1701 65),(R (R Z3232 u61 61) u64 64),(R (R Z5208 u22 22) u29 29)⟩,⟨⟨(R u7 Z714 7),(R Z7075 u74 74),(R u7 Z714 7),(R u7 Z714 7)⟩,(R u71 Z2021 71),Z3663,(R Z5376 u26 26)⟩,⟨⟨(R u84 Z947 84),Z7420,(R u84 Z947 84),(R u84 Z947 84)⟩,Z2413,Z4018,(R (R Z5508 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z6735 u74 74),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1282,(R Z7845 u44 44),Z1282,Z1282⟩,Z2827,(R (R Z4946 u14 14) u26 26)⟩,⟨⟨(R (R Z466 u14 14) u26 26),Z6869,(R (R Z466 u14 14) u26 26),(R (R Z466 u14 14) u26 26)⟩,(R u36 Z1770 36),Z3353,(R Z5272 u22 22)⟩,⟨⟨(R u112 Z788 112),(R (R Z7141 u44 44) u74 74),(R u112 Z788 112),(R u112 Z788 112)⟩,(R u121 Z2112 121),Z3756,(R (R Z5395 u26 26) u124 124)⟩,⟨⟨(R u84 Z1012 84),(R Z7526 u28 28),(R u84 Z1012 84),(R u84 Z1012 84)⟩,(R u112 Z2489 112),Z4518,(R (R Z5563 u29 29) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5746 u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1072,(R Z7627 u44 44),Z1072,Z1072⟩,(R u121 Z2551 121),(R Z4784 u26 26)⟩,⟨⟨Z298,Z6763,Z298,Z298⟩,Z1487,(R u57 Z2946 57),(R (R Z5019 u14 14) u124 124)⟩,⟨⟨Z557,(R Z6936 u28 28),Z557,Z557⟩,Z1905,Z3428,(R (R Z5309 u22 22) u127 127)⟩,⟨⟨(R (R Z888 u20 20) u26 26),Z7210,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,Z2217,Z3837,(R Z5426 u29 29)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5816 u124 124) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1148 7),(R Z7754 u28 28),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2644,Z4864⟩,⟨⟨(R u71 Z332 71),(R Z6804 u52 52),(R u71 Z332 71),(R u71 Z332 71)⟩,(R u32 Z1614 32),(R u57 Z3031 57),(R (R Z5193 u22 22) u26 26)⟩,⟨⟨Z644,(R Z7039 u74 74),Z644,Z644⟩,(R u7 Z1986 7),Z3547,(R (R Z5335 u26 26) u29 29)⟩,⟨⟨Z910,(R Z7276 u52 52),Z910,Z910⟩,Z2295,Z3884,(R Z5480 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5871 u124 124) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1220 84),(R (R Z7792 u44 44) u52 52),(R u84 Z1220 84),(R u84 Z1220 84)⟩,(R (R Z2741 u54 54) u61 61),(R (R (R Z4923 u14 14) u22 22) u29 29)⟩,⟨⟨(R u71 Z365 71),(R Z6843 u28 28),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u98 Z1755 98),Z3319,(R (R Z5219 u22 22) u120 120)⟩,⟨⟨(R u7 Z725 7),(R Z7088 u74 74),(R u7 Z725 7),(R u7 Z725 7)⟩,Z2030,Z3689,(R (R Z5380 u26 26) u124 124)⟩,⟨⟨Z969,(R Z7442 u52 52),Z969,Z969⟩,(R Z2426 u48 48),(R Z4042 u124 124),(R Z5537 u29 29)⟩⟩,⟨⟨⟨Z247,(R Z6742 u74 74),Z247,Z247⟩,(R (R (R Z1339 u74 74) u94 94) u122 122),Z2836,(R (R (R Z4950 u14 14) u26 26) u124 124)⟩,⟨⟨Z503,Z6875,Z503,Z503⟩,Z1802,Z3375,(R (R Z5276 u22 22) u127 127)⟩,⟨⟨(R u1 Z819 1),(R (R Z7154 u44 44) u74 74),(R u1 Z819 1),(R u1 Z819 1)⟩,(R u121 Z2121 121),Z3776,(R (R Z5406 u26 26) u124 124)⟩,⟨⟨(R u84 Z1016 84),Z7538,(R u84 Z1016 84),(R u84 Z1016 84)⟩,(R u128 (R u112 Z2499 112) 128),(R Z4618 u127 127),(R (R Z5576 u29 29) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5756,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1103,(R Z7701 u44 44),Z1103,Z1103⟩,(R (R (R Z2585 u34 34) u54 54) u58 58),(R (R Z4796 u26 26) u120 120)⟩,⟨⟨(R u71 Z319 71),Z6782,(R u71 Z319 71),(R u71 Z319 71)⟩,(R (R Z1498 u94 94) u125 125),(R u121 Z2957 121),(R (R Z5027 u14 14) u124 124)⟩,⟨⟨(R Z593 u74 74),Z6946,(R Z593 u74 74),(R Z593 u74 74)⟩,Z1920,Z3470,(R Z5316 u26 26)⟩,⟨⟨(R u84 Z894 84),(R Z7223 u44 44),(R u84 Z894 84),(R u84 Z894 84)⟩,Z2225,Z3860,(R (R Z5430 u29 29) u127 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5853,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z1167 71),(R (R Z7763 u28 28) u44 44),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2656,Z4889⟩,⟨⟨(R u7 Z337 7),Z6813,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u1 Z1672 1),(R u121 Z3059 121),(R (R Z5199 u22 22) u26 26)⟩,⟨⟨Z651,(R Z7046 u74 74),Z651,Z651⟩,(R u7 Z1995 7),Z3619,(R (R (R Z5339 u26 26) u29 29) u127 127)⟩,⟨⟨Z932,(R Z7292 u52 52),Z932,Z932⟩,(R (R Z2320 u46 46) u61 61),Z3955,Z5495⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z6718,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u121 Z1268 121),(R Z7821 u52 52),(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2764,(R (R Z4931 u14 14) u22 22)⟩,⟨⟨(R u1 Z396 1),Z6849,(R u1 Z396 1),(R u1 Z396 1)⟩,(R (R u98 Z1759 98) u100 100),Z3327,(R (R Z5229 u22 22) u29 29)⟩,⟨⟨(R u71 Z742 71),(R Z7102 u74 74),(R u71 Z742 71),(R u71 Z742 71)⟩,(R Z2054 u48 48),Z3712,(R Z5386 u26 26)⟩,⟨⟨(R u84 Z1001 84),(R Z7459 u52 52),(R u84 Z1001 84),(R u84 Z1001 84)⟩,(R u112 Z2434 112),(R (R Z4248 u22 22) u124 124),(R (R Z5541 u29 29) u127 127)⟩⟩,⟨⟨⟨(R (R Z271 u14 14) u22 22),(R (R Z6746 u52 52) u74 74),(R (R Z271 u14 14) u22 22),(R (R Z271 u14 14) u22 22)⟩,Z1358,(R (R Z2872 u120 120) u127 127),(R Z4961 u14 14)⟩,⟨⟨Z519,(R Z6881 u52 52),Z519,Z519⟩,(R Z1815 u100 100),Z3385,(R (R Z5283 u22 22) u124 124)⟩,⟨⟨(R u1 Z827 1),(R (R Z7163 u44 44) u74 74),(R u1 Z827 1),(R u1 Z827 1)⟩,(R u121 Z2128 121),Z3789,(R (R Z5410 u26 26) u124 124)⟩,⟨⟨(R u84 Z1022 84),(R Z7561 u44 44),(R u84 Z1022 84),(R u84 Z1022 84)⟩,(R u57 Z2509 57),(R (R Z4735 u14 14) u26 26),(R (R Z5581 u29 29) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5780 u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1126 u94 94) u118 118),Z7724,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,(R (R Z2608 u118 118) u122 122),Z4804⟩,⟨⟨(R u71 Z324 71),Z6788,(R u71 Z324 71),(R u71 Z324 71)⟩,Z1590,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z5044 u14 14) u120 120)⟩,⟨⟨Z597,Z6989,Z597,Z597⟩,(R (R (R Z1945 u34 34) u46 46) u54 54),Z3489,(R Z5321 u26 26)⟩,⟨⟨(R u84 Z902 84),(R Z7248 u28 28),(R u84 Z902 84),(R u84 Z902 84)⟩,Z2239,Z3864,Z5468⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R Z5859 u127 127),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u71 Z1174 71),Z7779,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2663,(R Z4893 u127 127)⟩,⟨⟨(R u7 Z341 7),(R Z6829 u28 28),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u98 (R u65 Z1692 65) 98),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z5204 u22 22) u26 26)⟩,⟨⟨(R (R (R Z704 u74 74) u94 94) u110 110),(R Z7068 u74 74),(R (R (R Z704 u74 74) u94 94) u110 110),(R (R (R Z704 u74 74) u94 94) u110 110)⟩,(R u71 Z2013 71),Z3649,(R Z5369 u26 26)⟩,⟨⟨(R Z941 u20 20),Z7406,(R Z941 u20 20),(R Z941 u20 20)⟩,(R (R Z2344 u110 110) u125 125),(R Z3974 u14 14),(R Z5502 u127 127)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z6729 u52 52),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u121 Z1276 121),Z7834,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R (R Z2770 u118 118) u125 125),(R (R (R Z4936 u14 14) u22 22) u127 127)⟩,⟨⟨(R u65 Z427 65),(R Z6854 u52 52),(R u65 Z427 65),(R u65 Z427 65)⟩,(R (R u98 Z1764 98) u100 100),Z3339,(R (R (R Z5233 u22 22) u29 29) u124 124)⟩,⟨⟨(R u71 Z749 71),(R (R Z7128 u28 28) u74 74),(R u71 Z749 71),(R u71 Z749 71)⟩,Z2083,Z3735,(R Z5391 u26 26)⟩,⟨⟨(R u84 Z1007 84),Z7474,(R u84 Z1007 84),(R u84 Z1007 84)⟩,(R u112 Z2485 112),(R Z4299 u26 26),(R Z5554 u29 29)⟩⟩,⟨⟨⟨Z288,Z6751,Z288,Z288⟩,Z1373,(R Z2877 u127 127),(R (R Z4968 u14 14) u29 29)⟩,⟨⟨Z541,(R Z6888 u74 74),Z541,Z541⟩,(R (R (R u36 (R Z1844 u34 34) 36) u44 44) u52 52),Z3412,(R Z5298 u22 22)⟩,⟨⟨(R u65 Z849 65),(R (R (R Z7168 u44 44) u52 52) u74 74),(R u65 Z849 65),(R u65 Z849 65)⟩,(R (R (R Z2185 u74 74) u110 110) u122 122),Z3823,(R (R Z5414 u26 26) u127 127)⟩,⟨⟨Z1053,(R Z7592 u28 28),Z1053,Z1053⟩,(R u121 Z2535 121),(R (R Z4749 u14 14) u124 124),(R (R (R Z5586 u29 29) u124 124) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z5738,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1064,(R Z7614 u44 44),Z1064,Z1064⟩,(R u121 Z2547 121),(R Z4780 u22 22)⟩,⟨⟨Z294,(R Z6760 u44 44),Z294,Z294⟩,(R u84 Z1428 84),(R u57 Z2939 57),(R (R (R Z4977 u14 14) u29 29) u124 124)⟩,⟨⟨Z547,(R Z6913 u44 44),Z547,Z547⟩,Z1899,Z3424,(R (R Z5304 u22 22) u120 120)⟩,⟨⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R Z7198 u44 44),(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,(R Z2210 u44 44),Z3830,(R Z5421 u29 29)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5807,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1137 7),(R Z7740 u28 28),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R Z2634 u52 52),(R (R Z4825 u29 29) u127 127)⟩,⟨⟨(R u71 Z329 71),Z6793,(R u71 Z329 71),(R u71 Z329 71)⟩,(R (R Z1603 u96 96) u127 127),(R u57 Z3022 57),(R (R Z5053 u14 14) u127 127)⟩,⟨⟨Z632,(R (R Z7032 u44 44) u52 52),Z632,Z632⟩,(R u98 Z1963 98),Z3501,(R (R Z5329 u26 26) u29 29)⟩,⟨⟨Z907,(R Z7261 u44 44),Z907,Z907⟩,(R u112 Z2275 112),Z3881,Z5477⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5866 u120 120) u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u32 Z1202 32),(R Z7787 u44 44),(R u32 Z1202 32),(R u32 Z1202 32)⟩,Z2719,(R (R Z4903 u124 124) u127 127)⟩,⟨⟨(R u71 Z362 71),(R Z6839 u28 28),(R u71 Z362 71),(R u71 Z362 71)⟩,(R u98 Z1743 98),(R (R Z3233 u61 61) u64 64),(R Z5213 u22 22)⟩,⟨⟨(R u7 Z716 7),(R (R Z7078 u44 44) u74 74),(R u7 Z716 7),(R u7 Z716 7)⟩,(R u71 Z2022 71),Z3666,(R Z5377 u26 26)⟩,⟨⟨(R u84 Z948 84),Z7437,(R u84 Z948 84),(R u84 Z948 84)⟩,Z2417,Z4026,(R Z5532 u29 29)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z6737 u74 74),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1316,(R Z7846 u52 52),Z1316,Z1316⟩,Z2830,(R (R Z4947 u14 14) u26 26)⟩,⟨⟨Z493,(R Z6870 u44 44),Z493,Z493⟩,(R u36 Z1771 36),Z3357,(R Z5273 u22 22)⟩,⟨⟨(R u112 Z797 112),(R (R Z7143 u52 52) u74 74),(R u112 Z797 112),(R u112 Z797 112)⟩,(R u121 Z2115 121),Z3757,(R (R Z5396 u26 26) u127 127)⟩,⟨⟨(R u84 Z1013 84),(R (R Z7527 u28 28) u44 44),(R u84 Z1013 84),(R u84 Z1013 84)⟩,(R u128 (R u112 Z2490 112) 128),(R Z4582 u124 124),(R Z5572 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5747 u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1073,(R (R Z7628 u44 44) u52 52),Z1073,Z1073⟩,Z2560,(R (R Z4785 u26 26) u29 29)⟩,⟨⟨(R u7 Z314 7),Z6764,(R u7 Z314 7),(R u7 Z314 7)⟩,(R (R Z1495 u94 94) u125 125),(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z5023 u14 14)⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z6941,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,Z1911,Z3430,(R (R (R Z5310 u22 22) u120 120) u124 124)⟩,⟨⟨(R (R (R Z890 u20 20) u22 22) u26 26),(R Z7211 u44 44),(R (R (R Z890 u20 20) u22 22) u26 26),(R (R (R Z890 u20 20) u22 22) u26 26)⟩,Z2221,Z3854,(R Z5427 u29 29)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5827 u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1149 7),(R (R Z7755 u28 28) u44 44),(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2645,(R Z4865 u120 120)⟩,⟨⟨(R u71 Z333 71),Z6807,(R u71 Z333 71),(R u71 Z333 71)⟩,(R u32 (R u30 Z1620 30) 32),(R u57 Z3032 57),(R (R (R Z5194 u22 22) u26 26) u29 29)⟩,⟨⟨Z646,(R Z7040 u74 74),Z646,Z646⟩,(R u7 Z1990 7),Z3572,(R (R Z5336 u26 26) u29 29)⟩,⟨⟨Z915,(R Z7283 u44 44),Z915,Z915⟩,Z2306,Z3895,Z5482⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z5872 u120 120) u124 124) u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z7796 u52 52),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,(R (R Z2744 u54 54) u61 61),(R (R Z4927 u14 14) u22 22)⟩,⟨⟨(R u1 Z389 1),(R (R Z6844 u28 28) u44 44),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u98 Z1756 98),Z3321,(R (R Z5221 u22 22) u127 127)⟩,⟨⟨(R u71 Z733 71),(R Z7090 u74 74),(R u71 Z733 71),(R u71 Z733 71)⟩,(R u36 Z2036 36),Z3696,(R (R Z5381 u26 26) u127 127)⟩,⟨⟨(R u84 Z998 84),(R Z7446 u28 28),(R u84 Z998 84),(R u84 Z998 84)⟩,(R u112 Z2428 112),(R Z4046 u127 127),(R Z5538 u29 29)⟩⟩,⟨⟨⟨(R (R Z268 u14 14) u22 22),(R Z6743 u74 74),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,(R (R (R Z1340 u74 74) u94 94) u122 122),Z2838,(R (R (R Z4951 u14 14) u26 26) u127 127)⟩,⟨⟨Z514,(R Z6876 u52 52),Z514,Z514⟩,Z1805,Z3378,(R Z5277 u22 22)⟩,⟨⟨(R u1 Z821 1),(R Z7155 u74 74),(R u1 Z821 1),(R u1 Z821 1)⟩,(R u121 Z2123 121),Z3778,(R (R Z5407 u26 26) u127 127)⟩,⟨⟨(R u84 Z1017 84),(R Z7548 u44 44),(R u84 Z1017 84),(R u84 Z1017 84)⟩,(R u128 (R u112 Z2500 112) 128),(R Z4716 u124 124),(R Z5577 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5757,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1114,Z7704,Z1114,Z1114⟩,(R (R (R (R Z2586 u34 34) u52 52) u54 54) u58 58),(R (R Z4797 u26 26) u124 124)⟩,⟨⟨(R u71 Z320 71),(R Z6783 u28 28),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1553,(R u121 Z2961 121),(R (R Z5034 u14 14) u124 124)⟩,⟨⟨(R Z594 u74 74),Z6965,(R Z594 u74 74),(R Z594 u74 74)⟩,Z1922,Z3471,(R Z5317 u26 26)⟩,⟨⟨Z897,Z7241,Z897,Z897⟩,Z2236,Z3861,(R Z5463 u127 127)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5854 u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u71 Z1169 71),(R (R (R Z7764 u28 28) u44 44) u52 52),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2660,Z4890⟩,⟨⟨(R u7 Z338 7),(R Z6814 u44 44),(R u7 Z338 7),(R u7 Z338 7)⟩,(R u1 Z1674 1),(R u121 Z3060 121),(R (R Z5200 u22 22) u26 26)⟩,⟨⟨(R (R (R Z701 u74 74) u94 94) u110 110),(R Z7048 u74 74),(R (R (R Z701 u74 74) u94 94) u110 110),(R (R (R Z701 u74 74) u94 94) u110 110)⟩,(R u7 Z1996 7),Z3620,(R Z5363 u26 26)⟩,⟨⟨Z935,(R Z7366 u44 44),Z935,Z935⟩,Z2334,(R Z3963 u120 120),(R Z5496 u120 120)⟩⟩,⟨⟨⟨(R u36 Z156 36),Z6720,(R u36 Z156 36),(R u36 Z156 36)⟩,⟨(R u121 Z1270 121),(R Z7823 u44 44),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R (R Z2766 u118 118) u125 125),(R (R Z4932 u14 14) u22 22)⟩,⟨⟨(R u1 Z401 1),Z6851,(R u1 Z401 1),(R u1 Z401 1)⟩,(R (R u98 Z1760 98) u100 100),Z3328,(R (R Z5230 u22 22) u29 29)⟩,⟨⟨(R u71 Z745 71),(R Z7121 u74 74),(R u71 Z745 71),(R u71 Z745 71)⟩,(R u112 Z2058 112),Z3713,(R (R Z5387 u26 26) u120 120)⟩,⟨⟨(R u84 Z1003 84),(R Z7470 u44 44),(R u84 Z1003 84),(R u84 Z1003 84)⟩,Z2438,(R Z4284 u26 26),(R Z5547 u29 29)⟩⟩,⟨⟨⟨(R (R Z272 u14 14) u22 22),(R Z6747 u74 74),(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,Z1361,(R (R Z2873 u120 120) u127 127),(R Z4962 u14 14)⟩,⟨⟨Z535,(R Z6883 u52 52),Z535,Z535⟩,(R u36 Z1825 36),Z3386,(R (R Z5284 u22 22) u127 127)⟩,⟨⟨(R u65 Z840 65),(R Z7164 u74 74),(R u65 Z840 65),(R u65 Z840 65)⟩,Z2136,Z3803,(R (R Z5411 u26 26) u127 127)⟩,⟨⟨Z1023,(R (R Z7562 u44 44) u52 52),Z1023,Z1023⟩,(R u57 Z2512 57),(R Z4745 u14 14),(R (R Z5583 u29 29) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5785 u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z7727 u44 44),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,Z2613,Z4805⟩,⟨⟨(R u71 Z325 71),(R Z6789 u44 44),(R u71 Z325 71),(R u71 Z325 71)⟩,Z1591,Z3018,(R (R Z5045 u14 14) u124 124)⟩,⟨⟨Z599,(R Z6996 u28 28),Z599,Z599⟩,(R (R (R Z1950 u34 34) u46 46) u54 54),Z3491,(R Z5322 u26 26)⟩,⟨⟨(R u84 Z903 84),(R Z7250 u28 28),(R u84 Z903 84),(R u84 Z903 84)⟩,Z2240,Z3866,Z5469⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5861 u120 120) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1175 71),(R Z7780 u52 52),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2664,(R Z4896 u124 124)⟩,⟨⟨(R u7 Z342 7),Z6833,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u98 (R u65 Z1694 65) 98),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R Z5205 u22 22) u26 26) u120 120)⟩,⟨⟨(R u7 Z707 7),(R Z7069 u74 74),(R u7 Z707 7),(R u7 Z707 7)⟩,(R u71 Z2016 71),Z3651,(R (R Z5370 u26 26) u120 120)⟩,⟨⟨(R Z942 u20 20),(R Z7409 u52 52),(R Z942 u20 20),(R Z942 u20 20)⟩,(R (R Z2345 u110 110) u125 125),Z4006,(R Z5503 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z6731 u74 74),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 Z1277 121),(R Z7835 u52 52),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R Z2771 u125 125),(R (R Z4937 u14 14) u26 26)⟩,⟨⟨(R u65 Z430 65),Z6855,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1765,Z3341,(R (R (R Z5234 u22 22) u29 29) u127 127)⟩,⟨⟨(R u71 Z751 71),(R (R Z7130 u28 28) u74 74),(R u71 Z751 71),(R u71 Z751 71)⟩,(R u57 Z2086 57),Z3738,(R Z5392 u26 26)⟩,⟨⟨(R u84 Z1009 84),Z7480,(R u84 Z1009 84),(R u84 Z1009 84)⟩,(R u128 (R u112 Z2486 112) 128),(R (R Z4304 u26 26) u120 120),(R Z5555 u29 29)⟩⟩,⟨⟨⟨Z290,Z6753,Z290,Z290⟩,Z1389,Z2888,(R (R Z4969 u14 14) u29 29)⟩,⟨⟨Z543,(R Z6890 u74 74),Z543,Z543⟩,Z1871,Z3413,(R Z5299 u22 22)⟩,⟨⟨(R u65 Z854 65),(R (R Z7172 u52 52) u74 74),(R u65 Z854 65),(R u65 Z854 65)⟩,Z2189,Z3826,(R (R (R Z5415 u26 26) u120 120) u124 124)⟩,⟨⟨Z1054,(R (R Z7593 u28 28) u44 44),Z1054,Z1054⟩,(R u121 Z2538 121),(R (R Z4750 u14 14) u127 127),Z5719⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17647 ok17647)
