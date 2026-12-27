import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s31854 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391869) (lf 111063425744970) (lf 57349)) (node (lf 15235080355) (lf 7822320307239519846454) (lf 15235080355) (lf 15235080355)) (node (lf 128106595131529) (lf 138001461280800) (lf 128106595131529) (lf 128106595131529)) (node (lf 1126029114627145898) (lf 90169349373964) (lf 1126029114627145898) (lf 1126029114627145898))) (node (node (lf 614411) (lf 9060401210) (lf 614411) (lf 614411)) (node (lf 103915460059277) (lf 9150485886046581620800) (lf 103915460059277) (lf 103915460059277)) (node (lf 48933972254741) (lf 1103492971191943216) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712130743) (lf 909808493958610964) (lf 16712130743) (lf 16712130743))) (node (node (lf 10403111059) (lf 1053968763756265483) (lf 10403111059) (lf 10403111059)) (node (lf 12819292327) (lf 9150621008329054142554) (lf 12819292327) (lf 12819292327)) (node (lf 761941) (lf 7231754255613330292744) (lf 761941) (lf 761941)) (node (lf 3326231) (lf 909811792493494298) (lf 3326231) (lf 3326231))) (node (node (lf 18143888187405) (lf 9150620974244193681436) (lf 18143888187405) (lf 18143888187405)) (node (lf 55531042054213) (lf 1103512759985618956) (lf 55531042054213) (lf 55531042054213)) (node (lf 1099005867797004484) (lf 7231916385199915925512) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3244363) (lf 127554355527760) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1597573) (lf 774704906874748956) (lf 1044942872669454404) (lf 1597573)) (node (lf 30239724199971) (lf 1116992771199778870) (lf 30239724199971) (lf 30239724199971)) (node (lf 15772246211) (lf 138000119136298) (lf 15772246211) (lf 15772246211)) (node (lf 16040911023) (lf 882782498147827724) (lf 16040911023) (lf 16040911023))) (node (node (lf 11611119757) (lf 900825487650652224) (lf 11611119757) (lf 11611119757)) (node (lf 7449468967) (lf 8486529200181396406336) (lf 7449468967) (lf 7449468967)) (node (lf 48934106587159) (lf 16845881424) (lf 48934106587159) (lf 48934106587159)) (node (lf 2056413) (lf 90170020462614) (lf 2056413) (lf 2056413))) (node (node (lf 117108525670533) (lf 9150359765465805717532) (lf 117108525670533) (lf 117108525670533)) (node (lf 172627285393434) (lf 1103473177297993736) (lf 172627285393434) (lf 172627285393434)) (node (lf 778271) (lf 5682272789415183171592) (lf 778271) (lf 778271)) (node (lf 3227943) (lf 7305703374689027883040) (lf 3227943) (lf 3227943))) (node (node (lf 6936696433977169445004) (lf 1026915279751823404) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 15369543813) (lf 1103509461987557396) (lf 15369543813) (lf 15369543813)) (node (lf 135805324288199) (lf 8191237149027105013768) (lf 135805324288199) (lf 135805324288199)) (node (lf 3359067) (lf 891803991053746214) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1409392645) (lf 819749693805658123) (lf 8191327257303536304202) (lf 1409392645)) (node (lf 162734700625928) (lf 954873077803057210) (lf 162734700625928) (lf 162734700625928)) (node (lf 7449747535) (lf 138004279885928) (lf 7449747535) (lf 7449747535)) (node (lf 1666396739890462770) (lf 855768601528057876) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1302663) (lf 1117002667811340360) (lf 1302663) (lf 1302663)) (node (lf 11215908654132681342992) (lf 8412697192288196706376) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 8120901719) (lf 138001997496390) (lf 8120901719) (lf 8120901719)) (node (lf 3260675) (lf 8191246163922941165590) (lf 3260675) (lf 3260675))) (node (node (lf 14563860629) (lf 1053928081825677340) (lf 14563860629) (lf 14563860629)) (node (lf 21475369008) (lf 1103500665089097736) (lf 21475369008) (lf 21475369008)) (node (lf 5973352481) (lf 8191047997842755108872) (lf 5973352481) (lf 5973352481)) (node (lf 3522861) (lf 8560199065293870940192) (lf 3522861) (lf 3522861))) (node (node (lf 14966595743) (lf 954857684774584364) (lf 14966595743) (lf 14966595743)) (node (lf 927851487757353094) (lf 1130514567211335702) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 8121032805) (lf 1071931485487497224) (lf 8121032805) (lf 8121032805)) (node (lf 3506533) (lf 909831589742592042) (lf 3506533) (lf 3506533)))) (node (node (node (lf 188423) (lf 100064886734902) (lf 188423) (lf 188423)) (node (lf 1053936882281627786) (lf 128649974693946) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1513254010252492816) (lf 1103512761730449446) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 9224480056518695862450) (lf 7453232284685629177876) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5436088337) (lf 128649974693899) (lf 5436088337) (lf 5436088337)) (node (lf 3959840787) (lf 8634103163766457532500) (lf 3959840787) (lf 3959840787)) (node (lf 12765570287955625001034) (lf 138004682096720) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3260685) (lf 855775199000576026) (lf 3260685) (lf 3260685))) (node (node (lf 85232590831888008332066826) (lf 9150485866255372320796) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 5033746499) (lf 1103473177566429196) (lf 5033746499) (lf 5033746499)) (node (lf 15772442819) (lf 972867688593031176) (lf 15772442819) (lf 15772442819)) (node (lf 3473723) (lf 972874287541846064) (lf 3473723) (lf 3473723))) (node (node (lf 12953329823) (lf 9150638997438796218412) (lf 12953329823) (lf 12953329823)) (node (lf 48933703852101) (lf 138001461231642) (lf 48933703852101) (lf 48933703852101)) (node (lf 61030211084363) (lf 6272586616372495335436) (lf 61030211084363) (lf 61030211084363)) (node (lf 3359091) (lf 7969903263730184568880) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 548869) (lf 3506557) (lf 118760007204944) (lf 548869)) (node (lf 125905692565667) (lf 8486403093894271664182) (lf 125905692565667) (lf 125905692565667)) (node (lf 1044945627757707400) (lf 1130514567882424352) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1639370194860933164) (lf 7453232280287582666764) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 1663115) (lf 119856096297018) (lf 1663115) (lf 1663115)) (node (lf 103915460010125) (lf 8486457142587358347328) (lf 103915460010125) (lf 103915460010125)) (node (lf 12544200349672429617172) (lf 1130522265537675312) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 1693419988264484952) (lf 999880487445594132) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1220629) (lf 1117019160754192486) (lf 1220629) (lf 1220629)) (node (lf 16577388711) (lf 9150639029324633423974) (lf 16577388711) (lf 16577388711)) (node (lf 1810651) (lf 7969624018563054534664) (lf 1810651) (lf 1810651)) (node (lf 3277083) (lf 8781559990880253329434) (lf 3277083) (lf 3277083))) (node (node (lf 10478164980977407000588) (lf 7379517379178834346028) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 125907571876035) (lf 1103469879568367636) (lf 125907571876035) (lf 125907571876035)) (node (lf 1892455) (lf 7969786148149640167432) (lf 1892455) (lf 1892455)) (node (lf 3178833) (lf 7453250308979743342630) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1597575) (lf 85771235573788) (lf 8191264204709729747014) (lf 1597575)) (node (lf 819750800901554310) (lf 8486529194683838267446) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13624713357) (lf 16845881508) (lf 13624713357) (lf 13624713357)) (node (lf 16040927409) (lf 909804095912099852) (lf 16040927409) (lf 16040927409))) (node (node (lf 647185) (lf 1035933476740448320) (lf 647185) (lf 647185)) (node (lf 16040468655) (lf 9150639008433912496192) (lf 16040468655) (lf 16040468655)) (node (lf 52232641470535) (lf 134705745215592) (lf 52232641470535) (lf 52232641470535)) (node (lf 1810621) (lf 8191102048734865047574) (lf 1810621) (lf 1810621))) (node (node (lf 47832447049751) (lf 819740899860201500) (lf 47832447049751) (lf 47832447049751)) (node (lf 12953559197) (lf 1103478674856214536) (lf 12953559197) (lf 12953559197)) (node (lf 122610177917086) (lf 7305586267904576503816) (lf 122610177917086) (lf 122610177917086)) (node (lf 3424553) (lf 972881983854805024) (lf 3424553) (lf 3424553))) (node (node (lf 8117414155484147122316) (lf 7822284272944942678060) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 43435608825923) (lf 1103469879702585366) (lf 43435608825923) (lf 43435608825923)) (node (lf 9076870068535266394310) (lf 891787498379329544) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3539291) (lf 909818389563260966) (lf 3539291) (lf 3539291)))) (node (node (node (lf 10000343173) (lf 900814492534374444) (lf 1071975465952673872) (lf 10000343173)) (node (lf 58827831877675) (lf 1035937872303685690) (lf 58827831877675) (lf 58827831877675)) (node (lf 6375989319) (lf 1130500274633703462) (lf 6375989319) (lf 6375989319)) (node (lf 2007251) (lf 7969687075554907602964) (lf 2007251) (lf 2007251))) (node (node (lf 1695903) (lf 1035944471588290644) (lf 1695903) (lf 1695903)) (node (lf 106114751766673) (lf 9150611991234194735176) (lf 106114751766673) (lf 106114751766673)) (node (lf 66526426865737) (lf 1103512763877933126) (lf 66526426865737) (lf 66526426865737)) (node (lf 3449251) (lf 1044917583902015510) (lf 3449251) (lf 3449251))) (node (node (lf 10805747849) (lf 864776896133988380) (lf 10805747849) (lf 10805747849)) (node (lf 12953575613) (lf 1103509461182251016) (lf 12953575613) (lf 12953575613)) (node (lf 1585317652275527712) (lf 7231844327605877866504) (lf 1585317652275527712) (lf 1585317652275527712)) (node (lf 3424565) (lf 909818395200405542) (lf 3424565) (lf 3424565))) (node (node (lf 12819095703) (lf 8634031084182186917932) (lf 12819095703) (lf 12819095703)) (node (lf 1035941177349128326) (lf 1103503964563554326) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 136904835916005) (lf 8560289124092278980616) (lf 136904835916005) (lf 136904835916005)) (node (lf 3424615) (lf 7969903260431649685546) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1237127) (lf 1035927978913873974) (lf 1237127) (lf 1237127)) (node (lf 59926672416811) (lf 1117012562409111610) (lf 59926672416811) (lf 59926672416811)) (node (lf 5704933395) (lf 1130511270018580522) (lf 5704933395) (lf 5704933395)) (node (lf 2023543) (lf 7305703368091958116372) (lf 2023543) (lf 2023543))) (node (node (lf 11879456909) (lf 136348770959446) (lf 11879456909) (lf 11879456909)) (node (lf 20669939732) (lf 9150639019429028773972) (lf 20669939732) (lf 20669939732)) (node (lf 122610245066955) (lf 1103512765085892696) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211535) (lf 7453250302382673575962) (lf 3211535) (lf 3211535))) (node (node (lf 120407194820755) (lf 8486457122796149047324) (lf 120407194820755) (lf 120407194820755)) (node (lf 13356277955) (lf 1130500272888872972) (lf 13356277955) (lf 13356277955)) (node (lf 57731139264581) (lf 7305658325498614562824) (lf 57731139264581) (lf 57731139264581)) (node (lf 3375425) (lf 122058542710878) (lf 3375425) (lf 3375425))) (node (node (lf 12953329809) (lf 981884780365168694) (lf 12953329809) (lf 12953329809)) (node (lf 48933166948361) (lf 1130514567479771162) (lf 48933166948361) (lf 48933166948361)) (node (lf 61030076801099) (lf 693631313797922828) (lf 61030076801099) (lf 61030076801099)) (node (lf 3539315) (lf 972874282441506864) (lf 3539315) (lf 3539315))))) (node (node (node (node (lf 548875) (lf 3408255) (lf 1044953873557291096) (lf 548875)) (node (lf 1026915284114751620) (lf 8043735279319965663286) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1663051) (lf 1103503965234642976) (lf 1663051) (lf 1663051)) (node (lf 7449960527) (lf 8191120057635816423436) (lf 7449960527) (lf 7449960527))) (node (node (lf 9887652990688889487364) (lf 126450682773515) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 846771849111306380) (lf 1026926274868330560) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 121510599237829) (lf 1130531061630828592) (lf 121510599237829) (lf 121510599237829)) (node (lf 16712130793) (lf 855768601662275606) (lf 16712130793) (lf 16712130793))) (node (node (lf 5704425477) (lf 6715389547731715719196) (lf 5704425477) (lf 5704425477)) (node (lf 9076653868811560468630) (lf 1130484879457419272) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810589) (lf 5903624711100845686792) (lf 1810589) (lf 1810589)) (node (lf 3440925) (lf 90170691551264) (lf 3440925) (lf 3440925))) (node (node (lf 121506840682651) (lf 8412535047308448284716) (lf 121506840682651) (lf 121506840682651)) (node (lf 14295834821) (lf 1103473178103300116) (lf 14295834821) (lf 14295834821)) (node (lf 56631493189671) (lf 104462732099592) (lf 56631493189671) (lf 56631493189671)) (node (lf 3391829) (lf 972881984257458214) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1335443) (lf 1026906486007955484) (lf 8191327255104513048646) (lf 1335443)) (node (lf 8486322024707295297670) (lf 900825483422728250) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13557596300) (lf 138001998184518) (lf 13557596300) (lf 13557596300)) (node (lf 15973810352) (lf 8781559983183671934988) (lf 15973810352) (lf 15973810352))) (node (node (lf 1187979) (lf 109956934729735) (lf 1187979) (lf 1187979)) (node (lf 12819226791) (lf 8486457146985404858440) (lf 12819226791) (lf 12819226791)) (node (lf 103367511432038939215151174) (lf 1130512371275055172) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 25636552798) (lf 8191147084731138834454) (lf 25636552798) (lf 25636552798))) (node (node (lf 10256777044239291965446) (lf 8633895967397272535068) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 106115691372703) (lf 1103489669972656136) (lf 106115691372703) (lf 106115691372703)) (node (lf 122610177917086) (lf 8191029983444245594120) (lf 122610177917086) (lf 122610177917086)) (node (lf 3195179) (lf 882793493264105504) (lf 3195179) (lf 3195179))) (node (node (lf 2214846487) (lf 8633941012189639344172) (lf 2214846487) (lf 2214846487)) (node (lf 56630687899719) (lf 1103473178237517846) (lf 56630687899719) (lf 56630687899719)) (node (lf 9076870068535266164902) (lf 909801896888844296) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3440993) (lf 8781559997477323096102) (lf 3440993) (lf 3440993)))) (node (node (node (lf 11074117765) (lf 981879282806915079) (lf 11074117765) (lf 11074117765)) (node (lf 90068884532267569981440010) (lf 981901273039798330) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14966972619) (lf 1130512369261789222) (lf 14966972619) (lf 14966972619)) (node (lf 2023635) (lf 7453205263087864905748) (lf 2023635) (lf 2023635))) (node (node (lf 1140957193) (lf 1117009265149542484) (lf 1140957193) (lf 1140957193)) (node (lf 864788446912544912) (lf 1026937269984608340) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16711885013) (lf 1130522267282505802) (lf 16711885013) (lf 16711885013)) (node (lf 3178761) (lf 855771900465643546) (lf 3178761) (lf 3178761))) (node (node (lf 1777813) (lf 8633941003393546321948) (lf 1777813) (lf 1777813)) (node (lf 12953559217) (lf 1103463281961631756) (lf 12953559217) (lf 12953559217)) (node (lf 7181492323) (lf 7969714090555602108424) (lf 7181492323) (lf 7181492323)) (node (lf 3359031) (lf 792727003911815210) (lf 3359031) (lf 3359031))) (node (node (lf 1318945) (lf 1116987273641639980) (lf 1318945) (lf 1318945)) (node (lf 57729259987013) (lf 1130534358420930582) (lf 57729259987013) (lf 57729259987013)) (node (lf 136904835915977) (lf 7305577262904345001996) (lf 136904835915977) (lf 136904835915977)) (node (lf 3441003) (lf 7305793455477668479024) (lf 3441003) (lf 3441003)))) (node (node (node (lf 9740205138888510980100) (lf 1116992772206690358) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1351139265060642858) (lf 1117019159478976570) (lf 1351139265060642858) (lf 1351139265060642858)) (node (lf 14295916691) (lf 1130522265135022122) (lf 14295916691) (lf 14295916691)) (node (lf 8121147447) (lf 972881983049498644) (lf 8121147447) (lf 8121147447))) (node (node (lf 1204243) (lf 1117012563415990362) (lf 1204243) (lf 1204243)) (node (lf 30239992635415) (lf 1117012562409111638) (lf 30239992635415) (lf 30239992635415)) (node (lf 9224371956933029675162) (lf 1130534363252768862) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3326223) (lf 7453277323980437848090) (lf 3326223) (lf 3326223))) (node (node (lf 981870491076804746) (lf 1026906483659030556) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 13624729795) (lf 1103490769752735756) (lf 13624729795) (lf 13624729795)) (node (lf 1603340847951945826) (lf 8191102041038283653128) (lf 1603340847951945826) (lf 1603340847951945826)) (node (lf 3522881) (lf 999907979934023750) (lf 3522881) (lf 3522881))) (node (node (lf 3422904355) (lf 1116992771199549494) (lf 3422904355) (lf 3422904355)) (node (lf 57729796874249) (lf 1130525562596212762) (lf 57729796874249) (lf 57729796874249)) (node (lf 13355938164705535279146) (lf 855771899526119436) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3424633) (lf 909834889619652676) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1106053) (lf 3539327) (lf 8191246189211708604484) (lf 1106053)) (node (lf 3691307043) (lf 9150539923744552026166) (lf 3691307043) (lf 3691307043)) (node (lf 99740291233317385788735498) (lf 1130534359092019232) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943847) (lf 999903580276899852) (lf 16040943847) (lf 16040943847))) (node (node (lf 10537279629) (lf 136347495383047) (lf 10537279629) (lf 10537279629)) (node (lf 3288719399) (lf 8412697187890150195264) (lf 3288719399) (lf 3288719399)) (node (lf 9003002018649834406036) (lf 134703463514182) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2056427) (lf 7453205264187376533526) (lf 2056427) (lf 2056427))) (node (node (lf 117108525670547) (lf 8043555121041219354652) (lf 117108525670547) (lf 117108525670547)) (node (lf 2040001) (lf 1103469878763061256) (lf 2040001) (lf 2040001)) (node (lf 778331) (lf 7453151213295266594824) (lf 778331) (lf 778331)) (node (lf 3211553) (lf 855775199403229216) (lf 3211553) (lf 3211553))) (node (node (lf 103914654638221) (lf 900814488306401324) (lf 103914654638221) (lf 103914654638221)) (node (lf 117111478853765) (lf 1103489670777962516) (lf 117111478853765) (lf 117111478853765)) (node (lf 108203214755541699262988326) (lf 1071961174046523400) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3359063) (lf 7453367402570055188518) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1089541) (lf 1053928084040663068) (lf 972888576092667978) (lf 1089541)) (node (lf 7046832137) (lf 1026926274868150330) (lf 7046832137) (lf 7046832137)) (node (lf 1695823) (lf 134704671260760) (lf 1695823) (lf 1695823)) (node (lf 974899) (lf 7305586274501646270484) (lf 974899) (lf 974899))) (node (node (lf 1695889) (lf 1035937872303685643) (lf 1695889) (lf 1695889)) (node (lf 4362477615) (lf 1026930672914841672) (lf 4362477615) (lf 4362477615)) (node (lf 5973401685) (lf 1130522266879852612) (lf 5973401685) (lf 5973401685)) (node (lf 3195139) (lf 999903580947988502) (lf 3195139) (lf 3195139))) (node (node (lf 12282224791) (lf 85767678803996) (lf 12282224791) (lf 12282224791)) (node (lf 105565935485086) (lf 1103492968507588616) (lf 105565935485086) (lf 105565935485086)) (node (lf 6376071201) (lf 7305604282303086018568) (lf 6376071201) (lf 6376071201)) (node (lf 3326251) (lf 8191246169420499304480) (lf 3326251) (lf 3326251))) (node (node (lf 6375596055) (lf 8043681230626878980140) (lf 6375596055) (lf 6375596055)) (node (lf 98531217785703672605851654) (lf 1130500273559961622) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047274597) (lf 8781559980984648679432) (lf 7047274597) (lf 7047274597)) (node (lf 3375461) (lf 8560262118987189125158) (lf 3375461) (lf 3375461)))) (node (node (node (lf 13221798021) (lf 1116987274648551468) (lf 13221798021) (lf 13221798021)) (node (lf 129204361715875) (lf 1117009263874179130) (lf 129204361715875) (lf 129204361715875)) (node (lf 16040845519) (lf 1103500667102363686) (lf 16040845519) (lf 16040845519)) (node (lf 2056371) (lf 792723704303190036) (lf 2056371) (lf 2056371))) (node (node (lf 2214731785) (lf 125353386082390) (lf 2214731785) (lf 2214731785)) (node (lf 417827) (lf 8412697198885266473044) (lf 417827) (lf 417827)) (node (lf 52233044189259) (lf 134705073340496) (lf 52233044189259) (lf 52233044189259)) (node (lf 3326217) (lf 8191075029336124031002) (lf 3326217) (lf 3326217))) (node (node (lf 972865490509791368) (lf 8043681221830785957916) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 1597507) (lf 1103469879031496716) (lf 1597507) (lf 1597507)) (node (lf 15369789603) (lf 104464611606536) (lf 15369789603) (lf 15369789603)) (node (lf 3522871) (lf 1044928583045021738) (lf 3522871) (lf 3522871))) (node (node (lf 4362346513) (lf 8486529189186280128556) (lf 4362346513) (lf 4362346513)) (node (lf 44535120453641) (lf 137999716401178) (lf 44535120453641) (lf 44535120453641)) (node (lf 16712016073) (lf 855766401967898636) (lf 16712016073) (lf 16712016073)) (node (lf 3285391) (lf 891809488611885104) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1138699) (lf 109960491499578) (lf 1138699) (lf 1138699)) (node (lf 103915728511147) (lf 8043681241621995257920) (lf 103915728511147) (lf 103915728511147)) (node (lf 1744981) (lf 1130534359763107882) (lf 1744981) (lf 1744981)) (node (lf 7986798679) (lf 891794095449096212) (lf 7986798679) (lf 7986798679))) (node (node (lf 5570224147) (lf 1035953267949748324) (lf 5570224147) (lf 5570224147)) (node (lf 11437512780695877238806) (lf 1117019159478976598) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1810525) (lf 5682227753418909384712) (lf 1810525) (lf 1810525)) (node (lf 3162391) (lf 7453367395972985421850) (lf 3162391) (lf 3162391))) (node (node (lf 18143888236557) (lf 8634058096983858167836) (lf 18143888236557) (lf 18143888236557)) (node (lf 15235375299) (lf 1130522263121756172) (lf 15235375299) (lf 15235375299)) (node (lf 128108474425541) (lf 7453250292487068925960) (lf 128108474425541) (lf 128108474425541)) (node (lf 3227975) (lf 1044946175231066186) (lf 3227975) (lf 3227975))) (node (node (lf 12013838499) (lf 8043645207327418089526) (lf 12013838499) (lf 12013838499)) (node (lf 110514274869385) (lf 137999716450336) (lf 110514274869385) (lf 110514274869385)) (node (lf 129207851638955) (lf 765702106002046988) (lf 129207851638955) (lf 129207851638955)) (node (lf 3539321) (lf 108864402489414) (lf 3539321) (lf 3539321)))))) (node (node (node (node (node (lf 90117) (lf 3416479) (lf 972888582937837642) (lf 90117)) (node (lf 12013887651) (lf 900819986804178998) (lf 12013887651) (lf 12013887651)) (node (lf 128107668906121) (lf 1103489671583268896) (lf 128107668906121) (lf 128107668906121)) (node (lf 7315742821) (lf 972867688861466636) (lf 7315742821) (lf 7315742821))) (node (node (lf 1155211) (lf 5771837451) (lf 1155211) (lf 1155211)) (node (lf 103915728511141) (lf 954868679890862144) (lf 103915728511141) (lf 103915728511141)) (node (lf 12544200349672429731908) (lf 1130514568956166192) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 16577781943) (lf 8191264177221939052564) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013756563) (lf 1053968765970890854) (lf 12013756563) (lf 12013756563)) (node (lf 12819292311) (lf 9150639022727563657306) (lf 12819292311) (lf 12819292311)) (node (lf 761885) (lf 7305541231908302716936) (lf 761885) (lf 761885)) (node (lf 3162395) (lf 7969903251635556663322) (lf 3162395) (lf 3162395))) (node (node (lf 51129505521685) (lf 9150638988642703196188) (lf 51129505521685) (lf 51129505521685)) (node (lf 55531042021381) (lf 1130534357749841932) (lf 55531042021381) (lf 55531042021381)) (node (lf 1099005867797004452) (lf 7305703361494888349704) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3260747) (lf 999917875538673752) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1138823) (lf 774704907143184412) (lf 8191327254005001420868) (lf 1138823)) (node (lf 88859811120685952352403462) (lf 8412697182392592056374) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15772377291) (lf 134701986906160) (lf 15772377291) (lf 15772377291)) (node (lf 131407411994831) (lf 7453376395475658784780) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 6346382602072256233604) (lf 105562176667712) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11879702699) (lf 8634103152771341254720) (lf 11879702699) (lf 11879702699)) (node (lf 52232775721031) (lf 134704671473752) (lf 52232775721031) (lf 52232775721031)) (node (lf 2056381) (lf 972867689532555286) (lf 2056381) (lf 2056381))) (node (node (lf 954848892909928580) (lf 819740897981153308) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 172627285327898) (lf 1130494775062216712) (lf 172627285327898) (lf 172627285327898)) (node (lf 52232909938767) (lf 5903633718300100444168) (lf 52232909938767) (lf 52232909938767)) (node (lf 3260711) (lf 7453277327278972731424) (lf 3260711) (lf 3260711))) (node (node (lf 8117288054694580748428) (lf 1053936877918699564) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 125908377182341) (lf 1130531059751780372) (lf 125908377182341) (lf 125908377182341)) (node (lf 128108608413863) (lf 8560172030501967134728) (lf 128108608413863) (lf 128108608413863)) (node (lf 3391835) (lf 7969885243834116915238) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4630618117) (lf 819749699509993516) (lf 8781623067663315697738) (lf 4630618117)) (node (lf 1400875) (lf 109956934729786) (lf 1400875) (lf 1400875)) (node (lf 5302214727) (lf 134706147655790) (lf 5302214727) (lf 5302214727)) (node (lf 2023669) (lf 7305604288900155785236) (lf 2023669) (lf 2023669))) (node (node (lf 1433735) (lf 1117002666804314123) (lf 1433735) (lf 1433735)) (node (lf 106114751783085) (lf 9150566955237920948296) (lf 106114751783085) (lf 106114751783085)) (node (lf 66526426882121) (lf 1103500669249847366) (lf 66526426882121) (lf 66526426882121)) (node (lf 3285391) (lf 909809593470238742) (lf 3285391) (lf 3285391))) (node (node (lf 1319063) (lf 1116978477548388380) (lf 1319063) (lf 1319063)) (node (lf 21475368992) (lf 1130522262853320712) (lf 21475368992) (lf 21475368992)) (node (lf 1585318752055656528) (lf 738678308946051080) (lf 1585318752055656528) (lf 1585318752055656528)) (node (lf 3309873) (lf 1044923081460154400) (lf 3309873) (lf 3309873))) (node (node (lf 10671579287) (lf 8043735273822407524396) (lf 10671579287) (lf 10671579287)) (node (lf 8486430125394151096454) (lf 134700241387542) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7047258185) (lf 8191327221019652587528) (lf 7047258185) (lf 7047258185)) (node (lf 3539301) (lf 972881984525893674) (lf 3539301) (lf 3539301)))) (node (node (node (lf 319495) (lf 900819990092513334) (lf 319495) (lf 319495)) (node (lf 1053937981793255562) (lf 136347495612474) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1728595) (lf 1130534359494672422) (lf 1728595) (lf 1728595)) (node (lf 2040053) (lf 747678907372978196) (lf 2040053) (lf 2040053))) (node (node (lf 5436219409) (lf 136347495612423) (lf 5436219409) (lf 5436219409)) (node (lf 12282388643) (lf 9150611997831264501844) (lf 12282388643) (lf 12282388643)) (node (lf 12765570287955625000986) (lf 1103503968992739416) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3293453) (lf 7305658335394219212826) (lf 3293453) (lf 3293453))) (node (node (lf 87421711769747) (lf 954848888681562140) (lf 87421711769747) (lf 87421711769747)) (node (lf 6644359235) (lf 1130494775330652172) (lf 6644359235) (lf 6644359235)) (node (lf 15772442787) (lf 999889286357303304) (lf 15772442787) (lf 15772442787)) (node (lf 3506491) (lf 108864403177542) (lf 3506491) (lf 3506491))) (node (node (lf 10805813393) (lf 900819985864540214) (lf 10805813393) (lf 10805813393)) (node (lf 57729796874309) (lf 1130511268944838682) (lf 57729796874309) (lf 57729796874309)) (node (lf 61030211084331) (lf 855768600991186956) (lf 61030211084331) (lf 61030211084331)) (node (lf 3391859) (lf 8191264192615101841456) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 286727) (lf 3539325) (lf 122058542137424) (lf 286727)) (node (lf 125905692565637) (lf 8633977046484216512566) (lf 125905692565637) (lf 125905692565637)) (node (lf 8560262138234951729288) (lf 134700912476192) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1957999) (lf 855777397084340236) (lf 1957999) (lf 1957999))) (node (node (lf 1155085) (lf 125351036928007) (lf 1155085) (lf 1155085)) (node (lf 846773498580123812) (lf 8634031095177303195712) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 119311307530437) (lf 1103503966308384816) (lf 119311307530437) (lf 119311307530437)) (node (lf 206716307161192) (lf 1044916484390387732) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1946329107) (lf 1117021359509012586) (lf 1946329107) (lf 1946329107)) (node (lf 16577388695) (lf 1103458883646619656) (lf 16577388695) (lf 16577388695)) (node (lf 14832853149) (lf 8190984947447971807240) (lf 14832853149) (lf 14832853149)) (node (lf 3293467) (lf 747687708834709536) (lf 3293467) (lf 3293467))) (node (node (lf 10478164982626875768844) (lf 7822239236948668891180) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 14295802051) (lf 1130491477332590612) (lf 14295802051) (lf 14295802051)) (node (lf 61029942616135) (lf 882809989696618504) (lf 61029942616135) (lf 61029942616135)) (node (lf 3244369) (lf 7453277330577507614758) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1204363) (lf 900805696709787676) (lf 972886377069412422) (lf 1204363)) (node (lf 1035923583015338118) (lf 8634103147273783115830) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14832722061) (lf 134703329083460) (lf 14832722061) (lf 14832722061)) (node (lf 1949928) (lf 7969903243938975268876) (lf 1949928) (lf 1949928))) (node (node (lf 647199) (lf 1116998269764829248) (lf 647199) (lf 647199)) (node (lf 11745452199) (lf 954873077937373256) (lf 11745452199) (lf 11745452199)) (node (lf 52232641470487) (lf 138004280098920) (lf 52232641470487) (lf 52232641470487)) (node (lf 137455329837244) (lf 7453250300183650320406) (lf 137455329837244) (lf 137455329837244))) (node (node (lf 10256632915856606773254) (lf 8043600157037493141532) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12684992669) (lf 1130500272620437512) (lf 12684992669) (lf 12684992669)) (node (lf 14967062686) (lf 7453160220494521352200) (lf 14967062686) (lf 14967062686)) (node (lf 3457321) (lf 999903581619077152) (lf 3457321) (lf 3457321))) (node (node (lf 8117414157133615890572) (lf 8043645201829859950636) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 47833655337027) (lf 1130491477466808342) (lf 47833655337027) (lf 47833655337027)) (node (lf 9076870068535266394278) (lf 7969885227341442498568) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3318163) (lf 7969903258232626429990) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074084997) (lf 954857688331354156) (lf 8560289168072744091736) (lf 11074084997)) (node (lf 58827831894059) (lf 1053952271081603130) (lf 58827831894059) (lf 58827831894059)) (node (lf 7449731143) (lf 138001461329958) (lf 7449731143) (lf 7449731143)) (node (lf 2007219) (lf 6125039689778361270292) (lf 2007219) (lf 2007219))) (node (node (lf 1695919) (lf 1035944469373550603) (lf 1695919) (lf 1695919)) (node (lf 12953460909) (lf 8634112164368642523208) (lf 12953460909) (lf 12953460909)) (node (lf 8120901705) (lf 1130534361642156102) (lf 8120901705) (lf 8120901705)) (node (lf 3514795) (lf 8560289131788860375062) (lf 3514795) (lf 3514795))) (node (node (lf 1319061) (lf 8043645193033766928412) (lf 1319061) (lf 1319061)) (node (lf 12953575601) (lf 1130531058946473992) (lf 12953575601) (lf 12953575601)) (node (lf 1859683) (lf 7305631303900850290696) (lf 1859683) (lf 1859683)) (node (lf 3473717) (lf 91270471614502) (lf 3473717) (lf 3473717))) (node (node (lf 14966579351) (lf 9150539918246993887276) (lf 14966579351) (lf 14966579351)) (node (lf 1646665) (lf 1130525562327777302) (lf 1646665) (lf 1646665)) (node (lf 128108608659657) (lf 8781650052977196253192) (lf 128108608659657) (lf 128108608659657)) (node (lf 3457383) (lf 8560199070791429079082) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1368199) (lf 1035927976698888203) (lf 1368199) (lf 1368199)) (node (lf 59926403964941) (lf 1035953265466703930) (lf 59926403964941) (lf 59926403964941)) (node (lf 6107619411) (lf 1130514568553513002) (lf 6107619411) (lf 6107619411)) (node (lf 991351) (lf 7453277320681902964756) (lf 991351) (lf 991351))) (node (node (lf 10805715081) (lf 1026940571136852058) (lf 10805715081) (lf 10805715081)) (node (lf 20669939732) (lf 1026940568519524438) (lf 20669939732) (lf 20669939732)) (node (lf 122610245001371) (lf 1130534362850115672) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244303) (lf 765696604417376282) (lf 3244303) (lf 3244303))) (node (node (lf 711654513434574986) (lf 8634031075386093895708) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 13624713411) (lf 134702926233612) (lf 13624713411) (lf 13624713411)) (node (lf 59930162520133) (lf 7453232278088559411208) (lf 59930162520133) (lf 59930162520133)) (node (lf 3408193) (lf 127556100849768) (lf 3408193) (lf 3408193))) (node (node (lf 864779649745649808) (lf 1026920777309962294) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 57729259970569) (lf 134700509823002) (lf 57729259970569) (lf 57729259970569)) (node (lf 61030076604459) (lf 7969687071156861091852) (lf 61030076604459) (lf 61030076604459)) (node (lf 3252619) (lf 1044931877553176624) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 286739) (lf 3441023) (lf 1044957172092174430) (lf 286739)) (node (lf 125355399856260) (lf 8412670160794827784246) (lf 125355399856260) (lf 125355399856260)) (node (lf 12175256455500754599946) (lf 1130525562998865952) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7449927759) (lf 7453277316283856453644) (lf 7449927759) (lf 7449927759))) (node (node (lf 9887652997286160605194) (lf 126453166161978) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 846773498580074636) (lf 1035933474257289280) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 119311307415701) (lf 1130534360165761072) (lf 119311307415701) (lf 119311307415701)) (node (lf 16712130777) (lf 7453178242589612261398) (lf 16712130777) (lf 16712130777))) (node (node (lf 10182981046450943836164) (lf 774704901707366428) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1581239) (lf 1103464381204840456) (lf 1581239) (lf 1581239)) (node (lf 1826911) (lf 738671711876186120) (lf 1826911) (lf 1826911)) (node (lf 3490077) (lf 972867690203643936) (lf 3490077) (lf 3490077))) (node (node (lf 86322065875085) (lf 8486322023603420708908) (lf 86322065875085) (lf 86322065875085)) (node (lf 15369576645) (lf 1103478675661520916) (lf 15369576645) (lf 15369576645)) (node (lf 61029808136231) (lf 972881982244192264) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424597) (lf 999903582021730342) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1597587) (lf 1026906486276390940) (lf 8560262136579375169606) (lf 1597587)) (node (lf 3288653833) (lf 954868679756480570) (lf 3288653833) (lf 3288653833)) (node (lf 14765605004) (lf 134703731736650) (lf 14765605004) (lf 14765605004)) (node (lf 1900720) (lf 1044912086343876620) (lf 1900720) (lf 1900720))) (node (node (lf 1187975) (lf 109960223178824) (lf 1187975) (lf 1187975)) (node (lf 16040452263) (lf 8634031099575349706824) (lf 16040452263) (lf 16040452263)) (node (lf 103367511432038939215151126) (lf 134703328395332) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 25636487262) (lf 891817189890899990) (lf 25636487262) (lf 25636487262))) (node (node (lf 84023517546408279781031942) (lf 9150404801462079504412) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 864796144030826654) (lf 1130511267736879112) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6376104025) (lf 5903651732698609958920) (lf 6376104025) (lf 6376104025)) (node (lf 3244331) (lf 7453376406470775062560) (lf 3244331) (lf 3244331))) (node (node (lf 6375612447) (lf 9150449846254446313516) (lf 6375612447) (lf 6375612447)) (node (lf 56630687883331) (lf 1130494776001740822) (lf 56630687883331) (lf 56630687883331)) (node (lf 9076870067985174806694) (lf 7969903241739952013320) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3490145) (lf 972868784883367974) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13221601413) (lf 981879286095626284) (lf 13221601413) (lf 13221601413)) (node (lf 96218878664867) (lf 1026937269984591930) (lf 96218878664867) (lf 96218878664867)) (node (lf 16040714443) (lf 1103492970520854566) (lf 16040714443) (lf 16040714443)) (node (lf 2023603) (lf 720657309608706068) (lf 2023603) (lf 2023603))) (node (node (lf 2214731789) (lf 119855827861590) (lf 2214731789) (lf 2214731789)) (node (lf 1466419) (lf 1035944469373567060) (lf 1466419) (lf 1466419)) (node (lf 16711885001) (lf 1130525565817438282) (lf 16711885001) (lf 16711885001)) (node (lf 3211529) (lf 7305631313796454940698) (lf 3211529) (lf 3211529))) (node (node (lf 1319049) (lf 9150449837458353291292) (lf 1319049) (lf 1319049)) (node (lf 12953559201) (lf 1130484879725854732) (lf 12953559201) (lf 12953559201)) (node (lf 15504023779) (lf 8560009900915381501960) (lf 15504023779) (lf 15504023779)) (node (lf 3408183) (lf 104465014489130) (lf 3408183) (lf 3408183))) (node (node (lf 35736342732817) (lf 8486484153190006341676) (lf 35736342732817) (lf 35736342732817)) (node (lf 40136939708425) (lf 1103469879971020826) (lf 40136939708425) (lf 40136939708425)) (node (lf 16712016101) (lf 7453151215494289850380) (lf 16712016101) (lf 16712016101)) (node (lf 3457387) (lf 7453367408067613327408) (lf 3457387) (lf 3457387)))) (node (node (node (lf 13490004101) (lf 1116992772475125814) (lf 13490004101) (lf 13490004101)) (node (lf 1351139264859291660) (lf 1117021358502264890) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 14698569923) (lf 1130525563669954602) (lf 14698569923) (lf 14698569923)) (node (lf 974951) (lf 7305793440084505690132) (lf 974951) (lf 974951))) (node (node (lf 1543675923) (lf 1117012562409111563) (lf 1543675923) (lf 1543675923)) (node (lf 1396146124410372118) (lf 1035953265466703958) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 9224371956933029609626) (lf 1130534363923857512) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3178773) (lf 909831588668850202) (lf 3178773) (lf 3178773))) (node (node (lf 981871590588432522) (lf 1035913683047989276) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 14161600707) (lf 134699570298892) (lf 14161600707) (lf 14161600707)) (node (lf 1603338648727339076) (lf 8560036922513145774088) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3547567) (lf 1044943976207810630) (lf 3547567) (lf 3547567))) (node (node (lf 6644129827) (lf 7379562420672666271798) (lf 6644129827) (lf 6644129827)) (node (lf 57730333745161) (lf 1130531060154433562) (lf 57730333745161) (lf 57730333745161)) (node (lf 13355929156955920744490) (lf 7305631306099873546252) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3449251) (lf 107764890861636) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1138821) (lf 105562176487435) (lf 8560181070686570725444) (lf 1138821)) (node (lf 6912532515) (lf 1026920777310191670) (lf 6912532515) (lf 6912532515)) (node (lf 14698537163) (lf 134701315817510) (lf 14698537163) (lf 14698537163)) (node (lf 16040943823) (lf 1044939576550686732) (lf 16040943823) (lf 16040943823))) (node (node (lf 11611021453) (lf 136348502523962) (lf 11611021453) (lf 11611021453)) (node (lf 7449485359) (lf 8486484164185122619456) (lf 7449485359) (lf 7449485359)) (node (lf 9002984002601856041108) (lf 138001998397510) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2056411) (lf 8191075027137100775446) (lf 2056411) (lf 2056411))) (node (node (lf 10537312389) (lf 8412490002516081475612) (lf 10537312389) (lf 10537312389)) (node (lf 16644571318) (lf 1130491476527284232) (lf 16644571318) (lf 16644571318)) (node (lf 778327) (lf 666607517010395144) (lf 778327) (lf 778327)) (node (lf 3244321) (lf 7305658338692754096160) (lf 3244321) (lf 3244321))) (node (node (lf 121506840682637) (lf 954857684640153644) (lf 121506840682637) (lf 121506840682637)) (node (lf 125907571875973) (lf 1103490770289606676) (lf 125907571875973) (lf 125907571875973)) (node (lf 128108608643271) (lf 7305793433487435923464) (lf 128108608643271) (lf 128108608643271)) (node (lf 3408215) (lf 882796791798988838) (lf 3408215) (lf 3408215)))) (node (node (node (lf 872488965) (lf 1116978478555529244) (lf 999910174259544138) (lf 872488965)) (node (lf 162730942447624) (lf 1035933474257109050) (lf 162730942447624) (lf 162730942447624)) (node (lf 5436465227) (lf 134705073913950) (lf 5436465227) (lf 5436465227)) (node (lf 811091) (lf 7453160227091591118868) (lf 811091) (lf 811091))) (node (node (lf 1302667) (lf 1035937874786959432) (lf 1302667) (lf 1302667)) (node (lf 4362477613) (lf 1035937872303800392) (lf 4362477613) (lf 4362477613)) (node (lf 48934106603593) (lf 1130525565414785092) (lf 48934106603593) (lf 48934106603593)) (node (lf 3219847) (lf 7305793441184017317910) (lf 3219847) (lf 3219847))) (node (node (lf 100615985488019) (lf 981870486714007580) (lf 100615985488019) (lf 100615985488019)) (node (lf 864796144030826654) (lf 1130514566271811592) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6376005665) (lf 7453178234893030866952) (lf 6376005665) (lf 6376005665)) (node (lf 3391789) (lf 8560181050895361425440) (lf 3391789) (lf 3391789))) (node (node (lf 10805829787) (lf 8412616112101741101100) (lf 10805829787) (lf 10805829787)) (node (lf 98531217821735768226848774) (lf 138001461198870) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 66527500755017) (lf 972852292208951304) (lf 66527500755017) (lf 66527500755017)) (node (lf 3391845) (lf 8560289140584953397286) (lf 3391845) (lf 3391845)))) (node (node (node (lf 7231862348606289805445) (lf 1116987273641295883) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 783720904639398026) (lf 119852807929914) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1071978770998051014) (lf 1103503965637296166) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1859795) (lf 891802896105521172) (lf 1859795) (lf 1859795))) (node (node (lf 3288473609) (lf 126452897726550) (lf 3288473609) (lf 3288473609)) (node (lf 417811) (lf 8634058127770183745620) (lf 417811) (lf 417811)) (node (lf 51133398212635) (lf 138003608223824) (lf 51133398212635) (lf 51133398212635)) (node (lf 3178765) (lf 765702106941571098) (lf 3178765) (lf 3178765))) (node (node (lf 1269787) (lf 8412616103305648078876) (lf 1269787) (lf 1269787)) (node (lf 4765294659) (lf 1130491476795719692) (lf 4765294659) (lf 4765294659)) (node (lf 15772475619) (lf 891802895300214792) (lf 15772475619) (lf 15772475619)) (node (lf 3359035) (lf 104465417142320) (lf 3359035) (lf 3359035))) (node (node (lf 10625612834976808796176) (lf 9150611975841031946284) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 57730333745223) (lf 1130494776270176282) (lf 57730333745223) (lf 57730333745223)) (node (lf 1117020816129425608) (lf 7453160222693544607756) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3309935) (lf 7969885249331675054128) (lf 3309935) (lf 3309935)))) (node (node (node (lf 106507) (lf 116557292929082) (lf 106507) (lf 106507)) (node (lf 97318390292621) (lf 8412616123096857378880) (lf 97318390292621) (lf 97318390292621)) (node (lf 51132995624981) (lf 138001461411888) (lf 51132995624981) (lf 51132995624981)) (node (lf 7986798647) (lf 7969885233938512265236) (lf 7986798647) (lf 7986798647))) (node (node (lf 10403094675) (lf 1117018060974129252) (lf 10403094675) (lf 10403094675)) (node (lf 1396180759362191382) (lf 1117021358502264918) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 761947) (lf 5903588682303826657288) (lf 761947) (lf 761947)) (node (lf 3211543) (lf 7453376403172240179226) (lf 3211543) (lf 3211543))) (node (node (lf 51129505521691) (lf 9150566931048665137180) (lf 51129505521691) (lf 51129505521691)) (node (lf 1613893) (lf 1103503963892465676) (lf 1613893) (lf 1613893)) (node (lf 128108474425509) (lf 765686708812726280) (lf 128108474425509) (lf 128108474425509)) (node (lf 3260743) (lf 1071967772995338314) (lf 3260743) (lf 3260743))) (node (node (lf 15235063971) (lf 8412580088802280210486) (lf 15235063971) (lf 15235063971)) (node (lf 128107668906183) (lf 1130494776672829472) (lf 128107668906183) (lf 128107668906183)) (node (lf 1126030764498763978) (lf 104464611639308) (lf 1126030764498763978) (lf 1126030764498763978)) (node (lf 3187075) (lf 972886383914582086) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 155653) (lf 3441021) (lf 1044946176975896650) (lf 155653)) (node (lf 15235113123) (lf 8043681236124437119030) (lf 15235113123) (lf 15235113123)) (node (lf 1044953874296258756) (lf 1103490771094913056) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7315742765) (lf 6272640659568023879692) (lf 7315742765) (lf 7315742765))) (node (node (lf 1269899) (lf 9328836666) (lf 1269899) (lf 1269899)) (node (lf 97318390243469) (lf 8043735284817523802176) (lf 97318390243469) (lf 97318390243469)) (node (lf 12544200349672429731860) (lf 134701986218032) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 136356019617974) (lf 8781559987581718446100) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 14161240211) (lf 1117019160485757030) (lf 14161240211) (lf 14161240211)) (node (lf 16577454263) (lf 9150621013826612281444) (lf 16577454263) (lf 16577454263)) (node (lf 6241820701) (lf 7453115184498247565320) (lf 6241820701) (lf 6241820701)) (node (lf 3195163) (lf 8191264180520473935898) (lf 3195163) (lf 3195163))) (node (node (lf 10478164982626875818004) (lf 819749694074175532) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 13490495683) (lf 1103466581033435156) (lf 13490495683) (lf 13490495683)) (node (lf 1099004218327990436) (lf 7453277314084833198088) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3293515) (lf 1071975469576732760) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1204359) (lf 85770967138332) (lf 8560262135479863541828) (lf 1204359)) (node (lf 127005875298467) (lf 8634058111277509328950) (lf 127005875298467) (lf 127005875298467)) (node (lf 8634058124478159274122) (lf 138000521789488) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131407411994799) (lf 891789697402585100) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 253969) (lf 1026926277485690944) (lf 253969) (lf 253969)) (node (lf 11879702695) (lf 8634112159970596012096) (lf 11879702695) (lf 11879702695)) (node (lf 52232775720983) (lf 134705074126942) (lf 52232775720983) (lf 52232775720983)) (node (lf 2007261) (lf 855775198732140566) (lf 2007261) (lf 2007261))) (node (node (lf 1237015) (lf 7379517370382741323804) (lf 1237015) (lf 1237015)) (node (lf 1414162721943142426) (lf 1103475376321282056) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6376087639) (lf 6124994647185017716744) (lf 6376087639) (lf 6376087639)) (node (lf 3309863) (lf 909831589071503392) (lf 3309863) (lf 3309863))) (node (node (lf 8117414157133615939732) (lf 1116987273641410604) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 8412670170696942895236) (lf 1130534358286712852) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 131407143526567) (lf 8781532959386884407304) (lf 131407143526567) (lf 131407143526567)) (node (lf 3440987) (lf 8191246172719034187814) (lf 3440987) (lf 3440987)))) (node (node (node (lf 4630683653) (lf 94561892663307) (lf 999917870841004112) (lf 4630683653)) (node (lf 32438747504683) (lf 981894675969933370) (lf 32438747504683) (lf 32438747504683)) (node (lf 6375989323) (lf 138004682539118) (lf 6375989323) (lf 6375989323)) (node (lf 2056437) (lf 7453178241490100633620) (lf 2056437) (lf 2056437))) (node (node (lf 1695879) (lf 1117002668079775816) (lf 1695879) (lf 1695879)) (node (lf 11879702701) (lf 8486529204579442917448) (lf 11879702701) (lf 11879702701)) (node (lf 5973385289) (lf 1103503967784779846) (lf 5973385289) (lf 5973385289)) (node (lf 3318163) (lf 7969903249436533407766) (lf 3318163) (lf 3318163))) (node (node (lf 1237129) (lf 7379562406379015110684) (lf 1237129) (lf 1237129)) (node (lf 175926222913568) (lf 1103503963624030216) (lf 175926222913568) (lf 175926222913568)) (node (lf 1585318752055656480) (lf 6125039683181291503624) (lf 1585318752055656480) (lf 1585318752055656480)) (node (lf 3375413) (lf 8191327234213792120864) (lf 3375413) (lf 3375413))) (node (node (lf 12819095707) (lf 8412670155297269645356) (lf 12819095707) (lf 12819095707)) (node (lf 1035937878814244998) (lf 137998776270870) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 8121032777) (lf 8560262102494514708488) (lf 8121032777) (lf 8121032777)) (node (lf 3359079) (lf 7453367404769078444074) (lf 3359079) (lf 3359079)))) (node (node (node (lf 581639) (lf 954863185621057590) (lf 581639) (lf 581639)) (node (lf 1417261) (lf 1026940568519524410) (lf 1417261) (lf 1417261)) (node (lf 5839167571) (lf 1130500274902138922) (lf 5839167571) (lf 5839167571)) (node (lf 2007269) (lf 7453250299084138692628) (lf 2007269) (lf 2007269))) (node (node (lf 9731940489) (lf 136348502523990) (lf 9731940489) (lf 9731940489)) (node (lf 12282388627) (lf 8634112170965712289876) (lf 12282388627) (lf 12282388627)) (node (lf 12765570287955624935450) (lf 1103509466550960216) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3326221) (lf 7453232287984164061210) (lf 3326221) (lf 3326221))) (node (node (lf 120407194837147) (lf 8043735265026314502172) (lf 120407194837147) (lf 120407194837147)) (node (lf 5570650179) (lf 1103475376589717516) (lf 5570650179) (lf 5570650179)) (node (lf 1876069) (lf 855775197792616456) (lf 1876069) (lf 1876069)) (node (lf 3522875) (lf 111063426433098) (lf 3522875) (lf 3522875))) (node (node (lf 12953329821) (lf 954863182198292534) (lf 12953329821) (lf 12953329821)) (node (lf 44535120437257) (lf 1103490770692259866) (lf 44535120437257) (lf 44535120437257)) (node (lf 59930565173291) (lf 7305604284502109274124) (lf 59930565173291) (lf 59930565173291)) (node (lf 3424627) (lf 8560199074089963962416) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 548871) (lf 3359103) (lf 127556100358224) (lf 548871)) (node (lf 94569074278532) (lf 9150485880549023481910) (lf 94569074278532) (lf 94569074278532)) (node (lf 1044953874296258696) (lf 137999447359520) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 7449960551) (lf 7305676342096147333132) (lf 7449960551) (lf 7449960551))) (node (node (lf 80999653353768227677749252) (lf 125351036928011) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 792728653582860428) (lf 9150539929242110165056) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 119311307530389) (lf 1130525564072607792) (lf 119311307530389) (lf 119311307530389)) (node (lf 206716307161176) (lf 1071938082557263892) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 5704425491) (lf 1117021358502264843) (lf 5704425491) (lf 5704425491)) (node (lf 105015642742935) (lf 1130480481410842632) (lf 105015642742935) (lf 105015642742935)) (node (lf 1810645) (lf 5534689829625983565832) (lf 1810645) (lf 1810645)) (node (lf 3375389) (lf 891802896910827552) (lf 3375389) (lf 3375389))) (node (node (lf 88521223397517) (lf 819749695953223724) (lf 88521223397517) (lf 88521223397517)) (node (lf 15369543875) (lf 134701181468692) (lf 15369543875) (lf 15369543875)) (node (lf 61029942616103) (lf 891817188951375880) (lf 61029942616103) (lf 61029942616103)) (node (lf 3342673) (lf 891817190964641830) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1335435) (lf 85770967367708) (lf 999907975236288582) (lf 1335435)) (node (lf 1035927981061849222) (lf 8634112154473037873206) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14832672909) (lf 138001863966788) (lf 14832672909) (lf 14832672909)) (node (lf 15973810352) (lf 8191264172823892541452) (lf 15973810352) (lf 15973810352))) (node (node (lf 647215) (lf 1116998270033264704) (lf 647215) (lf 647215)) (node (lf 12819226795) (lf 8043735289215570313288) (lf 12819226795) (lf 12819226795)) (node (lf 52232641372183) (lf 138004682752110) (lf 52232641372183) (lf 52232641372183)) (node (lf 210014640652382) (lf 7305703369191469744150) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 10256777031044682629126) (lf 8412535038512355262492) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 105565801250972) (lf 134702926200840) (lf 105565801250972) (lf 105565801250972)) (node (lf 122610177917086) (lf 675614716265152520) (lf 122610177917086) (lf 122610177917086)) (node (lf 3522857) (lf 7305793446681575456800) (lf 3522857) (lf 3522857))) (node (node (lf 1302559) (lf 8412580083304722071596) (lf 1302559) (lf 1302559)) (node (lf 56629748359235) (lf 134701181485078) (lf 56629748359235) (lf 56629748359235)) (node (lf 8781695141208057757862) (lf 8191246156226359771144) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3375457) (lf 8191264187117543702566) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13221568645) (lf 94563771711499) (lf 13221568645) (lf 13221568645)) (node (lf 90068884478223274941366282) (lf 1117002666804314170) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449862223) (lf 1130511269750145062) (lf 7449862223) (lf 7449862223)) (node (lf 2056439) (lf 855771900062990356) (lf 2056439) (lf 2056439))) (node (node (lf 7600842271574581133446) (lf 1117009264881107028) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11879686289) (lf 9150620998433449492552) (lf 11879686289) (lf 11879686289)) (node (lf 136903762026697) (lf 134703731048522) (lf 136903762026697) (lf 136903762026697)) (node (lf 3547567) (lf 6125039693076896153626) (lf 3547567) (lf 3547567))) (node (node (lf 1220745) (lf 8412580074508629049372) (lf 1220745) (lf 1220745)) (node (lf 12953575585) (lf 1103512759717183496) (lf 12953575585) (lf 12953575585)) (node (lf 6913040483) (lf 7453205256490795139080) (lf 6913040483) (lf 6913040483)) (node (lf 3506485) (lf 972868789983707174) (lf 3506485) (lf 3506485))) (node (node (lf 14966841503) (lf 981879282807259180) (lf 14966841503) (lf 14966841503)) (node (lf 44535120453701) (lf 1103509462121775126) (lf 44535120453701) (lf 44535120453701)) (node (lf 16712016103) (lf 6124985642184786214924) (lf 16712016103) (lf 16712016103)) (node (lf 3359083) (lf 909831590145245232) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1630343) (lf 1035927979182309430) (lf 1630343) (lf 1630343)) (node (lf 59926672416781) (lf 1053967664244621370) (lf 59926672416781) (lf 59926672416781)) (node (lf 14698586323) (lf 138000118448170) (lf 14698586323) (lf 14698586323)) (node (lf 8121147495) (lf 792714903646765076) (lf 8121147495) (lf 8121147495))) (node (node (lf 11879456905) (lf 1035947767908483083) (lf 11879456905) (lf 11879456905)) (node (lf 2523156) (lf 1035947767908483158) (lf 2523156) (lf 2523156)) (node (lf 120410684874907) (lf 1103509466953613406) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260687) (lf 8191120065332397817882) (lf 3260687) (lf 3260687))) (node (node (lf 8043492070650799079562) (lf 9150539909450900865052) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 14161584323) (lf 138001461116940) (lf 14161584323) (lf 14161584323)) (node (lf 59930430971973) (lf 747672310303211528) (lf 59930430971973) (lf 59930430971973)) (node (lf 3440961) (lf 108862657658950) (lf 3440961) (lf 3440961))) (node (node (lf 1335331) (lf 1035927976698921014) (lf 1335331) (lf 1335331)) (node (lf 57730333810761) (lf 137999044706330) (lf 57730333810761) (lf 57730333810761)) (node (lf 13355938164705535475786) (lf 8191048000041778364428) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3375481) (lf 8191327243009885143088) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 548883) (lf 3473791) (lf 891820483728162884) (lf 548883)) (node (lf 125355869642884) (lf 8486457137089800208438) (lf 125355869642884) (lf 125355869642884)) (node (lf 12175328513094792527882) (lf 1103509462792863776) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7449927727) (lf 891817189219811340) (lf 7449927727) (lf 7449927727))) (node (node (lf 9887652997285959254020) (lf 128649974464523) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1433647) (lf 1053947873035206720) (lf 1433647) (lf 1433647)) (node (lf 121510330671253) (lf 134703329296452) (lf 121510330671253) (lf 121510330671253)) (node (lf 16712016089) (lf 6125039690877872898070) (lf 16712016089) (lf 16712016089))) (node (node (lf 10537312403) (lf 7379472334386467536924) (lf 10537312403) (lf 10537312403)) (node (lf 16711688375) (lf 1103466580228128776) (lf 16711688375) (lf 16711688375)) (node (lf 6376087639) (lf 7231790284410349322248) (lf 6376087639) (lf 6376087639)) (node (lf 3522845) (lf 999889287967916064) (lf 3522845) (lf 3522845))) (node (node (lf 103914386186381) (lf 8633895976193365557292) (lf 103914386186381) (lf 103914386186381)) (node (lf 13490495621) (lf 1130500273425743892) (lf 13490495621) (lf 13490495621)) (node (lf 108203214782563847118798918) (lf 999903580008464392) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3490133) (lf 1044939578295517222) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1597603) (lf 1035913683047514123) (lf 8781623065464292442182) (lf 1597603)) (node (lf 7046832167) (lf 105558888153146) (lf 7046832167) (lf 7046832167)) (node (lf 120959836651660) (lf 138002266619978) (lf 120959836651660) (lf 120959836651660)) (node (lf 974947) (lf 8191327223218675843084) (lf 974947) (lf 974947))) (node (node (lf 1302673) (lf 981894679258415176) (lf 1302673) (lf 1302673)) (node (lf 16040583343) (lf 9150539933640156676168) (lf 16040583343) (lf 16040583343)) (node (lf 103367511405016791359471638) (lf 138001863278660) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3162371) (lf 909831588400414742) (lf 3162371) (lf 3162371))) (node (node (lf 10671546515) (lf 900805692213379100) (lf 10671546515) (lf 10671546515)) (node (lf 105565935550638) (lf 1103490769484300296) (lf 105565935550638) (lf 105565935550638)) (node (lf 6376103969) (lf 855768600722751496) (lf 6376103969) (lf 6376103969)) (node (lf 3260715) (lf 891800692518862880) (lf 3260715) (lf 3260715))) (node (node (lf 2080595991) (lf 7822320301741961707564) (lf 2080595991) (lf 2080595991)) (node (lf 56630687948871) (lf 1130496975025029142) (lf 56630687948871) (lf 56630687948871)) (node (lf 1908841) (lf 8191264170624869285896) (lf 1908841) (lf 1908841)) (node (lf 3514795) (lf 1044926379995037734) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074183301) (lf 1026915282369413164) (lf 11074183301) (lf 11074183301)) (node (lf 129204361732267) (lf 1035944469373550650) (lf 129204361732267) (lf 129204361732267)) (node (lf 14966972615) (lf 1130514568285077542) (lf 14966972615) (lf 14966972615)) (node (lf 2056419) (lf 7969714097152671875092) (lf 2056419) (lf 2056419))) (node (node (lf 3288473613) (lf 119852807929867) (lf 3288473613) (lf 3288473613)) (node (lf 450611) (lf 1053958868151484500) (lf 450611) (lf 450611)) (node (lf 136354006204616) (lf 1130534361910591562) (lf 136354006204616) (lf 136354006204616)) (node (lf 3227913) (lf 7453205266386399789082) (lf 3227913) (lf 3227913))) (node (node (lf 1777825) (lf 7822320292945868685340) (lf 1777825) (lf 1777825)) (node (lf 12953460897) (lf 1103466580496564236) (lf 12953460897) (lf 12953460897)) (node (lf 15772459235) (lf 747687707224096776) (lf 15772459235) (lf 15772459235)) (node (lf 3424567) (lf 909820594223661098) (lf 3424567) (lf 3424567))) (node (node (lf 2214830097) (lf 8634058105779951190060) (lf 2214830097) (lf 2214830097)) (node (lf 48933703852103) (lf 1130491477735243802) (lf 48933703852103) (lf 48933703852103)) (node (lf 15638241481) (lf 666609716033650700) (lf 15638241481) (lf 15638241481)) (node (lf 3195245) (lf 882802289357127728) (lf 3195245) (lf 3195245)))) (node (node (node (lf 13490069641) (lf 105562176487482) (lf 13490069641) (lf 13490069641)) (node (lf 1351139265060642828) (lf 7822320312737077985344) (lf 1351139265060642828) (lf 1351139265060642828)) (node (lf 14698569875) (lf 1130531061228175402) (lf 14698569875) (lf 14698569875)) (node (lf 974935) (lf 882786896194338836) (lf 974935) (lf 974935))) (node (node (lf 1812111379) (lf 1117012563684425818) (lf 1812111379) (lf 1812111379)) (node (lf 1396180759362289702) (lf 1117018059967332438) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 9224362949183415074970) (lf 5460866824533992112136) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3195157) (lf 999903581216423962) (lf 3195157) (lf 3195157))) (node (node (lf 1286173) (lf 1116978477548617756) (lf 1286173) (lf 1286173)) (node (lf 15235342531) (lf 137998105182220) (lf 15235342531) (lf 15235342531)) (node (lf 1603340847750594628) (lf 6494019600652427411464) (lf 1603340847750594628) (lf 1603340847750594628)) (node (lf 3162439) (lf 111061680914506) (lf 3162439) (lf 3162439))) (node (node (lf 11208532131) (lf 7822284278442500816950) (lf 11208532131) (lf 11208532131)) (node (lf 119310502125765) (lf 1130534358689366042) (lf 119310502125765) (lf 119310502125765)) (node (lf 13355938164155175485482) (lf 7453205258689818394636) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3473785) (lf 972885284402954308) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1204357) (lf 9060401163) (lf 972885277557784644) (lf 1204357)) (node (lf 3691372583) (lf 1035927976699150390) (lf 3691372583) (lf 3691372583)) (node (lf 15772278987) (lf 137999850700838) (lf 15772278987) (lf 15772278987)) (node (lf 16040943791) (lf 1071961174314958860) (lf 16040943791) (lf 16040943791))) (node (node (lf 10537246853) (lf 136347495383051) (lf 10537246853) (lf 10537246853)) (node (lf 3154468903) (lf 8634058116775067467840) (lf 3154468903) (lf 3154468903)) (node (lf 9003002017000365523092) (lf 134703731949642) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 893021) (lf 891802896239738902) (lf 893021) (lf 893021))) (node (node (lf 14295474325) (lf 8486276978811053899804) (lf 14295474325) (lf 14295474325)) (node (lf 32439015923739) (lf 134701181370376) (lf 32439015923739) (lf 32439015923739)) (node (lf 6376054815) (lf 7969660047360073564168) (lf 6376054815) (lf 6376054815)) (node (lf 3277089) (lf 7453232291282698944544) (lf 3277089) (lf 3277089))) (node (node (lf 103914386137229) (lf 94563771826220) (lf 103914386137229) (lf 103914386137229)) (node (lf 15369674949) (lf 134700107169812) (lf 15369674949) (lf 15369674949)) (node (lf 131407277777095) (lf 882780299124572168) (lf 131407277777095) (lf 131407277777095)) (node (lf 3424599) (lf 7969876236634862157862) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1409359877) (lf 1116978477548142603) (lf 1044946171204337738) (lf 1409359877)) (node (lf 162734700625958) (lf 1053947873035026490) (lf 162734700625958) (lf 162734700625958)) (node (lf 5436465223) (lf 138003608797278) (lf 5436465223) (lf 5436465223)) (node (lf 811059) (lf 675621313334919188) (lf 811059) (lf 811059))) (node (node (lf 1433739) (lf 1053952271081603079) (lf 1433739) (lf 1433739)) (node (lf 35737416605713) (lf 1053952271081717832) (lf 35737416605713) (lf 35737416605713)) (node (lf 66526426882133) (lf 1130514570432561222) (lf 66526426882133) (lf 66526426882133)) (node (lf 3227907) (lf 882787995705966614) (lf 3227907) (lf 3227907))) (node (node (lf 819742003734659206) (lf 1026906483658801180) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015575691422) (lf 134699301863432) (lf 105015575691422) (lf 105015575691422)) (node (lf 6241853521) (lf 693629114774667272) (lf 6241853521) (lf 6241853521)) (node (lf 3440941) (lf 909815091028377632) (lf 3440941) (lf 3440941))) (node (node (lf 10805829783) (lf 8633977040986658373676) (lf 10805829783) (lf 10805829783)) (node (lf 98531217821735768159698950) (lf 1103489670912180246) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8121032807) (lf 999873890375827464) (lf 8121032807) (lf 8121032807)) (node (lf 3424613) (lf 855780697632538666) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1105927) (lf 1116987274916986924) (lf 1105927) (lf 1105927)) (node (lf 8633859947400709554314) (lf 125351037157434) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5436465225) (lf 1130525563401519142) (lf 5436465225) (lf 5436465225)) (node (lf 1859763) (lf 90169886244884) (lf 1859763) (lf 1859763))) (node (node (lf 5435957257) (lf 126450683002891) (lf 5435957257) (lf 5435957257)) (node (lf 3959873587) (lf 9150566961834990714964) (lf 3959873587) (lf 3959873587)) (node (lf 52232909840411) (lf 134705744511056) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195149) (lf 909817295017689114) (lf 3195149) (lf 3195149))) (node (node (lf 50031738724379) (lf 8486403079600620503068) (lf 50031738724379) (lf 50031738724379)) (node (lf 5033730115) (lf 134701181403148) (lf 5033730115) (lf 5033730115)) (node (lf 15504007363) (lf 909817293809729544) (lf 15504007363) (lf 15504007363)) (node (lf 3391803) (lf 909823892758544432) (lf 3391803) (lf 3391803))) (node (node (lf 10805829789) (lf 8634112148975479734316) (lf 10805829789) (lf 10805829789)) (node (lf 48933166964745) (lf 1130496975293464602) (lf 48933166964745) (lf 48933166964745)) (node (lf 1925227) (lf 5903651734897633214476) (lf 1925227) (lf 1925227)) (node (lf 3342703) (lf 8191246178216592326704) (lf 3342703) (lf 3342703)))) (node (node (node (lf 221195) (lf 116553870163979) (lf 221195) (lf 221195)) (node (lf 103915460059301) (lf 8486403099391829803072) (lf 103915460059301) (lf 103915460059301)) (node (lf 46734814781461) (lf 1103490772168654896) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986667575) (lf 8191246162823429537812) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013707411) (lf 1117018059967332363) (lf 12013707411) (lf 12013707411)) (node (lf 12819292339) (lf 8486529214475047567450) (lf 12819292339) (lf 12819292339)) (node (lf 6241869909) (lf 6272523563778688778248) (lf 6241869909) (lf 6241869909)) (node (lf 3227927) (lf 891797393983979546) (lf 3227927) (lf 3227927))) (node (node (lf 15944730714125) (lf 8486529180390187106332) (lf 15944730714125) (lf 15944730714125)) (node (lf 46734143692867) (lf 1103509461450686476) (lf 46734143692867) (lf 46734143692867)) (node (lf 125909316706469) (lf 7969759126551875895304) (lf 125909316706469) (lf 125909316706469)) (node (lf 3342663) (lf 118758262374480) (lf 3342663) (lf 3342663))) (node (node (lf 11476983971) (lf 8486367065097252634678) (lf 11476983971) (lf 11476983971)) (node (lf 128106595147913) (lf 1130496975696117792) (lf 128106595147913) (lf 128106595147913)) (node (lf 1126030764498763946) (lf 891802895568650252) (lf 1126030764498763946) (lf 1126030764498763946)) (node (lf 3219847) (lf 999907981678854214) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 286725) (lf 3473789) (lf 1071967774740168778) (lf 286725)) (node (lf 8338730055520019054755) (lf 8412616117599299239990) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 972888033719779464) (lf 1130512368859136032) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7315693613) (lf 855775198061051916) (lf 7315693613) (lf 7315693613))) (node (node (lf 1400971) (lf 119852807700491) (lf 1400971) (lf 1400971)) (node (lf 103915728511117) (lf 8412670166292385923136) (lf 103915728511117) (lf 103915728511117)) (node (lf 12544200348022960848916) (lf 138000521101360) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 2039929) (lf 972858889278717972) (lf 2039929) (lf 2039929))) (node (node (lf 7748434236364146507923) (lf 1117019159478976523) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282290327) (lf 9150639028225121796196) (lf 12282290327) (lf 12282290327)) (node (lf 14832853205) (lf 630578719991365640) (lf 14832853205) (lf 14832853205)) (node (lf 3244315) (lf 8560199061995336056858) (lf 3244315) (lf 3244315))) (node (node (lf 10478164982626875817996) (lf 7084369473998944649260) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 117111478853827) (lf 1130488178797658132) (lf 117111478853827) (lf 117111478853827)) (node (lf 1099005867796758692) (lf 792708306576998408) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3342667) (lf 1044957170347343966) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1335431) (lf 85765799510027) (lf 909835981749305414) (lf 1335431)) (node (lf 127005875364007) (lf 9150566945342316298294) (lf 127005875364007) (lf 127005875364007)) (node (lf 14832722117) (lf 16443228324) (lf 14832722117) (lf 14832722117)) (node (lf 1076488969238724782) (lf 8191246158425383026700) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 385041) (lf 1035933474257109003) (lf 385041) (lf 385041)) (node (lf 12819243183) (lf 9150620994035402981440) (lf 12819243183) (lf 12819243183)) (node (lf 48934106488855) (lf 138003609010270) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007229) (lf 7453232285785140805654) (lf 2007229) (lf 2007229))) (node (node (lf 47832446984211) (lf 7822239228152575868956) (lf 47832446984211) (lf 47832446984211)) (node (lf 12953559213) (lf 1130496974085505032) (lf 12953559213) (lf 12953559213)) (node (lf 14967062734) (lf 7231799291609604079624) (lf 14967062734) (lf 14967062734)) (node (lf 3408169) (lf 104464342712352) (lf 3408169) (lf 3408169))) (node (node (lf 8117414157133615939724) (lf 7379562415175108132908) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1630279) (lf 1130488178931875862) (lf 1630279) (lf 1630279)) (node (lf 131407143297191) (lf 7453376393276635529224) (lf 131407143297191) (lf 131407143297191)) (node (lf 3490139) (lf 8560181054193896308774) (lf 3490139) (lf 3490139)))) (node (node (node (lf 9463472261) (lf 94567328596012) (lf 1044953867785797712) (lf 9463472261)) (node (lf 32438613270563) (lf 1026930672914726970) (lf 32438613270563) (lf 32438613270563)) (node (lf 7449731147) (lf 1130496976098770982) (lf 7449731147) (lf 7449731147)) (node (lf 2007267) (lf 693635711844433940) (lf 2007267) (lf 2007267))) (node (node (lf 1433759) (lf 116557292945492) (lf 1433759) (lf 1433759)) (node (lf 12953460911) (lf 8634103157169387765832) (lf 12953460911) (lf 12953460911)) (node (lf 8120901717) (lf 1130525565549002822) (lf 8120901717) (lf 8120901717)) (node (lf 3350935) (lf 972859988790345750) (lf 3350935) (lf 3350935))) (node (node (lf 1777815) (lf 7822284264148849655836) (lf 1777815) (lf 1777815)) (node (lf 175926222913568) (lf 1130525561388253192) (lf 175926222913568) (lf 175926222913568)) (node (lf 1585318751787155488) (lf 6493974564656153624584) (lf 1585318751787155488) (lf 1585318751787155488)) (node (lf 3391797) (lf 765703207124287526) (lf 3391797) (lf 3391797))) (node (node (lf 14966579355) (lf 8486457131592242069548) (lf 14966579355) (lf 14966579355)) (node (lf 1035941177416278150) (lf 1103500666028621846) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 15638257893) (lf 8781623031379431981064) (lf 15638257893) (lf 15638257893)) (node (lf 3408231) (lf 909820588586516522) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1122439) (lf 100064618528822) (lf 1122439) (lf 1122439)) (node (lf 26941055131661) (lf 1053962166686400570) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107603027) (lf 138001461362730) (lf 6107603027) (lf 6107603027)) (node (lf 2007253) (lf 8191120062033862934548) (lf 2007253) (lf 2007253))) (node (node (lf 10805715085) (lf 136347495612427) (lf 10805715085) (lf 10805715085)) (node (lf 2523186) (lf 9150621005030519259220) (lf 2523186) (lf 2523186)) (node (lf 12765561280206010400794) (lf 1130531064315183192) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3162383) (lf 855777398023864346) (lf 3162383) (lf 3162383))) (node (node (lf 120407060603027) (lf 8412670146501176623132) (lf 120407060603027) (lf 120407060603027)) (node (lf 6644392003) (lf 1130496974353940492) (lf 6644392003) (lf 6644392003)) (node (lf 59930430972003) (lf 7231871349203642138632) (lf 59930430972003) (lf 59930430972003)) (node (lf 3350935) (lf 118760007827544) (lf 3350935) (lf 3350935))) (node (node (lf 106113677893777) (lf 100061329965110) (lf 106113677893777) (lf 106113677893777)) (node (lf 57730333745221) (lf 1130512368456482842) (lf 57730333745221) (lf 57730333745221)) (node (lf 59930564976683) (lf 7453178237092054122508) (lf 59930564976683) (lf 59930564976683)) (node (lf 3506547) (lf 8781560002974881234992) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 155659) (lf 3383707) (lf 999917877283504216) (lf 155659)) (node (lf 125355869642914) (lf 954863182332723254) (lf 125355869642914) (lf 125355869642914)) (node (lf 1044953874296242312) (lf 1103500666699710496) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 61030076833871) (lf 7453250294686092181516) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 9887580933094851559428) (lf 125353654517818) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 846773498580123788) (lf 981890277923536960) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 117112149942421) (lf 1103509463866605616) (lf 117112149942421) (lf 117112149942421)) (node (lf 206716307046488) (lf 8560289130689348747284) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 5704491029) (lf 1117021359777448042) (lf 5704491029) (lf 5704491029)) (node (lf 135802505322663) (lf 1103463281693196296) (lf 135802505322663) (lf 135802505322663)) (node (lf 14832803997) (lf 5682263782215928414216) (lf 14832803997) (lf 14832803997)) (node (lf 3391773) (lf 909817295420342304) (lf 3391773) (lf 3391773))) (node (node (lf 103914654638235) (lf 8043600165833586163756) (lf 103914654638235) (lf 103914654638235)) (node (lf 125908377182403) (lf 137999716352020) (lf 125908377182403) (lf 125908377182403)) (node (lf 57731273252903) (lf 909831587460890632) (lf 57731273252903) (lf 57731273252903)) (node (lf 3375445) (lf 909831589474156582) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1597579) (lf 85767678558219) (lf 1044943972181082182) (lf 1597579)) (node (lf 1035927981531652230) (lf 9150620988537844842550) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14765605060) (lf 134703463301190) (lf 14765605060) (lf 14765605060)) (node (lf 1949872) (lf 8560199054298754662412) (lf 1949872) (lf 1949872))) (node (node (lf 81605370723245044590002182) (lf 954873081225707592) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040452267) (lf 8412670170690432434248) (lf 16040452267) (lf 16040452267)) (node (lf 65426780905495) (lf 1103490773510832196) (lf 65426780905495) (lf 65426780905495)) (node (lf 25636552814) (lf 7453277321781414592534) (lf 25636552814) (lf 25636552814))) (node (node (lf 10256777044238822162438) (lf 8486322014807327686684) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 106115691372719) (lf 138001461084168) (lf 106115691372719) (lf 106115691372719)) (node (lf 14966964382) (lf 7969669054559328321544) (lf 14966964382) (lf 14966964382)) (node (lf 3162411) (lf 7453367399271520305184) (lf 3162411) (lf 3162411))) (node (node (lf 2214846491) (lf 8486367059599694495788) (lf 2214846491) (lf 2214846491)) (node (lf 47834058006599) (lf 137999716368406) (lf 47834058006599) (lf 47834058006599)) (node (lf 9076843046387410583718) (lf 8560181037701221892104) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3408225) (lf 8560199068592405823526) (lf 3408225) (lf 3408225)))) (node (node (node (lf 10000375941) (lf 94567328825388) (lf 10000375941) (lf 10000375941)) (node (lf 90068884532267570048622602) (lf 116554004594746) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 13893198023) (lf 1103490771497566246) (lf 13893198023) (lf 13893198023)) (node (lf 2023651) (lf 7305631310497920057364) (lf 2023651) (lf 2023651))) (node (node (lf 1187857) (lf 1117009263874179083) (lf 1187857) (lf 1187857)) (node (lf 12953460881) (lf 9150639012831959007304) (lf 12953460881) (lf 12953460881)) (node (lf 14564368585) (lf 138002265931850) (lf 14564368585) (lf 14564368585)) (node (lf 3383707) (lf 6272613645666841002010) (lf 3383707) (lf 3383707))) (node (node (lf 14563844233) (lf 8486367050803601473564) (lf 14563844233) (lf 14563844233)) (node (lf 106115691323553) (lf 1130534357481406472) (lf 106115691323553) (lf 106115691323553)) (node (lf 7181475939) (lf 720650712538939400) (lf 7181475939) (lf 7181475939)) (node (lf 3522869) (lf 999890387747979302) (lf 3522869) (lf 3522869))) (node (node (lf 8191210140627843104918) (lf 1035922479141011500) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 48933166964805) (lf 1130531059885998102) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638257865) (lf 855765302456254476) (lf 15638257865) (lf 15638257865)) (node (lf 3391851) (lf 972881984928546864) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1122313) (lf 1116992771199516679) (lf 1122313) (lf 1122313)) (node (lf 1351106279510458380) (lf 1117018059967332410) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14295916739) (lf 1103500667370799146) (lf 14295916739) (lf 14295916739)) (node (lf 8121147479) (lf 909831588266197012) (lf 8121147479) (lf 8121147479))) (node (node (lf 11879587985) (lf 1053962168901124186) (lf 11879587985) (lf 11879587985)) (node (lf 1499191) (lf 1053962166686400598) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029675210) (lf 1130531064717836382) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3293455) (lf 7305703371390492999706) (lf 3293455) (lf 3293455))) (node (node (lf 981871590655615114) (lf 981870486714236956) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 15235326147) (lf 1103489670241091596) (lf 15235326147) (lf 15235326147)) (node (lf 13134568226422340206660) (lf 7969741112153366380552) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3506497) (lf 972886382169751622) (lf 3506497) (lf 3506497))) (node (node (lf 2886000675) (lf 1053942375476838454) (lf 2886000675) (lf 2886000675)) (node (lf 48933703852041) (lf 1130522264061280282) (lf 48933703852041) (lf 48933703852041)) (node (lf 13355938164705535475754) (lf 6125039685380314759180) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3408249) (lf 891820491110137924) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506559) (lf 7969885260326791331908) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 8634031089679745056822) (lf 1368103) (lf 1368103)) (node (lf 12175328519692063694858) (lf 1130531060557086752) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 13503516619794991923246) (lf 909831587729326092) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 95118293082253) (lf 128652189450298) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288719403) (lf 1116998268757917760) (lf 3288719403) (lf 3288719403)) (node (lf 9003002018649834406084) (lf 138001864179780) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1121531563521933528) (lf 7305631311597431685142) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 14295408787) (lf 7822194192156302082076) (lf 14295408787) (lf 14295408787)) (node (lf 2039991) (lf 1130488177992351752) (lf 2039991) (lf 2039991)) (node (lf 6376087631) (lf 7305577260705321746440) (lf 6376087631) (lf 6376087631)) (node (lf 3178785) (lf 1044925284241702944) (lf 3178785) (lf 3178785))) (node (node (lf 121506572230797) (lf 9150404810258172526636) (lf 121506572230797) (lf 121506572230797)) (node (lf 125908377215173) (lf 138001461182484) (lf 125908377215173) (lf 125908377215173)) (node (lf 108203214782563847118798886) (lf 1044939576282251272) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3539285) (lf 7305793449980110340134) (lf 3539285) (lf 3539285)))) (node (node (node (lf 7158066364012550996100) (lf 1053928083772227612) (lf 8560289158177139441734) (lf 7158066364012550996100)) (node (lf 7046750217) (lf 981890277923356730) (lf 7046750217) (lf 7046750217)) (node (lf 14765555852) (lf 16443015248) (lf 14765555852) (lf 14765555852)) (node (lf 974931) (lf 8781623033578455236620) (lf 974931) (lf 974931))) (node (node (lf 1433745) (lf 1035937874518523976) (lf 1433745) (lf 1433745)) (node (lf 1450033) (lf 981894675970048072) (lf 1450033) (lf 1450033)) (node (lf 1777753) (lf 1103500669115629636) (lf 1777753) (lf 1777753)) (node (lf 3187075) (lf 972881983183716374) (lf 3187075) (lf 3187075))) (node (node (lf 12282159251) (lf 954848888547131420) (lf 12282159251) (lf 12282159251)) (node (lf 105565935550622) (lf 1130512367248523272) (lf 105565935550622) (lf 105565935550622)) (node (lf 6376071249) (lf 7231817306008113594376) (lf 6376071249) (lf 6376071249)) (node (lf 3309867) (lf 7969885240535582031904) (lf 3309867) (lf 3309867))) (node (node (lf 6375596059) (lf 900814489246040108) (lf 6375596059) (lf 6375596059)) (node (lf 98530627489893313900199942) (lf 1103478675795738646) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500755045) (lf 8560199052099731406856) (lf 66527500755045) (lf 66527500755045)) (node (lf 3539297) (lf 8191327237512327004198) (lf 3539297) (lf 3539297)))) (node (node (node (lf 13221666949) (lf 1035922479140667403) (lf 13221666949) (lf 13221666949)) (node (lf 129204227498147) (lf 1053958868151468090) (lf 129204227498147) (lf 129204227498147)) (node (lf 16040714439) (lf 137999850012710) (lf 16040714439) (lf 16040714439)) (node (lf 2056403) (lf 747687708029403156) (lf 2056403) (lf 2056403))) (node (node (lf 5435957261) (lf 119856096297046) (lf 5435957261) (lf 5435957261)) (node (lf 483379) (lf 1117009263874195540) (lf 483379) (lf 483379)) (node (lf 1794139) (lf 134704670638160) (lf 1794139) (lf 1794139)) (node (lf 3260681) (lf 7969714100451206758426) (lf 3260681) (lf 3260681))) (node (node (lf 1777801) (lf 900805693153017884) (lf 1777801) (lf 1777801)) (node (lf 869299194305052832) (lf 1130488178260787212) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 15369789635) (lf 765702105733611528) (lf 15369789635) (lf 15369789635)) (node (lf 3473719) (lf 972870989006962730) (lf 3473719) (lf 3473719))) (node (node (lf 4362346525) (lf 9150566939844758159404) (lf 4362346525) (lf 4362346525)) (node (lf 57729796874311) (lf 134701181517850) (lf 57729796874311) (lf 57729796874311)) (node (lf 136904835899593) (lf 7969660049559096819724) (lf 136904835899593) (lf 136904835899593)) (node (lf 3342701) (lf 7453376415266868084784) (lf 3342701) (lf 3342701)))) (node (node (node (lf 900799099506311300) (lf 105557411708939) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 97318390292645) (lf 900825484362317888) (lf 97318390292645) (lf 97318390292645)) (node (lf 981901281160872082) (lf 1103512761998884906) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 974903) (lf 7453376399873705295892) (lf 974903) (lf 974903))) (node (node (lf 1812127763) (lf 1035953265466703883) (lf 1812127763) (lf 1812127763)) (node (lf 1396180759362289686) (lf 1053968763756265558) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 9224371956382669815962) (lf 5534653800828964536328) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3227925) (lf 7305793443383040573466) (lf 3227925) (lf 3227925))) (node (node (lf 18143888236565) (lf 8412697168098940895260) (lf 18143888236565) (lf 18143888236565)) (node (lf 14161633475) (lf 1103500665357533196) (lf 14161633475) (lf 14161633475)) (node (lf 1603340847951945796) (lf 855777396815904776) (lf 1603340847951945796) (lf 1603340847951945796)) (node (lf 3211591) (lf 972888581193007178) (lf 3211591) (lf 3211591))) (node (node (lf 11476967587) (lf 864791189785149494) (lf 11476967587) (lf 11476967587)) (node (lf 128106595147973) (lf 134701181567008) (lf 128106595147973) (lf 128106595147973)) (node (lf 131407411765419) (lf 7969714092754625363980) (lf 131407411765419) (lf 131407411765419)) (node (lf 3506553) (lf 909835989131280454) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1335429) (lf 136348502523915) (lf 999906875724660804) (lf 1335429)) (node (lf 6912663591) (lf 1053942375477067830) (lf 6912663591) (lf 6912663591)) (node (lf 14698504387) (lf 134701584252970) (lf 14698504387) (lf 14698504387)) (node (lf 16040911055) (lf 7453367388276404027404) (lf 16040911055) (lf 16040911055))) (node (node (lf 11610988677) (lf 136348770959418) (lf 11610988677) (lf 11610988677)) (node (lf 7449468971) (lf 9150566950839874437184) (lf 7449468971) (lf 7449468971)) (node (lf 9003002018649834291348) (lf 138002266832970) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 25502253148) (lf 909817294749253654) (lf 25502253148) (lf 25502253148))) (node (node (lf 14295408773) (lf 8633850931400998748188) (lf 14295408773) (lf 14295408773)) (node (lf 172627285393450) (lf 137999716253704) (lf 172627285393450) (lf 172627285393450)) (node (lf 778319) (lf 8191020976244990836744) (lf 778319) (lf 778319)) (node (lf 3211559) (lf 7453250305681208459296) (lf 3211559) (lf 3211559))) (node (node (lf 121506572181645) (lf 981879282807029804) (lf 121506572181645) (lf 121506572181645)) (node (lf 14295801989) (lf 1103500665894404116) (lf 14295801989) (lf 14295801989)) (node (lf 131407277777063) (lf 7969876220142187741192) (lf 131407277777063) (lf 131407277777063)) (node (lf 3490135) (lf 7453376409769309945894) (lf 3490135) (lf 3490135)))) (node (node (node (lf 4630585349) (lf 1116978478823964700) (lf 1071967769371213898) (lf 4630585349)) (node (lf 162734700544008) (lf 1116998268757737530) (lf 162734700544008) (lf 162734700544008)) (node (lf 6376005711) (lf 134705745002600) (lf 6376005711) (lf 6376005711)) (node (lf 679987) (lf 6125012668180596998164) (lf 679987) (lf 679987))) (node (node (lf 1695883) (lf 1053952273028038728) (lf 1695883) (lf 1695883)) (node (lf 4362477585) (lf 1117002666804428872) (lf 4362477585) (lf 4362477585)) (node (lf 5973401673) (lf 134703462613062) (lf 5973401673) (lf 5973401673)) (node (lf 3252619) (lf 891795194960723990) (lf 3252619) (lf 3252619))) (node (node (lf 1237141) (lf 1035913683047759900) (lf 1237141) (lf 1237141)) (node (lf 1581121) (lf 137997836746760) (lf 1581121) (lf 1581121)) (node (lf 6241787937) (lf 7969687068957837836296) (lf 6241787937) (lf 6241787937)) (node (lf 3457325) (lf 8191264183819008819232) (lf 3457325) (lf 3457325))) (node (node (lf 12819112095) (lf 9150485875051465343020) (lf 12819112095) (lf 12819112095)) (node (lf 127007083520195) (lf 1103490770423824406) (lf 127007083520195) (lf 127007083520195)) (node (lf 7047274569) (lf 1044909887320621064) (lf 7047274569) (lf 7047274569)) (node (lf 3457381) (lf 7453277332776530870314) (lf 3457381) (lf 3457381)))) (node (node (node (lf 73735) (lf 100059450884107) (lf 73735) (lf 73735)) (node (lf 1053937981860438154) (lf 126450683002938) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 5436416017) (lf 1130531060959739942) (lf 5436416017) (lf 5436416017)) (node (lf 1728691) (lf 7305658332095684329492) (lf 1728691) (lf 1728691))) (node (node (lf 3288604689) (lf 126453166162006) (lf 3288604689) (lf 3288604689)) (node (lf 3959840803) (lf 8486529211176512684116) (lf 3959840803) (lf 3959840803)) (node (lf 50033349713947) (lf 138004279394384) (lf 50033349713947) (lf 50033349713947)) (node (lf 3244301) (lf 972867689800990746) (lf 3244301) (lf 3244301))) (node (node (lf 85231410240267290920763402) (lf 8633977032190565351452) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 5570601027) (lf 137999716286476) (lf 5570601027) (lf 5570601027)) (node (lf 15504007331) (lf 90169080938504) (lf 15504007331) (lf 15504007331)) (node (lf 3440955) (lf 96768029753392) (lf 3440955) (lf 3440955))) (node (node (lf 106113677910173) (lf 9150620983040286703660) (lf 106113677910173) (lf 106113677910173)) (node (lf 57729259986953) (lf 1130500273828397082) (lf 57729259986953) (lf 57729259986953)) (node (lf 61030211084387) (lf 6125012663782550487052) (lf 61030211084387) (lf 61030211084387)) (node (lf 3482023) (lf 909823887121399856) (lf 3482023) (lf 3482023)))) (node (node (node (lf 352267) (lf 116557561364538) (lf 352267) (lf 352267)) (node (lf 95119232770189) (lf 8633977051981774651456) (lf 95119232770189) (lf 95119232770189)) (node (lf 51133264076821) (lf 1130512369932877872) (lf 51133264076821) (lf 51133264076821)) (node (lf 16712130791) (lf 8560181044298291658772) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161191059) (lf 1117018061242564708) (lf 14161191059) (lf 14161191059)) (node (lf 12282388631) (lf 9150612001129799385178) (lf 12282388631) (lf 12282388631)) (node (lf 6241869853) (lf 855760904141242376) (lf 6241869853) (lf 6241869853)) (node (lf 3277079) (lf 8191246166121964421146) (lf 3277079) (lf 3277079))) (node (node (lf 51129237069837) (lf 8634103132980131954716) (lf 51129237069837) (lf 51129237069837)) (node (lf 55531042021443) (lf 1130531059214909452) (lf 55531042021443) (lf 55531042021443)) (node (lf 128108474179749) (lf 8191120055436793167880) (lf 128108474179749) (lf 128108474179749)) (node (lf 3195211) (lf 122056797306960) (lf 3195211) (lf 3195211))) (node (node (lf 12013854883) (lf 9150449851752004452406) (lf 12013854883) (lf 12013854883)) (node (lf 128107668906181) (lf 1130500274231050272) (lf 128107668906181) (lf 128107668906181)) (node (lf 1126030764498567338) (lf 909817294078165004) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3375485) (lf 1044943977952641094) (lf 3375485) (lf 3375485)))))))
set_option maxRecDepth 524288 in
private def p31854 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9fc1428c79192601fc14b8ceb035a07340e481c5037e33c45e88bf5183244a403080df015e445c6318233169e1afc0a9814d183205dc5d2511780d60ac40fa8301045133ae35d86c9050a324c88b8b4f228633aa8a8c1b5025544c60c6914899d733ac60c834d0669445e6758153183133ae34d8b83019644c45a7815719d614e488b51318d761b245c182b118c60a141198c9297070cf418983388d771aec05d91608d772e0c3649159229a306406982a700f6456c63c915122c203040e681c9038a33c45e88bf502f203dc030912922621afc057829d18c608a4177812b0df61aec382851902c14586364915922bf0a9c8af51518d924564153915122bf0d2c19c515197061b248ac914d183200c489f8bf502f2456c63c86a3052207d4631829d00c600d4069913100f61a6c34c80c9039a07242128cf117a2335489480f709ba45428aec7fd0e09456e364915904ee31128acc6a30d320a3c1498087055a45528abc29322ab07dc13151538ff61dd28a8c161015e1c148a7c7fd0dd100360b087050e121aec36186e90f0602bc0068412a29b06fc153914b869e0ce235fc0f700c21afa8a4c69b227b02140b746c9a27a45043648c9306960ce48a2c0b505a145060df834d06711b2689a8c790d9231141338b8300a2020c89e8c1922822d3c8a281750146450c892514580be037c898829700fe45140e681c9038a33c45e88bf52252451e07b80af0d7f1ba437586bb0d7e1c1437e81610a2a04b28a2c33d22870c041198c62a283014404186a30d42039410680a3006205340d2913f838a444a89ec0b7017a44d463c86c9054e324c62282671706014405182b118c6031c028820d0062444c89e8233029a2d3a89ec6a30d4206940a98233169d44ee37c87fb0da11bd63fe86f4a2730c0419e46c98d92083c6225137901e1f8289ac6992267021c89950938112424a3e7c8030f9d1c9639280af0d8a1bba897c69b225d44ce156825e841f083c00f8214a26306b434d81af03622fd45e89127810a44ba88bc53119e11b263649127222d44be0808172a25b1fec373512b809e028a894c69b0d3211242228ccb9996429c66a51278182030c19e51178d92449489482b1054e318c6498233169e449c88b8076a2531b2419a833d039a06fc8948b4f0696324c1198c6319e63112894cc1919e2055c29c8ceaa24b02d405b833c99e707d411446c9862e18ac2ea862b22521a644f08cf3137e055c5a785c713be154433991250f921b2440986aea24b16d48928594a25316d467984b72239449e32a8645009601342c2512587b2338288ec66b0d5e443e82f868899e719343228ceb221e445c88e869719e626fc1f68ce0a23b443c34c85d3223a2782891c06d06d20f12890c021223f00d4106511d8b6a443c88b8ceb137e171c4ef86730aa21abc40986c90f9216541ea8ce0a22f175488b511b8ce6446635786cf901a1b3c3ffc7ff0d3d445e32a8645222b0e4c2c0510f8606443a889c69b222302140b9510f860233ac32a864d17a2443c67985ab0d36444425284a719e2332c0e684550a6144462de89cea21f16d4831c66b20c50cde2da862a866b0cdc0638334a21b1a6415a86272217032419c47598cce0e4428684968d9b1b343ac510986421d6c36791078e8a0b9a86bd0d70eb507fe0ff82010cc11b2e36587f6a20b0dec21b51038cd61ac2865d0cb0eb544063f790ff90061d1a87ec7f10d921db41a046b78d6e1e2423050fb8cf20ec425850f9839a439c19c50f78f661b2c3b78342a193198c86450f5a12e00da879c6cf0ed143c63c98484a1df19dc35850ed86860bdc875c7690ea3203c3a850e98a1e1aaa873c0cb0a5d439626990c4a1c7176431550e18a161aaa86fc79110061eba86ec1d70685436e08e81a48e931d241a186c90ed9436640690d7901e1d1286ac2e921331a7c84c8748a1a7142435550d185aa433e10f82f48fcb1f9432047938fe61e4a3c7c78f0f43203c3d050cd8f42432e40787eca193173434b50c781de0b42862c6630bb21a5a861c6c90eaa0bda860c4b10f1e1e664078798a17f1fcc3a450bd859e0b1c06650758caa191c83a50bb86521aaa85cc50d073a10ba85bc509084610ba85ac54321671fc43f987b0a16319942c050af8cee0bd2856c4bb2157119424150a983ee09f412d50a78112113c1b88424a14b42946dd83d71b5542968508dbf07b636a2851c455039614a2850c3ed07aa36ba1e0c06d078100060048005000210f41ea84a7076e04b484fc77b213b1f6437f459b8786166c2d08660a1371a7c3de90998fe6201284bc1f903f6198284ac06d089e0f02849c4510849424603686970cfe0f22847c62b0c660aa4846c4590199422e07f8476a11307042945087816603040f55085818e07aa841c06701da01da840c067080201da83fc7750ff61e22295cb3b09ba2d1a293c52b0192149a83ec69f06822004401876aa0f7144483cc32b0d5541de32b864920eb0ca4839c5110d5541c6270869f0f4241be40787fea0db0abc12f506b83fa096a834c68b0ae2419e3f787bb90061eea832c4fb09c5418e34590618d5e417e3f6905d901e203282dc5c509961a3a82cc6710d1911c62378471006d415e16e831ea0ab07f41558230a0a713ec28a846b09c1414626084cb14ed413e26084cb1405413654b84bf1501) (ReplayFast.packedGroup 6 0x8aa0b7c149171e4424905920d068a44bc32c864d23ba05bc18891df170505be9068b8f2212052490583450d46021434d816f0d42444c07d81ab04fe03c418991fd23c21fbc40187470e521fd43ef872b05de017c10b8301047a036c15c8c0123c21fb4407880d23a6319c8319103036204ac03f844d22b51ca634c91c914790d1689780850d461964326869903a206ec8899131004a4744188821723ea0a3c15b80ef06aa0a94066822b175e16d42e6823d0e5a1ca43b987f30ff21db48f0834515512ebe30f862a971f48340a48085171e06ec88991310062480a5c7c149225e2ebc906808522120bbc02f806f0d46196432691fd17f219ac06c81b1241e0c4410b91f505220a2c8e082b702b22e3c25b803d01e61a3409587f50df21f7c3fd872b0da208f42e28070a41f1a8c0e28b83055a0a9c145520d829244249068c29060207145c18c1d054e08cc612520d82924424903820d241744bc32c864d006207d489f8310a4130aec1a35207810a1a8c350869b003a0154028817102e606ec0d552038d461a6414982910546098a8fed109062e1a648d68a72a3eb1a648fa51fb90221d76401875c97df017c06c81b103b604ac3a1871a970f1f6439a414f838a0ac419c4149a3f62e1c0a78149162d053e884920723fa2f7a0a4c14f0292480c5f75207a40e0c4c8845207a40e47ec0a88b86a40f2f845f7914d054e2f5419c81cd0a722fc2902c7370f561b8a901cbed0a822f52900cbd923ff03a414282d0a3f744248fd8153162e2f84180914d23e547ee8fd8bdf0d461a8408481a522120c4c8ff8b53230a2f628ffc69912a225043adc2d70eb547ee35186a10212069434c91fb235a25028fdcbd50d42042488483130c8a1a6432b91ff0932075c8fd51ffa212055c58b91fd84662f6c1808be0a3f7043c5455185810603a41429184a3f345345ef51f7a3aa1db28fac1fd0556098a8f9cbdb04662f7a8f8c69b0a4d47be1528228a3db1a2c8f5c69f0fde200c40051e98e96470e3ef872a985b02bc61680708d971b2c3ca4cf3854a33ca884d10923861a6c34c8a670a32149c65351c3a212470c0e291e7867a479615391dea3871a6c34c91c314cd478e1a58334a213442416b83210eca1dcc40c86992396287a8f0c66b0d15477e15a862ea3bb021434d817302de1a8c3508031003a03ec10682850355476e40887a390061e8a884c2dd221147663a18732a3af182c31651d58fe61fc2377c6ef015d474e5f0912f177547468a69158a387149c8e151cf8f3e1ed440b479190061e428e6c2d705d143ce1318c668eb70c841a090f30eb5472e33a851b0d61472616b82e6a38b021434c91c4a38f071419e51c584c2097c01880c72225470e28c8bf0a25f070c89751c1810a1a6c8e04b97810a1a6c01d803d16da2e5c8e0c0fb032605c28dfc2dd064146f6407880d220546e65ee85eb17d114ae2958b16a36f0adc31951b5852e0a6462351b388b214b28ccc449088a4662895c1c906060cf25c5c0e522f52d5e07d913e842b0adc8d9862f056a450435186a10d3246d45c180c9038a189c5ab81a50236053415b862f17160ad434c8b830192189c8958c1d18be171c10a512b856a1a645c180c90c4e0304180859f045207d46204b8b84722c8c58f81f504192d5e3058b571226248416b866b0d5e2dfe86c82e696af032405a80bb16ae05345c58b7f225605e45fd8b1b0b3e08e460b512b97b62c5c2cf823917e52dfe5b18b0d0b3e08e45bf4b8b816a02ec8954b578d421a6c34c8b53014600840298425085d2d4e5c591b716a605dc5ab51b7830205e45c34b8b97162f540be8b5aa3671a8c35091af0c160ad48a091b3029a46d45c181c5034a46e4305869b236e275c4d291bb82ba46b28dcc921236f08d483151b586320c5c19a51b3a35e0ad48a08b83039a08cc8d8cb1b168e14ec59f51618d32458431351af856e18ba604cc0903622f028d6c2d7221146268c48ba7035e2eaa8d5c1ad17fa06bc0d88bdd225e2ed28d4c12b01ee03cc5c351a780c61bb439180af0c26088a8cfc24d015e453c398472f8ff61cba5afd19f16bd469619f8334a34707bc2c98222a3431fac390519f84ce30828cec71b0dab1fac36a519b82ee076a8cccc55214e3142099c061015e1b140995197901e1d6a8cac36b086d464e064833ca3231a6c34c90a71981463e06f80db16354636173918ba2021a2a8c4c1b1036a2f5265ecc550b2632f236ec7fd0db941be320869f20de1f82367c6cf0d61461e660918119b544de2b88641226e1ee28c2c05101451c7e38f91838ffa1cc28c0c45522e145fe0d78179015e023c8bec6e70ff61b6a8bdc083008e028a8bcc6a30d42011c02481a88d8f1df405786c70de145de37580aea2eb02bc1dc86eb22e71fac3bc51718d3614c28b7c03104c545b61568262a2d744c45ff51698d361a64223844b1906429c63f51678bd60d8426e8418a25f02148975165a14e331a8b1c0f70d7d458621c82c0a2b71b1405746bf8d7e02ba3a1c7eb0df91b1637e87eb0dd51afe35f86ec858302bc37782c10d8a1d0a8a3d14317e206e45d35143836a06dc5e5512d80fa01fc5ee4ceb80a20832631c7fb0df130c60309146985b44b43684ba58fb21c22364cc2d163e0f4c61846c386960c0419a46bb8d76311235fc6c30dfe04aa35dc6bb0d92)) (q (ReplayFast.packedGroup 6 0x10f48f88cda837b2ffc3649217037a1b0c5f041bd81921a6406386270b121b2489481ad037a32ac66f81c9039a0f645e78c7519dd06f60648699018e189c2c4805f07be32445ca8cb1180232840de8bbb095a0eec35b877499632ffc36186c8972b2e5465381bf1825324634d852717fe1b2464886c3194d324690981c9192131d607b8c7499230744644cbff0d92485c36181ce98f31b543c54c7580be12b4096909f077531a634c921e989b429c6694c45895a04ca5ffcbff0c5d1c1e3838ca697ff2ffc3644c178dce02ba5ffd1290c652fee9108c6697f332442ce8c7e8e8f18a465546c98d9206f40e4874724292f6665682a118952d8e8b28cd2882f17ac20b46c98d921d1c5e580c71776450490d47478d920734383c1cb17751be606380bb0d3207b40f7826317691b2637c86c9242e031c5ca870716c630045f0807d046608dc63d83550e8d2d8e06386c9172a1c1c37c9141242e2f5403e81ad00be08cc11b8bff17f22d8c8f14b95838207346004b6385de486414e8c17089a458a3a3c1ad016a031c02f8b6318f630a465582d10e8e47fc314921104ca319c5b68cad053a0344226919e8e47200c3f186408e0f329c8a08c128df31b240638bfb2282312a364c6f9039a1b243838c5d0a76315a383c1cd01b2485c0d680c90176017c34d86990e0e1c8c5ca871b0e3a1fac3ec86bd0dfa1bb45ec8233043a08645ef8c8d00fa03dc0578017088a0d648ef4bd981b206b402f8003000a04b4119821d191a02bc256843f088a46446414b95835a03640ed8723039a485c1198bdf191a05dc29c8b9502a23222391c70705de478a383d21704661c1c5ef834b17b11c1e0d6823301b2017c03e86450dfe1f645ec86ed0e460d2c3834c4185960d5a61ac0c9018e1a642e686268d930cfc36482ef066a1be690b81d10df12d8e06380bb0d3207b40f790f28df304948f881ce8d930cfc06c9217035a017c3648bd917b601f432286f90dfe1fec3ec86db0dda2fc40578c1d242e2f6c03e833f01b202d406382b9189246141688b6304ca00ec6344bf1a33248925ecd217019202ec350869b0d322fc41198c3517be05245ec8747046e2fcc3148bf5232a46e261ac1ad0466036402f807d0c8a1bfc3ec86ed0e461c1c02f81ad0c8a1bfc3ec86f90ff61b6c5f88c3501b202d4063805f046e0b441328c79189a0a84622862918ea1d1c6204c7980fa031c05d869903da001c1318b6718d305e40464c4d80fa06b439180c9018e1a6411185890c4e469c622cc790e8e311261ac05f035a191437f87d90e6a1c8c376807d01b2032405a80c70d3207bc14e80af04461624168862704ca0934906860f039a32b25f8c0d9035a02d4063805f17e201f432286ff0fb21bb43918735046608dc38391c105a247fc1328c21188207bc14e8629049a02bc111860f18891c1e0d680c9018e1a6461281ef053a02bc11191690b12189c64946c9867e074490b86a30d42069c6268bf100fa1a8c35081d1242e069c02f81ad17e2191411986fd0fd61c1c07b81750d92058426e8c35191a073463d4c35818e47fc61e81cd18512fc690b80c7046631a2364d217035a017c34d86990d921f6437f864502622fa4853852717ce12b45f846c983a2036436b8c350d9131a69008bde986b1bb435186a103a2485c0d380d9035a031c05d805f0d361a6401f8c35214e10a40508cb1196a097c21e8c69053a02ba61ac0c7186a08cc88f46c98d461a8490b81a7034a031c02f806f00e208cc3648c35223f47fc64146c9809e032405d869b0d32429c21284290d92028488f4c4d8d461a840e89217034e05d406c81ad00be1a6c34c8bdb00fa03dc32286f90dfa1fec3f586d10e0e05849138c55214e10a46288c57189a0f6401f8070a44f1374912cc5d039a312a911c07f17fa14ec6365221852e31ea678c0c9018e1a642218447198e33c490fc5a70c4d466634d8699233148762c4822aa4372eac29d8bc4a253032406386990b3e189a60cc44d2251305e60c8c1697f32ff43a38bf8a433036406e8c0c983318a460c52178376071c0e292159802329c909c53b194148463a38c670192031c05d86a10d361a648ff8629195a17ac64f9195a32a1092907c26505a1483614e81ef00fe1a643768723015e088c2c4860f0c4e44a4678520b8e861c1a903c35b087a453e00b80af229e1ae28aac7ab0e6d309634c8c2518ca021c8aa52038606478a8fec2a90c4d1d1e0fb8746a3bf109464151dd841e084c8e8c1f7051d1df63b3877ca383020c34c827b04bd45f68be80aea353014413f8cf383ee083262fc6e9015d2ebe154862a82e31a6c8d4812b010a03c40b84b8f810e47d2406d1f7068d1fc607482d08e8f1a64043827704c11cb6165828e8e57017c068808d00e21ca636a86de8c8b03dc095458189f611ac28a84e2868b01ac679416f838a0a9c19c41498cb219348848149225e48345c7920b068a1cac3968581062207148ee816f046e31222c0d109029248345c7920b068a47f403783130e561cb490382130c8a19542c0866b225e021434c821700d608f42e287290d1a12dc0ac80fb006e0e248d68a4a8e531fbc3f888030fe61d1c3b683410e5108f68f0823d23861fd2396c2390466317c1808caa8e5705245c792072212482c109912f0cb219342da816f0182031c0e283110b8e) (ReplayFast.packedGroup 6 0x31523bfc07d00be02bc37587eb0ef21ba43fe877f0c8a0d8467884190b1245841248c4c9773032c02f8c8306c20edc256912b177130760658c19017e002403e869918f6098c0fb8cbd184a0a6460e4c25819600246124cbd8d32032c05f81bd06720cfc63d825f04ca114c02f80af0dd61fac3bc8cbd22c216241198cf118a932f60658c2498f731941198c46983300246258707846631ea361d2210d6d00260de8009054a1b0c21c8cbd23be1c1c60c91c0a3bf32f421c844923831a6c2968cda9777115c66046c380121b0c5dd517188b2336a5ddcca122e22eea600cc6919352eee5dd81bd0d3630042968ca698032eec00482a500d606f4350853b180203bc06691b9810602242194bbb80121b0c5dd51718d860022577c51b15dd313634d91b8985312b40964bbb977630a466a8455193530a65dd8009171e30a466f864500fa017c34d8699015e1ba43fe877f18992eee00481bd238206d48b88bbaa38300245c78c2919be191403e805f015e470437487fd0efe329c2288c9f06c2104a8e0c3d918520024322807d037a017c05786eb0fd61de465691710d361a645dd84ad15de18341dd517180d60c1c8f78031027933560db8ca698530024152806b0c3e08ac0fa8c28997b10e421e917116c500268798009194132ae3bb8b6d8ffa1dfa3a3c08705460332004d1f10c8a01f402f869b0d321d1c0048b63194e312c64d81b700da429c64f8b6d17b202bc37487fd0e0a1dfc66a841296db06f4154862916da32ac63383f1053a32f25b1c69b0d3210fc21d8b62a373146c52d4cbd80be1ada5b6c699010e097c20bc2cd019900263a3864500fa017c34d8699017e032c21c8ca7193606dc8538457193e2f6465680af0dce1ba43fd87fd0db61dfc209800916da105c6334b6d8d32323412f8cbd16d9335634c869b214e191403e86a1002a05840ba8c29230a10ca65ec26501211d1e03e805f074e10f41ec8747225a2f6465381b7015e1bac3f587790a360e9c1db83bb06b20d848c88cbd19a91d1e1ec843d00fa017c6538c4b036e1d1c6568bd90b2602bc37587eb0ef2146c1dd4747887a191403e8453193e0d848dc8cf10b1e1d1a8dcc7770ffa1dfc20946c5815e1b140964bf98d320ad431386330b6a16745fc8c51846631428ccc0af0dce1bac3fd87eb0da21de40388009076d4656186833ca3231a6c34c9181811210928b4c29b054231228b3c08b0865459603582a5019944b632a864d0d3244b28b1c2b322c544a622881bd2252315c1198c8698d30acc63451298caa193434c82a90c4e46048944bff80be2ffa8b1c6270b3e18ca896c2a90c4e44a631485ae8c8b47c4322511f8d3606f48d94c8d85464702322c6450a32329c6468c5d0d8618ba646c51921e608cc64650f3837a457a83fc2510026057a677c3d908c1301e6038424995b1aec6564ce180760242663c143062132ee152862e987b08cc1a58c828c8b1a6c34c85190c8a02248538453084a331c1ac836b19760f4c61e8cda99131b543994c3d991210f406e86990c4e1624230907f213d191628c8c890a32336c0de8ce1187a31cc3229143035e329c609833d229a0c34669cc8d04663172322c6990c4e162428c8cd3037a329c19e864519e2331c634859d18ba08dc6774cf18876017c1b08cf0a13f017c678c3d9077130f634c8519010e30f2670c51919b602fc22b8cc7194e33846398cf12256450a678c1bd06720f6428c8cd301ba01f402f8cf1052e0d2c6464cf188761ada322c2ef19a610ec06e807d00be1de43bd87eb0fb21bac37f80af053a317418686451781338634c8c3d84c607dc61e46b7815e1adc3734b6981b603445b44ccb8c66320c2cf8c9784663152648c6a10865322615a8ca6980f00a40664775810e1a641578263006a1a6c22984248e0f31a466046c981ba32820dec1bd01ba1b240df8ca08d9348640dec6c9242e0324063869b0d3206f43838be7214e31a46484707837a485c3648b8f225a06b406480c700be1c1c3ba81bf0382322460380af0dd21ff43bf8c9b18d2325a5ffc00900e11dd68f886c90eea031c06481bd19121b0c5ff47758eea1b245ff81bd180e1c1c90b8b8f225a06b402f80af0d861ba43fe877f225a325e34d8699189b319c6568c9b214e105c64f46f18de202ba383c1bd189a06fc0e0870697832f2c26e8bc0991331d414f8c9b18d232b263acb8f18cd31368f88c89037a07243834c078192031c34d8699180e30646638cf11899301e6348cc7087e33025f1c69b0d32332a3bac1bd0d9203240638c69198e301c29d8cc08e0f1a6c34c8c9b194e429c26e8c9e837b485c3648b8f225a06b402f81bd0eea1c1c5fa8bdd17c60a7c0574707a3e2325c38381bd0d922e3c34d869903a206fc5ca8c67195a31d45dd84ad193e17ac26e8aee99bf319c14f8cac992f3224383c775037a485c3648b8f225a06b402f812503921c1c6338cad053e02bc37487fd0efe31d48b38c9e98eb485c3648b8f225a1dd40d6805f037a32b4633829f015e032406380c101761a6c34c842518ea0dac64b4be38eea06f436492170192031c06080bb0d361a64648842518ea0dac5f14cb580be04b2658c5c7042532463648b8f242e05248dc8bf498eb1bac3f5877906b200d402f83d3243a0ee25e7c2ef04511dd60de844b087a33820dec1bd0892))) (q (q (ReplayFast.packedGroup 6 0x5bc5dd800d23c505ce28d89cc82e31d9c3c3400d8c222eec153834b067202d406080bb24061a8432c86550cae0034648804723fe01dc0a68207020e00dc1c2842e801b0bbc0068bbb054e0d2c19c81cd016a453490191890dd602040048b23168e2c9c222829d03de0b44132824d179e1cc2006c611001905263fd8702801b2eec153834b0672073405d914d240646240a4800d02e20a741258bdb02e631720b8cbbb054e0d2c19c80c90d42311c15086bb225a0fe4219400d97760a9c1a58339229a480c8c480bb02920d940e680c901020d9c2f586bb225a0fe45ad817117aa2e540a680f7088a13745a9800c87f32eec153834b07f20ce20b8c0c923121bac35186a1034e2dd40a681710dfe1f64376920d17e202ba1b3cbfd18e6055c29c8c70829300245918b27053a17ac0a48b4e86cb2eec153834b0672073406480b5229a480c8c486eb056e020434d869917662e9c5d586f917962f0422282d104ca18445da8bc5053a2a741268a670e661cdc18e83410fd61eac3b587210f0a200c11184190fc619cc1b283670c812f160408699176a2f4414e8627178a1624070872504452fb6079812a8dd701840318bb28293020403180090d320aa459f8149087602bc37587eb0e422fb411181ed03de098c5934bed8552002434c85890c4e18a422b8b4b0b1e2cda5ddcb2f17752f860fa821297bf04dc0834bcf8ffa1ba40a480ae977747c490a4b5b96ea303406b8b5a96eb03840698b7497730f5c8ba4b97810e41b2597c00902a62cba5b4c2af0c4d2d7e033804b00ed2c6e04386a30d32455c12f47898b9e01da3bfc6ed015d1de60a283108e0f081c01b43f9808e02d406086a107f11b9e069917e8d9300248d8464587fa01da308cc8d192110968be809087f310bc1fc8076837b0024597417389ba31320a4c0091636038459f40098c8a1dfc32281bd0d361a6400480890e0e05cc01984250196114419c833d22820cfc17786e6801319140de869b0d321c1c0428173006245b434d8707010a06f40b9801d006244bc3648645001205243bc86bb172e18448989159042a08345af46118c2200240a491ab0bd630223bcc645037a1a6c15a8339067a450419f82ef23661b9e34d8085037a05cc078914902ea44bc30886e717de06e460946e7975606cc5e54611837a19145dd87790c2202240de869b0d321b24383817300661094065843908a62ee437346118c8a18443bfc1bd0ef30ac489c46118c8a18443bc8b6902df0d2c0b7477981b60364322800923f22f52308c645037a1a6c34c8611052a0ce419e833f05de1de4042912f229205cc8a08175006203c41a582630efe30623bcc645037a0a5419c800917b60a641a58bde8c231de4322800902921e2430886ba8f131de421c86450d921a6415a862717f2110c66547798012052436486450e0e1b9c15682b5172e1aec63d85eb192d1b9e34d8085037a05cc0788031229205d4897864500be1a6419c833d2282098c19f82ef183201fc05786e70dd61fec3f587170dfa076c0958baa8e0f1b2400491f28d9343cc322c009037a017c34d86990d922f848e98085225e05cc5b48031006603c43838c9f214e109464d80cb0872114c228864504c6337c653807f03721e2405747078012474c5f0869b010a06f40b980f1004a00c43648b69029202043838c4b171e319c5fd85eb195a0acc5f68bcf0372329c22c8778979f017c5e780ae97db10e42218c00979f017c37587eb0dfa2f3c09547078d921c1a3c4c05f0dce1bac3fd87eb0f121bf46778bc51852336a5e8cbed17a12e5e6418c650bd6324a5b4c1bd01b2036c8b58b688d9300240a481bd00be1a6c34c86c917c2474c656808502e62e5c0198c1d00fe0a7c2f58c9f214e109464d843908a22eec6508ca707b206e46164c1d8c8a0a8c6334c19976a2fbc5fe4bed8bd62ed25f1c69b17b3146c57646c9801206f435186a10d360aa45dd8be1194202148a48173004a03ec5b1800923a62f845cb805f0872114c22c8457193e329c64d83610d912d8e5b180cc977700240de80d901a203746068b7522622fb25b1c0e901de06aa364c3d9095a01c41db86c7a2a61b42322c009037a1a6c34c8be118ce02148b78172861b017c04086c719e1002600480db01ba321c87986c900132f641868645037a1a6c34c80091982429c6678445230d0026004830d08721de432284430892333c8948cda861b0024186862e8d87429c2d9430d96c61b0c3228009037a0ad419e8be3052e3064177807d18ae0c343bc8bc5177645c407b81b51889306611986c297c71b0c3228c6d010e47d41198c5697b300243174b638c8a3282361c6450012321a322c645087a110421d8b63223e2f8a322c0090c5e19140de86c3056a0cf4180800917b22fe422b8c5097b331fc22b8c6917f11b0e322800918321de422b8c9a8c8b002431786c307b20024322869b0d32182c5ec82b50c4e18cc2e785cd0b6a418c5614bd980121b0c60c87798d32458a361c0090c5e1de406581bd08b21b0c66a919522851b0e3bc80cb037a44e41ec800900fa017c3618c750ef300243bc862e97732f648b486ba8ef3002422c8779036e334a3bcc4590012334c0048c1d04861de43bfd1b5053a31223bccc1d037a032c60c8339067e114c1ec800900fa017c05786eb0fd61de45dc877f187a) (ReplayFast.packedGroup 6 0x8e47d78f4901be3154629829700a2001c13282bb048e39843ee820f00620fe40ce819f0d55091e02f81af00fe05dc07a803d0c22076c123871b0e2e1ad436a86f706b201c408983cb06fa11e47cc836f8afe0e92003c0070c8107ce0a88faa800f3d24003805f035e01fc07a836f1f56051c34a8ea70b361b5c63181490e5e1dcc59f87e90dd60584126867d075e148c235831d03e612c43cf87d68daf166c1e5803d01ea1bcc089847909a9166e01e81af00e21b4436b8c630e3a2e540ed833f06350dbe07a80510b361cbc12681ed06de00f407a80710da61bd410981130afe12047cc459b807a1b443798071098a044a003c05100be06bc62a8c5300fe05d40bb8e61027e3a9c07b81511f56093c3688bab000e00fc1268f990e66460c2bf874318be084c3f48439006200d40fc84a702463e7c24783f70b352eae1b78070849f318c1278b3e8ddb0234003824c8dc303dc0d786df0dc21d0c38e812b03b60bbc19f833280170a5c06f8e0904ce05e40d7807f1cc21bb407a8041011a1b7c36d86f702921cbc0898161049a119c27e91c900161d143b987a10a2e1382320ce6102a22eaa250c57f041d093e07b8c630e5e1fa4127824d0cfa128418e81f305ea1b343204bc186d20e925dac08d240a09325d9c15717573eac2a08fa896b72d6c704826701aa054c6b5803b0286052c0aa8ea71cc23eac0da80f702fa023439586df0dee1d0c5d3c113097604b25cac2ef06062cfc7534b878d3e2dd63b8834286df0fbc7d4436d86de0db43304b5b86ca31546298b53901e0d3407381bf03d52d3e17a88098ea21d121b2cfcd06ca3f021b3c8010f66150a1b2cef31f1e08cc1b281451b1d0d967c7836705de07bc14c836510121ccc3a18b3f1d692d2e3698b478dba023a5a1c1531b1d202612682671c2d0d967e68f8f10120d92407c5111017066435548099f9a05147c7829902a6011c072806306ce0bbc75a8fc11de63c940da80f700fe037c11a8077200a0ff409590011fee427421e877e8c2306bc30840af837202ba403c1b71861109603d8424900b0a848d3459b80da166a186c4430619200e03291a28e5701ec39547fd8cc642423fdc5b521491fce828904c8fd706c45f6478980ce1e22322c06d0c891fa60d88cb48fcb10f484f47df80f63382295c0090a551f7602a820c8fb70fbc850407180be01c20afc07d02bd024603d8090812b01ec04a424d80fe09320b0c07d02c10ee603283b8811b01ec0464415810210521dbc065076d0ef603283bc877701941dd422380c6088a096c061025904be030812e82630184098412b80c204aa209c0810825023e03d808e812701ec049425180fe0942127c07f049d1f563f987e48f931fcc3e4479d8fe61e723aac7f30ea91ef63f987bc8f6b200c3f4473b90061cea387c8030e1d1af63f586bc8def1fac37b47738ff6305a35ac7fb0d691dc63b987708ecb1dcc3b2474f8ee61d3a3a0c7730e811c563b987148f671ed43d947a78f6a1e9a3cfc7b50f3d1e563da87948e271ed438947d38fbe1f4a3e5c7df0f951efe3ef87be8f9b203c3ea47c5901e1f323b3c80f0f8918263b386088fb31d9c3ee478d8ece1e323d5c7ab0fb51c763ec871c8d831ff436046b98ffa1ae234fc80b0d3d2006404869e8fd3200434f47e7900e1a7a3f0c8050d3d19063f486408faf1f9c32047d58fc21902304c7d70c111b063ea8608802f1b0400b46bd8d7a005a35cc6b9002d1ad635a8016967f03dc03091508dd706bc3754b3b80d647ba59bc08721512cce02c90808b0719942c1422980d608a22fec6990bf908c60358230845b01ac116422b80d608aa117c06b045d098e043826284b7021c12d425d810e097212fc08704bd2cae043906a84c3021c13046978cc61a5a24cc667093113c634d84f08c031a6430044f38d3613ca27ac69b09e913be34d84ee878701b41e1413d80d204f2051c0830145161e33285868b0b19942c2449f8cce127a24dc6670935125e3338496893b199c24e45ff8d3217fa2fdc6990bf501de033807682db02140b6416b810a05aa27bc69b09ed0f1603683c4878f01b41e3400d88220032593c67f21912c8e1b89094963f012c8414b1780d64152588c009169d2c360048b46939b00245a147e380122cfa3c3c00916751e160048b368e7f0024599473780122caa398c009164d1c860048b228e33002458f470980122c42382c00916191c0e0048b168dff00245a5436786ce3e3c7e6814506c91bf6132820c8df334640be8d048ddb01fc7048e6104ce03d40be824f02de057a375c07d01ea05dc0af46e98ac200da35dc7df0e7d18460bb861103b5068e193828a8343068c35481a08cb319640bc81771ba519666fa817d1ca1184603f871d0e321f643fe87350e0a41fa1b3c3671f1e3f347798fc11d6a0a6403e81ef02a63c9406f86111c2e099c0bc824d0e6e1eac371808d008205347374611808e0394779815303de03dc0da807d0532018c0338611049a1ccc3f586fd046a01dc802815707fa04b480184a71fed184602380e5193a09948bd8f650a222d7c0a681a506520c6c106820f0ab2175c88a4419829a39121fcd0b902450f260a58e6e815f1ccc39887eb0ffa1bf437480af02590e1603683c8815f148c05743679f1e3f341b2c2331b1d092e0e0852e82df2e1c384400d9776)) (q (ReplayFast.packedGroup 6 0xd2c153803b182e0d2c0d78c0d054e034401d805f00fa30647d882d104ca001c04680130db605243b98161089a112c26b8fad1f3e073485186e11d4d2e560008bb50b4238245ca8f8e983301c43148faf07e23ea25cacee51ad6303406881bf069e03bc153803b05a2099404686df0e862e541994c178da61b74907808c981b05e40be8f1d02963982604c4410ee52fc60e683328337066c8c24bcf850e1aaa5dacee5000216840a98f1d1c12034c0bc80ed1f1e0d2c15382d104ca05340ab81451cc23eac75380410a7202347d681cd0dc1168600085a11f1d2e9e0e683a88d6b0d6c1db46118c3603322d0c34b054e47fc7a4452386560a421d4c2b521190d962aa860083f71bdc36f415f8dea044a06ac36908aa0f02000c36503f600047c58ef11f7e384c14e81ef01aa3c8c0bc80d31eba148c6c2803b000e09940af8e6b046e083c7f2857f02a23f4c7f083e90b4201c20afc29d03de05e401d80d3035e01f403180f502be0c7460486b50ee60d6421c85a100e20f2c1d48c0c8b43034c5a54523829a384c7788f2302f2034c7358f8b053a06bc0f780f502be0c7403e80631812318c0a4877302c2148c09681451d5d148e26b84390a461c747f140d59de2384c0a98d8501aa052c73540d582fa03d401d80d1028605547578fe1036a035420cc6df011d035636a86f70e862e9c0384007807603445da400183f60d9400380d50002168414c8ee91bce07bc20c80df03020104308400184660002599c2d7063d00060008d7902ae3f242a08fc6800307bc06f8299179e000460e8b3318310006031829903de08d45e780df182e0004599c26702f2024e12691550dc6024a000ce2f1bfe053471481af1ba6011470f8b33080202e40ab8e2b00022fec7114bcf97e22f3c6824c1d9a0a34ac020813f1a3130660a28dda982f03dc03e80df1a0a099c0bc851704992fc606f81790c212f3e71481570a8238aa308c2671769035600380d51daa054c2d0c2331a75035600380d51e3e054c5f840079dca001c7c441fb86ca18443c381fb1f163bc47df8d85179e3c8c2d08fde982700d41094c0d87823f5a604c71703b630061738bd1a1fe1dac1a045a181b206bc2d08eaf028e2f422d0c07d053a07bc03180f7046e3d747f280510b42300401f8fd30afe083c1098265006a09348c18c5f087210f47eb83f70781300603886d10ee61ad421c843d08820d647eb8fe717fb16741c245a199020f2c1f283d907de3f4c7eb8fe10afe1a542ed859b0b42122c84b8212979f3bc403e8fbf0286052c7578e6b036a00f45e74017a13a005a5e7c0e7053a018c0418fdf01ba08dc7ae8fe517fa01c43688773179e10f40368fd697fb3f7c1e583e507b20fbc7e98fd71fc215fc34a85db0b3a18ba0fdc61103f63e245f8c2331af12f5605b86f9816a0ce21fcc2890d5507ee5ea81ef00c618441b28bf1016e02e406780e7046608d46ae8d3b1b6235346db8051035e1be468c813f1a5603dc028829700fe2ff412682650fba083c0fd803102ea0fe25fed18318be10f42208da71b7216741c2862706ea180237cc1af02ee03d40fdc29700fe1be412682650576076c38b8773087a11046d38db90b3a07ec31346f98e661be43a182ef060604ac6954bfb86d20f025fcc2ef06352fc65ea81ef00c60a5c03f861101060d941198d3b1b6203540d780e3001615043b986ef1b661c5c8aa8151049a346415d919a96b72d6c1074bef8cc61aaa5f6c12d18c61bca5eac0071dc918463088fdf02a6055c7918bd18a823f825e7c43f179e07347f14bcf8872110406682b51fcd184630886419f8e054c0ab8f1f0a823f22308c04701ca01fc14b86111dca3c0403181ef01c601dc0a981451daa3a4c0d88641049a460c11a8bce8c83011c07282650146190476e4bcf98be3c1c21e83fd1df5184614b807f008e0394033808306ca001c06a806303de037c11a8077029a055c36b824d04ca028c288842f0c2210047bc46d7835e1b5a005c439087e10f42208db51b4e36e40e6806d00151bae37581cd20752f2e096920b02c1145e0d7873523062e9462f81610872135c28b8db50e3b073429446f98e6a1c748d281da8daf1cd48c18ba518be09460d7825102ee03d40b084d70a2e1b5c0e6903b0a82410236bc439019a0ad436b84410a82410a36bc5292075094621c8e81087e11047418e85039a002a06ac00703de0a5c1b2823304a21be46fa8d4d04ce035412691550dc6053436b46f9846607bc0a586f8978b0da41c246f9852e2f2c12691550dc61be40718bc48df3054c37c4bcb84ce054c6824bc582a636c2128c235046607bc031829700fe09446a68f0f1e8203940238077029a051459983fd1ca23a6479e8f2f1e6603d40da80e3008a481a128c15304a12d4e013820c84a308cc59c878716a505be177833282bf057c0b7825097671434355419b83360df43554bab88ae0da41e14b5b8afe10ba375d03d0b1e163481386eb207d1b5e6fa86590dae394237ccd050df21b5c68c46eb856a115c06646d780820232320c5110c232d7c1078393085d07ee10681fb0c01166e1b483f707490df602880e70512093e0cc80a2848f426c2ba41f3872641d4858400b856a0332003c36516b63c745d98d6b01be0a5c0038e090016099c0bc803b027e023475386db049e07ca003cbb31ad6) (q (ReplayFast.packedGroup 6 0xbda640c7ef189531fe1ce858498f7140c41a4c758ebe31c685f91cc98db144c2784c69897a31442424c678c0e181447b890118cb15542fd4c5d8a12108c2774c578ab200da62ac6ad18a7182c31544e58a321392628c7950fee1a32626c46721e21e92625c66b0d1931261568338988f1fbc3464c458242127261ec5590aae00da0c3c503030d30c626088dc985b131c8828482985311b4277473580fa01fc39a4417858a105a371c4fd0dc530968fb8342983b047424c4c198ec620d43898c17821e0622604c7d30fcd2fc628488ec972b05440d24b5b8aaa160a5a5c7ff05ae465c1924b47a3d61a225a1c2cb0c5d1cd6448873385ae0c9237cc4cd21891ba6040807f0dd11bb68f5868c830f01f403d81d7030d1bae8ea868c8dd3153c2f946e388ce139a363c2ad238d196604180e70199190600e820c8b43142427a451786d20fd41e044a180aa084a1e4c4a1036a0f22250ce9103723bd21e4c1b71d710dd636e87768667010403080d306661fac63186da86670604046426b8cca084a128c55b0bf5066e01f83d30772033e3638070815f070c080816a815303b4053c04d2101010e06b8043012102960b5913d020a13ba04ac6dd23061bb2049c5630dd1017e26b85288017002c21f8449204d002e81d843d2051001e1ba83730cc100060038001001635e406e8fc68017000400381531e3e03847e34001800e002c06880dd1c52001c00580dd01b2002402f8001046e066c78783331e81002e003800b1a76054c76a80e11e01002e00380cf00be00040058093014a053468280d31a9a04fc0544093819e02940498d0501a602bc6a64093854e07bc05380cf0696054c1688659012609941269155012a034c0708e28812b1b8c6fa80410129029605282a7069647fc6ae40af828602a66148d2a814b054c0238083054e07bc05480a5014e033c1a5814523fe0b440ab8265049a1ccc39c87430fb23c3c07080671d8640e405780f7025a129430b903b174e40fa057c0671d8640e407b812d094a129c3758645204d002e0038b430015024e72880d31ba5002e79280e12001001e02f8001000e002c13582a71dd20d2c11b8f551f9647fc7078fc70076024c732805504a20d647e2857f041e084c13280350e560f2c1f783a509263f22049c3c91eaa08dc7e5834b054e47fc7078fc71dd205f41ac8fc50afe024c03e8063036a2cfc10e80af04ca083a1e4d2031d5509ae0038fc084a305e40a58f1e815f00ec395808d08ba45f2049c03b168d002e00386411af1001e02f8063000201fc0f7829d001609ac15380070126379c01d82371dba3c1c1a580af1daa3c041e480710da2480c3148e931e1206c460440af9bce00ec07782d104ca0f241268c8900e1024e00382a71dba0d2c8ff4007812606b4153834b000e094460c40078696024c0d781b5015e0a9c07782d104ca050c0f7829d1bb6052c003817d1c75066e7ba8ccd033502be1a582a723fe3a7c0a18f0e81270a740f78063015e08dc049834b054e01fc1688265049a460c8aa8c5f0dc61f7c71786291c52110471841c980d2072406640af854e0d2c074829d03de01fc031823723fe0b447bc82650c5209347ba80af1ef509ae1358ef287933c041e583ef07b20f947818efb1df20da402c857f074a124421943ad86a21aaa135c00b00be000413580e901de385c792900102f20d647f881ef053a001c1328f65046e1284802435980760f945ca426b84d616840a186f884d7002c02f8237053a07bc03180010a2e3d948028e1700760d647928179000e0994135820f0afe3fc41d6871b0daa01c41f29000875b0adc0ed907d0a7e40021acc355079200ec03f80f502fa001c13282d10c52032c803900108821bbc8bb87ab0daa1af430b807106b20eb42c483cb07863fda28bcf65200a0cce8c282850a222d6a005c05f00022d2c0058d3b182e145c07682a7053a07bc03f806306960b44132824d0e66460c3a18c5f02a61cd478281cd029a3b54722833305de1faa39ac43f1e01145e0d881531da9002e0058093816a457a005c0930016480c69540afa306110462f400b81ee0a9c14e81ef00fe018c1a5800b1a0a30a46a681790a2e02ba005c34b036a0a9c14e81ef00fe018c0058c2518bd02be60e82d08017020c0058db0812702bc0a9829d03de024a36bc5552161024e04582a706960534168865904ca024a057c153240602ba128c303066502be14e81ef00c630641288ddb054e01fc1a582d104ca09343998743167e0bbc0a68659015e2fc47164251808e020c60c8067054e0a740f7807f00c60d2c0a682d100ee055c132824d0e6a460c36b8ba518be05d421c80cd039a09440578e990a723b12057c735174a03dc057816084a3020c0338250983306bc0da8e9884a3094479f46d78e721e341e5808300ce01fc36b8e991e7a06d42308c19087e073479f4c29837e0d3c153829d03de0ccc1778b3f0df630961689183183b09941264c1980ce01fc0418b8b019a099421c919e968f2d1c37d4c17828a3a4a606c4fb0fc12ed615482d096972d0c6c78f2502ae400c2a090008df306d475a45a1835e3c9202fc0011dca3e245da8d6b0b423824606805f053e3ec4068803b1696306202fc0011f1e0d2c15386f900bd2e565a5807080bf3e240008ee5176a35ac2d08e091f1e30340688b951e3a) (ReplayFast.packedGroup 6 0x225e2b888858f7e1d2a423c839108e1cb6193872c90c30b54174483986323a0c41c886111de0ca444288f90fde225c43f48f981060214287811d0351225e44b85010f6923be44b88290a0647ac442d0590982221244bc089010e1814303889706ca223a41cc83911de00b4132801b041a02f401682290162006c0438f471c5a3d4411982351aae23e47ac4e2d810e0d2c7a948f98baa01da477c83904ca00b400d8211017a02ec19e80871ea520e647783191d06398405e802d04ca022400d8087049238b41a58db710720d942ff82110c5218647b585bd0b8223e241cc8391be214347174bf197e21a7a716c8ef0d5202f405d8e2d067a0d5a716c2650106006c016834d041a2f4a477c8ef069a0d547164e99a1324722748c6650d5523be7308e9111dd3a4e3f790ff239123be477834906a238b6132801b005a083404180871ea62f4e6fd82671eb52e162a7857091df022400d8087005a021435586490c8e38b413584f50c023a4c5c28bd311dd3a4e00d802d04d6021c41c8bd38492307a5c2c083010a05745aa8b8503022f4a748c0bd01760cf45dd4e8588ce1212732c089010a141c7324e83913e21cc8d68e61107e057447a8e8309f2141c46882dd021e0ba43a6879511da23a2741c89f235a398441f815d11ea21cc16e8089010a13d4474846d11a2141408782e90e9a1e544764e618a223982740c4851cdf0ba4735c74f0f2d399623684f49cc30ca4041808503ca069a728c01b005a0832726c0bb005604f26efc083010a3b3471f81811bbd391613582909c831f4c3b04e3b8522387e00d802d0425302660485ee8e5b020c043872c9be3020c0428dcf9b9e387a17bc67105ed373e6e78e4d02fa37c2718d0c31025387e70f8ed085ef0bdc34686cd8d9a1fe2717c02b0036048a716c02b0036199c09147df8a32138a394c03b00e21ca43ef4e2b8ce20b748764e298faa204a711c8010905387e72081811bc5373e0bb81791b9d37de0be8df69c270aac0fe822a9c1344ec0954dff8c6a18ec2584df5a1fe0bb26edc6050c1a446a6e9c60504921ffc8cb831e8407080c10286609b7307d41154db781de0d5416843bb8b260eea6d9c0f70d89369e29c85411b79361633986ae9af303bc6b5c1bf019935760778d3b8382033268cc457078d3416151827703ee096a099c0f7036a018462f917702661ae48d083b3044533c68de87ec99df419c3454ce18a9e15d2067c0cf076d0bee8ed84e285e70bcc31c82fa882b17ac20a4cdf854e0b4263ccc7908c1336e06e843b0d89334e04382ad0199334615882288207040c88846c580c21b12667c0590afe084a164c2c9064e026c1474cc1819602e4115801f00ed325e0e18101027930662278c18826306c48ad813098f742fc3b64c31a0b2417c35849078a2202840d54901a0ba1ab247bc54d0ae123b623284b90909237625184848f4f11943d348cb8a9a44da45cd1cb0a8a20d63d988168f4f12e48e584850f26204a39ac0fb02d50c9646e83250e6a23da192c71300fa01ec19288350e6a062408487a7010222e427288cb195a23b247bc71300f60c9441a807d031230c448384d1021e232a46ec8172396237245cc735064a325c41a47638722127a39acc7b064b22e419288ed00fa020427d84e50f4a1e4c48088cb08ce1d8c47b8c31120e1cd42eb869711ba193c25c8cb9a1620dec24147638a22020403e832511da13ec27287a10ec52406040807d064a23b427d84e50f4222e4287890111ee1d8e3b187fe92031cd46188907072e175c24b88578cb642c23b1c6070c06215c48087630d3232e245cc32511da12dc618890700fa020427d851909ca1e943d187930f3a1ebc2a184d109a6232c45c88dd08ce42b433a83cd0961319e2368758912311b424b4325864a142c34d8cb8864b01f403d807f0656215c44882d7064a1d8435d82731862241c3028607120223dc2118ccf06ca319c59bc2af166d32e66188bef120d30661b883c297e31c540c4486b892e195c355473590d6042439a875f18e22242453c7bd0fa11d8e39a832b064e1d8c41a88a70e26061a5bcc66320f121ae5bc88b91982232c280886b183213145f88c31120e198c03d8cd311723304465850110d630642628bf119a12de645c8cc111962fc4262850110d6306465c838111ee337c61889070cc601ec5bc80a119b620d266fcc31120e198c1f185d319ce1aaa66dc10f1d0d32e645c8cc1119614044358c19098a2fc461889070cc632e43554cd58caa1aaa435c8b91982232c435885699a710a45bccb790d55334661889070cc6020466886aa90d7140403d807f10d61f9c35d8272999f174c5ad486b9862241c303860511ee24042e985550d2e42c4340837b11ba21ac856879719970b543a782e6983301f403d873506563062400c79510012fc603e808119961b8c5f84ccb97e21e943c984c509f230c4483846709060dec1c088f70ba642c432786969983143465688ed010201ec24f88dd0a4a12fc2939041085238d265ec519196b13ec2a24cad8a0e11b424c46e98c061ba2653c46d0939328634c86aa993f17548584c9b814210da64bc07d00f6305a618cc310fde1d7439a4c878a1219ac2aa842309de321c2fd4c9388da32461ce849c986319ac618868c991b146c260854499130e5c24f4c878c16144c3564c8385aa))))) (q (q (q (ReplayFast.packedGroup 6 0x40640d8848b092207ec713882502ea05dc77f842909de05b2412c06b00da3e9401e80c302261bdc38d81db04660cfc7b891ff1fb907ee0c081fa8adf3ccc1e58863104214fc47d84d50cce05541f283f107de209406280c10a52141c355846d0a0e12741ce8f1d0ade10a467c456f80da10cc27584230ade20c64188ed302fa37ca418c18102ee37922b7c83b106220dc347854f0c0615ba78eccf909d610a40d048fb87ca0fc41f783cb018a0304036802900323c7481990170a5232b47df83a48a7f052c79983e507e20fbc41083cb10c601b4014801902a240cc80b8f370a7e3f4c47d8fc11ff60e941a4811d1146075c4164fd3818a030479983ef02a23c74294882100da142466188250d5523ee0368151202e04247e9879b0fde1a3c7eb82e90e9a1d3c3ca869f215a233408e839d107623ec0eb860711560c9c42c4fd78c7e18e42584fd3821237d27e6c50d19213f2633586ac9f8f108c2fd4fc5850e0b427e0c06d1f7f15fc7b74f8b899612fc4724f3390423a56033806d1f1532ae43184d49043208479948759956104a410c3cd07b20f5443180c50182019c4108d9f1b4221d4294846d0a0e054424e487580ce0f341ec83d51b3e0f2c26a48218796218c41084d510e936ce0da8db29a1f0304012911099f3142406080250b4210cc67ac19502d521d61ea887490430f54412882110eb3cbc78e4825818a0304033869b0a5a2c32410c491079a0f6433386ab10420cac41248399eba1fba412c0c501820064013820d0a5e019c6b1482190c616d425b84930922208433386ab107220ec34787ef21fe47244124839818202cc0f5848b092612dc4318067004a0cb40b5883919f210a414485a11a860314060806702ee14a46a0483980ce34440eb88ab10ea20e434748218cce1aac06080b300ce009400c8353064e0ca4051816b104233e46888cf502f2343a67cccf919f605f46994cf9830205dc67c482190762084347839d0fde20c43dd8fa883f7023c0fd811290c73a5434a88629f631eec3cd4faf8f221ebc7d6c5010a893eae03680671aa60f5c6a5486585a218ca431c86510c63cce7978f3290c73a5434984d309a20c5c457886311660b5423282e70e8a0b5433e806d00d61d4486788b70b5e152c3e64fa98c0e15da7cfc06d1f3e3e9e1ec83e51ce53e7e03680671a2b345c1e68d149f1313ec367437586ea023a799c06d00ce372481b83f11b5937261ec83d71b913c7603680671b860f648184e959e5e3a5403580670032009c6e18fb7046e3e0c78e904a9d2b0c5c03680671f123a52600c2d518013a5674a886500da019c79983d507de3e2e7978dac9d2b3e2c74a4f998ba60e927c5c06d00ce3e247b5419b86b6066a74ac06d00ce3a547c4c5d908193a564328f7b018a0304036806b115e150474a8fa51f123c6a74ac0c5018201ac03488b3094e3aa474a8f898a52052c6564f7b80da01ac03383d507de35a27bcc06b1e953dae25c84c511653cf679e8b27097e3daa79ecb27218a3cf2432cf2f10c93b2e44282e690d30ca4464486590ca411443288691ef201b403580691ef63aa476083dd062e3b2c799c863164e3cca765c06900d63aa47bc85d9046e3b2a7bdc06d10d2129c8164f7980da01a40338dc31a62129c6d64869818603047bc8319062e0cec4344f7990ca3de47bd831510ce087c59388da9ef701a406180c11ef60c5c19d8eb89ef7228c7bc82f1862e219c11982f118013de606180c100d60c6418b8f7586763e4a7b5c8db043e219a797c0c51203030429748c98d36434a434c0671b29219634a84b709a61344349831711923d94036806b10ca219c43485010cea16c42a1860b12021eb2464c5891192087c4328f2f10cd3d9616a8b7f21dd3d7687f82e69eb343bc7aac3411e931dc440c4f478656028414949078656241a7a0ce6b23993cfe7a582371abd3cf64318f33843e22da464c06b00ce3ccc45b88c911b621a428084650cfa150c3d787b10f221e7424184b107a20f4c6b94f339e66231c43385010cf60b542a187b10eaa0bd2799cf33115e3cbe2808f2f0a853cce036806b0b7e0ec47d34f2f88ca1ebc3d890ff0f3a43ec4318f2585aa0b9a791c5530b5d3c7e00c802704253c762e982129c8b1a9c7224f0f8cb6197c1034f098a1606aa783c45707853c0e05c80b70c4d3c0607a817d02c11bbe03081b90ddd3bee1bc866084470a741114bcb836a03dc0bb8bca9df3039403b4ef5849a1ce43ec86169de33094347456f8fde1eec2b74ee9899a1d62772c63d05d53b7631b86391d011e9e28087a6966f15541b28b370bf53b5621184349d57154c7554ed189f61464270439b86560284147438987120e6c01b4ecd8c0e0aec13a4ec582120baa761c083010a07940d04e2d8112021c7164eb58112020c757c50d08653aae2e590b09d4f0b746e94e9f8a1213ca741c02d0451005e00b87ea8faf1f5c3ca84829cc31d3c8e44e2f8a2210ca716c64f0c01355e30586ae99031ed464048538c3218b2427c68d109737d43f74847872642c2421c7b50fde1a3a41cc7ef21fe4732411c3191d0620e4423872d1086214c8dc82dd0ce2208c286884a9047208c6ab84bd109d355e08788f985d223be3a787f90d19214e4218671065223e44258501098e1a343f7879103ca020c04281a70342142c0848e8510a5) (ReplayFast.packedGroup 6 0xcfc77b4f6380da019c3c28069177e41ca77ec0d9007a01b40d881db0e363fbc7ff86f71ec6044c23c836e9c4b1b84212806d1c4a3bde08480c301663b8e48382d08dc32f9424a842500da3b8c7c58efd0dc238961a58ff88dc300f4034806d1d7e036406180c101663db4168828504ca389404686e11ff13b8e01280c102d52f9621280c100da00940ba817717ca05ac77e4be5884a03040ba8025092a0f945f2816d03023f1403680670f0a3b8c5b890d29ddf14242194ee39f8a125477180c1004a05b4284806d00ce1e142148caf0d553b8e060802502da142403680670f0a0f2c2178e690d552f960bb806d00ce1e140358be510623b8c77b842d0b5a08cc7774fc5892a3e2c035806d1f423f141198b5305063f627e2c06d1ed933d6060802519e93f063a180f30fd6086435e4fbf97f20cca7d2c0c301663f127cfc06d0032009c1358c2e96a700645a94bed818602cc1d682d0892b019c0368425092a2fb46a58da91f1714ec002408f8302023a7bdc0b3003209fc0514d3980fe07bc35c4d0f8082023e069808e97db01b40338bed02aa36aa5f6c4c500ce01b403484b7021203040128f8b17da340c6878d3902da06340ac4d0f82123e2c687882d11a605744404d0f80ce01b40348bed1a0612dc084815900ce01b459a8785101d2fb6033806d00d234a40798d0f1a7206d45f68f7a9f1712dc65688c69ef701040be81129e6701040fdc0d303f53c7e8588e958cb612723eec39d1a211256033806d097e36ac0aa8d4b1b5214ec74a4425884a12543ee4e8d80da019c6a4cd491a9e0f346a54da780da019c6d38d9b1b520f8c6d74da7904a368c1e68dbe8fbb1f746d34e73879a35b2680cd07079a3402723cd81079a361a6bac2991ae938f603480671a4e37561e68d2c904b0f5c4124da780ce3e7c68d4d75853a35d2384c511093912566d383e50e12125403681511cf1369e03684250e1212540a88e729a23154c8584709892a10941e983d902a239d2212c49502a21092245c7710681109668880670e12122c6d38449079639a424a806b00d23c7c1ef8e8b1c7a398c0dc84251baa10b42d682331cd916b606180b3075a2f3c168442580ce1c241e58e69007603447998e6d0b5a0eb40358e63018602cc02e82d10c52099474682a1084916b60358e6300d238f4060805d004a1444284815502da394c2d68e469e6701ac1198e629e3f019c68d4e7b8ff21a3a688c4951b4e019c1ec848b0a7605546884da7892a122c03687dd1cf214ec0aa8e4e8fbb054424a477b8492415a365c6cb0d1d16b606c85ac8b6319bc34645ad81ee1dea24ac7dd091601b42d6814b0b62369c24a8f7b205512561e5806d00d23dac1f483ef202a3afc24a84a5118d16c60a583cb00ce16c47b583dd07aa128c1e788c7092a36722d8cf1d004e3c7c1e983d90b611f7624587dd0b5a39ec799814b1e3d3cce7c5806707aa052c7994f8b80da019c6d485371b5539ee0368e7b19f23e2c1f78fa384663f627c5c06d2056052c7bdc53b1e6d39ee03583dd07b23ecc73bc2331fd1345e3458901a2020ba23eec7dd0b5b01b42d689011cf60fbc73c490187ba0f6474345ad80da019c2d68d168fbb122c03380271cee1f740a589011b4e3c7c1ea8f338a72353a480c90107ba0f647be490180da240278ec06d00ce3bfc3fd8f1d07aa36fa798cf31202e0fcc80d4f3187d20fac8194e77879601b47988e691e6639da7b8c3d307be0f748124f33995e0f641e983dd203932be65f83e5195d3cc672f86aa9dff0f7477f4f1f80ce354429d8dba9b4f144c03680671a96369c6d54f1d80da019c3fd8dc49dff0f641ef90469da722142bb4e8f9cd232da3eec2830fb939fe67891e09cef01b40338b41166a0f3c5984e698052006433386650749397e062806b00ce00a48c8800d801a1e1a71cc4fd1d0923be47791cc9c4f3cb41ec8f309bcb0f6480e4d1f9b56405c1f2902a9a3b1fbc87f886099f301b40358fa31ef63e82480cf6f07de3db247dc8fb07de0fc481948fba0560fcc81748378fde1e44244477b82f233e22d6cd1d07aa346a245c067091616b47978d1e801f1dec8b9909d22ee003c096482587a23672410c54f0c0615c22d6c48b0b591b9e2a985828dcb20ec0eb88aa8b5b0014431806702a23e2c6dd456f80fa1b9a245c48b02a216b41ee83d30ade122c00280270b6340747be857f094116b64318f8b000a16c22b7c48b000a15bc2d6815107e616c6036902a8b5b218c7c5806d02a240ca2b7c3dd091605441ef80c51202412a245c48b0ade0f7c7978e8e8adf0314060806d0a5e39f229fc5b10c9e16b2245c00500da39e400283d31cea122c1ce8f1f1cb9122e1e583d31cea39741b7c02900320dba22ec57f1e3d0016410806d00d214fc0028e390ade3b02002c3cb10c6117c4108f330a7e23ec26a815507e2117406280c100da20947cf8e7d1cfe393c24584910a52135c41b8e27002a001407b8e4309d639dc20981710dca37940478dd09c4f01b472781b100d6397c02e8cf91ba23796035806d1cbe006401382331cb639a42bf8285042133e603d803b011e1b7c36d87430ee60874095483780da05d441b8dd102f2390c2758432906f0304012842902d61682412c3cb10c6117c4108f330a7e23ec26a847902aa0f94060806d004a00f4079856f1e72)) (q (ReplayFast.packedGroup 6 0x4cc0468045012200a421e81d5079639a40aa80f300ce02b46a68cfb010210b4002845f037212b436282990b5a351a056c425083204cc046804501223e2c014c1d5079639a40aa80670052006405983a5092202b40fd8db11a9e341c12080df044109060798067044206c41b0844301020314060806700ba0a641788241095a2db46de805f082507ee03580671ad902b600c83cb00520e9423c80f300d6019c02080ad03f63512056c06700ba02b2059c15500d6019c02e80b31ada02b66a7808f808201ec07981b101a602b404740b383aa0f2c734815500ce353c683842d016608862d68d8681670f2c0338db1088602040358d6d01e60a6417884ad10c60e7426a4091879604cc0228029018a4644734808d02aa1094079841900d6019c02e842708520ebc3708547012235b46a781b10302034c68780ad8dbe1b743a18241025a02b41d58220812310941e580451cd20234099815501ae02447c58faa812301041d680c3018202cc03380250d2a1aac16882650656024418d816b0dbe0bbc3a1833306a1151e046813302aa019c2a346e1875a030c059806700fe01ec67e86ab0db709e416843af808a10a4099808d02aa019c1d7807b0a8f341c7c58cfa875f0114099808d02aa019c1d78d4f1f56019c22e8d42875f0114214808d00ce0ebc7c58d06875f06c4046842501e61064035806700ba06040698d0f0dba3e2c1208d6d0532361a1adc66709a90d4659f8d3285e306c406f86c484fb08342c241d5818603045c18bba808b023420c806706a2011403d807d1a0233d469e83cd1a6d01161a88419011a0bc403381d51c8e0a6409981551d1a037c0d8842501e6017412083af1b3a09f41ad80451a7109f60338d7b1abe09f45a9435188320234178806703aa391c14c813302aa3a3406f81b1084a03cc02e83af1b3a0d6c02285470db60d4412081db1a7205d40c08d7b1a023dec6af46db80ce01fc03e881b1af634f418986c706ad151e06180c100ce0cfc19c8d9084831bec1208c5e875f023409981551f163a321a8c71b0e2e1d0c3b98241875e04b20eac08d0266055420c84251d1a369c34a81d51cbe019c35386a906a23e945f686e11a010756033808d0266055474685470832019c04681331b4e18a436d82f10d2a20940aa8e8d1cbe0adc1e68b3d0d560754033807b0102341c2158db083ab1094022841906b6112c15081b1011a01741208fc122ee0754288883a8db737041e68da48a8f3e2c6ce4241a3c21fd48e1824085e301ac0338e731acd023620c83df07b20f4c212813302aa01ac2a386db011a0bc47da8f9b08ba3de2178c3cb07a60f6417882330dea00242d68f5e8deb08cc1e583d307b20bc41ef80090dea3fac1428bec8deb0f2c1e983d905e2002422e85ad04663f52046c3d307b20f7c37a808d1c421174719408d87be0f641e9806b011a3ed422e8f9a811b060403d80d9007a017400c80270dee1bec36e86fd01191bde0d880d9007a03cc3f587e9043a08641d583af229d1bd61ef83d90dee1bd47c046f787b2380237ac3d91ef21a541e583d307b20bc400482331ebe1aac1a88bed0dc309947df46db87a60f641ef806d1c4e3d0c22e8f108a8f106409983df07b20f4c0aa83cb00da151c7138f4309220dbc788454788320f7c1ec8133084a03cc1e58547092210b436d849519551b6e01e86fb0dba023c719836f1c01151e20c83df07b20f4c09983cb20421a5428684d485e339a4659415f830205dc6f54133884a04cc20c83df07a600f41ee80f302120f2c06080b300d601a403380290032057c2a384ad092a1bec47281590dea0c640f588a302ea044c17884791f723e647ce45478832057c1e5813307ba0f4c747842507b20024084806900ce218c0ac81d10a8e1edc3b886db0dc21bdc35546e180d63ecc1aa8e768db7074406080b306a622ac0f5832b241221620afc425026610641ef83d9007a0f74079810900d2019c34781590fee07443d985470a921254280850302be1bea099c41900d6019c09983d5094e3c746b684cb11ca0c5c3488f3c83231db40b7d1d523c104ce212810900d2019c0ac80670db6030c0608d9302de106478e80671b761094079843d0db62f9406080b303d61b840998caf1682273402e86bf036a34fc0c886aa995f01ac0338d6f05320a846c486291b8d2f960338b41139a035c0718d091b121bdc2d646e180f601f4684818d1a7d1b6e033834d1b251af64e686aa826710f403580671ade030c06080270332063c1958d091a7e096c03d804101ae35f414e81ef026605bc6c94221808201ec07981b1011e034c36f86db0e861af43b98221025512560dc84ad0259106620c849500da1b845f28caf1fb60fbc7ec4caf97ca12541198cf897cb055420c46e1879601b4370835500da019c3c280c3018202cc37b86ab1b6e0cac0f546f7818202cc28881ea8dc339a46574419892a109403686e117ca3c8420c806d180a019c3c285ad085a3b8a20cc06d007a37cc0688e250832389403680691d2e03cc0358f1b007a0f2c37b8113046e3c3423c8f3b06de3b8e79683e51e69389603680c1004a05d40b5883097cb1254370806b00da08cc78d46e18dc21254036806b1f163e8c7d046e18dc2109408480c301662f941a58ee297cb0f2c212849517ca38941f283f11f8a1b847b180f31dfa) (ReplayFast.packedGroup 6 0x13ec281897a91f30b5447c50a98c7e3b42852c4c109962ae2851c4fb12954286286909f823a12726a6c1d71a99420e85f87bd05d6420c2ba509d8212218284ac5530b8e42c2848cb230a7d42363018605123526b630189aca04f032c813508386f6042424e508188a618c283fc3431e9243ba6bcd05919ea1fb429a8d7886db1a0c1b6507989f628424e1c4fb1385259627d850312c941be87e868aa0db182c8d7506b88d62b5a833c6070f6941562328af0a09b1aa421b45698ad241ba821c059074940fe30686730d59311e16a8723188d40f60f281a4935b18144d645a98c86191c2d4503b975e3e6281cd1812057114c31550298a361ab2813c0b905a218c280bc3b10b76130c34687f50f96165223dc5ed0fa21f4c85f87d50fce11ec174500785aa19ec3e64d2d8aa218346964c578b0e160c1d08c56a00b140c3da50018b6a18ca7f0c60b1fc12ebe5d786329fef47f431945478f661e7c3ca867508ca146c2a34cf999f21faa687c51b1a1d3fae2638fea9fe33de482c4feb8a0237da7f4c6071fcf043c1768505213137ae0eb8dea9f57043c2828faa9fcb12f450d4fe38c1618ba7f0c2b70c613f7e2e7862a9df7131c376437786ee3bea7edc5d30c550d162e38fa50a7e18c42d6834486f300d401083789fa7154430685ec9997332c34f4fc585a234f27e0cd3f0b650de61bc836b04f93efe2638fb9821e37da7dac4c112c53ece0eb8b869f5f130456a4fad8c061a7a7d5c4c71bef3b746fb4fa58aa6171c2c14db18b9a36c27d1c51b1f5e1faa400c80109113e76202804d08193e66229862696eb2dd440c4f8b8a9e180c7bdd09b0ae13de616a88389ee305744ad4f63a2021a3a7a1c6750a4a1b3a79ec8350a853cee40891ca9e6309fc21b4f2d80664602790c51b15d53116286839f18891bae33586ea9e3b0c9c5f74f1b800a2302450c00511413bfe0eb8cf4917f001445f4efd899e1d6277cc0310066098c06591809c03031c0648e009def0ab4771c1c506713b5e0ad8732985b131c616868e9dab00c48884ec987262092406c80d0d193b1e0e881a69d2f13045684e8f89722bd2746c1d10212241a73bc6770d5d39ce0ee80cc9cd304240ad81a8985b14443f787911859397e86b8b329c8f47848658b329c7b4734719d10123c1389622982af1c01388610281f70b0538061318035230105be0b7881282db0e4c7554101838604040b64df78d1a2e0e3f790ff0f222e0a6f9c8390d1d37ae3a488609b8317242a98db0989b13146268da49a2317246884db18cfe16a26d3c4c109962aaa6d2c4671da135162338ed10cd635126bdc10f1af5151e24184b1079a150a248c4910a8d1e3e233878f0dc5362682e91ca8f1f1e3c2414d7d8a3239fa6bdc1d710c231ec1a34d79a0ba43ba6b9c0e30d6d35be2e090689a9b0d1c8fb868a9a0311946804d478042084a6a2d0cd0d1534fe32186aa9a7b114c3174c6988ca31a269cd0b30d1d34de39990d7239134ce678868c9a5b0ec42ca4d238aa218342fa4d1d8a361512687d1cb106a3eb2684c3812159341e2ec86329a03043c634c66f18d133f602c8436920312f44804cfb9a3a416267cc7970e9e2182480c2d5021e240482c4cf5984a4162670c3a119bb082c2c24cbb8baa0e4c2044cb383760332657c3a1086d32ae3da8c9b8fde4782098c061026130c626284c715912fd626384b911c92fc6335906897db0e0440d4be9891239ac17648af800a22ba0c2c1d703092f9e08781d71ca92f9626284c709722afa5eec1bb03d52f6e60a8ced0a7633725c7d1fb0d5d2cae59585370a8230425c1c4850c7e0ba25b6c10f17e12d4e5958cd6967f0abc3174b2b981e14ec67148fb8cee30c2186c0dd06191bee07786fa8753020c1d448ed9ee23cc242cc5091da90eee22583ba90070a9c6bc44e589f613921acc0d706b11cae14f8802807700ec3954241838e0902412c5111935206e3018ce08fd71404476477580c21faa322c0ed0c891d0e03e86990d3602045f490a717ce01fc5ee8b8f17b61dd45fa86550c9a1d0a3fdc69b242e44f23f4c0471df11f6e1558b2a8f6f01f403f87328ee711643b6c2af01991d0e2c985b306491cd622a85168e3b07d4114471b8b72181c47b4717854a08ba067c031003a084a001d1990006004406746fd845e0acc65d424f81ce093a37dc35503d51bde32e85ae8deb44ec03846e188b21c72111c1ef04451b7602a812282bf057c6fb8ed68b5b1a0c2a985a8892312443fd4547892236fc3ed8dc489233bfc47d445d821e1e9a1d4c06701ca0ea2212c46d09e110660e3873486db19841b683af8abe00da1d5c66b221e1ab21b7c59d1e0d0d4608284ed2221090622884eb0a5908862b084210bf507ee152822a826745cc1db4091898e1304463400580d21064002809102660f741ec8ec6826701a40338d2f07aa34b2059c511035502460aa806900ce001420c80911a463e2c696409180d20f641ef80911d921174750409180d238f41e983d91d79023e286849c811b0f346de404589fa119c24140298d5a417c34640058266109420c83cb00ce05540468045012200a4002808f016612441b78f8b1a8502ce04891670009023e1eb806b00ce01747d5808f1ae5001620c8425026602340228091005205540358067000a3e2c6a240ada1fa1a3a002c419084a))) (q (q (ReplayFast.packedGroup 6 0x3f62404c3d11b551e5e835905515b90f26792880919050d160b284f0861f28042638a0c861b296457483098492397a082c0a1020a171c7d28053041a02644328035019618841e0834485ff194488d42fd8052312c749921a83ff1a0c3838660820b07fc13281050c662ebc3f842b18a36298a082c1ff04ca014c3f486650af215fc08280e905a21444214839d071a030c15182a5001a0bfa082c42906360e74082426f857609ba082c57900a6020c332810500d60e34383851105fa0c3c1e482b10cc23b8c19c822b039a00c4279847685fb15fc26a8be51ecd093e2658a408333388c24186050f2e39845394105849e020c02981ff0af215fc132838d0792144426a8be5078a1fa433288b706ca22bc17e83050606081c330803708ea422c082923d03320c2418648b78fd219946249133037e48e4632819d06110f26886862e849f014c0ff84d50a220e3404c857f0af209943f48083049e0f244578707040e00dc08a8137247a0c440c68651020d22be4578005116e22fc2808dda87932f94132825f01960f0c14a80c70fd214bc7c1913b029606340a183c919b5093e3f480830cca319430d861d061248dc0ce824f004e48e406641ff814207fc07482d1055218ac3f480a100a607fc074842905a20a9400682a301860e341ce85110cca15e42bf82ff8d56067412780530fd2020c17f41ff83fe18ca91dc9bf0b7e277a91bc6010c3a096a919c5550c0233cc2c141ff885207fa59fc1950d551c1e1719236861348cc35541ff8c5e028459f923b0afe15e43328c7f071a014c28887070196032422c833917761aac0ca819d049e13cc920803108ee490c117830903fd490e10382e30635490642480530fd2020c01b84d5247f48f418d470780a6144442487e90106189c15982b517761aac0ce824f05ff13540ac831b05fe1c1c91ec13702b12cfe91d80a1167e097a91dc57f0af2028402980830cca1a6463286010c36187412d80270a2231fc04c86ab019a067412787e924731354912523785ca00da91ac2b3045548ce8868bbaa0c319ac83040298cd600a2918c6b123f60c8a801c527245e14ba66dd0031ff6402475b8e7119b6364a917c16503ba069243dc87b09722202916c1a102b2070c09b9110a457143c238803702321262914c1ab0352077488848378d1a20dc8ab52278a2605ba912c31b244304e40ac521f8d66361428c8b00839f07740e7521d814238ba5c7cb8f0645486e5228525148545268a48a188007019400152198a322a7a3aaca4f0a4a294207fc755102503f607e80ff0cc139ce269869683c7078c73952178a2210d272fce5f2391484e3329212a42b466c73b5213865641ce34c90729f0b14bc2784e339c6647226a2ca371a8a28ca04bc097034d3dde23a84f082df05bc7e44edf812e0a3a769c46709fa45aa75eced305cd3aee75e8d2707b23aea424c00510910c367a68f851eee3df476f8ea31ac23d847b782990b2606d418652118ce62be2907c54f0bd9301e2298c0689170aec245520d854e0cea905c6830b5545ae8b587fea39f19d48e786aca32b465413a52079e921aba2e8c5d10d2d0bee33a852508d60bec35652058f8e1652835c46720d5480e2638e96a1e343c42b843af8aba0eba900c391085d47f61c5849ca39f473c25951f98c7e138a8efc60723bd47de2a786031add1ade07086b6a3eb19ac69946eba3961bac40951f38982131c4e051ef9d96206a8efc7e123471ef485f82ed05ce042431e91a3093935e627d90791af22a128edc2d50cee1f528e9c73b0ed54706303860313c146f628085190fbe476c8774c478ce2311a8dac6070c0627228d8c67508d6149417d86b0a35f02740594c078112301a8d5c15b0349469e31b9064a34b14445f751a386f615d25bacb75239541e62809078938714044e141738a3205ca8cdd0d91e49466608e84d1093144ae28c912aa32b1d043e151898a0213ec56c51878a0213ec5564b859e4a22145c251839d962e128bfcc7b05d145f610f8596a2f70e44897437788a60ddc8c051758b6a15c28b8d0bf1e4945be858805904194186830868ca2db1ed462ac81118a945ae3d084e28f271e943c9804498ab19d428d8c5487130e24858500ba01613d28b4c6731575459e018803508ed2e560aa8b94a2c70aec7ac5161817214ba8afc7b510221ab28adc2b3045144c60fb9130a16b42d434647df88ce1f7a8abc5bd0b8a2ac28aac6710cda28528a8c559041932be288809d195d45262628a0ca2830aec1a04da7883610ba5f2cbe51b4e45023c7c4fd0f1d450e27d8adca2832b5c25f8ab484fb00d4010855704f9402e228852e9e5706fc0d24f279e4e402c2a08f2a9e4f14e429b8f26a2773ca4804853b201d44de04280830351336e25680f30102336a898c2a304b944be287811d099e127a896c4630c7e3b12895c51b151d44a633784c30dd9447e16982e69eab3d5435744d989b240fa88dc5af0b56445622b83c08757146c26083aa9d8b3b1424e510fa12e0832882c76b068d3e8e25c8fa295b7140427d8adaa20343fc3cd50f3a3c241a43f7863d1eb943c631c8ecaa1db013c051501fa03e40b41e98dbca1af212c34750cf910a23da0c2c503030943363038ccaa19725fc303891e9e43146479050c98b6a3fde7fb862aa1871a0c2af8660a167013c07480a2a15b) (ReplayFast.packedGroup 6 0x144421b80ad020a0cac35e828f16ae15fc90e8631210217dc5b446bd815a04145ab8665163e144419584d517ca1af25abc511065619940cc8c4d00621aac34d8b57029648a266fc3df0075324614882930b0a0b142ac855504c531361488293058a098a1b3c51b06cd1e4e3c98da4969709245a54be98c3a35e431749e1849209c2056c511020a07e45f280ac8e0b40f431942158e6e0854382447b85ae0c821bcc2431dad0db61c7846f09390c361ce9094854718642fe426788a6409a056c0ad0a2204140fcc39d086d066634c8e90815b02b41338c91020a19940cc836d212a3e942a9837b07420e340fc820d061a07d415183790d360bfc861831a854726944d982d7235a14045f482a30e910db605682671922144408289e106da11ea0ccc511020a066421b447b861a11ec2808c4d0c0a1ffc3f087c5217e3f4c8e48a70989b31ec53949e1934a277c4f08bd38ce618342ddcddb0d5d06662e380ad04ce32441bd85bb061a06645548a3f0c0a47242809098833314040cc863f115f0b9c87f878f8ed6450223dcaa9154e28fc30282d70ce61544306847a8b7726944e589df13c2140416b86730aa21f5c23289d086f30c34280819908ce3f52133c0ad19221554133908b0b0642c4208842300b233cc2fe86190c160de484f9219147e376c3594379a47636aa151c15b021216ea133c511020a10cc1bc8555015a324408284110112108c20e82a30f1e18bc30e85f7115e06840848bd309aa099a5e9c9cb13ae26fc2808c4c915f3c6c0f1478fa0aa35e466f852d218e22ba151c423082215542c2837b02b60a8c314861d0bee3b8c76a878f05762f4c7de478f951a1e3c54f4ed593961e3c4eb42a3884615542fe862f0546415476a825a9e1f3c0c3184b3f81122cfa450c60b20c120de2898e7e84cf099c7b045bb83a20682133ce0304ce3d5a1bcc57f086d0db62088432831f14044d440ad815a18cc2da80ad0c5e182c88e40ad9922144408280ad212a3e941d0820d004e0db2056c0ad192220dc81e862a815b063c15b85b50159063e6488511020a22840c7836d88663e9484a83a1041a07d401685c703f219041c685531c7a19948c882ff06da0c6a0c7cf67020a3bbc6488c4b0fde43fc7b388371142436471e8cdf20aa1444082808906f2436c2dd90fd01de459434d8665086e32bc355857f031e14bc7bb84f11e1e00da2ddd1c90b7543f60aa9010a1b7324471e8cdf20aa1354297913a9eef059c7bb50d98546097a7b3cc911c7a20dc28881051ece10ca7e7c52f09e538f60658fce906f32442aa8d79218e20dc15b90fd189535e615182a90bf920de6a2883708463194314908a9a8b15547d286191a0a17f241bcc911a8a20dc2808d789a8b15546a2858321162c7c68284d5183217f417ec4910c160bf26a2c511192204142da862918ca10dc20880a91a8a135471e8109245920de6488c4b0fde1d74335855520aa041486c858321621904682837b222217f40d0860b021220dc83150d98aaa16d431485fd18ca090c2088b331a89427e90f848b1031422e2aa8583246641ae02c90b090a7171c4295055818e451266fcbd519bd40f67818bb49fb318a46324fcf81720b427b3c3792301085689a821504ce1cc26c3c1f704c107e632e81f922dd33560e291108c8300c43204c918652041433285110d5607945abc1a703562d5c5dd4b3f86d600da127c4c7049d09f6079812c833b0b2c149400b888a002a082c1050cca0ca40ce850f0d561fa413e834d21b6195c2878193192109f633283290a1e06f4355419d820a0674288827c90d70ab4131427d86521fa433287190d55067e2f5824c833b041419487e90cca06740cf86ab02a22f944e6419d820a144402883290cca1aac0ce80a104190676194903d006244fc5dd410584fa04140ce8b3f10d6197c8504b3f8a1e199466a858490d70284028827d020a083401881f51b0e21ac28781932222127424f81c50ca22cfa435c665020a09f40ce850f172a143c4354d878a1e11b484f419d84fa143c08290950cca1a8c0ce832b093a127c23186510cb6197c236846f096e161485891a90b6a3d9c59b85fd0822182c88e921f102243fc3d191c91b0d3e1628c851b15e13d9e7e78f6717aa3e142174fd593ae3f16534830916053e168c0862f01960b427b3c051041a07d459fc37d06350c3e265830e8e931d241734849832e1aaa405c67524210df60a3831084fb2f947e28f670a161a6c0508105212a199413e80991092106c40582d10d56031c153819506fa3e1427488af89aa44ea405c051041a142c34d87e9115e1354405862f117f0ad4313480b901644ea457c1f509aa43e445f48498a1610ba13ec105212a02847e288491ece09f404186650b0a196c2ac809d167e106c01b865b0a16059c278865d0a5e072c08a8106909322bc4244b3f8a161a6c59f84f49f8b3d9c05081050aaa16142118cda8b7728ec2dd8a309ecf3d9c13e80a1020a02647e2430d861a272a641c67719053f16288842f2302032c7e24fcf86ee10ba7b3c0a1020a42542aa85852162336c20885b5235217f43058daa9bb743648e44daba0c6487c40890ff0f460b9c8e4863f1b0f3b445344c7ba28231ec8e44cdb8aaa319430081f7246d09f6050810504f922fe7c88fcf0466364a45bc51913f121966c38fd507a6)) (q (ReplayFast.packedGroup 6 0x1b148bb91730daa01c469283bb1a51005e00b8003003212dc8fa800511660314060852f11a619ac25b84cf118e14040488129024e312a094c06d00d6118c32d85af0626236c433868d188e1fbc2a6879119722362048c66b0b6a1a243f7875d0f2204a42318485248a20b428581e5065202440d241298cd616d434481278fde1d74928809182b60c4c43391bf11010066048801911c9030e33a8e312395024600180c5018214bc002809110c6134c91d4091896e48cc78d84cf119a140468780c3012206c445581d91eca22ac78d84cf119a11942808675103e12dc8e588351022204c40c87910f3a1dc41a082b9249612c421e86be81231404061881f000a01b4035806700ba0cfc1898871024e0b54232850108ba1e9c08880908187119433a806d00d601a403384b3239e34c47548ec10f36112c2c980d90f22066c85540918252076c6d68d71025219d410e8219239620d440880e1087a1c8c1b1914e8033000c43184d32481000e00c809118961fb482e91cb0032024400191f511a632b44638501000a22cc62587f90ee201a4033815903a237dc922882d03ca0d0c4514091803200140368067098202440ea88b280330064061851b0972218c4668f1b00da019c0eac391080d030e00280171166431447240198006005c00c88e5000a4314459401980d2019c28d886302b2074468788cd195a23c427d88b88007042400c80030a36218c8a4851b23ea1e9c46640038032042400b88c703aa148428f8feb2466000c8628f6a80070c6406180c100da01ac033831702960014433833b1e523fec7c88d93043a036400141d58a02218c5fa8df711c9006600c88d310c607544728005116601b40338e7f0b6a10320eac01911a6218c44d88f108d619d44318109023a075443882d510c21d1482e87a10f9a1ab4829854b0bd2182c20885fb1215075643180c5018214bc0a583130dca0ecc7a24019818a0304297846d0a0e13c40608025183a05aa00bc65105b2006488682d910c6234c3288f2f0032142c278815b0d0248b400b853903aa1a1c92c887b0b2346fc3ae876b068500660ea8017096e01a4033908702b20b6443188d31e5e194406080250032048c283816b09e10b6600b875905b10c1625b8c1d01210b6600b81d50ca20c1416c86e4860b075400b8305210e0ece47280c5018201b403492330a5e3a6c2538f38860b005c32882d991ca12dc60e9148802f496c92b901110c619a400b883b119a1194258879f102e1ac200bd01103aa0314060852f002e0b6403583051f250b6606180c100d63dd200bc0c524b60304297901110c6495c0ea92590186019c41d88cd002e21c419d8f590466365200bc4650a02207c334805d05de1a0c48283b30b26164435691cf1022205c3c887230f661fac92582d90a8a044400b483b83aa495c808886324b63c6c267886324b2194446088cd248e205c3d99027183a20ea92dd2572022218c472501183aa495c06180c100da01ac28d88e50d0219fc19d88db000a48ec2698ffb1f221a442c79010a4b322ac431851b1145495e92b88d323e9495e8fa925709f2141c28592591f7e146c46352598a3620b292bd1f50ca2144c278815b0cd21a343f7875d0a3611ec4405255a39a05dc39952538bfa090c39947df882217ea0eac1d50eb21f7a60ec50f183934ce3ae847a83ab07543ef86691a65494628484f0a49f05742c0475989821d62926c10f10c1492e07c80f309091d6600288b30ca21d62922c10f0212231c2678cac8eb312dc3ac8090a33b11942584efd89821baa44dc4c123e9076e06c81db233a01c23efcefd248a239446691490cd248cc44d88f111821ac428088110f221e8c3f587df021e056c41d83290a222e52460c4650a0201b403392471022205c3c88547090623041bd840691373bf4922923311ca23348a486690d62140440888170eba1e443d987eb0a8a042408781d110760c4c194850b034a21c444d924982b646fa923c6690d61491643181d59e5e0752921c50b17dd075646986430ca214240ea48d38a3614644695241800a48ea77ecefd10c63cbc28d86430ca21464469850703ab0754278523b8a3622ca77ec0051182194477e5239872e327a919c51b11c907560ea80c1004a1aac194816aa45b146c433521f8a0a122290dce7701fe42ba90cc2d70f99485e16e82f4a4230b2c319520f859618b2900c7ef23331e44855517f8d060c3c32e83109d2b3a542c2516f8daa01c2755c3971d55452604884b9119945161018262a27f169c91a400b8a26002a89ac0a1242d4476301920ea21b143c8cc51058a1a48024b2c50112c938962fb8e24875307341d448918a0e224235fc0610d7d201e03e8806801f018400750fd87ca00fc0384db380fa36ca86dc04b21e909b686d826d1bea441286dc7e1213f42fc17648358a8620d43585099821e4732840c2a91ab940f68bf8342a04f075c281854499e333c43474fd58a3243ba7dec5fd0fb616ca7bbc083011210d2476c085011213d2404c8ed1b3e20246e24f6785ae1d227abc557071e42c276bca7d0c1a29fa369d15d0da5202e335880a861f1a0c2d74105861e4522056c105015a143c0fc4ed59b560a3a5abc5590412160a35ece2104c502b6056832b020a2d5c7d285c704121af414786311b571864310826296d306ec8884b57820a) (q (ReplayFast.packedGroup 6 0x14bc0db8c95017600ac181813c836f16246428089010600bc00d80851a4233dc6988d2b09ba11240db836108261e043c19173174a0ef41dc8f0109460f2c1e88d0d1a5e349c24983a481af019406b8bb8993b02fc05d852e992b006c01682131ab114c605f80bb0a61323e05e80bb2271321600d802d0426356a3b1c0bf017a2c9c31344cd899a1d8a5f5c6a90726175421b8587176f4614319484b909647825c2c50d073a3a52597c603170924de2818501126d2ca60198473162b16843ac84ee95ab140c4a349498a0225b2476c69d11cb170425948c78a0614044b3487590ea13fc27e893690eb24ec2828a50905b0cac29ec0a1059641ec8ac8b2f06ad11fe27d850312750dd628190a2869f021c0448364869b0e8c66e43058ab2082463f42e9a40e0d0a085c2db02160ba2034c06906850a5615a85fc83d30f64617412f8a263172093c41d0bf504361ec8cc2808301043318649105a0c1447240419ba201041aa82b703a2231c3318667021a2b5c5418191068d04366e8804106aa0adc0e888c70cca198c24084c715ea2a5c1a3876b018b1eec048cf5d0c7a15ca020c041118e024423f84c70cca198c57a86471f16087457d40918cca191c331866715ae2b442598603043a2b52020cdd1118e01040ee8c9d1c6632e2020cc8f1ba2054c7218e491c7e231c3318667008200f406d80710da2318c04883f7021a2b5c06281271cfd03161fb86a5176e08cc2178bb10b4617a2048ce49007a036c03886d118c6454c71f8091018a14dc2978bc8818b37440e8866301e6049c09782ef063607940f4834d11da0d3c65240919c9238fc6e88cbf1786031407984950122333466c8beb09d6422212cc6a5086d04366e88663090204345de812f05de393c64a40418d4a2ca459e80e304b210dc59e8e431c920fdc59a8b0b00822ca46e888c70212199435386670a7a14dc5a28375069e32740f484c712922b4415d8b1d1f16270402c821315aa095c1474259967a38fc5898e431ba2039c32c829504b20fdc59a843d1b662c540c68bdd069e14dc43a4259967a231c25b86650c8e199c2038b3109022b4458e853d00a2084c01a838504b23e2c56a40db81ba036c6424c8f9ba2054c7248e3f118e198c5a48bcd191e00f407980db00e21b44631812f19520bbc727c34d0635392633186671c91392e8b285aa9c930f2c5f24e438cc6199c5f24e3f82863742718c43d08c138a63388dd7a3163c92609c05918260e926e8cdd71ba2131c64e4dd1821219944838dd09bef15cc6f0c63d05cd375e46386630cce2b5c7198a4e9ba3083c6e6cc370a822fda699c35706353496332804b042607dc10786a70fd22c7c1474d0f8d4e0ff432287e9051d2ce625b8b2b181614e42a08cd886eb05d458583751a1e2ce21bac0d706ea0312687c6a70d4a09040d44cc581ba43f264ec6630cce2b5c0878974986330c45574bc18cca199c5e04c998192423a463c8c70b6a12dc08486a50cca1a9c33184c711d22bd4472810f0b7225d457c8c99175e18ac319861f20062d8c595922f1f0a3362463c6630cce231c56b4b638d4a1a9c5b14c99975e18ac30f81e2918f199433385c115a121d61a68ca4869f070487381c103d6231c333866317ca0f2c41680cd08721164228834f0a4e135c64e836110ea0312476c82d198a30140e088c7193223b40f58ba7069d23b60e09160918f1a9432480bf11da14a21a7c34f0c5d20b633388c7021e20b24a4c6671506043c4a44cb98cce24e40878a4e996b129c2528cc4988f1a0c1884c418cf645f25fac5150e2e18b23b3c7670e89242e28290d4920b199c19590e88833168420c84ee91e3357c1ee8f6c91df14341ce84969103116484046cd8ce216f444086cd23c1236e0da81af036e3a6a46cc0db01be038c6a748d38cd6181c87948cd8cce1a6c28386aa918314647e448b3a156119486042a38ab60a8a455c61904a1228e1578262913719ec440c21f242d21fe28c905d0f42469c356487b8a1a127a438c5050f69207e40f8dd0903b20746e64867821e21fa41dcdd71c9205e472a481f9c9e05e4721481d9c7e05e4725479f8096443a312ce83019904b607b812c8943425c25042598c4a09642fe479b8652069a3bac7fb0e051d660e3816a8deb01fc03e8de08dd7012c85882128dcb14644ac46d39e4e44ea155c5530b92160a0fec1fd055608a2365cadf098e2c122f4c44f06e20e12290c44d0882150a17cc06100c60be228fc4230b411456159822e896743cc31a90f08897043c2828df6884b145465a43c9887611821ddc22504190ece23284bd0d9612121b1ce290d610b6634d924285731a645f7427d8a1a10da12fc55b0b55087669e861b0bf508663e58814840b182c5a141db8a9e1efc2b841d9864e31020ead2011895069633b83c8833719dc71890ee825306fc8a540f5807a03d40bb80d902c21b4c03841278372129413e41118ab60e12062c44306c20eda060c25f04b608142fd4091836a04b2035c5550bf901a6699876a80bb141c2124019a39a39ac3f5400581b21dd401e86f48007000c00c8005096e1baa00bcd890fd9001600c8003096e0014084866b11de2202002c0030032005c25b88a318961fe43b8800511662074036806b00d2019c02e84cf118e14046fb810d022247d4290851f068641841a081d90536) (ReplayFast.packedGroup 6 0x310c3708c26809f135c2758bd7035e199c03880f50da22e340a4804f024605d42a08161187203dc0a08bac80870dec12c402b807e2fdc60591ff07ca2d6401580428107199435382cd082e1d1c0418e3a805745bc36f40258cca033c012814b02a2373461c40258a5a19940678b8d007a009409a82cb0cc614b418d82ef035a14c407886670c4a13541e5802b00e238245e1402b804a192c3248135020e14b40e383cb0a51009633280cf0a5a14c4012802b082e189421c8c37171a00f4322866306b519161e58c7900e1189606e80d902aa302a298c5310cca033c61c45318a5a0b34165826500de198c3338be5079614c433280cf0c9619243128143020d18965ee8175031a00ec5ae4531896e198c91f452d803a00940158031059a0b14165853100ee14b431486450b9e100c1158625082e10e433280cf01e2198c18d814d02a6051417786db19ae330c5e38ce918b2303c2c982a101c206c419286be8db71b6c5d684a7185d1b6e0208b9d0a822e22312c6430c96198c32481350636053431283108a5b0b342988157029a054c296865396722d4a312c1c5020d17ae25280408bcf2efc6618b9b196a01022c7c457070916362e08af88b17162c2c6858f1991162e630858b189d14fe25e8ab88a6319940678b1c8a531994067852901ba199406780710db21e3461d843f08c114b6012802b0c96192484781cb038e041a294c03d1719148e331831a89ef00d40108e4489bb014c5e0436b8d4a1994333805908660dac1d244db8cfe097e30c825e802b1b140078015076d12be38b81fd05450ef678582371a850ee629680bb01990cee23584b0816302c485b852682fb19d48b440b18c56186c5d7863302fa02c419d81c7019a03a412083b88677149c284862b0a4e108c30d8baf0c661a6419d8bee87733bbc29640b1803600bc1a780b107490d86076804d00ed0cee27a852f0cb602d430083190db508ee00f8035074905f69208862800300040be83b90b8a0d8400085c5077205f411d83bd05ae47243a2919708260cec0ae832088271a1c08880ac877b044445d43b98b7a00020bec0010b8205f4189882282fb2294447801b005a084c11d8083010e31ec42a817d051a20cc15b815d0eb50d8643c816d112508ee11d800106c223ac08885c511690d862e08000867705b441542eb88ca12f424242e9821e242a0afc15f107505fe286839d1eed05f604180870a45000675a800082230224041839308610006000817d017e00bc088830282fb05fc0be823b8a1202ee05f80bb011202147e7417d921e02fc05d88f50a5a234428c8089010a08ec41f817d113e057478285e71da505f641f80830056006c04380851dda38440be81231ccd08ee04480831c5d05fe00080bf005e0e1400080bf0112020c5938517086105e627d8f42817b140c7d9402385ae40f2000c00102f20c5c01140b1817e02ec7328528804702ec05f852f0112021474f817f004602ec05f80b1017a189411b823b010a0cec7708e4d02fe02f405d833b046e008c05f80b10c4a02247c78ea51f1a137425688d6847702f405d8f7482ff0c544114179913e05e44878001047208ec396885d0c0a278439e90bf239105e6043834f11fe16e41518908812b03443944001817a00b40bf817904560c5c4848095000205fc0bc8317121216fc65d88c4847722b4118cbd123910256041808502a605340d0883f012a163c6ef881d02ee05f46f74211a3d247220bcc00102fe16d42a9830f02f20adc10b831704761c9c87f91c9113d05e61188083010e3e94728872d051e0cac18b80bd01760ce4041889f115a20fc16b91ad19fe05e43a4417f800216d4108817e846302c400d816d00ed084641180bf017a02ec01180b10c4a3c8c33f831a82ff00041a780bf2191035e87f8f24812b20c440f40018002025406b88ff0b72242405f80bd0176008c05885b50c4a14fc305814d02fd06de32986f682ff21cc33b80bd0176020c042833d104622b417481d1034237c441f40d78162006c2da807721ca134c71687630c55025618b88ff010e16d42dc89090546025406b83131159035e05e80bb067e0ce204ac90f11fe020c043889f012a22b470f80d7051a217415d82491ea1035e45680bd0162020c01682b705a2313406b832b107d035e44f890f0c06020c6fd91ad02fe41f204ac085010e227c00d88ff010600b4396821110ba181c16b8633056e09244f08edb1bf21cf485f82eb021205f4761883e8003000406b80bd0176025448483150672325204ac00101ae32142c785b9017a02ec01688ff062a0ce41158d648003035c64283610b1e000404a8903017a02ec19e81b6812b022404385fe800321b433b80bd005a08c403280bf017602240418079010e021430586270bba0004221833d104622a473b82e919fe34d46bb881902f206bc069829d0ee2317c8a0809486c302f4016823101760cf46b243038112021c30041b7817a02fc04385dd0c4e06dc6bb85eb1b3106de0448d8e81af02f405d8c9501ae1a0c19e40d7860614c40db8c95190a02f405d83b9067a0c5c2ad85890112020c03c8087010a23d448788e9094e12bc2568db51a1635046bf844306c217ac0da84db1b9616946b8829d01ae20d21dcc5b50b5e323c64a4303992a022404285b5193a13dc328865b191e16ba0dbc0bf0176)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17ec30084570ed922d602a90f4825b06d409648b3838a334a055c8b301560f741ea83cf1b3922ce68f88b307d20f846d448b3a02a0fbc6cd44eb8c9e197432a84ea9153048408c83ae914b143c08e80ad099e322241ac51b1069224e236910c911f3ba432886f890f3175c1c990b10c9e39ca439c5c70c5521b61d8851b1165218e303909b0e35217628d86ce90ab146441a483f859647740ce483b8cfe370479186e705661c72419c4cf18cd20c619488cc81870b7406145478a02151a415c1d720fd126e08f83990935207e33a83411e921ac240ec387092d200e27f815d22d5138e2338e8509c604248d547e78a9a31023f2c10f243d1f262b88885239910d6284841f071a10d23c5c6030c0e26c23c1c5510c1a165a3c0c1b319e11d8e451828c8eb7155405687478726327a39ec50d092d1cbe03f919e8e5743ac17a47298a06245a393c2dd0e451c963e48c408def39fc299c5330a6a3bc236dc7e70d3e1efc3a786da8dbf181c3dd90ff0db737842b846d58a9618d46ab85fc8da30c1c32d851e8337066c408881921fe1d743b891cd06862f2c19046459d26312a312c5011df5184626085b08bdf42f40e045a7812618021c4c65d05ca0b8c1c445a385ae3af212ec46d0846106424e41f78aaa0c1c086885903ee014413f825c8a2b167c28a45418726161a298c5b70cda4632223d10310221d743d191f90641067e223819e800f001c1e0452d886e14248c084308a5317bc720831e89ef0c9c46644eb800e0f12110c03504b60984157822087ef0fdc1764461a32a15c2078d0a701e20a8a22ac7bb21fe3b942b8444185ae463221dc50d17dd0ef621d83bd088214ec79f44419e9e08dc6b1443b9e2e3e1c29d8f808873187430844158c323f7a1fbc8850ae50f2614682930d52389421943a98a0a2562044c08908a234ea1b7c505021e3d04244436b872221ea1aec60b00d50d6e305920e868b173c907433382da02b2183c4230c01097605180b7216e097212cc503129108ae280914283d30ad46b541c186520d5a0cfc35d0829052621890a70a1210da0a0c41d04a104a605b822882470ff42d18cc1078d04362aa858481a30da406840f7853e067a007c00f076d03d61e686b481e3156c2fb85aa81c3168c11540dd88ae18aa06cc29f1de903461fb836e815702ac6f28d9e81570f341e98dba80e3150429b8f1480db142c1a240438a2210ba01dcf53052e3d6a012c0250076010c58c814b02aa050c5878b411626010425384a5166a2d1403680708107176c31540438cc60b2c021831a80e307040384043829a019c01d86430c96054c0ab81451712303c5d480430082129c2528311180a30440e6807188aa020a013cc39175a30bc0138b8c8077198c1658bf9004a0b2c01d80710a460c04596407182ae01c2026c04d086d01c601280710cc60b2c01d831b060207446518043829a0b2c331831b060e198c3338be500e602ac36d804300af115c02b40ab8cca2f8202bd13f0b4e00d41c2403b804a190c32586630596099401d8b2102ae316418d814d028a0c445c88bb100820ccc25384a516c2313c62d87e90752010e1fe862a807700ec0218147004a01c2021c145007702ac0ab80ab0076099402b814d0085015e0a68056815700ec012826516262c2c1998b0f02a201c65a085411679010e2a0804280af2ddc5e38333173d010e5b98b9d06662f0a01dc03b0c960a140e880250c86198c165862b06360c4458e815707522ce461c403b850a09ec0e880250c52010c58e80a90076011c687403b8076074433286470c86198c2d985db00ae02ac20186db00e102ae5898b25167a2c3c0d8807f01c2110407986be80e3018c6378cc319ae2f1c03f872b087a03840d8872480af05340a88406808718a4142827b004a2d3402387e91a1e100c674814d0db500ee14e82a118ed00ae0868cd6804f129c0204025808600ac01d805701ba010c01586651c3e00941628071004e2dbc87e86d90f1a118421c843f087a2dec7cf8d5c804f010c015805700e20374332866700b2084c0fa8b61004e2e0431584410b3611845b8878b0b2645cc36a8bff0fc9009e021802b0cca016410986a50866009c70f802508a6200c5b5407180ae099406e872880af015c01580430075015e0218b7304ca0252021c285005700941628129184d009616282cb004a03640688bf723fe2d62012c02b004a0f2c0218285185630dc26e81e880870f2c352803b186e0f642198b23185d00ee1e586a506d610da012c2c5059609940128c3723fe1ca45b940258056009433382650086015c0388c0316de00ec0ba81810dba2e62038c6a504ca10cc038872916b101c63328059042607d40f680270cce09dc27b802504ca03dc36e872916ca2d845a8829d007a01c436886d90e5e1e34126853b08c203c42ee8b7b01562d5484984d701e903de33286670d4a1a9c33182cb04ca05d40d3803b16ca2d84078878b234208dc5be86290b360c6c5c08b7105de1caa078c53b08c22dec21c81c70105015e3338bf718562d7401d817503022e34027c0570245010e0158285185610a401582851856014c01286671866010c038803d171a02840914043887631e2015c2c50596099401f802b00860a1461b83e500e21b5436c878b009e0f24619404f850a30dc012878d0a7630ec02784610882) (ReplayFast.packedGroup 6 0x4b65f2812c836b14fc557412d955a30c4338868d0fde1fb43fc875d0ea21dc4830887105ba46fc82b82f705f20bd40da81ef053a074c09690dd052d04b6338868d0fde2b5453a86ed20ce15a45b291d9025921c65188eff1269074e62587f90ee247d4830844d0fde2abc4ad8a7b10e233d41a085e304d2074c3974c31924a27cc5b0c1d716c12ab655683291862357425b8c1d1ac7195c5d94d5d8c8a0ca428786671942291c5258d578a9e180c3358d6e9863355c12789b11861355e66089b118961fb482e8cf1a3962ae24dccfd5230e419c5a189b883b7180c0ed4c0b940e26c44f14aad9aae2ab46608c0b19e212dc08e8cad1eca231628c88c499e305d414b4cc19dfa290a556cd5719822ab4605cefd14ed2ab65568efd15552ab60ba84c7052f0b7482c88fb18162d8417b87ef0ff211343ae877120ae0c841a082971559066e289819a9983355c5238a411462330482c85010fde33c467a8e8d1fd535660508511034d355e77e8a029a7741748cb90ef0a2634ec8df4d438a323e226a0d07f0b22144c69dc15b00b92ab606f88068adb07f484843a99ee22b02130c3a912aa141427f8aac84a315b412842038406098269ac2cf0c5d34c619686aa9a5f16f45624d2b8c062b3a693c5031249348628189349a3f02dc8424d1785ae240a687c4c1157522160e28f2a893b22145e0400380061272043c003010d30ce0018c3296e3000c5b848db8006236a45ac00311692c2e0018b0a8edb000c3b648a9800622a2459c0031165169e00185a68713000c1c44089800602221d7c003075d17be00185ee8873000c21c41e9800607a20ffc00303fd30f60018c3c8773000c1dc4b6380062d8a64cc00319312206001888083c7000c0f14b3f80062cfa686c00324551c1e001870698af000c62b4cd38006334a20bc003082d19660018658974f000c5d34d0b800642f2066c003019900de001803688e3000c23847d78a9a15c473087c28adb2c8c2d940a5814a13ca2b4c66f08ca0b7468585690ace15b43eb4d0b8cde11945a386890fde1e44393856b215533de1a08243056e0e6a678d067133133a619491a499bb153416a9007220d33362a6900719931d148e44cc1849e293265cc56d1be526f63038603137932ce2ad8fbc875313f41d44cb186520ae628882b8994f024c3304c938a0e324a049c00301250d76121835c994b13045214b69a1ee1522166c38b0e79048e00180a11e8e0b141668511120e06a4091921d083a106c626803116d13256112920a991f0f4c7cd453185ae14c2271c5010a32138a644c3d31e6932162838ca6984b309475c4b8985aa2e2263cc54d07ed15a62b48e2298ef3f1c32d8c5c98df309475b409783ce025a636c79d1bfd31866308b050b862b32630c5bf0b722b22614c5b524212fee6d585da97c30e742868f1e97af182c90a48a78ab207d42c146eb914e4472094c7e90861048e0428cb28023012c0fa8be100ee02dc05c8db90022048c5fd86ea802b1f940878e6e8023012c0fa8be100ee02dc6dc8011163e084c10687e917ae3b52008c04b17c201dc05b8db903ea04a4614804b17c201dc05b8db903ea32c2007c0150022003a62cc07b0102379a621c15d23611276238849c894f129c2528fdc984b309425684a51ff530967fe84a7201d2f865f08c2503ea1bac0fa81fa97c317545f04c338d3619845b8c47508e600da375c04b0426154c37548db8cb62dc2092c1250362236c0dc8ed883f707ec91a8630985307d42d68212984b07d402583930425305e025821297c3012c5f04b818bae2e02027c6dd009e1612608c05104251dce0f7829d0499158e2b182570bf9021e0438772978315345e04c0f9d261a225d9c6671765302e82c905f1ced04a60948076852b0ab414a4c0588b218ba0d0c1a11e12070a601c07f052e45da5ffc07f00f63832230c60705761182583c4a3094a3aca228c1c708a2444c019919093b747044ed8605160d2fe68e48bdf8b72433a141c6a90d4e1a8c1fc8283086e15fc3194bd79f4a171c5e8c2830c652f2e2118250978316e42b94bb982b601a2172c2e517bd2ec6195894305ae25d41738baf9b121d125d4c60b13c12e6e267836a964319cc590472b8e560d0a5ccc75d0f460c8431f906485030a041448585085218025c4c6711a2d2e061c986d687930f243174b7d8cda16f43454b7b8b7a2572223c519088d0ce68f28338832306441a1444782ba13fc22349239246043c4f24b779e8238e25b9c7b3204d2dc608383ae96df140c4a14b6da0ba36125b5c2d7121d2b562808ad496cb178c1264b61984a312a0cdc2dd033643ba011c10f00452d664a0810f14ad2d560878dea96a317e43304b4d82ee0d0a011c1d700452cb60ad8c6c965319bc00b8688964b11ac29284b0964314643584b199dfa2baa585c117023e00da3c1c6730f05151e25d854693c319d4814441f883e2ca24d8c5c11c650bfe32d82fe92b3141460b449b899e126a275c64709d503d621e80f489b7173426d49498a1a47f210ad1590429133628684cc83470b2c0d149178a0e30a237ac07b0de9070e0e1912680cf019c86d490f8c06460a485c50516d90bfe23982fe920718148c148ff8c0e09ca0cec327033923ae285922e91af14246d342e385c6430a468c36906e61272462c51b156d22ee59184328edb)) (q (ReplayFast.packedGroup 6 0x200206cc68701b11bee00386870b8a0362376c39d0b0d1b2e1c690b08c43026c21941e383c606aa1d1c5531e460da488d42678e8e0e4c2ab8266871f0e3c1d145b7873a42c22d2d05d13c1163685384048747154c1d18aac893715543a34149898e13042de8ad2815f31442414007815e052400344778982293a113c6830c42089c2d542678862099c29643898146461478741498e8e193c32a865b0b6a0e4c36b854102da00041c4866508ee103c20280110ef21e7c0a482850c62115c45f44778e8e155c2da816d02ae32ec20cc58f0c550d6665d80510bd210c2185c39d10ae23ba17ed03b0c5506ee296902b0861057e2c3838d18ad02be2da858d02be1a1c00380ad081602bc1d0858d0afa2f9462587ef0f220e341bd84d50cca00042da89cd037604dc1858037212e3884104846308ee0c1c2e282f909060d6455941bb8d0e001c05682fd081602bc1d0858d08320c4c000838d0e0e2f9426a85b502b2347c6dc81bb0ca20c440df90610df6475a0ddc3130d0e001c05682fd081602bc1d0841909aa056468f8be518961fb482e8001071a1c1c2da85a516ae00dc083849b0376321c89e45a59b6e18ca2c6c3130002001c057838d07421c1c343840b09aa0bf405685b50b06315c5ad865b026e1064083849b02b201dc0768f0e893716d40dd8bdd0df63c3a20cc68717ca312c3f7879122460dec26a85b50212053424882f9091216f45584359990218144da415f963e18ca057c2fd000e16d485884eb0aae1b5c343840b17ca13543358001015e30f409b815f06b201dc07280b90a590d6618988090831057e084884e8203146c81340af85fa001c2da90b109d6196c36b85870d0e102c5f284d50cd602b402a8051009620241898419028604e4057852711ae14ba057c2f90d0e2f9426a80af118a04046e190231c6a42d40af8358815f142405784f08833312c3fc877102b207441a18ed720c1102e00085b5077f3d5c1ce8be12162156458542fd8d061a1c0039095073a2f9426a8fa50b6a154c1c6911b0022273433280590002089401b80fd077e02b491e82fd03d702e406481ea85fb001c84a8fa500b20e3400086830b6a154c88d82250e0e1a1c1ce8be509aa00443328c3307820bf42d643bfa12a3e9402c85530d0616d41c6911b044a484410643af8c0e1f821ccc5bd15f90e1e1c3851b07310e1e28d8386866f16f43654007866e182c00383af07520e1a1d7c3a9073316f457943878d0e16dc2c6430f8b82171469740c1818217fa0dbc46d0a0e1062078c0b522c101ce193883e800f001c1c38073039a29ec7ef4073870e0c040038957070e3f7c310861f099e00042da80f100e6103418781b7075e01d409b81170dda0332078c00712ae0e1c34185b50732071402e80f1220908560068214870f001c4ab84cf000216d419b839902720efc7ce840522fe0e1c5dd82250b4a2ab21ccc00712ae0cdc30f8621099e00042da80cd00ea0e442074073899e01cc1cc840a877f0efc02b8c470cbe126c3834aad8cce11c40ff4a7b8c3e14ba4dcd1991021256e2ad86191f8d255e0da893591420cda48ac4ef0d4a19822aec6190c5506d626385c11d2d001e19b860b122a001c32f8337036a157439e83692229001e19b861f0c1606d434180070aba245625b90608abb06d400085b50aba0c3c11288fb8a1a234424c849707162c2a468c50d08de23ec238455d800214342ae40078cce4454003846f06d21a84468849691f72c2c1cf849e8abb157c2ae48db8a5e071c27a48d187820544468455d8cb615745858498836b0cdc30581b520c123361458c11051d06d62e285c1036921c601290548ddb071446d46e58cd613ec28c90b48b2313fc62145698a0a340229fcefd15210cc619880cc88bb11940878e808753146c260802885f314042818954825b03645648a0d149a04b417c89610a060ea42238ac309ee34ec4df86070ffd111e7ea851902ba2e6440843a981b20be44b08ab508ba2afa17cc12d01b22b245068a4d0cee0ca417c86670a1e328456786031a86233456142f995922ad428082f9137e181c74c42f985960e6c0cdc2431cbd04b606c8a0d150204b44b0882b0a362afa096c0d9150229345068ac903362ad409686030c0e2b3c4df82978d322412096c6771a8604b45618d4104c314d47b2419b8a0204b43018607159e26fc288832b01420984561842311562b34666846308ca066c62e4261a37a14640ad8ec720fd04b633b885d157d0366556812d181603641308297194a26c425b8447158234ec656874521390bde16a8b7f1fa90a5e556895b136224d2130c64518961fb482e87ef148e3484833899909ee3f5452240d997ca302c338812d155a312c3f787ed0eba41743a88261052e0b7447d906105ea46fc82b815b19e20bdc28181ef089a144c33886ed20ce180c06c854d0e4e118c92842f798961fb43f790610c1641744dc4297955a04b4605826118961fbc87f924d1481098662587ef12b624d4830860b16861d7448a91bf20ae0924833815b0486257c368826083a70c9c650412d955a04b40e982f91982414414b82f703ae17040c842f785ee14e42e08e7e852f256c0eb829685f3312c8fa88710fde1fb43fc875d1a761dc48df86e502ba437453c42f7a0fe38ac2528956852f16446a083a883a724944f9904f16c1) (ReplayFast.packedGroup 6 0x2f6628d8af897af40246c983d91ff52d861e18f071832032c0604b47a46e17ea300c41f0a1202ec01b44218842180249ad00b09e10fce3028b4687db2d8449a83f307ce0fb46ce4b9998323c1c6324b7f9f4e39d41e98e7896f70f941ec8fd096cb345468d4b61926a2d841f483e11b7d2d866d183ef204124d649a8b6107c60f946e24b619b760fac823456d8c3222ac2b682a2969b18646594b258ab21612564cb231a323192560c1fd0a2a01aa3c2cebb0f0a37546944a41918a403a4c6c2a300d6176a4c3cb230b3a3192046cda1011a36b249ad025203a0fc46cf49299e9a35841198f60914b35847be83d91edd207640e88a491af09dc89848a5914a35b2375c6eb104122966b383cd1ad1207640e83e507b23e5a40ecc8f1f4120066c083cd1b051e161f283d31d7d15a63f1873f079a1e122a4c249181113f628284fd12f514760659192896b0574884436d9aa61a546a840a38d36142c7484003970a05fc1ce850d06da10dc0288003060a028c05c918121710c2e336866f1525099e0b38036821711ec5a691cc820304045b08a1f0cde02bc2608c0f13dd0406085810116c21a1c185826710ae2b04082440b8a02262a185c10116c2042c20580af096a1a3c3f7875d0a02262c18589e4896b215c3438a40881702bc5b0868f0fde43fc1ce840b0a0613ec495891b21ad117e0bf8b8518fe045c08f8c3c88170e7408e8c8509f60ed68e489e886170924599410b82021a745b080af0216099c47289ac84cf132c27d850304ce24ac4198d2684cf45ec827410b8d1e1fbc87f866b164a0e1a080c10102162d840578ac904ce283c7d5892884cf2b2449a868f0fee1ecc3f687ef0f2219bc133856918d21194855837b212a24bc2a892191245099e49a8800821704045b080af02163e2c46b410b82022d84057868f0fde43fc3da8603109e207450989cd0c7e0b9a080cb610202042c25b904f0baa0c2a085c0af16c21a3c3fb87b30fda1e643fa87cb0fde43fc08088430c0a0e74286868716ca26344c38841114a4254896866f04ce24444c98d4d0816075c08590270aa20ed480b83b10536152428e84b508be1afa5b2c0af165b05fc1ce850d060a2cb408490d6965b2cb474a410196c202bc08084c11956180c50d410196c202bc4218603109e27ec50d868f0fee1ecc5b2810112592d96050811d065602cc0e88d1c936b14044da44878c76121a5b0c671015e375a5a5cb85073a0c14596c20b00052c963458afd8fde1eec4104adb8aa2183462042678baa1d1c2a0855919d6099a566c96312d20ec44aa4ac98d0e2b1e0568ac18e8e15042ac8caf14820832557c7e901520a4a0c2d027165a0612556c5e9080d273605089cc94f708242c24a419d9202b22a0c5d50a81046609081191879183e3029004876b154430783b50b290dce1e28373092d048e1958122812f0c9c04b430f861e3182500c6751649157e2af8c94937b071489e441f8a12107a4a4c0b913791b2e2ab86ca809301f462c404788de252200ed179003a1fec35186a10d36011c0249228939b140461644418b82110241dc5c910750976284825c937b02fc64c49bb898e3ed202dc09d00b526d6281896a935b140450949958a0227124c4c9c30a022b6c124895789f62942401c46b0a4a200a49ac4c70982283a48dc109190923e6280850312d10bae08782ea91af3f94509481d94263efc49641e19f5625fa0e7c1e103b1058e2678499099e2074585413582c604d40e74387a3923c944f54337898e3eba057c0af0b6a48443438007063506d62808a86829314645ec40af836a052405785b50a820bf665791510e8d06d619b81b5015e16d417e4337836a0cdc49a41498b6a02bc0da814905fb0bf4882414982920e1a3bcc4c714290e1e0da80af0b6a18cc7fb862b08a6182c3bc8387005105260da8148871301441c443378b821a1c19b47798a820e4c8c28430836b1de40da917b015d224633290ba83cf02dc05a80b903ce0cf42f741b5815e05b47ef860b036a418242bc5010a06249a427c84f1322180c4ca484f8c0a181c515478b8f1626b4551483fa11a432a404c4cf11211f768da89c50c0a2b823bcc0af02da1de405785c10fba202425b8ff0901316d42c688c68fbb001c281892c8ef302bc3ee8779101219c42e0891b107e12dc47c8fb902122e6c4e2483f815e16d42c68fbf13891de605785b50c0a181c3bc897f1fe212dc2c68fbf15c1202600385c113211f7605785b50fc242fc64084b70b1a3c9440487dc8b1b0e448828c670b19202600385c11fce24b23eec0070b82284a3bcc0070b8228aa205ca0b0c0a2622057c0af08161f72057c8090b8a02bc3bc48098d0e02b43eec0af061d1de68ab82f91f7e2dea37dc9bd1376181456344bd8ee24372057c5b50df61f740038779015e171453a8a0110120b5441f8c00815f16d400380af099212f43158bd7140520fe11a87450ea242ba057c6fb212a0dec34380ad0b8a0be43358c4b015e1fbc31f8f5c900327d44938101141d1de600385c518521de45008ab3136a2004404cf25140120063a291970ef629023bcc4c70b6a1bec84a862b0c1617141bd8687015a001c17c8ff10ef11e7e3028b4a8ef31de44f7836f12611de63cf86050ef11e7e40089848ef31de43cf880186de24423cfc2491c4618ec60447799246))) (q (q (ReplayFast.packedGroup 6 0x140457445779396043c490425f8d060a8c3ed825e8a63209490e837b08221e4a16cc32b05b113ce5bf8b64893f202c358409d872a027442c439f859a34341cf8121093d138e2808a8c877326e44f04307898a19cc43641c782ba2932043cc5d1f8e0c1c28f80f1038e021a038c0711efd016e1cf805a82cb3f1c28f8c5d0c3618740b280f1077112ce0bb8580883b140439440c1883a03020e0c501038111de2808a8a88ab15dc455404d8fd2013403b42c78fd210da156c4cb1a1d0a5621c8b428443031c0648626840f010c110809f02021a642b2829501420cac7a3820723b90a56012907a8443170425942078a22027467e41df84aa0e6a0e2c65b0126059c28f41c189f62a1209ac15502a2241a021c5c1008502ce7969110808702cc021809f06522eec5d940d988e23162059c09f06521444021811d110a479a021c09f03ca027c02180a10a221e6c16581d90d8e0e6a021c09f016641d402140b383ca027a021c6cd013e036483b8135039a01b41948511019202cc0ef81c50aca3f7c021820719a1010e194851103ce07140214135813e0ca428880b301b203240ef81c5038204d41108629177632a43554221813e14440f385651fbe010c59d8207806a46041d2842e808716ac02185b283cf193469f4135813e0ca443488eb026a054465140d9813e02cc0ef85651046079c8f38329038a41dc2888687038217bc30f862b1fbe1e2406c82070086088459d8031006a44441d28b95015508865dd8fc08087429c2cd8042840f106c77785a1192e13540c9815883bf02cc10381df098e46d2103c66b0d121fbc3dd882111a614c20efc66b19de11520e2c11b235d04d64d88476824f1444211816509e502ce04f90750606079c059829503820b1c0938089110217ea093c09f20ea02cc14a830303ce41dc09381c70a3e149a059c0b3013e41d418181e7055a0cf40e283290a22077c6508b9511a22d4a059c09f20ea0c0c0f381c1122e027c83a80b3038212bc04e830303ce15941078511065232843259077024e04d4110820704862ce462e809f0a222d4c5ca815b0d1e1fbc3ae87910f461b7c399899f09c6266a093d075060610e409385ee8167027c83a830303ce144405982ad067a077c0e2879a8167027c83a830303ce14441948ca1038202cc48bc1df0872049c68540b38aca083c04f83290166054461c88d191a647ca14ac1cd052a0cf245bc0351a8d20de469899a8c43181c7bd44b5864e1882239c15d09c9058e28684cf11a2058a04fc5c1013d04be6188fc70eca182c608409f813e04bc6758e7f1dfa14644b7412fa3c21fb482e84b5025e3f548e58a8e825f22dc73f409f896a0404211809f106e245a04fc4b5020212cc28480bb08e6027c6948e7f0cb604ba48cce77185243ba239c4b5020215942848423216e10cc0298473074915862898c7688e715842398d00896b170425a46218a12108c46486490c8e13bc2d08fc7038e188421c44b5a3c22bf467889a3123247843f790ff1e4a0c9c7d58a1709ee2ecc4f784b51449268e6788e291261246667889a31a5e15946a089191956180c42782f713a9268e6788d2f23c21fbc87f87ed134640142b2884f249a34ec8da49a3a3c21fbc6a089a30c0640126a0d1e10fde181c8024d2f99e247843f787bb1042234c48f4d29860e340412b8b70813f027c1ca88588fbf23043ef8ed09a2b140c68a491989f6140c48c4d1589f624aa678c4b3064e33c434c8bb323c21fbc87f8f25059647843f6905d13223452693c7ed20ba264268aca111f5624aa678c8c90c92191c68044b38966181c7148cf09a033f1c62e8cf58c16489a678c66b08822612675c1d70321333628d896e868b18641a24cc18c161f9a65dc4111da132ce8e58970995b1fbc3fc90ff0eba1dc40854c11903239da5a6c10f05d90ab606382ad188d1f9e2dc87e688df199c60842cd88de0b3242ec67510b9078e89b81e285031554140445d8a0a117248ac69b122920d633a88348a63268c29889dc93233f8c46046cd8c16418a2bbcb23169912064c886cd134111562bb88f723c21fbc46984550902271a0e0c1e50381329e10085fc81470cac05147df8c161f7a585cb0b19091c26065910a8233196c08c87088a9318342a8854881fb03f40274c05980a14ba652c50b0d3622425c1c10f1dba2e0c3444c999ec6493264ac3ff09a9324e6bc87f0991f13240224c898b6a2d6c0574c8792ea298c2238a2098b31a64653477398b2319a38fc71f0ee531667c58c5884a3156c128427184e2474c8a04c818b9e18c2634ca590972298a3bcc8430ef247b24c3c24308220d922e5c5cb130d319e7478ae298c331845108679145d318633d867d15f1000e649800298b32bec25c8ae8958308b456088a696f725b425c8974966f108c59b48658b6a1b5c057480190ca2dec4004c5795ae2b9c1d88ab498a32be425c8ae6988f10e42fe42218126088401b4aad955a10ba618d1bf1862415a621c2430da111de26384768ef319b43388778988314045194c318486056c3684c2d9a92389c1f28c8884fb0e4413e4c298a26182c63b4bab98322eac2fd4c118a1a3282605cd190c5512ee25d896c97bb30645b0803517b9041e0b4810698131a6c87044218ac20886110842097bb15845a344ff9b2e40341ec8ffe89fb13f456e84ff12d9) (ReplayFast.packedGroup 6 0x6a409182090166114c7ed8ac6822b20941c685112372045428e815e816702cc21a826689af135c28ec5d3158d135e26b84df85960e6a26bd2130d7a0abc907449f86563282136d0990e8a1e848cb86e3130e1cca0c5c26d0316427c388426985ce10448544229838e29c20f4c1e9021247343a290ff232e1dac67b8b3283d31444050832b120e06a40e88bb8838f07a415b91c91cbe1d2c3a290ff04861efc82e876b0452071c1cd89df04922c2436a875b0c6645d458241e983d208c455341c783d22a9c1a0826913be0cac0e3422983d22a9c4c0810b10322f6424f41ef8142071c3b590ff0eba4734734847a838f0d0c0e881c71ab107a653881ef03d20c9c1148b01090f1a6c2848e9084530c4c5178229088e260222ec5d5242108a60f4890904520bdc573444589f6215217bc0ad0233175408c422983d219941148313145e19dc0f482dd08ce10ec7ea851910220d8c3ae87a320ae369412185e508220d9458441e983d22c0418982f7145d0c76193846e83d307bc0f48b0516120c74222841103de0b2c301854f062628bc16e91ef06f644d431985a10b6a1f22222cb05161207bc22287d1040a4472222d0bf06263c94517443b8cee350a18ecb051612180c1898a2f03de19dc27b8d43160107be18e8a7103de26041898a2f088a2c1421d89de888b0c7453881ef13020c4c517839d088a07dc2238b00888b0c4c5178a7105ba07bc4c0850313be374c584443b8c0e140c22387ff1a762c0218ecae703de26041898a2f05aa2be4628845c85671e54243422990d22c020f7c1ef04521a6428889df11222c14303885d15f108a60f789df161229c41898ea7145d07be27d8501160220c457341e9921212d20e3c15b235900be5eb802f11a1067e2cf82b31b7105c6499810f143103de48b8c6e8067146c79e89e0805f0fbc1ee8ff88043135c293400d841e30fa004c021006600bc01a86990d36002422081c704521c84031831d17761e1c0068335224a14744358cd501021cdc19f87311aea1c640f788b72242099407b82b5174e07a40e48b0d228e463c22282c081ef09943988b110c5a03dc2bf87390e7e05c40cf431d8d361a640108033006a429c59f856884532cec11482b30c5d071e0108441038e478c0de41c7a00210ec01084410d361a640198035038e04b437f85cd045a1c8438e8735140e282c50486030c1a19cc5888c351146444c3988703063a232c37584df14091cd60108441006a08b43908699043e2b145978aca8e3b278c10f8a48888301dc8928bba838f1a6c38e8ac3015a25840e384408e3b19342e9869702ae1bfa21dc699015e10ea2adc0af1c6511063fd86550d321dd45f9893500ee171c781443ba3c238cc3f780d713c507360e68cd286bf16dc2da8e3285eb472c09940ff8cee0bd407f90ee847b154c2e4867f22361c7406582b3078237020fecd110e6a20ea0cdd0ff169905f62de8e328267290c0fe817d0b7604cc55c81fd1576182c3068abd033601aa099ca4305ae08f445781fd157605f4521823d05ae153445885b9093a47242dd91ad1cbe08c43a4890f0e961d1430981af057e1f2c3e6829d18060d7c0998598847b290c0fe817d14ee08f42208abe847b08f452182d703fa05f455d854d23921d2c3a287bf0f9a156c4db85b910422af434c878908762adc2338aaa8ab707f438d8aba847b290c0fe8abb064e26dc8e4874b0f7e1c6a0fec1fd0c16186411e8abf015e418a11ec1fd0c16485418b8a02842f001c46941fd842e22ac1518b23047a171c84885ad03f908f647882170ab622ac5918db0842f085c55c8abd0a9e180c439823d157d21ce0578bf0847b0c5c439421790e61a0c2a985c70b56085c3188fdb056e2afc057823c90e721cc50182d5157a2ae457e8603157e19dc2e68c1114ee30045978ccb1eca08d45ca4c1194062af490789b71e4a1d148cb877b14852e5629a872a91e32afc55c89b11485229645288f107de0f546ad4b7f89a22c9a5bdc0eb014d042e3b8874f0eca042a5b2c20b041200da4ddcabf1502207e28d881e827726ec5bd41078276041a5a9cd050c5924d62ea89350b0a02a43174935963e18ba3c6c78d12692c1e2e6856c95fb010c08046c386ee1b0a574c007040d29ee580821f144d26e62808a18893b12748e449a39646448c21747df8fde1fb43d1905d0fbd25be2ce8d18926b0f3471844a79fda129c75884a31d59245e5838c2491a336341ea8d9084e30aec1384885866a2eea440c3f107ae3632382cf931b2a08dc80941218e0a3f6a02dc12100b521b628589348fab001c831479b8bee189a2d7c5cf0b5d0a760f7829d0e5d04661cb811921610236046901e8f271464666415f96ae00dc105815e811b02341ec83e5203111c62ac8a7a869b196c1a684708f131a6c2848f1c8edb32f486f8e388dbf146c36f42eb8a0a0baa394c64118790d66211908a80cf1754332816d072615043a386cb0c82196c32a864f187a019c1ac43bb8c1a18148af43a38d0642542e38fa5074601641dd46df8cea40fc10c8d2c8a9318142a446cd8aaa3f1a363c4eb224642c2227c44f0ed918761c683a10e0d17ee23590708bdf10e431545c19032472a17dc2d70cea140c0ae846b05f6493c30587a50f521f543b2854b24a516ce4c1810f15d11686573810f1301166e5c58aac8b03)) (q (ReplayFast.packedGroup 6 0x27604b81c101121d743c740998116026421182670c1631dc2ff8513048643bc8fd90568133022c04b8089188245047a489188117022c044812318f6022c04b82588127025c23b408b837e0c5c08a808904ca024c003812f0116026420581a90b7209240e3825f0b01024e0448265022a024c04cc0ad05fa1502049c0930112026409782d7235a240c72f815b1886160204cc8d30111024e04b81b50dee102a045c1150116063c2da809303ba025c044858123c214043fc848b1515024e0458115031e13e405d808904ca025c2108423062a22ac2ed809d1dde169c383809301321f6c7e38439010e049c09c865121f20c420eec08903ba04bc12481a883bb025c044866b23c247dc3fc848b036906a604b80890d3a09c4271418f8baa02b2045c5b50cc617342e98089012e022c620818f083a153438d81dd08c1022e04b8089022a1a740f281b523920b5c2d1874b12060dec3df86bb0e36022c0d441e598f602220dfc0970382022463d829e8117232442c808b032a310c47f416585761a743f787f90e7643fc0df8274812f045404b8165042a41dc0f280ae842b08540b291e10fde43fc34e88e52392107210ac115012e1a6c27c889082cb13e408a80970d3622440b2840b022a025c34d8ce882cb13e408a8329012e1a6c5f78089025e41d483b81650b6a345c043858083cb41d4043416589f2025c08a907720ea059427c81150652025c34d8bef18120224132812f0b02092410a862d21b2079210ac08904ca04bc2c08249172e07961078c1e83531404572418f8a022952091c50113c9025e0448265031e083c04b822b024608ac08a875b015d025e0448265031e083c08a832909f232c45f780971b0e26246578731062611020c7c089022a0ca413284f9031e08ac6588bef131230848998bba831f23b48c48c89024738cc14f40978bae07ca044c0890626048a044c215024613e404b8089017612d204bc123022a085426b818f0456010c8c44089842a063c09181e5008626e433b8581025e025c2da808902b646fc3b2881906b61aba04bc115042a025c0c78123008626e482b824309bd025e3af87bd104102260c789b909f2045410a80a102460ca46ac80970352042417c808905860e6c121812f18ea415a044c089243907960918115042a135c0c7840b135a02bc0f2441d8a02294a17cc123022a13e483b84f083cb063c0918115042a135c20581e5120e04245c4421593861a6c08a818f083a048c27c88ed112226520c7c18f0246198c08a83290429063e091811509f23c740bdc0a117760b2c8ac412382f60be40c7812285f3048c476850105f1102e2808ae2831f138c08a832b09f207bc097c50114b1048e0bd841d1386048c0c784530a2604bc20580070a6504be177810118ba196c097445382f6107433589c302461ac4408875d086a102c6188100886b001c73f441d8a02272a18ac16708ea147a17cc11501460cac27c81b503de294a12cc50113e905ee331811509f205ec10a8b790d36096414fc50112ad096608a84f916f21a6c0f481c0842b045460489c282f7045419582150c1605ec0c791c90e8a43fc82e876b068614d43594215822a0cac10a8fdb132908560bd81150656270c0c782311cbe46b415b824302b618b436885cd05ae1a742da8bf9121e27720bdc1150656048e280899a822b13e44b2869b022a215c10a88c7013e09640918bef05f210741938ad5126e0b5472f8f65180206943a491ad053e113415f817b100d0be608a8215118e027c12c81230c16438c17c88571e4a170c3a58b2f0f7e26d438d8b0711f1048e10a88c7062a26d42a7811510ae39dc40888130eba24dc16a91db0642056c0914315822a259442b893704cf19dc35788110eba30c210ac11510ae19dc4b2869b09f2085413382591e3a107449b83150d5e20443ae9057237e1dec121815b0da226d218ac21509f2099c12c893712ca1a6c78e841d022a215c30586cd136a0aae3bd91710ebd099e4b2869b09f23a44133860b20c6322459b80ae84cf259449b86cd0ab5085608a885712ca085412c81010aaa04bc49b421595aa174c8db81151802215a091c96509f21a74231863b0a3e13d44da84110bda1f4485f81151e4a215a08ac9650246231c34d84f9022a2fbc47682588247259434d84f91d22045608a8007062e096208ac11511f224dc16b869d0fae231c5f58317024609620eec7c30e9e06fe17382ed05b61dc490485011e65045608a8ad5126e0c5412c815f800e38ca08ac965022a256c4da411582be13e44b28115083a24dc16b80bb037e231c118890f056e170c68382f8837f1a0c35385531a220aac30e8ce1041230ca0afc93705ae09644768007118e05b4091cbe51be50456132833f065903ee0b683a281670704600907880ef195467080a301661b2c2c190b107262edc35180fb00ee0d8405b8b1b051d03ee34d869920722eec88b821481671a8405980fb0afe3cc207dc6a30caa16141c98aaf0e3102ce32a86a30166161414580a90e3102ce350857f086e028c059809b01f606f432a811481f71a842bf842f01f6461431740fb8d361a6415a8c06816702cc07d865523e21b2408ac7470fd103ee0df8bba816715fc35084368147199419580b3120e356407d907b014633545dd40b3a4260284288832b03ba32bc71791b9022a) (q (ReplayFast.packedGroup 6 0x1fc193820391fe032a0cbc75d032b1edc43e418d8cca1fbc3d1870f00fa020403d8197032a43fc39d870f00921a1c03e807b00fe21140e1827305da18140848895170a1d6c0c641c3908a1e8c87f873b00fa020403d807f04e60b9c34e86050c7e22542738cdb0846221a0cbc7ef0eba1eda0cac4e5110e13dc434818d822a21f20c4c6e3110d061e1cd887c822b256441341038f6e2252065c7b7108901ae19b868e80930124065810300d61704417410380fa01fc0c3870d20ba465c19191cb1105032e0c4814e80d7012403e807f0646209a024c04900fa01fc69b889c8093062418b8049066a221403e808100f63bcc0658e1680930124081851300d6063408a8306831b01f403f85a080d7040c2898049029e01ac0c6414f90ee045603e807f1a6d01ae024814f020609043a1878f0d020454331807d010201ec03f873b0eba1e8c19184e5110e13a41018ecd00d622320a7c103048201f403f8317066a3b9a081c07f0386053c081807b1c22065c6398194831b01f403f8845246219d4426414f8092053c28d884c829f053c28d8882829f070c0a783250a3601f403f83230ec21f4c3b2867f010201fc15188e10c0a17cc0c685f10a9602243058db10df22c8a0c6c6050d3d053e0a7807d00fe146c3398b8f1105053e0e181030b1217a40a7818d08a2032a0a7c07b00fe2ffc2c98e05029e382a0e1c1030092198c03d91c50fb6045477b81c30b9213b4101867f0bd20c9412d8e1d1c0e164c70a425b8092172428591c5032b06545f741c38bf2040c024811517d218bc12d803120aa31dc88841038092040c08a80490206070c86c862e8387040c024807d00f617e40e182b91bd9070e08185f9009201f403d81c31bd20ae6649862e8387040c2fc804900fa01ec29d862f17d21fc48638ddc820701f403f8eed0cc61bd43a1807d00fe3bac29d880f1d9d032e33181951091012606580a10206012403d808100fe383c70b8bd51165032e050810300f6020406580491dc6385a081c0a1020601ec03f8b670815040e2e882d90142040c340867f066a17a42f281c30bad040e16c8663057231242f2810306a2172434c8b508bcb028403e807b1bc50ae616c8e0106560ae22ebc07b1c3238546ec84ad0a3223522e8c2d90a4d17063b285c08b93380477c911088a31d0c040807f18d6488c2288c728b43213442288410cfa48c2183c87722c6217a0c4c189063223cc03e808109ca1ea43b285c883130c6434d8189107a142c183890d113a1edc3b087d30dd2224447e4307860e23f403d807f113a1edc3b086bb11fe12d442d43078312329441e41898a0601f403d85d110b60c1c34f890b0e2a1d0446781890b42246a183c85b0a0605d43028607121a23f4211806703ee239c45588c306f60e741928307119d17462e884f7119d174603e807b12b21c348cb85c98f6e22722d0c07b00fe23fc1ce88fc8b370bdc044458d89822ca210bc217040d0cc61bd81928183032c060432f865e0cc22c0d1d1052515a60318953128619cc0e04557800a2f32038c53900e10e962868d630931014e1d2805305250fb6248912307d911060448f7a803b00742204543a336472a29ac10f12590946341825088332e9c1ab43378a6a0cdc901868717ca12dc1c9816d0e8e1754202855708310cde29a8d57066d14d629a8109015e212a29ac4cb09822e6c09945338b1a09f42e7859a8223000c08482ec80cf044403345299cb2344c1198e56848f1a7c123874f1bc1147e16a8b4f10c101ae2e9806a896719fc2e844258966109228ac0070d1513fe2a68f250b72225a278c50507ef043c159c2ed07ee0acc3a644e3864e01dc5d944df88da021a1d5c66f0d121fdc3d98d1d0756146c3c086150c261adc2a144758aaa16da0d4c6770351024e28a8092820f11d4083439f8a1e0e7a25ac72d0969136e1818c46873705fc1cd43bf82fe0efa26bc66b18c105063118140895f19d423291cb092b1b3c1b188110ad64662245c1d716ea04ca23bc9611502119e0eb8b7485eb291c664905d05e90e1e87f838688c308146c244539dfa04ca035c06b16b510f62bf842d0339107604487e08817198c83d41f38b9a15720c7c18f03e602b212ec2fd0159064e2368c8510b209740c9851e87eb001c8f043bb8d2a3a1a1cdc50d16950d6e2e6861909b612bc31643158b922c9c84a883b07ea0da411e86e685fb155491c42f9872e2192161c10b0d3d0af649182ec8557219c41442a9a0d6160a14fcf2514290a767928a0e84eb0554055427180ee3a42136c961149a46ec561426782ba09b2035cb5300d5097e6a2885284b319cc1dd4219a07e08643c142458a0a2e0a115c4ff11023fe41ef8d90842b119c3ef41e599e601aa0eec4150ad9071e4ba83b112c107062dd82d71cbe46b4118860d0c261d240d782bf053906fe2e39210836b1544306813883530aec7aa41398c0a092416e8528825f02dc1548e4a824f116445f4097812e3312091c8db0a4d04562fb8b9681670f3421e8495095a1c043be86b4813b18cc58f858281333e141038f20812f1e3436c4093914e456a045cba317421aaa044c09701120264045809d0556024a04ec08918f6025e045809701120b544578c408133025c04582ef011204540ba809903820a7c04e9057237e091405982bd1eca069490a844d100d) (ReplayFast.packedGroup 6 0x6662ea85d304da10cc2118199079218a413c898c84db1aa42138fd9052502962ea85c7014a1614275845f014a17543f485d304da142426a80ab118a2f942938f8284db11c42ea87e900ee174c2e3827103462f9413642718cca2f3a136c929246a18ba052c5d504da1fa405185d30b8e002c1ce842d085209c4143862f0346448c5f28221180a0ce4052802fa01e00bc4624271885a09c2136c0770cca043421682810d55068e22f84d4831b2a042458960825318a43b1400b862648440058b42824b132c2628adc80170c9c138843d08ba0b2c0d185c7037e04a422e826d0596068c2e381bf1c2614741568d1905960cfc132881d0156200413a8063028e236414c81d90f0a26f43708125011a002c0c642af8fd20672136c60b08ba174c28e85b5055a418c13641bf855e34f43cd41a388ba06fc165862f1a320ab4165866508ba4844193828f00ee18bc0df86ab08560d9411091b309c6068c2bf85d30fd20c1415a833c860b07640aa827517ca2902156c327090d06165d791c88293150c081c30515a6040c0a48af3055a028c4b98fab098a08a443c81328207052457982ad014625cc1828ad3021e040c54981850a122bb40eb876c830b052457982ad014625cc1828ad3021e14140818a9314be47345bb874d15da1c4c3ca87b3090a118c0c2430587361d3c3fc814915e60ab446f8305069a23bc25b83ab0b6a1a3c2688228875705241df8af287370ab40a48af3073604248e68a5e829305241da83ab04510ed618b814884471c7c1114149943a081c114810315260ab48cd83b521de3f5457b814917c6180c28480bd16f225ca1dac9191faa2bb21a8c74f01121a7a156c9cf02062a4c8a083510ed5040e18c81028423084411f4103845211445798493076a287426b8f250e9e1fe4346810305590ed6249845115e608a41da814908690ed627b83b5139d124e1148ad308a22bcc1da89cf1f56028c4b9445184520eac10343b591be1a1c1da82f7076a0e7443284511c522872228c3b50a1a0e744b983f50fde43fc307912d15ee15540fb87df15d90ed656984c71fe228741d5c3f50fde0d4687f91c914bd08de70d8e07046e33fa192cd651f2a337c7c64219875608645468325151216f473f421984320d4454343ab8a362a0a10cc219062e27d210cc325151208642df887914e908661a88a870ba60bbc1928a8917ea087c541851b04323eec5458b8101610d461928a8906a227d41c7cf250e8a1d441b0c67b21a10d461a88a8b0c0602241928a89213601ea1a8c089064a2a241a8886313510d4634c8351151a198c83d8947064a2a242dc854d146647243a587450f7e1e842b9837b1506493c85b8a8486a30fd43f790ff239228ca192c325151607cc51983251516186454689b1150e171c6a28630864b177451983250ab62a32192c5cd1466472487f8c5515050c1e504895d156235ec53e42f99cca2c2a169cb1f06c2161a155c1510155093e48f8245139103ee07d816d01460e8a07dc0fb1f4a08242a98ce105f205b41fa87ef21fe472412786650d061e44003868705ce0bb431f82d3055630cc43a85c7212a1354293837b2096120c3aa42f982da0e8c1fa87ef21fe154c63f817f0cca1a0c104834d05f21a8488f866085f3154c63f8209060e0fd43f790ff000e0d3417c86990ff60cdc2e390951eae339c24982e516c90c1e343833285f3154c3328683071e198432f82d31d890bc68f583f485b320dc52940fd8cca03f2160cf65034a12ac66e404980920eaa15cc0491ae509ce02482f084df0124377426380921afa098c0490261096e02486c4844f012435c420380921bc20e1c0490efd065e0248c5e832b0124402418d80920b020c4c2dd0cee119428d91cb097212520c3c6070db5053e8a2916704c50456176869d17bd040e17c868a81c33c941da40cb8d161fbc87f811101071a2c3f790ff239224ec528810f109502062fb843080ff160460b407d9c26329c116407b8b7223da03cc60b010501ae8a08a808093012403c87ef16fa0c940358415031901e603c875d0e7601ac03d807f0f6e01f442288ff032e15540e18c7e80fb01e43ae87b7009211e43d190ff0f7601ac03e808105da0b9c79281090c7a18fc31c885f030e001c0cb857320d20dec34e819309ce221a03cc75d032a01e40c4806b0846487408a40798eba032c39d810300f601fc137406b80f2012405780e100d61ba203cc07901c301f403f810300920cfc08083f50fde1d74191889480f30124057807900d71f448ea806a80f30124081833f020201e431a863d1072145203cc04902060cfc080814f064a020403f85f50c1601e407087ef07e9038603e807f0eba0c8c44640798092040c19f81010d0601e433285531f4a171c84a8227055216ac2af85ad0c3a30cc07088d70c61053e040807f1a45038602480af010201fc85380e11f95040e0a78049020647842da80af03ba16f4192418d809219ac1fa80490d162df42da80af0ada0c920a7c10307ea0122081c14f0fde063412d875d020613dc0cb875d0e7601ec03f820282071d740cb81950092010c3ae87cf0dd2040c003811510d219243238d01009104563ae870f00fa01ec3db811484b71fbc3e7875d0312065c374825b0205065e3db888c83131e8c3ae807d0102065c3db818884b711bc3ae873b00f6))))) (q (q (q (ReplayFast.packedGroup 6 0x4b6096812905e904b601f807b025a08644f9806902ba29e40a7843a82bb224c034414f8c0607cc53f412d80d204b403d8a310a0227cc0c4813280f701ec034803f164e173409984d1011245b203dc03f00d201ec02781f305ea180c505407b807e01ec034804f03e61bea03dc03f00f604a403482f50c0607cc559814f16aa257a0a7c1e9149501ee5bf8068807f00fc5048543026500fe03d8673007e1834094819905e900fe0ae803f029e06344088460831b43fc8e48a4a807f19cc0ae807b00d2013c17a85b9007e06320ccc60322310636034804f031a0bd201fc069009e0bd40ae814f04ca162430686131dae22f452585b90ce60b5c24e8231235a070472f8749057e06bc1088c03007e45ba0c6cf8b0b76292a0aec19902ba28c40cc815d23921d143a8889b031a27ca0ccc13300d2013c17a814f058204cc34c806903320c5c23389248333102c0344169821e3e8a0a7c069009e01ec17a814f10c619cc0b4906d0b7626620c6c31700d105a6118899881f319cc66e821f05aa48540d28c0105821cac30a861301f209ca0a7c14f02bb0c64034414f80f6269c094886305e904a6027806881ff153416e8673043e16e444d80ff0ea61d5c39387cb0952166203dc1290d3a01a402782f502ba053c03d87b920ba1f14690806909f21a743318b79093e1a6c5258a4509b23f4a0a7c069009e0bd416b869d029d0576034804f05ea1a745fc8998829f3b2c03d4129825201a402782f50e361f0c3a791c9062e278a094c069025204b602782f482531a7427f406988a601a2024c4c100910486288811b8656028424f8121004a191c7a38581043a078c08d826a82430b140ef406b97ca3fc2034ca4d024204a44df8a4d00d62b0c096800b1502053c4b0815d03ae01a20a7c12d0252028c4df412d825226fc03582f5025a2ec44b08a4d0a2205a2096ca4d158604cc40182fb1a5504a6526806b158604a405684fb12c247240ae87450f3e21fc69b835d159d04a60358ac305ea181c27d8e98824301ac5618a0d025a02b4223896080d704844df814f05ea181c0948a4d239243fc3b58e99011220c4035414f815a04a64b081290a0604844df8a4d23923a643a2860520ba2b3c3668ba9026504a64b08121137e0bd47f48ab508da141c28191de8243293409082b7059608c45404121824204a452682d7159e0bd40a7863282d307bc1898a80829f16d44874129815a002c0c64121896a2a045268509026611dc083c32b03dd041634382e71c521d3c0828e7a81fb001c4e640bb8ce219b48aa892f141202c62648244815303cc13940959a721512029d04300a5024e057884f107e32643ee40839282181448940778d36199419690d2809f0c5c43c80770ba602c4027867f0105013e18c85d300ee02c4027869703fa048203bc319062e01dc0278e3d0ba60c547fb8077009e174c18a887918160b4c5fa9055241a08ac3828359118901de2e98632809f013c2aa802d0c9e21e4054863305a601dc5ab855303f61a5c0aa83bc80ef013c2be86550aaa199432e864f00ee3f6c1bb802d0c660a142184077809e195433290d3009e155432d86a9012a13bc02785530aaa00b481d8fda809f00b42c18bd10cca232405d80a3001600b42c190b104ca0c5c43c809d00ee1a84365842d084e18cc682836501520cd4027867f1fee07ac34986d2809f160c31982b71fb6024c43c869701fa055411e9115044244f4027407780ee2fba05dc02d0b6d02a604a86651192149a04ac02d05063e94041c9491fed013e11b822b1b9e2494183821f064900b6041804f005a15fc04a827704fe0296040862e812b013c03b802d0af619942fe83650c521aac215828e810700b42bf86a9051210da027c0950ba6002c016804f014615fc104820b0baa16d419b80830a12107c17c80bb0c020b1c3838b7121ae13540448509066e042408380a50a2613bc20d923d1a3e196421b40a587ea1fdc3d9854503a248f2041c0950cd60cdc02783f50fde43fc05187ed20ba1e8c2da8b2d01120bc48e482e705da020c31f8b590a3223042f084e0812b174c2e382290baa16d404a8a4d14e61b7c53140958b8e174c114800b0baa16d404a8a8115521b7c54b40958ba6028c2e382290baa16d404a91c90e961f2c7b381d7130625d40e385510cf2166204ad1c921fe1dac1a185c70ba608a4051800b04ca075c2b4404f8ba600be005831a805b171c0528129164a06640b480a90baa04a401a85c7078a174c052845f03462c940cc8169001618a42ac81ed006200b405185b50aca00bc14886a90866013c04a841b04e102561328be5012a0adc0448417244a07448a6814f0452040c347866b101a1fdc53e85470431025671b90351b8e41241ec8094829f39c47e1860d0c2a09342d987390c12210a017c5d5025200d42e383c50ba6029422f81a3164a06640b48629058a1564018802d014601dc33282791d22434c213814f0a4e1a1422d8417009e48842938be5229a00ba0b4c293051a1aa4129862f1f3210ca094c0a50252413464841298ba6029422f85d517ca068c2e380890016028c2da8579071a0e848918199189a04a4354893504da0adc8dc8433006e09c420d8b71082e05a418d82e50212229409989bb0b620ecc3fc8219097a2552138cbe52302424c384802e84db02940cc81290c5d) (ReplayFast.packedGroup 6 0x19dc6e98b03158211bc53d834906a646b428f81771e3100ae18c90ad0016275c513897b15ba003c33b803f024a043c51382d510c20ba400a874b0e9a18141bd91c30f961e545819095090a1b5c1148a7b0c7616d411f83d30b3100a6335800b001e00fc01480af1c5202bc68a898f144a132c1f940298016003c18c855500520e741af88651c5227a2014c03f0996312c3f78791005216d4714892b08962842014c03f09961b5c035837b12561f9450840278dae109c8454025809e288a007c5d50a821d1c0b683930d9615541c481ba800b0bbc04f80051522253448082190982184467d87ef0fda1fdc3d187b3084a2a6469d8a38801b1f643d5820304de018c1794005801a0adc0028fe320c50036338906f000b16d4315860b0b6a19c48db8f548003015c0068001028a055c0a68005001e0ff420085e7004e00945e38cd7196e338c07980b2804f003400281531671003e0158005001a1a9c0a68157028a1a940458ce5179a17ac6764005801a1a9c0078665041e012c13580050b0205140728e1f02a6004400086430c962e9c1888028801f00040068005001e100c319400f80020034015800f07fa30fa007c00f021200340a28026805716d401d4025801a055c012400f801a05345c64001800234940064001801a1fa4006814d02ae003c01f80010d4a1a9c331866703562e345fb8b5d1872060425d8040801f054c0064001801a054c007860b0a2600040b74029801a01d400286a70cc60c6c4118418800300a4007800d000a1a9c3318001000e01d404b40298056003c289860b007e00a4261804080570034015803f02ae05342658b9e8057003c00680050d4e198c03a802b0002001c04bcba71a6500ae67a800e804b05345cf400f801a055c329400d8d4a1924006800f000a18bc22c8122801b025c002862f005600943238643001a16bc00780cd0846049a066c00f000a18bc22c800d0c86192c3538663049630141ab81cb06220c6a04bc527001d015e002862e801b00ac00286330c5e173c0cf800d0df900ee0028632804b0014319862f0cca03b402b88b7004900ae066802b007e00ec1ee83ef197d00ee015803f000a18cc3178b3d07aa0f8459a80d11661003e01d800f000a18cc07180f101b603a45e18bc707f60ffc5df8097177903a60a3800f01d2335a078c03b001e2c4c0a38b4081c7003c015c0050c5e18cc331866712de03c401f86630cce1354015406d8b3a176a01dc00f000a18bc31985b50cca00ec70f820f019e067c07180f5114204a403686630cce2b5c00286dd12ea043c5878b9304662e42036c0050c5e186432386430c961a9c33186491f0a01b448a8439037e3b7a094c6630cca2bd457d8b6b14c503d600280f481c70014319862f0cca00ec45b80ed033e038c07acb45191608cc62d40e3895a038a076c45717f9038e0028c7d166a08cc627403b800a18bc01d802500ae30ec2568c2e8077001431786330076167c012403b800a18cc33186650bb60184007862f004a384c02b8c3907fe2c7461b8c3b1846307c6178c2b01b606e421f8c0322e603d2007c0050c5e18cc331866701da2f941e585cf025230ec61180250372129437e8e130602015c01d8c37087e038c0078c2e825312dc07686670cc600143198be50b9e199403d85b50c5e22dc2c78407196a0dec081804118f103b607680050c5e18cc33286630cce2f0c66c813f173a01042518be5197e173c22b8385116e30da076c537179212dc074c1431655013629a8a12804b009458e823318350096611800581d21994012820f163a001402640e9800a03a4066cb230d4a033445d40e9800a00fc331866701da32fc1f780e881db001401f86630cce0f641ee84d519ad0136076804c81e313545a040e989aa330a066c4dd085d001600286a523710016074800480f7480c6334005800a1994012820f0a4600361808c26800b00940028871001a148c16887f10c86192c35386630cce2f541be8311026e04fc0d0816b1946373c09d4005800a16d433286470c86192c3318667054e35e4291837d0112328c19b8772801b0d5400682a7054a148c321864b198d003601290c6800b0f2c066800d01da03bc20682cf0a460bbc0128665041e2c745fb8151028e0012006c0e900f603343318871001a009471e8bb522ca16a42c58228801b0094006407b87961a9435380f102520bbc0038313025a01ec0ab815502a2051c5a48c150aae022a096c8710bdd04a6066812906f610240ab8404825304a43338665040e480c335868d0fde1e443ae80890d4e19240ea80450912286c5758109021e25c4475886d24922972094c6670cca081c5688c53075103c63328667019a02dc05a80b901da03bc078840d0812022425b837b025219ac103868d0fde1e44096812f15a20ea42de860b0b522b7a097c66503aa1224084810f16c625c2096c0ef17b504a60038bda819b033409486a50aba17a45e2842e819b0334074c665004a083c1a58c26819b037406680e9025a0dc429685170cca0094097820f186d04be07780f1165504b63528432819b037443886470c8603340978ff68253032405c85ee80f70cdc0578ce4809b1a94026400d8cca0032002cbad000a2e32034c2311fc216ea01fc069062e01a418c803f00f604b409482f5128a140c09980690b9a07cc53f860322d9)) (q (ReplayFast.packedGroup 6 0x18a022c4cb015e19ac34487ef21fe022479282ed008a1de40878605126101ae48e8adb1221018e3f78f79008b285c493860f131500e63f6905d0fde1e4487f91d50996004c0228c0d0116181417382d5142d009e0208687005e01043438057015a01dc0fb8013007e132c01385c70b6a02ec3448555042a01ac02080270b8e01dc086912117321a1c02b80ad03ee004c01f84cb0b6a02ec34487f70f661fb482e87f50f961fbc3d190ff0aaa022414f88c10a421b943ef8cbd0c2a182c1e683e50c762634632859919e646a420880630072012c681856f09c901ae02080270b8e01dc3438057015a07dc009803f099616d405d86890fda41743f787a30f2243fc03580450c1631942089053053901de0208057007e132c34380ad0aaa009c2da85c701761a2403b80130fbe18fc082408b9faa262a03bc041004e171c2aa8bab0afe1a1c02b803f08463bbc64a87e9114901ae4608012804f000402086990d0e02b401f84cb00d6182c03b8633004e0eb203bc66b00ee1a3400987ed20ba2302035c555055207945ad40578082022c03585c700ae155463f9121173215fc33585b50d0e02b401f850d03ee0b1c342809510f6023c25b84630d121fbc3d1808d235207e2046c52700260d942088275011a13cc616879302ee060c273409580021904890834f0d3222d424680aa8117010402b8687015a022c286800321da07e2045c101008201ac2e38f031a6901ae00080411eae1a1c02b80ad0dda3944320847500d6196c32a864f116a000a035c5b70081015e0208687005d0106103803b807e132c62583870fdd00a60008868803b000403540138026013c01d801d153201040148218808300ec00e8a99008227e451b850103122a3a014c041003a00ec4fc8013005213448868b2708c6337454d403b8632004a012c1a706f20a3a00ec013004a015c00e808b1996181c30189d503e600ea045c05704c2010a00ec01300ae0bbc19f80290a220cac5bc81e7066a439400e81bc80af004c18b802913d207a463d898e804b004c0278f211eca0104012801280870b543a44041862e004e02180570052010400981010eb62c6202bc041040e004e0208057042e015c009808b049201040038e468117004c02b8605008200a417888890b36299202bc02900ae025404580a314c90256009804107ea1fbc3dd80071041015e02083f50fda41740b99102802701041fa87f90ee21fb482e87f50f961fbc3ae800705de19ac021802902ea015c04b89ab10a2267c0c883410faa440c0d9829b01be113404a81970e5e457400981f102c20c8204bc04107ea00a404f875b042e025a04fc05700820fd43fc877100862a748a089d4812f1fbc87f91c914c9015e01480570a1e010c14b8a9d00520cac0f78a6680af022c02b8a6500820fd43f790ff0f76001c335802914a237dc31284c701fa18fc65c4095863e0c8c31e82e105be05843858ba50f5606540e1861700ca1662045c15f0081015e051802880870004014832920e6010402b804307ea1fbc3dd8007104226c4533405780ae063c014405794ca015c000802900d70ca483940578ab6010647a802914d2010457f875b015a028c08c83331606275c044854904510106534802900822a7c0358056808300045348041144e0b7401485110652328483b8b030c06153c04589d70ef606d409c875f0452182c3de8fdf007e420c5f68adc81170004416404186260102035c00100521444020832919423f12020ca69153e00a4020805783d2275a020ca6918f62a7a01dc0f913a500ae1c0803e805300a4015804f007625dc18b8a231e4220aa01dc02b062e00a407087450e9e417401d869f1a2a43bc05e87928077038487f876b0e8a1d4482e80290c0600ec16a90ef1cee320c8578343068211340dc82a101be003407c8616807700a486e892a805300a4015804f15320dd401d8a9d0c061a7c3a783171e4a27e201dc02b0052013c54c81f3153600ec4fc804109a23c9466e874b08c61efc39e837b178101060148219005200ec4fc80291296043c020403b862e00ae014802b153e015c035803b07ea1fbc87f91c9146d01ae014894b1f56086417e803f0996312c7f887ef0fda27e487f879905ce2a3c07d912b0c7e43ec54d40578052252c7d5821902022a7405783f50fde40143018a99061a0c2c065402b80ae01ac015803b07ea1fdc3d9893b08fe075c6468a5a805700ac035893b08fe075c7d58a5105fa00fc265905b0fee1ecc68e8a5a805701ac015802902020fd43f7893b14ce3eac3078a51133e01d601683be805701d434e8503005501d6014810107ea1fbc3da80af00ea180c4bc81d7066e2bbc04a4075805204041fa87f70f6625dc0eb8aeb066e3472035d1c921fe1dac03591c921fe1dac3a2905d0c8a0d0c29c910280d743744bd405792f6075c5ba8af0808333e4547402b91ca25da014c31300520c64015804112f6289c57f84fd15ba0b5403589d700ae0b5401f82e90336180c3e38b03082a2d0c660822880d7043c30390d480af04941c08014808300ac014809f12ee3eac56c402b805200ac01dc09f144638a42da80af03ba0e62015c0290632289c57f802b064e2bfc856803b08de2c0a01dcf25217e180c3f0402b8632275c51390ad219900a618c802912f6289c16a800b13ae42b4015830d14d2) (q (ReplayFast.packedGroup 6 0x1d1c0028029005a0014014800b007e1714007800508ea009c8f087f90ee21fbc3c884cb0112155436b8bab06f61a1c02384d5043240cc86e8acc800b009c0488017000a2bcc50d85bd1712024c02b40058052001410283a8802f001400b800f063a00a200bc3f50fde43fc0488005001e00a408283f50fee1ecc3f787a30f2243fc048801715a2294c8e69203084a12d4009401781220bac84c8a5c800b0014048853f07ea1fb482e809119661fdc3d98091195a140c0eb8054800b02440028a1b002e009c0488b7d145101363f48b1f00fd011e64784830026118c0434029804e02440148047009a16f44be8fab15bd013602380290122003c343807b1c52435c070804c80af25c40878ad080ab323452e40478052083c02280b30fde43fc34380270bb60c3c048800f23920bb40848047008a00fc5b08a6b1ee60ec452e403b9e4a472415e402981e2038400740278052009c048800f082a00ea014c3f5001e18645e580130fda417428c9102804f097c007c029013a009c1fa87ef21fe003c088802880830e5c64f80550e51003e0078027808200a4005802701e241d43a3400f8052010400583f50fde43fc0448057001e00fc8e480830f69015e343818e808300a402080bb015e00b41df8029017604041fa87ed20ba02c4071894101f6015c28d893881c702c4020869d02020fd43fb87b31f5608640eb8c8d149d02c60af8100815f04041fa87ef21fe003c01f80e32392020e05780830162266c3028a5681c704041fa87ef21fe044205dc029013b147434380ad082602ec2a088470d9619042ac8caf006d010608082f102020fd48ea8089181a01040094093808a009a020c029008a11b47e6839d0a0e0b1c01c4029815e00a407e8503013a024c02080af012204346554093808a00a404983f50fde43fc19b8091015e038c1228105a39224f2071c0910fde43fc0714093866e02740148089015e024c655409d8052024404e810515c202444bf80af23c21fe43b887ed20ba437455182cb09ee26440094105813a024401481e0813b045c08280130d3602bc19b809d064e142403b409d8a0647843fc87710fee1ecc3f7875d21fe1a1c655811921ba027208cc5030122146c1d48c8d204e178c92a8a38822f02bc01480fda3c21fb482e8091196500a601480bb820a02ea014c09101fa0224014810107ea1fbc08687b4805300a40098105815e35f207ec09101fa011401d40fd81220fd43f791d521fe03f44188013181a472408240fd87ea024407e810d82be04165368605134103f63f780af0f6a38cc07cc09113421fbc87f809102ca472451c40f1801e009a074cc85002503960bd8904812323b407c809101d2081c1fa87ef21fe47245304091812200fc07286032251039610383f50fde37d410383f50fde1e44048803f1a12039407490ff000e04248e48a5701e23212072c20707ea1fbc87f91c901c903e630182f1040d0396103800707ea1fbc07480130f7620840728a6081eb0f1459188aa81230244074c0e901ea081c1fa87ef000e03141bd90b701f2004c69383f481f309ec00983f50fda41743f787a321fe2304173860b0c7e32ec2ff40918122011410383f50fde43fc3dd8007104247245ac8df481eb03d410383f50fde1e8c87f80070a12004c062837b04d210c207ac207000e0fd43f7843701e30dec0624091840e0fd43f787bb000e03a4412837b012103861fa87ed20ba001c3ea91031afa182c07040ed89de004a02ec05d002503a610b8207000e26c42c6899c81cb1fb482e85252205038e8e48a5281c3158400940c380c221bc47180c31131036e6ed86b081b32bd48e5881121fe472453740d18652022a055c0ab080e00fa065c2270eed027e04e809f062e27da04fc0cb013e2a4479287450e9e1d4406883610205034604e81f31f5a2a52065c09f1522033401f85c301950336022808881971a7427d8013013e2a4451a82d70b46243c1bd8381152a064c10c40bb80261a6c047409f809e027604e809f152e02ce1fa8026813f2a5c059809f1521027604e87ee81672a5c05d8555016502ee54b866b066e02bc6078a348167027c3a38a90813f2ba464d809da1fe472451a4001800214f204cc0011191025e00081fe812b0004250408f800241ea046c00105c501de00086aa80af40fc49f4045911e45ec02b84cf04fa01dc5c584150089015e02b88330a1a0e447bb816308e2026426784970cae09f4046808f00020cd429383f91ed1023e00081d2811b0e44286842f04fa20cc2678497059a460432b8bb3050e34f2045c001194101ae0008d3080af00041c8850d099e44bc5cd8117092e047c328865b0cbe015c18180d904fa10bc03585f704ae2e2c8598c81155901ae02b8b9b0722143426782a300d501de1c8912f099e14342994057899e0e442868b9b00ae01ae0a68aac80af00041c884cf101214347bb88fb092e197c32d86570ca208943619104808b0e442868aac80730e7401f90b916460aaa017c5cb1591009e0208687007e015c0568027005e00e42a9804480c714240094039804e0104343802f015e015c056803f0996018c7d285c7212a190402c809d06f608340fa806b00721a3a035c03f0a120bfc58a84d516461242031c0410d0e009c0178057015a00fc022c4cb015e19ac34487f50f960114127806b0896) (ReplayFast.packedGroup 6 0xe740318e510006010428682c70072002a031c02308be002a001c00b0046000c5c24009819e0cea001c0030016008c031857f01d2146428e805919b610447e6846309c21e9485f83130011000e005802300c61474001406380462f840054027801e03b2011c0d9023216e408c83130046002c00280d90c0e011c02b80ff0105008e189800b000a011408c80d90a9a15c43e1874f041e176c08c8c0b1ee6033c79280ba80330114005401788ca19d43e6400b802e002c00c40178016005c03d401986a2472200bc0730165005604e801721dd002e00c800b01b2181c0418091002a011a00cc00b01b2180c00d80010032008c02480b3016201ec012c1d702d1008e03d921d022214c404c40198002006404f81e900450066000801904322dd48e5881f03a2075c40882b7004e03ec3ae85110142009200cc00b01b2005634e82d70a3601da005c0150036181400580a30666020c5e981188017002c01180630016005400d8023003205b408c87a717a605ea011c0b300520384011809e80330064031c027005b119c10c4019803206140244019821e1fac00c879101621ebc0b8400b802a006c30280010106011c048800b015a049400c401589362f943ad80150aaa00b4013807b01c2062417d86750a361d1404c80630f3222ac2318117096100b600a875b04be0464339849b17ca155401680b30052099c1b7809906f6336c2c2402d819e1e9c0bd851b239244048ce40158aaa028c016849b04be42c43638be509aa04641bd81392066045c0678014831347240bd82ec8307075c024418186da353c0b38d4a82fb346c745814f1cf1030e31b80c282f70124087807a819322ac00d40bf819202e405f844e81db022c076400980120b9a0bbc5b9143505ce007808b0931018e04c8063168e004c07680310eb105c628d80a5204d05be1e583b6807f0f3401f416b87ae00fa0b3c3d5007d05961e9803e82c70f6401f416187ba00fa0afc3e5007d05761f8803e829f0f7c01f413f87d200fa09dc3db007d04e62df803e8267170c01f412787c600fa086c3d1007d041e1f5803e820b0f3c01f410187ce00fa07cc3ef007d033e1d8803e814b12fc01f409b898a00fa009c4f50025026621180128127142c009408b8a0e004a033c69b0025002e005806680e30744038406d897201b2040c04f05ed01de25c84ae80e7140442e406d8a020ee202cc05901f202241ce81f7003611b47e681090d3a0c3408681b7023210447e98c710fa1016606c808901f21a740868045007e170c5b585a30662006a029c76705d9005605982d700522f9400a4051954228ec5b58aa4809b1a5479b403b87da00fa004c2d705aa01fa000c00100760b2c0058051009a0022028c00500020c9c165800b00a600d4466862f17f618ca026c0050002135201dc3270016013415740098c5e18cc03680aa800b0c4c27b801300020c9c165800b000a18bc31982b50dc2176c30f850d00ee471c004915923221fa4295400583b20c9c0a5815507490006000801b064e022c2888001003600ec03981cf1686000400d80510bee182c01d825500e603243968327068a04641978b1700b207240e6819d035a002c06c854d01160b2c3198005099e055c0a880990002006c028800b01b200ec03980c90e5a0d1408c832f162e016416581050a52337409340058b6a19cc216800501560e9c2ca80990f96004c40a8b20800b0f2c1fe809902020014009812d012612e42538fb7208240c4822829908860ae2039c72d0529016616580010036014413f807300b20292039c05104fe002c03940518002006c193808b0e5a0b2c005828f0516014421580cf0b4d00ee165862f0002006c00582c9013602041ca80728003002c06c832700020b2c31985b503b61d2c02283130075024e2868093004e111c03d40e580ea143c00d80d90c0603940838132826f059c0094133816619d48e58d431026004c23691a2820f143c08340e581ca153c30180b1013e0b5c28d86750a1e472c1b1881308c6420a097c1d70315030e40886b0800b001406140d9800a0362096c005190d04a600282b0824f00140b84125800a15da08fc005038d04660028228822f001462b4111800a31a2086c00516dd04160028796820300147c240fd800a276a07dc005176103e600290ac81e3001447440e3800a22b2070c00515ad02ee0028a208167001453140b1800a28fa057c0051241027600289fe8127001450c4091800a272a043c0051365020e00289a480ff00144f8407b800a296202dc005113d015e002899680ab00144a94049800a250a023c00513a100a60028974804f00144b6401f9062004a00dc00514e6061457d400f88da004a003c0430a723d92002c005000e048400740178a36027a003c01b002e0014013800f0122001c53582d7115e00745504007800e3de45be4007802e001c013809113d605f4514401b802e001c01380910902276200bc687000a1d6c0074007800a003c343875b07ea1fbc87f91c90122003c002851101a2005c1fa8007004e29ac44580f905b229741fa87f7000e151c0244017800a005c00d801f001e1a1c12e820f073e055c02d4017801e0014343825d000e009c0228bdd002e39940e284de802f024485280270cd61a1c2ed803f00263c8429384fb209640dc85a81571b91001600780050aaa)))) (q (q (ReplayFast.packedGroup 6 0x2050c02f1109027e017878a813b39cc0004097a1ca0002049d0e3000102462698000811b1a5c000408b8d260002043c6910001021633f8000810700bc4a74081805e086203fc02f147901ee017895080f300bc5504077805e27f203ac02f13f501ae34a800080c700bc4d7405d805e28ea02dc40f081a0da400080dd0ff9013e7a587171ebd0046000805b0bb2000402e80070022016c26984b91d0d00467458001002239b402d804f062e134c25981030e2e05dc10f8e62802308d411c8e631a36004472e405d8002133402dc00100b63a2c34a83bb00ba018c73c81611a362dec0538e53016a02e4035817300be14e4744406b80b63a2c02e8e5d00cf15fc609406380ba448c000805b0b9a3a2a02ec00100b63a2c1dd86951cea04fc0828d1b1cf21fa45938c190861016e02e85b500b60da488a862a80b716d473c817d0276016a02ece75020e040468d805b82ae3a1a003c08900aa001c02d83671996283a02dc02f00aa001c044821900ae0b5433b8445106a2da40eb805b115e0004033804f12ce27140498b7880b7181c4e08067011e258a02bc00100ae013c50986070c06262c0908a16800f01540034059805a259a003c02f0432001c00084b70112015c0278b27142628542dc8863007204844c54057805a249a02ac317000101260178334808f00bc04f400581aa001201ec4d1000100de286912306e500b6017802d006d00e67c58a16806f00bc10c81d71ece293a017c319000100a601582b2804f041c0868da8803f007c0ae812702d6366a00fc01f1b4600fc6d74023a05e05946df401f82be058c80d401d8a36040a00dc01b003a363409f8ffa803b04140b28d9280373fd46c581611fdd00662e68000802b2c9c00040138bb20002005d02d208a05846de400980021a5c33f803a8007013c000c001000601d4005400180060004004800b008a1434043809f01c60c3404080130fe604644d180590a4a008406782592062006c0ab801480130024009c003001605fc04580670002020403540098006002c009817f073a0114286869d0012181400d830d0102008428c8119058e005408f82bb025e075c084834710f61dbc25b8b72802b000c005839d008a11d401790191b5a057c81640098016011c33a8525000605fc022830d010204640578171014a1ec43ce80088027004c00a8f4301650056001800b1e8603c416180810051004e0098047010619d429280da80270164001800b18f6016c04040059646009a001c00100060014009809f00aa16440584013800a002c0018519008a005400991bb0165004e02c85910025005600a80050006146406c8029009211ac33a82d723960d8c408856b0ace031200ac0050006016400a80191e8600a2001c001000a01640058045000604a405880b30027060c05288b880070004002805901b2002c00186751016027c014801d003e02f2001c00b0026056c23d876510321a7c35886030a26000c00d401980b22e1c1618182802b000404f8055100602c2002c019002a002c00280230c360302002c00b008a005400c842101ea00140108519006e30743288455061e176c81b403782ea002c23c811d1cfa055c0aa81471b5a3ce4760803d036203cc08986f318c63d940954019802a0a5c00540158016011400d80e501b2180c2a78005001600540598129014a006400790a106f647bc2ba8fb11fad0066606879d140100563018015061205e4023401585ae002c00790a106f647ba002c039000a002c287811b01c9001606c803900ae181c00a801900ba002c05980cf0232016c0948f6500fe13ec033800f21423114046838b000a00dc454813705c9017636d810d048d005602b82d7115e015c00c80d923921d1482e82d70c0e000404f80cf02320174086890f003600041518619002a1f6c128405d8266168a02bc083030a011a01cc0010072016402b80fd00ba021c023907d0cea0adc7f1911880bb00e402b801b01b2153c005804500b204cc310405780b2036402e805700c61c6c08c406381b2181c45584110132146483380c320e1015e0058045008e015c06786750f5a046482e88ab0d62146404c405d8f821ecc3de805901b20ebc02bc00b008a0004043804702e202ba01cc0390016011409980d88073002c022805900ae02cc02480cf0072046202bc05901b2002c02e80fb00c6015c08587a90d3e180c00d88ab003a104423940638002002c0228119019e027c085881900f2361202ec0d900ba1a645b5801a80bb2ecc00540578002002c04f80d916d6472400d87450f42493c00e40398002002c05986750162011401c85250d62205c3d981708073002c059867501b2004c01c80031f16006a01cc0b30cea036428982410d9e180c06440138016003c286805d0026144c04c86cf003f180c00d401d8282008a002c00f012e021464e805c800300040058005061a011400e868308aa007c00d804101b1007601c800100160c3406c860700ae006c455801d0822026402c812d0a3217ea02bc00b00020c3406c8045003e01060998f8a8073002c0028001008e00e475585c70746315406b80568073002c0028047000214340228083007203f4455801d01320bec057401f8016016427d801e80730b5c06c81331d32243c02c80d10035008e286800f0132048c001c099004d000600080230016) (ReplayFast.packedGroup 5 0x1d1485f80df00c200540cb87e10d82177c3e6801708d2096a00ac0050111003e0998028800b0154002801f009200f40a98035006e008a002c045007a01240078015009205cc002814d0045003e2868049092e003c00ac0210da5003600692148013002400c8c52801300240008148801b000416a8f251eca1d140218c01089a1d440d9829b01be42bc0068235121e185a004c0010012002e51480a3002a01d401e80a11436284c0398025109e023c49640098002182c024800700ee27b48e48c7b1cbe08c43a5874504860adc3df905d0c5a16d4035801316d628b411186d500fa3e44108813f0ae5001e00a803d0032021404b80a3011204cc01c8f8b0056287c0628c548003314c0098c5300aa0004003806f00d6012401140078b12314c035803b006e18341c78055000601445158009142d000662980130b1218341c78c5300aa0004001806b006e001c0288a2b001300ac00d40078b6a284c02b854d088100066298001002618341c78c5300aa001c001800b145600241bd801b893a27ba005c003041e01ac3058563199e012400d400780d6000c005400180aa314c043838f0c1a184c30a809700d600040a68153028a1fa402580cf000e3c4c7518e0301a604c2025ce5b1e1a3a746fe80f301a606c413140078b12164c0678167009e001c78880a91d4100062c4804b1ab62c5c116822f019e080400080c709b6287a028c3c709d602fa016c02d12d5012e6aa85931ab500ee3058092806b052c1b5401f82aa0052004c0ab00d6007c00440319436009403a4027821e24ba005cb5f0096002c1094023804e008c07c81671b19009e6c88ff902c24022011cd9302c63fea005c0b900aa449401180b50a5e1b4a000c0150076015405a8015017214bc018813d006a0f0c01181590212001c005853b0b6a014407c81630001008e01a80b9078203ac0558023000608ea005c00b004e36b40b38dc2804f03e40b190308047015400a80e71d5e02dc05c80ef0c5e189c04c80b500be182c0e89125028603dc023810306862db43b44011805a25a2004c009004e008a004cd9d2042053c80a40078136001c0338091002205340a88009015e021c008814b012205343f1848f012a357c788807102c203547b64067812200440a681510012021c3f180ad203a019c2478f7d012b15fc04a40ad802205441bd80ac81370244008814d02a2002423c809b015a019e0338f7c815f05340558015006d02b6048801100aa05340248ff30092402409f8d90812302b402dc0910026016a056c14d00210136042809680030134000405183020002017c02f00a1029e2598000814b07cc00040a386b6)) (q (ReplayFast.packedGroup 4 0x5c00f80a500320134015813309e201ec301881b0f7a107200cc01f010a025c0028017003e0294040802b0266006404f85a300fe2cbc003c055000d006600f8085003204d4046401f802e00840028001002e0204288805d23921d2c3a287bf20ba007c01581331f5200bc08d806280430014000808101061414087802105da024c3a2860b0b4a011a010c005010200ac000808302660fda00bc00100f20064002800100f2015403a867705aa0214040808d013a002402384b70112119428d8c5513c201b40198723102600fc636400180060e3c0008673002e01542dd89ea802f005c00086730b7616e4010800500aa279200bc055000a00a401180170ce600042dd8922802f19cc011854d004a00d403482d72392011c00b8744806b16e44f38035012e03343268187011e261201ac0010ce616e42a6802b019e03149024025800219cc2dc8013005603140124029822a16e46fa854d18f2003c176837f07061d143a6879510221f1c33980010d5a165401a802908ca237201ac2db08d21f32014c8110f8e000435685950b2e1124032821b019605ba012c8110d5d008e00085b919ba1f9c011847d00a5008e06287c70fcd0086000821f1cee486c409863d0e49007e023803b13c1006e33b8f6505aa48547928c01034a010c0d9844d0536) (q (ReplayFast.packedGroup 3 0x143038011009a007a008c699014a0044047801a8047180c002c0150f6a332c79d80550009008602d8006801f023c4c940078006001c02a800b00124852003c00f002e0034003400f80aa002400792150015003e02a800f002e04cc00680150002061c7c58993024228b2002c005141d00460028010803f0014572401b800a271a00cc00515bd002e000800a801f001400b800f00b2006402a892d001206a400d401980aa00140078059021e005c6f58030801f005c00c8005011200040088055001e00340134019800a02940448019008200b200cc017014a0014015808902660fdc7c58055001a24c200bc0050102) (ReplayFast.packedGroup 2 0x400180170006001c0108013002201540058005002a0034004809d010a022c326866902a6053400e915f17ce181c007892e8023001c00284b70972029c000810280170154008800300150046003804d00020522002c003000e0004002804d0031001600380010046)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31854 : (runProg 6 (evenMask 217) (s31854,get4 s31854 0) p31854).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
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
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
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
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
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
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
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
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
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
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h18 h20 h26 h28 h30 h31 h48 h63 h64 h76 h84 h90 h92 h93 h102 h104 h107 h120 h127 h128
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u38 := (R u102 Z1924 102)
  have u112 := (R u48 Z2454 48)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s31854 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3874,(R (R Z7782 u31 31) u104 104),(R u1 Z3 1)⟩,⟨(R u65 Z853 65),Z5444,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1860,(R Z6316 u31 31),Z1860,Z1860⟩,⟨(R Z2770 u118 118),(R (R Z6954 u18 18) u104 104),(R Z2770 u118 118),(R Z2770 u118 118)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4386 u93 93) u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1110,Z5596,Z1110,Z1110⟩,⟨Z2151,Z6510,Z2151,Z2151⟩,⟨(R u121 Z3048 121),(R Z7158 u104 104),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4695,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u92 Z1372 92),Z5830,(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨(R u62 (R u48 Z2360 48) 62),Z6723,(R u62 (R u48 Z2360 48) 62),(R u62 (R u48 Z2360 48) 62)⟩,⟨Z3430,(R Z7383 u104 104),Z3430,Z3430⟩⟩,⟨⟨Z663,Z5049,Z663,Z663⟩,⟨Z1726,Z6098,Z1726,Z1726⟩,⟨(R Z2607 u118 118),Z6831,(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3665,(R (R Z7559 u18 18) u104 104),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4054,(R Z7810 u104 104),(R u65 Z23 65)⟩,⟨Z928,(R Z5479 u107 107),Z928,Z928⟩,⟨(R u102 Z1903 102),(R Z6356 u18 18),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u120 Z2858 120),(R Z7011 u104 104),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u102 Z293 102),Z4422,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u7 Z1148 7),Z5638,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2193,(R (R Z6584 u31 31) u104 104),Z2193,Z2193⟩,⟨(R u126 Z3198 126),(R (R Z7210 u18 18) u104 104),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z484,Z4935,Z484,Z484⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),Z5978,(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨(R u63 (R u48 Z2411 48) 63),Z6748,(R u63 (R u48 Z2411 48) 63),(R u63 (R u48 Z2411 48) 63)⟩,⟨Z3501,Z7437,Z3501,Z3501⟩⟩,⟨⟨Z699,(R Z5229 u93 93),Z699,Z699⟩,⟨(R u102 Z1757 102),Z6162,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2647,Z6860,Z2647,Z2647⟩,⟨Z3733,(R Z7613 u104 104),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4195,Z7837,(R u1 Z40 1)⟩,⟨(R (R u20 (R Z996 u18 18) 20) u28 28),(R Z5522 u93 93),(R (R u20 (R Z996 u18 18) 20) u28 28),(R (R u20 (R Z996 u18 18) 20) u28 28)⟩,⟨(R u7 Z1987 7),(R Z6396 u18 18),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7059 u31 31),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z327 71),Z4506,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1206 u56 56),Z5681,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u48 Z2248 48),(R Z6636 u104 104),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3323,Z7275,Z3323,Z3323⟩⟩,⟨⟨(R u76 Z576 76),(R Z4975 u93 93),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),Z6014,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R u48 Z2472 48),Z6776,(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3534,Z7477,Z3534,Z3534⟩⟩,⟨⟨(R u71 Z740 71),(R Z5268 u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1813 u107 107),Z6212,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u20 Z2681 20),(R Z6877 u104 104),(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3782,(R Z7654 u31 31),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4316 u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1074 u93 93),(R (R Z5555 u93 93) u107 107),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R (R Z2053 u38 38) u56 56),Z6446,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u121 Z2964 121),Z7101,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4607 u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u57 Z1254 57),Z5775,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2316 u61 61),(R Z6688 u104 104),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3376,(R Z7323 u31 31),Z3376,Z3376⟩⟩,⟨⟨Z621,Z5000,Z621,Z621⟩,⟨(R u1 Z1672 1),Z6050,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2550 121),(R Z6802 u18 18),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3594,(R Z7518 u18 18),Z3594,Z3594⟩⟩,⟨⟨(R u76 Z790 76),Z5308,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1829,(R Z6260 u31 31),Z1829,Z1829⟩,⟨Z2722,Z6920,Z2722,Z2722⟩,⟨Z3833,Z7719,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3878,(R (R Z7787 u31 31) u104 104),(R u1 Z7 1)⟩,⟨Z897,Z5449,Z897,Z897⟩,⟨(R Z1867 u104 104),Z6328,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R (R Z2795 u38 38) u56 56),Z6965,(R (R Z2795 u38 38) u56 56),(R (R Z2795 u38 38) u56 56)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4392 u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1119,Z5612,Z1119,Z1119⟩,⟨(R Z2162 u58 58),Z6520,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z7164 u104 104),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z440,Z4704,Z440,Z440⟩,⟨(R u92 Z1376 92),Z5864,(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨(R u126 (R u102 Z2382 102) 126),Z6727,(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3446,Z7387,Z3446,Z3446⟩⟩,⟨⟨(R Z677 u30 30),Z5210,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1741,Z6110,Z1741,Z1741⟩,⟨Z2613,Z6835,Z2613,Z2613⟩,⟨Z3689,Z7572,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4068 u93 93),Z7820,(R u65 Z27 65)⟩,⟨(R Z964 u84 84),Z5494,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u102 Z1957 102),(R (R Z6368 u18 18) u31 31),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u120 Z2911 120),(R Z7022 u104 104),(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R u7 Z306 7),Z4452,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1165 71),Z5648,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2200,(R Z6594 u31 31),Z2200,Z2200⟩,⟨(R u126 Z3209 126),Z7224,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z512,(R Z4957 u107 107),Z512,Z512⟩,⟨(R u126 Z1542 126),Z5986,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2449 u107 107) u112 112),Z6757,(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,⟨Z3510,(R Z7457 u31 31),Z3510,Z3510⟩⟩,⟨⟨Z703,Z5237,Z703,Z703⟩,⟨Z1766,Z6174,Z1766,Z1766⟩,⟨Z2660,(R Z6864 u104 104),Z2660,Z2660⟩,⟨Z3741,(R Z7618 u104 104),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4206,(R Z7845 u104 104),(R u65 Z63 65)⟩,⟨Z1032,(R Z5527 u93 93),Z1032,Z1032⟩,⟨(R u7 Z1995 7),Z6408,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2952 121),Z7064,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4570,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1222,Z5696,Z1222,Z1222⟩,⟨Z2256,Z6650,Z2256,Z2256⟩,⟨Z3333,(R Z7285 u104 104),Z3333,Z3333⟩⟩,⟨⟨(R u76 Z583 76),(R Z4982 u107 107),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u92 Z1633 92),Z6022,(R u92 Z1633 92),(R u92 Z1633 92)⟩,⟨(R (R u48 Z2480 48) u64 64),Z6785,(R (R u48 Z2480 48) u64 64),(R (R u48 Z2480 48) u64 64)⟩,⟨Z3566,(R Z7495 u18 18),Z3566,Z3566⟩⟩,⟨⟨(R u71 Z748 71),Z5273,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1817 u107 107),Z6222,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2694,Z6881,Z2694,Z2694⟩,⟨Z3787,Z7674,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4350,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1080,(R Z5564 u93 93),Z1080,Z1080⟩,⟨(R u57 Z2093 57),Z6464,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3018,Z7121,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z363 71),(R Z4616 u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z5784,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2332,Z6698,Z2332,Z2332⟩,⟨Z3384,Z7337,Z3384,Z3384⟩⟩,⟨⟨Z638,Z5016,Z638,Z638⟩,⟨(R u65 Z1689 65),Z6060,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2563,Z6811,Z2563,Z2563⟩,⟨Z3614,(R (R Z7536 u18 18) u31 31),Z3614,Z3614⟩⟩,⟨⟨(R u76 Z801 76),(R Z5423 u93 93),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1833,Z6272,Z1833,Z1833⟩,⟨Z2731,(R Z6927 u104 104),Z2731,Z2731⟩,⟨Z3841,(R Z7723 u104 104),Z3841,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3882,(R Z7792 u31 31),(R u1 Z14 1)⟩,⟨(R Z913 u84 84),Z5465,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1871,Z6338,Z1871,Z1871⟩,⟨(R u63 Z2839 63),Z6979,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4403 u93 93),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1127 u118 118),(R Z5619 u107 107),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2173,Z6528,Z2173,Z2173⟩,⟨(R u92 Z3106 92),(R Z7179 u31 31),(R u92 Z3106 92),(R u92 Z3106 92)⟩⟩,⟨⟨(R u26 Z460 26),Z4922,(R u26 Z460 26),(R u26 Z460 26)⟩,⟨Z1393,Z5960,Z1393,Z1393⟩,⟨(R u126 (R u102 Z2394 102) 126),Z6733,(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,⟨Z3454,(R (R Z7406 u18 18) u104 104),Z3454,Z3454⟩⟩,⟨⟨Z682,Z5216,Z682,Z682⟩,⟨(R u102 Z1749 102),Z6118,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2629,(R (R Z6851 u31 31) u104 104),Z2629,Z2629⟩,⟨Z3708,(R Z7601 u31 31),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4098,Z7827,(R u65 Z31 65)⟩,⟨Z969,(R Z5509 u93 93),Z969,Z969⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),(R Z6376 u18 18),(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨(R (R u120 (R Z2929 u104 104) 120) u128 128),Z7026,(R (R u120 (R Z2929 u104 104) 120) u128 128),(R (R u120 (R Z2929 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4477 u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1172 71),Z5667,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2210,Z6604,Z2210,Z2210⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),Z7245,(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z518 u12 12),Z4962,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1585,Z5998,Z1585,Z1585⟩,⟨(R (R Z2453 u107 107) u127 127),Z6761,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3519,(R Z7463 u104 104),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z710 7),Z5243,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1773,Z6182,Z1773,Z1773⟩,⟨Z2664,(R Z6869 u104 104),Z2664,Z2664⟩,⟨Z3760,Z7622,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4221,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1049,(R Z5543 u93 93),Z1049,Z1049⟩,⟨(R u71 Z2018 71),Z6424,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2956 121),Z7076,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4584,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1229 u84 84),(R Z5755 u107 107),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u76 Z2284 76),Z6660,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3351,(R Z7298 u31 31),Z3351,Z3351⟩⟩,⟨⟨(R u92 (R u76 Z588 76) 92),Z4987,(R u92 (R u76 Z588 76) 92),(R u92 (R u76 Z588 76) 92)⟩,⟨(R u92 Z1643 92),Z6030,(R u92 Z1643 92),(R u92 Z1643 92)⟩,⟨(R u57 Z2518 57),Z6789,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3572,(R Z7501 u18 18),Z3572,Z3572⟩⟩,⟨⟨Z758,(R Z5283 u107 107),Z758,Z758⟩,⟨Z1821,Z6232,Z1821,Z1821⟩,⟨Z2700,Z6894,Z2700,Z2700⟩,⟨Z3805,Z7705,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4362,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R (R Z1098 u18 18) u30 30),(R Z5579 u93 93),(R (R Z1098 u18 18) u30 30),(R (R Z1098 u18 18) u30 30)⟩,⟨(R u121 Z2119 121),Z6480,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3022 57),(R Z7141 u31 31),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z387,Z4642,Z387,Z387⟩,⟨Z1355,(R Z5794 u107 107),Z1355,Z1355⟩,⟨Z2344,Z6708,Z2344,Z2344⟩,⟨Z3390,Z7347,Z3390,Z3390⟩⟩,⟨⟨(R Z650 u93 93),(R Z5023 u107 107),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u65 Z1698 65),Z6074,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2582 u18 18) u58 58),Z6815,(R (R Z2582 u18 18) u58 58),(R (R Z2582 u18 18) u58 58)⟩,⟨Z3619,(R Z7549 u18 18),Z3619,Z3619⟩⟩,⟨⟨(R u1 Z828 1),(R Z5429 u93 93),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1837,Z6284,Z1837,Z1837⟩,⟨(R Z2743 u61 61),(R Z6937 u31 31),(R Z2743 u61 61),(R Z2743 u61 61)⟩,⟨Z3860,(R Z7770 u31 31),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3886,Z7800,(R u65 Z19 65)⟩,⟨(R u20 Z919 20),Z5471,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1897,Z6348,Z1897,Z1897⟩,⟨(R u120 Z2852 120),(R Z7006 u31 31),(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u102 Z288 102),(R Z4413 u93 93),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u7 Z1135 7),Z5626,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2185,(R Z6574 u31 31),Z2185,Z2185⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7196,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z473,Z4929,Z473,Z473⟩,⟨(R u92 (R u76 Z1439 76) 92),Z5970,(R u92 (R u76 Z1439 76) 92),(R u92 (R u76 Z1439 76) 92)⟩,⟨(R u63 (R u48 Z2404 48) 63),Z6742,(R u63 (R u48 Z2404 48) 63),(R u63 (R u48 Z2404 48) 63)⟩,⟨Z3470,(R Z7414 u31 31),Z3470,Z3470⟩⟩,⟨⟨Z692,(R Z5223 u93 93),Z692,Z692⟩,⟨Z1753,Z6138,Z1753,Z1753⟩,⟨Z2637,(R Z6855 u31 31),Z2637,Z2637⟩,⟨Z3716,Z7606,Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z35,Z4108,(R Z7833 u104 104),Z35⟩,⟨(R u20 Z989 20),(R Z5515 u93 93),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1977,(R Z6386 u18 18),Z1977,Z1977⟩,⟨(R u57 Z2941 57),Z7046,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4495,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u20 Z1187 20),(R Z5674 u107 107),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u48 Z2243 48),Z6616,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3319,(R Z7262 u31 31),Z3319,Z3319⟩⟩,⟨⟨(R u76 Z525 76),(R (R Z4970 u93 93) u107 107),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R (R Z1603 u93 93) u127 127),Z6006,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u48 Z2461 48),Z6772,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3525,Z7471,Z3525,Z3525⟩⟩,⟨⟨(R u7 Z723 7),Z5250,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1788,Z6192,Z1788,Z1788⟩,⟨(R u20 Z2670 20),Z6873,(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3775,Z7628,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4246,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1062,(R Z5549 u93 93),Z1062,Z1062⟩,⟨(R u71 Z2023 71),Z6434,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2960 121),(R Z7084 u18 18),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4598 u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 (R u26 Z1244 26) 57),Z5762,(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2297,(R Z6678 u104 104),Z2297,Z2297⟩,⟨Z3359,Z7304,Z3359,Z3359⟩⟩,⟨⟨(R u76 Z594 76),Z4994,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1659,Z6042,Z1659,Z1659⟩,⟨(R u121 Z2542 121),(R (R Z6797 u18 18) u31 31),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3579,(R Z7510 u18 18),Z3579,Z3579⟩⟩,⟨⟨(R u48 Z778 48),Z5298,(R u48 Z778 48),(R u48 Z778 48)⟩,⟨Z1825,(R Z6240 u18 18),Z1825,Z1825⟩,⟨(R u120 Z2709 120),(R Z6908 u31 31),(R u120 Z2709 120),(R u120 Z2709 120)⟩,⟨Z3823,(R Z7713 u104 104),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z194,(R Z4376 u93 93),Z194,Z194⟩,⟨Z1104,Z5590,Z1104,Z1104⟩,⟨Z2136,Z6492,Z2136,Z2136⟩,⟨(R u57 Z3032 57),(R Z7153 u104 104),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u1 Z402 1),Z4676,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1365 u28 28),(R Z5809 u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2348,Z6715,Z2348,Z2348⟩,⟨Z3422,Z7371,Z3422,Z3422⟩⟩,⟨⟨Z654,Z5032,Z654,Z654⟩,⟨(R u65 Z1704 65),Z6088,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2589,Z6823,Z2589,Z2589⟩,⟨Z3645,(R Z7555 u18 18),Z3645,Z3645⟩⟩,⟨⟨(R u65 Z845 65),Z5435,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1848,(R Z6296 u18 18),Z1848,Z1848⟩,⟨Z2764,(R Z6947 u18 18),Z2764,Z2764⟩,⟨Z3864,(R (R Z7777 u31 31) u104 104),Z3864,Z3864⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3875,(R Z7783 u31 31),(R u1 Z4 1)⟩,⟨(R u65 Z854 65),(R Z5445 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1864,Z6318,Z1864,Z1864⟩,⟨(R u62 Z2777 62),(R Z6955 u18 18),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4387 u93 93) u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1113,(R Z5608 u107 107),Z1113,Z1113⟩,⟨(R Z2157 u58 58),Z6512,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u121 Z3059 121),Z7160,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4696,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u92 Z1373 92),Z5833,(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨(R u62 (R u48 Z2364 48) 62),Z6724,(R u62 (R u48 Z2364 48) 62),(R u62 (R u48 Z2364 48) 62)⟩,⟨Z3441,Z7384,Z3441,Z3441⟩⟩,⟨⟨Z665,Z5052,Z665,Z665⟩,⟨Z1732,Z6100,Z1732,Z1732⟩,⟨(R Z2608 u118 118),Z6832,(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3666,(R Z7561 u18 18),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4056,Z7812,(R u65 Z24 65)⟩,⟨Z943,Z5482,Z943,Z943⟩,⟨(R u102 Z1905 102),(R Z6358 u18 18),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2863,Z7016,Z2863,Z2863⟩⟩,⟨⟨Z294,(R Z4434 u107 107),Z294,Z294⟩,⟨(R u71 Z1158 71),Z5639,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2194,(R Z6586 u31 31),Z2194,Z2194⟩,⟨(R u126 Z3199 126),(R Z7211 u18 18),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4952 u93 93),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),Z5980,(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨Z2412,Z6749,Z2412,Z2412⟩,⟨Z3503,Z7438,Z3503,Z3503⟩⟩,⟨⟨Z700,(R Z5231 u93 93),Z700,Z700⟩,⟨Z1758,Z6164,Z1758,Z1758⟩,⟨Z2649,Z6861,Z2649,Z2649⟩,⟨Z3735,Z7614,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4196,Z7839,(R u1 Z42 1)⟩,⟨Z1023,(R (R Z5523 u93 93) u107 107),Z1023,Z1023⟩,⟨(R u7 Z1990 7),(R Z6398 u18 18),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2949 121),Z7061,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z328 71),Z4507,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1210,Z5685,Z1210,Z1210⟩,⟨Z2250,Z6638,Z2250,Z2250⟩,⟨Z3324,(R Z7278 u104 104),Z3324,Z3324⟩⟩,⟨⟨(R u92 (R u76 Z578 76) 92),(R Z4977 u93 93),(R u92 (R u76 Z578 76) 92),(R u92 (R u76 Z578 76) 92)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),Z6016,(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R (R u48 Z2475 48) u64 64),(R Z6779 u18 18),(R (R u48 Z2475 48) u64 64),(R (R u48 Z2475 48) u64 64)⟩,⟨Z3550,(R Z7481 u104 104),Z3550,Z3550⟩⟩,⟨⟨(R u71 Z742 71),Z5269,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1814,(R Z6214 u104 104),Z1814,Z1814⟩,⟨(R u20 Z2682 20),Z6878,(R u20 Z2682 20),(R u20 Z2682 20)⟩,⟨Z3783,(R Z7656 u31 31),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4322,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1075 u93 93),(R (R Z5557 u93 93) u107 107),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2083,Z6448,Z2083,Z2083⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7102 u104 104),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4613 u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1276 121),Z5777,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2318 u61 61),Z6690,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3378,Z7325,Z3378,Z3378⟩⟩,⟨⟨Z626,(R Z5012 u107 107),Z626,Z626⟩,⟨(R u1 Z1675 1),Z6052,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 Z2551 121),(R Z6803 u18 18),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3595,(R (R Z7532 u18 18) u31 31),Z3595,Z3595⟩⟩,⟨⟨(R u76 Z795 76),(R Z5419 u93 93),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1830,Z6264,Z1830,Z1830⟩,⟨Z2723,(R Z6923 u31 31),Z2723,Z2723⟩,⟨Z3835,Z7720,Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3879,(R (R Z7788 u31 31) u104 104),(R u1 Z10 1)⟩,⟨Z909,Z5450,Z909,Z909⟩,⟨Z1868,(R Z6330 u104 104),Z1868,Z1868⟩,⟨Z2825,(R Z6973 u31 31),Z2825,Z2825⟩⟩,⟨⟨Z247,(R Z4397 u93 93),Z247,Z247⟩,⟨(R Z1124 u118 118),Z5613,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2164,Z6522,Z2164,Z2164⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7165 u104 104),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u26 Z446 26),Z4714,(R u26 Z446 26),(R u26 Z446 26)⟩,⟨(R u92 Z1377 92),Z5954,(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨(R u126 Z2384 126),Z6728,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3447,(R Z7398 u18 18),Z3447,Z3447⟩⟩,⟨⟨(R Z678 u30 30),Z5212,(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u102 Z1743 102),Z6112,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2619,(R Z6848 u31 31),Z2619,Z2619⟩,⟨Z3691,Z7582,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4076,(R Z7823 u104 104),(R u65 Z28 65)⟩,⟨(R Z966 u84 84),Z5495,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u102 Z1959 102),(R Z6370 u18 18),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),Z7023,(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u7 Z315 7),Z4462,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1167 71),(R Z5663 u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2202,(R Z6596 u31 31),Z2202,Z2202⟩,⟨(R (R u126 (R Z3210 u118 118) 126) u128 128),Z7232,(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R u126 (R Z3210 u118 118) 126) u128 128)⟩⟩,⟨⟨(R Z514 u12 12),Z4958,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u126 Z1546 126),Z5988,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R (R Z2450 u107 107) u112 112) u127 127),Z6758,(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R (R Z2450 u107 107) u112 112) u127 127)⟩,⟨Z3512,(R Z7458 u31 31),Z3512,Z3512⟩⟩,⟨⟨Z704,Z5239,Z704,Z704⟩,⟨Z1767,Z6176,Z1767,Z1767⟩,⟨Z2661,Z6865,Z2661,Z2661⟩,⟨Z3756,Z7619,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4216,Z7849,(R u65 Z64 65)⟩,⟨Z1038,(R Z5528 u93 93),Z1038,Z1038⟩,⟨(R u7 Z1996 7),(R Z6416 u31 31),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2953 121),Z7069,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4571,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u120 Z1223 120),Z5698,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u48 Z2259 48),Z6652,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3337,Z7290,Z3337,Z3337⟩⟩,⟨⟨(R u92 (R u76 Z584 76) 92),Z4983,(R u92 (R u76 Z584 76) 92),(R u92 (R u76 Z584 76) 92)⟩,⟨(R u92 Z1637 92),Z6024,(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨Z2507,Z6786,Z2507,Z2507⟩,⟨Z3568,(R (R Z7496 u18 18) u104 104),Z3568,Z3568⟩⟩,⟨⟨(R u71 Z749 71),Z5275,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1818,Z6224,Z1818,Z1818⟩,⟨Z2695,Z6882,Z2695,Z2695⟩,⟨Z3789,Z7676,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4351,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1086,(R Z5572 u93 93),Z1086,Z1086⟩,⟨(R u57 Z2095 57),Z6472,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7122,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u71 Z365 71),Z4628,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R (R u26 (R Z1312 u18 18) 26) u28 28) u58 58),(R Z5790 u107 107),(R (R (R u26 (R Z1312 u18 18) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u18 18) 26) u28 28) u58 58)⟩,⟨Z2336,Z6700,Z2336,Z2336⟩,⟨Z3385,(R Z7338 u104 104),Z3385,Z3385⟩⟩,⟨⟨(R Z646 u93 93),Z5017,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u65 Z1692 65),(R Z6066 u31 31),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2566,Z6812,Z2566,Z2566⟩,⟨Z3615,(R (R Z7537 u18 18) u31 31),Z3615,Z3615⟩⟩,⟨⟨(R Z808 u112 112),(R Z5425 u93 93),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1834,(R Z6274 u104 104),Z1834,Z1834⟩,⟨Z2735,Z6928,Z2735,Z2735⟩,⟨Z3854,(R Z7725 u104 104),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3883,(R Z7794 u31 31),(R u1 Z15 1)⟩,⟨(R (R Z914 u84 84) u90 90),Z5467,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1893 u38 38),Z6340,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u63 Z2842 63),Z6986,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R Z271 u38 38),(R Z4404 u93 93),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R Z1128 u118 118),(R Z5620 u107 107),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2177,Z6532,Z2177,Z2177⟩,⟨(R u92 Z3107 92),Z7182,(R u92 Z3107 92),(R u92 Z3107 92)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4923 u93 93),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u92 (R u76 Z1426 76) 92),Z5962,(R u92 (R u76 Z1426 76) 92),(R u92 (R u76 Z1426 76) 92)⟩,⟨Z2401,(R Z6734 u18 18),Z2401,Z2401⟩,⟨Z3456,(R Z7407 u18 18),Z3456,Z3456⟩⟩,⟨⟨Z683,Z5217,Z683,Z683⟩,⟨(R u102 Z1750 102),Z6126,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2632,(R Z6852 u31 31),Z2632,Z2632⟩,⟨Z3710,(R Z7602 u31 31),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4100,Z7828,(R u65 Z32 65)⟩,⟨(R u20 Z976 20),(R Z5511 u93 93),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R (R (R u102 Z1974 102) u104 104) u118 118),(R Z6378 u18 18),(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R (R u102 Z1974 102) u104 104) u118 118)⟩,⟨(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),(R Z7029 u104 104),(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4478 u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1174 71),Z5668,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2212,(R Z6610 u104 104),Z2212,Z2212⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R Z7258 u31 31),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z519,Z4964,Z519,Z519⟩,⟨(R Z1600 u93 93),Z6000,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u48 Z2455 48),Z6764,(R u48 Z2455 48),(R u48 Z2455 48)⟩,⟨Z3521,Z7468,Z3521,Z3521⟩⟩,⟨⟨(R u7 Z714 7),Z5245,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1779,Z6184,Z1779,Z1779⟩,⟨Z2665,Z6870,Z2665,Z2665⟩,⟨Z3762,(R Z7623 u104 104),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4224,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1050,(R Z5545 u93 93),Z1050,Z1050⟩,⟨(R u71 Z2019 71),Z6426,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2957 121),(R Z7077 u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4590 u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1235,(R Z5756 u107 107),Z1235,Z1235⟩,⟨(R u76 Z2288 76),Z6664,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3352,Z7300,Z3352,Z3352⟩⟩,⟨⟨(R u92 (R u76 Z589 76) 92),Z4989,(R u92 (R u76 Z589 76) 92),(R u92 (R u76 Z589 76) 92)⟩,⟨(R u92 Z1644 92),Z6032,(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨(R u121 Z2535 121),Z6791,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3574,(R (R Z7503 u18 18) u31 31),Z3574,Z3574⟩⟩,⟨⟨Z772,Z5287,Z772,Z772⟩,⟨Z1822,Z6234,Z1822,Z1822⟩,⟨(R u120 Z2703 120),Z6895,(R u120 Z2703 120),(R u120 Z2703 120)⟩,⟨Z3806,Z7706,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4364,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R (R Z1101 u18 18) u30 30),(R Z5582 u93 93),(R (R Z1101 u18 18) u30 30),(R (R Z1101 u18 18) u30 30)⟩,⟨(R u121 Z2126 121),Z6484,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7145,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u1 Z389 1),Z4643,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1362 u28 28) u31 31),(R Z5802 u107 107),(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨Z2345,Z6712,Z2345,Z2345⟩,⟨Z3412,(R Z7364 u31 31),Z3412,Z3412⟩⟩,⟨⟨(R Z651 u93 93),(R Z5024 u107 107),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u65 Z1700 65),(R Z6082 u104 104),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2584 u18 18) u58 58),Z6816,(R (R Z2584 u18 18) u58 58),(R (R Z2584 u18 18) u58 58)⟩,⟨Z3620,(R Z7550 u18 18),Z3620,Z3620⟩⟩,⟨⟨(R u1 Z830 1),Z5431,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1838,Z6288,Z1838,Z1838⟩,⟨(R Z2744 u61 61),Z6939,(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3861,(R (R Z7771 u31 31) u104 104),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3923,Z7801,(R u65 Z20 65)⟩,⟨(R u20 Z921 20),(R Z5475 u107 107),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨(R u102 Z1899 102),(R Z6350 u18 18),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u120 Z2854 120),(R Z7007 u31 31),(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u102 Z289 102),(R Z4414 u93 93),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u7 Z1139 7),Z5627,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2186,(R Z6576 u31 31),Z2186,Z2186⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7199,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u76 Z477 76),Z4931,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u92 (R (R Z1442 u84 84) u90 90) 92),Z5972,(R u92 (R (R Z1442 u84 84) u90 90) 92),(R u92 (R (R Z1442 u84 84) u90 90) 92)⟩,⟨(R u63 (R u48 Z2407 48) 63),(R Z6743 u104 104),(R u63 (R u48 Z2407 48) 63),(R u63 (R u48 Z2407 48) 63)⟩,⟨Z3471,Z7416,Z3471,Z3471⟩⟩,⟨⟨Z693,(R Z5225 u93 93),Z693,Z693⟩,⟨Z1754,Z6142,Z1754,Z1754⟩,⟨Z2642,Z6856,Z2642,Z2642⟩,⟨Z3718,(R Z7607 u104 104),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4114,(R Z7834 u104 104),(R u1 Z36 1)⟩,⟨(R (R u20 (R Z991 u18 18) 20) u28 28),(R Z5516 u93 93),(R (R u20 (R Z991 u18 18) 20) u28 28),(R (R u20 (R Z991 u18 18) 20) u28 28)⟩,⟨(R u7 Z1981 7),(R Z6390 u18 18),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2945 57),Z7047,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z324 71),Z4496,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u20 Z1193 20),(R Z5675 u107 107),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2244,Z6620,Z2244,Z2244⟩,⟨Z3320,Z7265,Z3320,Z3320⟩⟩,⟨⟨Z531,(R Z4971 u93 93),Z531,Z531⟩,⟨(R Z1604 u127 127),Z6008,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u48 Z2463 48),Z6773,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3528,Z7472,Z3528,Z3528⟩⟩,⟨⟨(R u71 Z733 71),Z5252,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1790,(R Z6200 u31 31),Z1790,Z1790⟩,⟨Z2674,(R Z6874 u104 104),Z2674,Z2674⟩,⟨Z3776,Z7630,Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z87,Z4247,Z87,Z87⟩,⟨(R Z1070 u93 93),(R (R Z5551 u93 93) u107 107),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R Z2024 u104 104),Z6438,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u121 Z2961 121),(R Z7088 u18 18),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4602 u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z5764,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2304,(R Z6680 u104 104),Z2304,Z2304⟩,⟨Z3372,(R Z7308 u18 18),Z3372,Z3372⟩⟩,⟨⟨Z599,Z4996,Z599,Z599⟩,⟨(R u1 Z1663 1),Z6044,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2544 121),(R Z6799 u18 18),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3589,(R (R Z7513 u18 18) u31 31),Z3589,Z3589⟩⟩,⟨⟨(R Z779 u12 12),Z5301,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1826,Z6244,Z1826,Z1826⟩,⟨(R Z2716 u84 84),Z6911,(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3824,Z7714,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4382 u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1105,Z5592,Z1105,Z1105⟩,⟨Z2143,(R Z6500 u31 31),Z2143,Z2143⟩,⟨(R u57 Z3033 57),Z7154,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4686,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1366 u28 28) u31 31),(R Z5812 u107 107),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨(R u62 (R u48 Z2351 48) 62),Z6716,(R u62 (R u48 Z2351 48) 62),(R u62 (R u48 Z2351 48) 62)⟩,⟨Z3424,Z7377,Z3424,Z3424⟩⟩,⟨⟨Z656,Z5034,Z656,Z656⟩,⟨Z1712,Z6090,Z1712,Z1712⟩,⟨Z2590,(R Z6824 u104 104),Z2590,Z2590⟩,⟨Z3647,(R Z7556 u18 18),Z3647,Z3647⟩⟩,⟨⟨(R u65 Z847 65),Z5437,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1852,Z6300,Z1852,Z1852⟩,⟨(R Z2766 u118 118),(R (R Z6950 u18 18) u31 31),(R Z2766 u118 118),(R Z2766 u118 118)⟩,⟨Z3866,(R Z7778 u31 31),Z3866,Z3866⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3876,(R Z7785 u31 31),(R u1 Z5 1)⟩,⟨(R u65 Z856 65),Z5446,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1865 u104 104),Z6322,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u62 Z2781 62),Z6959,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4388 u93 93) u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1114,Z5609,Z1114,Z1114⟩,⟨(R Z2159 u58 58),(R Z6514 u104 104),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R (R Z3069 u107 107) u127 127),Z7162,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u65 Z431 65),Z4702,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u92 Z1374 92),Z5855,(R u92 Z1374 92),(R u92 Z1374 92)⟩,⟨(R u62 Z2367 62),Z6725,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3443,Z7385,Z3443,Z3443⟩⟩,⟨⟨(R Z675 u30 30),(R Z5208 u93 93),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u102 Z1739 102),Z6106,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R Z2611 u118 118),Z6833,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3668,(R Z7563 u18 18),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4066 u93 93),Z7813,(R u65 Z25 65)⟩,⟨Z958,Z5484,Z958,Z958⟩,⟨Z1923,(R Z6360 u18 18),Z1923,Z1923⟩,⟨Z2864,(R Z7017 u104 104),Z2864,Z2864⟩⟩,⟨⟨(R u7 Z304 7),Z4448,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1161 71),Z5643,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2196,(R Z6590 u31 31),Z2196,Z2196⟩,⟨(R u126 Z3205 126),(R Z7218 u31 31),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z493,Z4954,Z493,Z493⟩,⟨(R (R Z1472 u30 30) u61 61),Z5982,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u63 Z2413 63),Z6751,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3505,(R Z7455 u31 31),Z3505,Z3505⟩⟩,⟨⟨Z701,(R Z5233 u93 93),Z701,Z701⟩,⟨Z1762,Z6168,Z1762,Z1762⟩,⟨Z2652,Z6862,Z2652,Z2652⟩,⟨Z3737,Z7615,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4199 u93 93),(R Z7843 u104 104),(R u1 Z44 1)⟩,⟨Z1025,(R Z5524 u93 93),Z1025,Z1025⟩,⟨(R u7 Z1992 7),(R Z6400 u18 18),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2950 121),Z7062,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4508,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u120 Z1212 120),Z5693,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u48 Z2253 48),Z6642,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3326,Z7279,Z3326,Z3326⟩⟩,⟨⟨(R u92 (R u76 Z580 76) 92),Z4979,(R u92 (R u76 Z580 76) 92),(R u92 (R u76 Z580 76) 92)⟩,⟨(R (R (R Z1631 u28 28) u31 31) u64 64),Z6018,(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R (R Z1631 u28 28) u31 31) u64 64)⟩,⟨(R (R u48 Z2477 48) u64 64),Z6780,(R (R u48 Z2477 48) u64 64),(R (R u48 Z2477 48) u64 64)⟩,⟨Z3563,Z7483,Z3563,Z3563⟩⟩,⟨⟨(R u71 Z745 71),Z5271,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1815 u107 107),(R Z6216 u104 104),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u20 Z2686 20),Z6879,(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z3784,Z7661,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4330,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1076,(R Z5560 u93 93),Z1076,Z1076⟩,⟨(R u57 Z2086 57),Z6452,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7112,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4614 u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1277 121),Z5779,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2319 u61 61),Z6694,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3380,Z7326,Z3380,Z3380⟩⟩,⟨⟨Z629,Z5013,Z629,Z629⟩,⟨(R u1 Z1677 1),Z6054,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2560,(R Z6809 u31 31),Z2560,Z2560⟩,⟨Z3596,(R (R Z7533 u18 18) u31 31),Z3596,Z3596⟩⟩,⟨⟨(R u76 Z796 76),(R Z5421 u93 93),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1831,Z6266,Z1831,Z1831⟩,⟨Z2726,Z6925,Z2726,Z2726⟩,⟨Z3837,Z7721,Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3880,(R (R Z7789 u31 31) u104 104),(R u1 Z11 1)⟩,⟨(R (R Z911 u84 84) u90 90),Z5452,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1869 u104 104),(R Z6332 u104 104),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u63 Z2836 63),Z6975,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z268,(R Z4399 u93 93),Z268,Z268⟩,⟨(R Z1125 u118 118),Z5615,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2166,Z6524,Z2166,Z2166⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7166 u104 104),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u26 Z450 26),Z4715,(R u26 Z450 26),(R u26 Z450 26)⟩,⟨Z1384,Z5956,Z1384,Z1384⟩,⟨(R u126 (R u102 Z2391 102) 126),Z6731,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3451,(R Z7404 u18 18),Z3451,Z3451⟩⟩,⟨⟨Z680,(R Z5213 u107 107),Z680,Z680⟩,⟨(R u102 Z1744 102),(R Z6114 u18 18),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2620,(R Z6849 u31 31),Z2620,Z2620⟩,⟨Z3696,(R Z7598 u31 31),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4086 u107 107),(R Z7824 u104 104),(R u65 Z29 65)⟩,⟨(R Z967 u84 84),Z5499,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u102 Z1968 102),(R Z6372 u18 18),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R (R u120 (R Z2926 u118 118) 120) u128 128),Z7024,(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R u120 (R Z2926 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u7 Z316 7),Z4464,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1169 71),Z5664,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2207,(R Z6600 u31 31),Z2207,Z2207⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7241,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z515 u12 12),Z4960,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R Z1547 u90 90) u93 93),(R Z5994 u31 31),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R (R Z2451 u112 112) u127 127),(R Z6759 u104 104),(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,⟨Z3515,Z7461,Z3515,Z3515⟩⟩,⟨⟨Z705,Z5241,Z705,Z705⟩,⟨Z1768,(R Z6178 u18 18),Z1768,Z1768⟩,⟨Z2662,Z6866,Z2662,Z2662⟩,⟨Z3758,Z7620,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4219 u107 107),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1046,(R Z5530 u93 93),Z1046,Z1046⟩,⟨(R u7 Z1997 7),Z6420,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2954 121),(R Z7073 u31 31),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z333 71),Z4582,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u120 Z1224 120),Z5700,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2282,(R Z6654 u104 104),Z2282,Z2282⟩,⟨Z3339,Z7294,Z3339,Z3339⟩⟩,⟨⟨(R u92 (R u76 Z586 76) 92),Z4985,(R u92 (R u76 Z586 76) 92),(R u92 (R u76 Z586 76) 92)⟩,⟨(R u92 Z1638 92),Z6026,(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨(R u57 Z2509 57),Z6787,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3569,(R Z7497 u18 18),Z3569,Z3569⟩⟩,⟨⟨(R u71 Z751 71),(R Z5277 u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1819,Z6226,Z1819,Z1819⟩,⟨(R u120 Z2697 120),Z6888,(R u120 Z2697 120),(R u120 Z2697 120)⟩,⟨Z3801,(R Z7699 u31 31),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4352,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1092,(R Z5573 u93 93),Z1092,Z1092⟩,⟨(R u121 Z2115 121),(R Z6476 u104 104),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3020 57),(R Z7123 u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4631,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R (R u26 (R Z1314 u18 18) 26) u28 28) u30 30) u58 58),(R Z5791 u107 107),(R (R (R (R u26 (R Z1314 u18 18) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1314 u18 18) 26) u28 28) u30 30) u58 58)⟩,⟨Z2339,Z6702,Z2339,Z2339⟩,⟨Z3386,Z7340,Z3386,Z3386⟩⟩,⟨⟨Z647,Z5019,Z647,Z647⟩,⟨(R u65 Z1694 65),(R Z6068 u31 31),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2572,(R Z6813 u104 104),Z2572,Z2572⟩,⟨Z3616,(R (R Z7547 u18 18) u104 104),Z3616,Z3616⟩⟩,⟨⟨Z811,(R Z5426 u93 93),Z811,Z811⟩,⟨Z1835,(R Z6276 u104 104),Z1835,Z1835⟩,⟨(R Z2740 u61 61),Z6929,(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3858,Z7727,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3884,(R Z7798 u104 104),(R u1 Z16 1)⟩,⟨(R (R Z916 u84 84) u90 90),Z5468,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1894 u38 38),Z6342,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 Z2843 63),(R Z7002 u31 31),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R Z272 u38 38),(R Z4407 u93 93),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1129,(R Z5621 u107 107),Z1129,Z1129⟩,⟨Z2180,(R Z6570 u31 31),Z2180,Z2180⟩,⟨(R u92 Z3117 92),Z7189,(R u92 Z3117 92),(R u92 Z3117 92)⟩⟩,⟨⟨(R u76 Z467 76),Z4925,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u92 Z1427 92),Z5966,(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R u48 Z2402 48),Z6740,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3458,(R Z7408 u18 18),Z3458,Z3458⟩⟩,⟨⟨Z686,Z5218,Z686,Z686⟩,⟨(R u102 Z1751 102),Z6128,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2634,(R Z6853 u31 31),Z2634,Z2634⟩,⟨Z3713,(R Z7603 u31 31),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4103,Z7829,(R u65 Z33 65)⟩,⟨(R u20 Z977 20),(R (R Z5512 u93 93) u107 107),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R (R u102 Z1975 102) u118 118),(R Z6380 u18 18),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u57 Z2939 57),Z7031,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z320 71),Z4484,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1175 71),Z5670,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2213,(R Z6612 u104 104),Z2213,Z2213⟩,⟨Z3317,(R Z7259 u31 31),Z3317,Z3317⟩⟩,⟨⟨(R u76 Z520 76),(R Z4967 u93 93),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R (R Z1601 u93 93) u127 127),Z6002,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u48 Z2458 48),(R Z6770 u31 31),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3522,(R Z7469 u104 104),Z3522,Z3522⟩⟩,⟨⟨(R u7 Z716 7),Z5248,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1782,Z6188,Z1782,Z1782⟩,⟨Z2666,Z6871,Z2666,Z2666⟩,⟨Z3763,(R Z7625 u104 104),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4232,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1053,(R Z5546 u93 93),Z1053,Z1053⟩,⟨(R u71 Z2021 71),Z6428,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2958 121),Z7078,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4591 u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5757 u107 107),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R (R Z2289 u107 107) u112 112),Z6672,(R (R Z2289 u107 107) u112 112),(R (R Z2289 u107 107) u112 112)⟩,⟨Z3353,Z7301,Z3353,Z3353⟩⟩,⟨⟨(R u92 (R u76 Z591 76) 92),Z4992,(R u92 (R u76 Z591 76) 92),(R u92 (R u76 Z591 76) 92)⟩,⟨(R u92 Z1649 92),Z6038,(R u92 Z1649 92),(R u92 Z1649 92)⟩,⟨(R u121 Z2538 121),(R Z6793 u18 18),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3575,(R Z7506 u18 18),Z3575,Z3575⟩⟩,⟨⟨(R u48 Z773 48),Z5288,(R u48 Z773 48),(R u48 Z773 48)⟩,⟨Z1823,Z6236,Z1823,Z1823⟩,⟨(R u120 Z2704 120),(R Z6896 u104 104),(R u120 Z2704 120),(R u120 Z2704 120)⟩,⟨Z3811,(R Z7707 u104 104),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z4370 u93 93),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R (R Z1102 u18 18) u30 30),Z5588,(R (R Z1102 u18 18) u30 30),(R (R Z1102 u18 18) u30 30)⟩,⟨(R u121 Z2128 121),Z6488,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7147 u104 104),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u1 Z392 1),Z4644,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z5805 u107 107),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2346,Z6713,Z2346,Z2346⟩,⟨Z3413,(R Z7367 u31 31),Z3413,Z3413⟩⟩,⟨⟨Z652,(R Z5027 u107 107),Z652,Z652⟩,⟨(R u65 Z1701 65),(R Z6084 u104 104),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2585 u18 18) u58 58),Z6818,(R (R Z2585 u18 18) u58 58),(R (R Z2585 u18 18) u58 58)⟩,⟨Z3642,(R (R Z7552 u18 18) u104 104),Z3642,Z3642⟩⟩,⟨⟨(R u65 Z840 65),Z5433,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1846,Z6292,Z1846,Z1846⟩,⟨(R Z2745 u61 61),Z6940,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3862,(R Z7772 u31 31),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3939 u107 107),(R Z7808 u104 104),(R u65 Z21 65)⟩,⟨(R u20 Z922 20),(R Z5476 u107 107),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u102 Z1900 102),(R Z6352 u18 18),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u120 Z2855 120),(R Z7008 u31 31),(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u102 Z291 102),(R Z4415 u93 93),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u7 Z1141 7),Z5628,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2187,(R Z6578 u31 31),Z2187,Z2187⟩,⟨(R u62 Z3191 62),(R Z7208 u18 18),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u76 Z479 76),Z4932,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1464,(R Z5974 u18 18),Z1464,Z1464⟩,⟨(R u48 Z2408 48),Z6744,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3472,Z7417,Z3472,Z3472⟩⟩,⟨⟨Z695,(R (R Z5226 u93 93) u107 107),Z695,Z695⟩,⟨(R u102 Z1755 102),(R Z6150 u104 104),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2645,(R Z6858 u104 104),Z2645,Z2645⟩,⟨Z3719,Z7608,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4115,(R Z7835 u104 104),(R u1 Z37 1)⟩,⟨(R (R u20 (R Z992 u18 18) 20) u28 28),(R Z5517 u93 93),(R (R u20 (R Z992 u18 18) 20) u28 28),(R (R u20 (R Z992 u18 18) 20) u28 28)⟩,⟨(R u7 Z1984 7),(R Z6392 u18 18),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2946 57),(R Z7048 u104 104),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z325 71),Z4497,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1196,(R Z5676 u107 107),Z1196,Z1196⟩,⟨Z2245,Z6632,Z2245,Z2245⟩,⟨Z3321,(R Z7267 u104 104),Z3321,Z3321⟩⟩,⟨⟨(R Z545 u107 107),(R Z4973 u93 93),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z6010 u104 104),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u48 Z2465 48),(R Z6774 u104 104),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3530,(R Z7474 u104 104),Z3530,Z3530⟩⟩,⟨⟨(R u71 Z736 71),Z5254,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1791,Z6202,Z1791,Z1791⟩,⟨(R u20 Z2675 20),(R Z6875 u104 104),(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3778,(R Z7634 u31 31),Z3778,Z3778⟩⟩⟩,⟨⟨⟨Z88,Z4248,Z88,Z88⟩,⟨Z1072,(R (R Z5553 u93 93) u107 107),Z1072,Z1072⟩,⟨(R u48 Z2035 48),Z6440,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u121 Z2962 121),(R (R Z7090 u18 18) u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4603 u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u57 Z1248 57),Z5766,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2310,(R Z6682 u104 104),Z2310,Z2310⟩,⟨Z3373,(R Z7314 u18 18),Z3373,Z3373⟩⟩,⟨⟨Z609,Z4997,Z609,Z609⟩,⟨(R u1 Z1666 1),(R Z6046 u18 18),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2547 121),(R Z6800 u18 18),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3591,(R Z7516 u18 18),Z3591,Z3591⟩⟩,⟨⟨(R u76 Z785 76),Z5303,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1827,Z6248,Z1827,Z1827⟩,⟨Z2719,Z6917,Z2719,Z2719⟩,⟨Z3825,Z7715,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4383 u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1107,Z5593,Z1107,Z1107⟩,⟨Z2145,Z6506,Z2145,Z2145⟩,⟨(R u57 Z3034 57),Z7155,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4687,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u92 Z1368 92),Z5823,(R u92 Z1368 92),(R u92 Z1368 92)⟩,⟨(R u62 Z2354 62),Z6719,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3425,(R Z7378 u104 104),Z3425,Z3425⟩⟩,⟨⟨Z657,Z5042,Z657,Z657⟩,⟨Z1714,Z6094,Z1714,Z1714⟩,⟨Z2596,Z6825,Z2596,Z2596⟩,⟨Z3651,(R (R Z7557 u18 18) u104 104),Z3651,Z3651⟩⟩,⟨⟨(R u65 Z849 65),Z5438,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1854,Z6304,Z1854,Z1854⟩,⟨(R Z2767 u118 118),(R Z6952 u18 18),(R Z2767 u118 118),(R Z2767 u118 118)⟩,⟨Z3868,(R Z7779 u31 31),Z3868,Z3868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3877,(R Z7786 u31 31),(R u1 Z6 1)⟩,⟨Z859,Z5448,Z859,Z859⟩,⟨(R Z1866 u104 104),Z6324,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u62 Z2790 62),(R Z6962 u31 31),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4391 u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1116,Z5611,Z1116,Z1116⟩,⟨(R Z2161 u58 58),(R Z6516 u104 104),(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨Z3071,(R Z7163 u104 104),Z3071,Z3071⟩⟩,⟨⟨Z436,Z4703,Z436,Z436⟩,⟨(R u92 Z1375 92),Z5858,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R u126 Z2380 126),(R Z6726 u104 104),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3445,Z7386,Z3445,Z3445⟩⟩,⟨⟨(R Z676 u30 30),Z5209,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1740,Z6108,Z1740,Z1740⟩,⟨(R Z2612 u118 118),(R Z6834 u104 104),(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3670,(R Z7564 u18 18),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4067 u93 93),(R Z7818 u104 104),(R u65 Z26 65)⟩,⟨Z961,Z5486,Z961,Z961⟩,⟨(R u102 Z1955 102),(R (R Z6366 u18 18) u31 31),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R Z2877 u127 127),Z7019,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u7 Z305 7),Z4451,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1163 71),Z5645,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2198,(R Z6592 u31 31),Z2198,Z2198⟩,⟨(R u126 Z3206 126),Z7221,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z509,Z4956,Z509,Z509⟩,⟨(R u126 Z1541 126),Z5984,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R (R Z2448 u107 107) u112 112) u127 127),Z6756,(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R (R Z2448 u107 107) u112 112) u127 127)⟩,⟨Z3509,(R (R Z7456 u31 31) u104 104),Z3509,Z3509⟩⟩,⟨⟨Z702,Z5235,Z702,Z702⟩,⟨Z1765,Z6172,Z1765,Z1765⟩,⟨Z2658,Z6863,Z2658,Z2658⟩,⟨Z3739,Z7616,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4200 u93 93),(R Z7844 u104 104),(R u65 Z62 65)⟩,⟨Z1028,(R Z5526 u93 93),Z1028,Z1028⟩,⟨(R u7 Z1993 7),Z6404,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2951 121),(R Z7063 u104 104),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4554 u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u120 Z1217 120),Z5694,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u48 Z2254 48),Z6644,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3328,(R Z7283 u104 104),Z3328,Z3328⟩⟩,⟨⟨(R u92 (R u76 Z582 76) 92),Z4981,(R u92 (R u76 Z582 76) 92),(R u92 (R u76 Z582 76) 92)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6020,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R u48 Z2479 48) u64 64),Z6782,(R (R u48 Z2479 48) u64 64),(R (R u48 Z2479 48) u64 64)⟩,⟨Z3564,(R Z7489 u18 18),Z3564,Z3564⟩⟩,⟨⟨(R u71 Z746 71),Z5272,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1816 u107 107),Z6218,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u120 Z2693 120),Z6880,(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3786,(R Z7673 u104 104),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4334 u107 107),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1079,(R Z5562 u93 93),Z1079,Z1079⟩,⟨(R u57 Z2089 57),(R Z6460 u31 31),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7115,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4615 u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R (R u26 (R Z1310 u18 18) 26) u28 28) u30 30) u58 58),Z5781,(R (R (R (R u26 (R Z1310 u18 18) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u18 18) 26) u28 28) u30 30) u58 58)⟩,⟨(R Z2320 u61 61),Z6696,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3382,(R Z7334 u31 31),Z3382,Z3382⟩⟩,⟨⟨Z632,Z5015,Z632,Z632⟩,⟨(R u1 Z1678 1),Z6056,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2561,Z6810,Z2561,Z2561⟩,⟨Z3613,(R (R Z7535 u18 18) u31 31),Z3613,Z3613⟩⟩,⟨⟨Z798,(R (R Z5422 u93 93) u107 107),Z798,Z798⟩,⟨Z1832,Z6268,Z1832,Z1832⟩,⟨Z2729,Z6926,Z2729,Z2729⟩,⟨Z3840,Z7722,Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3881,(R Z7791 u31 31),(R u1 Z12 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5464 u107 107),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1870 u104 104),Z6334,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2837,Z6976,Z2837,Z2837⟩⟩,⟨⟨(R Z269 u38 38),(R Z4400 u93 93),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1126 u118 118),(R Z5617 u107 107),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2171,Z6526,Z2171,Z2171⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z7170,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u26 Z459 26),Z4716,(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1385,Z5958,Z1385,Z1385⟩,⟨(R u126 Z2393 126),Z6732,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3452,(R Z7405 u18 18),Z3452,Z3452⟩⟩,⟨⟨Z681,Z5214,Z681,Z681⟩,⟨Z1746,(R Z6116 u18 18),Z1746,Z1746⟩,⟨Z2623,(R Z6850 u31 31),Z2623,Z2623⟩,⟨Z3707,(R Z7599 u31 31),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4087 u107 107),(R Z7825 u104 104),(R u65 Z30 65)⟩,⟨(R Z968 u84 84),Z5501,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R (R u102 Z1971 102) u104 104) u118 118),(R Z6374 u18 18),(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R (R u102 Z1971 102) u104 104) u118 118)⟩,⟨(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),Z7025,(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u7 Z317 7),Z4474,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1171 71),Z5666,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2209,Z6602,Z2209,Z2209⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),Z7242,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z517 u12 12),Z4961,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1584,(R Z5996 u31 31),Z1584,Z1584⟩,⟨(R (R (R Z2452 u107 107) u112 112) u127 127),Z6760,(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R (R Z2452 u107 107) u112 112) u127 127)⟩,⟨Z3517,Z7462,Z3517,Z3517⟩⟩,⟨⟨(R u7 Z707 7),Z5242,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1770,(R Z6180 u18 18),Z1770,Z1770⟩,⟨Z2663,Z6867,Z2663,Z2663⟩,⟨Z3759,Z7621,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4220 u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1047,(R (R Z5542 u93 93) u107 107),Z1047,Z1047⟩,⟨(R u71 Z2016 71),Z6422,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2955 121),Z7075,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z334,Z4583,Z334,Z334⟩,⟨(R u120 Z1228 120),Z5703,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u76 Z2283 76),(R Z6656 u104 104),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3341,Z7295,Z3341,Z3341⟩⟩,⟨⟨(R u76 Z587 76),Z4986,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1640,Z6028,Z1640,Z1640⟩,⟨(R u57 Z2512 57),(R Z6788 u104 104),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3570,(R Z7498 u18 18),Z3570,Z3570⟩⟩,⟨⟨Z754,(R Z5280 u107 107),Z754,Z754⟩,⟨Z1820,Z6228,Z1820,Z1820⟩,⟨(R u120 Z2698 120),(R Z6892 u31 31),(R u120 Z2698 120),(R u120 Z2698 120)⟩,⟨Z3803,(R Z7701 u31 31),Z3803,Z3803⟩⟩⟩,⟨⟨⟨Z141,Z4361,Z141,Z141⟩,⟨(R (R Z1097 u18 18) u30 30),(R Z5575 u93 93),(R (R Z1097 u18 18) u30 30),(R (R Z1097 u18 18) u30 30)⟩,⟨(R u121 Z2117 121),Z6478,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3021 57),(R Z7139 u31 31),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z368 71),Z4636,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1341,(R Z5792 u107 107),Z1341,Z1341⟩,⟨Z2342,Z6704,Z2342,Z2342⟩,⟨Z3388,Z7346,Z3388,Z3388⟩⟩,⟨⟨(R Z649 u93 93),(R Z5021 u107 107),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u65 Z1695 65),Z6070,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2581 u58 58),Z6814,(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3618,(R Z7548 u18 18),Z3618,Z3618⟩⟩,⟨⟨(R u1 Z823 1),(R Z5427 u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1836,Z6280,Z1836,Z1836⟩,⟨(R Z2741 u61 61),Z6933,(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3859,(R Z7769 u31 31),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3885,Z7799,(R u1 Z18 1)⟩,⟨Z917,Z5469,Z917,Z917⟩,⟨(R Z1895 u38 38),Z6344,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R Z2848 u56 56),(R Z7003 u31 31),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z287,(R Z4408 u93 93),Z287,Z287⟩,⟨(R u7 Z1132 7),(R Z5623 u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2183,(R Z6572 u31 31),Z2183,Z2183⟩,⟨(R Z3118 u128 128),Z7195,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u76 Z470 76),Z4927,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u92 (R u76 Z1430 76) 92),Z5968,(R u92 (R u76 Z1430 76) 92),(R u92 (R u76 Z1430 76) 92)⟩,⟨(R u48 Z2403 48),Z6741,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3469,(R Z7409 u18 18),Z3469,Z3469⟩⟩,⟨⟨Z687,Z5220,Z687,Z687⟩,⟨Z1752,(R Z6136 u31 31),Z1752,Z1752⟩,⟨Z2635,(R Z6854 u31 31),Z2635,Z2635⟩,⟨Z3715,Z7605,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4106,Z7830,(R u65 Z34 65)⟩,⟨(R u20 Z980 20),(R Z5513 u93 93),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R Z6382 u18 18) u104 104),(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118)⟩,⟨(R u57 Z2940 57),Z7033,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z321 71),Z4494,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1182,(R Z5672 u107 107),Z1182,Z1182⟩,⟨Z2242,Z6614,Z2242,Z2242⟩,⟨Z3318,(R Z7261 u31 31),Z3318,Z3318⟩⟩,⟨⟨(R u76 Z522 76),(R Z4969 u93 93),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R Z1602 u93 93) u127 127),Z6004,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u48 Z2459 48),Z6771,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3524,Z7470,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z720 7),(R Z5249 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1787,Z6190,Z1787,Z1787⟩,⟨Z2668,Z6872,Z2668,Z2668⟩,⟨Z3764,Z7627,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4235,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1056,(R Z5547 u93 93),Z1056,Z1056⟩,⟨(R u71 Z2022 71),(R Z6432 u104 104),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2959 121),(R Z7082 u18 18),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4592 u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5759 u107 107),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2295,(R Z6674 u104 104),Z2295,Z2295⟩,⟨Z3355,Z7303,Z3355,Z3355⟩⟩,⟨⟨(R u92 (R u76 Z592 76) 92),(R Z4993 u107 107),(R u92 (R u76 Z592 76) 92),(R u92 (R u76 Z592 76) 92)⟩,⟨(R Z1656 u128 128),Z6040,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u121 Z2541 121),(R Z6794 u18 18),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3577,(R Z7508 u18 18),Z3577,Z3577⟩⟩,⟨⟨(R u48 Z774 48),Z5290,(R u48 Z774 48),(R u48 Z774 48)⟩,⟨Z1824,(R Z6238 u18 18),Z1824,Z1824⟩,⟨Z2706,Z6897,Z2706,Z2706⟩,⟨Z3817,Z7712,Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4371 u93 93),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1103,(R Z5589 u107 107),Z1103,Z1103⟩,⟨(R Z2131 u107 107),Z6490,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7152,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u1 Z398 1),Z4675,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5807 u107 107),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2347,Z6714,Z2347,Z2347⟩,⟨Z3415,Z7370,Z3415,Z3415⟩⟩,⟨⟨Z653,Z5030,Z653,Z653⟩,⟨(R u65 Z1703 65),Z6086,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2586 u18 18) u58 58),(R Z6820 u31 31),(R (R Z2586 u18 18) u58 58),(R (R Z2586 u18 18) u58 58)⟩,⟨Z3644,(R Z7553 u18 18),Z3644,Z3644⟩⟩,⟨⟨(R u65 Z843 65),(R Z5434 u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1847,(R Z6294 u18 18),Z1847,Z1847⟩,⟨Z2761,Z6942,Z2761,Z2761⟩,⟨Z3863,(R Z7776 u31 31),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3967,(R Z7809 u104 104),(R u65 Z22 65)⟩,⟨(R u20 Z926 20),(R Z5477 u107 107),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u102 Z1902 102),(R Z6354 u18 18),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u120 Z2857 120),Z7010,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u102 Z292 102),(R Z4416 u93 93),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u7 Z1145 7),Z5630,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2188,(R Z6580 u31 31),Z2188,Z2188⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R Z7209 u18 18),(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u76 Z481 76),Z4933,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),(R Z5976 u18 18),(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨(R u63 (R u48 Z2409 48) 63),Z6745,(R u63 (R u48 Z2409 48) 63),(R u63 (R u48 Z2409 48) 63)⟩,⟨Z3500,Z7428,Z3500,Z3500⟩⟩,⟨⟨Z696,(R Z5227 u93 93),Z696,Z696⟩,⟨(R u102 Z1756 102),Z6154,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2646,Z6859,Z2646,Z2646⟩,⟨Z3722,Z7612,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4116,(R Z7836 u104 104),(R u1 Z39 1)⟩,⟨(R (R u20 (R Z994 u18 18) 20) u28 28),(R Z5519 u93 93),(R (R u20 (R Z994 u18 18) 20) u28 28),(R (R u20 (R Z994 u18 18) 20) u28 28)⟩,⟨(R u7 Z1986 7),(R Z6394 u18 18),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2947 57),Z7055,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4498,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u20 Z1199 20),(R Z5678 u107 107),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u48 Z2247 48),(R Z6634 u104 104),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3322,(R Z7273 u104 104),Z3322,Z3322⟩⟩,⟨⟨(R u92 (R u76 Z575 76) 92),(R Z4974 u93 93),(R u92 (R u76 Z575 76) 92),(R u92 (R u76 Z575 76) 92)⟩,⟨Z1606,(R Z6012 u104 104),Z1606,Z1606⟩,⟨(R u48 Z2469 48),Z6775,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3531,Z7476,Z3531,Z3531⟩⟩,⟨⟨(R u71 Z739 71),Z5256,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1794,Z6206,Z1794,Z1794⟩,⟨(R u20 Z2676 20),(R Z6876 u104 104),(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3780,Z7637,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4315 u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1073 u93 93),(R (R Z5554 u93 93) u107 107),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u48 Z2048 48),Z6444,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u121 Z2963 121),Z7100,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4604 u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1253 57),Z5774,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2313,(R Z6684 u104 104),Z2313,Z2313⟩,⟨Z3375,(R Z7316 u18 18),Z3375,Z3375⟩⟩,⟨⟨Z620,Z4998,Z620,Z620⟩,⟨(R u1 Z1668 1),(R Z6048 u18 18),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u121 Z2548 121),(R (R Z6801 u18 18) u104 104),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3593,(R (R Z7517 u18 18) u104 104),Z3593,Z3593⟩⟩,⟨⟨Z787,Z5305,Z787,Z787⟩,⟨Z1828,Z6252,Z1828,Z1828⟩,⟨Z2720,Z6919,Z2720,Z2720⟩,⟨Z3830,(R Z7718 u104 104),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4384 u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1108,Z5594,Z1108,Z1108⟩,⟨Z2149,Z6508,Z2149,Z2149⟩,⟨(R u121 Z3046 121),Z7156,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4688,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u92 Z1370 92),Z5826,(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨(R u62 Z2358 62),(R Z6722 u31 31),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3427,Z7380,Z3427,Z3427⟩⟩,⟨⟨Z661,Z5043,Z661,Z661⟩,⟨Z1720,Z6096,Z1720,Z1720⟩,⟨Z2602,Z6826,Z2602,Z2602⟩,⟨Z3663,(R (R Z7558 u18 18) u104 104),Z3663,Z3663⟩⟩,⟨⟨(R u65 Z851 65),Z5441,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1858,Z6308,Z1858,Z1858⟩,⟨(R Z2769 u118 118),(R Z6953 u18 18),(R Z2769 u118 118),(R Z2769 u118 118)⟩,⟨Z3873,(R Z7780 u31 31),Z3873,Z3873⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31854 ok31854)
