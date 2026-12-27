import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H2_R1_H3_R1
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
private def s36927 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 119852807651339) (lf 909828290939273254) (lf 90117)) (node (lf 127005875298467) (lf 1035927976699035702) (lf 127005875298467) (lf 127005875298467)) (node (lf 102762974726248130400632852) (lf 1130511269750145062) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9187586568371679461560) (lf 7305658327697637818380) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1663115) (lf 1026940570868416602) (lf 8781650074967428808752) (lf 1663115)) (node (lf 16040452263) (lf 1117018059967332424) (lf 16040452263) (lf 16040452263)) (node (lf 14832853149) (lf 1103500669518282826) (lf 14832853149) (lf 14832853149)) (node (lf 3522845) (lf 8560036929110215540756) (lf 3522845) (lf 3522845))) (node (node (lf 12282224791) (lf 1116978477548503068) (lf 12282224791) (lf 12282224791)) (node (lf 12684992669) (lf 1130514566271811592) (lf 12684992669) (lf 12684992669)) (node (lf 61029808136231) (lf 7305604282303086018568) (lf 61029808136231) (lf 61029808136231)) (node (lf 3293515) (lf 972881983183716374) (lf 3293515) (lf 3293515))) (node (node (lf 6936696433977169445004) (lf 8486484153190006341676) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 47834057990211) (lf 1103500666028621846) (lf 47834057990211) (lf 47834057990211)) (node (lf 16040911023) (lf 1071961174046523400) (lf 16040911023) (lf 16040911023)) (node (lf 3473789) (lf 7305793446681575456800) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1204359) (lf 981884783653765174) (lf 7453376409769309945894) (lf 1204359)) (node (lf 3154485291) (lf 8486529194683838267446) (lf 3154485291) (lf 3154485291)) (node (lf 48934106488855) (lf 1130511270018580522) (lf 48934106488855) (lf 48934106488855)) (node (lf 25636487262) (lf 891813890684928012) (lf 25636487262) (lf 25636487262))) (node (node (lf 647199) (lf 1053968765970890854) (lf 999907981276201030) (lf 647199)) (node (lf 3691421747) (lf 9150621005030519259220) (lf 3691421747) (lf 3691421747)) (node (lf 6376104025) (lf 5903588682303826657288) (lf 6376104025) (lf 6376104025)) (node (lf 3260715) (lf 1044936278552674324) (lf 3260715) (lf 3260715))) (node (node (lf 14563844233) (lf 8486529180390187106332) (lf 14563844233) (lf 14563844233)) (node (lf 106115691421857) (lf 134701181403148) (lf 106115691421857) (lf 106115691421857)) (node (lf 1908841) (lf 747687707224096776) (lf 1908841) (lf 1908841)) (node (lf 3490139) (lf 7969714100451206758426) (lf 3490139) (lf 3490139))) (node (node (lf 14966595743) (lf 1116992771199516724) (lf 14966595743) (lf 14966595743)) (node (lf 57729259986953) (lf 1130511268944838682) (lf 57729259986953) (lf 57729259986953)) (node (lf 2007267) (lf 8781623031379431981064) (lf 2007267) (lf 2007267)) (node (lf 819740903416971292) (lf 1071947981786038310) (lf 819740903416971292) (lf 819740903416971292)))) (node (node (node (lf 9463472261) (lf 119852807815179) (lf 972878685991010346) (lf 9463472261)) (node (lf 1351139265060642858) (lf 9150539929242110165056) (lf 1351139265060642858) (lf 1351139265060642858)) (node (lf 66526426882121) (lf 1130522265537675312) (lf 66526426882121) (lf 66526426882121)) (node (lf 3227913) (lf 8560199054298754662412) (lf 3227913) (lf 3227913))) (node (node (lf 1543675923) (lf 864776894657495068) (lf 1044943977952641094) (lf 1543675923)) (node (lf 1396146124410372118) (lf 8634112179761805312100) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 15369789635) (lf 5903624711100845686792) (lf 15369789635) (lf 15369789635)) (node (lf 3408183) (lf 855768601662275606) (lf 3408183) (lf 3408183))) (node (node (lf 6107127827) (lf 7822239236948668891180) (lf 6107127827) (lf 6107127827)) (node (lf 6644342851) (lf 1103509461450686476) (lf 6644342851) (lf 6644342851)) (node (lf 1925227) (lf 7453232278088559411208) (lf 1925227) (lf 1925227)) (node (lf 3424615) (lf 891817190159335450) (lf 3424615) (lf 3424615))) (node (node (lf 12953329823) (lf 116554004594740) (lf 12953329823) (lf 12953329823)) (node (lf 15772377291) (lf 1130512368859136032) (lf 15772377291) (lf 15772377291)) (node (lf 958549) (lf 8559964867118130970636) (lf 958549) (lf 958549)) (node (lf 1053928084040663068) (lf 108864000524358) (lf 1053928084040663068) (lf 1053928084040663068)))) (node (node (node (lf 1237127) (lf 1053958870366240852) (lf 1044939578966605872) (lf 1237127)) (node (lf 846773498580074636) (lf 981901273039798344) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 122610245001371) (lf 138001864179780) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227925) (lf 7969687075554907602964) (lf 3227925) (lf 3227925))) (node (node (lf 10182981046450943836164) (lf 8633895967397272535068) (lf 8560262136579375169606) (lf 10182981046450943836164)) (node (lf 9076653869361651925142) (lf 134701181370376) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 13134604257418382426180) (lf 6493929528659879837704) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3547567) (lf 7305658333195195957270) (lf 3547567) (lf 3547567))) (node (node (lf 10478164982626875817996) (lf 94563771940908) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 11953868501719538221060) (lf 1103509461987557396) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1126029114627145898) (lf 7453277314084833198088) (lf 1126029114627145898) (lf 1126029114627145898)) (node (lf 3506547) (lf 7231871362397781671968) (lf 3506547) (lf 3506547))) (node (node (lf 125905692565667) (lf 1053967664244621364) (lf 125905692565667) (lf 125905692565667)) (node (lf 1728595) (lf 134703329083460) (lf 1728595) (lf 1728595)) (node (lf 16712130791) (lf 7305631306099873546252) (lf 16712130791) (lf 16712130791)) (node (lf 1053936880133685292) (lf 1044946175231066186) (lf 1053936880133685292) (lf 1053936880133685292))))) (node (node (node (node (lf 548871) (lf 126450682724363) (lf 1071957877524906022) (lf 548871)) (node (lf 1035927981061849222) (lf 8043735279319965663286) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 119311307530389) (lf 1103492970520854566) (lf 119311307530389) (lf 119311307530389)) (node (lf 958573) (lf 8781397853597086302220) (lf 958573) (lf 958573))) (node (node (lf 9887652990688889487364) (lf 1035947770391609434) (lf 118760007991384) (lf 9887652990688889487364)) (node (lf 35737416622125) (lf 981901273039814740) (lf 35737416622125) (lf 35737416622125)) (node (lf 1826911) (lf 1130534361910591562) (lf 1826911) (lf 1826911)) (node (lf 3277089) (lf 7453250299084138692628) (lf 3277089) (lf 3277089))) (node (node (lf 12416376981) (lf 8486457122796149047324) (lf 12416376981) (lf 12416376981)) (node (lf 864796144030826654) (lf 1103503963624030216) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 128108608643239) (lf 738678308946051080) (lf 128108608643239) (lf 128108608643239)) (node (lf 3424597) (lf 8560172038198548529174) (lf 3424597) (lf 3424597))) (node (node (lf 8117414155484147122316) (lf 9150611975841031946284) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 98531217821732469624815622) (lf 1130531059885998102) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1958065) (lf 8191237149027105013768) (lf 1958065) (lf 1958065)) (node (lf 3383707) (lf 8560181050895361425440) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1335435) (lf 1035927979182309430) (lf 7969903258232626429990) (lf 1335435)) (node (lf 58827026554915) (lf 954868679756546112) (lf 58827026554915) (lf 58827026554915)) (node (lf 52232641372183) (lf 1130522265135022122) (lf 52232641372183) (lf 52232641372183)) (node (lf 3219847) (lf 891817189219811340) (lf 3219847) (lf 3219847))) (node (node (lf 1433739) (lf 1117021358502264843) (lf 1044946176573243466) (lf 1433739)) (node (lf 450611) (lf 1053962166686400598) (lf 450611) (lf 450611)) (node (lf 193520355475544) (lf 6493884492663606050824) (lf 193520355475544) (lf 193520355475544)) (node (lf 3440941) (lf 7305793440084505690132) (lf 3440941) (lf 3440941))) (node (node (lf 14564139169) (lf 819749693805723692) (lf 14564139169) (lf 14564139169)) (node (lf 106115557171377) (lf 1130500272888872972) (lf 106115557171377) (lf 106115557171377)) (node (lf 66527500755017) (lf 104464611606536) (lf 66527500755017) (lf 66527500755017)) (node (lf 3408225) (lf 828753601236353050) (lf 3408225) (lf 3408225))) (node (node (lf 12819095703) (lf 981890277923356724) (lf 12819095703) (lf 12819095703)) (node (lf 57730333745161) (lf 1130525562596212762) (lf 57730333745161) (lf 57730333745161)) (node (lf 2023651) (lf 6124985642184786214924) (lf 2023651) (lf 2023651)) (node (lf 85770967367708) (lf 909820594223661098) (lf 85770967367708) (lf 85770967367708)))) (node (node (node (lf 10000375941) (lf 126450682888203) (lf 8191264189316566958122) (lf 10000375941)) (node (lf 97318390292621) (lf 1053947873035206720) (lf 97318390292621) (lf 97318390292621)) (node (lf 8120901705) (lf 16845881528) (lf 8120901705) (lf 8120901705)) (node (lf 3195149) (lf 8781623033578455236620) (lf 3195149) (lf 3195149))) (node (node (lf 10134659219) (lf 981870486713958428) (lf 1044953873557291096) (lf 10134659219)) (node (lf 1396180759362191382) (lf 138000521404464) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 15504007331) (lf 7231790284410349322248) (lf 15504007331) (lf 15504007331)) (node (lf 3359035) (lf 828750302432985110) (lf 3359035) (lf 3359035))) (node (node (lf 711654513434574986) (lf 8486322023603420708908) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 13356277955) (lf 1103466581033435156) (lf 13356277955) (lf 13356277955)) (node (lf 59930565173323) (lf 8781397851398063046664) (lf 59930565173323) (lf 59930565173323)) (node (lf 3441003) (lf 7305793443383040573466) (lf 3441003) (lf 3441003))) (node (node (lf 2886000675) (lf 1053958868151468084) (lf 2886000675) (lf 2886000675)) (node (lf 1663117) (lf 1103509462792863776) (lf 1663117) (lf 1663117)) (node (lf 2007253) (lf 6272586616372495335436) (lf 2007253) (lf 2007253)) (node (lf 94561490010123) (lf 127555698196584) (lf 94561490010123) (lf 94561490010123)))) (node (node (node (lf 4899020805) (lf 119855827861590) (lf 8560172052492199690288) (lf 4899020805)) (node (lf 7449485359) (lf 1117009263874179144) (lf 7449485359) (lf 7449485359)) (node (lf 9224371956933029609626) (lf 138004280098920) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3277079) (lf 7231844334202947633172) (lf 3277079) (lf 3277079))) (node (node (lf 117108525670547) (lf 864776896133988380) (lf 8781695125257353756746) (lf 117108525670547)) (node (lf 12953526455) (lf 1130494775062216712) (lf 12953526455) (lf 12953526455)) (node (lf 125909316706469) (lf 7453160220494521352200) (lf 125909316706469) (lf 125909316706469)) (node (lf 3227975) (lf 8560036930209727168534) (lf 3227975) (lf 3227975))) (node (node (lf 88521223397517) (lf 1053936877918814252) (lf 88521223397517) (lf 88521223397517)) (node (lf 15369543875) (lf 137999716368406) (lf 15369543875) (lf 15369543875)) (node (lf 7315693613) (lf 891813890416492552) (lf 7315693613) (lf 7315693613)) (node (lf 3408249) (lf 8560036935707285307424) (lf 3408249) (lf 3408249))) (node (node (lf 1026915284114751620) (lf 1117021358502264884) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5704933395) (lf 134704671260760) (lf 5704933395) (lf 5704933395)) (node (lf 2039929) (lf 747687707492532236) (lf 2039929) (lf 2039929)) (node (lf 100059182432267) (lf 1071984265669754984) (lf 100059182432267) (lf 100059182432267))))) (node (node (node (node (lf 548883) (lf 136347495333899) (lf 999903582021730342) (lf 548883)) (node (lf 7046832167) (lf 9150539923744552026166) (lf 7046832167) (lf 7046832167)) (node (lf 9003002018649834406084) (lf 1130525563401519142) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2056381) (lf 8191120057635816423436) (lf 2056381) (lf 2056381))) (node (node (lf 10537246853) (lf 1117012563684425818) (lf 891820490707484740) (lf 10537246853)) (node (lf 35737416605713) (lf 8412697198885266473044) (lf 35737416605713) (lf 35737416605713)) (node (lf 778327) (lf 1130534362850115672) (lf 778327) (lf 778327)) (node (lf 3309863) (lf 7305703368091958116372) (lf 3309863) (lf 3309863))) (node (node (lf 14563942551) (lf 1026906483659030556) (lf 14563942551) (lf 14563942551)) (node (lf 864796144030826654) (lf 1103512759717183496) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 128108608413863) (lf 855771899257683976) (lf 128108608413863) (lf 128108608413863)) (node (lf 3359063) (lf 8560262110191096102934) (lf 3359063) (lf 3359063))) (node (node (lf 2214846487) (lf 864791188308672564) (lf 2214846487) (lf 2214846487)) (node (lf 126457193447558) (lf 137999716401178) (lf 126457193447558) (lf 126457193447558)) (node (lf 974931) (lf 7969885227341442498568) (lf 974931) (lf 974931)) (node (lf 3506559) (lf 792724804888559654) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1597603) (lf 105562176667712) (lf 8191327237512327004198) (lf 1597603)) (node (lf 783720904639398026) (lf 1035933474257174592) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 103367511405016791359471638) (lf 1130534359763107882) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3285391) (lf 1071961174314958860) (lf 3285391) (lf 3285391))) (node (node (lf 95668115947654) (lf 774704902646890524) (lf 1044957171689521246) (lf 95668115947654)) (node (lf 12282388643) (lf 1053968763756265558) (lf 12282388643) (lf 12282388643)) (node (lf 193520221224992) (lf 7305541231908302716936) (lf 193520221224992) (lf 193520221224992)) (node (lf 3309873) (lf 7969885233938512265236) (lf 3309873) (lf 3309873))) (node (node (lf 972878685320429716) (lf 94563771777068) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 869299194305118368) (lf 138001461116940) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 8121032805) (lf 999889286357303304) (lf 8121032805) (lf 8121032805)) (node (lf 3539297) (lf 7453250302382673575962) (lf 3539297) (lf 3539297))) (node (node (lf 1318945) (lf 1116998268757737524) (lf 1318945) (lf 1318945)) (node (lf 12101532535098123517960) (lf 137999716450336) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 2056403) (lf 7305577262904345001996) (lf 2056403) (lf 2056403)) (node (lf 981870490002604060) (lf 104465417142320) (lf 981870490002604060) (lf 981870490002604060)))) (node (node (node (lf 13221666949) (lf 136348770959432) (lf 882806693846089776) (lf 13221666949)) (node (lf 103915728511141) (lf 8634058116775067467840) (lf 103915728511141) (lf 103915728511141)) (node (lf 1794139) (lf 134703731900490) (lf 1794139) (lf 1794139)) (node (lf 3162383) (lf 6124994653782087483412) (lf 3162383) (lf 3162383))) (node (node (lf 10403111059) (lf 1116978477548339228) (lf 7969885260326791331908) (lf 10403111059)) (node (lf 101717107859607) (lf 1103463281693196296) (lf 101717107859607) (lf 101717107859607)) (node (lf 1876069) (lf 8191020976244990836744) (lf 1876069) (lf 1876069)) (node (lf 3506491) (lf 8560009908611962896406) (lf 3506491) (lf 3506491))) (node (node (lf 981871590588432522) (lf 7822284272944942678060) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 13624729795) (lf 1130494775867523092) (lf 13624729795) (lf 13624729795)) (node (lf 13355938164705535475754) (lf 7305676339897124077576) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3285391) (lf 792723705108496416) (lf 3285391) (lf 3285391))) (node (node (lf 11476967587) (lf 126450683002932) (lf 11476967587) (lf 11476967587)) (node (lf 1810573) (lf 137999850700838) (lf 1810573) (lf 1810573)) (node (lf 8121147479) (lf 7305604284502109274124) (lf 8121147479) (lf 8121147479)) (node (lf 94563771711499) (lf 118760007827544) (lf 94563771711499) (lf 94563771711499)))) (node (node (node (lf 1138699) (lf 126452897726550) (lf 8191246178216592326704) (lf 1138699)) (node (lf 11879702699) (lf 128649974693960) (lf 11879702699) (lf 11879702699)) (node (lf 761947) (lf 1103509465208782916) (lf 761947) (lf 761947)) (node (lf 3244315) (lf 101166076821524) (lf 3244315) (lf 3244315))) (node (node (lf 117108525670533) (lf 8633941003393546321948) (lf 117108525670533) (lf 117108525670533)) (node (lf 136352328261814) (lf 138001058430984) (lf 136352328261814) (lf 136352328261814)) (node (lf 1099004218327990436) (lf 8781325793804024987656) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3375433) (lf 7453277321781414592534) (lf 3375433) (lf 3375433))) (node (node (lf 103914386186389) (lf 8412670155297269645356) (lf 103914386186389) (lf 103914386186389)) (node (lf 15369543813) (lf 134702523662358) (lf 15369543813) (lf 15369543813)) (node (lf 61030076833871) (lf 1044936277747367944) (lf 61030076833871) (lf 61030076833871)) (node (lf 3506553) (lf 7453277327278972731424) (lf 3506553) (lf 3506553))) (node (node (lf 1368103) (lf 8043645207327418089526) (lf 1368103) (lf 1368103)) (node (lf 14295916691) (lf 134706147655790) (lf 14295916691) (lf 14295916691)) (node (lf 1693419988130267224) (lf 909817294078165004) (lf 1693419988130267224) (lf 1693419988130267224)) (node (lf 9060286516) (lf 828759099599880230) (lf 9060286516) (lf 9060286516))))) (node (node (node (node (lf 1204357) (lf 954863185621057590) (lf 7453367402570055188518) (lf 1204357)) (node (lf 162734700625958) (lf 1116992771199778870) (lf 162734700625958) (lf 162734700625958)) (node (lf 9003002018649834291348) (lf 1130534359494672422) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 137455329837244) (lf 7305703363693911605260) (lf 137455329837244) (lf 137455329837244))) (node (node (lf 253969) (lf 1053967666459263076) (lf 1044942878038360132) (lf 253969)) (node (lf 11879702701) (lf 8486529211176512684116) (lf 11879702701) (lf 11879702701)) (node (lf 14967062686) (lf 1130534363923857512) (lf 14967062686) (lf 14967062686)) (node (lf 3522857) (lf 882806691967041556) (lf 3522857) (lf 3522857))) (node (node (lf 10805747849) (lf 8412697168098940895260) (lf 10805747849) (lf 10805747849)) (node (lf 21475368992) (lf 1103466580496564236) (lf 21475368992) (lf 21475368992)) (node (lf 8781695141208057757862) (lf 7969714090555602108424) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3342681) (lf 855771900465643546) (lf 3342681) (lf 3342681))) (node (node (lf 6375596055) (lf 981884780365135924) (lf 6375596055) (lf 6375596055)) (node (lf 57729259987013) (lf 1130500273828397082) (lf 57729259987013) (lf 57729259987013)) (node (lf 679987) (lf 8191264170624869285896) (lf 679987) (lf 679987)) (node (lf 136348502523915) (lf 909818395200405542) (lf 136348502523915) (lf 136348502523915)))) (node (node (node (lf 4630585349) (lf 116557292929096) (lf 8781650069469870669862) (lf 4630585349)) (node (lf 1053937981793255562) (lf 8043735284817523802176) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 48934106603593) (lf 1130511270421233712) (lf 48934106603593) (lf 48934106603593)) (node (lf 3547567) (lf 8191246158425383026700) (lf 3547567) (lf 3547567))) (node (node (lf 2214731785) (lf 8486276978811053899804) (lf 972885284402954308) (lf 2214731785)) (node (lf 1387172460461703188) (lf 9150612001129799385178) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 6778806307) (lf 8559919828922833928200) (lf 6778806307) (lf 6778806307)) (node (lf 3473717) (lf 8781559987581718446100) (lf 3473717) (lf 3473717))) (node (node (lf 1269787) (lf 1053936877918650412) (lf 1269787) (lf 1269787)) (node (lf 1597507) (lf 1130514566540247052) (lf 1597507) (lf 1597507)) (node (lf 136904835916005) (lf 828753600028393480) (lf 136904835916005) (lf 136904835916005)) (node (lf 3457381) (lf 882806692369694746) (lf 3457381) (lf 3457381))) (node (node (lf 4362346525) (lf 125351037042740) (lf 4362346525) (lf 4362346525)) (node (lf 12175328519692063694858) (lf 134702523744288) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 1728691) (lf 6124994649384040972300) (lf 1728691) (lf 1728691)) (node (lf 1035913685262712860) (lf 972874287541846064) (lf 1035913685262712860) (lf 1035913685262712860)))) (node (node (node (lf 188423) (lf 981901273039798283) (lf 1044936280431722544) (lf 188423)) (node (lf 846773498580123812) (lf 8634112159970596012096) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 12765570287955625001034) (lf 134705745166440) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3293455) (lf 855768601528057876) (lf 3293455) (lf 3293455))) (node (node (lf 7748434236364146507923) (lf 819740899860201500) (lf 8781623064364780814404) (lf 7748434236364146507923)) (node (lf 105015642742935) (lf 1130488177992351752) (lf 105015642742935) (lf 105015642742935)) (node (lf 59930430971973) (lf 5903633718300100444168) (lf 59930430971973) (lf 59930430971973)) (node (lf 3408193) (lf 1044925283570614294) (lf 3408193) (lf 3408193))) (node (node (lf 51129505521691) (lf 8486367059599694495788) (lf 51129505521691) (lf 51129505521691)) (node (lf 8338874188302428700867) (lf 1103489670777962516) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 129207851638955) (lf 828759097586614280) (lf 129207851638955) (lf 129207851638955)) (node (lf 3359091) (lf 972867690203643936) (lf 3359091) (lf 3359091))) (node (node (lf 12013854883) (lf 1035947767908483124) (lf 12013854883) (lf 12013854883)) (node (lf 7449731147) (lf 16443179172) (lf 7449731147) (lf 7449731147)) (node (lf 974903) (lf 8781343810401557757964) (lf 974903) (lf 974903)) (node (lf 1035922481355735084) (lf 972886382169751622) (lf 1035922481355735084) (lf 1035922481355735084)))) (node (node (node (lf 614411) (lf 128652189450326) (lf 8560199074089963962416) (lf 614411)) (node (lf 11745452199) (lf 1053962166686400584) (lf 11745452199) (lf 11745452199)) (node (lf 761885) (lf 1130525565549002822) (lf 761885) (lf 761885)) (node (lf 3375389) (lf 828753600833699860) (lf 3375389) (lf 3375389))) (node (node (lf 10256777031044682629126) (lf 981870486714122268) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 21072527386) (lf 1103490769484300296) (lf 21072527386) (lf 21072527386)) (node (lf 61029942616103) (lf 6272586614173472079880) (lf 61029942616103) (lf 61029942616103)) (node (lf 3162443) (lf 909828289865531414) (lf 3162443) (lf 3162443))) (node (node (lf 103914654638221) (lf 981879282807259180) (lf 103914654638221) (lf 103914654638221)) (node (lf 43435608825923) (lf 1130511268676403222) (lf 43435608825923) (lf 43435608825923)) (node (lf 7449927727) (lf 909831587460890632) (lf 7449927727) (lf 7449927727)) (node (lf 3375485) (lf 909828290536620064) (lf 3375485) (lf 3375485))) (node (node (lf 6912598055) (lf 954863182198407222) (lf 6912598055) (lf 6912598055)) (node (lf 1744981) (lf 134702523793446) (lf 1744981) (lf 1744981)) (node (lf 136904835801273) (lf 6494001588452941152268) (lf 136904835801273) (lf 136904835801273)) (node (lf 116553870114827) (lf 7969786164642314584102) (lf 116553870114827) (lf 116553870114827)))))) (node (node (node (node (node (lf 155653) (lf 119856096297012) (lf 972878685722574886) (lf 155653)) (node (lf 127005875364007) (lf 1053942375476953142) (lf 127005875364007) (lf 127005875364007)) (node (lf 102762974726246480931749908) (lf 1103490771497566246) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1121530463204868280) (lf 7453232280287582666764) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 1155085) (lf 1026940571136852058) (lf 107764891713604) (lf 1155085)) (node (lf 16040583343) (lf 1053968763756265544) (lf 16040583343) (lf 16040583343)) (node (lf 1810645) (lf 1130522267282505802) (lf 1810645) (lf 1810645)) (node (lf 3178785) (lf 8781397857995132813332) (lf 3178785) (lf 3178785))) (node (node (lf 819742003734659206) (lf 954848888681562140) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105565801250972) (lf 972852294155173896) (lf 105565801250972) (lf 105565801250972)) (node (lf 108203214782563847118798918) (lf 7453178234893030866952) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3342667) (lf 999903580947988502) (lf 3342667) (lf 3342667))) (node (node (lf 8117288054694580748428) (lf 8634058105779951190060) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 56630687883331) (lf 1130522263792844822) (lf 56630687883331) (lf 56630687883331)) (node (lf 131407344877742) (lf 7305793433487435923464) (lf 131407344877742) (lf 131407344877742)) (node (lf 3506557) (lf 8560172043696106668064) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1335431) (lf 1026920779927552054) (lf 7969885243834116915238) (lf 1335431)) (node (lf 58827026571307) (lf 8634103147273783115830) (lf 58827026571307) (lf 58827026571307)) (node (lf 52232641470535) (lf 1130512369530224682) (lf 52232641470535) (lf 52232641470535)) (node (lf 3162371) (lf 909828289194442764) (lf 3162371) (lf 3162371))) (node (node (lf 647215) (lf 1117019160485757030) (lf 1044943977549987910) (lf 647215)) (node (lf 434227) (lf 9150639019429028773972) (lf 434227) (lf 434227)) (node (lf 6376103969) (lf 738667313829609480) (lf 6376103969) (lf 6376103969)) (node (lf 3309867) (lf 1071957876316946452) (lf 3309867) (lf 3309867))) (node (node (lf 14564139157) (lf 8634103132980131954716) (lf 14564139157) (lf 14564139157)) (node (lf 106115691389105) (lf 137999716286476) (lf 106115691389105) (lf 106115691389105)) (node (lf 66527500755045) (lf 765702105733611528) (lf 66527500755045) (lf 66527500755045)) (node (lf 3539291) (lf 765702106941571098) (lf 3539291) (lf 3539291))) (node (node (lf 10671579287) (lf 105557948629044) (lf 10671579287) (lf 10671579287)) (node (lf 57730333745221) (lf 1130512368456482842) (lf 57730333745221) (lf 57730333745221)) (node (lf 2007251) (lf 8781650052977196253192) (lf 2007251) (lf 2007251)) (node (lf 85771235688476) (lf 792727003911815210) (lf 85771235688476) (lf 85771235688476)))) (node (node (node (lf 10000343173) (lf 119856096297032) (lf 1044936280029069354) (lf 10000343173)) (node (lf 1351139264859291660) (lf 981890277923536960) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 5973385289) (lf 1130525564072607792) (lf 5973385289) (lf 5973385289)) (node (lf 3260681) (lf 8781559983183671934988) (lf 3260681) (lf 3260681))) (node (node (lf 1812111379) (lf 85766739230748) (lf 1071965575716913222) (lf 1812111379)) (node (lf 1396180759362289702) (lf 9150621013826612281444) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 15369789603) (lf 6124985639985762959368) (lf 15369789603) (lf 15369789603)) (node (lf 3424567) (lf 7231817313704694988822) (lf 3424567) (lf 3424567))) (node (node (lf 85232590831888008332066826) (lf 819749695953223724) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 5033746499) (lf 1130531059214909452) (lf 5033746499) (lf 5033746499)) (node (lf 61030211084387) (lf 7969741112153366380552) (lf 61030211084387) (lf 61030211084387)) (node (lf 3457383) (lf 909831588668850202) (lf 3457383) (lf 3457383))) (node (node (lf 12953329821) (lf 981901273039798324) (lf 12953329821) (lf 12953329821)) (node (lf 1053962173196812426) (lf 1130514567882424352) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 958517) (lf 5903651734897633214476) (lf 958517) (lf 958517)) (node (lf 1116978478555529244) (lf 111063023779914) (lf 1116978478555529244) (lf 1116978478555529244)))) (node (node (node (lf 1368199) (lf 1117009264881107028) (lf 7305793455477668479024) (lf 1368199)) (node (lf 1433647) (lf 1026937269984591944) (lf 1433647) (lf 1433647)) (node (lf 120410684874907) (lf 138001998397510) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162391) (lf 6493974571253223391252) (lf 3162391) (lf 3162391))) (node (node (lf 10182981059645083369476) (lf 9150404801462079504412) (lf 8560289158177139441734) (lf 10182981059645083369476)) (node (lf 9076626847213796245654) (lf 137999716253704) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 13134604257418583777348) (lf 828744803935240200) (lf 13134604257418583777348) (lf 13134604257418583777348)) (node (lf 3195205) (lf 7453232285785140805654) (lf 3195205) (lf 3195205))) (node (node (lf 10478164980977407000588) (lf 981879282807144492) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 11953940559313576148996) (lf 1130534358286712852) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9224444022773874507946) (lf 7969786148149640167432) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 3539315) (lf 7305658338692754096160) (lf 3539315) (lf 3539315))) (node (node (lf 125905692565637) (lf 1117018059967332404) (lf 125905692565637) (lf 125905692565637)) (node (lf 5839167571) (lf 134703463301190) (lf 5839167571) (lf 5839167571)) (node (lf 16712130743) (lf 7453205258689818394636) (lf 16712130743) (lf 16712130743)) (node (lf 1116987274648551468) (lf 999917875538673752) (lf 1116987274648551468) (lf 1116987274648551468))))) (node (node (node (node (lf 155659) (lf 126453166161972) (lf 891817190964641830) (lf 155659)) (node (lf 1035927981531652230) (lf 8412670160794827784246) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 117112149942421) (lf 1130514568285077542) (lf 117112149942421) (lf 117112149942421)) (node (lf 893021) (lf 855777397084340236) (lf 893021) (lf 893021))) (node (node (lf 9887652997286160605194) (lf 1053962168901124186) (lf 122058542874718) (lf 9887652997286160605194)) (node (lf 4362477615) (lf 1026937269984608340) (lf 4362477615) (lf 4362477615)) (node (lf 6376087639) (lf 1103503968992739416) (lf 6376087639) (lf 6376087639)) (node (lf 3211559) (lf 8560054943508725055508) (lf 3211559) (lf 3211559))) (node (node (lf 14563860629) (lf 8634031075386093895708) (lf 14563860629) (lf 14563860629)) (node (lf 105565935550638) (lf 1130525561388253192) (lf 105565935550638) (lf 105565935550638)) (node (lf 131407277777063) (lf 6125039683181291503624) (lf 131407277777063) (lf 131407277777063)) (node (lf 3473749) (lf 7969885235038023893014) (lf 3473749) (lf 3473749))) (node (node (lf 8117414157133615890572) (lf 8634112148975479734316) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 98531217821735768226848774) (lf 1130534358420930582) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1908913) (lf 8560172030501967134728) (lf 1908913) (lf 1908913)) (node (lf 3408255) (lf 8560199065293870940192) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1597579) (lf 1053942377691824182) (lf 8191264187117543702566) (lf 1597579)) (node (lf 90068884478223274941366282) (lf 105558888218688) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 65426780905495) (lf 1130525563669954602) (lf 65426780905495) (lf 65426780905495)) (node (lf 3227907) (lf 909831587729326092) (lf 3227907) (lf 3227907))) (node (node (lf 1302663) (lf 1117021359777448042) (lf 999917876880851032) (lf 1302663)) (node (lf 3691405347) (lf 1117012562409111638) (lf 3691405347) (lf 3691405347)) (node (lf 1585318752055656480) (lf 828739306377019400) (lf 1585318752055656480) (lf 1585318752055656480)) (node (lf 3457325) (lf 7969876226739257507860) (lf 3457325) (lf 3457325))) (node (node (lf 14564139145) (lf 864785690750517292) (lf 14564139145) (lf 14564139145)) (node (lf 106115557171361) (lf 134702523580428) (lf 106115557171361) (lf 106115557171361)) (node (lf 8121032807) (lf 891802895300214792) (lf 8121032807) (lf 8121032807)) (node (lf 3440993) (lf 855775199000576026) (lf 3440993) (lf 3440993))) (node (node (lf 14966579351) (lf 1026926274868150324) (lf 14966579351) (lf 14966579351)) (node (lf 12101532535098123534404) (lf 1130531060154433562) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 2023635) (lf 6493920523659648335884) (lf 2023635) (lf 2023635)) (node (lf 85767678558219) (lf 972870989006962730) (lf 85767678558219) (lf 85767678558219)))) (node (node (node (lf 11074117765) (lf 128649974579207) (lf 8560199070791429079082) (lf 11074117765)) (node (lf 103915460059301) (lf 1116998268757917760) (lf 103915460059301) (lf 103915460059301)) (node (lf 12691900403601495457864) (lf 134703329247300) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3244301) (lf 8560289126291302236172) (lf 3244301) (lf 3244301))) (node (node (lf 10403094675) (lf 1026906483658752028) (lf 1071975471321563224) (lf 10403094675)) (node (lf 101717107957927) (lf 138004682154094) (lf 101717107957927) (lf 101717107957927)) (node (lf 15772442819) (lf 7305577260705321746440) (lf 15772442819) (lf 15772442819)) (node (lf 3391803) (lf 7231844335302459260950) (lf 3391803) (lf 3391803))) (node (node (lf 8043492070650799079562) (lf 8633895976193365557292) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 13624713411) (lf 1130488178797658132) (lf 13624713411) (lf 13624713411)) (node (lf 59930565173291) (lf 6494019600652427411464) (lf 59930565173291) (lf 59930565173291)) (node (lf 3457387) (lf 8191264180520473935898) (lf 3457387) (lf 3457387))) (node (node (lf 3422904355) (lf 1117009263874179124) (lf 3422904355) (lf 3422904355)) (node (lf 13624713357) (lf 1130531060557086752) (lf 13624713357) (lf 13624713357)) (node (lf 2023543) (lf 828747003226963980) (lf 2023543) (lf 2023543)) (node (lf 94567328546860) (lf 130854233079918) (lf 94567328546860) (lf 94567328546860)))) (node (node (node (lf 4899086345) (lf 119852807929867) (lf 8781532981377116962864) (lf 4899086345)) (node (lf 3154468903) (lf 119852807929928) (lf 3154468903) (lf 3154468903)) (node (lf 9224362949183415074970) (lf 138004682752110) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3326231) (lf 7305631310497920057364) (lf 3326231) (lf 3326231))) (node (node (lf 10537312389) (lf 8043645193033766928412) (lf 8560289168072744091736) (lf 10537312389)) (node (lf 136902151184567) (lf 1130496974085505032) (lf 136902151184567) (lf 136902151184567)) (node (lf 128108474179749) (lf 7969669054559328321544) (lf 128108474179749) (lf 128108474179749)) (node (lf 3260743) (lf 7453250300183650320406) (lf 3260743) (lf 3260743))) (node (node (lf 103914654638235) (lf 1116987273641525292) (lf 103914654638235) (lf 103914654638235)) (node (lf 125908377182403) (lf 1130494776001740822) (lf 125908377182403) (lf 125908377182403)) (node (lf 1639370194860933164) (lf 909828288926007304) (lf 1639370194860933164) (lf 1639370194860933164)) (node (lf 3424633) (lf 7453250305681208459296) (lf 3424633) (lf 3424633))) (node (node (lf 125355399856260) (lf 864791188845625398) (lf 125355399856260) (lf 125355399856260)) (node (lf 6107619411) (lf 138003608797278) (lf 6107619411) (lf 6107619411)) (node (lf 13872496543863466164312) (lf 792723703766319116) (lf 13872496543863466164312) (lf 13872496543863466164312)) (node (lf 100064886702132) (lf 828755801064947750) (lf 100064886702132) (lf 100064886702132))))) (node (node (node (node (lf 77978150488493595035746308) (lf 136348770959412) (lf 1044939578295517222) (lf 77978150488493595035746308)) (node (lf 7046750217) (lf 1026920777310191670) (lf 7046750217) (lf 7046750217)) (node (lf 9003002018649834406036) (lf 1103509463195516966) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2007261) (lf 828759097855049740) (lf 2007261) (lf 2007261))) (node (node (lf 11610988677) (lf 1035953267681312868) (lf 909834889216999492) (lf 11610988677)) (node (lf 4362477585) (lf 8486484175180238897236) (lf 4362477585) (lf 4362477585)) (node (lf 52232909938767) (lf 1130531064717836382) (lf 52232909938767) (lf 52232909938767)) (node (lf 3326247) (lf 7453277320681902964756) (lf 3326247) (lf 3326247))) (node (node (lf 12416376969) (lf 1035913683047989276) (lf 12416376969) (lf 12416376969)) (node (lf 105015575691422) (lf 1130534357481406472) (lf 105015575691422) (lf 105015575691422)) (node (lf 131407143297191) (lf 7231844327605877866504) (lf 131407143297191) (lf 131407143297191)) (node (lf 3408215) (lf 8560289131788860375062) (lf 3408215) (lf 3408215))) (node (node (lf 6375612447) (lf 100060390408244) (lf 6375612447) (lf 6375612447)) (node (lf 15436669062) (lf 1130494776270176282) (lf 15436669062) (lf 15436669062)) (node (lf 974899) (lf 8191246156226359771144) (lf 974899) (lf 974899)) (node (lf 3539327) (lf 101166211170342) (lf 3539327) (lf 3539327)))) (node (node (node (lf 7158066364012550996100) (lf 1035933476740448320) (lf 8560262118987189125158) (lf 7158066364012550996100)) (node (lf 8633859947400709554314) (lf 1053947873035092032) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 103367511432038939215052822) (lf 138001058758704) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3318163) (lf 7305793435686459179020) (lf 3318163) (lf 3318163))) (node (node (lf 1140957193) (lf 7822194192156302082076) (lf 1071978769453793374) (lf 1140957193)) (node (lf 12282388627) (lf 1117019159478976598) (lf 12282388627) (lf 12282388627)) (node (lf 1859683) (lf 7453115184498247565320) (lf 1859683) (lf 1859683)) (node (lf 3375413) (lf 8191246162823429537812) (lf 3375413) (lf 3375413))) (node (node (lf 972878684649324680) (lf 981879282806980652) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 869299194305052832) (lf 1130511268005314572) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 7047258185) (lf 1044925282631090184) (lf 7047258185) (lf 7047258185)) (node (lf 3375461) (lf 7231916395095520575514) (lf 3375461) (lf 3375461))) (node (node (lf 4362346527) (lf 116553870278708) (lf 4362346527) (lf 4362346527)) (node (lf 1663051) (lf 1130494776672829472) (lf 1663051) (lf 1663051)) (node (lf 2056371) (lf 7453151215494289850380) (lf 2056371) (lf 2056371)) (node (lf 1026906486007955484) (lf 882802294994272304) (lf 1026906486007955484) (lf 1026906486007955484)))) (node (node (node (lf 13221798021) (lf 116557292945492) (lf 891813893100847152) (lf 13221798021)) (node (lf 97318390243469) (lf 9150566950839874437184) (lf 97318390243469) (lf 97318390243469)) (node (lf 51133398212635) (lf 138002266783818) (lf 51133398212635) (lf 51133398212635)) (node (lf 3211535) (lf 8559964871516177481748) (lf 3211535) (lf 3211535))) (node (node (lf 12013723795) (lf 7084369465202851627036) (lf 8560181070686570725444) (lf 12013723795)) (node (lf 135802102669463) (lf 1130484879457419272) (lf 135802102669463) (lf 135802102669463)) (node (lf 59930430972003) (lf 8559955857719852957704) (lf 59930430972003) (lf 59930430972003)) (node (lf 3522875) (lf 747687708163620886) (lf 3522875) (lf 3522875))) (node (node (lf 1286173) (lf 864785692227010604) (lf 1286173) (lf 1286173)) (node (lf 14161600707) (lf 1130500273425743892) (lf 14161600707) (lf 14161600707)) (node (lf 13355938164705535279146) (lf 7453250292487068925960) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3309935) (lf 101166076919840) (lf 3309935) (lf 3309935))) (node (node (lf 12013838499) (lf 128649974693940) (lf 12013838499) (lf 12013838499)) (node (lf 120959836651660) (lf 134701584252970) (lf 120959836651660) (lf 120959836651660)) (node (lf 8121147447) (lf 7453178237092054122508) (lf 8121147447) (lf 8121147447)) (node (lf 94567328825388) (lf 127556100849768) (lf 94567328825388) (lf 94567328825388)))) (node (node (node (lf 106507) (lf 126450683002891) (lf 8560181059691454447664) (lf 106507)) (node (lf 11879702695) (lf 136347495612488) (lf 11879702695) (lf 11879702695)) (node (lf 6241869909) (lf 1130534361507938372) (lf 6241869909) (lf 6241869909)) (node (lf 3277083) (lf 1044925283436396564) (lf 3277083) (lf 3277083))) (node (node (lf 954848892909928580) (lf 9150449837458353291292) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 3422904347) (lf 138001461084168) (lf 3422904347) (lf 3422904347)) (node (lf 1099005867796758692) (lf 5903651732698609958920) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3408201) (lf 7969786155846221561878) (lf 3408201) (lf 3408201))) (node (node (lf 103914386186381) (lf 8486457131592242069548) (lf 103914386186381) (lf 103914386186381)) (node (lf 125908377182341) (lf 138001058545686) (lf 125908377182341) (lf 125908377182341)) (node (lf 7449960527) (lf 1071957875511640072) (lf 7449960527) (lf 7449960527)) (node (lf 3539321) (lf 8560081971703559094304) (lf 3539321) (lf 3539321))) (node (node (lf 3154436131) (lf 8412580088802280210486) (lf 3154436131) (lf 3154436131)) (node (lf 14698569923) (lf 138004682539118) (lf 14698569923) (lf 14698569923)) (node (lf 136905775456473) (lf 972867688861466636) (lf 136905775456473) (lf 136905775456473)) (node (lf 4832264203) (lf 855780697364103206) (lf 4832264203) (lf 4832264203))))) (node (node (node (node (lf 1335429) (lf 954863185889493046) (lf 7969876236634862157862) (lf 1335429)) (node (lf 162734700544008) (lf 8412697182392592056374) (lf 162734700544008) (lf 162734700544008)) (node (lf 48934106587159) (lf 1130500274902138922) (lf 48934106587159) (lf 48934106587159)) (node (lf 210014640652382) (lf 7453277316283856453644) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 385041) (lf 1117018059967332363) (lf 1071964475802632260) (lf 385041)) (node (lf 12953460911) (lf 8634103163766457532500) (lf 12953460911) (lf 12953460911)) (node (lf 14967062686) (lf 5460866824533992112136) (lf 14967062686) (lf 14967062686)) (node (lf 3162411) (lf 891813891221798932) (lf 3162411) (lf 3162411))) (node (node (lf 12416458901) (lf 8486484144393913319452) (lf 12416458901) (lf 12416458901)) (node (lf 175926222913568) (lf 1130488178260787212) (lf 175926222913568) (lf 175926222913568)) (node (lf 9076843046387410583718) (lf 8191075019440519381000) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3359067) (lf 7231844337501482516506) (lf 3359067) (lf 3359067))) (node (node (lf 10805829787) (lf 1026920777309929524) (lf 10805829787) (lf 10805829787)) (node (lf 40136939708425) (lf 138001058578458) (lf 40136939708425) (lf 40136939708425)) (node (lf 13651122103079349665842) (lf 8560199052099731406856) (lf 13651122103079349665842) (lf 13651122103079349665842)) (node (lf 774704900767711243) (lf 972868789983707174) (lf 774704900767711243) (lf 774704900767711243)))) (node (node (node (lf 1409392645) (lf 5771952135) (lf 7453277332776530870314) (lf 1409392645)) (node (lf 1417261) (lf 8412670166292385923136) (lf 1417261) (lf 1417261)) (node (lf 66526426882133) (lf 1130512369932877872) (lf 66526426882133) (lf 66526426882133)) (node (lf 3383707) (lf 8560181039900245147660) (lf 3383707) (lf 3383707))) (node (node (lf 3288473609) (lf 8633850931400998748188) (lf 1044942878441013316) (lf 3288473609)) (node (lf 1499191) (lf 8634112174264247173210) (lf 1499191) (lf 1499191)) (node (lf 7181492323) (lf 8781280757807751200776) (lf 7181492323) (lf 7181492323)) (node (lf 3506485) (lf 8560262109091584475156) (lf 3506485) (lf 3506485))) (node (node (lf 1946378259) (lf 1116987273641361452) (lf 1946378259) (lf 1946378259)) (node (lf 4765294659) (lf 1103500665357533196) (lf 4765294659) (lf 4765294659)) (node (lf 16712016103) (lf 855775197792616456) (lf 16712016103) (lf 16712016103)) (node (lf 3506533) (lf 891813891624452122) (lf 3506533) (lf 3506533))) (node (node (lf 10625612834976808796176) (lf 126450682888244) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 99740291233317385788735498) (lf 138001058627616) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9224480056518695862450) (lf 855766401967898636) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 1035913683047514123) (lf 1044931881579905072) (lf 1035913683047514123) (lf 1035913683047514123)))) (node (node (node (lf 319495) (lf 1026937272601968724) (lf 1071957878195994672) (lf 319495)) (node (lf 792728653582860428) (lf 9150620994035402981440) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12765570287955625000986) (lf 138004280049768) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3326223) (lf 7231817312605183361044) (lf 3326223) (lf 3326223))) (node (node (lf 1220629) (lf 8043600157037493141532) (lf 8781695121958818873412) (lf 1220629)) (node (lf 135802505322663) (lf 720650715021967368) (lf 135802505322663) (lf 135802505322663)) (node (lf 107598678076773038304280644) (lf 738672811387830280) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3440961) (lf 828753600967917590) (lf 3440961) (lf 3440961))) (node (node (lf 15944730714125) (lf 8633941012189639344172) (lf 15944730714125) (lf 15944730714125)) (node (lf 1613893) (lf 1103500665894404116) (lf 1613893) (lf 1613893)) (node (lf 1126030764498763978) (lf 855780695350837256) (lf 1126030764498763978) (lf 1126030764498763978)) (node (lf 3391859) (lf 1044925284241702944) (lf 3391859) (lf 3391859))) (node (node (lf 15235080355) (lf 1053962166686400564) (lf 15235080355) (lf 15235080355)) (node (lf 6375989319) (lf 16845832356) (lf 6375989319) (lf 6375989319)) (node (lf 7986798679) (lf 828750301761896460) (lf 7986798679) (lf 7986798679)) (node (lf 1035922479140667403) (lf 999907979934023750) (lf 1035922479140667403) (lf 1035922479140667403)))) (node (node (node (lf 1155211) (lf 136348502523990) (lf 8781560002974881234992) (lf 1155211)) (node (lf 12819226795) (lf 1117012562409111624) (lf 12819226795) (lf 12819226795)) (node (lf 6241820701) (lf 1103509465343000646) (lf 6241820701) (lf 6241820701)) (node (lf 3391773) (lf 7231871355800711905300) (lf 3391773) (lf 3391773))) (node (node (lf 10256777044239291965446) (lf 1026906483658915868) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 172626681348122) (lf 1130512367248523272) (lf 172626681348122) (lf 172626681348122)) (node (lf 57731273252903) (lf 828747002958528520) (lf 57731273252903) (lf 57731273252903)) (node (lf 3195211) (lf 999900282413105174) (lf 3195211) (lf 3195211))) (node (node (lf 121506840682637) (lf 1035922479141011500) (lf 121506840682637) (lf 121506840682637)) (node (lf 47833655337027) (lf 1103490770423824406) (lf 47833655337027) (lf 47833655337027)) (node (lf 13503516619794991923246) (lf 972881982244192264) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3391869) (lf 1044936279357980704) (lf 3391869) (lf 3391869))) (node (node (lf 6912663591) (lf 100061330079798) (lf 6912663591) (lf 6912663591)) (node (lf 51132995624981) (lf 138001058676774) (lf 51132995624981) (lf 51132995624981)) (node (lf 1121531563521933528) (lf 828753600296828940) (lf 1121531563521933528) (lf 1121531563521933528)) (node (lf 9060401204) (lf 104465954029606) (lf 9060401204) (lf 9060401204)))))) (node (node (node (node (node (lf 286725) (lf 125351036878859) (lf 999900283486847014) (lf 286725)) (node (lf 819750800901554310) (lf 1116992771199664182) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 102762974726248130400518164) (lf 1130512369261789222) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2056427) (lf 8191102043237306908684) (lf 2056427) (lf 2056427))) (node (node (lf 80999653353768227677749252) (lf 1035947770123173978) (lf 108864403341382) (lf 80999653353768227677749252)) (node (lf 8781505959783715651750) (lf 1117019159478976584) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14832803997) (lf 1130525565817438282) (lf 14832803997) (lf 14832803997)) (node (lf 3211553) (lf 6494019607249497178132) (lf 3211553) (lf 3211553))) (node (node (lf 10805764245) (lf 8043735265026314502172) (lf 10805764245) (lf 10805764245)) (node (lf 106115691372719) (lf 1103500665089097736) (lf 106115691372719) (lf 106115691372719)) (node (lf 108203214782563847118798886) (lf 7969687068957837836296) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3375445) (lf 7305793441184017317910) (lf 3375445) (lf 3375445))) (node (node (lf 8117414157133615939732) (lf 9150566939844758159404) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 98530627489893313900199942) (lf 1130525562327777302) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1958121) (lf 7453367386077380771848) (lf 1958121) (lf 1958121)) (node (lf 3539325) (lf 7969885240535582031904) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1597575) (lf 1035927978913873974) (lf 8191246172719034187814) (lf 1597575)) (node (lf 3020251171) (lf 8634112154473037873206) (lf 3020251171) (lf 3020251171)) (node (lf 52232641470487) (lf 1103492970789290026) (lf 52232641470487) (lf 52232641470487)) (node (lf 3187075) (lf 1044936278015803404) (lf 3187075) (lf 3187075))) (node (node (lf 81605370723245044590002182) (lf 1117019159478976523) (lf 1071965575314260038) (lf 81605370723245044590002182)) (node (lf 3557187619) (lf 1026940568519524438) (lf 3557187619) (lf 3557187619)) (node (lf 6376071201) (lf 6124949611188743929864) (lf 6376071201) (lf 6376071201)) (node (lf 3326251) (lf 909831588266197012) (lf 3326251) (lf 3326251))) (node (node (lf 12416458889) (lf 8634112140179386712092) (lf 12416458889) (lf 12416458889)) (node (lf 106115691389089) (lf 1130494775330652172) (lf 106115691389089) (lf 106115691389089)) (node (lf 57731273498697) (lf 792723703497883656) (lf 57731273498697) (lf 57731273498697)) (node (lf 3318163) (lf 792723704705843226) (lf 3318163) (lf 3318163))) (node (node (lf 12819095707) (lf 954868679756480564) (lf 12819095707) (lf 12819095707)) (node (lf 48933166948361) (lf 1130514567479771162) (lf 48933166948361) (lf 48933166948361)) (node (lf 2007219) (lf 8781695088973470040072) (lf 2007219) (lf 2007219)) (node (lf 954848891969896476) (lf 101166479605802) (lf 954848891969896476) (lf 954848891969896476)))) (node (node (node (lf 11074084997) (lf 125353654517832) (lf 909831589742592042) (lf 11074084997)) (node (lf 97318390292645) (lf 1026926274868330560) (lf 97318390292645) (lf 97318390292645)) (node (lf 8120901717) (lf 1130531061630828592) (lf 8120901717) (lf 8120901717)) (node (lf 3326217) (lf 8191327223218675843084) (lf 3326217) (lf 3326217))) (node (node (lf 1812127763) (lf 954848888547082268) (lf 1044946176975896650) (lf 1812127763)) (node (lf 1396180759362289686) (lf 9150639028225121796196) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 15772475619) (lf 6493920521460625080328) (lf 15772475619) (lf 15772475619)) (node (lf 3473719) (lf 7305604289999667413014) (lf 3473719) (lf 3473719))) (node (node (lf 120407194837147) (lf 8043600165833586163756) (lf 120407194837147) (lf 120407194837147)) (node (lf 5570617411) (lf 1130534357749841932) (lf 5570617411) (lf 5570617411)) (node (lf 61030211084363) (lf 8191102041038283653128) (lf 61030211084363) (lf 61030211084363)) (node (lf 3359083) (lf 999903581216423962) (lf 3359083) (lf 3359083))) (node (node (lf 105563922088092) (lf 1026937269984591924) (lf 105563922088092) (lf 105563922088092)) (node (lf 1663173) (lf 1103500666699710496) (lf 1663173) (lf 1663173)) (node (lf 2040053) (lf 738675010679554060) (lf 2040053) (lf 2040053)) (node (lf 1116978477548142603) (lf 118759605174360) (lf 1116978477548142603) (lf 1116978477548142603)))) (node (node (node (lf 1630343) (lf 1117009263874179083) (lf 7453367408067613327408) (lf 1630343)) (node (lf 3288719403) (lf 1035944469373550664) (lf 3288719403) (lf 3288719403)) (node (lf 9224371956933029675210) (lf 138002266832970) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3211543) (lf 828750302298767380) (lf 3211543) (lf 3211543))) (node (node (lf 10537312403) (lf 864776895194464284) (lf 8781650087062056714310) (lf 10537312403)) (node (lf 9076653869361651826838) (lf 747672312786239496) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 128108474425541) (lf 7231799291609604079624) (lf 128108474425541) (lf 128108474425541)) (node (lf 3162439) (lf 7969741119849947774998) (lf 3162439) (lf 3162439))) (node (node (lf 10478164982626875768844) (lf 1026915279751938092) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 97926681115941660810297348) (lf 1130488178931875862) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315742821) (lf 104465953783816) (lf 7315742821) (lf 7315742821)) (node (lf 3252619) (lf 7453232291282698944544) (lf 3252619) (lf 3252619))) (node (node (lf 94569074278532) (lf 1053968763756265524) (lf 94569074278532) (lf 94569074278532)) (node (lf 6107603027) (lf 134703731736650) (lf 6107603027) (lf 6107603027)) (node (lf 16577781943) (lf 7969714092754625363980) (lf 16577781943) (lf 16577781943)) (node (lf 1116987273641295883) (lf 1044953871812460632) (lf 1116987273641295883) (lf 1116987273641295883))))) (node (node (node (node (lf 548875) (lf 128652189450292) (lf 909831589474156582) (lf 548875)) (node (lf 8486322024707295297670) (lf 8486457137089800208438) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 119311307415701) (lf 972868786829590566) (lf 119311307415701) (lf 119311307415701)) (node (lf 208914994790492) (lf 7305676342096147333132) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 9887652997285959254020) (lf 1117012563415990362) (lf 127556101013608) (lf 9887652997285959254020)) (node (lf 4362477613) (lf 1035944469373567060) (lf 4362477613) (lf 4362477613)) (node (lf 6376087631) (lf 1103509466550960216) (lf 6376087631) (lf 6376087631)) (node (lf 3227943) (lf 828759098391920660) (lf 3227943) (lf 3227943))) (node (node (lf 10805764233) (lf 9150539909450900865052) (lf 10805764233) (lf 10805764233)) (node (lf 105565935550622) (lf 1103509461182251016) (lf 105565935550622) (lf 105565935550622)) (node (lf 135805324288199) (lf 6493974564656153624584) (lf 135805324288199) (lf 135805324288199)) (node (lf 3490133) (lf 8191246163922941165590) (lf 3490133) (lf 3490133))) (node (node (lf 1302559) (lf 9150620983040286703660) (lf 1302559) (lf 1302559)) (node (lf 98531217821735768159698950) (lf 1103469879971020826) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15973810352) (lf 8781532959386884407304) (lf 15973810352) (lf 15973810352)) (node (lf 3441023) (lf 8560289137286418513952) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1335443) (lf 1116992772475125814) (lf 8560199068592405823526) (lf 1335443)) (node (lf 129204361732267) (lf 981890277923422272) (lf 129204361732267) (lf 129204361732267)) (node (lf 103367511432038939215151174) (lf 1103509463463952426) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3252619) (lf 999903580276899852) (lf 3252619) (lf 3252619))) (node (node (lf 1433735) (lf 774704901304713244) (lf 1044953873154637912) (lf 1433735)) (node (lf 417827) (lf 1035953265466703958) (lf 417827) (lf 417827)) (node (lf 193520355475488) (lf 855760904141242376) (lf 193520355475488) (lf 193520355475488)) (node (lf 3522861) (lf 8560172037099036901396) (lf 3522861) (lf 3522861))) (node (node (lf 828750302433935496) (lf 94562832252972) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 106115288670369) (lf 138001058463756) (lf 106115288670369) (lf 106115288670369)) (node (lf 7047274569) (lf 909817293809729544) (lf 7047274569) (lf 7047274569)) (node (lf 3490145) (lf 7231871359099246788634) (lf 3490145) (lf 3490145))) (node (node (lf 14966841503) (lf 1035933474257109044) (lf 14966841503) (lf 14966841503)) (node (lf 12101532526851584983048) (lf 1130534358689366042) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 2023603) (lf 828743704692031500) (lf 2023603) (lf 2023603)) (node (lf 85771235803164) (lf 1044928583045021738) (lf 85771235803164) (lf 85771235803164)))) (node (node (node (lf 13221601413) (lf 136348502523976) (lf 8560262121186212380714) (lf 13221601413)) (node (lf 95119232770189) (lf 8412697187890150195264) (lf 95119232770189) (lf 95119232770189)) (node (lf 16711885013) (lf 134703463465030) (lf 16711885013) (lf 16711885013)) (node (lf 3260685) (lf 8781650055176219508748) (lf 3260685) (lf 3260685))) (node (node (lf 12013707411) (lf 1035913683047710748) (lf 1044957172092174430) (lf 12013707411)) (node (lf 105015777091751) (lf 1103458883646619656) (lf 105015777091751) (lf 105015777091751)) (node (lf 15772442787) (lf 7453151213295266594824) (lf 15772442787) (lf 15772442787)) (node (lf 3440955) (lf 7453205264187376533526) (lf 3440955) (lf 3440955))) (node (node (lf 981871590655615114) (lf 9150404810258172526636) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 14161584323) (lf 1130491477332590612) (lf 14161584323) (lf 14161584323)) (node (lf 61030076604459) (lf 828755799051681800) (lf 61030076604459) (lf 61030076604459)) (node (lf 3539307) (lf 8781559990880253329434) (lf 3539307) (lf 3539307))) (node (node (lf 6644129827) (lf 119852807929908) (lf 6644129827) (lf 6644129827)) (node (lf 1810629) (lf 1130534359092019232) (lf 1810629) (lf 1810629)) (node (lf 991351) (lf 855768600991186956) (lf 991351) (lf 991351)) (node (lf 819749699509993516) (lf 108864403177542) (lf 819749699509993516) (lf 819749699509993516)))) (node (node (node (lf 9740205138888510980100) (lf 119856096297046) (lf 7453376415266868084784) (lf 9740205138888510980100)) (node (lf 7449468971) (lf 125351037157448) (lf 7449468971) (lf 7449468971)) (node (lf 9224371956382669815962) (lf 1103490773510832196) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3162395) (lf 7453205263087864905748) (lf 3162395) (lf 3162395))) (node (node (lf 14295474325) (lf 8412580074508629049372) (lf 8781695132953935151192) (lf 14295474325)) (node (lf 16711622839) (lf 1130500272620437512) (lf 16711622839) (lf 16711622839)) (node (lf 1099005867797004484) (lf 8191029983444245594120) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3293511) (lf 7231916392896497319958) (lf 3293511) (lf 3293511))) (node (node (lf 121506840682651) (lf 954857684774584364) (lf 121506840682651) (lf 121506840682651)) (node (lf 15369674949) (lf 1130496975025029142) (lf 15369674949) (lf 15369674949)) (node (lf 1957999) (lf 972878683709308936) (lf 1957999) (lf 1957999)) (node (lf 3449251) (lf 7231916398394055458848) (lf 3449251) (lf 3449251))) (node (node (lf 1026915284114751620) (lf 7822284278442500816950) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14698586323) (lf 134705745002600) (lf 14698586323) (lf 14698586323)) (node (lf 1693419988264583272) (lf 101166076755980) (lf 1693419988264583272) (lf 1693419988264583272)) (node (lf 105557411659787) (lf 7453250308979743342630) (lf 105557411659787) (lf 105557411659787))))) (node (node (node (node (lf 1106053) (lf 100064618414134) (lf 1071961176059789350) (lf 1106053)) (node (lf 7046832137) (lf 1035927976699150390) (lf 7046832137) (lf 7046832137)) (node (lf 9002984002601856041108) (lf 1130531060959739942) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2007229) (lf 855780695619272716) (lf 2007229) (lf 2007229))) (node (node (lf 11611119757) (lf 1035953265466703883) (lf 972885284000301124) (lf 11611119757)) (node (lf 11215908654132681342992) (lf 8634058127770183745620) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6376087639) (lf 1130534363252768862) (lf 6376087639) (lf 6376087639)) (node (lf 3408169) (lf 8560081965106489327636) (lf 3408169) (lf 3408169))) (node (node (lf 14563860617) (lf 1053928081825906716) (lf 14563860617) (lf 14563860617)) (node (lf 1581121) (lf 1130484879725854732) (lf 1581121) (lf 1581121)) (node (lf 9076870068535266394310) (lf 7305631303900850290696) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3424599) (lf 6125039693076896153626) (lf 3424599) (lf 3424599))) (node (node (lf 2080595991) (lf 954863182198259764) (lf 2080595991) (lf 2080595991)) (node (lf 126457193447558) (lf 765696606900404250) (lf 126457193447558) (lf 126457193447558)) (node (lf 811091) (lf 8560181037701221892104) (lf 811091) (lf 811091)) (node (lf 85770966892555) (lf 882796797436133414) (lf 85770966892555) (lf 85770966892555)))) (node (node (node (lf 872488965) (lf 1116998269764829248) (lf 8781623047872106397734) (lf 872488965)) (node (lf 1053937981860438154) (lf 1116998268757803072) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1777753) (lf 138001461411888) (lf 1777753) (lf 1777753)) (node (lf 3350935) (lf 8560172032700990390284) (lf 3350935) (lf 3350935))) (node (node (lf 2214731789) (lf 8043555121041219354652) (lf 1071984267011932264) (lf 2214731789)) (node (lf 100067571941522) (lf 1117021358502264918) (lf 100067571941522) (lf 100067571941522)) (node (lf 6913040483) (lf 7969624018563054534664) (lf 6913040483) (lf 6913040483)) (node (lf 3391797) (lf 8560181044298291658772) (lf 3391797) (lf 3391797))) (node (node (lf 972878685320429704) (lf 1026915279751774252) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 869299194036617376) (lf 1103490769752735756) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 8121032777) (lf 1071946880395362312) (lf 8121032777) (lf 8121032777)) (node (lf 3391845) (lf 7453277323980437848090) (lf 3391845) (lf 3391845))) (node (node (lf 35736342732817) (lf 5771952180) (lf 35736342732817) (lf 35736342732817)) (node (lf 12175256455500754599946) (lf 1130496975696117792) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1859795) (lf 7969660049559096819724) (lf 1859795) (lf 1859795)) (node (lf 1026906483658555403) (lf 891809494249029680) (lf 1026906483658555403) (lf 1026906483658555403)))) (node (node (node (lf 1105927) (lf 116554004594699) (lf 909828291610361904) (lf 1105927)) (node (lf 103915728511117) (lf 8486529200181396406336) (lf 103915728511117) (lf 103915728511117)) (node (lf 52232909840411) (lf 134704671424600) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244303) (lf 6493947549655459119124) (lf 3244303) (lf 3244303))) (node (node (lf 12013756563) (lf 819740898920677404) (lf 8560199085085080240196) (lf 12013756563)) (node (lf 105015642841255) (lf 1103464381204840456) (lf 105015642841255) (lf 105015642841255)) (node (lf 57731139264581) (lf 8781316786604770230280) (lf 57731139264581) (lf 57731139264581)) (node (lf 3350935) (lf 792723704437407766) (lf 3350935) (lf 3350935))) (node (node (lf 18143888236565) (lf 8043645201829859950636) (lf 18143888236565) (lf 18143888236565)) (node (lf 15235342531) (lf 134702523645972) (lf 15235342531) (lf 15235342531)) (node (lf 13355929156955920744490) (lf 7969759126551875895304) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3342703) (lf 104464611803168) (lf 3342703) (lf 3342703))) (node (node (lf 15235063971) (lf 136347495612468) (lf 15235063971) (lf 15235063971)) (node (lf 5302214727) (lf 138000119136298) (lf 5302214727) (lf 5302214727)) (node (lf 974951) (lf 7969687071156861091852) (lf 974951) (lf 974951)) (node (lf 981879282806915079) (lf 972885282658123844) (lf 981879282806915079) (lf 981879282806915079)))) (node (node (node (lf 221195) (lf 126453166162006) (lf 7969903263730184568880) (lf 221195)) (node (lf 12819243183) (lf 1026940568519524424) (lf 12819243183) (lf 12819243183)) (node (lf 6241869853) (lf 1130514570432561222) (lf 6241869853) (lf 6241869853)) (node (lf 3293467) (lf 6272640663966070390804) (lf 3293467) (lf 3293467))) (node (node (lf 1237015) (lf 954848888547246108) (lf 1237015) (lf 1237015)) (node (lf 21072592938) (lf 1103489669972656136) (lf 21072592938) (lf 21072592938)) (node (lf 1892455) (lf 738675010411118600) (lf 1892455) (lf 1892455)) (node (lf 3457353) (lf 8560081966206000955414) (lf 3457353) (lf 3457353))) (node (node (lf 121506572230797) (lf 8634031084182186917932) (lf 121506572230797) (lf 121506572230797)) (node (lf 1026937276495052932) (lf 138001461198870) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7449960495) (lf 882809989696618504) (lf 7449960495) (lf 7449960495)) (node (lf 3187075) (lf 882806692772347936) (lf 3187075) (lf 3187075))) (node (node (lf 3691307043) (lf 8486367065097252634678) (lf 3691307043) (lf 3691307043)) (node (lf 14698569875) (lf 1130496976098770982) (lf 14698569875) (lf 14698569875)) (node (lf 136905775456441) (lf 1044925282899525644) (lf 136905775456441) (lf 136905775456441)) (node (lf 9328721972) (lf 7231916401692590342182) (lf 9328721972) (lf 9328721972))))) (node (node (node (node (lf 1597573) (lf 100064618528822) (lf 8560172046994641551398) (lf 1597573)) (node (lf 162734700625928) (lf 8634058111277509328950) (lf 162734700625928) (lf 162734700625928)) (node (lf 52232775721031) (lf 138001058709546) (lf 52232775721031) (lf 52232775721031)) (node (lf 25636552814) (lf 8560081960708442816524) (lf 25636552814) (lf 25636552814))) (node (node (lf 647185) (lf 1117018061242564708) (lf 909835988728627270) (lf 647185)) (node (lf 12953460909) (lf 9150611997831264501844) (lf 12953460909) (lf 12953460909)) (node (lf 1826974) (lf 5534653800828964536328) (lf 1826974) (lf 1826974)) (node (lf 3195179) (lf 909828289731313684) (lf 3195179) (lf 3195179))) (node (node (lf 14563942549) (lf 8634058096983858167836) (lf 14563942549) (lf 14563942549)) (node (lf 106115691421881) (lf 1103469879031496716) (lf 106115691421881) (lf 106115691421881)) (node (lf 9076870068535266164902) (lf 8560009900915381501960) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3391835) (lf 7305631313796454940698) (lf 3391835) (lf 3391835))) (node (node (lf 10805829783) (lf 1035927976698888244) (lf 10805829783) (lf 10805829783)) (node (lf 57730333745223) (lf 138001461231642) (lf 57730333745223) (lf 57730333745223)) (node (lf 2023669) (lf 8191327221019652587528) (lf 2023669) (lf 2023669)) (node (lf 774704907143184412) (lf 999890387747979302) (lf 774704907143184412) (lf 774704907143184412)))) (node (node (node (lf 4630618117) (lf 9060401224) (lf 104465954062378) (lf 4630618117)) (node (lf 26941055131661) (lf 8486457142587358347328) (lf 26941055131661) (lf 26941055131661)) (node (lf 5973401673) (lf 1103492971191943216) (lf 5973401673) (lf 5973401673)) (node (lf 3178761) (lf 8781541968785162420236) (lf 3178761) (lf 3178761))) (node (node (lf 3288604689) (lf 9150359765465805717532) (lf 972886383914582086) (lf 3288604689)) (node (lf 30239992635415) (lf 9150621008329054142554) (lf 30239992635415) (lf 30239992635415)) (node (lf 15504023779) (lf 5534689829625983565832) (lf 15504023779) (lf 15504023779)) (node (lf 3522869) (lf 8560289130689348747284) (lf 3522869) (lf 3522869))) (node (node (lf 6107144219) (lf 7084369473998944649260) (lf 6107144219) (lf 6107144219)) (node (lf 5033730115) (lf 1130522263121756172) (lf 5033730115) (lf 5033730115)) (node (lf 16712016101) (lf 7231871349203642138632) (lf 16712016101) (lf 16712016101)) (node (lf 3539301) (lf 909828290133966874) (lf 3539301) (lf 3539301))) (node (node (lf 10805829789) (lf 128649974579252) (lf 10805829789) (lf 10805829789)) (node (lf 14698504387) (lf 138001461280800) (lf 14698504387) (lf 14698504387)) (node (lf 991349) (lf 7231799293808627335180) (lf 991349) (lf 991349)) (node (lf 1035913685531148316) (lf 12752191652) (lf 1035913685531148316) (lf 1035913685531148316)))) (node (node (node (lf 581639) (lf 1035944471588290644) (lf 909831590145245232) (lf 581639)) (node (lf 846773498580123788) (lf 9150639008433912496192) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 12765570287955624935450) (lf 138004682702958) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3178773) (lf 7305604288900155785236) (lf 3178773) (lf 3178773))) (node (node (lf 46732801187861) (lf 8412535038512355262492) (lf 8560199086184591867974) (lf 46732801187861)) (node (lf 7010591510958326464662) (lf 1103469878763061256) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 13134604257418583777378) (lf 6124994647185017716744) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 3506497) (lf 855775198732140566) (lf 3506497) (lf 3506497))) (node (node (lf 18143888187405) (lf 9150449846254446313516) (lf 18143888187405) (lf 18143888187405)) (node (lf 46734143692867) (lf 1130522263658627092) (lf 46734143692867) (lf 46734143692867)) (node (lf 1126030764498763946) (lf 7231916385199915925512) (lf 1126030764498763946) (lf 1126030764498763946)) (node (lf 3424627) (lf 828753601639006240) (lf 3424627) (lf 3424627))) (node (node (lf 12013887651) (lf 1117012562409111604) (lf 12013887651) (lf 12013887651)) (node (lf 7449731143) (lf 16443228324) (lf 7449731143) (lf 7449731143)) (node (lf 7986798647) (lf 855771899526119436) (lf 7986798647) (lf 7986798647)) (node (lf 1035922481624170540) (lf 1044943976207810630) (lf 1035922481624170540) (lf 1035922481624170540)))) (node (node (node (lf 1269899) (lf 136347495612427) (lf 8191327243009885143088) (lf 1269899)) (node (lf 16040452267) (lf 1035953265466703944) (lf 16040452267) (lf 16040452267)) (node (lf 14832853205) (lf 1103512763877933126) (lf 14832853205) (lf 14832853205)) (node (lf 3440925) (lf 7305658332095684329492) (lf 3440925) (lf 3440925))) (node (node (lf 84023517546408279781031942) (lf 1035913683047874588) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12953559213) (lf 909801899371872264) (lf 12953559213) (lf 12953559213)) (node (lf 61029808365639) (lf 855768600722751496) (lf 61029808365639) (lf 61029808365639)) (node (lf 3244363) (lf 1044936278686892054) (lf 3244363) (lf 3244363))) (node (node (lf 103914386137229) (lf 1116987273641639980) (lf 103914386137229) (lf 103914386137229)) (node (lf 47834058006599) (lf 1130512368188047382) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040943847) (lf 999903580008464392) (lf 16040943847) (lf 16040943847)) (node (lf 3416479) (lf 909831589071503392) (lf 3416479) (lf 3416479))) (node (node (lf 30239724199971) (lf 981884780365283382) (lf 30239724199971) (lf 30239724199971)) (node (lf 48933972254741) (lf 138001461329958) (lf 48933972254741) (lf 48933972254741)) (node (lf 1121531563521933496) (lf 855775198061051916) (lf 1121531563521933496) (lf 1121531563521933496)) (node (lf 5771788299) (lf 882806693175001126) (lf 5771788299) (lf 5771788299)))))) (node (node (node (node (node (lf 286727) (lf 126452897726516) (lf 1044936279760633894) (lf 286727)) (node (lf 1035923583015338118) (lf 954863182332723254) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 119311307530437) (lf 909818392046288934) (lf 119311307530437) (lf 119311307530437)) (node (lf 2056411) (lf 8560036924712169029644) (lf 2056411) (lf 2056411))) (node (node (lf 9887580933094851559428) (lf 1035947767908483083) (lf 111063426596938) (lf 9887580933094851559428)) (node (lf 1450033) (lf 1117021358502264904) (lf 1450033) (lf 1450033)) (node (lf 1810589) (lf 1130531063375659082) (lf 1810589) (lf 1810589)) (node (lf 3244321) (lf 828755799856988180) (lf 3244321) (lf 3244321))) (node (node (lf 10134659209) (lf 8412670146501176623132) (lf 10134659209) (lf 10134659209)) (node (lf 106115691372703) (lf 1130522262853320712) (lf 106115691372703) (lf 106115691372703)) (node (lf 108203214755541699262988326) (lf 8191047997842755108872) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3391829) (lf 7453367393773962166294) (lf 3391829) (lf 3391829))) (node (node (lf 8117414157133615939724) (lf 8486529189186280128556) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 98531217785703672605851654) (lf 1103509462121775126) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040927409) (lf 7969876220142187741192) (lf 16040927409) (lf 16040927409)) (node (lf 3359103) (lf 8191246169420499304480) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1204363) (lf 1035927976698888203) (lf 8560181054193896308774) (lf 1204363)) (node (lf 7181017131) (lf 9150620988537844842550) (lf 7181017131) (lf 7181017131)) (node (lf 47834326425623) (lf 1130514568553513002) (lf 47834326425623) (lf 47834326425623)) (node (lf 3195139) (lf 1071957875780075532) (lf 3195139) (lf 3195139))) (node (node (lf 1302667) (lf 1117019160754192486) (lf 972888582535184458) (lf 1302667)) (node (lf 3557187603) (lf 1035947767908483158) (lf 3557187603) (lf 3557187603)) (node (lf 6241853473) (lf 6272523563778688778248) (lf 6241853473) (lf 6241853473)) (node (lf 3391789) (lf 1044939577087557652) (lf 3391789) (lf 3391789))) (node (node (lf 14563942537) (lf 9150638988642703196188) (lf 14563942537) (lf 14563942537)) (node (lf 106115691323553) (lf 1130496974353940492) (lf 106115691323553) (lf 106115691323553)) (node (lf 7047274597) (lf 101166076723208) (lf 7047274597) (lf 7047274597)) (node (lf 3375457) (lf 101166076870682) (lf 3375457) (lf 3375457))) (node (node (lf 14966579355) (lf 105558888153140) (lf 14966579355) (lf 14966579355)) (node (lf 57729259970569) (lf 999883787524096026) (lf 57729259970569) (lf 57729259970569)) (node (lf 2056439) (lf 738671712144621580) (lf 2056439) (lf 2056439)) (node (lf 954848892238331932) (lf 104465014489130) (lf 954848892238331932) (lf 954848892238331932)))) (node (node (node (lf 13221568645) (lf 126452897726536) (lf 8560172049193664806954) (lf 13221568645)) (node (lf 103915728511147) (lf 1035933474257289280) (lf 103915728511147) (lf 103915728511147)) (node (lf 66526426865737) (lf 1130534360165761072) (lf 66526426865737) (lf 66526426865737)) (node (lf 3178765) (lf 8560262104693537964044) (lf 3178765) (lf 3178765))) (node (node (lf 5570224147) (lf 85767678754844) (lf 999917877283504216) (lf 5570224147)) (node (lf 11437512780695877238806) (lf 16845668469) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15504007363) (lf 828743704423596040) (lf 15504007363) (lf 15504007363)) (node (lf 3522871) (lf 7453178242589612261398) (lf 3522871) (lf 3522871))) (node (node (lf 120407060603027) (lf 8412535047308448284716) (lf 120407060603027) (lf 120407060603027)) (node (lf 6644359235) (lf 1130485979774369812) (lf 6644359235) (lf 6644359235)) (node (lf 61030211084331) (lf 8560036922513145774088) (lf 61030211084331) (lf 61030211084331)) (node (lf 3391851) (lf 1071961175254482970) (lf 3391851) (lf 3391851))) (node (node (lf 1335331) (lf 1035944469373550644) (lf 1335331) (lf 1335331)) (node (lf 1810635) (lf 1130525562998865952) (lf 1810635) (lf 1810635)) (node (lf 2007269) (lf 6125012663782550487052) (lf 2007269) (lf 2007269)) (node (lf 1116978478823964700) (lf 122058140057694) (lf 1116978478823964700) (lf 1116978478823964700)))) (node (node (node (lf 1122313) (lf 1117009265149542484) (lf 7969876242132420296752) (lf 1122313)) (node (lf 3288719399) (lf 1053958868151468104) (lf 3288719399) (lf 3288719399)) (node (lf 9224371956933029675162) (lf 138003609010270) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3227927) (lf 855771900062990356) (lf 3227927) (lf 3227927))) (node (node (lf 14295408787) (lf 7822284264148849655836) (lf 8191327257303536304202) (lf 14295408787)) (node (lf 9076653868811560468630) (lf 1103473177297993736) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 128108474425509) (lf 7305586267904576503816) (lf 128108474425509) (lf 128108474425509)) (node (lf 3211591) (lf 8191102048734865047574) (lf 3211591) (lf 3211591))) (node (node (lf 88521223397525) (lf 1035922479140896812) (lf 88521223397525) (lf 88521223397525)) (node (lf 14295802051) (lf 1130491477466808342) (lf 14295802051) (lf 14295802051)) (node (lf 7315742765) (lf 882806691161735176) (lf 7315742765) (lf 7315742765)) (node (lf 3375481) (lf 7969741125347505913888) (lf 3375481) (lf 3375481))) (node (node (lf 125355869642914) (lf 1117019159478976564) (lf 125355869642914) (lf 125355869642914)) (node (lf 5704933443) (lf 138002266619978) (lf 5704933443) (lf 5704933443)) (node (lf 136356019617974) (lf 8781370831999322030092) (lf 136356019617974) (lf 136356019617974)) (node (lf 1116987274916986924) (lf 1071975469576732760) (lf 1116987274916986924) (lf 1116987274916986924))))) (node (node (node (node (lf 286739) (lf 136348502523956) (lf 972881984257458214) (lf 286739)) (node (lf 3288653833) (lf 8634031089679745056822) (lf 3288653833) (lf 3288653833)) (node (lf 121510330671253) (lf 1103500667102363686) (lf 121510330671253) (lf 121510330671253)) (node (lf 2056413) (lf 7453250294686092181516) (lf 2056413) (lf 2056413))) (node (node (lf 95118293049477) (lf 1117012562409111563) (lf 130854635896942) (lf 95118293049477)) (node (lf 3288702993) (lf 1117009263874195540) (lf 3288702993) (lf 3288702993)) (node (lf 778331) (lf 1130531064315183192) (lf 778331) (lf 778331)) (node (lf 3260711) (lf 7231916391796985692180) (lf 3260711) (lf 3260711))) (node (node (lf 12416458903) (lf 981870486714236956) (lf 12416458903) (lf 12416458903)) (node (lf 105565935485086) (lf 1130531058946473992) (lf 105565935485086) (lf 105565935485086)) (node (lf 135805324288167) (lf 828750301493461000) (lf 135805324288167) (lf 135805324288167)) (node (lf 3539285) (lf 8560181045397803286550) (lf 3539285) (lf 3539285))) (node (node (lf 2214846491) (lf 9150638997438796218412) (lf 2214846491) (lf 2214846491)) (node (lf 13356253318) (lf 1130491477735243802) (lf 13356253318) (lf 13356253318)) (node (lf 974947) (lf 7453376393276635529224) (lf 974947) (lf 974947)) (node (lf 3473791) (lf 765703207124287526) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1597587) (lf 105562444988480) (lf 8781559997477323096102) (lf 1597587)) (node (lf 129204227498147) (lf 1026926274868215872) (lf 129204227498147) (lf 129204227498147)) (node (lf 103367511432038939215151126) (lf 1130531061228175402) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3260675) (lf 1044939576550686732) (lf 3260675) (lf 3260675))) (node (node (lf 1433759) (lf 6715389547731715719196) (lf 1071975470918910040) (lf 1433759)) (node (lf 417811) (lf 1117018059967332438) (lf 417811) (lf 417811)) (node (lf 193520355442720) (lf 7231754255613330292744) (lf 193520355442720) (lf 193520355442720)) (node (lf 3178801) (lf 7453376399873705295892) (lf 3178801) (lf 3178801))) (node (node (lf 972865490509791368) (lf 954857684640104492) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 869299194305118384) (lf 134702926233612) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 66527500738633) (lf 972867688593031176) (lf 66527500738633) (lf 66527500738633)) (node (lf 3514795) (lf 7453232287984164061210) (lf 3514795) (lf 3514795))) (node (node (lf 8191210140627843104918) (lf 1053947873035026484) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12101532535098123534344) (lf 134701181567008) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 2056419) (lf 855765302456254476) (lf 2056419) (lf 2056419)) (node (lf 981870489734168604) (lf 101166882258992) (lf 981870489734168604) (lf 981870489734168604)))) (node (node (node (lf 11074183301) (lf 136347495497739) (lf 104465954111536) (lf 11074183301)) (node (lf 103915460059277) (lf 8486484164185122619456) (lf 103915460059277) (lf 103915460059277)) (node (lf 16644776148) (lf 138001998348358) (lf 16644776148) (lf 16644776148)) (node (lf 3293453) (lf 8781695091172493295628) (lf 3293453) (lf 3293453))) (node (node (lf 14161191059) (lf 1053928081825628188) (lf 1071984267414585448) (lf 14161191059)) (node (lf 105015777091735) (lf 1130480481410842632) (lf 105015777091735) (lf 105015777091735)) (node (lf 8634112179769926238370) (lf 7969660047360073564168) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3473723) (lf 7969714098252183502870) (lf 3473723) (lf 3473723))) (node (node (lf 981870491076804746) (lf 864785691287486508) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 15235326147) (lf 137999716352020) (lf 15235326147) (lf 15235326147)) (node (lf 13355938164705535475786) (lf 855777396815904776) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3195245) (lf 747687708834709536) (lf 3195245) (lf 3195245))) (node (node (lf 11208532131) (lf 125351037157428) (lf 11208532131) (lf 11208532131)) (node (lf 1613965) (lf 134701315817510) (lf 1613965) (lf 1613965)) (node (lf 8121147495) (lf 7231817308207136849932) (lf 8121147495) (lf 8121147495)) (node (lf 954857688331354156) (lf 111063426433098) (lf 954857688331354156) (lf 954857688331354156)))) (node (node (node (lf 9195012228) (lf 125353654517846) (lf 7969885249331675054128) (lf 9195012228)) (node (lf 7449468967) (lf 126450683002952) (lf 7449468967) (lf 7449468967)) (node (lf 1810525) (lf 1103500669115629636) (lf 1810525) (lf 1810525)) (node (lf 3195163) (lf 7969714097152671875092) (lf 3195163) (lf 3195163))) (node (node (lf 14295408773) (lf 8486367050803601473564) (lf 8781695136252470034526) (lf 14295408773)) (node (lf 16711688377) (lf 134702523547656) (lf 16711688377) (lf 16711688377)) (node (lf 1099005867797004452) (lf 8559964864919107715080) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3342663) (lf 7305703369191469744150) (lf 3342663) (lf 3342663))) (node (node (lf 86322065875085) (lf 8043735273822407524396) (lf 86322065875085) (lf 86322065875085)) (node (lf 14295801989) (lf 1130500273559961622) (lf 14295801989) (lf 14295801989)) (node (lf 7449960551) (lf 999900281473581064) (lf 7449960551) (lf 7449960551)) (node (lf 3473785) (lf 7305703374689027883040) (lf 3473785) (lf 3473785))) (node (node (lf 125355869642884) (lf 864791189785149494) (lf 125355869642884) (lf 125355869642884)) (node (lf 14295916739) (lf 138004279885928) (lf 14295916739) (lf 14295916739)) (node (lf 1693419988264583256) (lf 104464611639308) (lf 1693419988264583256) (lf 1693419988264583256)) (node (lf 105562444922932) (lf 8781415882289246978086) (lf 105562444922932) (lf 105562444922932))))) (node (node (node (node (lf 1138821) (lf 100064886849590) (lf 7305793449980110340134) (lf 1138821)) (node (lf 162730942447624) (lf 1053942375477067830) (lf 162730942447624) (lf 162730942447624)) (node (lf 9003002017000365523092) (lf 1103512761730449446) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1810621) (lf 7231916387398939181068) (lf 1810621) (lf 1810621))) (node (node (lf 774704907278172292) (lf 1035953267949748324) (lf 999906881764573252) (lf 774704907278172292)) (node (lf 106114751783085) (lf 9150566961834990714964) (lf 106114751783085) (lf 106114751783085)) (node (lf 1827034) (lf 1103512766159634536) (lf 1827034) (lf 1827034)) (node (lf 3457321) (lf 8781442893991406600212) (lf 3457321) (lf 3457321))) (node (node (lf 14564139159) (lf 1116978477548617756) (lf 14564139159) (lf 14564139159)) (node (lf 21475369008) (lf 1130485979237498892) (lf 21475369008) (lf 21475369008)) (node (lf 9076870068535266394278) (lf 7453205256490795139080) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3490135) (lf 828750302701420570) (lf 3490135) (lf 3490135))) (node (node (lf 6375596059) (lf 100061329932340) (lf 6375596059) (lf 6375596059)) (node (lf 48933166964805) (lf 1130496975293464602) (lf 48933166964805) (lf 48933166964805)) (node (lf 811059) (lf 8781541966586139164680) (lf 811059) (lf 811059)) (node (lf 9060401163) (lf 891803996690890790) (lf 9060401163) (lf 9060401163)))) (node (node (node (lf 1409359877) (lf 1116998270033264704) (lf 8560289140584953397286) (lf 1409359877)) (node (lf 1053936882281627786) (lf 954868679890862144) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 5973401685) (lf 1103489672657010736) (lf 5973401685) (lf 5973401685)) (node (lf 3449251) (lf 7453376395475658784780) (lf 3449251) (lf 3449251))) (node (node (lf 3288473613) (lf 8412490002516081475612) (lf 891820491110137924) (lf 3288473613)) (node (lf 169332575739954) (lf 8486529214475047567450) (lf 169332575739954) (lf 169332575739954)) (node (lf 7181475939) (lf 8190984947447971807240) (lf 7181475939) (lf 7181475939)) (node (lf 3424565) (lf 8560199058696801173524) (lf 3424565) (lf 3424565))) (node (node (lf 972878685320413320) (lf 1035922479140732972) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 869298094524989600) (lf 1130512367516958732) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 15638257893) (lf 6494001586253917896712) (lf 15638257893) (lf 15638257893)) (node (lf 3424613) (lf 104465953931290) (lf 3424613) (lf 3424613))) (node (node (lf 2214830097) (lf 119852807815220) (lf 2214830097) (lf 2214830097)) (node (lf 12175328513094792527882) (lf 1130500274231050272) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1859763) (lf 8559955859918876213260) (lf 1859763) (lf 1859763)) (node (lf 1026906486276390940) (lf 909823892758544432) (lf 1026906486276390940) (lf 1026906486276390940)))) (node (node (node (lf 73735) (lf 116557561380948) (lf 972878686393663536) (lf 73735)) (node (lf 103915460010125) (lf 8634103152771341254720) (lf 103915460010125) (lf 103915460010125)) (node (lf 50033349713947) (lf 138003608961118) (lf 50033349713947) (lf 50033349713947)) (node (lf 3260687) (lf 828747003763834900) (lf 3260687) (lf 3260687))) (node (node (lf 14161240211) (lf 7822239228152575868956) (lf 8560262135479863541828) (lf 14161240211)) (node (lf 105015642841239) (lf 1130485978969063432) (lf 105015642841239) (lf 105015642841239)) (node (lf 59930162520133) (lf 5682272789415183171592) (lf 59930162520133) (lf 59930162520133)) (node (lf 3375425) (lf 101166076837910) (lf 3375425) (lf 3375425))) (node (node (lf 18143888236557) (lf 8412580083304722071596) (lf 18143888236557) (lf 18143888236557)) (node (lf 15235375299) (lf 138001461182484) (lf 15235375299) (lf 15235375299)) (node (lf 131407411765419) (lf 8191120055436793167880) (lf 131407411765419) (lf 131407411765419)) (node (lf 3482023) (lf 891802896910827552) (lf 3482023) (lf 3482023))) (node (node (lf 11476983971) (lf 1026940568519524404) (lf 11476983971) (lf 11476983971)) (node (lf 6375989323) (lf 138000521789488) (lf 6375989323) (lf 6375989323)) (node (lf 974935) (lf 8191048000041778364428) (lf 974935) (lf 974935)) (node (lf 981879286095626284) (lf 1044942876696182852) (lf 981879286095626284) (lf 981879286095626284)))) (node (node (node (lf 352267) (lf 128649974693899) (lf 8191264192615101841456) (lf 352267)) (node (lf 16040468655) (lf 1035947767908483144) (lf 16040468655) (lf 16040468655)) (node (lf 761941) (lf 1103500669249847366) (lf 761941) (lf 761941)) (node (lf 3326235) (lf 6494001592850987663380) (lf 3326235) (lf 3326235))) (node (node (lf 10256632915856606773254) (lf 85767678918684) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 21072592922) (lf 1130511267736879112) (lf 21072592922) (lf 21072592922)) (node (lf 61029942616135) (lf 6125012661583527231496) (lf 61029942616135) (lf 61029942616135)) (node (lf 3490121) (lf 891813891356016662) (lf 3490121) (lf 3490121))) (node (node (lf 103914654638229) (lf 9150539918246993887276) (lf 103914654638229) (lf 103914654638229)) (node (lf 1630279) (lf 1103489670912180246) (lf 1630279) (lf 1630279)) (node (lf 7449927759) (lf 891817188951375880) (lf 7449927759) (lf 7449927759)) (node (lf 3219847) (lf 891813892027105312) (lf 3219847) (lf 3219847))) (node (node (lf 3691372583) (lf 9150449851752004452406) (lf 3691372583) (lf 3691372583)) (node (lf 981901281160872082) (lf 1130500274633703462) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 136905775325369) (lf 6272640659568023879692) (lf 136905775325369) (lf 136905775325369)) (node (lf 116557292929076) (lf 7453277330577507614758) (lf 116557292929076) (lf 116557292929076))))) (node (node (node (node (lf 1138823) (lf 100064886964278) (lf 8781532975879558823974) (lf 1138823)) (node (lf 1400875) (lf 9150566945342316298294) (lf 1400875) (lf 1400875)) (node (lf 52232775720983) (lf 138001461362730) (lf 52232775720983) (lf 52232775720983)) (node (lf 25636552798) (lf 882806691430170636) (lf 25636552798) (lf 25636552798))) (node (node (lf 253963) (lf 1053968763756265483) (lf 972886383511928902) (lf 253963)) (node (lf 105564995961004) (lf 8634112170965712289876) (lf 105564995961004) (lf 105564995961004)) (node (lf 14967062686) (lf 5682227753418909384712) (lf 14967062686) (lf 14967062686)) (node (lf 3244331) (lf 999900282278887444) (lf 3244331) (lf 3244331))) (node (node (lf 12416360585) (lf 9150566931048665137180) (lf 12416360585) (lf 12416360585)) (node (lf 106115691421873) (lf 1130491476795719692) (lf 106115691421873) (lf 106115691421873)) (node (lf 9076870067985174806694) (lf 8781370829800298774536) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3440987) (lf 7453205266386399789082) (lf 3440987) (lf 3440987))) (node (node (lf 12819112095) (lf 1053942375476805684) (lf 12819112095) (lf 12819112095)) (node (lf 48933166964745) (lf 1103489671180615706) (lf 48933166964745) (lf 48933166964745)) (node (lf 2056437) (lf 8560262102494514708488) (lf 2056437) (lf 2056437)) (node (lf 85771235524636) (lf 1044926384021766182) (lf 85771235524636) (lf 85771235524636)))) (node (node (node (lf 4630683653) (lf 9328836680) (lf 909828291207708714) (lf 4630683653)) (node (lf 59926672416811) (lf 8634031095177303195712) (lf 59926672416811) (lf 59926672416811)) (node (lf 8120901719) (lf 1130514568956166192) (lf 8120901719) (lf 8120901719)) (node (lf 3211529) (lf 8191264172823892541452) (lf 3211529) (lf 3211529))) (node (node (lf 1204243) (lf 819740897712701468) (lf 999907981678854214) (lf 1204243)) (node (lf 65424633159703) (lf 9150639022727563657306) (lf 65424633159703) (lf 65424633159703)) (node (lf 15772459235) (lf 5682263782215928414216) (lf 15772459235) (lf 15772459235)) (node (lf 3359031) (lf 8781695095570539806740) (lf 3359031) (lf 3359031))) (node (node (lf 6107160603) (lf 819749695013699628) (lf 6107160603) (lf 6107160603)) (node (lf 5570601027) (lf 1130525561656688652) (lf 5570601027) (lf 5570601027)) (node (lf 136355080093924) (lf 7305658325498614562824) (lf 136355080093924) (lf 136355080093924)) (node (lf 3359079) (lf 999900282681540634) (lf 3359079) (lf 3359079))) (node (node (lf 106113677910173) (lf 136347495497780) (lf 106113677910173) (lf 106113677910173)) (node (lf 15772246211) (lf 1130511269347491872) (lf 15772246211) (lf 15772246211)) (node (lf 958565) (lf 7453160222693544607756) (lf 958565) (lf 958565)) (node (lf 1053928081825431563) (lf 107764488896580) (lf 1053928081825431563) (lf 1053928081825431563)))) (node (node (node (lf 1122439) (lf 1035944469373550603) (lf 972881984928546864) (lf 1122439)) (node (lf 846771849111306380) (lf 116554004594760) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12765561280206010400794) (lf 134703329296452) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3195157) (lf 7453178241490100633620) (lf 3195157) (lf 3195157))) (node (node (lf 10182836931262867980292) (lf 8486322014807327686684) (lf 8781560015069509140550) (lf 10182836931262867980292)) (node (lf 9076653869361651925158) (lf 1130491476527284232) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 13134604255219359170628) (lf 6272568599774962565128) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3522881) (lf 7231871356900223533078) (lf 3522881) (lf 3522881))) (node (node (lf 10478164982626875818004) (lf 954857684640268332) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 55531042054213) (lf 1130525562193559572) (lf 55531042054213) (lf 55531042054213)) (node (lf 1126030764498567338) (lf 7305703361494888349704) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3473779) (lf 855775199403229216) (lf 3473779) (lf 3473779))) (node (node (lf 15235113123) (lf 1035953265466703924) (lf 15235113123) (lf 15235113123)) (node (lf 7449862223) (lf 16845881508) (lf 7449862223) (lf 7449862223)) (node (lf 7986667575) (lf 7231844329804901122060) (lf 7986667575) (lf 7986667575)) (node (lf 1053936879865249836) (lf 972888581193007178) (lf 1053936879865249836) (lf 1053936879865249836)))) (node (node (node (lf 1400971) (lf 136348770959446) (lf 8560262124484747264048) (lf 1400971)) (node (lf 12819226791) (lf 1053967664244621384) (lf 12819226791) (lf 12819226791)) (node (lf 1810651) (lf 1130534361642156102) (lf 1810651) (lf 1810651)) (node (lf 3490077) (lf 7453232284685629177876) (lf 3490077) (lf 3490077))) (node (node (lf 12282159251) (lf 1053928081825792028) (lf 12282159251) (lf 12282159251)) (node (lf 12953559197) (lf 1103492968507588616) (lf 12953559197) (lf 12953559197)) (node (lf 65428391780423) (lf 7231817306008113594376) (lf 65428391780423) (lf 65428391780423)) (node (lf 3260747) (lf 891817189890899990) (lf 3260747) (lf 3260747))) (node (node (lf 121506572181645) (lf 8412697176895033917484) (lf 121506572181645) (lf 121506572181645)) (node (lf 56630687899719) (lf 1130514567211335702) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040943791) (lf 1044939576282251272) (lf 16040943791) (lf 16040943791)) (node (lf 3441021) (lf 1044939577892864032) (lf 3441021) (lf 3441021))) (node (node (lf 88859811120685952352403462) (lf 1026920777310076982) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 102762974726248130400632900) (lf 1103489671985922086) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1121531563521802424) (lf 7231871351402665394188) (lf 1121531563521802424) (lf 1121531563521802424)) (node (lf 119855827861556) (lf 891813892429758502) (lf 119855827861556) (lf 119855827861556)))))))
set_option maxRecDepth 524288 in
private def p36927 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x306262ec31505760c2a5b1c20f162631748ea8125023e2f340aa8b62a33f018c13f81cf233e0812648cb45061a094c62391b116263244107919f183147160ca80f6a36f05a48ee4c9199222f348e4830aa36332445e6812518b9324630391b7162631740958c91094a46c28dbcb45061a46dc13f8c1904a6083c62351b783622d1418682530c220c4c18782e9066d2d165a280a723892d165a2830d23de478c5e680b504ea01cc8f88c3123ce471405581ad0352069464a8b8b175a055c0628059193246dc8ea80a504d6306410282bb01ee1994314866f091e050a8e2c30d23de09d48e251e7861a47bc13a91e7238b471418751e7968a0c348f791e3179a00b48e78bad02ae47c4618861104be073c60c826b00b600c405a91b700e6181c30281ad03520f0c64a8b8b19123264062845523cd47ce3bb866ea3e30c348f7824517e547be308860523db0974130807f04f647a28f5c26123d3074411c46e58eea1b928f3c143014a19bc8f2c7770ca500260a1866f0ce618a431886530dfe029400483b4a3c7067c13a91e1864e0c3a186c30d18b94756062805923a9477e308860f0c0a01ec03e8187044e1f028d9c1bb014a46cc34151dd8c0e476e03e814ca3b30c4c13a8336a39b16cc2d3806100c60b8c639430da39a474c1868c4706460a7a8e9c19f064a0c3a186d1c318620c345f9823d168a012c03d91cd179a474458991d302a6025a8e9c057017a46dc132807723a606b40d481a5192a2e2c5d68c9923af031405291d58ca61954314862d0cde199c0a1848b01f1474e18982cd041e30628e8c04b00f6184430781e5012e00b408f8185239f06948d251cd8152470c618830d04ea311c5f9823d168a012c04b827f183202bc02581e5005a46948e6820f023e2c4a8e6c6110c1e0614092820f1625197e3bb865ea3970b34189430d861a079c5f951c9864a31728e3c7890eb147161918c5ca38718148ddc07f2375470604083c2a37f18cc34847478efa1d1a8dec275016146d630391b4a37709ec11a41e783ce006c0f751b9859e0c9418551b7831a181c0c78191175a2e2c4b1c07d23690c361868c7312c546d60688150a3671dd432851b1893632528d7c049012d3266303860507b60f5c63f9145191131ce05580ad0625258e4b1827f04ea3064623820f18e62c4a4b1c30d06160c4c0d6819f12c62c4c62e8323188e083c60c84ed17e5258e62e8bcd192a04ac2528c9089db073c102430d89da169c2cf830d05da17f2186c4ed061a17e462e463780c609fc0e7820689db13b464c8605131e46bc5898537131a12ec2ea89630e8218dc3c6861c92c714844b18504a35f1f8c639cc7300dd3266290830d086a18ea639c5af0b3e011402384f092c7083c2c58c468c77173430e91070bd513b618684350c0e16bc2cf84ef09da46c463989630b9a18743c3836d0c76257c3938473091e12a2639c053235e32642d785a7074231fc6398390a36316bc64c85a712d614b44c68c73a33e145a186c5af0b4e167c648830d18e613bc27685fb1932014c4b583a9235f44ac5894c73861a181429e8c73131d46b600e803103c931ce290830d192225ac29b898d0baa12ec30e878d0c6e1d04281839f072e2c4c63991ab808e44aa8d4c5d5234f1874565c7870c761de63bc860c861b0c3456551a58c0e468603e81509597467c64885af0b4e2e2c5658c990a2e181c8d0841f192a468e0d6849ea34314ac4bd4acb95961484885c5cd2215467e1668c5c861b0b3c62e430b861a02bc18546c78c0a0a0c2c146398c721b1a8cec2f70d9218ec35982b6a2e345c436441d983b2076c2dd519b8b9218628ccc1b1066d465e2e6861ea2c3458436451958ed2464e3be86b4a323176c1bf842ca31f178c8c6c5c505da17fa8c5c5e30b8a0bac2ff515f8b8a457a8c4c1d50065461e0d6849ca30b18ec36b51838bb2187a8c0c319058a45fe36b86bf8f121afa8bec4850c3145ee2408618a2f312a48bbc7070efa1ca28bac0ed03091ade35b83190c6e1b6a8b9c78722e31e24359516f857244e630691390d6d45b62de85eea2d7125c8b4c47f0c31459e15081fb05851d763ae859a8e131db438451658e0a1c6e3c4871aa2c71c6c8b0c7890ecd457e29d85faa2bb18dc36182c4a2b710b438287118f121c428aad1550b7519f633e91598eda1ada8abc29b01614556016802f099d44762d785a12239454e17f8618a2a312a48a7c76b0eda1caa8a6c5c709d9452e2ec82c2a293170421c83e307fd451e0e8824b0461451604083510785450e0d58498a2830bf430c513f8dd644f63a88668a277183439b91398eda1dfa0eac1d303aa16ea89bc065071d44d60408605078544ce24784aca26302ac0e246038b8a180a897c0af038944b6580845516150e460328349072144ae02f806ea253068424d51278c1a0c5c3bd877d0db144962d885a32247121c890c3010c31447e2d885a3223b0bfc88dc4870c31446622c860d0e36445e3c48778a22b09f411a511383ae08c2888c5bd0bda1374887c7690e6b1df439a510d88e2116a885c5ed22131874883c767220b1e243c3510381ae052a880c5bd0a6a11242f850ff8b7a174c2f750fd87de0fc401950fb85520bd287cc1d704f2083287bc47109160fac22c50f5887e112451550f3887e11244fd50f183f608622f5c5bd0bd5) (ReplayFast.packedGroup 6 0x127c5e34629831a2ed40c78191172e47245b64625852a0c348e191b923a602a45af854d041e0634303860515ae2c040ca83c315b200bc8d24295861a099c02d91c30c4a0a541078629024a046c56b8aeb15a601dc0e480c101ee19a43a886a124c208ac925923e8c53083c18691c3164618c4575862d0c5118c65918295061a1894133805b2386047c58b8bd516d22d3c03b81c9018218c49304b17a3862c5c03b807323a22c9a58bcb23052a0c34312826700b6470c58b8b6d23ee03dc33487510cae02941ec83dd24bd2c5e022812b0b3e183c2d8811f0826493c1088b23052a0c34312826700b6184430381c923a207bc0f2818b005200b40a792610ea219a49318b8917062d1c2758b7907fa2c5c0ae88b2a4c703dc06280c11695498602d86570d1e02942bb81fea49f2c8c1078295061a189402d91c30c22183c3038b67176a2b7c9278bb100ee047c5a680c101ee198c8e881e50eea2c7c0c58029005a191c01d814f010a056c5c74b23a48a02f48fd8bb0852b0c3415d830b064a0c548e1820f03ea2c8c14a8aeb23f62f52928c22b0d5f02948f2869c852b01dc133805b0c660a542b986af04561a6e3ba869a964702dc92280bd163e47445d8468da4a22c8a316c3d907ba46ca314c05b061a09a403b80a50caa18b434686530c521a740e4822b0a9a46cc28081ff057618cc18a830aa4bf181c3028c27228a308a92ed247006a021a92dc1c90a0207fa92cc7650d1948fe05d923f0a9a2c0292bc20f15c5494611e8bd4a49f01145d8462583520b3c8dc830b06260c5413d862502264912312d1c9240618925afc20f15d519063b286408c4b4724312811316bb083c56c46258226042408b924f0c4a1a0c5ae820f15bd2d7630381bb02aa2d7424d84a516bd493e02d82690ca202941ec83dd041e46ce30386051602451457d4b51861a09a462d9255249e485c92881a923920b3c8dc8b9306162ecc18a818f022604245748b5100ae05548d9525198b6485c927860716d6495c0c8819924a22eca90bc60500e201d403b8b9317ea069490b524f817a493c5d9525798b62dac02c830d24aa09a405286550c5a199c92480590c0e03e424b849118214956303860507b20f74929cc0b228a3012928d129182103f602c80a5240e03f2927c0bb024a2ba2924c0bf018a4922926c7890d91492e05d80b707922b3a924d1cf1725491e3038605228a0f2459b5245817a02ec56f52438b860adc920d1950bd948fe8e180bd01762ed40928aeaa47b06440ca8b8ea47716cc2d3819f23a60b8c18952398eee192291bc6070c0a2e4c5d28501228a2e8a88bc59b0c1a445c3ac4acb9596187a91ac4dd238f166c8e38732a467012c04b468b8d1648c63bb869ca45f063c0ab80a5010e48b632887750c8d48ae03d8041012d48a6308860f0082010c0c44c7587b20f7463a46358dde029431a865aa44f18b4912c6550149488e3b286e88d231a4439286eca443016c02e8c04a43f18442d985a705c60cdc185521d868610a41c6521b8c0e127a90cc60500ea01dc5cc8c1b242f469413d9215805a08e2909c27b047148468db8bb6a36b063c0c88b99236a2dba907c6070c0a0f641ee91fd987e451461d51f58a9a0d0c22a83baa39301f48da4c5b98b647bc8e1830d239247d460e51f7817e03148e78b96a3eb0c3462d91c904fe184403b91f523ee0cdc185830f05760b640c681ad034a47f2906c0c5240947de8fa830d18b647248f7827f033e47dc59651fb808a44aa8fbc063047a02c430280810fc2153462951f5861a316c8e48c32a3cf020405851c9a3de470c13f80630c0e181416691d306260814053818d035a069401881c7039e0f0c8fa8bd700b2480c5ea91c923f608f459151c984d22f0c59c8ba5190a02f40ab83df23ad316e13f806323ce073c8fb827f061a184462d818d035a06a40d2819f066e0c2c15d91c8a417481c0525205a40a0292904c7650ccd472603d91c9240630cc8fec26916e62eec5cd8059018a02f407b91fd240f199c3b28654a40b18c432b46b18d622bc262dc27f00f6018c05846b1842a316a319c0a50cb20a5431986b0975348145d4819916c948160ca81971709480e03a8077172d479e13f807b00c6479c05852018ade24da8f8c7750cc5479e8f3861104fe01ec8e48259061a06340d681a9034a067c8f8807704da2f5c5b48b9117622fac05e83df23ae01ec0a98155012e01245a751d780b2475a8ffc42901f947f65b98c5700b20f7c05251f984fe018c8fbc2cd040947c613f8063040a0b3460e51e78c2209fc03d91c904b20c343038605003600b401891cf23f206340d6819f012e0f0c0a991e7035247c28f3c02d239e01dc13691e723ed19ce3a88672a3f709b403b86070c0a0f642a6898304561a743148653014a02f45c78455178d479e5eb8b9117622fac5f380c5017a479a8fcc61104fe01ec8e48259061e0c4c16683370386025a8fbc27f23ea0c4c16682d916e547d60d48b68a3e32db45da8c1b172e30ac61380bd04d201d406291e787be115400451c98c0a075c11c51b189ea0e328cfc3150375324619182cd06150c361868bf29717017c5b1c04100dd2d168e680b08c6318c433480f6861b2d14186824d04a630c4623807704ca32440c681ad035206940cf8c9517162eb45e68c9900b202f4052919f16c6)) (q (ReplayFast.packedGroup 6 0x1ad68ce8b4b255e2da49508067253e1a5c357860503e21ad429a862513791ad6563821924fa1dba357c215041e30541668c688d2f2d2c2f792a9233a4ab40f591c90b66169c290814d015602bc0d282e70a6e081a0a6cb4b0bde467403392af16d24a7c95085bd0476472403e80570c22183c30385b30b4e05348d292730196062c126869705ce04fc8858263050649c410791b5183607243574697a55e17bc8ce8b4b16d2184403e8607029a183c8d280cb0316093405f8067253e0ba495085bd158e1da43be86b523721dbc3ab86970576015c0f882cd043202ec1458bbd158e1d9c3c487870b7a49a460f910b232e064407b807707be482a8dcc605247a26ba5b4d1c900fa18442d985a7033646948db802124ce0b9c944825d169f09cc0584ac78b7a48622f7d2af169601f42f7819b234a46dc01692a68bdf2b1c5a591c916d24abc03e919d0576015c03386110b66169c950929f1762173405c819125620b9c0f8928904be09648dc8287025e2d3c21a8037018217bc07b876f0cc61d5c3ba86970c7a086429a806ca56318440d2813f04f609d412c52af9696467403392af25624a7c5ef82cd034a04fc5e88275041e2f5a959d1a50196062a958d2af233a2f6c5ef91e3059a2f5c1078bd0a55f2d2c8ce92a903ca4ab68e485b30b4e00b40e791cf05cd4aae146831aa55301f4308860f0c0e0064027804b029e05440cd818aa54f1844302826104be4a961388238a547164c30f52a19696467403386050c4a4a7c17689e8a5131814944529fa39216cc2d3812d03de0b82948c78b0d971df4365528f80ae02e40c881bb01ee4824343524b834a09fc1874b4ba4962d2c947929f15b14a3e8ce92911732083c947529f823e2e6a948d24b16964a4494ec05f008601ba948d29115b14a6e0328349071d4a469489292a5331a8c392864ea52f2e4494ac253053d4a468ce8213251f4a3c5cd524ba33a2e6c925812515b24a445ce52938b162eaa948c2cd23c64a1a925d2911732184430780db030a2e6c8ce82e924960a549198b90a497181446788f10546492a948c6110c1e036c0c2860525221894467529181b646745cd829525222e741678b8b025d4a468ce8b9b02562b64107928f97260b345ce523380f6094c919528da3c62e62945c76b0db54a260eb827904714a1e5c9820f17314a163038496a50709cc10252818bda49fe30687690efa1dea93ec7570d2d49ee00c80410316053a93cc27309d949de8a784aaa4eb0c8c185519d8c0a46744cf919d05460bdc36986e10f26181491f8a16a43317342f651b5976e083c8fd8ade8d5f48648da8c1b241e2bb411580b90d5d49ce03e860702a20534308860f005a006406581e504a6062a938cb5117ed49b63c5871d8efa1c728cec2a924da170c8ce526da4e2460c936878aa4e3181c302926f93b612544e9526d8efa1b2c8d7526ba4121a7a3b5c76d0ed5196632c80a4a4d32e748e48b74a4cf478c8f75265a3922e6a931c7170e5e1e42383c77d0e0d495e2e182a30571494e1e18c64a49f0c8c5cd524b85ee461618b86c9a30a1b2291fc5d70922187a91ec2a3056d47fe63283d918d5474603e860523a147de0d28312a3a308dc11a802d015e46928e4c1a3239146e603e860723712d5e03e8607006a00dc5988b572373032c0b7814ea35f0aa417b4c238f121e1c8cb4b5f972e15345d2409f850e2d7c62d809f17f6083c5ed91fb15e12d7e04f82870c2216cc2d3828316be0c4c187833718460b8c5fd820f021a2bc2896d12d15b1308e1418b5f013e473430285830a161ac40588b83802e44aa5b2c60722512d7e141809f23860a1c3088605031a06940d481ad033e160c9018337243e144c18582bb16be313c62b83db05160a4c5b98b9b0852031407e4b5f8c0e25544a9849518ad2d36132826717e92d1e02c8c2b184647dc0cc91fe96870f6c1eb92528b3f06a4167831283df032c8e7409f850e027c5a8828323a618443078605162e04fc0d281a90b06167c0c280eb023e0a1c5a88b43050618142c18b4717a2305429b81ee968f0a0c302813f0b0602ac166850b040a073c5f74b43842a2ba45718b23839e07922cfc56d0b3e22b445e85c30546173430e9173056d167e053859f023e2c545918b4302ae2ecc56f850b042a2f2a5a1cb9315b2142c10a8baa96472c94567850b042a2d0a58ac0a7235d167e307859f0b620a5404b922b009a04bc20b844e852b0a545918b1502aa2c6a591c15d02ae2d2a14acb4d171e056c58f409f8c22183c04f856d0506474c14a811f162e04fc0d28185164615b43038b47130a24ec5aec13d0c4b170c3124b478b7a08448854b23915a22f410885c322152c5e17782ed06150a5604f820f04221614587413f86260ba4187409f813e049414a809f162e06348d2802f00fa181c8e4813f061a470c30286290a9a0f0c316cbc303222dfa09fc09f052a06343038605130604fc3168b17824a044c318462d8c0a4694016801903ca2b1c49c86258546467204fc295013e0634133805b2386181c30286251306083c1089257027e2bac5878ad903924694115802d003200bc05f80cb0d3e07a489a8ad30eca13ac580862b15ee0cf401f80128c4b0a540c686250c5a18c48d2802d0032079492b4631a47a2d940c78b668c5b0a54312818d0c0e47245ae8197031e) (q (ReplayFast.packedGroup 6 0xf7c5ab818d00ae01d405286550eca1ba432987770df619443ba8647000206740d480a70c0e18145c4914507860ce41a583c917662c945998b3702ae4972592c07518022c9401c8157010d2cce03a80570a020e1c034839b245e2cca5d9c05717662f045df8c158a024b6a5c4c07507be31945b5c455077315341dc4b57800206740d48b5381722ef22b8c1ab000300045b5820f16de084c2c58b88800315c400092c8965b153460f4001815e03d40008b430d1e15c491d8b2c96a30a748e14b2d84462e3c03a818d00ae083c1098bbb176e2ec45969274968706840d68bbc965b0aec967826b259a0f7c906475b8efa1d6c2cd468f98ce48ec5e346638cce46d22b8c00101ea02bc5d9923b17f900063318b57000215c434782bb24ea2fea347c5710cc62d5c00081ad18222d0c924921704462e4c05c818d015e015c8da928f0cd2055c3a88b250cae4abc0528bf504da162460c457196ae198c00081b101ea2fdc90f8b510007161410a8c14800306b405c8223031a029c02b86070c0a15c43478b2d0d0e1a243b287510c56199c32b8001041e07dc0fa8b99188601d406280a500260f5c19c92b8800302e40c680570002000c01a80f9041e07dc62180a508520f5c9238c3e965b063405c81bb0ae20aec185861103621a3c19b81ad0446083c5cc8c4302aa12945a9812318811a3e2b882bb035a49d462b8bdb04462e6c03a80b9031a015c93c929f183a06ec8ea826b0d1202943a883d707b6193492e8c528ae3088c107868f17322e6c19185708d1f063410780b900ae01d406291b5251e19a40a981570ea215c432b868f233e0c8c596923317b52fce14e833297a302bc302853b0b05198e18a866305760c2c5abc223036203d494281ae8cc70c5405c8223031a015c64c8571172601d48da86630cd21dd43a886470cae2d5c0528bd104462e4c03a8315017202bc1458bf724660a7c592823b17df00d49614b5796862d5a2b8c223041e15c45cc8213252515c60c6820f0172015c03a91b50cd21d4432b868f233e015c0c691b50cd21d4433187750c8e4a5c2b880b9015e015c109829f04764b14954826f17e6161c617927917dd4b1603a80af014e18140e3800504722c9c961c15701094aa603a818d0d1e02bc30281ff09ea160c9308bf3986249e45f9457180ae06348da86690ea21a84347865700ea02e40578605039209ac05281ff09ea0a7c2c1823b04564b0c2b881ad18d54a5e05c818d015e015c94b8075236a19a43a886570d1e1a841078213233e4abc14f929504762f545f781c904d6161c11580a503fe15c45f9519f831a02bc3028bd7039209ac05281ff241e13d42c18c4699330c540d882230c22183c0c38c99252e01d4308860f0362088c0c38057031a4a5c8da820f0cce1d9433880c502a6467c0a184552552310c0d68c34a55302bc94a8beb035a2f7a94bc223015e083c94b8b98a33f184430781b10446061c1e480af17ce083c94a8c3e9933184430781b10446061c0a9818d00ae2e4c03a80c5236a199c3b28671028632641e48c0a993311545abcc11035a2ff2111c1a525962ff40d280af0c0a4a249738b1f04460f7c1ed8c990b06144c6314b1f80ee01cc03c8b270c930f246134223a512069460f81a516ae192497392df258a06940c680af0156029c02b86070c0a088c0a7802d005e02fc1e180f70cd21d4432b86eb014a09b41038c6518d613d4289921d18c519260cd8067017249140598649176d088e0cd806704464b540d28223179a4b9c0c68057163e02925e6c2651869088e97381a5031a015c1118649163e0294136858918d52c7e96f92c5031a015c32a87650cce4b42324c139029a066c05c8b1f07922f345e1422382a64a2409c814d0336063402b80830166192411d8223014a19443ba8683233e073c95481e48c9302cc97392df258a06940c680ab00ae021432586490eca1ddc333865301f60294214826d18c631ac2898392a5cf069c0d28c66a5cb02bc30283d507b231e464a92e38a26160a96fd2df259606945fe52e180ae00e41d3806c9687181c3028b42979b15345e652df857606942768bdea36302bc05580a70c0e181463291450786318c0188339085246c410644ed815e02ac27652dd842a2fba96dc39b070d4b6627a8206a5af02bc302850b0b054b5605c9245176d4b4e1ef8c98979b16245e652d1892203ea966d2cd17952ec65da927917614b3e05c858b17954b362c38bcca5970694964c20f042630d42c58c68a58f083c61a52c5a39206945ba519f831a02bc308825f1762467c14f52c384d6072403b86050cae1a3c05281ff09ea15c42c18c9919294b0613a91f6a57f482433851e5802602948f28626a57b1c943514bd78c0a2f5c60d91e980fe47a295dc2cf24e949e60e89278a5730f0c61f52b783ce07ac95ac1d104b94ac632d838b0ddf1b5437752af80f618141248234a45b48b405252ad80960934953c1d103c94a8632980a4a51301fc944529f82a6055c9198b2ca4f3181403f8245046d49ce140858ca4cf0a7412e51f9839e47e2591c04f1645486602b80b3010a01b48dcc6410c9546d606280f696d311c41f5848b08b51ad603192788d5f069434bc275061d17be04a825e829b019c2d985a7233a2d2c8e492af0bde2da494f86970d5e1ad417381a524e605343c3c21317ed) (ReplayFast.packedGroup 6 0x2c6e0408635878600940584223850602c20a0c07f04fa02c209dc07f0c0a09f411c80310c0e0f0a000c223027602ec059800117322c6c1e4858917dd00060a0819f015e000409d80bb0c6a19a45a98c6b0166491c632854d166230d45a186070c0a29e41e7858b18c20e9c6344b53800205040cf8b368cd3144c2c48c3a8c6b05040d0819f033a04ec0598001251219a45a18c1f0c0e18146338b7518d62cc421483c90c6a2aa25a1c13b016605040d0819f0cdf319c5988455176519266158b2708aa1922334c141033e04ec276c0bb0b1230d20a0c13b017602e40008bb7028232445dd414196a604ee0008223015e181c302813b02822e8c8a2851317dd05069428001251205045b580af02762d0c186826d09da324460e414196d60004276813b0cd2050411192892406063402b80a516f232441868ba116fa18143039145044600049449203031a015c05286530eee1bec0a0866f1796314a337c0ab0cdd2e8609d8c4e96fb00049448c1c96f3194c3bb86fb2406181c3028c1f16e731ac63191450772319232dc65b0149050609d8141033e06843314b6f970a11545bf4b43966e09b4631851318d52cde9448c1e8cdf0ce41c74141a50a04ec276822300024a24901818d00ae0504334866f035e2cdc186826d014a194432a87750eca1a0c333813d16862e145e08bc6968704f4000928902760504111866f035e2cdc186826d09da19a4901818d0c0e181422a8b43228a475c5bf4b438276088c0009289240606348eb8b7c966f13b40008223035e324409d80af0a26313a337c13b0352198a334c6070c0a16249698c7925ca2cda331c6070c0a318c633914508aa31920a0d25f08aa30aa09dc22300024a24901818d00ae2dac5b7813b175a2e5c5d0826d014904ee0a0813a8c6b1534632414196e62dac00092890c0e18140d8819f1686307c635866316ea10a4632854d08aa2aa209dc13b16e62dbc5b5822300024a24901818d00ae050431a80a51842181c30281af18ea0c3231acb7309da088c00092892406063432987770cde050c062863516e9050609d8b7316de2dac11180012512480c0c6805702822de40528669184306b45e6cc1f04da31aa334c0012512088c0c680a700ae181c30281af061a09b45b68c2b0852115460c8c270cd20f0c3a8833906961bac1c2839b18412de630384970caa1d9433386510eea1a0c5b984ed0002088c0c68057035e32445dd8b79178306ec62e91b496f32dcc5b78001015e02ac05386070c0a2e1422a8b7f07862f041a58b7896e72dbc5b5822300024a24901818d00ae03d40d48bcd183e31ac13680a50ca61ddc37d866323ea3192331c22300024a249018b6f031a015c5b58c6b183e09b405280af0156029c303860507862f041a58c6082772dac11180012512480c02b86070c0a04f409d8b73036206740cf8b4316ea307c635842904da2aa42a6866296e731040d68b6b18820c340d480012512181c3028b7318eb09b45b68c2b085215d45544b73988206a4276800119222dbc11192892406063402b80a50caa1d943338b73183210a462b4c4182a613b45de8157166248cc5ef4ba196de2dac0008223015e02ac05386070c0a2fbc1e18bc106962e8260cc05701f12fbe0009289044605345afcb5f17592f2e2a683ba978319543b286e9067200c402b839b25b20e1a5d8c2bb04092dbe5b583dd07b64a1464a4b6b8b1213b25a1cb4318ce067c5e34b339922315a31acc9116e513b60008223031a02bc02b860509da2e6461a81a9035a316c5b78c430b064b5c28980c509ea311461d83a107b610a407c913f0715144e30292e289db2ccc00080af0c0a160c28984f525ae13b411192892406063402b8b430c6a2ed45de8bcb17822f1c13281a907420f6c5b380a508524ac231ac4ed16862ccc00080af0c0a160c28984f525ae088c9449203031a015c0ce819f16ea2d5c6348c6318ce0e8421483db0c6a0e2a599c0012512316c5ab84ed0446015c5994b37a28a3212599d289240606345a18bbd173a31ac60f8c67033a2ccc5ba80a5018a194c3bb86fb16d6198e0c68b33014a19543b286e90c0e181463291b1228a0aec631842901f914462a6925289db088c00092892406063405780ab00ae18442768b3718b616345ab8bb104b209740e783c9040e081428882bb17d6029432a8765173a198c5e64beb98ea31fc1ea8c88979b319c0d58b749763000494280af01562ec45f54bbf8ca202925d9c3c918c92cde0d88b37035a000496b8b89842a31a2276c4890362088c0008b8918b613b40d74bb1839e081c29b81e689db13b45ef4b89891206c459bc00125ae2cda276cc4905a213b25abcbcd183d2cde000822300ce4b7435884ed05a20b340d7400180022cdc5ab800317ed2d5e2c48000966f000410782130b1216146224b338c0e18141eb83db18ca15c68a28c62800300040d48571164b31ac1378bfc8ae300040d48c6b000206a42b88c67000206a45998b2517fa02bc1078bd6964b2ccc1118b25250d2cce1ef8b570446063405380570c0e1814599814d166e480c5cb8b5f014a15348a283c30caa48dc5d1833906961d945d086e925b52cde111927917212cce000819d164a2ec41ef8b57031a015c03a80a5164a19443ba8647000206a403a80af014e181460f8235255e08ec5f78b30964b)))) (q (q (ReplayFast.packedGroup 6 0x6640c88bef18cd2aa602b8aa901492aee1ea851318c52aa602b86550eca199c5d880f68787054401783c2911330fc60d854d188d1e1e03e80b08df7000c94346b1841e302a288c001017202ec9088b288773000c0a680010c0e18142c48b9d0c9201f40a8802f0a220ee41388c1e8ae3181c2b8466f96da4a3c5da46358c0e167e2488aa68ae301f40a88021016113b6372863c8773000c00086070c0a2e7460f807d242a0542001c0010c0e18142cf8003017202ec1dc84ed16522edc03d83c916ea15c41868b2d1836153431a45718506474c5a244ed8772000c05c8570877313b41dc86490b3e000c0598b31079231942a686070c0a18d60358a788c632ff432486070b5e169c302851f18c6140455d44ed800602ec61a8003016619ba1dcc4ed00070ee431886b100060c3462d8635041e4952001c0030d6318c455492d31666319a31ad20f188d18c61dc86350df61ac462d86308d631bec001c6350002019c14183130b0a000c16686b0800718d444480028df70ee42cf807500ae181c30286690f0e4a245ab80a50ca61ddc37d8aa915922dcc5648aa90cd201d402b863507721e1c9448b57014a194c3bb86fb0ca21dd4323859f0c922eec63283c917422cc2564cb370f0d2aa631a87870c0a0a042c1850b17111e1e3c386349113083c31a4787841e2ff2334c18f1802222231ac3b90b3e0004303860515922aa43348c4718b62fdc3c38635165a306c2a682f3042630cc58b89db157e0adc2e69240965b09ec5b5478798b62fdc62386110c0e16bc2d3860506ee140428f8abb0f0e087c2a68227187e26041e4825c8f0f306c13d8bd68cd32aa41dc85850506311459686690f0d2cb600082830c0a160c18985850b5e169c1bb851b059a30ca554c3b9186918d6303860523f918c61078c048aeb2d341358bf68773167c00086070c0a0a1c1dc806304e615d431886690c9202c42b9888a8c6309cc1bb8b790b122faa2bac3b904e600042ba863123c62d944444575877209cc9448063050e167c09c80010c22183c30386050aea18d48f1830f06260c5415d82d90cd20c345548b79016201ec44581870a9a1ec45e1815716712aa60008bb516da0314058928f00f6055c59346358aea0ee41398063050e167c00086690c922de459680b08aeb0ee4139859f0002181c5e58313057616241868aa90aea127c31a4aa997960ee4000827306260b64944859f00ea015c5b68b7904da2dfc0528bbb182a194a2bac0750c0e18140628429155215d407e4bcb877209cc944859f00ea000402b8589179a029432987770df6307c3248b7917763192596cb2d18c92eee1a18bca96df12445544889832e319a1dcc3b904ea00041878323239a167c303860511122de42c480b118160c3403f888b0a9a2fd2444c3b90b3e1624186827500020c3c19191cd0c0e18144448c4f228a314c058807f1116153460e4889877209d4000830f064647342cf86070b5e169c1bb8b6f061a147c2808889016122162de910a8ae3000413a830f0646478c5dd43b98b3e00043038605077216248ff88850ae10ee600086070772127c63343b98b3e01d400080570c0e18140cb8589164a192405286530eee1bec4428c6300ca45146328b2d016209c41dc4b2d8c0e181403f8b2d111522163248bfd0c0e16bc2d3860506ee140428f888511122aec0588271183e0a641138980982b1ddc37d4b4384e22d0a1dcc3b9183d19be598866f183d3046052920701f130063038befa2522ef2318c139031e18c45de8bc185b20c4a5d9c60722692d3e0318b4e96df16bc2d3860516dd144e140851296df09dc2c185870a35167e2cf8b338c0e000424f46358c6a2cca337c271255d167e5e0859f18ce19bc599cc111666316a337c59f0c6b18d4000827517660c3a31ac20f1885167e0008b6f0c6a167c059866f04fe2de22cfc59f178218d4324826d25a6065c03a8057014a19443ba864717de316c61a8ba10cdd2fbe5b78635000209cc5bc4ba1847a2f9a31acb6f0c6a2e84059866f04ea2fba5d0cbc116de18d432480810c0e18141e1834b0672098c8a292d3032e01d402b80a50caa1d943748c1504ea30045d08501180930565e0864900ae198c5fe8c1518c130169388bfa980330141078c3a8c6b2dbc30286070102000431a459f978200042cf9289183e09fc189830f18b60aec16c831523c62db45da80c5027a4a3a2cfc59f180209ec13892c717f930062cf8b6f0c0e18145a3c081047200c41e14649861a31aa2cfc6050c0e2dbc8a28bc125a6065c03a805718622fd460f826f168e1924913859e968f307c13a8b7c8b3f199c000831305762d1c5b6859f18392fbe1e48b288c930204000860501662d4c3244be7806a02225b7c45516de319413f827518012dd605c80bb16ea2f0a5b7cbc108aa32245f38c2704da4b4c0cb807500ae2dbc05280b901762f0c61f91e318c92dbe22a81970002015c32a87650cce3194189830f05762fbc5b78c0a97cf11545f34c019816083c61f4be78c0a01fc11c81d117cd2fbe1078c53064630fa5e0c48f0b121614621821519252ece1918c5696df0b648da8b6e9743015c1ed922717412ca605d80b316512e8602b86e9070e0e6c600820f18712df660d820f17e92de6303860516352dd68f18c3e96d7181403f8b538472008c5a1c07f0161) (q (ReplayFast.packedGroup 6 0x17142fe46018b8a18022ffc5c50bfd2c1e03e9102829701f40a5414980fa05220a7c07d029d11b6303846c872701941c940038766000a32ac07f0ca92c0600091b295f717848af4af786a244da579c06321f12bc60008b1295db00045854aeb80022c1a574c00116012b8e0008afa95bf000457b4ad980022bb256bc00115d52b4e0008ae8959f000456f4ac980022b5a55dc00115a52aa60008ace92f3000456c491d80022bca444c001161d0d6626083588e0708ec0f246fb999a056c65946e98ae23fb2358c4cb00651aae35c86a38eae1aaa12cc20f1a05060e17e82588303060c30b81808d3b1a740ab81551b651a766f1815b1cd91a3e0898f3c8a231444806905d1e86411413380750392199c7be80bd171638ac11e815704561a8c392864f010a00ec752811f210d19b68fd8fce8ccf04948434653824a40fa328c11f1cbd16ce0928f3c814b1a7c34e87650eee199c32980a501f10e5603283948ae3083c6a940a589260292288d00d20ba083c6bc438f83421272083d05500df083c6b5400382a216cc2d3800323921942001c151020e0c2c5a881070006054493a806f0c91000e2888b4b02a209d40838313035a06a493a91e30c22183c3038605030e000c48e8b6f071d000e0a88313035a000a037c04118e601ba288c10702a249d42b88c1c871f1a3c0ab8b3e852b12444bc410782a209d42d985a7071e0b8c0d4830f16a20e3c08381510b4e16cc17191cd02a206a40a6c2750c61041e0a885a70b660e3c17181a924360534308860f02a2478c0c3866d04ea169c2d9838f05c606a418786070d620a540838bc6852b184430781870c0e1444083c4550f62041c14a45119856144459f46b182a2169c2d9838f05c606a48e691bc8d5f1b54381466d871e1922288c157053a477c3ce438f82a209d4191830f014e14440a8827506460c3c055838f16c6054413a8323053e18448fd825e871f0e3c0a8827506460c3c0d691e3000244b43368001252a2b8a336c00115be2d2c308860f0c0e18140c38acf02ae24721c7c15104ea0c8c18780a7071e144693c85110ca9144e3ba866c871f054413a8323061e478c1c781ad0a2615c62a685890619144e5da8c2b02561294614438f8002144a0a8cc49000215c40a88001071d1a3606080f68cc701f40d380b08cab1814952464980022bc2289caeb0a9a1624589438f95e644ac021807d0c22183c303927a82a305445ce414d8b1205320a8cc490cc60544944920300c600043088605071e2bcc6328c35183e144c324854d00de010c02280412452096434682951175144e61a8bbd017a063c0008af325122d5c30282810a262aec631805d0686029432a87650dd2160c2c284f518d20e1c1cc91ab18c10f0e0e781ea871f054403180010b5e169c139858915e60e3c2c583c2871f01bc00e838e878714541e182068c5301fc88a415182a2000456c91fb1721054631481508cc700042b8c12515e505460a88c6500ea2ef40c7866323fe312461a8bbd017a2ff402d8267014a194c3bb869d0c920004579805f0ae201bc60f80170d5d15c6133800115e6184430781c90a9a08ac11d823d166215c491546af80be184430291fb00de006c0208261046d198e5fe8c350b0a0844634465780fe184430291eb046918c603d80b08c5b195c052415182a202ac0008af300de01145ef462980022bcc0928c488a2314442bac00115c515ce05a922e8ae3047c0c2451180460f0e00d806e82a30544302807f04e22d4a1dcd22d0111054600086070b12053460f815115e63194324854d1892049424f800115e60ddc03286070c0a198c0378043008248a414a891c82a3307c2c4814d0b4e00042d786050a3e2bcc6328bfd18c6192402f85010a9a18c409e8925245201ba0a6cb5f1695000e22a8c56800305341dc8003000215c20a6c3b90aea000e00086070c0a000c04083c280070ee400086070c0a1bec03e8151005a484c30386fb00fa00040a88019005a472455483b9000605342b9830d111214448db91ef013e079434645118a22000c0a686290a9a18b22b9c3b9000247243038283061e0c4c91d83150576127c303807d0002054405f91dd02a647242888573251e06645e3457396ce064c5c245118a221abc00083b90ae6144628880810002181c30283c387861bea337c1c3066d14461dc8511000209fc03187870cdd1abe00083b90ae309fc2b8466f877214442bac0010ae709fc18982cd00062e6a288c3b90b66169c2b9857523921444328c6af25820c8c1714575817602e41dc8003251a2e3a2b9c3b90002181c2d985a70c0a15cc131830f06260c5415d865100fa47248ee815124760b8c0a9802d017e0c8c11c85750cdd19461dc800104c60c3c0018b9304ce493c5cc45738ca20ee4001814d0d6215cc18646b18c0e1bec03e800102a2008411183b88ca3000c0a68aa907721bec328827b050622241868b7d0a9a1ac2328c60700fa00040a880bf005a47740a991c90772015c302830f062648ec11c8315057619bc03b80a50ca219543ba87650d06199c0dd80f716cd1bee37d8aa98772000c00085b30b4e09d418783130646499417143b9800600043038605173a01f40a8802f24a6000c9348b9d0c0e01f40008151017e008401683b90a22053403c92c917fa4a2460f8b570a9a19241408abb1552) (ReplayFast.packedGroup 6 0x1b6418b4341874a0d0257ec03906811ba661e819f064a2cfc7db469b81f244f40094341879e4192083cb8b0dd22e2c574851100ee09945a6805b0392083c1088d2d15fe340c6cd841b020e02f41a083d10d362bf4115469b80961a6a57ecd03021233a4062804b15fe2ba4343809702a61bea343c2570c310d061328d03199a055406180bd1a5a012c03b834119d20b3c37d822b0476025c1e8818505fe0bc429e81e6868309940aa818f01860bcc05e8afd00ee1bec115828d03760f3c3438d850cc2482401f80f9165218ac2ef8340971f49343bc4b8985760bc25c2c5c50c312dfe07c91f10cb92d360038f2e87cf47ec7e1434186820f9a59cc3fd01c11a6e11d869a8f1303e495f81428df7063c35092310ce64a840a18451091a468c6cc441b800e07241328511041e2ce437d8de31a2e3de411e80b704564af4327811f08351bee10781c90f12099437d8e231d3a08f405b815b00762d8a37dc265169a08ac95e864f0df602dc5beccb316db47ec6f846fb824a1bea5a6c23d024a32ca59cc20f020e2e2c68b410796722e2c0834b39824a2ce25a5c02303c92cfe1128b3f03892ce61078aff15d22ce25a2c4830c3105ee0bd82250c310f9e06f80e116260f9c3b2c62f0d65106e6f1869d083639b237dccb30df6106c66646898076056c042441b80760212112c04b04ae071e0bc8096800f14443b28f65168a350480080bd180e09940e38e03000e08f40ab803502120214771864708361a220e3cb451a8208548168f99017a302c60482650096071c11d828d044a39fc34dc09702fa05fc30c422580ae063c03b8155018600dc0dd82250d0e1a0c31186410cc20ce403680e106ba0fe480c81cd89d60dd20e3d001038e39fc0848ee3039a1a260919028839b301c20d863d169a2d2c03641c79f322db48008057031e301c03b80c3038e40a408b85f91dc61a245be91f10a261a6c37c8b290eba050c11585df06fa124c1f582f3039a10b438b875896fb00dc0618b798cba2dd60708b7387f2113a344c037031e01b431e864323e21a245ab81bb062a0bc20e3c0c300962dcc34d822b038e2d3401b80c300da18fc32f81eb01c213ac1fe901896e700dc31e865d00da110c0704b6d82a62db220dd1f108362ca25b6c04b1816302404b825716d70f4430c4005810a00141154b67818a063c325864d24121a2407b81bb05760c54184400784ca02f4701823d02ae063c03b8e7f018600ec042864b0c8e1984289869b01c2037c0a1822b07ca11cc58980070d661be438d848d08b12d2e01c8b4a883703148f8869b0eba08ac2ef841b05e6073416186390b352d961a4837496c7021494c822a968b47ec7cc4765968a380c11e80b7165a350401a9001021e046c0948ee31cfe40a40ca80c502b602143b2864b0cc248245afc0e1087203e25abc2bb059e2ca47714b538c1a2d4636f8318969b0e945a5c3cf20310d3e1a7834d0b752d162888c0b1812400459cc78116712cfe0bd861896730c9459bc19f03892cce1618b318d7e1aca596c12520011e2608c811b020d1e1639684a88f0718fc91c80868ccf199c6bc4781890e0b960bc861885bb0b742d682e48d231a441c3477f82364002052c19901491df60cb91d6801301e400443b980e60ee23bbc26f24c11dd602e925a8edb0f5c90e476580e64862346c1910d191d8e03280b08ebb064460c475780e62f9a3aac00122591d4e02781e480db015c03644df8b7e137a270c5bf09c102260398088811b01cc046422b80ee08aa0a1c07502850e2602e8388870f01741c3408580e602121dbc079076d0e1602e8384871b01741c6438b80ba0e2a0ffc05b03fd03e602c80f881f7016407d40f780b203da1dac0790769021e0398086811701cc04542b98b860ae2202c5c10809100e2e084028803170420042b78b860ada1ddc079077517b62de85ec8be316f42f843ff8b820ffa271c5bf09c5136e2df84da89bb16fc26e47518eda1d723a0c76d0e811c563b687148d871db436147378eda1cda397c77d0ec51a9e3be86a68cf71df433d462b8eca18aa330c7650cc11be63ba8bbe8c471dd431146e18eea1be236fc6e10dbd1b4e37086d28d7b1b8435e46ad8dc21ab234cc6e10d311a0637086808e5b1cbc39647218e5e1c8238bc72f0e2d1c36397870c8def1cbc37b467f8e5e19fa3a5c7570e951d0e3ab87428deb1d5c37a47398eae1ce2317c7890c5d1d163c487448e7f1e2439f46d58daa1d5238cc6d50e311c9639287528d131d44344456b8eee15aa313c7770c4d1b8e3bb86e28c1b1e14306477b8f0618323b1c77b0c191d863c0860c8ebf1dfc306459b8ec6166a3acc7610b351d3e3af859a8c5f1d642cd456b8e9e15aa009c62f002518ae31580128c4f189c00946238c46004a594c0c500b2471258bc06325052c4e2e1923c961f01fc8a344ef8b8e13ba102c06304091576302855c841b018c106420980c60822103c063040d082e031820a847301fc11c423180fe08c2119c07f046508d603f8234961701fc889423780fe08da2fdc5c50bf5104e2e4841288cf181c23345618c0a1582234c60708d111ae303846a88cb181c232410380c2040a04bc07b012d13ce2e384f289e3171c27844198b92106220ac5c9082910462e48410882f172420b455f8c0a157a2b1c6050ac5156e302855a8bfb))) (q (ReplayFast.packedGroup 6 0xe84777469d82ba0212347c5c703d5199e262855a8ca700e41cd838709da01b2327c64f20de0e94831464f87360e7c83345b39c86140471b44cf834603440a4441b8196066c0b3814887cf05248ed80d708c9001691c923100090d0657f861882f71334358410988a21262052c4cf0b7502361aa83530b75001e00380a5011a04246a980b901663dac7078c27184a05ec7d44109811a02940848f6b016a2e2c70741098ca60236052808d01660d04003810904261ba2084c0a5011a02e41a080070212084c1f3858b1f150f9e13a8327083504262d9808d814a02346818b8b1ba602d41f3408d814a0d040038667011a193c3478cb3016a345c6b5810916ad1a3e08f81190d1d193e0468b6d009244aa046cb99011a32cc05a8b5f1a2d0236046864f0d1f388c05a8f788c9f02340868b631df1023613a81c9013a026c1918113024a0a7c34e868f047608ac34f86a5257a482436a808d016a36fc594858903f615ec721408d8c9e378c01d808c97332e2c5b6cd6b04ea0c8c94a8d2c96bf35ac0878b5796c633a237dc19f0161199e0528d790cce2e2c71580b51ef91a3e73680b51b6518c6339864d010d029605283410c62001c109858b209518c60528f31000e354c318903f04ea0c8c089811f17160a7c7758e891c1e049411d8195018a00ec0ad8f6b010a192c3238b672412144c0d680f90286122c8244631a08a02961a08007014a18c413581c90d1e084c37d858b21511bee1918275053e08ec11592bd0c9e1d5c374c58b1c811a3e13a80010d1e0c7c1918c511f86446c919468f8426106e94a841a8cdb0ca430c4631814a16ce1a08213000e162c862441b8b163f820a6d17f062d02961a080070cda0294681868f083609d413581c900ee016c0a6829f047608ac34f923124124a842d986311e9606b45ab8f1f1cbe1a8618482bb0d1918c61ef85891e99106e0c883e78b663c7a0a6c3231e790296052814d19d24aec6b5414d9ad6031413a826b039201dc02d832307ce32cc5b18d1702ae05321f3c323018a09d413581c900ee016c5b18d1707ce053637d814c87cf2d8c57f8ae9083609545b5414d96be0a7a052c0a5029a09ac0e4863107cd1a2625f914c8c63020c13a8323023e0a7c34e823b17390536092832704ea09ac0e48119053e08ec11592bd0c9e1a2474e40a58c6202940a692bb1c4505360d4805f0299029613581c900b62db45c58dbf1c4609d403b8323053e08ec115869f24122ca415d811f0d3a02943748e3e814b1a8433980c5014a050a5b6c18f032a3b325b1c19f064e09d413581c906120aec5b18b288c63067c13a81250c62388a5b1c665053e48c45afc23b045518c602f86308d1f1a3c7634b57823e3cf2336c66d1af11dfe238875e8a2309dc14f441b82a648ac04b8d17009205546664341800e3fb45af8fed000e3cbc2888d410836380c8068b571eca2d8c0c7877f04ea02cc01a805700ea1624817829f04760d04042800f0c8e144c37c814307be114481581ad22862d9c7714b63864640025abc0070a22106c7018b5720192d7e1368589205d2d5e7978d410efe02cc0cf832704ea00d414f823b010a192c904830916ae40023bfc15702b63d943bf8e7e965b191c043441b98163024003900d04ea106c7cc46e9835a0c22328c061035202c20bdc17b2465188e12a86188a233cbc0038b8b165a3d948008e03016a055c806832304ea0a7c11d811f0256044c73f90291dc600ec2528085205606b45b3449384ea06b4058441ba4664a5418f911a844706b4111410786760e12003c107000e41521bcc1a900c2088a003c107000e40fa12cc4bf0ac1022e330864a80df197c0704007820e3cf400381c904ce01bc11e822b257a193c05b841b02ae022a037c1071c46001c0838b8b00dd041e288810704b23fdc79a903b1c3609ac0e486511ee2055c05a8fb70926358401a834104760de4749821303ce41e4275812320ca41d41d286e900d90de613581c902ae00d405a818f00ea016c06182f31722188c37c83390dd20de403646e9816a1e0a249c11f1c363cd47b88157016a3a4c01d8ff704d6063c06182f300ea016c5c891f10a261be40a1849301f2044c778449388a2124c8d190768ca33cd470d81251ac2194408d8e928ca3056c06180350166043c0948ef120ea06542b8864b010d15c6320866124122d7c0364341806a02cc5b14259820e144400383410dd209641338f311ba6072432880bd02ba00ec2b846e9841e1ba257ec2a305e91ba63748d5323f63ea2374c1c9017a099c3748afd17362e845cc4afd80b6099c0e480bd15fa2db45d0c23d02ae2e7611592bd0c9e022a5bec48308251ba63748b7c973732cc674803b021233325ccc1131b7d2bf60628075017a32cc11e81570df608aa374c0bd02ae15c611e8b628683001c1a08f1f024a09621a0c00708363dac0928570800f3cbc0038fec820f144403d8b8b15d2041c7fb8f352076358402d81c904d601d43748f71031e02e457e83411de201840d481091d26030c0aa82f317221be4311833901620a0c83d83dd17310e0601881ea8683031405c818f00ea0d04036863d23e21be431180f906720e045ccd13720d90d0603a818f018a02e41a0907502463a4c0aa82f317221be4311833906f344dc1bc906c9723197434180df03762d3615b8b3fa326) (q (ReplayFast.packedGroup 6 0x157c0f485870afa3f4c2958531112d37be3e08e590906419a5efcbdf0c192e3658c86170152029c5c6831306652e3611d807b002e00a419281e517192c6658c8325065a37ba8afd139162545762e386189633442c8a38b18a0c71da47d8d19316252c6658c831d065237be11d80170052079403d807f1f4e2e366f7823d1f612d2625b84dc9633020400b807f005201f430c85a30b42418c347846b0ac22e3458c8b4911152e3600b80290d1e01fc3e08b49844e2f4a58cc07b00fa04f458c8b4902ba2e328a3c0a9014e02041898150a26b121c0c4512d87ca1002889c40107ca20825cac08100fa11f4889482d905a2e5488587c7027a2244896846f08fa219c40982a901ba0ae435d870d181621fa896cb9522161f1c09e8891105a0aa4040807d08d621fc1f6886708f6204c06e82b90d761c34605510b890e442a88ac4011e4b0ae4791c6bd0e1d371603d807f00fa3714791823d1e49444e1f6846aa2170bfc03d807d2207070c0c350f9802e00a40f24b958c4a204a5c7c0a7004e040a17dc07f00fa0bec5ca8b8ea1cf1a3c12f50c58e961b3a83dc7610e72136a83cc25f20db005c01481ea97cf2f9c2a84fed80f601fc933480d8f96159c4064e5980f601f46eecddd1cb1399e2e9906c9bbb3fb4733815b1bb941de36586c09e3345743c64e599cb23c627fbc6bd1fed41d603d807d1e2e372c0ae8e56a0db0b148b686398c721dca833c027002e03ca411c08100fe159c2b488231055418e01380170b9203ca82ec48f08b5415601a806d23721d5a411c2591045412e0e18330a093111440d50458ba60aa48c0503b8ea21e3281acdbf07fd40ae30b83369fef1dcc2f64e599cb205746e64fed82aa055c6d74de582b637927e7c27903ae081a7dbc2731ee13ea68c992569f33159c2b791a89f17159c11387791efb493417a41dd83ba077c2dd4f798e3a1ca42554f71839e081a7b5c32d053d3d961ec83430a020e321c5c50107153d360628c109e9701e41eb86f89e8b02dc05e8ca09e6b06940a44f318baa1872797c271048a07441184c2398461d9a78fd10f0bd93be625b84e0859349b422d42c18582164c1644ef584ce09a47414ef188aa0ed2775c54d076d3b8e13a829e9d9b1cb43bd4ec79ff240d405d83d918212ce601f8b389d8301fc13d80b09d4b15748a24e8984fe0812736c0d52341304602c8c109cbf014c27581ea9c8b17942dd40d1834603440814e438322482c07d4e4188ee12a4394872b0e0e1dac2028401073216442f54e1ba2b21b6a6cdd0ff220e187a627c487012a062a621c275062530f6882861a986312d426e4c0b87c610dc2004bb58e7e1cca42fc3e310bd227e25a9234910f124491f84ab10e71cb43c8485f886e48fc20087090f19209e2f1853d0bf91f6e06581488f77227c42f8827110e1f6c3dd807500e62ed421a88870d021cc443988a5892212a244fcc0b114a11344134887989e1f6e41387db110e10d403a807908e2123c22e88958e3a30c2404c3ed08211f6e3ed84810c0e310a3edc07500e601dc18087db10120a8c17d86cf0d46090c60588a50ace15a444f88950782386c12c8c3d190709f45874c4398162e144524bf586a20e525efc68102c52f0e20885b10c31209e41380db17861b346218808967b1cdc3a448498b8a4482413c8491b36217c23b882717ea110c5ef8c0b114a171403c8c831092366c42f8bdf088611dc4138bf5181622942e2807307922cf271fc5af0c31209e4248d9b10be209c3ed4b3d967a1862641cc830c31209e23b85c100e601dc41387610d46090a71bc5fb0b5213ba70dc53d1799209e60588a50ad2159c44a889f0a7a12fc2fd914d0bc60d6c4398827229220246f8c70f1bc70a8435e82b697eb01d40398bc306022fd26dfc70d0ef52f7e03a80791b7e2e745ef4dbf97be1c7c384844308de302c45283e507fe0d6c1af88950a7a45342d485fa9b37120c648888700f201cc20c8873092a10f424b90e70796391264cc48f192b11c42554c9188fa0fb42094c898aca2ef2642c5bd0e5d31fe1f6841698f3181430c4c758b0a156a5dacbb502c5302e60587690d962f0a635c3ed18d30db420b4c65892210fc2554c6385420b12630c7610e96155262ec769184931461b684f0989f11e43dd4c478d9a310e8ac9256988312242334c3f8876309c2004c3d8ad2159c44a889f187712fc2ad4c3988fe0f042324c358e0e30ce2488c318e5212a2605cc0b184930a6261803288bb123c22e4c278e1a1dc48b64c258b9a45b2610c27b061d307e3b4916c983b0d6c26d4c1b81e2105a60cc4c3098200ca0b0c47902c1302e21f88729813111420080db0316301e0d884b0980b0fb42324bc380ea01dc5e14c01853202c25cec47317392ff6945831897ef03b42094bf58da220243dd867f17df03740b14beb8d5a090a5f3c74b0ec12f7e23f888697af048c0c24bcd897e13ba5e5c7790546493417d4bc7a4fe17aa5e1c809177f0a8c17d4bbd80f201dc5d04bbba4fe45b20b0c07500e606e40b04bb796d22ec438f4bb581ba20225d8c76b22d92e8625b8554973b0f9422f4b9b84f647da5ccc01903c92db60c780c508aa00225b1c47f08d52d7e02781ea96af2d7c0ca8b5696bf3b040cc8f4496af065c7814aff834202c2374c03b00b202d434e868d0d6347c4323469f9dea) (ReplayFast.packedGroup 6 0x17dc17687f11032414c28e856d0bb2186c3c8872d095211dc8cd87f6903301940318819103a209423b85d70a3a12a42b68c3d0e4d1fc627a87f103f63992639d19f18e602ac24e908aa33f178c2fe519b8542460c8c0d0490f15457e8c19147862e44d636f8792a2270c0404a8260989f0c04627510b9e46495a881d17907fd439e0318f92a137083c7d7507583f6211a3f8c06300be1fc4423885d10e2209423b83e30bbe12a4394872b0e0e1c541ff842d07320e6c6a347f18fe2214c40e87fb08ee177415084a90e5620e636182c28fe341d441c84770fe212a283ac06500c614b41bf90268fe30f8c394872b23261c548c888150fe2419e15082b69ccb205440e8e651031414e42e8825100e11dc15084a90e5241268c982b6a07f12f428d4fed80ca017c6b48f3f841e414a79bc015004607aa732c47707c6464472cc4a90e221c9a72bc61521cd3716240818a9b7f0cec1cb83848ac713142b14bc184fe2f02641c0c302b6050a62ec269016e48925d3c1d904092c661db857b0e4a1c0232cc059033219620ffc26b03fd1e260ca80c502aa1e2244bc05d0a0201e42a681c9112e226611586a50daa15ea44bc28f112e15ea441c373009e13c243ccbfd0be121be0b887da90c3165c15c485f86be216e25b84da90af16442c991149057067c760482388ee217a410c4bf04b2320c2ad481b87820f4a3f5c4bf045a15723dbc471091e11623d6c301012a09723d3d09b1ae60e6c85247a18b86457a3cfcd391ffa0e6c7ff45499fd640042a6900883db3e3c0f643238ebe456415b42fb8b7a112423c8bba83db1e7c1548549228e1e841918b9511221f9c040801700fe00a424182fb115609642af919b05fe16243e381ed027a371217dcb95112211c43f38567044e120c5ca88910b920bec09e91530f8d0c8e2a487a10f3e0c8c43387e7010201fc3d682590f4e22aa3d6c85110ce00ac00b8029113a0dd40f4835f1f7d1e9e23b85c105523e2a3d0c81b0fd61e9c19187a1172a1edc3d647a18f4e1eb43f587a706461e843dbc0a700fa21b424c87b68f430c8c3d047eb810201f424487eb103f11fc23447eb8f4e1faa40dc48705fe17148a386188fd7123c43647cd810201f424084688f8317842fe47a7864602a405387a709320c4c248908a8f6f04f479f47b1805208123d3c323172a1e863d085fd08fe020403d802b002e14f41ba83d28f43029c040807d0b561274236479f8646020403e87cd10461e7c4108b951036170423b877b0e1a207c3d38c0b091211a424087a101ba1faa3d3c82308ee17043bd870d00f601f421b83e30f6206c420080db03021e840aa90748f3f01ec03e879f0f420bfc41587a68f633b3425547a78f3e1e8417f84710f9a208c03d807d1036170440f84870312036c6df8c0a8f3f04f423884510f9a208c053807d0932207c5b4848b0e422e9c3bd47598eb21e7638683fe8a93152403d807d0f3a1e7c3d382ff10551e9e2a4879d10ae1e7c5ca87b108e216f43d3872f0ed2174c8b684490f451e9e040807f0ace15a43e082590f6d1e7e88588570ba61e9c222879f20c645b242bc5bd00f601f441187a105fe215c824881b08ee1dec38681c3030e060424080db2225215e17f807b00fa20ae24291028f3b15242de84790f3a20ac411881b0ef22e5438d8821027a2da440f482b8f3a11e42a485bd064620ac2b4872f0ed2216c87f843f10ad216e19185490f3a16f423c882b0ad21cbc3b4860d0da60aa45ca82f7027a43fc21f886c9057174c23c85bd010201fc415872f0ed245b421f885b10f20964437485b855211e47c5482b810201ec03f856710560964430848306da0f4a415c0a700fa216c5ca8883093604f42478f3e8f3b11e42a485bd0646020403f84450f3a20ac2e9916d0ed21d9c39791050ace15a444c855f105b15b430e482b888a11e42de8823101b1cbc62e47cb8afa16323cec479088a1e7438687cb01ba10042c887d7a2da1f3e7d487688f97020403f8259088a11e42de87cf0f96020403f82591056089c8218535102d1f3e2de85210f9e208c3e9c72f0ed217c23e7c08100fe09642de87cba1fe1da4406872e8f3b16f43b8877b21fe208a2a4c3230f9a1f2c3e787d30f3a11ec15485d30a91152e7328e5702ae36b22a4c5bd010201fc222916d0ed21cbc3eb875b096615843f085490a9640fa3ebc08100fa0f841f28b630fad1f4e2e982ff0fa60f948cf84810fad1f4e222847700f601f48b687690e0e100406d91348f970c8c03d807d172a1f5c24187cb0152029c03e813d06263cda3e5c79d05fe2c62191d14705de20b41918f8f0f9a0aa47f6879d23021f4c18e832b0f96396406d906705722e5435987d7249a46a609e82f68fa70aa43e9519f810201f41f083e508d61f5a3e9c5d323361f4c3e751818552174c8c084830f9d46063ce87d3a30210ec3e951818f96037415c86bd0ee645b27f6c7cd0ba60bfc5c687cf08ee11148b687690e0e070c03d807d030e060424080db225a1f5a7d3c07b00fe09727d1c7390d713e3e17e8fec9bdf0a8415c4b8d80f601f42428b1981da062244bc7250cb10c8e44b80290476005c0f280a90052081400b807f1f1e0c8c58c8fa2864701fc1918fa69633083c8958d22912f2c64177882d221602a4014823b0102005c03f8227171a0c8c7b58def04b2))))) (q (q (q (ReplayFast.packedGroup 6 0x3a746c88ea3894a345274ec06300ca1464030805f1d2e33ac6a1881d085221c274bc05f073a129468e4e9380ca017c6b48d6d073a162c6b84e8f9d1e43441d490d29d1f0e941d390e09c8701947478e411c86162c7488c77074a31b2748c39b07420e7c86b4e8f99a21862743c56924ae3a167d184e29d0739046374e7f84a21d4a73dc20f1df539de10f90fa9cc7308c5634d8b9b2a0e5c6c54e55802a4842721c06500be2c1457c839715e9390601280150b92171c1ba4db3824635ba668c06300be00945d9800380062ba2449c47322590d1e6b883991acd0d163b491931bdd0afe039807919360f2c66640fd8a0209bc9129223071a00441a3834501fa0afc15e85eb108f18bc3b344fd80be13f4449884719a10036030805f197a06440318cc300ca332c02a858b0b0a331466a8ef5017a0f74280800b071a00340088c1080171bac911913d244a002c07c47ff89f61ffc4514893a43a13f4032805f112635a40918d90912717dc8ef88929b4b1ae493e821a9b1b36941cc8d8c912717dc27e806300be390469c8d27112635c42c28d730a0236cc29b8f369c8313f402f8123108e3672606c4b70aca1372449c05f09fa35b42fb83992416359a431c4bd09dd1ffe294852f11251fde01080150906121c07947658892110c43146f78dee1dc228ec0750ae513f628e84fd02463a1a27ece550a4214740118e63073e13f472085f10ed21dc48c9872d095211bc23887651c86495c3ff88090fed1d9603184fe89fb398c1cf839b1caa147474385f700c6008c3b288a309fa303473ac4ff1c8713ac5af4c0d8b0a43623b2c063004614dc5af84ff9f36083c2c58fb889fb0f742b685f70f320e7c1cd806306fe140427e84ff2036162c1e28ff9205209a440780631ff202ec0308ee5181a015408d8f670322390c76382a1018e1d9415c4e638bee477c72a806500c6408c2c5820f20dd395628e8e871caa398c09183a900ca018c10990229cc717dc8ef80650246438272ac39f1d0e147409183a1108e43aa6d9c8a31c8217c442e877101da1cb43dc8479095114766d9851d0742211c75e451d8156019424e8eb28a3314742d485189b6736cc03180651cfa39462c5820f1d2136ce8e9839b0fbe2d6601280150b92171c1ba8b588fbf16143ef80631cf6162c1078e8e8fbf162c1e283cf079a18643ef8e551b663ae403983dd1ca1395603c83d51ca33a14055805500420c0417e8149038a083c7318dab1d2e395401a826f0ae51f7e055806300c201540108e771ca239fc6d480bb1dea0f5401a87df04760c0417e83b9029207140ca81911e291f7e0318e831cfe02b401182310abe39d411e854d0fbd3a16742820f1d2d3a16742820f1d253a16280826f07ba02b40118343163215042a68233041e3a12743c0ad00ca018c01190411d3639e41cd83a11d323a841e285851d3a3a8c1ea834304de140458c85410a9a08e47435041a42e0474056806500c6008c90d921d2006427c1cd8585212a42bc1e283dd04de14048538343163215042a68239208148762fb91dea437486c1d4839f2145486e84f83a12159485e030805f026a17dc032844f081a485c90cd219074e0e6c8515219a1220e8484c521780c6162c907839b242b3ff4909c20f20a1073601280150399439e84d90e6a42305f404b520f80ca018c7ff82131fda162c851520d804200540b880f2a4171034227520789d63cda78ec073006a021c325864724121be40fb80f6811705740454de1a40e3c740ad8de0a40f05740aa8dd0a40716642c9842ca3ff11fc8ea51fd890631a28fbc5cd0c3547d61e0855aa3d7095414f51df889210f443d51dd8bee113a8ebc34307693d360ca8f4ca3ab02ac01091a09efb0f941ff8f7d0e09474e055805f0c0e473624d8aeca39341243b451c5a37a330464d8157197d46f68de8ca102b633ca8dec15d02aa327a045c087011603828dcc05f00c2338c0ca819119f6343c0b59130a36f09bc1338d730b0e35628dac7070e5211dc25551b380ca017c296837f1b290c8e2b38322a36300e403683630dc618fa8cfc56909c543be1f19190a1cb0bf414e8336a16711c456550ab8a7630f283ec5e305d617f283ac3e307fd2d361508b4ca06314f41ba502588423b4a329c33b0ca53bee03280631f2d3b9e21b8443107917de42385f698e73e8c15b481d80ca017c6d085011b21205617f88248bef17dc40a80632062207477d8213041e43ac2c5907c902b17dc40e8efb18e601940318061204a3b9c786839f05da205457d9074a0e31b8c1b05025903a10842fb8efb00c601948128213041e438c2c590709df70194030805f1b3a33b42108d92903b31cc05680ab103a0bbc1768311103120762fb8c731df642ac175881d03f62bec43850ab80c231cc05680ab21560bb41888f02a15720c46398efb20a70bb440e87fb041e0af45a64efb815a02ac03182ef05da3996188901098e7017c4238d6f0bee211c03080652156428477d839f084220f261ec87103f62072423c0ab0939209630391689033017c6be47f18fe240dc81284f720711fc63f890e309f243923f8c4fb0a0243ba2fbc5f70bf202ac031849d200a17dc3f880ab093a17e403285852142140485947f18bee17e4055844d093a009400a853b0a7a211c42e889306ea0d7c84b45f7886a0194031844d18e6) (ReplayFast.packedGroup 6 0x32fe30b861500ca017c5718b4b16fe3ed2658c00d0c2e1854032805f15c602b490786f110d219b48f548699cf601947da4685801a002c05c80370d0a48e4032805f15c6185430b88690d3a08ec9078b7f169639ec7da4b4b802a2d2a5bfc0ad0cda0a7a434c06500c6380410782131c32162c71d400d80be01940308ce7001635a400688691a2a064406080f90cca017c0328d1516fe32fc01d803f19620f3c6c14cbfa472017c032806119ce03040318d3f00aa228c65883cf1b060f2465f8d8f1aa20cf45ac4cbf80ca017c65f8d2a914705744514cbf802a3176126809696ff48e402f806500c2339c68a80c100c634fc06d80ad00aa008c0a98c4f157632c41e783c91b06363c01f833d16b208c46a84b5980ee07243134abb8076228e05a808690d3019402f886902523642434cee700be0194030843501b602ac01088a3157632c44348d01029605a4097486981b6228c5ac87a9027a21a25acc05f00ca018455d8cb1086a036c097805f00ca2be457187809577017c032806119ce03048ea8d01032a2dfc40748a3886a3244429480f8076056c07047998156008437ac16b02911bc600a80230d0e07921d7c03b01fb02d4045400d8016017c032806119ce03040318d3f1ad22be45718055087a36440948d150322003429085f90b0a162c1d7844f1b2e357c37986f10dea120c13780bd23261c443b786190be21e6407e82bb240a203c1ef9203056d03f6032805f015a02ac6d08d76801b003407e4897a29a13f62da8416839b0db440e40fd80ca017c6ca80631a7e14d48d982111146357c2c48518801b12442fb400b80ca017c27e80fd0016073444b8abb00be00340918cc8801b003402f83990246334a006c06100be04a40918cbd198210a40064897839a002c27e806500c6018402f80550c922bbc6638d691a72338c6b383db068e0664214833b0b0a162c8db87a71ab214041c686ef16b232ac1e883c90c3235ac72a8897049e35325acc07304ce02dc32d4abb8246332a440c2671101223624480ab00c2017c01280210c0e2b245d991a508521d54434488184d6352a0e6c0fd00ca018c0e688811ffe048c73e488191020e9c0e680fd241e01940918e511d692206032800b039a424407e81231d51207625e914c8fbf099c2b941cd8736002c0328063039a1db690c8ffd0b16484a0e6c0fd00160e6c1d0812300022d643ef8eac8017002c07e812303991bde030805f0326066466c42bf8dbe0c5a0e6c05f15760734720835b09fa018415f8429197a0e843ef8e52857f017c55d84fd039a39041ad82bf07421f7c37b4765815a19b4311829e8def0afc1ed806300c23a0472983c5079e066475b8db706861bdc7b28ebf0b12083c74a46f7816601e40318e81015a015401186e72446305491c9225076e1d5c1358541047608cc74542bf80be0f6c031806100aa32f466182bf078a0f3c0cc8ccd19360d0c37b8cd309f61db43738c15076a114422a91d5197d1bde02f8063198601542c2858b19aa33147b2922318b9073607e84fd0912002c0328123078a3abc0e683cd080e1194226836d06b610d43b28881111a14bc2f886f707551d96032845523aa39720e6c123089e017c0328ccb00c639f42fc82131d69002e005805f00ca483c6b4400b8eca0f3402f84fd0016331c02f83c51ad6390440e8d71039a349a40ec34300be018467180631a720f6c324805509f61db43738c15076a115467d920d0c31002e27e83db079e018c03083a1103a3bf48038e25033210a4059800b041e4162005c063200e018477e83c5215201542c490b504de002c7b2481d8eca07342c590e68ecb017c07e806500c610346638e9b1cf20e84750858b041e3a3207ec0fd0eca20741e6806500be333e6678d69074a4242667c39f072e359a40ec76501fa019402f8d6d213e0f341cd90948fef17448b6476581fa018402f83cd0906121c3fb881d0eca04bc1779130903b019402f8ccf1d620e6c75547f78fee03f20bbc1b9096103f672184fd01fa20740bb4d638bda2c0e8ca82b8903b0194031881d1ac62c0a6d0c31d0611358e6b1881d00020e6c74187df1b42083c03180231cea406a6d0c06500c6008c73a864e9ac720740318d63074241fc10790329ac720740328063160741bc438c20f2045207603283a9073e10f440e84a51d6a046c7c4481d80ca018c73f84a51cfa046c7b1417781fa390c03181770f2f400c107905682ef0194031839f1fda3ffa07ec4fd00ca018c02f8e9301fa19246b48d391ada2bbc20e839d1ae2018402f8619026a11240bb887b2262462c85540fd9d26390c27e806300be03f408d8797083a3a5c73f84a51a151e5e032805f1d4503f6032806300c2017c6b18d9119d6350c1ed8199085203f41088d9e81fb1e5c02f8b0300c6350c0308ceb00ca364402a85210b0a046c6d0881d1a3221c405e8afb01fa21ea75cc06500be2b8c30c4e9d873a0e8c6c14e9389fa0194031806100be332c6638cbd1986333c214839d19a639fe224887b05da42aa721c06500be390c73f8ccb199e0e742c58cd29cff390c73f83a1073e162c75d4e7f80ca3ac41d4858b1d69390e27e8e431d2601940318061004639fc2c585890a323a741d0839f20663c4487684290a0221c274ec0651d3a0ea47ec4e9d80ca3f72749c06500be3a4c08d858b0b12)) (q (ReplayFast.packedGroup 6 0xdf40fe861904520b9470a42298b1619b43ca8e2e83ef00341d0839b0016004c0bc8191017200dc21a80c100c601540fb86dd078a1d943818e07205a228c04583d50686192c32392090c561b8437c868d05560edc1da822908e23df2381c3c5032202e401b80c100c617e42c2858b0eda1c0c6fc8b7301151c0e0318765017200dc39887028edb0f741ea902e8ecb01cc03c8e028e6302b40318025002a008c13482651c123fbc04583f9047230ec1ba4703817200dc0318055254248e445192071bd11b760318055203a37fc2c2858b00e6228c80f8ff50c8e0f7413486f883ef064405c8037000203040318055079e0f2480e8bff203217e42c287650c3201e41ea901f1fea1a141348f2d2542055436e41f582ba01cc05c803700aa005401181f50cca48e4381808483eb064405c803701821a343ae81f703ea0dec1be91e48dbb197c5ba46a190a60dfc42e43478ff60dfc403406f82ba05546ea40138016004c00683a1073600dc1cf80c102f2036c055806300c2017c012801500de0d1c214832d0cca21ec097865f05de0714418815301c2414c1fc90332062406a1a3c00d00de004c1cf800b02f2036c030805f0bee04bc0d884af0e621b7c1a3839f07363a0c00086190f5e0f3419290b8868f06c4055832b106a071418092ab0fc501be0058013001a0e8401b839f0182036c030805f0be204bc3b881b10e5a12bc258832d08ee11e403786648027002c009800d084205e406d83468ae31b6c1aec76b158d0d1e031805f002a008c77388530892120c43d841905da2bec1b681eb187a3482009c00b01b6018402f8013025d0b9618e87948027017c0bc8013064a35ea009c05f001a02ac00581c50f5e0b9465a80730076054c0d88b0500c6350c57580c1015a015401183471b3a44a4228861902d60c046828231032a320c6aa86710ce60724904801306f603e21a3c00b007603040068429065a20c433292390cbe021c07080b708ee0c9e18d84b10e5a1b72172c05f160a2bac17241f395d618620bcc00d00be019419381f3068e1a842c287a707ba162c6ac80631a7246dc0058d651ace00fc5778649015601540bc8cab00e60d7405b83c70c320c848dc81c50df2054c596417987a218640bc832122610d76006805f03e635ac1ea807900160c9c6b3803f06760d1c0308ce30182018c69c8aef0c920154041835d07a6185c8db858b0ae2356467d80b7032a4a82193c00b00be01840f98ce30182018c69c8aef0c92003402a83cf195600ec1e283cd1ad60f541a181fd1a1e0d743328327032a33ec3cc861886bb018c02f8d39015a01540118c1524722d641db8d4d0a82349c119823b048a022405b8d58864f07cc02f80550016018c69c806119c62bbc1e78cab001a0f146b583d5068607f468780c101f210842148d6d1ade17dc894844f07da2d8c3cc882483fb00ec03980c10322228c05a864b0c8e482431586f903fa03da0f9c00d00ca0e840f980b3064e48641e78e24864f07cc05d80b3001a0e6c2c59051079e384a0f9c00d07360194031876d03e6162c90390e683e7390400683a103e60f1485441f3801a0e840058063200e083c82c8fc900c23bf4060803700be192402a807907aa0d0c0f98665211a0c9c7bd868d03222cd40fb9224864f02b40558327038a1ebc890829e83e7018477e8063200e02b402a862716b207d40f99043240a09140c8829f1ef60c9c846432d833210a407c400d865a483c006432d86ba0034032832d0f4a2dec434906f075241cc03292071f6921a65bd87a506ba0034032806310d221c41d4820f204d21a6196920710d12dee094835c8f4b0d743d2800c90e3019403188708f4b0cb403280630252193c438806500c60e941079016865b0cb42c587a496cf09445a547b38b6a1572196c32d0f5e019402f8ae3015618640e28301015a3daa3d7c0ab090e07123d2c0651c8231ec1d38c6c86bb0034032835d0f4a3dbc03280631ec6084c2c58f888f4b00341ae806500c6083c7b14795815a02ac18446a18016036c030805f02591a16055802102e605221aec0ad01560194030835d03223bdc77f8685063a0c3a342c35d03220184032818f1d8a01840328b7b00be2b8c2b8d1ff0c310d76006800b017200dc055806500421a142b886a10f5e3ae4241848708fe0f340a58de10f2a1e943d983a706ba2d9c32588a31c76162c1078e1896cf00dc032806100aa083c59a8f0f0b163bba59ad20901821a340fa862a8f6702b4055806500c238cc7828f4911462d9c85b47af81b6019403085c70c2639045bd8c6d166a062c060815d01160d7c3d946a180ca0f3c1e88eb90b92171463683a5089e31da2b8c00d00ca017c571800b00c6300c2b88b6b1c0115c6030806500c63b840608c03017200dc02f8ae302ba228c045864b07f248242b8875d2046113c2fb848b0c32209424387ae8d0b003400580b9006e02b4055806500c6018402a8cb10d0a33045c48ee11c02057445181bb0c960c5490486a120152e262c5806500c2483c10788691c323bbc65f8f3704760bf429e8b890dd13306006806500c6330c1d38cc1204d330e658800d001602e401b806500c6018402a8cc31dc23804060815d1146022c32584770cc2482406f875d0d1a0a84662c2b71e464522661c00d19830194907820f042632fc83982511fb9) (q (ReplayFast.packedGroup 6 0x28c30b8055193a0f4c0ae857301be335c37b91d508c233b20fac1790252018402f8013001a002c056806300aa008c0fa8cdd19b2028c67283cf078a3274674803b07aa0d0c45186470dc20ed41db84510a82475466b857304d608e466f41f5874207d403083a100ca018c0fb8ee9041e3b645b3869e83ef162c903806300c23b4c1078ed483eb01840318edf1e12162c1078eec827f018402f81099592186207ec0611c822dda06fc05f00c2018c66e80550b16338413392a12472021466d823b1695028e056806100be008c03b807319be327412782308117120c20b402588e60f941ff40218e0e1ca425840158c36441c8b640138026002c0bc800d03ea07dc0fe81290116009400a8375089a042400a802506ea0fe4060806300be00ec01080fd1a15008604180ab00be015405180df027e34347a280210332127468d413f80ca018c02f858b0b12347428c87fe81bf099c1378d0d0b12347a045c255027e39041ad8129086a0194031805f00aa0f341b680df0b16162430c85190116028c56d8d171a3a347c1ea834309f609bc42e8b1908ee151476684b08117018c0328519007601cc060805f00aa2b946858d411a8e1db46a4815d016a228c1a184f70f72022c3258647060211dc31586e10fb2201c1528f8b076d037e01d8073086a0304031805f00aa08a46858d371a8206440ae80b511460f541a1808b0c96191c23b86610c561b8437c80df054a0ed41328f7c8453020c02f8055014634347a28267004206648ee402180aa028c01d808300e6030402f8021045248e4688808702a63cd48de40a3807601cc0608191016a028c45142558252042606080ab00c6017c02a83cf19663284652807907aa0d0c0c88255195202f413386a1045210a460a8cb702120ed212ac34307aa017c03183cf194a02b4011858b1972162427d8cbb04de2c642a0854d0472329a0fec3c503ed028e3259239241208a407c80a306f607f20fbc1f5002605e4094800b01820034031805f00aa07dc155834709321a740c883c904aa34f46ae8caf04ce02f40ae8abb247208a212ac3c90322030402f8055067600fc1cc86f1091217dc12a80a3013a0f741149239114632e42c28cba84ab0f240c880c100c6017c02a8255194a32a45668267017a189c902831d05761e5212ac19100c6017c02a815d016a07f412a8d471a6e09a436e46f1807e0cec031805f00aa1bc4214837d196e07f46a246f183220304031805f01f2199491c88a3194a32a465b826707b61a8234ec49900be2b74313831d015a02ac1874627804a2ecc172449989320e6431383dd0d391b762c28d488d3b017c6bf85851b01126602f8d74868f003400981f5055607dc0bc812900160d1c24c83d50c4f017c688805f1ab6018c02f8d3b018202ac13386a10852127440c449980be35e21a3c00d002607d415581f702f204a400580c1015a018c02f805500460d1c68b8d411b0a35840c8833b007e02f4133822924722d646a98d2d046208ec126869d19650d1e0bc813f001a004c0fa82ab03ee04a400580c1015a02ac02f805507aa0d0c1a386150c2e0c7436e8685093200fc18482bb0de2189c332868d165233ca313c06300be015460a8627076e1504381873103923482398c05f1a451c0e0568023049e08ca24cc3d5018202ac031805f1a7a344c6ae8cff032202f4133815500122db422884991b111b7630b83d28d43064405e8c108cdb07942784347801a05e409f801303ea04a4005805f068e0f4c243847f090647548de866d0bee10a43d4466d889e004a1a3c3d10c320d062e485c5089d04fe05680ab027e0542155c05f004a01e41558bb315d10aae1a382ab00f2017c1e883c906810d1e155807900e6017c5668aa919660b961e38618855701d40398077015a02ac02f802100460aac64f8ca704620c040a442ab80ea01e402f86850792340a114c66504524a8212ac0c10df22de2114c37d01f107de0fa801302f20034005812900ca018c02f858b0452162428c8d8d03ee185c41291d5090e0f448de87b909ee14046a341f780be162c114858900c6019428c812903ee334406d861904aa11342fb86a108520d1c5bf8c4f01ba1ea212accd100be08a43368b7f0156017c010823b060209541788149057646f437487c30a6a32e2114cb0d07322bd20fbc05f1a260e642c58d1c83eb07d400683a10736004c0bc812900c607dc7b48f61240e3d3a0fbc1f5001a0e841cd801302f204a40fb82290b163e0a114c3a1000204a472083cd0b163d6c30c825116fd07de0fa801302f200340fb8129041e0e847b992071ea107de0fa800d0736004c0bc8129041e3db20fac00d07420e6c00580370182015405c819103ea0f341e883c70dba083c1558e1720ca05741ea8f1c83eb02e400683a10736002c01b800102f202b401181f7041e07d41e783c90452162c2c48c7121aa436c30c83d5068614041378b1904aa15042a68233208d08a61e483cf0322002c060800d00aa41a461b90650b0a186403c83d520d61a141378f33240a1be40aa82bd172107d602a820f07420e6c11482ab1c2e07d47d942ab832202e4060858b0b1238d486d815d07ba3c72114c20f074200dc0008e410452199491c88a30556162c30c8b7f04a237d2155ce1d240e37aa114ce4100aa083c1d0800101821a343ae82bb06f6) (ReplayFast.packedGroup 6 0x1462720c5650ace22da4abc56512ad38ee1ad80db082d2dce23c88d0894f2dcc25384a11c6b0c6489a918296e743fc42f876709462dca07ec5e501f938ce0dc83189c4b11f41f68e1d80a6013c20b4d038b86340a70cc28d224d385e2388a089c2b11c44b74e1388e211e44824e07a2a217c2700c5651e3e216a6ffc5690e5d1e763ce885a8ebb0d7c3ae879d8f3a1cea6fcd13b10b537ae0e1818a89ab135488b4de588860d7c1ff4de38e6e1b6a6dec05306e936862b785d50c35307e150875b183d36760e1818492af159c4ab4d9b86ae47023bdc8a50ef5365600d8b169b1b124430d43fb8b82153c3a4874b22b21d443b083fb0571361615085dd0c5d35862b2856712692c2e25d856f161530a627984ef06e230a26afc4790e5d357621f89c0914b1cb44524d5589222b2a446c88d0db9209e17688269a9b12f429b8d4b878a45326a4c535134535062e090349a6f178c6864d23999a43fa68fc56901ba495c23d85c122712e5e0dc8b969a3715bc4f34d178a5e1d72688c53b1a1b0bb42fe4cef81ba11ec6774d0b8876284a1abc031003a0d5a682c4bb0ade153a681cde30c190d5e1ab834b0cd9340622280dd174933ce0dc8b5299e315943064cef888a2e9642b8ba499cf15bc4d64ce3a21e17c2670c4bd0a6e13ba5c4c53b1711337624891b50db933665a8879299ab15943974cd3896e1594668d13b09b9333615091c88f4f1e9c4024ccb89060f1420883ef07da4702664c13d11f5330e2eb84951595330643984a8997f1e2c91f4cbb8b22187a65cd14f0bd532de2488aa49837120c1b78c1a976317345d84cb585fa2e12659c5bd0b7e278a426c009109932c60dc885e995f00bc8e04b47815e2d1a654c27b034a0c3a604c445181217c2653c1c30665329606d82b8994306c418c4c9f8362061a5d0c5651741318621b8aae987f176430e4c3d837a02c261bc0db02720622605c3572381302624387690ee21c1c3968c08801712ec2e7800a97ff45c457e4beb958e458457e4bdfa38e137a5e0d257177b46545634bad83be0744277435d86ba1e325d2d16d0f531da48c987070f512e8e8e485f0972f1adc6f74b938a7212f45c4481d8a7220725c8c5f91a1d2e262f0851496ff123c2488a8896f710fc2248a5e969726a44d289b107ca1edc2e68b4a8637037418d4b79891e398a5bbc05303d50c6e0dc8def1c360c6a5bac52f1cc52dce882918296db14c48884b6786364a2c2f64abb87c62aea5acc01d03d52d2e8b185ec91470f8c4514b35977e45c45894b2d984645b258cc6d30f2648fa585c37f0a052c0e29e84ee95cb12442554adba26e147a564c3c509e1008621b80dd0372008436e40ad815a00ca55dc0dd1147174461f487b887621ea1a2c34521fd223638786bd1bdd21ee15080dd160643fa438c5cd0bae2752434d23f13a5217e5fe90fe90bb0dc4429c1e309e1211e2de85c1139520d63978769158d20c622184451501206e2e6911090330d7c37b480f8922274a403c0dd0fff442c20247fb8372057a3f1d12b025d1f7e895812c8fb7110c21b89b48fb309f42c647c383ae09e411c47bf819603ca3dcc443088a10dc53947b5833607123d7d2910c391e9e2df85650f4d1ea6200859905711e9e25b8c608f4b170406e8bde8f370bc462a4799888611144df479587b22c623bac5d91b3507f62e881fc8edb030c40747659d223a3a3aec56510bd1d5e23f881a87170f741c5445d88e211723a6c26d0ee91cc6238913280ab069c02a47038076228a37bc5651df11bc60d48bc08dbb11dc60541a183420712346c0590d19189e0598756827701d4302860700f22e948a28ba300ee2e5c9448b9302762eb42d785a70c4d02ae303814f005e18148ed91c1034a054202fc0ab00be01945718607111a473234fc27b161d1a7613c8b0a893301cc03b87bf0f3612643da468580ea01dc5df46278a02147c3dd4573839e081224ccbbd17d61d32218c5ab0bf50e26293856918610d1e139820a855700b400c81ea84cf073c10442558b720b8a127c33b071107fe0e481fe8453013c07941fd88760f8c218406f80de379479041f78bca12f428a41f59372298c06e88fa83d30374411417983a207a209fc3ed08cd04260d387da81fb16ec1a780d7899200ca051c0d708c64682031cf97041e3ed202ac4610935004e26583bf0ab5003691183848017211c2f6400980c60184006817900260024005839f07423b94788858b041e3bca005c06100be018c6758cdd073a33bc21e8e7e8013018402f801302f20034004800b00aa04a466c4055873604240308129079a3b2a005c00900c2017c0098ac9001a002c051803707360e8407e813f0c320184031805508fe47541e683c71dbe3c246de8ec31e0e162c03983d50fbe3bb209fc3d102130e6c07e813e8147002c009806100be028c64e803b00e6018c66e8009001a02b402a80231146191c3708109079a11fc1e38ce523aa33a419d839919ae0f541db8cef0ae615042c582391101042602f806115aa042206fc4870315028e009800900be018456a8ac916d500260098179001a002c055806300c2017c09481f506b60e6c01f839919ba3364677858b0b0a338467880bd04ce0f7405186850792335c67480c302aa063c004845508a2126c67640a380be01840318cdd0b1633841338cd9017a)))) (q (q (ReplayFast.packedGroup 6 0x2212011c58b0b0a073c01192ad171601ec0a88619050a05f411280b1089e44b43cb4b4b977a2d2a3c2c521090e16142c583c918c61ee402581e5039e00b49568b8b1b4646842a28d1b17d611dc8d187849b47468c0d2854517d611dc3c28d1b800e48f468d856f17fe089c4c64beba41e25da3c2c78522e2483c2e0880d2242486431282a308aa3e2c55f480da1521e4a3c2c80d24362c4c3c286ba901b420481c820f1b4515162de8ac71cc622143b986df06321514003880d0ace151c5f592008a8b2b1c3b986df0632398c2de8545101b128c4064545958e1dcc36f8769232622142a28f05162624e2631c58b0b0a012c0f281cf00464ab45c5807b050a0544058861902fa089422791468cdb176463141c7890e171c1e784f10b5e024404a84c30cda2e2c03d861902fa071c227922f236600ca2c3c095079e171c25f84f1229a121c0258605171601ec0f292ad004615742bf85870c3202c40be8225246d45ce8b98b12a47b2214890878b0f26464c36f8b131e0a24ea91dcf051c362c4a91bc1cf089e44b43dc8796a46b12fc61d856103a246f2336c095079e19b2918c48f13e136461cc8d90a45f01840974b31a0ce2cc4631522d86160bc484452278a02194a90ec7691f62339a90dcd1b13d14866937848f0ade27623cbc7971ad9485e4fc8445140948462958966a41f2a8c4e5920d844e2ffa905c5ab1d89481e2f2916f0b7547fe01b806ca3d715343ca46c99e0a1b2417c509b9a4e426c7c951df9a820ffc2b3870f13d2477635e8b12a3ab089c4f451cd8a6a47328e9c96b239b14b44c651bd8ac215fc11851b9897e158495384eea2df0ac48b746c78d8e18628dbc96b088625da8dac98f131a24ec4bb84bb0baa0a8c2e18e150eb146ce09b82f1232b03fc097400b8b7a002a8b8c48f130945be1598032a0c341846bf820f2025458e14082068d8f1b1c0a84f698b9a3da28b0c49d22bf02bc2c140158b9a00528a8c61f25220be28a7c11110560b728a3d12d026d339e67389aea0b335c482c820f200d1f6e3ed89c1087a26ca899c3eb092a4642898c18b031206f48d0435d89120d72896c2f1020204ba890c6211e62123c55e511b8b720b7a88bc7af05f144462e18bca9e0f3c1c50851099df228d42218a409df3111477c434f856a0d3a876c48f14a5434e361878c819b033406785ba9ab3434c7f882131ab143ae24383d2a1cf12042324bff97fe2c4a86cc5c721b1436e7fc8c3ea1b30c0486bc605223543560fd914a977b2ef458950d38422085469c435d86ba47da742ce85056d43462ea8ab2a15f3eac7ef854d1fcd42ae25b854ea1530a3415f50a784ea0c42839c3e507c6290a7b2cf650ef110be2eb842f0c3541be89a861c8593175c24a83eb0592186a75bceb709b9035e26380d6885f498c217506b8b32116a270c56909c12db625b856516d92cb62e68b2c976348fc5d8878ca0d310fc222896ca0cb31cc37b44e18b7e1d7c39b915924ae0adc06d859709c2105a821c56520852ede21f8bb6a0bb0a842ec87508d4f1a9c36c50578ad215944c7505388ee123c78a926d23053c7638d8f1ca0a31b843234b49969217c260fc5d3183d411e2b4856512e9410e2f58b49a21e2d22820c5e10a7617f281acf23080540c62eb83eb092a0b2430f50298122037a80fc2ef209534462f08d10a03316448865017890e2e12270c35b09c1336666c923e9c2f11dc70b4e1588ee385214ac48f05293fe68b990669feb03b422684129d97123c7654fef896e15427f6c47708e22a427d9c47708e229827cbc47708e2270a7bed0671f462d227bdcc7316913dce70d82b89edf07ec2824f6d811a0e52669c5bf19a53dae8a6805303c93da6884916c976f17445db489588e2225422c4f678cbe1b9a7b2c71b08b53d8e2218f61986a4522300c2ed0c013d262ea8a6e9e8b00b401883f697af04a45eb4f37851a457a79ac72f0f16186a799c72f0f161882796c48909513c8614082049e3f45448b64f1d87ca4432722c5c7097a391278ac3e520b93c46295853514c93c26243801d01220dc47704f0788862812782c28d062d1e663cc89bf0886272a3ccc7991ab93be62248a2896f72e2c09647b98f722dec77c4efd88e22a5a77dd1370a313bce2388ef29df32a3c21e8a688cdb00c400e84c10cd93bde77b8449087a275277bc9bf1deb10fc4da4ef396d2122c44a4eef8922123c4e64eed833e06123e9c5bd0fa53ba603e807b03113b9e2e985d113dd3b962e1916e9dc347041e94edf84e208ca769c44d05de180a75fc4851d7d3b36245889521ed37ae0768dea994b0f842cc8ca49d9712445214ec7a28e1872762d1370a35329665284169d8707540f24ebf889a3ac266ec43719b92a5623b847115293aee8c987129d732b1c88887690b2e412275bc59318e5012602480969d6b036c21a87cf8f9e17c2758c0ed08313abe7d18c308ff711e43fd4ead8ad2340a755c9230ad222ea65bc48f196d3aa62f1844d23193a8e139858c90c345644304e978bca13242dd4e9588e211e448f4e7d8b6a16ac73e4e9388e211e44644bbb8b7a2eea747c43f1d1711245364e8388e223aa740c4831cff03b420b4e7d8402147a5e3c5bd178d2d9e0dc8b669c77456439b82b91c76138273dd10f0bd539d606d8dee9cab16f44064e51897a14dc8a64e4395ee) (q (ReplayFast.packedGroup 6 0x13c414c84c3097e08e25f5c25f04c20a6411c4bcb844e2f2a0e9c1d31ca20db45f54ac9844e09020e9cc6903a610d42438023159221345f5836d07a610642088081199603c42da90fd18a245340e89038959310d4564836d1d612b26884879921a22b1c3b487730d961b7c5644beb8f72074a5e0cad9194e2aa25a5c2a305ed2b265e082a306322d2c17b498f843e04e417c47ff804a25523cbc4711d991b261b583ef082d1a7e1b68e5086af15f42ae41d383a6121c011869f06da0f4c1ab8e7f1dc11a7e0e984870046171c30284bf0d920db4628914d07a61d5c30c8585241e15749538b0f0d3e03c405784190302126c094912c8d9312fc30281d318d2121c01185c7184a1dc43b9872d0dbe0db4628914d07a61d5c30c8585241e157495380f1030206c418c8ecb095d0fee302915c844b087c3cb41d3844a2b2463480230b8e1b241fd8e5119c212f41ad837106d2074c0f28beb039e1ffc68d860724163a5c4c6c44f24591ffe4ae893b0546189423b87ff16961ada1fdc225159231a42438023131a263c1e983b307f5263e1ad8beb1a360fec1d9847723be0f845b190e7028a1272364c225159231a424380230a6e1b241e983b3131a0fee3c28beb07f611dc91d89e71f3227a24c6c93b131a263c2ea856f178745cc30e46c98a6e08945648c6906b62f0c6a4904d07661e145f5907f08ee391c8ef83e10b322d8c15b813923aa1b2283fca5d1362159c5898477227141363c28beb07f611dc8ef85991c8e0adc7c589e89c8f464c52dc6d91e090fee52e89b114b6159c15185d5097615bc1fd4d498f0a25dc49d898d131e11dc15185d509761d641f1897c97870d6c1128ac91786346e5f5847723be0f9468d4bc392ee26141f291b49593089463484bf159245c4277914d0782014c953855d0afa15b45e19121136243b48b98620978725748e9923c969704e406d921c959314dc25f8605044a31a424380230b8e13448e783b317ea0f0456484eb0b16161430c91fb0aba483c10f8fcf254e2c3c34f804f015e060424d8b4b1786352485c90c72196417c8078d7b217a0f7c14892269a9329045258a5308ee3b325e1c12921062f0c82790851aca0a448d84bc3a1da422a5a5cbff12752b2625f8ac88d932cd436489b0857f02045e14225844a0afc7288ce106d20dc40f281cf1df615b47b442bf857e47346348c250ee61b7c3b491931e0a352215fcb4b044a0afc0118e47169648646124e47889e41fc723823d1fca420482651cda39a484290ec1b10301486e10f82f8844b089429085f10ee61b7c5a585371e0a486a7d5cdf3047a3eaa90dc5f124331d9c882876923262c4c7b4920110d146c61cd833b236108966348b4b0a6e14841124d4b88ee25425a5c4bf1696352c8b84b4b9696473e2c28c3a969731a42908023239e16141e083b30be21dcc36f84bf0aba0f1427892a7009e06040d883191695485e23b84b0a39f473c2c2920f878212fc2ae83c509e22e6458780af2341473e30291c3890e457215fd1c3050e309415f8772a38731a47718c250ed2464c2c591c31a932c4c6a451c3889e432211ac271046946e630c92b3030d46ce24e846884ef09c413b855ca2eb12fc670857d1e5e1572890c80d224145c625f84ef2372451e029914c8f9714dc3e550d1888a3c427b5c0af053d329e8e1809f047a2b5a634c2ff0046171c63484870c323dac14e91ef194d3dae0e18f6aa103074411b4f6b85fe061c0c582850ea5074e2db81d31ed538fe0d291a0973300b45cc4c6985fe008c2e384870c3216bc27881c303df017c0c3818b00fa0a1406581ef00a205445e1c34b0065151606080f8864b0a7413040238046171c17f8545090a18645c5864917860c948ba85b1090a05bc6344bc38b8e0bfc2428619079205422a2c0230a8a121c5e14d9d84f608e2650d1d512752f0e17f8b8b0b8e15d430c46c78a9a08aa2a2c02305fe2e2c2e3854502fe186432481230f722baa2a2c023090e012c17f85c70c32151404a81e48a8b0bfc6ce8285806200b48e7816997660542011c023079e151414281690b723a02142c4850b8e38fc2784169812a4ab40258545004612141e78e510b8e079401680310986073c363908102d215745e14169890a2e2c0b4816f2342105c20c81a5034616ac142812c9787171c1e780230096079484084850a8a130c8a68b8b1786468c65085c71a36123c57686189943148456387730dbe398c24280ed030a32847654bc3a1a24204242849717862f5c896caab21154346840852121a12f0e2428bc2a1a32b1c3b986df090a125c86880ed17ae06140d8908b06323b2a868c4851d6142062428e7f87da39fa363c6c7176618622a2c023090a0f3c728817302fa0c0420b84190b6a0fb41f784f1229a4ab42a290398b0a1572555c48f09222aaa2a2c521086a15142c38d1b091e187c3c8872d1b4711c42544d1b93ba26149068abe8a8b10d402581e5039e4ab48e08e630a8a3b2a142c28505e1318e22492168d6f1adc15b484782ea18623cbc56d0ab91e162e188468b0f175c8684285822e0b9a0e3c27f040d008e3dc8285012a0f3c2e381c700960794261914d079212043038619004605cc8c38468850b071c0258587012a0f3c72885c703ca130c8a685210f0a08944ae8a531362297452d84710b863e62112cac7243a) (ReplayFast.packedGroup 6 0x2e54968846d0f9a16ac2da851b1b2e17f443f88670f8e07a44094197814e1274694808100fe01f4290819719f2354c66f8d5708aa1a4a0cbc1971a52029c0138387020602041678d6a8d27029c0138103010201f42f282cf05b207cc2da846d0bfa22421c3cd8f06860f5469484f5014e009c3768693076a1bf49119259070e0e6408182bb05b207fc69e469386860f5427a80a7004e01f40818c830d261bbc1c3839919fe11546c446ed9b1e34a427a86ff1a5213d46c780a7004e01f464e86ed237e320c0814c9d86860f5427a80a7004e0e3408182cf092235ba641c2bb05b207fc67b84551a891bfe1a183d5014e00ac0138017076a1bf49119259070e0e74081837505760b645ca81ff1a861134448419789ea363c040807b0056005c03e8cd7193a33b4674845507b6065c1a183b50dfa1bfc9118673071a0e1c641841d073232f46758ce5081a0dd2968c0a70939483e2f091cb8a423432694c017005207ac694449f814e127a6cbc0a9014e472a69fcd9709f234fa6c7c017005207ac6954d5190a601fc6a880811b1e365c2a688ab172622826d2cda505710ad6018802f05693df6241836d09f93b3e2b28f7c9d933b3c9078ec8a59f00bc1f992cd96c649e423252cb88f2239a68bc52f1a2d4b2623b890ca58f182c962c5311d6d4b0e23c8477120d3a0e23c8e8290a701fc040825886e70dcc42952c189860784628506fa0de0c62917d22f06314ac62e392b0a457092491552bf85061572824c7352092165c26f446188c244a295dc5c50b921ee295cd0710c7d4ace2e98ff79fee419a1c0c05307020dd2958c25303cd4abe2cb82b689db13b492951c7a38e136a954d2390e054a96461813d136d4a7e2e285c914d226fc06e89009bf315946fc4c6198c22a72418c83114c52d962e385c916c94a662c0858ca52f30541da4dc1807e37027b7c5dd1edd4a4e93683470b193b9623d8ee4a2fb1724180917c82132d8c0848464a51f16ec28f81d904fe0b5410251f784fe0b345d351cd89060db420846398ba614ac8108639158d03f68b780fc9f7734cc7cf820f1f753ae62e685691d71456e2e4860708fa1862874c48f23ed39ee30b825c9a2f345c2238e7a9e2f41d41f1915a86af13141ab4ddba1d23c5c6ed51858196033c233511b8afa199a874c15d1bb5437e84284fb1ff543762d5911aa05f09f411c502d8bba40860fd91cca033461487d4f1b891e441438d90190c3539be24184189cbb170423d872e9bbf377c81690dd0a0243a26efcddf204213dc8174ddf89f613e486f4dcf9b9e056c0aa8dde9b9f373c0ae8f1a9b6339746d84e61a26e00748954db59b6a39840ab8e6ea51b396c0ab8e689cbb39ac0ab8e5c9bb7376c0aa8dca9e2f056c78b47b18f6202c2945cd33073e3f7207cc0c501f12d7e0ea8b5ea51303140a1528785fe061a942c1dd0461472622085d10a6a47242f55283815625e293fc03500d949ee1d98464a4f3069c0a44dc980ee01d46e4434f806200bc1a75271891e23e213cc4bd0a7213ba0ebc1d704f20812163c05900b60b1a937c3c116c549b6140820a9d6f3ae42c78eb6974b037423d8ba4992b122c64a4c1f8b86307a934c20103c92ec621f8bb0a4cf173c2b7861aa07740ec30f52118c0e4842932c6051709498e2628516a4c3070418383348f1f1d0c3c7525f85d2070c19a4bf385fa2fca8d8c43b23623092598c5d91661497622a8f28a147140427c90a29e33176478c91828f0f066c3c3525b833605228f0c19f23c149560ec820898c700dc06181550172050c631806c8cbf0f6c6df40e38cca197c0714ea586a2451475284c50729494e1ea83430709493e061818f0285492619086189b830cec1cb83fd06c11ac638186b10d1936e66e08c9d042636e2923c4bf0ab948be91786d8827f11f409f521da4ae3c8c36e520f8bf23b422fbd105247d00262fb920f184a1d9c882923f0011483e90e85f6909b46bc36586d9063117de90785f71099490692b8155177d48f62ae821f177d48de1d9855a97ef12145fb522f8d962d2a916c47f08cd489e09e8b68a43b10fc004483d81ba37ba004c009107948661f1842ca42312045c2520f8012124441e520585fe05228efc47b08094756151862ea3a734e42808d68a39f2ed428351cd85520b0a8dac29d0b1946c63b491398e0e41d227ec4fd09e144b6320806ca243025487550ab8aca42aa7fac4851fe93fbe2b28fee9c2711dc709485b8aca216a404c47d101132ce2e18cb2a2130164902477d80ea1df2876c1910a893d3603a8f4c9bff16fc6ff50e7895221cc30f50d1852e02c2865c4c7226d41fe06e92568cfb19f492b4f739ee60c62826c1b908f212aa611cc230be13d8e24791829b3f157434e851e9b2301ec04083d29b0f1d946c38d911b3d3c1e23b8f629d9b0a8c35b436b89820dac8a64eb1946215bc51940ad815202b273fd1e302a1391e2db85a905c1318e8f9863e8b0f17342c341f38bca146a0e9cc631e0d008e0e98301004607cc1b68e4718d247ec3248301090a45721f8c3ed07e24682723c48501da062c09484189a93130c0f084ee9a372eb411c4beb8afa160411c43fb833e06020f9c1d300460fec2e391fb090e0c0422787b903e50fee24383010b8e31a41fd837122562fac01686190c0e07bc653c649023644c2634c25f04c2))) (q (ReplayFast.packedGroup 6 0x172414e823b10a20bc4173888b15aa2b343748ad10a36048c582806509261294584488b8b3a16842c585890a2e21ce895801d072921b659d8b810dd22d6a428c0290b3a169414e823b05c6127c5958b710dd24a745aa48379716127a3a6c25300522e2c570424981824422014c87310a21d3412480290b1216842c58b410b8e41b42ce829910da1d8c28a8fb7106d21b60cf8b2e805308ec01441f58b8e172494f853103e92146129874d84920a648f08bdc84930a6414e8249017202cc5d7929516391a4602880f2849321b42c585890b42167434884f50a2a184c2e3913715ee00c400e81eb17c21d3412483d28e9b2fc430a825f17a609b41e48be5067a47aa348c58b075216242e385c505321a447db820717da2fc4018839517c613dc44e469190da162c1d4858905320a744459295048a21441ca883718e2219c64b8c13185a31ec15d833b07ba1d342808690906f171c2e28837113b2a142988a7c91172fb41098bce90ff171c30a8c01168601ec83c486d8b160ea411d83cf10da091482a8b2090e7162c1d4479b8b8a1e6a421c1a501b120de41b84f909f631f241bcc1709ee300a419c43b14d9127e2e282f115dd0ea614e88370752127c2d0859d0b4a18542c48515106631c4636839d074231bc57a812b1716045442282e290670ea48d585c50b92113c421883290db171c30a85c904be21446de48459f9e3edc12f48438b8a17243dc8c7707422c12419cb0d18f60e7c646449f8b8a0bc44338c4d18960e848d58aee875320dc2d0859d0b8a0a6414e858907520bc46258b650722006c24f43a99cc220dc1d4929b15e90ea615d886d10660ea414c80050ec620dc32881a5108a210c94d8b29173d21b641b929b18bd20ce41b85a10c2a0a646388b65106616241e2801b00a6156c11c825e906f0a7411d886d00ce0e941d38c8d10ce0aec4398117024604a441b8b6117921ba45a0825317d921ce43683a718b121b62d0859d0b4a185414e886d161a219c2c491fb1716398428a825f18f63f3c1cb8c8d02560454171486d8b8a0a741cc886d05e231347308aee90db0e8c1cc85a10b3a169430a886d15f231dc2c4812b23f62e2c08a851505c63f3c12f486d874617142e48e61089e2c12433c5c505e23162428c031003a395a422c3411701210e1d485c50b9208ec42288431066113c63748458cca48e4313484386822cea41bcad5074e2e1a419c04d16c90c9e23c8326905315f4931401180220e1240fcfc91f26084c69347ff9ab24162123c6050b8a091c8b547e1842634d224dc56906be1ffa194c49b0d2602c2123c7e10bfa0ca4123858d0afa0bb494943298fc217ec2fe812b103e091e2c48329092e0f0424e855f048e3daa40fc309092e12740d383c124de16d42b0824b22e2079a06ac0d502910c267dd8309103e3eec1848d24903f084469047f587d610b213bc2770fcf15fc2c647e18b56125c3eec49d034e49ba3e6c5d71e911bfe17682dc8d53006c0188374800b001429a86ff0d521fd41518b130d6649343e391a90f451f1e2f480228e6321cc39847bd80fe15942b487e106ae1f7237fc0050a62001429a88448d531aa437f47b1892210b237fc0050a6a210a37ec0dd1dc901be0378db48ddb120c1b68d908d5311fc349c0a7010201f48d9456388ee36441ad9102800b00ac89b80048a3701ec013801700fa03cc08d8186893f081428b431188e2330a10bc08100fe158a0f6c5ad0b6e1452054c47919e5007e1518f72800b001410b801f0bc6472a00fc0a7093a020403e881f03da007c05380a90f62084c24f807d06223cac5c781ed0152029c1888213003e1ec4040900d1dba402c22a842910d9127e05480a71cc907b6290907d03d90c2610982151f21085e10b88ab000a085424f8f8f0fce159c56486a922b20c2224fc83710260e1e59f8b1286132c4c409421780fe214c44e852706ae229a014c0b320a9001e113888a800b001c2908d37000a229c2968850800b00140038521097a07cc014828703e2483c409821700e33ec434a40299706179403d807f0a42338487c8f8f04ba0c0468680a9014e0c3c03d8813106e1f1c1518625195a055c35b4007800a14840038b8303da02a4053801f06121ec481f85e105e23592003c1ed000a2e0c42980a90052001c1c3858300e23542003c07b00fa14842fd85fd024604a40c091c5000d00a61788028841b464c83340298152029c1848029041a437c45341979bc236c2038c0a9000a214c2c18029041a34fc27d849e800f1ef429687a2800b2e0c00281970152029c2908007114e41f41878d28800f00140cb8d8f0a4213ec29380a9014e00a444e907d061e081c69d4005832e363c24f84fb000a001c03888a0859f0bbc2fe40718152029c18982ce800f020403f855e800b20a42ec80a90052083402e80a7010201ec038807f00fa15b42c18541000e0f5418981ed106630fc8378cad19fa353c3c98157031e02d413586df25423c14002449f815200a410680a7062634ea1c3c5a9015200a410680a706260b3c1c38453810201fc2b04387914213ec69d42cf815201fc2a08583059e353c2a68d80859f02046bc41978152029c69481970bca0c4a0cbc2cf093e065c6948d8f0152029c29083131a1a020403e889110fe108421584291b32341c22990e6859f34a4040807d0a42) (q (ReplayFast.packedGroup 6 0xf7c1c54c9d82aa0c6200fc1b9003d310609c8c4081a7034c2ce4c9b87d612542164c9781ce03bc01940fd81fe03f2282c5d50a09229621c88a498c7063c6314c9388ee3792646c5d71b19321e1de92ce9593159c5644c5d8a622ef2622c5b518b92fbe23d8bee985f0f548eb49398b4224e2602c60519692f068f78bc0975702cc93f4183853a060a32fc41d0cbd2c6e0aa924e92c70ba4930416788fa30120a5c1670295027e0398dc880bf068c4b140078c0a067c30382831636161402f86fb000a321c03e8bab2252324c22a91e3188a184403d814104ba027c0038c2e990704a48a747598b821d6263ec5651ef51e762b2879c95b7178456d402188f600823d2c47b0f4931761f9920a83df18440f749e98ace3dea4f2c5c320b9090e2b48242864b0bf419249e188e63c524edc34906a6105a4e9c49114d527260f381eb03a239ea4dec5bd0b8627724d7c04f231103e60ca80f8933f069476042558b56095249cc5a90b6e16bc7b640e981e203a406b480f84fe082a26dc9d309b627a2193c1b9064d1d8624890e689b7203c26d89c90ec211c44ed886987da3fd23b0c761133e27842df872f0f1621a23b0c4db1392203c4cf89e10ad224e48928ff489b726f44cf89e1101e317423b835f09b615a449c83012422276c012848f22f1136e4cf89e1137a0d7c23b85bf18ba1d846a087390b2a14cc26d499f901e26f462e89af1392274c2e0847707c6267c1ad8f60933f14f469b899f13a6177c154914d103a12cc4f28c558eb61b0481049af86da3afa467c4911899203e46789d318ba203c4d78491209a1cb462a4c7b8a7a41f235ac58d0d6a31c694d851898bb31744e94c5f8a760bbc3e04c4b86fe124478b4b938ad244ec1c4480f901e274c62e8c4b0bae439a3fbd2770fed15ce14e92b706490a062f08b93207e218c140857298bb10f44de4c5985fe456a62ac79110d1229623b88a493d32ec44f4438585fe0e12626c1b91c69312e23c8c4b05fe233a625c47708e227248ad89da985b165c1614c178bae0c5c89a861e982711d409e8f64906b16f441a4c0f896a3dba453c2fd114d300e29c907c980303748ef415f81ba11ec0af4bf188fe0ef41b483d292b715942b4895a8a0b12ec2b7850497db40bc12d4be5890610425f1c07724a12f865cc8228856b0ad40464bdd97c21aec38686b30d7e24b45ee893f0542036c5f18961089a1b744af4be395f643544b34be1925a2f7473a893e97bb178c17685ff01b611344af882312c10b8617082e304fe21425e7d17f05852f2e23c88b29793174c5e2c5bd25012ee634a821a975f0aa43ad4b9f8e823dba5c3ce6310f3128425188789707170c3b0860d0e721af495784dc905b12cc2c7882d0ab92e0644585b524dd2d4672a8c25165a1dcc2518b5096e33c643c5879323261b2c36f925706321e2417b4b65a0c630925b0c2df0a2d2d6e21f87f696ab06ac24e459b896a176c2cd4b4f85463a125a0c3ed0782042420b4b3f897e222c41b875700963172597c50b24d9148e29185cf24852cae8cb878b0d961c7483582f6965305240a781a708c9146e1ec851a847b08f47d2438585d2412a04ec6e70c7e0e1404e806c838b0f5c77840a7814e07122a8c551218a0bd20cdc2fd22b5052e065819b02952c86238848f1ef2116a009c031046208dc13e801295c32b8492b4b1d8b821dea588c445178d2c367a88d09041e3d3a318c03d016a055c318814296130a8c9214af989062e123f0cfe90fc23e8257acf9d042634c2577c57f01612b9e1b7808a95c33e8c26f4add809e01140994ad588f623e2568c471112a12a42c88cb8959b16ac2dc82e09157170c5e548a7853a0cba403c47b100d22862b69246913b15b48da4899844e43ea445c3c10ac121fe23c92c890db11dc77e4845890a02441b783d285bf16dc2d482de8df70a0c37d474da466121c8a992948a9702f4422433385fe0cca1fdc1a507f5146e19e8eea83eb13d41c940fb81f6146c0fa8da88a37369c6d691f91b5d03ee6d5851b000a152c64d80fb04261d32428c1d9040d2116134922486ab2fd41ca83550ab520de25f84f08f37064c7a5474d969e36a2158c2b11cfa3a5a363c0b900d9169613686c681f703ec3a68da90f3636dc10785a48f371d341098da88e9b02bc6d38dad0ae60b346d745a58b1636aa2cec1a902050d8e37183628a9747ec6d3451b8b1636da24fc08d226d0ea66ca912a871709b444c41f5841e03ee6d391fb193501967828e1b056d01866ed854a805300a403080fb15ba07d4094806483eb00a457780fb80c203ec092812b25762f1207dc06117724aec0938c5480c300a414e80610576127c94e829d00c20aec2e282f10362184c30a8b5501f6062c2c583a903ea219a07dc29d00c20aec014883680c30d04030802900cb4aec582406180c216842ce86150b161624730851517162112030c02900c22b9c03292bb181d01960958bf880c3019407d8061053a00a424f810110fd03ee032811502264aec62a406584761d3403280fb071604ac5b886e9024204ac5aa438b82562caa07dc0650e9a0a7411d92bb0b3a16943cd886d023e0b8a032c0650e9a00a42ce85a5053a08ec24f8ad515f22b3417181910dd22b440918b05084203ec33586ef0b1616241d4838b162101963a680290c2616742d286150b8a) (ReplayFast.packedGroup 6 0x6dc5f1423f984a1da42de88fb0eea3da42b6823f236a1484938847f209508fe36588b1235e43ec1138dff0272087c47f8b8115a906567d28195047e20cc87a84d50cfa06e429885708cfb19f425285311cc5135647d81b909a920ce6128b2d0ed21d9c3b986cb20b21b7c8d79271027a38cc516467d9c6a411420f88f689ab213482e8cc8847f23544f590f30cf906563dc8194836b20cc53141959f4a415c2e9916d0ed21d9c3b986cb0d7e1b7c7b482a9235e43ec73382c7058606540e4826b036a08fc7198e1a847f174c8b687690b7a33b45148bbb1bfe1354675926b01f106d661287730dbe2cb47b483df0ed2298c47d8a2f1cba217c18b8547047e06d45f1505791aa27ac33ec1b90cf93e9682b82ff20f23e9421a8bf721a316c45a24fa585fe30943b391051f4a3d8c82c90b396ca26da7d2d15b0b9a27f47d2848f1e3d41e683c883118ba1e6283cd079184a1d9c88290b2a18b31744db50b3a47e42ae62e89b4a0f330943b3910520d748fc5364fb39f6612c2818d03113fd415e835905720f242ac21a80ed19223bd48cd89d3891e274a855c1531c35415e835905720f32ec45155057a0ae2ec452f505782a6111470dc2a921fe1dd470d867d1cce1da43b983df0d961b7c87d82f7062e099482b4b7189122dc283bc095090e061a835cbb113f54166882924d2306122482c91aea0c7123c859505d9c6a21342449059827204fa82bc0bd0ef941560eb8e42a09717342f88c230ed2122436591af21f604e410f846707c22ebc25b8c5d1702136a818cc5d132533266648a7495ab2b5447a847b08ea298226cc4d90ccd40860ee8236a02f16fc83d501585fa2d123fbc43f0fed403618186189fd314ac53e4fbb8aca2a1a7d2c47113f93e8e7b684129743089c5d04ae781b22b9c0194fa1a05e09727cec2a313d1307e1ad8ca5183d2d265a484da8bdf0c042f74eff887e29ba5dbcbb7150136c62da85b91b613bb60d28eec976f29b45db8a749dcb3e8c6d7469987120a3439e86991dfd00260048ee49d83002476043f380120fca694c0091a5126be00489ae992f002464b40fd801203f2074c00901d1267e004899e81af002406b4aef80122bba7c8c00923cd1bee00486fa9f1b00249034c1980123062194c0090651050600481409ef70024868478780121e1a61ec00918790afe00482be990700246414f79801245ba614c009185120ae004882a968700245a14aff80122bfa111c0090445124e00484928cc700243314f738012455a058c009016100ce00480329edb002487e47f789161fda28fc4b509ba477439e44d995ee147a1f3c3e708d113562e883e305523db426a84d309b21d627b6c5d107c62f1c2f587690e0e2ebc26b90749ecb0c5c10f82870f593d8617f90169b0b12d46c28f518d662c4a4b4c5690aca25a26cfc4c51b3d2b562398ad49e9f0bfc7a5c48724c931ae23e8c6a82f700240bd48a1843e22827a4c36717c9360e004809522260a642438c4f0f0e062269ecd3d0a02360a798c33b06c13cb606e888c98ff11f463f4f03a19e405427d90c29dbb3b747814f2b86b620226b1c2a11ac53c9625a8ae08133026403644d589aa3502791c5e10bfd3c767e08f930a023f2a78cd1f50b6a30e2780cedd1e012b0e78c8ac30a662a1278cc52d0a4e2a0278acfaf0bf23ee244bc36d0906225a789c56d21b53a5e25a85331d2d3bfe29390f09d7b121420c4e4b8986073c2774b3d967a42aa374cf131f1a392c3748ebc9dfb316c0a8486390c60dd2778cc0101ba3c926e9c07300f2374a775c13d20610d8e1b186649dcb43f420b4edd9dba10a420f90bc9dbb42fc21090c69da30fac51c436587fa00fc1b24ec18c0e16ec1f9c3f507e600ca694c5b51a513afe06782289d5f08a434884f09d2f1ce426f422b839209ac1154e85899a08bc2ae4e7d87ea03626d7c4b51b5d39967968c389caf418c2f54b458b922d1270dd0ff220e30fa706c19303323b426fcc27b257d37166e281809bcb44fc07c4dc59b8a017a6f0c07704ca48926edc07700e638326e4c41d083e3bfa2d6c5ad0b6e145a562c0951dc1262682b89890ace2b126dbcb130a4e3aba6dac3c10ccd36c624f851e9b5f149c26f4dad827248ba6d5c30111a20a8c48b82b70bef17dc3594da98ada32326d3c5d5091e187a5e7cbcf0631057e09e815f20fe129478e86b29b333c8c4494d97837204f4426414d829a40b26cac9a9027a23026c7d1af20ee40b26c6c5bf1bf13626365871d05ee16648864d638ba6358a6bcc3490821356629585351375355e2e7852b0bd9354e29588fc9aa3123c5964b2b89763dba3c4c48f1655123615490ff10be399c3b4877301821b2c36f90fb235e0c5c03b82650f1212343504bed879e2fb2686c7230e421b4c3c88d0c9a9f01ec12d45718ae20c62139c2071f9e09cc12d4d0785fa1a5c6834d45805e00740794d438a6214d4517415f827a03740af4b2b827a11d45954d3f959a09fc12a4d35a216224a698d1af132134a606c80d69a1b4a8c17b4d079842096a67fd1051e6133f62db82e099f303548aa814899ef0a8c63e4ced88ee4b2a675c547045533962ea8ce499d302dc1dc4ce5837241ba5fec8cb037226aa33ecbfd1849057e33e815e96e30aa45b8918299bf037400f4cd781ba2e5a65ec0c1075d15662ac85ba9973)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb7e6a484f3179a2fb2169c20722c63a8a0d0c2e9060e040416e40d9984e0ffa00ac4f306d230a2002c2df235617a400a802319920b7c1b882e101b213a43dc8c250ed21c1c1b4835b089e171c002852115d6068407f82d3006607545d681e107c20fdc445853503d20ffc6b08a66834317a400a80231576332416f837105c203643df82e9000a0da47bc844f025e44bc7b881a10b560b9c258c19f0161068617082e90bd200540118cc905be0dc406c87bf089e04bc3dc8c250ee21cb40d883c5079a06842328e1309611efe75f87be81b30b841748005002a0b7c1b483711ef217a4664844f004614842778c290b6a03fc3df80d90f6a46ac09747bf8b9a036c3df8be09ac339542b3895e97c317a43dc8c250ed21c1c1ad83c516c6384c2028b7f1e3d0b86002801505be0da41b88f79157617a4664844f00460b842748d6117c203fc0808eaf235617a42278005026e44bc0584be1800a3de41708d43199214845f08d49070a44bc1038b3705b90b862e380050a4213bc61485b50b5e16a407f82e09ac30b7c8d585e9002a008c16f83711a5233242278be11a86040429081e51c9600142908f730ffd350e8fd81329a534394002852115bb46d437d88a685bf2aec00a8521229a24e42d485b70b5e16d434485e919921ee422785cd0046171c00282df183203fc17082e91a5244ac17082e91b0e2b72694cc250ee21cb406d811f1b0e1f5c4d189b5118633ae248904c85bf2aec00a8521229a24e42da868909e617a466487b9089e1734011804f008a361c16f8add020212740f485e90f7233ac4e98f1e99d711fc267846695bb30943b986df025e06c418c8eb11ed10b7e29084f3229a130c00282e915ba040467582df060b0c140584ceba2c63edc2c64cc9800a148464fc36b06da225c8a684c3192d2aee00a85211ca20da42f284bd1d8a08046708053000a00cc7bc85e906da1ee422791fb15d6171c0668ec1232a008c7098aba976f0bf41e6915c96e315a43af4b619c66244a00ac01504052ade2958ab6962b0bfc6f54acd820a0b72263c1bf0661080e29885351fd1005600a8005159a00541018305060e0014058438582624a7409a4203802a14841c285e505d217a400284c7040602c40e081011c8e14542278e6102690e1600a8385060e2d821c2c015000a0e14566c5890b02258c0584385870a0ba445385e50a42120c5b081c10202391c566851516e24a6c57b8b1507a52dc609691ab082d04261f6847d02112d8600285211ee64a64058457385fa15ca573c003178116ee2e48f6d1f19131e2f28b6086df44e43c541ed898a15f48fa41b586b641d207ec2870b19005607e856d15ce00542dc81b5098e4a6c5f2401581fa15b40da85c90bca00141b78489092e005430383ed08fa10d40f685ba86df03f42b681b50bca0dbc2638ae7886a3da2263c1b5000a148426381f30402132624182d5082610441b38c9685ab120c1f782d51ed9131e002848303d90dbe2e49137093e0fbc1a4860f19d6104216acc9706de10620f6c4c916e103f60da852101fa16e42d681ed05aa0b2c57b84c7092e120c28bc49d034e11aa263c167193e422a07ec1b501fa14842f28517040217240028bb70a2a131c64b85b5093a06ac0d38ae6976f2bdc24f918702a12cb624285b501d2104a07ec521165a332410081b50b9217942f48005090633ac28a85b50b5e131c64b841706de03f469481391a8614c429a8bb69a870f140b34ceb8b922bdc89b849f02ce00744ed80012256327c6d94cc98bca145a596c1b50bca2cb410080050a42120c5b88515226e0fbc6bc4b718b6a131c64b8412836b2dc42b681b51ed1327e4e9852f196d2dc66a181b5184a1dcc36f85210b1a0a1c18b4b2d8a42145a0dac5350a6206d228bc5192196145a56acd6109b52aee61287710e5a301a542c1ad01611fde23887f6950311d47754a7588f62aea531c1471cf923ee5d88a4490bf0f8c06e91148f13124421f801483d311dc23c88f4836f06545408a050b7e06dc3c4890108f207a44268a7b033641644b585690ef121367b1848f027a36243c541e9832a1e2448089bf14d207a45394789836e065454085bf140a176417f87890b92121463c8a870aca418c8ad8a7a8f132a044df8a6908ee1e244b588338ad21e823c4c29d0f5a19f610f8bfe847f11cc1f2903524ad06de0ca8a05146a06dc4808c4d092229ca0dbc195146a281454089bf047e29a40db85650ad22a1c4b584d58c0a45f20dbc9bf0b7e176483181b714f64174163c4a3233508fe2df8477036e15942b48a8712d6121c1808095047e29ec1e0911b150a36141f083e316e230e211fd053091e04e464f8e34836f17646aa8a72832b3e942de8195206206dc11f8435058e135433e819b20b2324435980db1bde1e2423c87788f1315a4496467d8f12431226ac4350f1229d44dc905919221acc73a438b854246047b142c79f4a23ec62e88c2847f30943b487670d9608fc8d79059027a42ca11fcc250ece1dd482c9270836f1ee481885d3032a3e9461287690ece1b2c88286bf047e0aa43ba8f69058646bc87d813920d606dc23c81c907be12242e985bd177637fc2b2838b096a2ebc1f0922c836f0aa461287670d7e174c16187690d9643ec0e48f6904de1dd41ef8e6703320b1c3b8872d15aa2eec6ff8fb30aca) (ReplayFast.packedGroup 6 0x2c879817683fb11dc4a0417782ee002c0fe84450f8e252a222c0d9001617c43b4919306da111423c8471117e236c6bc87ce89fb1bb47be8c5101ce03bc60c444586da03b463f8471162626620fec00b01b243cc2f88769232617346588b13133505de0bb84fd001603646ca85f10fa61da43b3870703fa159c00581771b2a13f44a0892912860f8c83a85d106b6394470d894883fb36542f887710e5a1f5c3e381fd132a22fc0dc844483fb1f1c0fe8a0719de23620fec7c71b2a17c43b8872d0ece1c443b487070bd21fdc53a88a320ea036c1ad8e5105e2237c22788d51f8a0dfc6a180f503f91fde6ca8c288faf26444f689ef19de0f8c47d88d289fb05dc00580d909fa342c6ac867b8aca2e0a27ec177001603642de85f10ed2464c3978565128e266c6808a0b11f6166415b4177801643cc06c800b0be21dc43968ae50fa6159c2f484fd127a008c0bb88ae89fb036400585f10ee21cb43b491930cf61d9c376836d09064b0416a8ceb1c6a13f406d87d70f9e265a27ecd1709f91f5e2e8848301b610243eb88bf03721fec3fb89989c6b002c4c88ee7194a39444fa8e1b8976360a675c36d090603b489086c918fe4702572c00b01b22b9421f88350aca284a572c00b01b21f4c2b2894713e6284c2f887710e5a2b9467588dc95cb0254076830101be06c45724e0188ee386a6d9c5ed0ed6391a201c5950805002e00585d301b217b43b4919320ce136a222c445242d368e7be836d2582345e0f1800899ab2e2c69c4cb18bda1da439a8c0c988312ec2b78f6e8017002c60f84491de93026481890906fe23d2517c477125d002e60f8a2f001603642f48023196230223fdd04d18821fea604c5d30bda1d9c8828bc9a47e231a517c0d9145e30249598d5c945f03646048a2f086a174c2f68767220a1da48c980ed1d7a0d6c7008bc8981303646044c1f8ba603647fb4c098ba617b43b391050ed2464c7518bc9a0ce48fc4e74bbb88f2230a517c5d30bda1d9c8828435177638049598e35145d2eee91f8e8a945f15945e442d58dda4b0416a91cc85f741cc6d942bd896e471a005c2bd01b243d417d8bbb19da174c2f587670e221dbc3a187690e0e28bc4d389a3134a002c8a44a2f8ba628ba5ddc2fb01b2174c87a85eb0ede1d0c5dd89a713460db47288efb13592eee06c85d321ea28be66685ea85f703642e990f50bd61da417d8c09134626ac68b89a485f703642e982fb118226ac23c8bba85f703642e990f5090633543058c1f11da0bec5174cd581b2174c87a8483183e29142488f1e981333b460485bd19a9302651d8cef11d92eee2b28bc480170d6c0058e5113590af63e382bc91f70c045dd42bd91f63be415e4bbb812a302215ec0d90ba617ac3b49193057a419c4d542bd8ba617ac3b491930aca2c4415e48fba1ea23ec06c85d30bd61dc439680ed06da31fc69189a9134e122c6d148fb81b203b447d84850ba6159460f8e0117760d6c2388e669e2307842784efb897607ec1bf85069da307ec4d64ebf841e413a755c4790fa53a8e2e990429cfb089c2b78fee857b419c4d2400b87c6174c25d800b06fe141c15e81fc9ceb159c6af4e6798fe26a26e9c39506a610426c1c5c323a92b0e1808d828407080c5614c9b8bae326a643c47f190d07be30781ee9577130455d42d780ea374a069c2d701a5397672e92288cab1844130865504bd397600c80ab0c22183c3038041008644c2604c4771811391e2df875e8a6314c45844b1188ee2c4224cc96909310a0629c82808b3716fc2cd4b4188fe2d02720d069236d307e2f8876923261cd425b8c1f10b538d67958e92836b1c1c0da4db18b5636c26bfd0c11afe0e6c85d4e1b88f2242a6f5c477141525c623b8970952b38541138a949b673b4451b4c4388ee271a0d6c1ad1885304e1f58495182534c609a8d310b393656222843f140d35e606d8c7e9abb11146ae4d59888a26526a9c47708f22422685cd0b14153406505899b1a0223726a0ca9b19de248a698c137019204d2664c4771475167e247859e97cf36546984be1888a283253fd1ab09e5256e2e39152929711dc23c88d6928f256c4a385651295256e2b385691445255e4ad895714ad25a67208eaa8f630f8c3d840d981b2332453f40d997c214d406c896897c317a40118a7f81b2080a4b4cd591e2207a46808d5292cb25a44b2856714fd03662908be1039a036235ace4b03c910ee2e6861c81b300145f380d90a6a28a44fc89b31a820a846bc8b4c81b32f842908ce11ca2001406c844708761ad44fd8f13136935e61088d618d661afc8a540d997ce2f84728835b0bd2008c002853503d2173461280d90ed216648c982b71346264c65888c2985327b446b8ceb140d2f9e002853518522f9c4fc8a6712be30f46a0c9f920ce26ca61ec6b3249a2262614cbe11ca2148417e829d236a16041e7825d0cae2eda5f3c4450a422f8467091ad1ca2014c0f281cf1df615b429a835b0bd2008c00281e917ce348c8d889b49157159c4554be78b7a2f9c26d880711c12f9e614856717ce30a64948807115d2f9e1138d410b2a2f9a0cac5e90329309e297819497db07040584be1800a17a429a8194975b0474091833095d70db42794abb86d245320c5cc3d03150d2625e903f06923b123dfc47708f22312173c36d22990b86682848924f5)) (q (ReplayFast.packedGroup 6 0x1d7c4308cd08663476419841bf82ce070c1f881bf02ce0bfc5a2911f02a203b458a83cb01150fc60b382ff090e06fc07681851dda2c541f883cf082d06fe0b381c302ce06fc04a8487250e0a745f98b9b0f5906fe0df85cd18ba2db426d433381d640a20dfc167223a114c17f8bad06663b9c18981bf17ae410c19b4bd78666059c88e84531dce0c4c0d282ff090e31e42688bd71c82079c5f4433382ce44745d68333208716241e4855a975b059c88e8453090e2eb47738313037e06949434bad82ce4474229848705fe31e41998bad037e3dca5d6c4d103ce059c17f80df175a39045f45031a06231da733cdf906252d660188b58984715a466849e1827a27825f3c2fd107918ee31d8e671845263609e845c8fbb43042809012845739ac11591f482cf22d40b3422b8da615b48214225a57a08aa0b3c22502ce1f744c6904f1cc62ec4247890e931b089495992311cc51f762e685ed0ee61b7c3b391050ed21b2c5f38e33117e3d8c4644167844a002c1e0898d07da1f740b3498d844a17a43dc898ca0ab30fc7339182a08f24bc22389329f6f122478c4225844a22d629784d10329217e150885e907b11fc1e088250b4616842328b6323ea069c57745d19d260e2e2df872e844b2b1c3b48735181a089426d883d07162b1c3b4919320ce0bf46778a0f03362d142e88a1c907b089447092b309b50e2e112883d1f6e134482988b5106a159456a89470716260a41ec2251f6e2b1c3b491930ece16fc6af84d115aa251c41e9059208d414e56387690b7e15a46af4fb7844a2b1c3b48735181a136c75c88ba8f6f43a47db87b69ab311e46ac48b588e211e445a4d5988e2236a112c60520a613142be91f520aa0bf45a28225256641a2112c2251ab1415662e9053098a15f48fa8ac70ed23a4c6ff82251251414e82982fd20aa18145a28ac70ed2464c82e906720d317a483481d31aa141a65048cef11b5417617e90550c0a2d146ac86391aba354231cc63913b135666ac8d511331415641285a30b420d72829cac70ed216fc829872f1d6e2b1c3b487351d261efc1f6835d183a2d02829c56920aa4acc82950558ad24154494505787da0d768fa8c390ada0d72112cac70ed21b2c442822521f541569598639126d414e2e685311251413e0dc8570a0971244487444786be111a67fcc3119fe1cca822c1fb13bd410e3c98c3ea07f13147c64db3843e0bd22c7c5bd1b66163c83d503592620e244e84ee7815e09ec7454e47896a3b9a607c527181d34662e48e468997132c68c4f4987de3d2267cc0ab19f13ba62eb8d5483173ba40c5485f88f6217a6c2c5c31b091d862eb87608c63063c318474da5621d32818c39b18dd409e0028ac71bfe1da2658caf71961406e63c84daa01746ac08f84189c8317a43cc8eb91c810cce0e183329fef076c2ae4fef80fa02042344fe9803608227dbc56d246d3ece64b8c7e9f4b0f8c6c14f6980c634aa337c2ff05d219ba67ec5b50b5e33f2078c485003203c48984b15890a2c52757c0cd1d5d215e240860712b51ea606e88570f5217aa06ac0d51a2d04de30b8260826704dc099819d02053cae2c283c51875111e22380249e0f14845e680d89df7163413bc277053d3bd648b884d14312f862c287648d171a2c11544d9898a1362353c2410d4e3c12052c1d501491f4e5f087d29dcf17740fd8527239e0e225f0cbe11789096610f83b304b13af614c827b1d470f4412e4c6b98d6240c1f5890498d70f941f1890e944f31ac50c85db144d31ae2ee85df156500266358008985308246148e4a90430f044104e9d8a421a2406c4ac5890e2b126e7c5d70baa2ab2550ca8f15420dfc53440fb9b9e4a3407d4c1d89663072745caef0ab939ae8d78e6b21f539de10f8b8097c3173c2e98be09cd7087c09c8b809cd30c6483786d90ada1b2c73b92469ccf12242b68f189c8f120c63c439da16e0e7485c4d7f9c8e35fa72dc399210531865fa839500623182723ce471aea0e8485b4e47874e0e646bb4d879cb6391c6c34bc7a10a2f1c6044e5ba16e35d41cf90b89c8f0e941cb8d769c6b43241cc90bc9b03433c86183a11b0113de27c84f72015386e303917a9b3f132c0098d1898c3132c6c548398bb2187441c878c906320c42248c6099a316fc6684d8ba37a156a6c3cd7b073642f26b6c4911569350e643847f0d2600ca566cacd066934661df85609a2f12742334bc786be420a421c567178d1f3e2c6828306f2210c05847659b0e1d9474e87ce9a17065c8e2839b1b9e03ec68581571cb5038e06080e30a89342e734839b1cd53406017837499d70d7c7834ccf8afa446c82a8356996315f46cf4c9d898613c247dc8fb21c930a60eb8b2f248d18de31b8fb7065d2e4624183d28f83333c3e04b3d967a13e427d90a4967b3ffc27b900895cb0d5c923853e95bb15742af808102f529d67cd8d2f041e3ee249ec05106e923ee7c78adc91a70e6c813408d8726023489b48a3874a0e7c848464f9a620cc2286c64f041e406c1cd9022811b143404647f7967a30323e7c7651b151f063e790948a7314e43e047d7a14a402427d90b48f9f35b41cd909e8d9316fc1af83e3238d174609e919c888b34745c88d1880133df4376836d09061b24770804b00124b0404b41779696327492b400b82ee002c50b85d101b210fc72b84da82ef) (q (ReplayFast.packedGroup 6 0x2f0c3128bff070e1adc63e86b90d6615dc0c782930e8618bc1358de1067e003428341cd81d21f3451581cd0a6229ca0e6c1cd054603a43e68a6f096a170c58986b90d661ce4317823f12c2149c6068a710c0a326457c8a6b07ca297a11fc0e9071229ba0e6c0e914de0bf44b080fd96261ae439c838881d3073453680e90afa08fc07e8a72847f26d4074856d21b634444fd41d7800a3ae20e6c537136a075c2f284bd0b8e20fc1a4896109de35248a681e306b607347738a5f1d8229ac589823f2326036c06e86d911ee313c0d881c3063228aa1a4c1d7047640a20fbc5e5097a2aec0e6914d06e23b14934886283af27ec074857d0b0214dc72881d71a9226d410283490bc2307c53941d793f603a42ec857d14e215b44b087af113103a6074911b06ae2bdc35a85371c8607dc0eb46b5908a03a4262911b0a2b2bdc5c440fd94e212dc2b2851481d303f45368a71096e159428a80e914e5145606c881a81d3344407440fd81d2179425e8e510a6e4a6c28a40e9936a03a4728853719c2014c07e91b50d6a31c207ec9fb145603f45a640e9936a27ec1508a7114da03a42b28a730bb214ec5968a2b169a3b3c681919b04222b0a596c9fb136a29c48da8961159330f48334ac389462f3a355cac90d562c4a422ca73215629b2401c5bf0b8626e23decd251f6a0e7c7dc45ef889a2bea0bbc6df0d7a1b4c0bb45bb9882136a2c7c1e303c200ca265c491182d0efe6b28ffb042642321b3cf2f0b1908568308367042a084c7f943679ab6084469d42b1a3f646ac278420180ba01e41ea922483e7417c807820f1af503c629d8cce81af344c07880e90bca035a07fceb7169103a60df800a81af03c42e481f30c0e0fb462c8b951836002c06b83671f19035e0f98b9501e2316400583ed183616dc06b80e901fd07ce27a81f30b6a12cc1008b2d01d2022c1ad843519c6137a100c4851b222e341ad83010f7a080480b41f3890a134427a81f3077e0d9c265807f1b220d6c83685ef0561132e60d85c91f1a085a1b3c3671d010efe60d912b111216142c583bf078a3a021dfc1511dfa2b9c04a81e70ae907ce1f785b90b6203c424285c909a213d424f91c1108a07cc7b68d9106b6102c8368ac305631ef42c78201a58a200a0f9c5c9042e0ac4100858503e503c610b84c508a615f488d835723ea0efc078869d1a2a172460d84ca81e313143028e85060203c42dd4d158b561362689c005042d33ee6b58d6f08aa33ea55ecabd03f6287a3f3c0d910691d961ca8764846308c401181e68463079c29e81d104623cbc3f39080992f344c1cc83a71a291a3623b8a10891b14dc667442f83c2120c2468c971b450e0e2cb8db310590d8e1f185d508ee124421b8c8d06de10bc3c5878d0f221c1c38a872d0dba10b4255803f0d1a0e0c1b14ee59dca2c4a7c0c30b02a13d1629384b50a0d1b963b487670e3a44143db4011a3e21b9421483db00220cb276ecf4503a93b5676a8edd1a56108466d4edd80c6083c8124ed59f6a108476a4dc99b923b72353c28d0d4d344e7c083a11a2541e6185891c9a0300646804af595ea4332808d0111afa084c86644318862105270fcf6d082932ae7108cab0736387a6b4c05700ba35a2839cfff07b64012837c0051109160e2ab8582a0d3016c135469798421a5c12e505d8b161eb2135c1c904d62f8a827c47f078a46ca037c0fb00de0e5c0cb504b8c2e095c1e94f11891e412a00acd490066078c00a44c389863c421b9c5b506e63db264cc60708fe32d2449cc9922ee224a585c4911615411e1e09170a08715bc2b38f34a07f11fc1e092cca0531794728853719c20d2402992689617175c6d0878f16153b0e06e89e122ca224a712c3ed0c0e17247128ec29ef312fc8fa4eff92720e448a64eed890e46e206ac5b901a93b9e1b483711ef139062e085c31389353e1f591188ea3123c4f0813d1a190b2615185d708f204f41f582c9244e15b438f87230ea21b4c259923c99630d6c3ab4aa388ee2a8a625c97701ba22f2414c5e506ae1a7441443cb8ad20f2a5ebc30124212f2e09e8b4a82cb495c35986bb249a19fc57e8165043e020c12e44c785fe0c1c2634bad86be298a5cdc3bf22412dd623b89ca96d311dc520433385fe070c199436f86de3232531c4430baa312a445c44307c612448c84329987247d4445926f034e050207fc0ff14c505168fa926f187215fc0a28328900711c4401489f8b7e227a572c3c10eae362c00d8096916b05545b4486788ee2f2a1e5c5bf079520f623b88b48eeb11dc51f452f9962446a265c605207d126e2248efe81e3023c078448d8906132c1b383bf049a0f4a223ccd309b50e2e03f8d4e842f059c1c58301090e06fc00586050bd213440ca852f042e219c30c4217812a0c0424385850b1614fc7428217222620f415581eb01d644c21c5c4d1032a14bc1c581bf0bd2134417883f183ce3f221c5c4d1032a14bc2f48167037e002c30285850a7e2b9488d81d7078a0fc4720838a87e317246d88e80871716140df800b09a217a429f84c523ea065429781bf09a2065456387690e0e464c0058775071637fc5ba904707e2495c1af84472362126c2468944845f08bc2f74b15845a1eb245ac471147121860948123189d0e2e1c587759c2a3ae47cb43f192821dd4247863b12dd06fe45a81be8797) (ReplayFast.packedGroup 6 0x2da40ac830108de1ad45ba422b82b200141158081184e3322115c00502b2020410b84a71bd507f60f482851c2a352c1b48489045607f4002887884570aec0058c390b6a08aa1b4c1e9050a173470a861f0f161b2c18681fd1cd6002a186c0051cc50a1623b8976828f051c1fa926e84bf0564040830108de332435a89c4844b11dc4f641e98b8a07a40f6815908de21243038f9702b211bc4248607103620f20f6c1591c3638520f4c159060207a42b68a2f1a962c4c3599193220a1b6418c84a30c410246048837107a507a60ac830103d225c429e858d050e28bc1c38d4a83d305641808a2f1c2a352c0f68bff0c4a0a1c10f81390b1a2e0429d81e883db0e1c51741e9945e0a8c30585211b6e31f44c5415988de384c30381ed12960a14961816710fe097c5c281e910ce0bf467687bf05422ffc8cd8b4d16621adc312826d07be0a4c0ac877c83d307b414292c302ce21fc709825f0ada252c0f48ced101a4154700856f1aa614ec2c68287062e1b648c990670f7d07a60f682852586059c43f8e130c0e11bc5c2822503da0a14961816710fe07a44a590670a661ae476787391c020e240788d5284bf0a14961830d1c0212dc0f6894b187e1e2c3c686cb0f7e0a844f282f70272097a186c1ed1c26252c170c5d90c3a1e2c3658e6a850b07b44a585d91c26181c237828505c221fc65a8867061a18743c586cb21f646bc44c821f02722e04700430d850a11bc170887f1c26181c5c28225196a219c0f6894b0ada3de45648e0085c3384c303846f22ba0b842b688851e0e208406c42e19c261efc7bc8530850b07b44a58e13050a21fc00584bf04550a160f6894b19da1efc29e8285050e3c4c2c6428583da2d344a5425f9c2611bc30583e10b2a49bc2358e010766153c3a4915903da419c4a5424588de182c170926683db384c12292c30c0e11bc0f68b8510fe4b1c3df42459c26181c237915d03db1efc0f68521000a34dc43f41ed83da354c151860b0a3e4b0c413824510fd08be30586c883db07b467682fd044a08bc9618c0304bd09e60028bbc845f0a8c4338e130c16075c589887f0d7241f439c8521233e13744f4835b09662b9470041ed9c2608bc0f68e00845f0a142378e13045e219c3df82a30d2609e49618c7d0a6607a213cc5e50c2a12f440e82791dce21740f08ec0850b1efc12fc2a310fe0014122c7b9174508be11d83150605089617f87be83df11dc4d240e5907a3e5c5a68e16800f10e487740038b5e217400184ef229a0f3c89583c502a22b9c8fc86488007183c3038605010208ec00387c30006078412284eb049a367481783d3164a0ecc8a291fb1602488456f928315b22aa457883dd007a19a467440038c0a001c3e186110b5e13c48d583cf04c20f1400140078b5e1844003825f079e13c2003c61101ca13ac3038081047648cc0f783c923f644a40a88adf25062b5c5748aed000e316c19e81c5061a2b4c380854d044907be040823b24660f248fd815125062b5c56c8acf15d216140c780bd15e2316c2a683d920d22b4a072c58b04b902062e38301012a02046279077019603948918eed0b5e07bc14280af229a08e482e41bd890e198c23240e581ca12fc42e88530b1e08bc01940e586d22e6a040d0d9004614f4444808101ca0052040c4870602171c0408fa71cfe1862072c889004606f44228095090e0c040728189028e1a5c56283c502a22e12444c095090e0c042e3802f06d213045f884f123f6329c30c4845908a220629e8022908b2114431c29d0f59211686c8d1b04fa46d241fc30118f1096683f86b30e3649345ce8259177d20ee15082c29037206c06d92570d66464c92686d91eca2bf240dc487012a0c046278189036236b23e6c7cd13cd1fde247813d1b111f3658986bd0f2648fc55946b5812a1ad436c91930d96495c61b8b4a8d6b0c640d886b520ed1ebe303847f22b91bee2ec906288071c3420146b582721892183c30706091a9653089b701ba23e233ec8e301ba2842319ced514e916966e48f008b0312446608c8c88af30d483a4035806a02cc22b451b867a115e0e29051010d0d8e78785f91e150bce2df8e40857f101c1ba422388a2125a0e4cc4b1275065600e802f005600c43028607000244ac0ca82f315a6016c15f815115d2000c1858d9d1c7e01e456c831515ae22042ba81c916b246b411d83630506088c37d865115da2ea492283d70c650d8e11d8ad715e216342d284eb0d4a2b7c357851a857f0074017803107660afc5808adf07320f24444858b17822472179ce891239065600e912b0c9200748958031032a14841798ad306c649d448e4363832a0074895821115b10bce58b9273040906560ca801d2256181c302802f00620d8c0db88890a7616044ff8a03140215942b785d515e22f4481791a515ae25e4179889f0fee115c4fe4581803a44ac018820915a618140fd8a7d15063b3c4dd43638c0e160453d8023120204f41b145818b4e14f42fd8889025617f20cac6070bd206540118363254a1814298c0d917790d8e2d782b125050d264ff881706c60cfe64f89f885030b9c2908bbc847f124400641cd8bb20b0c869918281d3207494d8280801b26d407487cd1786003453680e914de15b42b78a710cfa491a006c2a3039a01940748a6f0f9a073415184b50b8620ec2938ee51626)))) (q (q (ReplayFast.packedGroup 6 0x10a4072900282e3049c69c415780721b1a09ac1570a3504668d58d38820b40241348ff081e7291c2938a4481932eac0598782810f1d3440f4035819200d408e8f5c806b021c06481211a7202e401a8ffd007204d46a2810b1db6064489b8fff0f3e01b4006863d0852144c3709005093a125c0d384511e524a2461781572002033e1e48dfa810f033c0648bfb024234e405c808702fa05fc5c24087806a3ff406481211a7200e40a980cf1bf6021c325864125c22eac803879f0a762fd487540cf819204d422740cb854235846f740c98192401480180351ffa032c2528f5c819704640828d391db60e9420f800c806b014494d8fff006a400c0659005083a07a2065c035019312741c781ab070900d609a844f078a00d4064853d0bfa16ac06740c9806a04d40858edb024234e4227929b01963ffa01ad29b1ffe0f148008343079e37ec1e68135024234e4064805117f22fec11290050c3203cc0a98171006a3ca2112c135127a0d341e280cf892e12740d38b62819714f4802900708520e8400640c9826a34040648edb0196033c94d8fff00a22fe45fd82252006113c0908d390456033427285fc845717cc80383a1001a10a48028497078a2d8a112c42103d300341cf81e883df0f3c6fd41e9a25634e209ac1e9026a3ffc94d8bf917f62f942d585b9093d052e5558217196d04d60f48f49200604d47fe880903dd04d60a58f5d03d2400c09a84a516aa4012110c39f044104d60a581e9235604d20a5c1e92006052c1e783c51bf6400408c81051a723b6c1cf8421044313b45d5414ba0063ff44049129029604148028f291db6107c6f2865e83d310347fe81211a720fe408e8f5d03d20e9c3cf9007226e0e4c29b858b16b2426a0f7d1371ffe0e5c0068421083a3b6c8a1900483d302e401c806d0c7e1b8c79883611ffe0ce489b41898b0a40220acd29b1ffd05166318f2881ff0644072c1151db5020e7258f208027020c07280ff0026089c146901881cb03940a2401381ca004c26d40e581fe004c04180e515920622072d23b01fd004e0098083057603fc0ac815303d220f40f790fb235e08847cb80e50522466c59890db07be1df20f7c013107a03fc3658a5a83d3020c1e082e10ada3c642af8489043e460c94890fa8107020c07f81e924760a120f4c083002608920c4c0130ee9020e0f48189010634da0c4c15901fe08ec0f780050106008c1b881890a4e089c3e68829154507be0ac802303de03fc1158b75054618944f48bff027239dc551422b81fe2b1c75c8767028a44142b884a3232d07be0098cc9170e0dc2041c1590106008c290822b03de004c07f8aa3158e11dc3b990a9147d08ae041815900460f0488d853e83df03fc0f78227031107be00980ff0b9a2b1c5b68773215233220c4c01301fe182c3538b68810714842e2853b0a7a004c07f81590c1608ac0f78cc916260a8c5a786b913d20d6c39c86a30712020c0c4422b81fe0a341c38f05188608ac0f6cde3071107a6009883d01fe48ec7cb4083904a1d5c04181731cee090a0a2c1ef0027004c0ac82ff01fe08ec0a282351c36079c1748bd8828b05140df81e902b2004c07f85e90c0e0bfc8e18deb052e15b46da80d903da22649268767106217c214bc01301fe051421d82e10f1607b4365889883d305640098145052e447c0f480d8852f056488f8013223a05141ae8ac70ed21d9c8c98747220a2c4c26d8245188508d60ac80130c0e11bc4ad4145828a08d45ba428588ee26520a2c46f02b2004c303895b028a0dc411ac159002608b63038f6083db11dc54d414588de056417f80130c0e2e1407f911d223e05142908f9d06522a8a0f4d11d06510516237801302b2447c88e814508de056417f80130c0e2e1470d80ff04762a8c11381ed0b1a08d40f441ed81fe08ec55182270c5207a60f38bd2831311dc54f401381fe08ec00981e70312008c0ac418981fe08ec00981e702b20bfc2378f4f170a420454a8f0922562b5a009c0ff02b20bfc11d846f031221b47a78b85152a2f5400991bb02d106267cb84a71fda3c1c5de40ff83d2062443680ff02b207b442284a71fd906261168159031203fc0f6846f0d260ba404a82ff098e3dec12fd1ed065d08b607f81ed08de08b20c4c1ed01fe11bc12f8189045b1a4c5f341bd878247d42af85b5045a06f4937425f81fe05640f6884503d221b40df8fec831307b40f480ff04be06fc34685d915460a142908189027246bc3698793113a1872142c15903da0a140f480ff037e1a3487d821f10c50a163668737181906260f4868d08de1a4c0ac81ed012a03fc17f90770312036c1428aff052e1eb410f8b75188e43ea12fc0ff02b207b442281e906e237ac06c825e850b03fc0ac846f223e119a12fc1e901fe05640f6884506e2070c62780db1ac608ae23b89c483db3854303815903d20a1407f846f145e4b1c4ad897083d307a407f85c502b20bfc0f641e981fe05642378cb5012a07a40a888a705d607f60ca8bb283d30a748f740ff83d203fc1b481fc81ff07a40fe825f02b20254115851f01fd129e30584a681ff182c75b80ff1f2d147e3058eb71ab903fe2f8910f01fd129e9628f9681ff182c2718cb101fd0f661808ac70ae21da43b981b10d961b7c83b8317050e04e490d87ac84bf11dc12f437188ee2a72115c22b06d3) (q (ReplayFast.packedGroup 6 0x447ae802b007640047ff8343006a39e40868d39022200dc8018221073e37ec04e83cf0dc637047fe403f80223d74015819d1ffe00fc801841d093a401201fc0111eba0444015c1191db63ffc01d9001006a39e469c803700da00fc0159252807f01b401f8d391db600ec8008fff07aa0e8480380111eba2fe45fd83cf079a18640438dfb01663d347948ffb02d649243da406d9db63ffc0088f5d085200ba01fc0351cf23b6c060803b20023ffc1ea80111eba3ff43cf80a1005f0e3c802402b8dd61bbc89e864501321512008c07f0022032401d9001006a39e4036802b1bf602d4381864b0c8e122c904879b21da015c0b88eda805701fc00880850192064c01d9001006a39e40178fff020e0804015920901721e7a017c02f018500ae00880351cf202147fe803f0192064c01d9001020e08049118641005501b6061803b200202147fe833d006a39e406483d701fe37ec0178fff252e0392015c06d24a600ac69c402f80762fe45fd802e81ff0cf43819051076900be89b8353005e0f4430c817316510396008803b200203241eb819300f2017408392a0818700ec80080851ffa0cf406480351cf23ca422a8b1b0cee1abc0e240b9822a05f4148409b8a76113a03fd003094a0322008c07f002234e414b802b82fa0322008c0851ffa00441d380b8802302140338263006a3ff406481b100223ffc89b802b0162030c0964011806a39e401f809b00da18f401d900107ae0ddc32980111db603fc7f88589167a02e2061c03b2002068c92e814480ff026c01a8e79010a3ff401f803b2002039476d807f1a72030c7ff879f06d1030e1319137005619447fd407f81ca3b6c13180851ffa00d473c807f01863ca403e81a30ec63ffc006839702ad01fe0728edb01fe3fc403f8feb04da1624804407f81ca3b6c07f8ff104c602147fe80c9006a39e403f8ffb03521d8c7ff810502fe055e08a9002820b00d473c815302ba48ac6fd40ff84ca09a47fd8feb201201fc1bc40e5806a39e487680e51a7208d40bc40e5a27a190c04d80851ffa4b8405cd007010f162c2c28104810b06c401a8085235604b2042d1ab010a3ca4043845100bd021e064929b1ffe12448d580851e5203fc01d9001068603948d58d39010e401c05c805701920f5c0c9807904024a849118c15071a0eec2b7818881ff068c03e8156810f0e840ac40859a7202e401a8e79006e015c07f803b200203241eb819300f22fec22a8b1b0ce6144c326862d0d06098c0dd831505163fc42c5829f010e08ec0428dfa82e3045469c415784c602c207fc0351cf205740f740c98192400c01d9001006a39e407f8ffd007e0ff419e81191a720e9495c8156823347ec7c940ff8232032480180e5073e0562072c0351cf20f3c6fd815d05c103260729005007640040648fff07aa017403c80351cf205c47fe879f073203fc803858b0b0a3fc480480bd04d24a8491c870302f32e2c6fd4171a00a039401d900101923ffc1a183d5086a00d473c83cd079e37ec381864b0c8e198490486e1076e05c408a8edb050a43b421383610ac61db20b8c03b17f22fec69c83a1200e162c2c286192136152402984eb049605e2072d005006a39e407281711a7200dc05c806d0c7e48e41e7822a82e346ac072c0e5020f02d405c8cd51bf5039601d900101923ffc1ea83431ffa039431f80351cf200fc02e807900da34e407f92a104c6041c03d8338820f00d473c8ffd007e00ec80080c91ffe0f541a180e50c7e01b469c81151db637ec1e9815d050a121c3d1836081cb305401d900104460ed2064c0350191033e28b8496819344dc1c9849708fe276c820844e80772bdc1e48dfb019e3d7401a8e7902ba0f147fe803f0076039469c879f0191038e2ab8628819f033c1e2803b024e038c57b879e81c700d401d83c51cf2038c794815b024e34e47fe803f0191038e039803b006a39e40888edb0182118480281990f0e098c57b8fff20e610a460880b302e1028619684290cd61bbc083403b819e00ec7ae8385200a028402a8f28814300ec7ae8385200a00d473c815d2006069c0d582250cc20a0a01dc37115ee07a47ff9003021a3b6c1cb8fff067600d473c83fd00ba00ec03980c10842107c6df824f01421514071869b0cca19ac15286e30e320d94291844a883f0ff401d90710dcd0e162529002828b00d473c819d034605147ae4371a00634e401a8e79006e2fe45fd83c9078e0f146fd8ffd074a03240a9815d02b63d7479487b524923fea1b4c4ed00d90b86170811886c3016401a8e79007614741318339950a3fea170c0351cf200ec0644285806a39e40ae803b1db6030411a82850cc203843818647086e1b847798c2f052f39847ff4285806a39e43258702846b00d473c80f9a1da4aa433240e587660f141e482351ffa37ec325923900e602d490480e51e522bdc14240e5806a39e421a80c30c621e5c07c80e4850b01541424291a1da3b6a142cfff00ba00d473c900520e6064c0be92a10a8a098c76d81a31f210a0e01a8e7902aa030c8018b3903d108d601a8e79079208ae3818dfa844b3e441128ff104ea3fea112c0351cf2030c0c78671028611447c8822520123fec13d822b1d4a3ffa115c18f00ea01741ee854a844b0a0c7fd41e9878a3ff20d3c1b1006a10d4098417f8cbe3d9c59c417d883a) (ReplayFast.packedGroup 6 0x11e466841bb9776308c4964159933609940fd837f087a0e4c8114133865e185c29081f1165e2bcc104820b0aba00b405784db240a041c68b8eee81eb17fc2d3918b033e180c29e81e70c0614f40ac8265026604c407a85211e46462c0dd82a103f60ffc6d283a51f7d06ee13281bb142505662ff85ab0266112c301853d026203d429085a71e46462c0cf81e70796056449f894303770dfc21e83931fb105660ac8bdd1ce1067e17e88a721ca32d40cf8ebd0625056615081fb037636941c988a2826717fc2d3918b0c0646ac29e80270266026c348840f068e09947918391170a05641908d30868f04c425a835b01ea180c2908ae086530bfc80f41318c0614f42ff85ab068e112c09880f51e46180c8c584470476079c29085a90b560f2c5568a210922340c7e38567092e0ca4560444b88de10440094447826203d4791918b088e28542fb9256888f04c407a8fa90f1648fc791897b230632642cf43478c063c8c1a3853d03ce111c4bd8967087a3f12223c131068e180c29e81e71e46148407a835b1d0e09947e2843d155910ce1cf8fc0868f17fc2d38f230b8a0d1c21984471932448c24b859f0d220aac7e3444788660d1c8d5918b1a0204ca219c53d0c050d1e2ff85a7202904c61a38f230262271c2ff85a70b56473424189df196a16fc49b85691ec2233423c8ee8868f3c8c4e841319e46274441180f5868e17fc791813101ea271c40584330c0614842d3853d1376277c1af809b119a11ec8a4870b0e72467c49b82fd21ca229c5c28ebd096103d621980f508773fe491f4433868e036c791843b08662a3221dcf23068e274406e809b122504c62ff80db02610d1e07a8f23231602cc40782671f790cbe4078347065d0ffe791918b037707ec00882671f89026e8c582ff0386407c04d864e81eb036c7918603231614f407a8997133a264c4cd8433132a10ec1f1843906be11ec1ff81bb0e1503d606d85ff0b562df407a44338bfe04c62d58b7c81eb17fc2e585a71e46462c2238a07141a27e41bf8f6111ae04c407a8491087a10cc38b8791247d111e301853d0bfe172c2d38f23231603742e18f6111be236420f88d507c612d40dd82a30e9d10ee2ff85a723163d8445f413181b63c8c8c5843b132a265c4ce813108f606c4248843709561cac38a888b132510ee8c585ff01b6180c29085a91e46037450681310382004c29e8a0b0cf610ec7338a0e88770e344538940883f266c06e88dc883b0f1463a41698bca1362077c19502d102e62418f4900120db40778809017109b6224826c826b036c92b403d807a04d2184d09b0bf20c22201cb4b02aa495a1ddc4db01b230321d3cabb16b1009e0168027099234021c7c2a1166637ba1c6c4b518450e1645a8c9483db07b4782437985d619221b8cb5907290da623d836781ba0d9692b8ae108061aea0afc15f1d8505c62b3817086c311c42478f3286a70f040678c38869312fc17341ab9be241d20c2cc970355037e243818501be03445bd42bd8b7e0af216dc5a305b508962be8224807f176401f408f8602023a048c4870121020e5978082857f0d3415f433f9f1e2f9a14bc5a9052d0cf62298e8a838b1bb40e2433b8dda327a19cc5cd144d0cb601387ce85c3176473442bd8aca0af216dc5b11b610a96095900a852f168467e4291a0761e2c26b9138850b10d48c6428386b63bc2136c43f001909ae4808a3503df06e466c41b584ca06d4290853d0046281446a8ac719de1da43b389f923261c7488284fd09ce13ac15b925703de166406d89fd0f6e00220dac265036a09ac074800d0922280494983930506280c123826d0fe10a0e2b7834884db15b41a4426b93d6281401182f10b9a002c46a8bcd199e2804133852b00222d9c10791fb1ae106d640b81b5140a008c46a8cef067d06d61778ed30bfa00344fc80130b5210dc61981b5229909964dc917320d505160a28bcc84b3113416a424f9d464572036c2fd236a3524001806d22ba1a2414e82fd07a23e8211ac0130ebd08ce88d857d098a1452115c5c522450896262853b1df508862938389176a3102100c3ed18fe1d5c5a0816f24dd07be4048eb518fd005655d801483d3001456341c58906368a0ddc35f1d2d06ae7c48f83073634720d3c54d09b5068e8fd8a7e833b15bc620878f187d06268a384ee82ff159c3f3417d8ade136a0bdca0d20ce271a0bcc67d134105c611386a682b34224842839f1ac9055e09e8258828f3afc6b2414586ce491a08cd1750f9504362ea9042820f36843c78504820b11ec3d440ff84663b7c3ec40e585b62142064c4371639030e2318b0681770fb40a39057183605ea05cc0971dc102ce0fd80108143245c1bf8900813b3dac5a1409ba2560064021859d0261023e047825c813335cc107905a810f474c6b94085a5263e7a03fcbc305462ffc31283870ade15dc35b818f052609aa036c003176d00d625d856f006900fe1468ec680772e0c22340358ace089c1548550805700ac3e6402f8232428c3eb402ba1be4232008c0111eba00ac01d802e805700ac89b8353072600fc7fe81191a7200d41d383a5200e400c045809a807700ac89b801d006a39e408c8d3900223d745fc8bfb007647fc5d580bb1bf63fc41e887810c46025a01dc03b20020f5c01f8ffd067a18f4370848f076900fe94d802b807e))) (q (ReplayFast.packedGroup 6 0x32143b443778b8e3aba166d19b166210946c242499d22162c1bb8249073e1432124c06706ee361c033802d1d120b343e04007800e09221aec00723c90d5600386a0868f001c32c432f800e442216bc00718210b3e003865a8573001c3164291800e4a82122c0070df1090e003862a847b001c3bb40ad815a081a11bc0dd1b320ae2118c443147908b615485bf0bb20f8c248923f086e0a4477442258712254a0efc5c50a7a17f447d88150b5616a4581914d173211fc0ebc3c5259905e6226809a82eb15a45c14045971601120b9cd491a3640bc14c858c82db07ec296820d1771058e11e8fae82c347ec7e4413ba0ce05e492b40e381662862051d0b109f6428204fc5e30c01027696685b50ac1025e7e78ff7041101e62938c3080ef360c7a840759e0a28d201ac3c517ea1f02003c035000e17340f480070bda355c29080d9199e1eea039cf2b179900d604b8768800f00d4003807500e62c643d5407580ea01dc0b08679249a0be2003c007013d01ce03a807705f1017e21b8c32806b00d403a8077166a204201ac00700be00d4176807500f201cc6298e2301463cf202fc03506163e0403a807900e63d0c0518e2a806b00d4244805f013e0274071409f80ea01dc09d409d94b6025e03a80770d960be201ac077006a025c04e80731c2205d4615809e82772cd43f640e380ea01dc8a885d70fa1025e02f809709221f4204bc035012e1eec248807500ee0be4367874b00f201dc1ab88770ace15542a984b30ada145204bc09700ea01dc2ea9116812f00d404e84f517ea025c58f80a2812f01cc03b8ddb0a0237dc9258e0a806b027402f85c500e6474434e80e31952025c01a8463204217845fa87bb02c638c409d8dfc82c7017c01a848123a2027e0b98b84812f027c02f80e30d3a01cc1e482250f762fd404b409f813a027c1e48ca900be038c34e8231044a0d5402f82250f7601cc6f4813b8a0238a204fc09d00e6017c04f80e3079204ec6f384a51c9208943dd8bf5045a393c2fc8e268277017c8e8816d02d62e1204fc0e30d3a0f24704409d80be027c071805f013e1a7403a8073013a08dc01881df15b61eec5fa8163027614041e48dc682c746ec03a8f46827746ec03a8f40813b01d4039809d0792375a04ec09f00be1a7404e858d00ea01cc09d83c91b86058c2528dd482c701d403985f91b9504ee09d805f0b8a01d403982250f021eec5fa8dc71bb214046e8409f8792027a051c5c502e6211a02fc09500be0b5c039807900ee383c4cf8e2a80bf025402f807300ee2c9c115405f82c62f5c04a80a30bc617841858bf5048a017c0eb40a397ae17141218c21048a39b405180350c0a1562122c09500ea01cc6e6424397ae2d1c1808f4a83af01cc7168e291b7610a4247886a82c72f5c24b40979c0a39342808e38806b2d1c65791a0800f00d40038811111e01d403c845d0e461b4c3424007800e200404d844d10b2210443588a50da21a12003c09b089a0bbc04b87230da61a1404b871f0e2a1c243fe87f30ff20fac2458c93000e201429c87ba812f01d403c8b9d21ee215201ac163006a025c12381d6845b01cc27c84fb1c7a155c6ed41d7987216ac16740979932171440a853b0f7631841e081d70b0a47d404b85b5003240fa0ebc07900e601dc707869d0b0a16cc7014035845a181c0eb8035048611bc23c8cb50931090e03c807704861e9c26d424380ea01dc888403583ae326429e8c7b00ea01dc19d80e900261eec88884db0f9200d43f441d79932182c04d843503ae159c26d86850d9630cc43b41d78c16026c21a87c90d0a1b2c61987d082c7181c0b187c5090220440eb88a90d0a1b3c3a58c8912b6226a0ebc1d71136204403980770d0a1b3c3518243067e1f920ebc16310ae1f120b1c81108f201d403985c3048a1f94197860d0f4a1a04356886502c6075c6bc432f8fca11e40a985670ad222a444d83c1167e21f488d884f06b60db43dd8a6310c90916122819b10c9091603a807317de19e4926868483af01cc03b824306da226a06bc7730dbe1d9c882923f16c102ee05d81bf03d21da439a8005068e15a406b83ed03ae080460e835c83af06fc0f487690e6a075c1dd40d7817606fc0eb80d703d21da42b485d081af02ec0df80050b9a15a45e28245017606fc0eb834705fe120c0f487690e8e172480d84711cfa035c4ec4245817631641a340bb868e0cbc1ff8217000a075c0f487690ece1d1c882840f0fde11c44d480bb07da136c12280d71359103e813821687ff344c2e685ed0ece44142b483ff17890cbe2e6832f0ad2059c00281d703d22f143b3910511820ffe5a884a1232d0f2e1ad8200868f004c2b485e9068e1e6472a4347802615a40eb8ead1b2a3952197c15302ce00148294321a56a0982110ce1d03d506ee02d88f311a2175403f419f896a149c61140478832011c7d1409b85de026a0acc48321a2104a026c375009a0982099c35f06cd01161308045139104c672e912a81eb0cbc059409b8262180c07a853d0136273c25a918b132e07ec00685210bfe16a42d38f23033e079c4989035044215a472387330e7a136c39f86ad1ede15b42ae821f15e609047cd8287072e426c8d58f948137180c29e80f5026214842ff85a90b4e16ac791918b0136067c0f3813302b212d40dd843d1f3607ec49488bf0ad2) (q (ReplayFast.packedGroup 6 0x1d0c76681b9124e245c05084bb0bb6141a0ddcb1323261b6418c85370a7a1f34040806d047606e40dd413b810214f4036807b0a6e099c178801103a6002c3e6813b012607ec76689f683a70204036807b09d614dc2908b3f03a608dc124827b133a27646cb88cc84f714dc193424993ea26b451885d30892395a11bc1d300f601b429b82670a7a0bc400885210b9e17b43b49193046e2c4c1ac423780da01ec0e9853d010214842e785ed0ed21dcc36f853704ce0bc400881fb23262c4c71988be83a7020403d84eb167e01b429b82670a7a0bc400887cd157a024c11b82a303a508de03d8853085d074e05988e303a608dc508409383f6268203dc093193a01ec27e853d0a6e162c8d5825b04be1ee47e78a74812701ec040853d00da097c049883709e231a42da84c10c2e3b842c5825b047202bc8978d1710de052426780190fc5024e2c584e500f60ac429e84fd0f72097c29b827314e901ee29b83cf09e224e427e83cf07a20f24049807b09e230642da8b8b0a7a097c3dc80cf08ca09ec69782491fb109ee3dc89d31fc5097e27e844e849b10f43b041f3946a24040f7800c82771f340fd89f70372238a036c06d0b0a04ec14e82fd0b8e000c1728b6b18760ba412f413b86e604ec8da827d053a0bf47c785c705be093432b8619079a02c4728868922bd04ee0018585091647ec1b981e308c6130c29b8fcf110214f4290843b053a0bf47c785c709a21864237827b114e2fcc094811b078e387c61d8453036204ec24781f3093311242218a96827712b4394872b0e4e464c3b5910522021f346d0813b09b509ee2e382fd0c32161413d83c7187509ee1b9827b23d2122e23182fd0b8e0c9427885af16d5118e27583cf064911865c5832488bb09f42c1437385fa0a7412e85c706e5114e0da81f30f32419c95986b30f9a1afc81641b5836a264a21dc2fd0f5d0dce0018b6a8673136c49b85670bd21f9c23c802311990c9e09a83238bee2c4a0e2c43b026b274409a8a8d038a110c00641c586462ab41938081122604d454680dd0506291c0e2847f154e06e444941c586462ab41938081122604d454680dd08f60a0c52392571a6a1aec553867f0e1a1cb420083e10ff504d609a86bd0ee60c8c556832710ea4b041b991cd086a071429085f1089a1f320e2c32306762ab209ac32706462ab409a81c486470ce422987cd03d20c8c3b44453864e114c4e88283148e0ce422e891306020bb454685e30b8a1344908800d0b3e125c1af8fc718ae425c76e8b7688a73aa419c41ff8d1607fa19cca15042e1f341418a4713a216fc1938ff90672460c7b18ab10b3e18d42b2847f015221244894339a0aa3d8c553432792f60a0c5238f050db20c8e8c98b1313a10a0e1418521064e0bbc2fe85a9013605e40098a8d08a62ab419c89d1086a34a48a6835b1de2244c7a7832288a70a0c299800c85070a0c0bc832685070c9c229833913a2026c21a8a8d002611844bd8175155a12fc7a7853d229a0a0c489446185fa2a34229833913a20c9c04d84350b8a20947a78aa7046e244a229c9d11562114c19184610cf62ab2230c32702f21182191cab1067227442e1832312f5118617e800322ba2a344e88327013610d42438c9912263b0c55344538672274463e8aad08f211c44898857154d01c6038821a86730a8c4e843278f9a0c9c50a833913a2419c35e8773093645b2193c32708c22ab43e684530b3e0c32229c19b12f6114c4e8432793a21f345468461064e2ab2230c7cd18ba274222eccdf1519114e2f4802308a60db474e845d2566285222ec45309060db448985c303d21da48c98e75194a2ac425f8b3f0dca2a9a229ca8d064f1f1c677891286370c6c45286bb20cd0c6e009817b232630ca118c28706360c9c08389ad148e08c44fa885f11dd0c9e143831b064e114c5a687da88a710f450a4327850e114c19388de88a72d3419388cc881f13dc3ee42139c5e37f41098cac86ef43342528f7e820f114c0838a4106ee28f42ea80131df23c7a083c107081e28ea229c491146d041e083882713d9041e1bb8a3d020e14b45144107881e28ec29e82bb06ee28f494981fb146e12440839037048e28fa207c9a506ee28f420789ed0897419c35986bf088f17748b34425981a1cdc2b285bf0469103e2078a3f0aca16fc0098377147a44ec03c440f8b7e004c1bb8a3d081e2e4c4a8440f8c0a103c52085c52246239c4d28377147a004c58982a30d661aec35e871b0e5a28dc514843d244e166c51c83e11cc9103e0f4876923262c4c4d2437786ee28fc1198377147e446c4d28a4118ba353451d4377934a15041bb853114810dde4d2801315f610d45899193186628da0d5c1ab13ea3c144a441ab8026177c0d589ad06ee20ea0d5cf05126e06ac4b943efa3261c1c83a817a874f0a84032437783f60a845188a47198a28f21acced113210c6e50088fd1376299418d8a3085a30b441ac89bb0d56259a1accd8f127e48344c942d19406363c541429f853e1632165cb951f6507de80e88d31a8d06261f78358820b22ec0828974814f09e434f8537014e17a422787b9000a0ba485640a78bd2113c3dc80050a6e42b42f4844f0f72004c25e85e503d21dc4396800509de06240fb83a7191e02040f08ec506ee0b448fd82cb025e39140d880a707e63bbc25543ff83d2) (ReplayFast.packedGroup 6 0x1c04d8cb505fa0a740c180451f9e0c2204ec00d014202740068075000e09940e982cd001a181403a81bb231e07bc46a41bb845601d2050c075000e0994293823f062a01d405082ed0bf20c2c7e940a19f8e461c7de409d892201d42ea860503a6171430f87930dbe448c050401f80ea001c1558b59003e01d4003826503a601e427a86170602095c125800d072a027425a85d50c4a0a8c5898ee5178604e435b86b306b615b40d891051b0606ec56e861f07c2013c2118417032e23d204ec8c31dd626dc1e0809c803f01d40038265096a175430281d30b8a448c03a80071006171400f88c31a32209447a88f924e20a8c1f2903a803f01d42e28d19104a077c4db86a5003d077e3a88b5d1365074e03a800700f209940cf892d00f209940e9819f018e077c49f41e180ea0bb424b89d31f8d077e00680750bc60a143b040c78baa36140fd82a121b62cc45a682cd179e15e42bb80c706a9074e0d5826503a624b403c819e83a7074c03a817900ea001c03a809b00f209940f38527071a257c5ee81df0bf22f6c73880dd1ec222c20efc07505de3f220e9c079129e06ac0cf82648357001c03a407980f206ac496846f00ea1714003826503a615bc26d883f1775074e293860b19fd06de25a82a90baa07ec293902d039a1b043628baf0e86108c283407980ea001c13282a30c1631cc03c41ab835601d4003826503da01d4003826507121ccc3a28075000e099423785c5134639f426d8c7905fe2eea0d5c075000e03f4132418b800e099203ac07517620032075c48700530c0404a883f035600a48898321031603ac34741ab85322c520d1c7b91a4501d60d1807514f626fc0d58b5d120106ae0db81ab010225aa0dbc1ab12d601d413281b71b5624044df848703a506de4df85c314f6003460982c91f7506ae4df807514f606ac011847112022c4c09e86b311563c6c59a88a1150d06ae4df807514f609942b484710f41068e03a8a7b140a06dc011884d120101d64df81a312d6077c132856903562c4c8c986d90f42004c62c807483bf008c0d5c901035611e40d1896b16261e843598567220a2a1c7bc8da9001906ae48081a312d6099468f8a6907da11f423c84e08347003423f81ab036e068c4df830103a71ad451a81b5853a19ba0d1c901035626fc15181a3150e09942b2826b0dfa066c53441ab804601b40f941a3867e28d423f800d04d626fc0b9c3010d69058e6a084da827704ac0b040ef82c637b2074c0d909b60ce45958928809b36f402640d789b6159c45640a38c0e171c181916881071cc46d34007904e028c29e8083048e001c074849d015e457c14f40a385de020c0ef84968107035c04d80ef022231ec29e80d11da6001c17785fd0b522c0c5cc914d0b4e2aec7b0869101060a6c3a681df01d20e5494984350022018478880a3050623f4466831b11bd03be06b853d1da6001c17785fd0b522c0c5cc914d0b4e3d8434890f90106068c14d8bed0259035e29e8d370106001c29e80e901de144406b844d086a0e4c7b590a703464a4c14390110276274c0d5914d0b6a05cc91641aba09e05ce09c82d08277004c6bf8d8106b6103c09a83ef0d821b640d540ef8106001c25f853d04ed035e04180071ed614f471b8b99020603a41c99293214e1444048c5a5026a103c78140838a7a163469b808301220bbc2fe85a9229a46ac3ff40918a7a34dc2c6808301ae0f1404840d78616035c2794091800e14f469b830b027603bc8ae8303012244ac29e8d37061616340418214827714f41e684f30a7a163469b830b0106035e8fd8214800f171c0e980070b5e448a003c00703a612fc09d807b181605cc2d7858d05be13a4825824e800f01ec0e985a90bf617f469b84bf00da06d426084bd072a04ac6a482d30b120c2c00387e115ea0c2c20780d6800f01ec69b806d03a616a425f85fb0bfa04a40da85890616096409181170276302c26084bd072a04ac21a8d4905a6134411d84e90462094c3f88ddf13a60f5c296800703ed04ee0e985af0b8e45a40e9807b1a9212f416985a90bfa17ec25f85b70b6a185c09d8fef08ca0f14095801509e64614128832d0429074e03d84ef03c209442c6914d00da209c04191ab03a5078603d914d079a000c5c241d3861608520ddc5db1f4900ae0da807b1a9201b400582f100561f0c10480831d1239441e2908b207a423c843854d1ad900ae03682f1001601ec2e3830b005612f403d806d05e20ac41df402b8616312401585e7056a0c2c1ca802a836b04ec2e38825092d04ee03d8617027613bc27985b502bb0f14067413b80f609442c6813b097a458209dc07b0c2e45341e280cf00f64b440f18d4907e6125a003c1fb03f206d43748e0d0276084c7538f7f016a001a09dcec906c6394c6dc837f02ba236206bc4910269028671988c280f7028406b807b0afe1faa06bc0a10006171c2c282e5187501ee03d80a109ce2c3c81c40a1814214f403d813b03d202043b8872d09d607840f1826d01ae11fc64382cb1a8647ec009844f180e17348ca918509123c7a06bc0a10a6e01b409d81e90ed2464c0408b1303d21d9c88284db1dde41bc6d080d719cd028629b853d0f9a020403680a102fb23444d8817d19c9028629b853d0f9a01b429080a1146a29745858a4a814314f404085370f9a14840dd8b130d72))))) (q (q (q (ReplayFast.packedGroup 6 0x6ac4e1416581fa00d40068449008a00140b28e931dde381a0b2c0fd050200d20a5c0fd006a17340228005161103f602282eb02f200340d38179001a011417580fd09a2125c820814b15122dfc549815586fe3f1c1b890a0829701140bc800d01fa004c83e852105d60d7c1b3818281fb062c07a921d01ba052a059d07f1e2100d601a804513ba247c14e8e9505fa0ba487281b101662a5c24b8aab18ae2d12059c0dd02c900d605987cd130a26f474a80351f322afa01ac891008a03f455c80b30f9a277458986b924fa00342968035050e08640f881a11ee500d61838963097e0ba4006833505622bbc19e8c3b0d3a320c01a40fd81661f344c280fd13b902ce4c289dd1d2a02cc4198ab88167046455f85670f41011605981bb008a05540d1891f143e2ae454b82a1001a12641af8ef08347055405981bb02ce24646778a9082ab02cc0dd815502ce286c959852101b2333c55b4155816606ec0228a1f1572055417e8ab9137a3a540d18d19157d068e83391590aca1d7a0aac045130a287c74a8eac816706ec02289bd0346247c50f82a100da261474a81df0d3e1f342ec8f8b157e30a468c8abd01660c741958625071e05547af41df808a3a540368985143e247c54b85d9001a126406e8a1f054237bc37e8ef10d721aec2b3835b24fa1d0c3868abf1ca2100434487cd157a1654290821b0736141a0d1c5cd037601b400681a301b24acc06c8d59128a287422488428347011425f8281001a112461287690e0e068c29092b311b62e9450441a3801a112434481a306b6236c6008a08837701144ee816713ae01b449989990376270c2e981d31622159c26d848d0c71074e29a800c83771a7c31c41ab914a0032022c00d02f20bbc02281a7939a270c00980072082275c5d689d8808b001c022818b154a286c7968918831705e40038a90808b05e400982ef001a062c5049041152614941c6896f05fa01120c5c17900260bbc006809b086a0d7c4038183921e298c820891a82ff001c50d415f800e275a0a5c007123103d60038aa4814330b4283409f8a8205fa04ec2bb02ce027452288ed135621ec083843f16b60d143b487670ee21c74396838520b2293204ec2bb0016027429085e904060aec667409d813a0aec00585d30bda221473187670ee61afc36f831704d20f7c2a08319032602f42bd805b8daa1c94167834700b60b0204ec2bb013a059c2e9800b0bda398c3b38773220a1b7c719848f20aa246204ec529001901de04e8077086a028203bc07723f601dc5ec812b17d102768fd8077a57601dc1a08b0480ef027403b86130b462bdc067409d813a00341a0814a813b01dc30985a302b901de30985c70b8a17242d1809d001a027c1a080f502960d6c1e283cf08ca1ee463b8c8116760f6c1d0834300ee32dc55580bb03d2189c3b486470e6a1b8442d83b6829740c41d2839f18d903d61a0809f001a184c2e385c90b464a6c89b835108ca4aec6378cb706be2dfa050d2bb17d1027e2e285c906821ee4645409d8b8a17241a087b9160901e620f8a0a80ef171c2e2814a80c304840938b8b00c101d6226809e801b003403b8ea900e9007e247860d2232418c1b086d30766164c2b682f50cce069a006c00d00ee344403a400d8356099403c80770026007c5328a77013a259c2b4800c813b007c4dd815f11fa206c0da8a3080f301d403b82ed00ea001c03c400d8192003203cc01f00f2027405089bb14ca28c406e81b919ba0032050d04100e9027603c826500ea410403a801f1376299468f8c9912cd01e61328013003e01d403c9041137501e603b80750bc6007c2e290410bfa23f42908e1b02ea0c044b3407780ea01dc62f807700f202740d5826511ca11e400685bf00ea2bec1198435146615943bd409d813a06ac132409d80ee01e404e81071346170c4f5807501ea28b405086fa81eb21a403a40a18aca08cc519409d80ea062c03c847713d608b4006407f83fa3e0203cc07900ea001c13285bf00ee2bec21a800d089a004c3bd407980ee01d403c8007046609942b28a0280f301dc03c8075000e08cc4b2407980ee01e40d5807504ca15941198a6709b6206c66b88fe80f317bc03a4077803e2804006923f0f16464c83389ba807316fc2b48e18803f01e42ea801f0ade06ac132880300ed007e00f803903a601fc3c580751932369c53c407f9f62136a01cc5d5003e01e403a800704ca200c01c8bc309b601de2b291a6807301d40038265003e074c11d84f50ade15dc758884b09b6149c2ea82a31dca0e1c312807f17fe1adc149818f00e2378401c912c808b13d407a401f80ea074c302801f000e0bf414e8cb5008a027415584f50b8a01dc05089b71626448c24186b30d4a08a435f902d13fa0bac31b80111d1a083c66340a180ea32640e9407780ea007c04d843503a6181465a829d05fa171403b91230906230c4d9813d07ca2c84177919880ef01d400381d3003e181465a82650b7e1714891848300ee23d4164800c80ef12d42ea83e500ed007e04e801f105e01d40038265096a175430281d30b8a448c1558b5913462c4c35c86b30e721afc6c18daf205a0f841ad89eb207e178c51689af07ca022c514409d80ea001c13284f503a6181404e8183014212d42ea8b130d661afc6c1902d07c227ac0f0847f06a5060e4d180a180ea) (ReplayFast.packedGroup 6 0x1260bf85e9011600ac06c80490046003422485bd0b9a17ac3b4876f0e8602cc26d8339020a39d490080e8820b008c62088be8167112406c85cd0bd61dbc3a180b3020a05ec5d2815a8167112406c85cd0bd61da48c980130b7a419c92b80b30fa603742b388e082f722e462088ae82b71dbc3a18769232603642de817b016633342dd40b3941e235c73a8940811705fc2f4808b00da01ec24682f1061602cc846408b82fe022c2f48023167e04ca045c17f1e5605fc34483c522e101260bf8049030e14dc0c184bf18a246b41ca84eb0b9a14842f48023001a2cfc8fd800f0bce062c737808b086a0f842f5876923261c740ce92ad17220ecc0ad8f1115a1056e007847508b2117c777813924ae342c0ad8129195506762c29246831701dc5cc91ad097e214c3028883135e4a9c2048be1248d01260bf8183030e14dc2f4802306da00240248b911b3613f42f38e24830f01dc0bf836b0bd2060c0118aeb21f22e641a481870b6a16bc2d489af0011061e173817e830705fc2f4802b00f60d220bfc21702ab05540bf8e8f1a4505fe5d889ce82ab00340aa899a82bf01dc40a415594260a8c8e44133801a037e2248d51001d02ee03b813281670034296800d0a6a1f3201ad187034a119a007c00f000e037c0598a4d0166037c01a8155020d00d605d80b301be27c40078035089a3fd44d48afb07c23614527415581be02cc5218ceb0019037e0078007013600d417f80bb03860bbc87281e701be3d840908574817700d400780bb02873d84098c13106f102ee0598143149e003400782ed0176290c24b849102a9050e688800e8167050c059815f001d05c60c3898f04b9050e059814309b605fc0b8893282ff02cc00780350602121c5c28095092e273477784cb18ce0a1c8f7414380ee02cc00780350c0a08cc4ec81ed224624ca065c527033902ce00780cb028605fc0c18d030ad215944c182330165060e0a182c701e905fe007814305760c5401a848710920c2c0b3c1311239050e065800f02863aa469b8521002605d424b82ed09a2059c0f382951f8d059e03b8035001e121c06581431d5234dc29080130cf620fc0c14143806a206c91d89448197003c0038cb72336032c0bf800e81eb0a8435b40cb80ee48ec05d800f12fe00d465b849705da315c89140bb800e003e00780350196008c5d88aa4801f032c10b80cb0176032c0f4876923262c4c00780f5006a02044eb400f801e032c0f487690e6a001460640f5819607a43b39105052a465a007c0cb03d21dcc36f8767220a1dbc3a187690d96001415d85cd01ea00d40a98167034625543ea8571062e41bc8cb819304d202f41ef818b05222f8c8f9800f0396050c17b41a3819602ee0f48035004602ec3b491931626275a0c1c03506021ad426d41678306059a0c5c2f505f2165c15782ad028619d43398725047a0ae42bd805d0a0d060e13c80ca82cf032c00280f5006a0f644d440f580ee00d417f90d7019603d40df81e90ed21cd40028c0d18ba136a07ac0f5004600d207ac9d701ea01dc01a813385fe435a07ac531019700d406580231571032e01a80cb14a604cc07a40cb80ee032c50f82a9006a121c17f8c79223e2afc2b284b702ca261444c86cd0e6e00344ee8e3b10322a5a0b2c077090e0bfc30c814b812a0c9414e91ef23f62472065c077006a121c06582ff0c3204cc4c28095053a47bc92f413380ee00d424380cb05fe31e455f920d13b9032e5298035019603d64c2881b13b9032e4ee923b14a502ce0638980813b07ec065404586be003201ac045013a266401a88c9119e273204ec09d000e01144eb8e931d5234444e189d9139a2eb40064045806a02740038045123202cc50d8cb7189902ce00381b91d522a4407a80dd19b9011601a809d008a3aa46888d370026148400680b3026607bc482413386be0d9c531891a81672a24099890e808b170c01a8b130d661af488280b30c1a35648c180451e2102ce58991930db21acc35f9105006a159405982a1230630fc336914b06320c5c1ef819904de02f402d80c70af502ce01a8e3311b501162e180a8806b02740038035135223ac7418a4d0b86011452885650ebe1c24059810701ba1b7452140b3806a26a42e1809d000e2934741804514a2159430686bd1d52419c4f84045813a00d40038a4d135208cc52780b313e2011422690671b0a1ae41f0873917ca0d6c6d74045806a041c01a80b313e200d447589a901ba0112059c035013a26a40038a4d0466293c25a85d516261acc6c18ea905f5027601a80b31352294c0a582790139052e01a89a9001a11246128d230ed21d9c4f891930e220adc52180a71d9616648c88a4e81fb01ec19d40b3816623244ee81b901fa052c04e80050ae1052e2b882e1000a266207ec1b901b215c2059cb1323261b640598b1323261b64359910516ca0c642529196816738cc48f409d806a02740b38a1a808b22345214035808a03f401a830d0166052c07e8035008a07a43b489bd1e2212446af806d0aca2a92059c07702960bf402280fd006a07a43b4919302ca3bbc5b780b318f2120c5bf4165808a03f41868034829703f401a804502ca0ffc0a58e9282cb05940a584db0ace24ca0b2c16501fa00d40a589330176275a0b2c04501fa00d42e68005097e059458480fd006a01140f48771139a)) (q (ReplayFast.packedGroup 6 0x1b4007804903d21da48c9809f01b2002406d925701d2136c2b78338813f012413c800b01b201b40f487710026136c04f892f001a2294498400b801605540f4815f0ece44145e480d90016052c0aa81e90ee61b7c0af80d701fa000c03d8d490ed21c7471981070fde278400a800f00320acc1f98e4519ce41ba06bc4db0ace035c719892a82bf09e400541558f8e03620a5c00b07fe002c0f4876b0b7a004c3bf80a3001d02ce3b2800c814703640a5804907da47348fe836d172a17a4740825f16460cec2c580b30145052e024836d2582029c1c982cb077a062206cc0d90296057c0aa826d0a62036456a8eaa82ab052c002815502c62a6c002892301b22b1c3b986df1c66295c0cd813282c70554002814b07f2058a0aac14b02d60554007860701b205bc17e847f020905be23c8ac70ee61b7c3b8872d0ed21b2c8c985e9106a05bc71981e482df11e4002878918ca151c9208bfc82d703640a5815f800a2ef4465414b82fe052c0da80d902fe07a43b49193000a2c4c1ec89aa829716f40a5801302be002c0f4876902d61cba0afc15f001e055606c8b78829700140aa814b18b204ca0a5c00d0892052c0b5c27915a9052e00280d916a22ef44d5413f98fe003a08ec14b22f9043e1ca8af7223502de1808104800b317410b8005042e07a43b48735077500160f48767220a0014837919716f215b405b40f988ca003a062c13f001d02fe31d800e816f3edc00740898872003203ed1730c3d01ae0ad81ea80d32abc91f878b23262c4c4f1405785fe037a02ac0b7001a14cc1ad90490d2a015c8d5806900aa043c0444069832201f476b405589a20034299835b2356349c94d8fc1073e3f1402a83cf1bda01ac0348d69016e015c05f8ed701f23a1c73883b9081a24f41ea834b1f8502fe8d58d2725363f041cf8fc500d635a40858e710e06191c12283dd011316147e54055801a46ac693929b1f820e7c7e2806b00d235a405b853306fa0dec02a8ed7021639c4044807d8326063c7e38fbd1e4e01f406882d90926426a044c29124721c0c1e78dec80ab46ac94d8d691f820d6c0c884290856109c1488fc7182a48e408e80bf054e030406282bd1d0e39c479383b701121034348816f00aa388a08ec5bf065e0d7415084b917bd02de94d800d0a660d6c82487290de61a5402b91ab0aea13440dd81e1016e10d408e85850bf2044422683ab076239c47e58ed71a0201ac1ee80c1079a0414087816b085212ba0b5c2d71e9a063437a8f26821f09a41378218816f00348d58057253606ec0f0853306b6412437984d103ae07e4268800d0a66015c1ad90490de606ec8d5929b03c2075c0138695021e0bb42fa816b0b1646ac006929b0f7a026c2ba835b079a0f141e78105030e3da4319839f01e60a2c05b416b80ae06ec00691ab2536078408784d10a660d6c82486f303ae009c34a857504c60f340f183c5079e041405b839f0b163da205bc21d075a336c6968ca308420f5405b8f4d19ea05ac92d41e3a53600340f8827f04360e7c7e641d7813646ac2ba835b001a0eac1d88fc500ba01a4035810f05da17d40eb81e3015e44bc1e683c5079e2e14424816b0b1613fc7ef8df30d3a0c2c24e8b571e2a0f547d583b883c746ac2c58a75030f082c0c38205069a006c2f7837483af098c2c58f1514ea09a4105850b1fcd06ee0eb8f53001a46ac684929b1eae0e7c7ac805709a2162c29f8b0d0a1e15d4227840703763d520ebc05709a216142c5853f25360034299835b20921da40f186f30d2a46ac2ba81fd07560ec41008129089e426c203850f0a12075c7de42018a7e16142c584f5253646ac00687bd09fe3f9c284826904020f148fa8fdf0f860d0c8578794840344a45558fe283fb4a6c8d5800d03fa0e7c7e0811b086a1ee4648912915563f6a0fec4350436349c0f8811b0f720b6c5be41e19a123d4c7ab85f9073e3d6202bc00d0a663f240fe8fe500ae04a47ad4057801a14cc0fe8fe5235634cc03480571f924a6c7ee800d078a0f3c7f08df50686048c08b8e731db21c0c06080f90d62192c1d7824308560a8425c81e083fb46ac006853325364a2a0fcc4331a4d07ce84b909308aa3ce20f0c35f08720f8c117875881e707cc0fc81fd134e03cc522867b03c229220fec1e503fa34444f741fd934e07e40f98a4520ce1acc35e86bf03fa111c09a41fd8b7e07941198cf1149107e60f98a45001a14cc4d3860b08e2003c0f98a4505462d3c63e835b06be2924100810683ef003c30381aa83e7001c0f241ed84f201220f2c1e50ed2464c58989a683cb292c0f1c1e90091078662e8b1314961ae439c81e111d2121c30282331092089409a41e196261acc92681e11796003a0f0cb130d663174525847f046604d425a85d51b060f841a9408d86b63c9203bc0770119039603b80e4814b01dc05241df80ee26ba0eec07719f1076603b849e83af01dc94741d580ee2d7a0e5c077069d06fe03b9284837701dc8fb41ab80ee448a0d3c07724a9033603b80cc834701dc8a0418b80ee07620c3c077174d060e03b81dc82f701dc343415b80ee0752082c0770c3103a60f48767220a43a206fc07718f102e603b900c81670ba41838acc81170b5405c405388fe003a024c08b02fe17a40158023001a012467085371ca22e6402981e5039e037c23f8c4503ad) (q (ReplayFast.packedGroup 6 0x1b613f80e4805711dc1b7401580da15b400a8cb30056007c007806f037a010a00fc00308e2418c2c8801e805700ac037c0151966000c397878b247e0622036c0151966000c03680a710e201bc07580431e6901b600a8cb3000615040158871234d00ae11d804300da004a00fc01f0b0d005604080e90086000c02680fd02fe1e1467940038c163bdc03784a9002a01340998569000a00ac29b81e50baa000c03781090e4e441430d856d1ef203ba015c015009a04cc2b480050006042482380ee802b05fc08481b919b20622001c10902a606a405385670aca04cc0028003009a00ac03d80ef002a05f41fa82b31c8a0792084c0e90226042405341138ace159409980810009042630280e9021200142b481ab0265042601180e881df003c3058eeb03110246686845a80df12440c4406d812a04ca021c043036a004c1b68b3f014e0fb48fe80db0c161a7c08481e5076634143a4915924ae075a021c005002606d430581d7001a14cc67b8b4f0796029a020c1890546062406c87b91de100be8d5803500de21cc0178585225647ec00d8043008239bc8d58035002e01bc439802f0b0a162c8fd912b00360104006800700ce01b404880d51e2a026c0778113051a3f541af8a548227261c1af8fd481df041c146897281ab10f4006409181360dfc06a8fd90872041c146809081ab0dfc7da4091928205b4497406d806a005c0378873005e16148fd912b00360104003809b2256006c104800d00da04d40798443151625b434c8a0680db47ec43981351fb23f9c2808f9a8083082400685f9089a01b478e8134805f01bc020802f0276011e296800c805f01bc01a802f24da21cc8d585fb0c0616ac08f8415008e0034296809123f63f72048c603023e14b48fd809103f640cc1cb901c8123281c7398fd707fa3f92030c37f0019011e0378873001a47ec1bf852d1fb900be01a806f008200bc8d5804710e6005c00680611dc61632017c873025644ac7f4802e80df2bec095904080c3018486490c1072e42ea020c135001a21cc0238017006a46ac8fd8041025601bc299843d1fc901be0038150808301040b04047a356026c095800d23f64104439813b00833efc1cc8fc0802f005c02088fb0256026a020c017006a46ac89591fb1716006c00c801d008644dc0208589008e10c403740478616011a037c3a90616180c0928113001a018486490bb1d4e0ff486085190122313c006927900de3022030c39d074638d2023c00d027604ac72d90848083163409b825b17d611741e94017806a001c033853b0b1644ac8fd800d1716056400d8017008604dc12d82730caa2124020804700c201b6009824c80c30c2c09a8fd10886281c0b689c0808344ac00c801b0bf2113443991ab002201b40309279029202bc020406d861600345e381408083049c08a830b171646ac11c80411f2205241f380611e22422a020c1af0eae053a01ac5e31a6e14ec2c2858b225601048fd8b8b00363aa41768159026e096c13082730caa17fc4248435022a0a5c37f82551a0e367465480350ab601840078c6b1e220ecc44a40418086001c0f385e30a4214ec2c2858b10e60bb42ff8435022a049c02080af04c6127478a8fc11ce23b5c7a98fc707b60304214835480830bb42f185ff022a0a5c09384351d52004c00680410032006c0f382070dfe0b8c12a921f037e15740778171061e19bc815814901aa01840078c6b116622ec03688b682e3010c02081a507f601844b487a1115905964d68a5519ee29620a8ca21130e29541d389de828323740fd892081bf3ddc2fc8f848167061400640ab82b60882036c4730eb901360b2815905fa01b4026817101560c945ac80df078e050488d853f0165050617e815900da0a74055825d064204740098005014e36742b28bf3038205048da85210075037e06f81050c0e3b82055c2fd07920f4408286070156054400791a30ea9013608e82fd053a01b4026801d079e15ca0b8c11d089d05668fd8460823b0a7417e819b023a056400791a3168a02ac8f783c917161d520acc8a717e60bf408d812902b1025607e80a7000a32cc0f68095090a0c040b981890996336491f828703621e2c365817082e712140b941ed823a12dc2b2817f01e60a8c24885d7090a48fc81d878d07c238ea034c78b0c3d0016002806883d3001477a4093800a024a0bec00502f9038e00280e2839300140e441e5800a1f320f1c005194107860028aa083af00145b941d3800a26220ddc0051b5506d60028e9483530014409418f800a2a3a0c6c0051431062600289d4830f001445e417f800a26c20b7c005139505ae00289f682c700144bb415f800a25720aac0051299052e00288f2828b00144be4133800a24ea074c00511a10366002891681af001448640bf98b2003a053c00509b60c8c55a409f8a4a0032039c1a90625002e1f6800e800b001403980eb0015012624880f2800b01240f4876923262c4c002809f001601cc02488cb000a07a43b986df139e029c007833f1c6626aa053c1e90ed21c74913409f801601cc03d804920de15b40a240738092001403981ed139e07a43b38711013e277c0e9800b001a110489980be80e7002c0538073106d029e0059235078204ca051c91101ba2a2a04fc00b0afa36d4099400b81b2012405380d90f8e027c051800b01b2) (ReplayFast.packedGroup 6 0x1400180ef016a002406480b8801b003400a8567003f029c00280030012032430284830171005600181450bae1254002869f019207940c381bd01aa1cac38a8092801b0054002800d0312170c05d80c901b100365408cc30b8600340744015808600360648005801a008c01b801f002a003424780050b7e03641f585d7054648fc81d878b09ae134c8244037803e00540068043000a16fc01b80491986036200ac01f017d003602b805d002a003202ec0850005015e004801f008600142df800300ba175c07980d9010a015c054405d8b7e000c045813916961b4c3c9860d0c3e15942448081014d012602180ba806f00142df800901e6304c0a5401f806e005400f800d801a06240f1923f092203543c5878d0d961c5490182f4803f000c0428037000a16fc00f40378092000c0428003009201746cf810f001a088c24790a1006e2fdc2d5852f040614fc871403782a6000c1fc80ed1d6604ac09481171b263e1c786803703220304070865d23e2466c07b405d8092135400140498006029c04a80050aca16fc024920d06220512024c2a30006002c740835b20c90036034800d000612140148094801b003402e82a300ca0174006800516261acc88282a30ad20024079806103ca01f40b68c7d014e00241ab857d00921a740b4407d82e22d3a02ec00d06460512006c00d002a04ca006c00902fe000c0c4800500ba03142388cd9099648fc05e81b305121e2c0d4800d059e1d1c3578085076a01f205dc60d0da61d7c8ac840316a501a600480bb000a16fc03481d3019e057c0548186819f02ec03480a7000a12dc0218171184503166ff8cbe80d3010c00280cf018a01a41c481e480d300142b485bf22360ecc089848f1bfe01a488c40c5828a031403085d70e4e0794882911b0c3e123c08940cf8e761cb439b8043000a16fc5b880c58012057c0a281bd030d02fe00285bf001206bc0bf40bb800a05c400a8043000a16fc00180bf0376031405d81770e4618342b280a7223602141d9898c818b002400180050b7e07942c3806101e605dc3c9860d0c3e159424480a7091e020205fc015000a02fc3028cf7014d02fe5a280028177002400180f3002a001467b8b13014e1acc38d92270109022e001800b090616fc06281370912044c56580578aca029a004c0090006047434f80570bca14bc04580a7017e001202bc0570012000c34f80050ad232cc06780a7223602ec1d98113008607a42478d4e819f000c004869f000a022c05fc17119a5015e001811d001204cc0a28057205203540458c33041a055202bc003023a04cc2e181450012120c02b81d3223602ec08982c9030d022e001804308e202fa02bc003023a04cc151800502e21e8463e804300ae029a042c4830016044c067808182260212026c0ef042d002602680d700121d4c0e88081009e43e45cc8c190006032417380e3033a022a071c00301ae43e400491fb173246b41ca8b2303ca048c204810b01c6018457181df01f2179a071c10b0246038c07cc1a1060a0b7206bc08109fa000a004c003010200247be409380c21fd2004c0090006020404984eb027e123c440804303ca48d41d991fd1cde0f8421a84590e3e456438a8b1304020622004c0030102024c44080088127020444b8002810b002c07c40818406079404080850006047465980050ad205140db8154810b0204001811d03ca001425a84dd0e7a1af40f3853f03ca0e4c0428fdd01260184833818c8103000c08e82e90a7e080c1f84003810205bc001806f031102462e083e30bae18ba040c00300261e8203ecba1014d01260b58049230501060848028804704f4048400380060a8c01180050aca029c305804103ca0d5c88d821f0766044c17a848f0da21b4c390879319761162020c5d50006008c0028565014e010403e81390912123c0da40418c4a000a011c0230082000c19180d9031e337c079407b83de041a020c041014e159c026814502c6000c01181c9243901063dc8023008212fc304800300f6035c0c78b130592175c24886b3022606fc388911b07c20784216407b8082008c08c81e50baa000c3dc84bf00f603640ab880702260d6c91a84f080f7000c030849116263aec90c4041897e020403d8119229a3bfc3dc844f03ca0d6c02390e103c201840204217965204da0a8c151004908568508f3b08aa42720fec1fd1d31084e0b88b82801f04e402981130912003a048c471091e02446c480698b2201a2102c0611e2d08060308c9a83fb331c0cd8e9a83f30f3c0c0407583f2148403a85e1089a17ea07cc0ef01f107e61b68171000901d603a836d040501d603a802f000e0aec0238171026a12440bc907914aa233c79b892122fa261a03ac075000e075a03ac52100e907b600580ef0825075e02381711441018e031818514e906fe08980531b1604dc07c802d24f106f624880d5209906d60298113001d06be00a813301d206e40018d5f0db24aaa006c37b001906a61be800c83370e6c0064185873e00320bec3a1001905ce1d2800c82e314cc006416d873200320b0c39700190546221800c829f11441fb414188a2476a007c469001d04de235800e823f11b400741138782003a084c481001d03be23e800e816b181c007403d816a00f2036c06d101d00ae21b802a81cb185c75e40c9800e008a037c4770191)))) (q (q (ReplayFast.packedGroup 6 0x14c892817b003a00ba008c04b001a16d401184d1002a2d648fd807b07020e5400d811102160404099858b0b0a14840f380130022437401680df1bf20064017ccd300da2492008c0230222042c00a8101026613442c5807b01e60042006c02309a200545ac80f323f601ec1c083950036044408581010266162c32481e700d6012c00680118de23f3c0478e7b003a00ba006c01509a22d6401180f323f61924099807b07020e542c5806b0096006c0888b550216040421a8011005a133c00c802f01a6029400681b5076600c402292131acd00c63cb8902805f42148418045181100b602581e70602371200dc01516b203cc83691fb0266162c32482ab03ce006c096802d02b601ac01882dd1056023c0174031840e3f3c0478118805b005469f8f7104a9006e00a829701e6077c0278254802b015c00d80230086045408f810b00f60e4c0028011002a00b40348109016e079c03c402d804610d466381fd0102083c059858b022d005602b801b0046010c06881110216045403d8393000a088c00a818100d2123c74f401587920f3c00a401b80ae015424380770c9202dc00281e700ee1924011808504124a4c00d802d006203dc0568395057e01ca042c00503ce01dc84d858b103d0156011807b00a901e606c8fbc80ab0014009805700f2021402a80e3011600f405880c71211015602a888d013a04d202ac023086a026402284050e0a1c3c88286df247e015446340999196035446789ce810b004c05481d7010a265c45f80c503723372042c093010a021e5098021018501e602b80db010e01a6008802300d20264054807903ae011409d90990702207a034c013004610d42908099015201e402280bf020e01a44cb4107808a037482488d90e2601842eb87b0817f267406e88de813307ec09a84912336035c46788cc810f082c104811900361f7a042c911111a2372011c139004501b60088099010e140479f402380ee002408380bf0b5603cc01182670109008e324909b00da008a09cc58b020d04de01e8908806b13ac0ea402f805e2cda001c0350005005e00b8002826734dc0014131805e059203fc02f00fd04ae017829e824f00bc1ac4123805e3e02090c233000503c60788002823f00bc83c411d805e255a08cc02f225d045e78a8002822700bc5fe410f805e339a086cff50005041e301800282070bb400140fd805e0c0a07dc5fb000503e62fa800281ef17cc00140f38bc6000a077c5e1000503b60178a5681d300bc47740e5805e2962071c02f020d038601788c081bf00bc18740d9805e0c2a06bc02f1359035601789aa819f00bc47840cd805e2952064c02f13e903160178990818700bc4f940c18bf2000a05fc5ff000502ee017892a817300bc4ac40b5a08a266a056c18b0159013e00181cf009e099c05685e3019902ce2758380816300f448340a9807a235a003c02f000605c400389aa814f00bc079409b808a3632045c03d1189017602e88cc810b000c017830b0bea051c008407d800610d405985210bf2037c222819b1ee901ee226800280cb120c1c88dd280bb000c2f7802f000601740038065135a26ac2df81b71d522642032c1ef00bb000c017800708f203cc4e781b90b7e38cc5a986d90aca1fdc04284da80ab00bc71980f2807b00bc03d803c8093283c33d8994807b00bc08381b91d9a2702017c00305de000c003800300aa015c01e8065013610d4024805d005e0d6c1c88d011f821a44738808b00c224844038a98805f000c02e8057005e025202ec0570092004c01e81e705560e045ac815904520e540fe805d0115015602b804900fa01540f3838105fa056414e8d670c6e485202ac06500fa01547df407d8006015c04d804500fa029c0938121171604547a98e711bda32f476b40a786b602561c9807280fb079c83690e502b2229c0e0864900fa068a049c04506c9022e0328049014502066638e9b02fa3a8203ec0e5016101de0178002803b0f4c03b81410186044c0ee4019803200740a4839500ef03ec0cb819b238901ce7e08fbf0336349a01ec00305fe121c7b081310652070c199803d066d01a62eb806880cb000c03281430006019417f81c305de0cdc1998329090e3d8401ec00304ea0bbc0ca912b00e600f4096406580ca317c0014065800601940248077000e271203bc00300ca001c4e788cb13be373c030800308f6026c21a84911cb24862034c49104090196001804900260bbc8208065008a026c21a806900ee34a46028cb509b602d41f2879c80ef011403b8081092201f2040c56900dd01f6001809b086a24dc2eb820480ef04d40cf893080d3000c1778065008a014c11183cd091e425a032c00300922704462847905de41044e3805d033e24ba02ec003013610d487281b1110d015e8208002807b000c18f8b85035a00f405a8bb30ea901260bc8002802b00540f9404384160824057802d020500f60d2841b066100de01b803d1aee05cc85e403d82c2066c6bd4037a17235d40c290b680473594844818502e642141c89082803f14ec001401599f6066c10a400d800617e421a811f19f607cc0cd800d213a4284710803d1e7500366878003033601dc06f400995f6000a002c0070007002400280fd000500260028009001a000c0bf85c302be03cc34f80c9002a07940218495021a007a006c00d002b) (q (ReplayFast.packedGroup 6 0x5c4008801d187e1e2c3c687930e6a1c1c3a086df181e271c022885b09b6002c4e3800702a238cc02088cc803b1344007800b132a011400589950056265a00bc00b09a2003c00880070026005c01c8936802f002c009819f126224a400e923e8023002c09084db02e21092003c007000a0352003c00b000e004405d80e309a201140f3801700463f5c09086a909b603fc1138fac8047007c00bc0d7001612d400380e3008a004405d856909c61ccc39f8001005d004600280d50046048406b8001004e004400d80c50b0a005a008c0d50242035c29384b5002200943858743005f3dbc00d80c48023002c07180a707260042013c00b008a038a011c00b01aa136c0b880e3008a216c39d870d004a002406b810f0045009600580e3086a00940fb80e108f641d40534023801603540b880e3008a216c399873f096e17540178502803b1e3c60740198bb2466c15090db20ce2d3459880f503260f7c13486b322b202f402c801505221d7c2b585430c5e02441f482d6802b002c0094011811200c2006c1710125002e00d800b001a06c406c807b003a00440f680650086020c09a400b80f6002c07d84830b56104406c815d00ea0ddc864400b8906036400a800b0032008c09780d1171e07e41e78005001201546ee8135122a244406588d88033005424183c50246041400c81cb08160db408680fd004e0f3c0288019006a162c12d838b030600ca00ac0190906036401b400b81b2005400c8483001600de20884190b6216e40ec803680174a6c00a848301b2008c021800b03da043407383c50099010e11184951afa431c0c290be806f4a7401b403b8086436a007c03b0bb215b4007800901e201fc21a807b05e6004c025804f0092136c2b28d55138205c404d404f8026029c071804508ad012e007800900f6004c179843500fe03c401d85d90ada012c06a80ed014e038c150849107c612a4394875b0a861dea025c009086a01243b089ce8093007c07782a10b1a0a1c18b86db0d86452c0f885190b5a0762007c03b0002003c0e289de801f0124000803b0096159402780d701ca419c30281ab0d6603a4882924d0c4a2f2c0079182809f00ec00080490096159402184db0c0a06ac0b8805d026e23340228e330db21b5c39a86cb220a0e0c26f404b8b7e1764000856d0096010c0278779224e2b2c5a986bf050e09a405e83df0326163402d852119a615ea027c46f01b2013c0b380b6809f017409b847b1199012e11d800101ae0a8483386b90d661ce4882924d02e231f426e84b9230632e487d4049800200ec02480d70172176415090670d661afc161826f058a441435c86a30e7215a4000918307be06640b88c7d09ba03942bd882d00b6087c14782408093000402189370ad23c1435386d90dae087c39a91050092136c416817109b901260b88c0c80870004150906723361acc07a8b4d07be1afc0c98269017a452c02d821118fa15ea01dc0010076008651080f10012030c4cd807b00fe284c505806f0042251c0d588dc807700042b680d9005a03244ce8b1324762ffc1c386b90d66087c1438739220a1634290801519ee28940ff882d012e403c038817309bd00b600480f100f600b426d899700762652016c00900f603c4016403b8aca01ba016c01302e201246698045142e412402f4001800a15bc01680430036012c00a8521009e288c26d8001141e0114772400189b6288c2418001001607b420880db01190006511800100a6251c238803a80a7285c8be8a8111c1013e02184f50036012c0fa8001003215b404b804f0906041402981e70156092c3d94055802a1324266841c809f010c00d804b03ea005402a8381009d01562b684f50036010c02581f5012e014e03380150b16018a027c067009d012e27a8393009613d42b7802d0086006c8fd8267002a00140f380531446136c02a835b1dc9015669e8045141e120c665811f02f60f4a029c00503ce00542b68e851cbe013e06c80368097006c016856f00ee13d40258d2b15e60824105806103b602bc19e8a16807b00f4485404b9a42140469540438036036427a83932526103a018c06121c100b6016844b0ade136c2b68017800a035404f82bb0baa13d4093803101763a1410480d9202640b400a86c5201e1d0c7a28185002e34ea018ce47005f0184053402d8576112c2b784db005a08ec002802f0a421754782869903f61b6c4e786c30e820184050402f89ea15b4949812b0b1a09c413a855f17ea103a016c56d005a1634143814c805b112c2b7856d005a17540fd8015057613d426d8005126a3a1410480d9201e0aa40e684a5179d00b62df84b5005a0aa42ea8c54805b006400a844b057615bc2ea84f507c216640fd81cd179e136c30280d9034e1294807400390c2000a011c2a50005007609280028037040c001401981f2000a00ac0c10005004608d8002801b000c09480088007015c0028003002a008c099800d00f6162c00886a92136071c7de40118006003404a400380060052006c005001a008c5ac91fb00f60e041ca801b021607f4088807d0032004c21a802d00210066011801501e647ec32481e700f6004c21a806b224a0046089876101450036011807b0026005407984d10702079c5ac82ab072a47ec32481330a4216142c5801b0202042c088800d029e00440f583c31d0a) (ReplayFast.packedGroup 3 0x2c00385c301c600240088121000601140b88369019e159437b87370469000e00580090022001c09080e3008a05c4001811d169d005e00d802c80070044077801f000603ea008c0090022002c00080070012038c2438b130d721ce40228171233e04c401480b88023002c00080e301d211ec00580e3008a000400380e902e20d9a004c001019a007c0058001019a006c07780fb001e029c21a80130b01000600080070baa2f0a003c017002200144ef80090036003c0034017800a011c27a80110002006c4cd80b5002d001e0088007133600fc04c80031269005e61f88390f1a165c5cf40118036002c00b84d1001e))) (q (ReplayFast.packedGroup 2 0x3ac512400b80020082004c00b000e000c2e180090162003400d88dd001e00fc00c400d8036002c00480b1000e03740018b97010e001a004c0030012002c0098001026e001c00d800d007602fa004c00b0242001c0098009007a1594109400980060484003800b008a004c0b883670cf6006c01d88e08007) (q (ReplayFast.packedGroup 1 0x400d80070016003c86d40018002000c00b803b000d000600d8007001e000486d800a8003006c0048007000605c401d8015000e00040ba8cd31292) (ReplayFast.packedGroup 0 0xa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36927 : (runProg 6 (evenMask 217) (s36927,get4 s36927 0) p36927).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H2_R1_H3_R1.H1 := by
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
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
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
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
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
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
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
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
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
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
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [57] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 43] [57] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 43] [57] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h18 h20 h28 h29 h30 h31 h48 h63 h64 h76 h84 h90 h93 h102 h104 h107 h120 h127 h128
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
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
  have u40 := (R u104 Z2030 104)
  have u103 := (R u120 (R u104 (R u102 Z2059 102) 104) 120)
  have u100 := (R u120 (R u104 (R u102 Z2068 102) 104) 120)
  have u112 := (R u120 (R u104 (R u102 Z2070 102) 104) 120)
  have u72 := (R u120 (R u104 (R u102 Z2072 102) 104) 120)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s36927 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4283 u90 90),(R Z7591 u28 28),(R u1 Z4 1)⟩,⟨Z958,(R Z5449 u100 100),Z958,Z958⟩,⟨Z2159,Z6420,Z2159,Z2159⟩,⟨Z3121,Z6964,Z3121,Z3121⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4626,Z7731,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1174 71),(R Z5696 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u126 Z2384 126),Z6658,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3458,Z7105,Z3458,Z3458⟩⟩,⟨⟨(R u76 Z525 76),(R Z5000 u100 100),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u126 Z1546 126),Z6008,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2632,Z6772,Z2632,Z2632⟩,⟨Z3668,(R Z7261 u31 31),Z3668,Z3668⟩⟩,⟨⟨Z699,Z5287,Z699,Z699⟩,⟨Z1776,Z6218,Z1776,Z1776⟩,⟨(R u120 Z2858 120),(R Z6855 u31 31),(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨Z3877,Z7461,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4340,Z7612,(R u65 Z25 65)⟩,⟨(R u29 Z1025 29),Z5494,(R u29 Z1025 29),(R u29 Z1025 29)⟩,⟨Z2198,Z6464,Z2198,Z2198⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R Z6994 u28 28),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z315 7),Z4696,(R Z7751 u28 28),(R u7 Z315 7)⟩,⟨(R u57 Z1239 57),Z5781,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u48 Z2455 48),Z6716,(R u48 Z2455 48),(R u48 Z2455 48)⟩,⟨Z3522,(R Z7135 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R u76 Z587 76),Z5042,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1635,(R Z6046 u18 18),Z1635,Z1635⟩,⟨Z2666,(R Z6793 u18 18),Z2666,Z2666⟩,⟨Z3739,Z7303,Z3739,Z3739⟩⟩,⟨⟨(R u71 Z740 71),(R Z5325 u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1828,Z6264,Z1828,Z1828⟩,⟨(R u121 Z2951 121),Z6880,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z4064,(R Z7500 u18 18),Z4064,Z4064⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4483 u100 100),(R Z7648 u28 28),(R u65 Z62 65)⟩,⟨(R (R Z1098 u18 18) u30 30),Z5615,(R (R Z1098 u18 18) u30 30),(R (R Z1098 u18 18) u30 30)⟩,⟨Z2250,Z6520,Z2250,Z2250⟩,⟨Z3353,Z7025,Z3353,Z3353⟩⟩,⟨⟨(R u1 Z389 1),(R Z4939 u90 90),(R Z7780 u31 31),(R u1 Z389 1)⟩,⟨(R (R Z1362 u28 28) u31 31),Z5853,(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨(R u121 Z2541 121),Z6733,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3574,(R Z7179 u31 31),Z3574,Z3574⟩⟩,⟨⟨(R u29 Z618 29),Z5212,(R u29 Z618 29),(R u29 Z618 29)⟩,⟨(R u1 Z1669 1),Z6094,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2719,Z6812,Z2719,Z2719⟩,⟨Z3787,(R Z7363 u31 31),Z3787,Z3787⟩⟩,⟨⟨(R u76 Z790 76),(R (R Z5373 u90 90) u107 107),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u102 Z1905 102),Z6324,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6915,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,⟨Z4108,(R (R Z7524 u18 18) u28 28),Z4108,Z4108⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4576,(R Z7703 u31 31),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1128 u118 118),(R Z5664 u100 100),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2336,(R Z6572 u31 31),Z2336,Z2336⟩,⟨Z3415,Z7064,Z3415,Z3415⟩⟩,⟨⟨(R Z462 u12 12),Z4962,Z7828,(R Z462 u12 12)⟩,⟨Z1390,(R Z5974 u18 18),Z1390,Z1390⟩,⟨(R Z2585 u18 18),Z6753,(R Z2585 u18 18),(R Z2585 u18 18)⟩,⟨Z3620,Z7220,Z3620,Z3620⟩⟩,⟨⟨(R Z676 u30 30),(R (R Z5249 u100 100) u107 107),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R Z1734 u38 38),Z6162,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2770 u118 118),Z6833,(R Z2770 u118 118),(R Z2770 u118 118)⟩,⟨Z3840,Z7415,Z3840,Z3840⟩⟩,⟨⟨Z897,(R Z5404 u90 90),Z897,Z897⟩,⟨Z2083,(R Z6370 u18 18),Z2083,Z2083⟩,⟨(R u121 Z3046 121),Z6939,(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨Z4240,(R Z7555 u18 18),Z4240,Z4240⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4295 u90 90),(R Z7596 u28 28),(R u1 Z11 1)⟩,⟨(R Z967 u84 84),Z5465,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2166,Z6426,Z2166,Z2166⟩,⟨(R u62 Z3188 62),Z6970,(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨(R Z270 u38 38),Z4632,(R (R Z7737 u28 28) u31 31),(R Z270 u38 38)⟩,⟨Z1184,(R Z5753 u107 107),Z1184,Z1184⟩,⟨Z2401,Z6672,Z2401,Z2401⟩,⟨Z3472,Z7112,Z3472,Z3472⟩⟩,⟨⟨(R u76 Z575 76),Z5016,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R Z1600 u93 93),Z6018,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2643,(R Z6779 u18 18),Z2643,Z2643⟩,⟨Z3710,Z7270,Z3710,Z3710⟩⟩,⟨⟨Z703,Z5301,Z703,Z703⟩,⟨Z1789,Z6228,Z1789,Z1789⟩,⟨(R u120 (R u104 Z2914 104) 120),Z6860,(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩,⟨Z3881,Z7472,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4352,Z7619,(R u65 Z29 65)⟩,⟨Z1036,(R Z5588 u100 100),Z1036,Z1036⟩,⟨Z2207,Z6480,Z2207,Z2207⟩,⟨Z3320,(R Z7002 u31 31),Z3320,Z3320⟩⟩,⟨⟨(R u71 Z325 71),Z4715,(R Z7757 u28 28),(R u71 Z325 71)⟩,⟨(R u57 (R u29 Z1248 29) 57),(R Z5792 u107 107),(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨(R (R u48 (R Z2475 u40 40) 48) u64 64),Z6720,(R (R u48 (R Z2475 u40 40) 48) u64 64),(R (R u48 (R Z2475 u40 40) 48) u64 64)⟩,⟨Z3530,Z7145,Z3530,Z3530⟩⟩,⟨⟨(R u76 Z591 76),(R Z5193 u90 90),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1643,Z6060,Z1643,Z1643⟩,⟨Z2674,(R (R Z6797 u18 18) u31 31),Z2674,Z2674⟩,⟨Z3759,(R Z7322 u28 28),Z3759,Z3759⟩⟩,⟨⟨(R u71 Z748 71),(R Z5344 u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1838,Z6284,Z1838,Z1838⟩,⟨(R u121 Z2955 121),Z6888,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z4086 u107 107),(R Z7506 u18 18),(R Z4086 u107 107),(R Z4086 u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4495 u100 100),Z7675,(R u65 Z66 65)⟩,⟨Z1105,(R Z5621 u107 107),Z1105,Z1105⟩,⟨(R u48 Z2259 48),(R (R Z6536 u28 28) u31 31),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3373,Z7033,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z415 65),(R Z4944 u90 90),(R Z7792 u31 31),(R u65 Z415 65)⟩,⟨(R (R Z1366 u28 28) u31 31),Z5910,(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨(R u121 Z2548 121),Z6740,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3589,(R Z7192 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R Z646 u93 93),Z5217,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u65 Z1689 65),Z6106,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2725,Z6817,Z2725,Z2725⟩,⟨Z3805,Z7370,Z3805,Z3805⟩⟩,⟨⟨(R u1 Z823 1),(R Z5378 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z6342,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6920,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨(R Z4191 u90 90),(R (R Z7529 u18 18) u28 28),(R Z4191 u90 90),(R Z4191 u90 90)⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),(R Z4590 u107 107),Z7710,(R u20 Z157 20)⟩,⟨(R u7 Z1139 7),(R Z5670 u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2345,(R Z6596 u31 31),Z2345,Z2345⟩,⟨Z3427,Z7074,Z3427,Z3427⟩⟩,⟨⟨Z473,(R Z4982 u107 107),Z7842,Z473⟩,⟨(R u76 Z1426 76),Z5980,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2596,Z6758,Z2596,Z2596⟩,⟨Z3645,Z7225,Z3645,Z3645⟩⟩,⟨⟨Z680,(R Z5254 u100 100),Z680,Z680⟩,⟨(R u102 Z1744 102),(R Z6180 u18 18),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u62 Z2790 62),(R Z6841 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3859,Z7421,Z3859,Z3859⟩⟩,⟨⟨(R Z913 u84 84),(R Z5413 u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u57 Z2093 57),(R Z6386 u18 18),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3071,(R Z6946 u18 18),Z3071,Z3071⟩,⟨(R Z4255 u90 90),(R Z7566 u18 18),(R Z4255 u90 90),(R Z4255 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4307 u90 90),(R Z7602 u31 31),(R u1 Z16 1)⟩,⟨(R u20 Z977 20),Z5471,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z2183,Z6440,Z2183,Z2183⟩,⟨(R u126 Z3199 126),Z6979,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u102 Z291 102),Z4644,(R Z7741 u28 28),(R u102 Z291 102)⟩,⟨Z1196,Z5762,Z1196,Z1196⟩,⟨(R u63 (R u48 Z2407 48) 63),Z6700,(R u63 (R u48 Z2407 48) 63),(R u63 (R u48 Z2407 48) 63)⟩,⟨Z3505,Z7121,Z3505,Z3505⟩⟩,⟨⟨(R u76 Z579 76),(R Z5023 u107 107),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R Z1604 u127 127),Z6026,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2649,(R Z6784 u31 31),Z2649,Z2649⟩,⟨Z3716,Z7288,Z3716,Z3716⟩⟩,⟨⟨(R u7 Z710 7),(R Z5314 u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z6240 u18 18),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u57 Z2940 57),Z6865,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3885,(R Z7490 u18 18),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4434 u107 107),Z7627,(R u65 Z33 65)⟩,⟨(R Z1070 u93 93),(R Z5593 u100 100),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2213,Z6492,Z2213,Z2213⟩,⟨Z3324,(R Z7008 u31 31),Z3324,Z3324⟩⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u103 103),(R Z4925 u100 100),(R Z7766 u28 28),(R (R (R u71 Z333 71) u72 72) u103 103)⟩,⟨(R u121 Z1276 121),(R Z5807 u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R u48 (R Z2480 u40 40) 48) u64 64),Z6724,(R (R u48 (R Z2480 u40 40) 48) u64 64),(R (R u48 (R Z2480 u40 40) 48) u64 64)⟩,⟨Z3550,Z7154,Z3550,Z3550⟩⟩,⟨⟨(R u76 Z595 76),(R (R Z5199 u90 90) u107 107),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R Z1655 u128 128),(R Z6068 u31 31),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u20 Z2681 20),(R Z6803 u18 18),(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3764,Z7337,Z3764,Z3764⟩⟩,⟨⟨Z758,(R Z5350 u90 90),Z758,Z758⟩,⟨(R Z1844 u40 40),(R Z6296 u18 18),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u121 Z2959 121),Z6894,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨Z4092,(R (R Z7513 u18 18) u31 31),Z4092,Z4092⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4508 u100 100),(R Z7689 u28 28),(R u65 Z70 65)⟩,⟨Z1113,Z5628,Z1113,Z1113⟩,⟨Z2295,(R Z6546 u28 28),Z2295,Z2295⟩,⟨Z3382,Z7040,Z3382,Z3382⟩⟩,⟨⟨(R u65 Z424 65),(R Z4950 u90 90),Z7799,(R u65 Z424 65)⟩,⟨Z1375,Z5958,Z1375,Z1375⟩,⟨Z2560,Z6745,Z2560,Z2560⟩,⟨Z3595,Z7200,Z3595,Z3595⟩⟩,⟨⟨(R Z651 u93 93),Z5237,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u65 Z1698 65),Z6120,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2741 u61 61),Z6822,(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3823,(R Z7400 u18 18),Z3823,Z3823⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5385 u90 90) u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z6352 u18 18),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u57 Z3021 57),Z6925,(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R Z4219 u107 107),(R (R Z7535 u18 18) u31 31),(R Z4219 u107 107),(R Z4219 u107 107)⟩⟩⟩,⟨⟨⟨Z194,(R Z4602 u107 107),Z7715,Z194⟩,⟨(R u71 Z1158 71),(R (R Z5676 u100 100) u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u62 (R u48 Z2351 48) 62),Z6622,(R u62 (R u48 Z2351 48) 62),(R u62 (R u48 Z2351 48) 62)⟩,⟨Z3445,(R (R Z7085 u18 18) u28 28),Z3445,Z3445⟩⟩,⟨⟨Z484,Z4987,Z484,Z484⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5992 u28 28),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2611 u118 118),Z6763,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3652,Z7242,Z3652,Z3652⟩⟩,⟨⟨Z684,Z5271,Z684,Z684⟩,⟨(R u102 Z1757 102),(R Z6194 u28 28),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2837,(R Z6846 u28 28),Z2837,Z2837⟩,⟨Z3863,Z7438,Z3863,Z3863⟩⟩,⟨⟨Z917,Z5435,Z917,Z917⟩,⟨(R u121 Z2119 121),(R Z6398 u18 18),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z6953 u18 18),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩,⟨(R (R Z4266 u90 90) u100 100),(R Z7578 u28 28),(R (R Z4266 u90 90) u100 100),(R (R Z4266 u90 90) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4330,Z7606,(R u65 Z21 65)⟩,⟨(R (R u20 (R Z992 u18 18) 20) u28 28),(R Z5479 u107 107),(R (R u20 (R Z992 u18 18) 20) u28 28),(R (R u20 (R Z992 u18 18) 20) u28 28)⟩,⟨Z2188,Z6448,Z2188,Z2188⟩,⟨(R (R u126 (R Z3210 u118 118) 126) u128 128),Z6985,(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R u126 (R Z3210 u118 118) 126) u128 128)⟩⟩,⟨⟨(R u7 Z304 7),Z4680,(R Z7746 u28 28),(R u7 Z304 7)⟩,⟨(R u120 Z1212 120),Z5774,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R (R (R Z2449 u103 103) u107 107) u112 112),Z6712,(R (R (R Z2449 u103 103) u107 107) u112 112),(R (R (R Z2449 u103 103) u107 107) u112 112)⟩,⟨Z3515,(R Z7129 u28 28),Z3515,Z3515⟩⟩,⟨⟨(R u76 Z583 76),Z5030,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),Z6038,(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,⟨Z2662,Z6789,Z2662,Z2662⟩,⟨Z3732,(R Z7298 u31 31),Z3732,Z3732⟩⟩,⟨⟨(R u7 Z723 7),(R Z5319 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1821,Z6252,Z1821,Z1821⟩,⟨(R u57 Z2947 57),Z6871,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3967,(R Z7495 u18 18),Z3967,Z3967⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4474 u100 100),Z7631,(R u1 Z39 1)⟩,⟨(R Z1075 u93 93),Z5609,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2244,Z6504,Z2244,Z2244⟩,⟨Z3339,Z7019,Z3339,Z3339⟩⟩,⟨⟨(R u7 Z339 7),Z4932,(R Z7772 u31 31),(R u7 Z339 7)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5826,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u57 Z2516 57),Z6729,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3568,Z7162,Z3568,Z3568⟩⟩,⟨⟨Z599,(R Z5204 u90 90),Z599,Z599⟩,⟨Z1659,Z6080,Z1659,Z1659⟩,⟨Z2694,(R Z6808 u28 28),Z2694,Z2694⟩,⟨Z3780,(R Z7354 u28 28),Z3780,Z3780⟩⟩,⟨⟨(R u48 Z774 48),(R (R Z5357 u90 90) u100 100),(R u48 Z774 48),(R u48 Z774 48)⟩,⟨(R Z1895 u38 38),(R Z6310 u28 28),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u121 Z2963 121),Z6904,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨Z4102,(R Z7518 u18 18),Z4102,Z4102⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4559,(R Z7695 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1124 u118 118),Z5643,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R Z2316 u61 61),(R Z6562 u28 28),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3388,(R Z7059 u31 31),Z3388,Z3388⟩⟩,⟨⟨Z436,(R Z4957 u107 107),Z7814,Z436⟩,⟨Z1384,Z5968,Z1384,Z1384⟩,⟨Z2572,Z6749,Z2572,Z2572⟩,⟨Z3615,(R Z7213 u18 18),Z3615,Z3615⟩⟩,⟨⟨Z656,Z5242,Z656,Z656⟩,⟨Z1706,Z6138,Z1706,Z1706⟩,⟨Z2764,(R Z6829 u28 28),Z2764,Z2764⟩,⟨Z3833,(R Z7407 u18 18),Z3833,Z3833⟩⟩,⟨⟨(R u65 Z851 65),(R Z5392 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1993 7),(R (R Z6362 u18 18) u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6931,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,⟨Z4234,(R Z7548 u18 18),Z4234,Z4234⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4608 u107 107),Z7721,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1167 71),(R Z5683 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u62 (R u48 Z2364 48) 62),Z6644,(R u62 (R u48 Z2364 48) 62),(R u62 (R u48 Z2364 48) 62)⟩,⟨Z3451,(R Z7097 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R Z515 u12 12),(R Z4994 u100 100),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R (R (R u29 Z1471 29) u30 30) u31 31) u61 61),Z6002,(R (R (R (R u29 Z1471 29) u30 30) u31 31) u61 61),(R (R (R (R u29 Z1471 29) u30 30) u31 31) u61 61)⟩,⟨Z2620,Z6767,Z2620,Z2620⟩,⟨Z3661,(R Z7251 u28 28),Z3661,Z3661⟩⟩,⟨⟨Z692,(R Z5277 u107 107),Z692,Z692⟩,⟨Z1766,Z6204,Z1766,Z1766⟩,⟨(R u63 Z2843 63),(R Z6850 u31 31),(R u63 Z2843 63),(R u63 Z2843 63)⟩,⟨Z3873,(R Z7447 u28 28),Z3873,Z3873⟩⟩,⟨⟨(R u20 Z924 20),(R Z5444 u100 100),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z2136,(R Z6410 u28 28),Z2136,Z2136⟩,⟨Z3117,Z6960,Z3117,Z3117⟩,⟨(R Z4275 u90 90),Z7584,(R Z4275 u90 90),(R Z4275 u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4284 u90 90),(R Z7593 u28 28),(R u1 Z5 1)⟩,⟨Z961,(R Z5450 u100 100),Z961,Z961⟩,⟨Z2161,Z6422,Z2161,Z2161⟩,⟨(R Z3123 u128 128),Z6965,(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨Z247,Z4628,(R (R Z7733 u28 28) u31 31),Z247⟩,⟨(R u71 Z1175 71),(R Z5698 u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u126 (R u102 Z2391 102) 126),Z6660,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3469,Z7106,Z3469,Z3469⟩⟩,⟨⟨(R Z545 u107 107),(R Z5012 u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R Z1547 u90 90) u93 93),Z6013,(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨Z2634,Z6773,Z2634,Z2634⟩,⟨Z3670,(R Z7262 u31 31),Z3670,Z3670⟩⟩,⟨⟨Z700,Z5288,Z700,Z700⟩,⟨Z1779,Z6220,Z1779,Z1779⟩,⟨(R (R Z2877 u103 103) u127 127),Z6856,(R (R Z2877 u103 103) u127 127),(R (R Z2877 u103 103) u127 127)⟩,⟨Z3878,Z7466,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4348,Z7614,(R u65 Z26 65)⟩,⟨Z1027,Z5495,Z1027,Z1027⟩,⟨Z2200,Z6468,Z2200,Z2200⟩,⟨Z3317,(R Z6995 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z316 7),Z4702,(R Z7752 u28 28),(R u7 Z316 7)⟩,⟨(R u57 (R u29 Z1242 29) 57),Z5784,(R u57 (R u29 Z1242 29) 57),(R u57 (R u29 Z1242 29) 57)⟩,⟨(R u48 Z2458 48),(R Z6717 u18 18),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3524,(R Z7136 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u76 Z588 76),Z5043,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1637,(R Z6048 u18 18),Z1637,Z1637⟩,⟨Z2668,(R Z6794 u18 18),Z2668,Z2668⟩,⟨Z3741,(R Z7308 u18 18),Z3741,Z3741⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5340 u90 90) u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1832,Z6268,Z1832,Z1832⟩,⟨(R u121 Z2952 121),Z6882,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R Z4076 u100 100),(R Z7501 u18 18),(R Z4076 u100 100),(R Z4076 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4484 u100 100),(R Z7650 u28 28),(R u65 Z63 65)⟩,⟨(R (R Z1101 u18 18) u30 30),(R Z5617 u107 107),(R (R Z1101 u18 18) u30 30),(R (R Z1101 u18 18) u30 30)⟩,⟨(R u48 Z2253 48),Z6524,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3355,Z7026,Z3355,Z3355⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4940 u90 90) u100 100),(R Z7781 u31 31),(R u1 Z392 1)⟩,⟨(R (R Z1363 u28 28) u31 31),Z5855,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R u121 Z2542 121),Z6735,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3575,Z7180,Z3575,Z3575⟩⟩,⟨⟨Z621,(R Z5213 u107 107),Z621,Z621⟩,⟨(R u1 Z1672 1),Z6096,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2720,Z6814,Z2720,Z2720⟩,⟨Z3789,(R Z7364 u31 31),Z3789,Z3789⟩⟩,⟨⟨(R u76 Z796 76),(R Z5374 u90 90),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R Z1923 u103 103),Z6328,(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6917,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,⟨Z4114,(R (R Z7525 u18 18) u28 28),Z4114,Z4114⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4582,Z7705,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1129,(R Z5666 u100 100),Z1129,Z1129⟩,⟨Z2339,(R Z6576 u31 31),Z2339,Z2339⟩,⟨Z3422,Z7071,Z3422,Z3422⟩⟩,⟨⟨(R Z464 u12 12),Z4964,Z7830,(R Z464 u12 12)⟩,⟨Z1391,(R Z5976 u18 18),Z1391,Z1391⟩,⟨(R Z2586 u18 18),(R Z6754 u28 28),(R Z2586 u18 18),(R Z2586 u18 18)⟩,⟨Z3633,Z7221,Z3633,Z3633⟩⟩,⟨⟨(R Z677 u30 30),(R Z5250 u100 100),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R Z1735 u38 38),Z6168,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2771,Z6835,Z2771,Z2771⟩,⟨Z3841,Z7416,Z3841,Z3841⟩⟩,⟨⟨Z909,(R Z5406 u90 90),Z909,Z909⟩,⟨(R u57 Z2086 57),(R Z6374 u18 18),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3048 121),Z6940,(R u121 Z3048 121),(R u121 Z3048 121)⟩,⟨Z4246,(R Z7561 u18 18),Z4246,Z4246⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4296 u90 90),(R Z7598 u31 31),(R u1 Z12 1)⟩,⟨(R Z968 u84 84),Z5467,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2171,Z6428,Z2171,Z2171⟩,⟨(R u62 Z3191 62),(R Z6973 u31 31),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R Z271 u38 38),Z4636,(R (R Z7738 u28 28) u31 31),(R Z271 u38 38)⟩,⟨(R u20 Z1187 20),(R Z5755 u107 107),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u48 Z2402 48),Z6690,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3500,Z7116,Z3500,Z3500⟩⟩,⟨⟨(R u76 Z576 76),Z5017,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R (R Z1601 u93 93) u127 127),Z6020,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2646,Z6780,Z2646,Z2646⟩,⟨Z3712,Z7274,Z3712,Z3712⟩⟩,⟨⟨Z704,Z5303,Z704,Z704⟩,⟨Z1790,Z6232,Z1790,Z1790⟩,⟨(R u120 (R u104 Z2923 104) 120),Z6861,(R u120 (R u104 Z2923 104) 120),(R u120 (R u104 Z2923 104) 120)⟩,⟨Z3882,Z7477,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4356,Z7620,(R u65 Z30 65)⟩,⟨Z1046,(R (R Z5589 u100 100) u107 107),Z1046,Z1046⟩,⟨Z2209,Z6484,Z2209,Z2209⟩,⟨Z3321,(R Z7003 u31 31),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z327 71),Z4716,(R Z7763 u28 28),(R u71 Z327 71)⟩,⟨(R u57 Z1250 57),(R Z5794 u107 107),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R u48 Z2477 48) u64 64),(R Z6721 u28 28),(R (R u48 Z2477 48) u64 64),(R (R u48 Z2477 48) u64 64)⟩,⟨Z3531,Z7148,Z3531,Z3531⟩⟩,⟨⟨(R u76 Z592 76),(R Z5195 u90 90),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1644,(R Z6062 u28 28),Z1644,Z1644⟩,⟨(R u20 Z2675 20),(R Z6799 u18 18),(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3760,(R Z7323 u31 31),Z3760,Z3760⟩⟩,⟨⟨(R u71 Z749 71),(R Z5346 u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1839 u40 40),Z6288,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u121 Z2956 121),Z6890,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R Z4087 u107 107),(R Z7508 u18 18),(R Z4087 u107 107),(R Z4087 u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4497 u100 100),Z7676,(R u65 Z67 65)⟩,⟨Z1107,(R Z5623 u107 107),Z1107,Z1107⟩,⟨(R Z2266 u12 12),(R Z6538 u28 28),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3375,Z7034,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z418 65),(R Z4946 u90 90),(R Z7793 u31 31),(R u65 Z418 65)⟩,⟨Z1369,Z5950,Z1369,Z1369⟩,⟨(R u121 Z2550 121),Z6741,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3591,Z7194,Z3591,Z3591⟩⟩,⟨⟨Z647,Z5218,Z647,Z647⟩,⟨(R u65 Z1692 65),Z6108,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2726,Z6818,Z2726,Z2726⟩,⟨Z3806,Z7385,Z3806,Z3806⟩⟩,⟨⟨(R u1 Z828 1),(R Z5380 u90 90),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u102 Z1957 102),Z6344,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z3018,(R Z6922 u28 28),Z3018,Z3018⟩,⟨(R Z4192 u90 90),(R (R Z7530 u18 18) u28 28),(R Z4192 u90 90),(R Z4192 u90 90)⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4591 u107 107),Z7711,(R u20 Z160 20)⟩,⟨(R u7 Z1141 7),(R (R Z5672 u100 100) u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2346,(R Z6600 u31 31),Z2346,Z2346⟩,⟨Z3430,Z7075,Z3430,Z3430⟩⟩,⟨⟨(R u76 Z477 76),Z4983,Z7849,(R u76 Z477 76)⟩,⟨Z1427,Z5984,Z1427,Z1427⟩,⟨Z2602,Z6760,Z2602,Z2602⟩,⟨Z3647,Z7232,Z3647,Z3647⟩⟩,⟨⟨Z681,(R Z5256 u100 100),Z681,Z681⟩,⟨Z1746,Z6184,Z1746,Z1746⟩,⟨(R (R Z2795 u38 38) u56 56),(R Z6842 u28 28),(R (R Z2795 u38 38) u56 56),(R (R Z2795 u38 38) u56 56)⟩,⟨Z3860,Z7428,Z3860,Z3860⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5431 u100 100),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u57 Z2095 57),(R Z6392 u18 18),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3092 u64 64),(R Z6948 u18 18),(R Z3092 u64 64),(R Z3092 u64 64)⟩,⟨(R Z4256 u90 90),(R Z7568 u28 28),(R Z4256 u90 90),(R Z4256 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4308 u90 90),(R Z7603 u31 31),(R u1 Z18 1)⟩,⟨(R u20 Z980 20),(R Z5475 u107 107),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2185,Z6442,Z2185,Z2185⟩,⟨(R u126 Z3205 126),(R Z6982 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u102 Z292 102),Z4674,(R Z7742 u28 28),(R u102 Z292 102)⟩,⟨(R u20 Z1199 20),Z5763,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2412,Z6704,Z2412,Z2412⟩,⟨Z3506,Z7122,Z3506,Z3506⟩⟩,⟨⟨(R u76 Z580 76),(R Z5024 u107 107),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R (R Z1605 u93 93) u127 127),Z6028,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2658,Z6785,Z2658,Z2658⟩,⟨Z3718,Z7290,Z3718,Z3718⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5315 u90 90) u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R Z1816 u100 100) u103 103) u107 107),Z6244,(R (R (R Z1816 u100 100) u103 103) u107 107),(R (R (R Z1816 u100 100) u103 103) u107 107)⟩,⟨(R u57 Z2941 57),Z6866,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3886,(R (R Z7491 u18 18) u28 28),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4452,Z7628,(R u65 Z34 65)⟩,⟨Z1072,(R Z5594 u100 100),Z1072,Z1072⟩,⟨Z2214,(R Z6496 u28 28),Z2214,Z2214⟩,⟨Z3326,Z7009,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z335 7),Z4927,(R Z7767 u28 28),(R u7 Z335 7)⟩,⟨(R u121 Z1277 121),(R Z5809 u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2507,Z6725,Z2507,Z2507⟩,⟨Z3563,Z7155,Z3563,Z3563⟩⟩,⟨⟨(R u76 Z596 76),(R Z5200 u90 90),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R Z1656 u128 128),Z6072,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u20 Z2682 20),(R Z6804 u18 18),(R u20 Z2682 20),(R u20 Z2682 20)⟩,⟨Z3775,Z7345,Z3775,Z3775⟩⟩,⟨⟨(R u48 Z768 48),(R (R Z5353 u90 90) u100 100),(R u48 Z768 48),(R u48 Z768 48)⟩,⟨Z1871,Z6300,Z1871,Z1871⟩,⟨(R u121 Z2960 121),Z6895,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨Z4098,(R Z7514 u18 18),Z4098,Z4098⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4554 u107 107),(R Z7690 u28 28),(R u65 Z71 65)⟩,⟨Z1114,Z5630,Z1114,Z1114⟩,⟨Z2304,(R Z6548 u28 28),Z2304,Z2304⟩,⟨Z3384,Z7051,Z3384,Z3384⟩⟩,⟨⟨(R u65 Z427 65),Z4953,Z7801,(R u65 Z427 65)⟩,⟨Z1377,Z5960,Z1377,Z1377⟩,⟨Z2561,Z6746,Z2561,Z2561⟩,⟨Z3596,(R Z7202 u18 18),Z3596,Z3596⟩⟩,⟨⟨Z652,(R Z5238 u107 107),Z652,Z652⟩,⟨(R u65 Z1700 65),Z6128,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2743 u61 61),Z6823,(R Z2743 u61 61),(R Z2743 u61 61)⟩,⟨Z3824,(R (R Z7401 u18 18) u28 28),Z3824,Z3824⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5386 u90 90) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R u102 Z1975 102) u118 118),(R Z6354 u18 18),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u57 Z3022 57),Z6926,(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R Z4220 u107 107),(R (R Z7537 u18 18) u31 31),(R Z4220 u107 107),(R Z4220 u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4603 u107 107),Z7716,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1161 71),(R (R Z5678 u100 100) u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u62 Z2354 62),Z6628,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3446,(R Z7093 u18 18),Z3446,Z3446⟩⟩,⟨⟨(R Z491 u90 90),Z4989,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u29 Z1464 29),(R Z5996 u31 31),(R u29 Z1464 29),(R u29 Z1464 29)⟩,⟨(R Z2612 u118 118),Z6764,(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3653,Z7244,Z3653,Z3653⟩⟩,⟨⟨Z686,Z5272,Z686,Z686⟩,⟨Z1758,(R Z6196 u28 28),Z1758,Z1758⟩,⟨(R u63 Z2839 63),(R Z6847 u28 28),(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨Z3864,Z7442,Z3864,Z3864⟩⟩,⟨⟨(R u20 Z918 20),Z5437,(R u20 Z918 20),(R u20 Z918 20)⟩,⟨(R u121 Z2126 121),(R Z6400 u18 18),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3105,(R Z6955 u18 18),Z3105,Z3105⟩,⟨(R (R Z4267 u90 90) u100 100),(R Z7579 u31 31),(R (R Z4267 u90 90) u100 100),(R (R Z4267 u90 90) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4332,Z7608,(R u65 Z22 65)⟩,⟨(R (R u20 (R Z994 u18 18) 20) u28 28),Z5482,(R (R u20 (R Z994 u18 18) 20) u28 28),(R (R u20 (R Z994 u18 18) 20) u28 28)⟩,⟨Z2193,Z6452,Z2193,Z2193⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6986,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z305 7),Z4687,(R Z7747 u28 28),(R u7 Z305 7)⟩,⟨(R u120 Z1217 120),Z5775,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R (R (R Z2451 u103 103) u112 112) u127 127),Z6713,(R (R (R Z2451 u103 103) u112 112) u127 127),(R (R (R Z2451 u103 103) u112 112) u127 127)⟩,⟨Z3517,(R Z7130 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u76 Z584 76),Z5031,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6040,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2663,Z6790,Z2663,Z2663⟩,⟨Z3733,Z7299,Z3733,Z3733⟩⟩,⟨⟨(R u71 Z733 71),(R Z5321 u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1822,(R Z6256 u28 28),Z1822,Z1822⟩,⟨(R (R u57 Z2948 57) u61 61),Z6872,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,⟨Z4055,(R Z7497 u18 18),Z4055,Z4055⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4477 u100 100) u107 107),Z7637,(R u1 Z40 1)⟩,⟨Z1076,Z5611,Z1076,Z1076⟩,⟨Z2245,Z6508,Z2245,Z2245⟩,⟨Z3341,Z7020,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z340 7),Z4933,(R Z7774 u31 31),(R u7 Z340 7)⟩,⟨Z1341,Z5828,Z1341,Z1341⟩,⟨(R u57 Z2518 57),Z6730,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3569,Z7168,Z3569,Z3569⟩⟩,⟨⟨(R u29 Z605 29),(R Z5206 u90 90),(R u29 Z605 29),(R u29 Z605 29)⟩,⟨(R u1 Z1663 1),Z6086,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u120 Z2697 120),(R Z6809 u31 31),(R u120 Z2697 120),(R u120 Z2697 120)⟩,⟨Z3782,(R Z7355 u28 28),Z3782,Z3782⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z5358 u90 90) u100 100),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1897,(R Z6312 u28 28),Z1897,Z1897⟩,⟨(R u121 Z2964 121),(R Z6908 u31 31),(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨Z4103,(R Z7520 u18 18),Z4103,Z4103⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4568,(R Z7696 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1125 u118 118),Z5645,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z2318 u61 61),(R Z6564 u28 28),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3390,Z7060,Z3390,Z3390⟩⟩,⟨⟨Z440,Z4958,Z7817,Z440⟩,⟨Z1385,Z5969,Z1385,Z1385⟩,⟨Z2581,(R Z6750 u18 18),Z2581,Z2581⟩,⟨Z3616,(R Z7217 u28 28),Z3616,Z3616⟩⟩,⟨⟨Z657,Z5243,Z657,Z657⟩,⟨Z1712,Z6154,Z1712,Z1712⟩,⟨(R Z2766 u118 118),(R Z6830 u31 31),(R Z2766 u118 118),(R Z2766 u118 118)⟩,⟨Z3835,(R Z7409 u18 18),Z3835,Z3835⟩⟩,⟨⟨(R u65 Z853 65),(R Z5393 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1995 7),(R (R Z6364 u18 18) u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3032 57),(R Z6936 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨Z4235,(R Z7549 u18 18),Z4235,Z4235⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4614 u107 107),Z7722,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1169 71),(R Z5685 u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u62 Z2367 62),Z6646,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3452,Z7099,Z3452,Z3452⟩⟩,⟨⟨(R Z518 u12 12),(R Z4996 u100 100),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R (R u29 Z1472 29) u30 30) u61 61),Z6004,(R (R (R u29 Z1472 29) u30 30) u61 61),(R (R (R u29 Z1472 29) u30 30) u61 61)⟩,⟨Z2623,(R Z6769 u28 28),Z2623,Z2623⟩,⟨Z3663,(R Z7254 u28 28),Z3663,Z3663⟩⟩,⟨⟨Z693,(R Z5280 u107 107),Z693,Z693⟩,⟨Z1767,Z6206,Z1767,Z1767⟩,⟨(R Z2848 u56 56),(R Z6852 u31 31),(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3874,(R Z7451 u28 28),Z3874,Z3874⟩⟩,⟨⟨(R u20 Z926 20),(R (R Z5445 u100 100) u107 107),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z2143,(R Z6412 u28 28),Z2143,Z2143⟩,⟨(R Z3118 u128 128),(R Z6961 u28 28),(R Z3118 u128 128),(R Z3118 u128 128)⟩,⟨(R (R Z4278 u90 90) u107 107),(R (R Z7588 u28 28) u31 31),(R (R Z4278 u90 90) u107 107),(R (R Z4278 u90 90) u107 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4291 u90 90),(R Z7594 u28 28),(R u1 Z6 1)⟩,⟨(R Z964 u84 84),(R Z5452 u100 100),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2162,Z6424,Z2162,Z2162⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6968,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z268,Z4630,(R (R Z7734 u28 28) u31 31),Z268⟩,⟨Z1177,(R Z5700 u100 100),Z1177,Z1177⟩,⟨(R u126 Z2393 126),Z6664,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3470,Z7107,Z3470,Z3470⟩⟩,⟨⟨(R u76 Z573 76),Z5013,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1584,Z6014,Z1584,Z1584⟩,⟨Z2635,Z6775,Z2635,Z2635⟩,⟨Z3707,Z7265,Z3707,Z3707⟩⟩,⟨⟨Z701,Z5290,Z701,Z701⟩,⟨Z1787,Z6224,Z1787,Z1787⟩,⟨(R u120 (R u104 Z2910 104) 120),Z6857,(R u120 (R u104 Z2910 104) 120),(R u120 (R u104 Z2910 104) 120)⟩,⟨Z3879,Z7470,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4350,Z7615,(R u65 Z27 65)⟩,⟨(R u29 Z1028 29),Z5499,(R u29 Z1028 29),(R u29 Z1028 29)⟩,⟨Z2202,Z6470,Z2202,Z2202⟩,⟨Z3318,(R Z6999 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z317 7),Z4703,(R Z7753 u28 28),(R u7 Z317 7)⟩,⟨(R u57 Z1244 57),(R Z5790 u107 107),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u48 Z2461 48),Z6718,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3525,(R Z7139 u31 31),Z3525,Z3525⟩⟩,⟨⟨(R u76 Z589 76),Z5047,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1638,Z6052,Z1638,Z1638⟩,⟨Z2669,(R Z6795 u18 18),Z2669,Z2669⟩,⟨Z3756,(R Z7309 u18 18),Z3756,Z3756⟩⟩,⟨⟨(R u71 Z745 71),(R Z5342 u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1833,Z6272,Z1833,Z1833⟩,⟨(R u121 Z2953 121),Z6883,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z4082,(R (R Z7502 u18 18) u28 28),Z4082,Z4082⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4492 u100 100),(R Z7654 u31 31),(R u65 Z64 65)⟩,⟨Z1103,(R Z5619 u107 107),Z1103,Z1103⟩,⟨(R u48 Z2254 48),Z6528,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3359,Z7031,Z3359,Z3359⟩⟩,⟨⟨(R u1 Z398 1),(R Z4942 u90 90),(R Z7785 u31 31),(R u1 Z398 1)⟩,⟨(R (R Z1364 u28 28) u31 31),Z5858,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R u121 Z2544 121),Z6737,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3577,Z7181,Z3577,Z3577⟩⟩,⟨⟨Z629,Z5214,Z629,Z629⟩,⟨(R u1 Z1674 1),Z6100,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2722,Z6815,Z2722,Z2722⟩,⟨Z3801,(R Z7367 u31 31),Z3801,Z3801⟩⟩,⟨⟨(R (R Z808 u72 72) u112 112),(R Z5376 u90 90),(R (R Z808 u72 72) u112 112),(R (R Z808 u72 72) u112 112)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z6334,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6918 u18 18),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨Z4115,(R (R Z7527 u18 18) u28 28),Z4115,Z4115⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4583,Z7706,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1132 7),(R Z5667 u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2342,(R Z6580 u31 31),Z2342,Z2342⟩,⟨Z3424,(R Z7072 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u76 Z467 76),(R Z4979 u100 100),Z7831,(R u76 Z467 76)⟩,⟨Z1392,Z5977,Z1392,Z1392⟩,⟨Z2589,Z6756,Z2589,Z2589⟩,⟨Z3642,Z7223,Z3642,Z3642⟩⟩,⟨⟨(R Z678 u30 30),(R Z5252 u100 100),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1736,Z6172,Z1736,Z1736⟩,⟨(R u62 Z2777 62),(R (R Z6839 u28 28) u31 31),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3854,Z7417,Z3854,Z3854⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5408 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u57 Z2089 57),(R Z6378 u18 18),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3059 121),Z6942,(R u121 Z3059 121),(R u121 Z3059 121)⟩,⟨Z4247,(R Z7562 u18 18),Z4247,Z4247⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4300 u90 90),(R Z7599 u31 31),(R u1 Z14 1)⟩,⟨Z969,Z5468,Z969,Z969⟩,⟨Z2177,Z6433,Z2177,Z2177⟩,⟨(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),Z6975,(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z272 u38 38),Z4642,(R (R Z7739 u28 28) u31 31),(R Z272 u38 38)⟩,⟨(R u20 Z1193 20),(R Z5756 u107 107),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u48 Z2403 48),Z6694,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3501,(R Z7118 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u76 Z577 76),Z5019,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R (R Z1602 u93 93) u127 127),Z6022,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2647,Z6782,Z2647,Z2647⟩,⟨Z3713,Z7275,Z3713,Z3713⟩⟩,⟨⟨Z705,Z5305,Z705,Z705⟩,⟨Z1791,Z6234,Z1791,Z1791⟩,⟨(R (R u120 (R Z2926 u118 118) 120) u128 128),Z6862,(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R u120 (R Z2926 u118 118) 120) u128 128)⟩,⟨Z3883,Z7486,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4364,Z7621,(R u65 Z31 65)⟩,⟨Z1053,(R Z5590 u100 100),Z1053,Z1053⟩,⟨Z2210,Z6486,Z2210,Z2210⟩,⟨Z3322,(R Z7006 u31 31),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z328 71),(R Z4921 u90 90),(R Z7764 u28 28),(R u71 Z328 71)⟩,⟨(R u57 (R u29 Z1253 29) 57),(R Z5802 u107 107),(R u57 (R u29 Z1253 29) 57),(R u57 (R u29 Z1253 29) 57)⟩,⟨(R (R u48 (R Z2478 u40 40) 48) u64 64),(R Z6722 u31 31),(R (R u48 (R Z2478 u40 40) 48) u64 64),(R (R u48 (R Z2478 u40 40) 48) u64 64)⟩,⟨Z3534,Z7150,Z3534,Z3534⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z5196 u90 90) u100 100),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1649,(R Z6064 u28 28),Z1649,Z1649⟩,⟨(R u20 Z2676 20),(R Z6800 u18 18),(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3762,Z7324,Z3762,Z3762⟩⟩,⟨⟨(R u71 Z751 71),(R Z5347 u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1841 u40 40),Z6292,(R Z1841 u40 40),(R Z1841 u40 40)⟩,⟨(R u121 Z2957 121),(R Z6891 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R Z4088 u107 107),(R Z7510 u18 18),(R Z4088 u107 107),(R Z4088 u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4506 u100 100),Z7683,(R u65 Z68 65)⟩,⟨Z1108,Z5626,Z1108,Z1108⟩,⟨(R u76 Z2284 76),(R Z6542 u28 28),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3376,Z7035,Z3376,Z3376⟩⟩,⟨⟨(R u65 Z421 65),(R Z4947 u90 90),(R Z7794 u31 31),(R u65 Z421 65)⟩,⟨Z1372,Z5954,Z1372,Z1372⟩,⟨(R u121 Z2551 121),Z6742,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3593,Z7196,Z3593,Z3593⟩⟩,⟨⟨(R Z649 u93 93),Z5220,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u65 Z1694 65),Z6112,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2735,(R Z6819 u28 28),Z2735,Z2735⟩,⟨Z3809,Z7387,Z3809,Z3809⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z5382 u90 90) u107 107),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z6348,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6923 u31 31),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,⟨Z4196,(R (R Z7532 u18 18) u31 31),Z4196,Z4196⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4592 u107 107),Z7712,(R Z163 u12 12)⟩,⟨(R u7 Z1145 7),(R (R Z5674 u100 100) u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2347,Z6602,Z2347,Z2347⟩,⟨Z3441,Z7076,Z3441,Z3441⟩⟩,⟨⟨(R u76 Z479 76),Z4985,Z7851,(R u76 Z479 76)⟩,⟨(R u76 Z1430 76),Z5988,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2607 u118 118),Z6761,(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3649,Z7240,Z3649,Z3649⟩⟩,⟨⟨Z682,(R Z5268 u107 107),Z682,Z682⟩,⟨(R u102 Z1755 102),Z6188,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2825,(R Z6844 u28 28),Z2825,Z2825⟩,⟨Z3861,Z7436,Z3861,Z3861⟩⟩,⟨⟨(R Z915 u90 90),Z5433,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u121 Z2115 121),(R Z6394 u18 18),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3093 u28 28) u64 64),(R (R Z6949 u18 18) u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,⟨(R Z4263 u90 90),Z7572,(R Z4263 u90 90),(R Z4263 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4322 u100 100),(R Z7604 u31 31),(R u65 Z19 65)⟩,⟨(R u20 Z989 20),(R Z5476 u107 107),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z2186,Z6444,Z2186,Z2186⟩,⟨(R u126 Z3206 126),(R Z6983 u31 31),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u102 Z293 102),Z4675,(R Z7744 u28 28),(R u102 Z293 102)⟩,⟨(R Z1206 u56 56),Z5764,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u63 Z2413 63),Z6708,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3509,Z7126,Z3509,Z3509⟩⟩,⟨⟨(R u76 Z581 76),(R Z5025 u107 107),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1606,Z6032,Z1606,Z1606⟩,⟨Z2660,Z6786,Z2660,Z2660⟩,⟨Z3719,Z7294,Z3719,Z3719⟩⟩,⟨⟨(R u7 Z716 7),(R Z5317 u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1817 u103 103) u107 107),Z6245,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R u57 Z2945 57),Z6867,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3899,(R Z7493 u18 18),Z3899,Z3899⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4462,Z7629,(R u1 Z36 1)⟩,⟨(R Z1073 u93 93),(R Z5596 u100 100),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z2242,(R Z6500 u31 31),Z2242,Z2242⟩,⟨Z3328,Z7014,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z336 7),Z4929,(R Z7768 u28 28),(R u7 Z336 7)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5812 u107 107),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u57 Z2509 57),Z6727,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3564,Z7156,Z3564,Z3564⟩⟩,⟨⟨(R u76 Z597 76),(R Z5202 u90 90),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R Z1657 u128 128),Z6074,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u20 Z2686 20),(R Z6805 u18 18),(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z3776,Z7347,Z3776,Z3776⟩⟩,⟨⟨Z772,(R (R (R Z5354 u90 90) u100 100) u107 107),Z772,Z772⟩,⟨(R Z1893 u38 38),Z6304,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u121 Z2961 121),Z6897,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨Z4099,(R Z7515 u18 18),Z4099,Z4099⟩⟩⟩,⟨⟨⟨Z88,(R Z4555 u107 107),(R Z7691 u28 28),Z88⟩,⟨Z1116,Z5638,Z1116,Z1116⟩,⟨Z2310,(R Z6554 u28 28),Z2310,Z2310⟩,⟨Z3385,Z7057,Z3385,Z3385⟩⟩,⟨⟨(R u65 Z430 65),(R Z4954 u100 100),Z7806,(R u65 Z430 65)⟩,⟨Z1378,Z5962,Z1378,Z1378⟩,⟨Z2563,Z6747,Z2563,Z2563⟩,⟨Z3613,(R Z7204 u18 18),Z3613,Z3613⟩⟩,⟨⟨Z653,Z5239,Z653,Z653⟩,⟨(R u65 Z1701 65),(R Z6130 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2744 u61 61),Z6825,(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3825,(R (R Z7402 u18 18) u31 31),Z3825,Z3825⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5388 u90 90) u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1990 7),(R Z6356 u18 18),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6928,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,⟨Z4221,(R Z7542 u18 18),Z4221,Z4221⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4604 u107 107),Z7719,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1163 71),(R Z5681 u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u62 Z2358 62),Z6632,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3447,Z7095,Z3447,Z3447⟩⟩,⟨⟨Z493,(R Z4992 u100 100),Z493,Z493⟩,⟨(R (R (R (R u29 Z1469 29) u30 30) u31 31) u61 61),Z5998,(R (R (R (R u29 Z1469 29) u30 30) u31 31) u61 61),(R (R (R (R u29 Z1469 29) u30 30) u31 31) u61 61)⟩,⟨Z2613,(R Z6765 u18 18),Z2613,Z2613⟩,⟨Z3656,Z7246,Z3656,Z3656⟩⟩,⟨⟨Z687,Z5273,Z687,Z687⟩,⟨(R Z1762 u100 100),(R Z6200 u31 31),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u63 Z2840 63),(R Z6848 u31 31),(R u63 Z2840 63),(R u63 Z2840 63)⟩,⟨Z3866,(R Z7445 u28 28),Z3866,Z3866⟩⟩,⟨⟨(R u20 Z919 20),Z5438,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R u121 Z2128 121),Z6404,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3106,(R Z6957 u18 18),Z3106,Z3106⟩,⟨(R (R Z4268 u90 90) u100 100),Z7580,(R (R Z4268 u90 90) u100 100),(R (R Z4268 u90 90) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4334 u107 107),Z7610,(R u65 Z23 65)⟩,⟨(R (R u20 (R Z996 u18 18) 20) u28 28),Z5484,(R (R u20 (R Z996 u18 18) 20) u28 28),(R (R u20 (R Z996 u18 18) 20) u28 28)⟩,⟨Z2194,(R Z6456 u28 28),Z2194,Z2194⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),Z6990,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z306 7),Z4688,(R Z7748 u28 28),(R u7 Z306 7)⟩,⟨(R u120 Z1223 120),Z5777,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R (R (R (R Z2452 u103 103) u107 107) u112 112) u127 127),Z6714,(R (R (R (R Z2452 u103 103) u107 107) u112 112) u127 127),(R (R (R (R Z2452 u103 103) u107 107) u112 112) u127 127)⟩,⟨Z3519,(R Z7131 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u76 Z585 76),Z5032,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1633,Z6042,Z1633,Z1633⟩,⟨Z2664,Z6791,Z2664,Z2664⟩,⟨Z3735,Z7300,Z3735,Z3735⟩⟩,⟨⟨(R u71 Z736 71),(R Z5322 u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1826,(R Z6260 u31 31),Z1826,Z1826⟩,⟨(R u121 Z2949 121),Z6878,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z4056,(R Z7498 u18 18),Z4056,Z4056⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4478 u100 100) u107 107),(R (R Z7643 u28 28) u31 31),(R u1 Z42 1)⟩,⟨Z1079,Z5612,Z1079,Z1079⟩,⟨(R u48 Z2247 48),Z6510,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3351,Z7021,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z342 7),Z4935,(R Z7778 u31 31),(R u7 Z342 7)⟩,⟨Z1355,Z5830,Z1355,Z1355⟩,⟨(R u121 Z2535 121),Z6731,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3570,Z7170,Z3570,Z3570⟩⟩,⟨⟨(R u29 Z609 29),Z5209,(R u29 Z609 29),(R u29 Z609 29)⟩,⟨(R u1 Z1666 1),Z6088,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u120 Z2703 120),Z6810,(R u120 Z2703 120),(R u120 Z2703 120)⟩,⟨Z3783,(R Z7356 u28 28),Z3783,Z3783⟩⟩,⟨⟨(R u76 Z785 76),(R (R Z5359 u90 90) u100 100),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u102 Z1902 102),(R Z6316 u31 31),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6909,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨Z4104,(R (R (R Z7522 u18 18) u28 28) u31 31),Z4104,Z4104⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4570,(R Z7699 u31 31),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1126 u118 118),Z5648,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R Z2319 u61 61),(R Z6568 u28 28),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3412,Z7061,Z3412,Z3412⟩⟩,⟨⟨Z459,Z4960,Z7821,Z459⟩,⟨Z1388,Z5970,Z1388,Z1388⟩,⟨(R Z2582 u18 18),Z6751,(R Z2582 u18 18),(R Z2582 u18 18)⟩,⟨Z3618,(R Z7218 u31 31),Z3618,Z3618⟩⟩,⟨⟨Z663,Z5245,Z663,Z663⟩,⟨Z1714,Z6156,Z1714,Z1714⟩,⟨(R Z2767 u118 118),Z6831,(R Z2767 u118 118),(R Z2767 u118 118)⟩,⟨Z3837,(R Z7413 u28 28),Z3837,Z3837⟩⟩,⟨⟨(R u65 Z854 65),(R Z5395 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1996 7),(R (R Z6366 u18 18) u31 31),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3033 57),(R Z6937 u31 31),(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨Z4236,(R Z7550 u18 18),Z4236,Z4236⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4615 u107 107),Z7727,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1171 71),(R Z5693 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u126 Z2380 126),Z6650,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3454,Z7100,Z3454,Z3454⟩⟩,⟨⟨Z519,(R Z4997 u100 100),Z519,Z519⟩,⟨(R u126 Z1541 126),Z6005,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2625,(R Z6770 u31 31),Z2625,Z2625⟩,⟨Z3665,(R Z7255 u28 28),Z3665,Z3665⟩⟩,⟨⟨Z695,(R Z5283 u107 107),Z695,Z695⟩,⟨Z1770,Z6208,Z1770,Z1770⟩,⟨(R u120 Z2852 120),(R Z6853 u31 31),(R u120 Z2852 120),(R u120 Z2852 120)⟩,⟨Z3875,(R Z7455 u31 31),Z3875,Z3875⟩⟩,⟨⟨Z928,(R Z5446 u100 100),Z928,Z928⟩,⟨Z2151,(R Z6416 u31 31),Z2151,Z2151⟩,⟨(R Z3119 u128 128),(R Z6962 u31 31),(R Z3119 u128 128),(R Z3119 u128 128)⟩,⟨(R (R Z4279 u90 90) u107 107),(R Z7589 u28 28),(R (R Z4279 u90 90) u107 107),(R (R Z4279 u90 90) u107 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4294 u90 90),(R Z7595 u28 28),(R u1 Z10 1)⟩,⟨(R Z966 u84 84),(R Z5464 u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2164,Z6425,Z2164,Z2164⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6969,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z269 u38 38),Z4631,(R (R Z7735 u28 28) u31 31),(R Z269 u38 38)⟩,⟨Z1182,(R Z5703 u100 100),Z1182,Z1182⟩,⟨(R u126 (R u102 Z2394 102) 126),Z6668,(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,⟨Z3471,(R Z7108 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u76 Z574 76),Z5015,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1585,Z6016,Z1585,Z1585⟩,⟨Z2637,Z6776,Z2637,Z2637⟩,⟨Z3708,Z7266,Z3708,Z3708⟩⟩,⟨⟨Z702,Z5298,Z702,Z702⟩,⟨Z1788,Z6226,Z1788,Z1788⟩,⟨(R u120 Z2911 120),Z6859,(R u120 Z2911 120),(R u120 Z2911 120)⟩,⟨Z3880,Z7471,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4351,Z7616,(R u65 Z28 65)⟩,⟨(R u29 Z1032 29),Z5501,(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨Z2204,Z6472,Z2204,Z2204⟩,⟨Z3319,(R Z7000 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z324 71),Z4704,(R Z7755 u28 28),(R u71 Z324 71)⟩,⟨(R u57 Z1245 57),(R Z5791 u107 107),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u48 Z2467 48),Z6719,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3528,(R Z7143 u31 31),Z3528,Z3528⟩⟩,⟨⟨(R u76 Z590 76),Z5052,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1640,Z6056,Z1640,Z1640⟩,⟨(R u20 Z2670 20),(R (R Z6796 u18 18) u28 28),(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3758,(R (R Z7310 u18 18) u28 28),Z3758,Z3758⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5343 u90 90) u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1834,Z6281,Z1834,Z1834⟩,⟨(R u121 Z2954 121),(R Z6887 u18 18),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z4084,(R (R Z7503 u18 18) u31 31),Z4084,Z4084⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4494 u100 100),Z7665,(R u65 Z65 65)⟩,⟨Z1104,(R Z5620 u107 107),Z1104,Z1104⟩,⟨Z2256,Z6532,Z2256,Z2256⟩,⟨Z3372,Z7032,Z3372,Z3372⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4943 u90 90) u107 107),(R Z7791 u31 31),(R u1 Z402 1)⟩,⟨(R Z1365 u28 28),(R Z5898 u18 18),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 Z2547 121),(R Z6738 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3579,Z7182,Z3579,Z3579⟩⟩,⟨⟨Z632,Z5216,Z632,Z632⟩,⟨(R u1 Z1675 1),Z6104,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2723,Z6816,Z2723,Z2723⟩,⟨Z3803,(R Z7369 u31 31),Z3803,Z3803⟩⟩,⟨⟨Z811,(R Z5377 u90 90),Z811,Z811⟩,⟨(R u104 (R u102 Z1952 102) 104),Z6340,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6919,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨Z4116,(R (R Z7528 u18 18) u28 28),Z4116,Z4116⟩⟩⟩,⟨⟨⟨Z141,Z4584,Z7708,Z141⟩,⟨(R u7 Z1135 7),(R Z5668 u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2344,(R Z6592 u31 31),Z2344,Z2344⟩,⟨Z3425,(R Z7073 u31 31),Z3425,Z3425⟩⟩,⟨⟨(R u76 Z470 76),Z4981,Z7837,(R u76 Z470 76)⟩,⟨Z1393,Z5978,Z1393,Z1393⟩,⟨Z2590,Z6757,Z2590,Z2590⟩,⟨Z3644,Z7224,Z3644,Z3644⟩⟩,⟨⟨Z679,(R Z5253 u100 100),Z679,Z679⟩,⟨(R u102 Z1743 102),Z6176,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R u62 Z2781 62),(R Z6840 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3858,Z7419,Z3858,Z3858⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5410 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u57 Z2091 57),(R Z6380 u18 18),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R Z3069 u107 107) u127 127),Z6945,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩,⟨Z4248,(R Z7563 u18 18),Z4248,Z4248⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4306 u90 90),(R Z7601 u31 31),(R u1 Z15 1)⟩,⟨(R u20 Z976 20),Z5469,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z2180,Z6434,Z2180,Z2180⟩,⟨(R u126 Z3198 126),Z6976,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z290,Z4643,(R (R Z7740 u28 28) u31 31),Z290⟩,⟨(R u20 Z1194 20),(R Z5759 u107 107),(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨(R u63 (R u48 Z2404 48) 63),Z6696,(R u63 (R u48 Z2404 48) 63),(R u63 (R u48 Z2404 48) 63)⟩,⟨Z3503,Z7120,Z3503,Z3503⟩⟩,⟨⟨(R u76 Z578 76),(R Z5021 u107 107),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R (R Z1603 u93 93) u127 127),Z6024,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2648,(R Z6783 u28 28),Z2648,Z2648⟩,⟨Z3715,Z7276,Z3715,Z3715⟩⟩,⟨⟨(R u7 Z707 7),Z5308,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),Z6236,(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,⟨(R u57 Z2939 57),Z6863,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3884,(R Z7489 u18 18),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4424 u100 100),Z7622,(R u65 Z32 65)⟩,⟨Z1056,(R Z5592 u100 100),Z1056,Z1056⟩,⟨Z2212,Z6488,Z2212,Z2212⟩,⟨Z3323,(R Z7007 u31 31),Z3323,Z3323⟩⟩,⟨⟨(R u71 Z330 71),Z4922,(R Z7765 u28 28),(R u71 Z330 71)⟩,⟨(R u57 (R u29 Z1254 29) 57),(R Z5805 u107 107),(R u57 (R u29 Z1254 29) 57),(R u57 (R u29 Z1254 29) 57)⟩,⟨(R (R u48 (R Z2479 u40 40) 48) u64 64),Z6723,(R (R u48 (R Z2479 u40 40) 48) u64 64),(R (R u48 (R Z2479 u40 40) 48) u64 64)⟩,⟨Z3545,Z7152,Z3545,Z3545⟩⟩,⟨⟨(R u76 Z594 76),(R Z5198 u90 90),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R Z1654 u128 128),(R Z6066 u31 31),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2680,(R Z6802 u18 18),Z2680,Z2680⟩,⟨Z3763,Z7326,Z3763,Z3763⟩⟩,⟨⟨Z754,(R Z5348 u90 90),Z754,Z754⟩,⟨(R Z1843 u40 40),(R Z6294 u18 18),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u121 Z2958 121),(R Z6892 u31 31),(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨Z4090,(R (R Z7512 u18 18) u28 28),Z4090,Z4090⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4507 u100 100),(R (R Z7688 u28 28) u31 31),(R u65 Z69 65)⟩,⟨Z1110,Z5627,Z1110,Z1110⟩,⟨(R (R (R Z2289 u100 100) u107 107) u112 112),(R Z6544 u28 28),(R (R (R Z2289 u100 100) u107 107) u112 112),(R (R (R Z2289 u100 100) u107 107) u112 112)⟩,⟨Z3378,Z7036,Z3378,Z3378⟩⟩,⟨⟨(R u65 Z422 65),(R Z4948 u90 90),(R Z7796 u31 31),(R u65 Z422 65)⟩,⟨Z1373,Z5956,Z1373,Z1373⟩,⟨Z2556,Z6744,Z2556,Z2556⟩,⟨Z3594,Z7198,Z3594,Z3594⟩⟩,⟨⟨(R Z650 u93 93),(R Z5235 u100 100),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u65 Z1695 65),(R Z6116 u18 18),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2740 u61 61),(R Z6820 u31 31),(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3811,(R Z7398 u18 18),Z3811,Z3811⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5384 u90 90) u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z6350 u18 18),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u57 Z3020 57),Z6924,(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨Z4216,(R (R Z7533 u18 18) u31 31),Z4216,Z4216⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),(R Z4600 u107 107),Z7714,(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨(R u7 Z1148 7),(R (R Z5675 u100 100) u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2348,Z6614,Z2348,Z2348⟩,⟨Z3443,Z7078,Z3443,Z3443⟩⟩,⟨⟨(R u76 Z481 76),Z4986,Z7852,(R u76 Z481 76)⟩,⟨(R u76 Z1439 76),(R Z5990 u28 28),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2608 u118 118),Z6762,(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3651,Z7241,Z3651,Z3651⟩⟩,⟨⟨Z683,Z5269,Z683,Z683⟩,⟨(R u102 Z1756 102),Z6192,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u63 Z2836 63),(R Z6845 u28 28),(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨Z3862,Z7437,Z3862,Z3862⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5434 u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u121 Z2117 121),(R Z6396 u18 18),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3094 u28 28) u64 64),(R (R Z6950 u18 18) u31 31),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,⟨(R Z4264 u90 90),Z7577,(R Z4264 u90 90),(R Z4264 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4324 u100 100),Z7605,(R u65 Z20 65)⟩,⟨(R (R u20 (R Z991 u18 18) 20) u28 28),(R Z5477 u107 107),(R (R u20 (R Z991 u18 18) 20) u28 28),(R (R u20 (R Z991 u18 18) 20) u28 28)⟩,⟨Z2187,Z6446,Z2187,Z2187⟩,⟨(R u126 Z3209 126),Z6984,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z294 u72 72),Z4676,(R Z7745 u28 28),(R Z294 u72 72)⟩,⟨Z1210,Z5766,Z1210,Z1210⟩,⟨(R (R (R (R Z2448 u103 103) u107 107) u112 112) u127 127),Z6710,(R (R (R (R Z2448 u103 103) u107 107) u112 112) u127 127),(R (R (R (R Z2448 u103 103) u107 107) u112 112) u127 127)⟩,⟨Z3512,Z7127,Z3512,Z3512⟩⟩,⟨⟨(R u76 Z582 76),(R Z5027 u107 107),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),Z6036,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,⟨Z2661,Z6787,Z2661,Z2661⟩,⟨Z3722,(R Z7297 u28 28),Z3722,Z3722⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5318 u90 90) u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1820,Z6248,Z1820,Z1820⟩,⟨(R u57 Z2946 57),Z6868,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z3939 u107 107),(R Z7494 u18 18),(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4464,Z7630,(R u1 Z37 1)⟩,⟨(R Z1074 u93 93),(R Z5608 u107 107),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u48 Z2243 48),Z6502,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3333,Z7016,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z337 7),Z4931,(R Z7769 u31 31),(R u7 Z337 7)⟩,⟨(R (R (R Z1310 u18 18) u28 28) u30 30),Z5823,(R (R (R Z1310 u18 18) u28 28) u30 30),(R (R (R Z1310 u18 18) u28 28) u30 30)⟩,⟨(R u57 Z2512 57),Z6728,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3566,Z7161,Z3566,Z3566⟩⟩,⟨⟨(R u76 Z598 76),(R Z5203 u90 90),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R Z1658 u128 128),Z6076,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u120 Z2693 120),Z6807,(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3778,(R (R Z7353 u28 28) u31 31),Z3778,Z3778⟩⟩,⟨⟨(R u48 Z773 48),(R (R Z5355 u90 90) u100 100),(R u48 Z773 48),(R u48 Z773 48)⟩,⟨(R Z1894 u38 38),Z6308,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u121 Z2962 121),Z6899,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨Z4100,(R Z7516 u18 18),Z4100,Z4100⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4556 u107 107),(R Z7693 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1119,Z5639,Z1119,Z1119⟩,⟨Z2313,(R Z6560 u28 28),Z2313,Z2313⟩,⟨Z3386,(R Z7058 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u65 Z431 65),Z4956,Z7813,(R u65 Z431 65)⟩,⟨Z1379,Z5964,Z1379,Z1379⟩,⟨Z2566,Z6748,Z2566,Z2566⟩,⟨Z3614,(R (R Z7205 u18 18) u28 28),Z3614,Z3614⟩⟩,⟨⟨Z654,Z5241,Z654,Z654⟩,⟨(R u65 Z1704 65),(R Z6136 u31 31),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2761,Z6826,Z2761,Z2761⟩,⟨Z3830,(R Z7404 u18 18),Z3830,Z3830⟩⟩,⟨⟨(R u65 Z849 65),(R Z5391 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1992 7),(R Z6360 u18 18),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6929,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,⟨Z4224,(R Z7544 u18 18),Z4224,Z4224⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4607 u107 107),Z7720,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1165 71),(R Z5682 u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u62 (R u48 Z2360 48) 62),Z6638,(R u62 (R u48 Z2360 48) 62),(R u62 (R u48 Z2360 48) 62)⟩,⟨Z3449,Z7096,Z3449,Z3449⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4993 u100 100) u107 107),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R (R (R u29 Z1470 29) u30 30) u31 31) u61 61),Z6000,(R (R (R (R u29 Z1470 29) u30 30) u31 31) u61 61),(R (R (R (R u29 Z1470 29) u30 30) u31 31) u61 61)⟩,⟨Z2619,Z6766,Z2619,Z2619⟩,⟨Z3658,(R Z7250 u28 28),Z3658,Z3658⟩⟩,⟨⟨Z690,Z5275,Z690,Z690⟩,⟨Z1765,Z6202,Z1765,Z1765⟩,⟨(R u63 Z2842 63),(R Z6849 u31 31),(R u63 Z2842 63),(R u63 Z2842 63)⟩,⟨Z3868,(R Z7446 u28 28),Z3868,Z3868⟩⟩,⟨⟨(R u20 Z922 20),Z5441,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R Z2131 u107 107),Z6408,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3107,Z6959,Z3107,Z3107⟩,⟨(R Z4274 u90 90),Z7582,(R Z4274 u90 90),(R Z4274 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4336 u107 107),Z7611,(R u65 Z24 65)⟩,⟨Z1023,Z5486,Z1023,Z1023⟩,⟨Z2196,(R Z6460 u31 31),Z2196,Z2196⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R Z6993 u28 28),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z308 7),Z4695,(R Z7750 u28 28),(R u7 Z308 7)⟩,⟨(R (R Z1229 u72 72) u84 84),Z5779,(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨(R (R (R Z2453 u103 103) u107 107) u127 127),Z6715,(R (R (R Z2453 u103 103) u107 107) u127 127),(R (R (R Z2453 u103 103) u107 107) u127 127)⟩,⟨Z3521,(R Z7134 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u76 Z586 76),Z5034,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1634,Z6044,Z1634,Z1634⟩,⟨Z2665,Z6792,Z2665,Z2665⟩,⟨Z3737,Z7301,Z3737,Z3737⟩⟩,⟨⟨(R u71 Z739 71),(R Z5323 u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1827,Z6262,Z1827,Z1827⟩,⟨(R u121 Z2950 121),Z6879,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R Z4060 u90 90),(R Z7499 u18 18),(R Z4060 u90 90),(R Z4060 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4480 u100 100) u107 107),(R Z7646 u28 28),(R u1 Z44 1)⟩,⟨Z1080,Z5613,Z1080,Z1080⟩,⟨(R u48 Z2248 48),Z6512,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3352,Z7024,Z3352,Z3352⟩⟩,⟨⟨Z387,(R Z4937 u90 90),(R Z7779 u31 31),Z387⟩,⟨Z1361,Z5833,Z1361,Z1361⟩,⟨(R u121 Z2538 121),Z6732,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3572,Z7172,Z3572,Z3572⟩⟩,⟨⟨(R u29 Z615 29),(R Z5210 u100 100),(R u29 Z615 29),(R u29 Z615 29)⟩,⟨(R u1 Z1668 1),Z6092,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R Z2716 u84 84) u100 100),Z6811,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,⟨Z3784,(R Z7359 u28 28),Z3784,Z3784⟩⟩,⟨⟨Z787,(R (R Z5361 u90 90) u100 100),Z787,Z787⟩,⟨(R u102 Z1903 102),Z6320,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6911,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,⟨Z4107,(R (R Z7523 u18 18) u28 28),Z4107,Z4107⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4571,(R Z7701 u31 31),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1127 u118 118),(R (R Z5663 u100 100) u107 107),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R Z2320 u61 61),(R Z6570 u31 31),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3413,Z7062,Z3413,Z3413⟩⟩,⟨⟨(R Z461 u12 12),Z4961,Z7822,(R Z461 u12 12)⟩,⟨Z1389,Z5972,Z1389,Z1389⟩,⟨(R Z2584 u18 18),Z6752,(R Z2584 u18 18),(R Z2584 u18 18)⟩,⟨Z3619,Z7219,Z3619,Z3619⟩⟩,⟨⟨(R Z675 u30 30),(R Z5248 u100 100),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1726,Z6160,Z1726,Z1726⟩,⟨(R Z2769 u118 118),Z6832,(R Z2769 u118 118),(R Z2769 u118 118)⟩,⟨Z3839,(R Z7414 u31 31),Z3839,Z3839⟩⟩,⟨⟨(R u65 Z856 65),(R Z5403 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1997 7),(R (R Z6368 u18 18) u31 31),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3034 57),Z6938,(R u57 Z3034 57),(R u57 Z3034 57)⟩,⟨Z4238,(R Z7553 u18 18),Z4238,Z4238⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4616 u107 107),Z7728,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1172 71),(R Z5694 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u126 (R u102 Z2382 102) 126),Z6652,(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3456,Z7101,Z3456,Z3456⟩⟩,⟨⟨(R u76 Z522 76),(R Z4998 u100 100),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u126 Z1542 126),Z6006,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2630,Z6771,Z2630,Z2630⟩,⟨Z3666,(R Z7258 u31 31),Z3666,Z3666⟩⟩,⟨⟨Z696,Z5286,Z696,Z696⟩,⟨Z1773,Z6212,Z1773,Z1773⟩,⟨(R u120 Z2855 120),(R Z6854 u31 31),(R u120 Z2855 120),(R u120 Z2855 120)⟩,⟨Z3876,(R Z7459 u31 31),Z3876,Z3876⟩⟩,⟨⟨Z943,(R Z5448 u100 100),Z943,Z943⟩,⟨Z2157,Z6418,Z2157,Z2157⟩,⟨(R Z3120 u128 128),Z6963,(R Z3120 u128 128),(R Z3120 u128 128)⟩,⟨(R Z4282 u90 90),(R Z7590 u28 28),(R Z4282 u90 90),(R Z4282 u90 90)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36927 ok36927)
