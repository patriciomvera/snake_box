import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s32469 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1116978478823964700) (lf 1071957875511640072) (lf 155653)) (node (lf 125905692565637) (lf 94568469331996) (lf 882806693846089776) (lf 125905692565637)) (node (lf 8634004080183119200394) (lf 1144039658134208564) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9224444023324234301610) (lf 1130493675819008012) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1138699) (lf 136348502523956) (lf 792710506539778060) (lf 1138699)) (node (lf 7449468967) (lf 14630469684) (lf 936856480941473860) (lf 7449468967)) (node (lf 941365585509941392) (lf 1144042956669141046) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8121147447) (lf 137999044624410) (lf 8121147447) (lf 8121147447))) (node (node (lf 10403094675) (lf 1144026463994478603) (lf 8560145015501272629268) (lf 10403094675)) (node (lf 864795044787617948) (lf 139652607492186) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 51683154083914) (lf 9150503904843137646664) (lf 51683154083914) (lf 51683154083914)) (node (lf 1153061709118619838) (lf 1103489672657010736) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 15944663597068) (lf 15704342552) (lf 8781623039076013375510) (lf 15944663597068)) (node (lf 125907840344261) (lf 8486511174787770613804) (lf 125907840344261) (lf 125907840344261)) (node (lf 130307766132933) (lf 8486511200076538052698) (lf 130307766132933) (lf 130307766132933)) (node (lf 3178821) (lf 1130531063778312272) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1597575) (lf 13691347020) (lf 1044909887320735752) (lf 1597575)) (node (lf 126455045701766) (lf 900805692213329948) (lf 1044931877553094704) (lf 126455045701766)) (node (lf 130306155323595) (lf 1144016568389681206) (lf 130306155323595) (lf 130306155323595)) (node (lf 69826438291535) (lf 1103509461450686476) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 95118293082253) (lf 136348502523958) (lf 972854491232124940) (lf 95118293082253)) (node (lf 3959857203) (lf 15704342582) (lf 1071971067906211920) (lf 3959857203)) (node (lf 46734814781461) (lf 8486484160886587736122) (lf 46734814781461) (lf 46734814781461)) (node (lf 141303956300009) (lf 134701180829732) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 46732801122309) (lf 1053962166686400523) (lf 7010456384819777716246) (lf 46732801122309)) (node (lf 1144019871287689374) (lf 94561624293420) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1008927827197264028) (lf 9371954905720602493000) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3293443) (lf 134703329247300) (lf 3293443) (lf 3293443))) (node (node (lf 4228112411) (lf 139646432870424) (lf 855768597904474138) (lf 4228112411)) (node (lf 57729259987013) (lf 126450682740788) (lf 57729259987013) (lf 57729259987013)) (node (lf 4353927054535982596166) (lf 8634112177562782056544) (lf 4353927054535982596166) (lf 4353927054535982596166)) (node (lf 3228009) (lf 828739306377019400) (lf 3228009) (lf 3228009)))) (node (node (node (lf 2483200005) (lf 17046683659) (lf 675616914617319436) (lf 2483200005)) (node (lf 26941055131685) (lf 8633995046589074866204) (lf 107764488323140) (lf 26941055131685)) (node (lf 8707854107422429315212) (lf 1144024264971190326) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7382827056) (lf 137998641971220) (lf 7382827056) (lf 7382827056))) (node (node (lf 1302673) (lf 1144016568994218042) (lf 7674521155976508391444) (lf 1302673)) (node (lf 531458844581576726) (lf 125357211287616) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 531476438982475846) (lf 8486421113790339317824) (lf 531476438982475846) (lf 531476438982475846)) (node (lf 2056427) (lf 1130507971215212582) (lf 2056427) (lf 2056427))) (node (node (lf 86871553228934) (lf 1144037459110920203) (lf 765694404723032086) (lf 86871553228934)) (node (lf 12953559217) (lf 1008900880973873196) (lf 12953559217) (lf 12953559217)) (node (lf 6510329944) (lf 8634058123372137234508) (lf 6510329944) (lf 6510329944)) (node (lf 3244303) (lf 1103509464806129726) (lf 3244303) (lf 3244303))) (node (node (lf 15101075613) (lf 918844280247222296) (lf 101166076182564) (lf 15101075613)) (node (lf 57729796874249) (lf 109956800512052) (lf 57729796874249) (lf 57729796874249)) (node (lf 66527500755017) (lf 1130485978969063432) (lf 66527500755017) (lf 66527500755017)) (node (lf 94567060045848) (lf 7231799291609604079624) (lf 94567060045848) (lf 94567060045848)))) (node (node (node (lf 581639) (lf 1026915282369413164) (lf 8560027917512914272268) (lf 581639)) (node (lf 103915460010125) (lf 105564659515436) (lf 1044953873154637912) (lf 103915460010125)) (node (lf 1712209) (lf 1026940568519524406) (lf 1712209) (lf 1712209)) (node (lf 2023651) (lf 1130511268676403222) (lf 2023651) (lf 2023651))) (node (node (lf 1187981) (lf 1008916274136809479) (lf 828759098391920660) (lf 1187981)) (node (lf 32438948806682) (lf 126457528238156) (lf 32438948806682) (lf 32438948806682)) (node (lf 66526426865737) (lf 8634085138372831739968) (lf 66526426865737) (lf 66526426865737)) (node (lf 1810621) (lf 1103478677137915946) (lf 1810621) (lf 1810621))) (node (node (lf 120407194837147) (lf 1026906483658555416) (lf 7969849206241004863510) (lf 120407194837147)) (node (lf 42336097181763) (lf 9371846803936382615596) (lf 42336097181763) (lf 42336097181763)) (node (lf 15504023779) (lf 1117012562409111636) (lf 15504023779) (lf 15504023779)) (node (lf 3162407) (lf 134704670638150) (lf 3162407) (lf 3162407))) (node (node (lf 12013838499) (lf 136347495596056) (lf 936839987327451174) (lf 12013838499)) (node (lf 1663051) (lf 125351037141044) (lf 1663051) (lf 1663051)) (node (lf 61030076801067) (lf 137997836664840) (lf 61030076801067) (lf 61030076801067)) (node (lf 125353654517784) (lf 8560036922513145774088) (lf 125353654517784) (lf 125353654517784))))) (node (node (node (node (lf 286739) (lf 1105972) (lf 7969876220142187741192) (lf 286739)) (node (lf 125355399856260) (lf 123155772080156) (lf 101166881685552) (lf 125355399856260)) (node (lf 1679437) (lf 1117021358502264884) (lf 1679437) (lf 1679437)) (node (lf 15906726093) (lf 1103478675124649996) (lf 15906726093) (lf 15906726093))) (node (node (lf 614411) (lf 139646432870411) (lf 909828289194442764) (lf 614411)) (node (lf 4362477613) (lf 15704342580) (lf 1044946171204288582) (lf 4362477613)) (node (lf 1728595) (lf 8265006138411358617658) (lf 1728595) (lf 1728595)) (node (lf 974951) (lf 137999044821018) (lf 974951) (lf 974951))) (node (node (lf 12013723795) (lf 123151745449995) (lf 7969876226739257507860) (lf 12013723795)) (node (lf 69823350956087) (lf 136354475212896) (lf 69823350956087) (lf 69823350956087)) (node (lf 120410684874907) (lf 1026930672914825288) (lf 120410684874907) (lf 120410684874907)) (node (lf 17249067233) (lf 1103492971191943216) (lf 17249067233) (lf 17249067233))) (node (node (lf 14832345243) (lf 900814488306286616) (lf 828755800259641370) (lf 14832345243)) (node (lf 1026932878649893058) (lf 9150611975841031946284) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 9003056068993060733092) (lf 8634103167064992415834) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3211591) (lf 138003205570648) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1335443) (lf 14630871130) (lf 828743704692031500) (lf 1335443)) (node (lf 90068884478223274941366282) (lf 1144000075715215388) (lf 8781623053369664536624) (lf 90068884478223274941366282)) (node (lf 112713566560397) (lf 981890277923356726) (lf 112713566560397) (lf 112713566560397)) (node (lf 140203773452495) (lf 1103472078591655956) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 112710479093893) (lf 918836587893719098) (lf 909804096851623948) (lf 112710479093893)) (node (lf 12550824099) (lf 109963645616186) (lf 8781695132953935151192) (lf 12550824099)) (node (lf 46734747664404) (lf 8634112156672061128762) (lf 46734747664404) (lf 46734747664404)) (node (lf 136905775456441) (lf 1130517866685792292) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10470203538) (lf 1144034161180262490) (lf 693636812295585814) (lf 10470203538)) (node (lf 4362584112) (lf 981879282806980652) (lf 4362584112) (lf 4362584112)) (node (lf 53332690034719) (lf 9150639012831959007304) (lf 53332690034719) (lf 53332690034719)) (node (lf 3178761) (lf 134704671424600) (lf 3178761) (lf 3178761))) (node (node (lf 6375858207) (lf 112155286749208) (lf 7674755346455666966554) (lf 6375858207)) (node (lf 44535120453641) (lf 1026922976333217844) (lf 44535120453641) (lf 44535120453641)) (node (lf 1108016365787996386) (lf 9372063005305799114848) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3187075) (lf 7969624018563054534664) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074084997) (lf 94567060127788) (lf 8781325796003048243212) (lf 11074084997)) (node (lf 26391299309604) (lf 1116978477548601372) (lf 114361557975110) (lf 26391299309604)) (node (lf 5436465223) (lf 1026932871938015286) (lf 5436465223) (lf 5436465223)) (node (lf 974931) (lf 137998642167828) (lf 974931) (lf 974931))) (node (node (lf 1302663) (lf 105562176651328) (lf 693635711173345300) (lf 1302663)) (node (lf 16644571321) (lf 139650862661696) (lf 16644571321) (lf 16644571321)) (node (lf 5973385289) (lf 981890277923520576) (lf 5973385289) (lf 5973385289)) (node (lf 2056429) (lf 1103492970520854566) (lf 2056429) (lf 2056429))) (node (node (lf 48929945329673) (lf 1144039658134208523) (lf 792716002487304214) (lf 48929945329673)) (node (lf 17248559281) (lf 7527109346167288709164) (lf 17248559281) (lf 17248559281)) (node (lf 15101305041) (lf 9150593979034708475980) (lf 15101305041) (lf 15101305041)) (node (lf 3277077) (lf 138001863196740) (lf 3277077) (lf 3277077))) (node (node (lf 123158188507292) (lf 1053952271081603096) (lf 855774093852000292) (lf 123158188507292)) (node (lf 114912455598217) (lf 1053952271081603124) (lf 114912455598217) (lf 114912455598217)) (node (lf 13282196222757368004680) (lf 1103473177297993736) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 9060139032) (lf 675614717204676616) (lf 9060139032) (lf 9060139032)))) (node (node (node (lf 1122313) (lf 105557411659787) (lf 7453232280287582666764) (lf 1122313)) (node (lf 8707655931444491223180) (lf 123156845821996) (lf 1071984267011932264) (lf 8707655931444491223180)) (node (lf 5436448841) (lf 1144034160575987766) (lf 5436448841) (lf 5436448841)) (node (lf 2056403) (lf 1130517865746268182) (lf 2056403) (lf 2056403))) (node (node (lf 11879456905) (lf 1026930675263766600) (lf 7674638249566820237332) (lf 11879456905)) (node (lf 102816351084699) (lf 14630469716) (lf 102816351084699) (lf 102816351084699)) (node (lf 66526963769369) (lf 8634112159970596012096) (lf 66526963769369) (lf 66526963769369)) (node (lf 69826975227967) (lf 1130507971483648042) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 120409073901723) (lf 11543085080) (lf 7969876227838769135638) (lf 120409073901723)) (node (lf 46734412161093) (lf 9150503889449974857772) (lf 46734412161093) (lf 46734412161093)) (node (lf 15772475619) (lf 1053965465221333076) (lf 15772475619) (lf 15772475619)) (node (lf 3309863) (lf 138004279394374) (lf 3309863) (lf 3309863))) (node (node (lf 15235080355) (lf 1117012562409111576) (lf 8781587019075087368230) (lf 15235080355)) (node (lf 99739700883462732043010058) (lf 139646433132596) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 60480320978986) (lf 1130517864806744072) (lf 60480320978986) (lf 60480320978986)) (node (lf 10469212171) (lf 8560054936911655288840) (lf 10469212171) (lf 10469212171))))) (node (node (node (node (lf 1106053) (lf 1138742) (lf 972852292208869384) (lf 1106053)) (node (lf 10846928735012479320070) (lf 136349911810076) (lf 7453340386469849055280) (lf 10846928735012479320070)) (node (lf 44535388872717) (lf 900822184887795766) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906480301) (lf 134699570216972) (lf 15906480301) (lf 15906480301))) (node (node (lf 1663115) (lf 109955995058183) (lf 1044936278015803404) (lf 1663115)) (node (lf 106114751766673) (lf 12885426230) (lf 1071971067906097222) (lf 106114751766673)) (node (lf 5704933395) (lf 8486403096093294919738) (lf 5704933395) (lf 5704933395)) (node (lf 16712130791) (lf 1103475378200330276) (lf 16712130791) (lf 16712130791))) (node (node (lf 7748434236364146507923) (lf 136348502523988) (lf 1044916484390305812) (lf 7748434236364146507923)) (node (lf 96114251527134608588390430) (lf 136354743648356) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 9224362949183415074970) (lf 1144024264971288648) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 17248821441) (lf 1103500667773452336) (lf 17248821441) (lf 17248821441))) (node (node (lf 10537312397) (lf 1008900880973791256) (lf 765696605356900378) (lf 10537312397)) (node (lf 1026932878448541828) (lf 9150638997438796218412) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 61029942616163) (lf 9150621008329054142554) (lf 61029942616163) (lf 61029942616163)) (node (lf 3162443) (lf 134705744511070) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1089541) (lf 15436144742) (lf 7674512144379207122956) (lf 1089541)) (node (lf 129205167038635) (lf 1035913683047727132) (lf 972881985465417790) (lf 129205167038635)) (node (lf 114912724033677) (lf 918844280247222326) (lf 114912724033677) (lf 114912724033677)) (node (lf 139654017663182) (lf 1130496974890811412) (lf 139654017663182) (lf 139654017663182))) (node (node (lf 7526974222789667537028) (lf 981886979388424203) (lf 936825694615896076) (lf 7526974222789667537028)) (node (lf 3557179412) (lf 126456320278586) (lf 3557179412) (lf 3557179412)) (node (lf 7986733145) (lf 900825484228100160) (lf 7986733145) (lf 7986733145)) (node (lf 141303956054201) (lf 1103509463061299236) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1237015) (lf 1026943869671735392) (lf 738672806958759958) (lf 1237015)) (node (lf 12953575613) (lf 1053936877918650412) (lf 12953575613) (lf 12953575613)) (node (lf 69825498701855) (lf 1008918473160163404) (lf 69825498701855) (lf 69825498701855)) (node (lf 3326217) (lf 138004682702958) (lf 3326217) (lf 3326217))) (node (node (lf 10671579287) (lf 126450682740760) (lf 8781587012478017601562) (lf 10671579287)) (node (lf 48933703852101) (lf 105558753935412) (lf 48933703852101) (lf 48933703852101)) (node (lf 1108016365787996326) (lf 9150639029324633423974) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 9060139019) (lf 828743704423596040) (lf 9060139019) (lf 9060139019)))) (node (node (node (lf 13221601413) (lf 918828887084204043) (lf 7010456379322219577356) (lf 13221601413)) (node (lf 97318390292645) (lf 9150611967044938924060) (lf 130854232637510) (lf 97318390292645)) (node (lf 7449731147) (lf 1144026463994478646) (lf 7449731147) (lf 7449731147)) (node (lf 679987) (lf 1130488178931875862) (lf 679987) (lf 679987))) (node (node (lf 1187857) (lf 981890277923356683) (lf 828752501322055700) (lf 1187857)) (node (lf 1531963) (lf 125357748158536) (lf 1531963) (lf 1531963)) (node (lf 8120967257) (lf 1116998268757901376) (lf 8120967257) (lf 8120967257)) (node (lf 2105581) (lf 1103500667102363686) (lf 2105581) (lf 2105581))) (node (node (lf 50031738740763) (lf 1144040757645852683) (lf 882806692101259286) (lf 50031738740763)) (node (lf 5033746499) (lf 7527136367765052981292) (lf 5033746499) (lf 5033746499)) (node (lf 1153045214430691536) (lf 9150621000632472748108) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3293463) (lf 138001863393348) (lf 3293463) (lf 3293463))) (node (node (lf 1335331) (lf 1008918473160097816) (lf 972867685774458916) (lf 1335331)) (node (lf 128107668971721) (lf 981896874993221684) (lf 128107668971721) (lf 128107668971721)) (node (lf 136904835899593) (lf 1130500272620437512) (lf 136904835899593) (lf 136904835899593)) (node (lf 105562444922904) (lf 6272631650169745866760) (lf 105562444922904) (lf 105562444922904)))) (node (node (node (lf 79791760533807327459983364) (lf 5637570571) (lf 828755799320117260) (lf 79791760533807327459983364)) (node (lf 3288719403) (lf 136350985551916) (lf 1044939574134489150) (lf 3288719403)) (node (lf 114912858317001) (lf 1144037459110920246) (lf 114912858317001) (lf 114912858317001)) (node (lf 1728691) (lf 1103509462121775126) (lf 1728691) (lf 1728691))) (node (node (lf 14027202705) (lf 1117002667811340360) (lf 101165002440724) (lf 14027202705)) (node (lf 9224218816401005428890) (lf 15704342612) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 16644833497) (lf 9371999937318829768768) (lf 16644833497) (lf 16644833497)) (node (lf 69826908110910) (lf 1130517867088445482) (lf 69826908110910) (lf 69826908110910))) (node (node (lf 8043618172539944263818) (lf 12885426200) (lf 972859988790263830) (lf 8043618172539944263818)) (node (lf 55531042086981) (lf 1053936877918912556) (lf 55531042086981) (lf 55531042086981)) (node (lf 8634112179769926238370) (lf 1117018059967332436) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3309867) (lf 1130517869235929162) (lf 3309867) (lf 3309867))) (node (node (lf 29140078338083) (lf 1053965465221333016) (lf 8560081977201117233194) (lf 29140078338083)) (node (lf 129206509478091) (lf 1053962166686400564) (lf 129206509478091) (lf 129206509478091)) (node (lf 131407546245291) (lf 137997836861448) (lf 131407546245291) (lf 131407546245291)) (node (lf 85771235524636) (lf 855785093397463048) (lf 85771235524636) (lf 85771235524636))))) (node (node (node (node (lf 1597573) (lf 12886040640) (lf 7969930263337716285448) (lf 1597573)) (node (lf 88859811120685952352403462) (lf 8633850931400998748188) (lf 7969876242132420296752) (lf 88859811120685952352403462)) (node (lf 42336164282380) (lf 1008908577555300406) (lf 42336164282380) (lf 42336164282380)) (node (lf 8523735147) (lf 1103496267310956556) (lf 8523735147) (lf 8523735147))) (node (node (lf 80999653353768227677749252) (lf 9328820278) (lf 7674701295563557027852) (lf 80999653353768227677749252)) (node (lf 105564995944592) (lf 14630469686) (lf 1071984262045827142) (lf 105564995944592)) (node (lf 6107586579) (lf 9371864826031473524794) (lf 6107586579) (lf 6107586579)) (node (lf 66528373178456) (lf 134702523777060) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 29139004497941) (lf 1008926169741606923) (lf 8560226080294565445652) (lf 29139004497941)) (node (lf 140200686117023) (lf 139653412798566) (lf 140200686117023) (lf 140200686117023)) (node (lf 14832853149) (lf 9371927884122838220872) (lf 14832853149) (lf 14832853149)) (node (lf 3195139) (lf 1103509463866605616) (lf 3195139) (lf 3195139))) (node (node (lf 14832345229) (lf 125351036878872) (lf 101165405093914) (lf 14832345229)) (node (lf 98531217785703672605851654) (lf 109955995058228) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61029808365639) (lf 9372063002007264231514) (lf 61029808365639) (lf 61029808365639)) (node (lf 3178833) (lf 6051162634893771505672) (lf 3178833) (lf 3178833)))) (node (node (node (lf 4630585349) (lf 16644104312) (lf 6272568601973985820684) (lf 4630585349)) (node (lf 1053944578930204810) (lf 864776895999770652) (lf 107764488126532) (lf 1053944578930204810)) (node (lf 8707854109071898132676) (lf 1026930672914726966) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449944113) (lf 138001058529300) (lf 7449944113) (lf 7449944113))) (node (node (lf 647215) (lf 1035930177937129530) (lf 1071933684510867468) (lf 647215)) (node (lf 34638307680279) (lf 112163071557696) (lf 34638307680279) (lf 34638307680279)) (node (lf 6376022087) (lf 918839882737614912) (lf 6376022087) (lf 6376022087)) (node (lf 9445854497302812229816) (lf 1130496976098770982) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 86871553228934) (lf 1053965467436007520) (lf 747680006213517334) (lf 86871553228934)) (node (lf 141300197744817) (lf 900814488306368556) (lf 141300197744817) (lf 141300197744817)) (node (lf 8523604047) (lf 1144026463994544204) (lf 8523604047) (lf 8523604047)) (node (lf 3293453) (lf 138001460543550) (lf 3293453) (lf 3293453))) (node (node (lf 15100797085) (lf 981886979388424216) (lf 765702101304426532) (lf 15100797085)) (node (lf 48933166948361) (lf 1053947873035026484) (lf 48933166948361) (lf 48933166948361)) (node (lf 66527500755045) (lf 1103458883646619656) (lf 66527500755045) (lf 66527500755045)) (node (lf 196615) (lf 7969660047360073564168) (lf 196615) (lf 196615)))) (node (node (node (lf 1105927) (lf 981879282806915083) (lf 693631314737446924) (lf 1105927)) (node (lf 130303739125901) (lf 9371999917527620468764) (lf 114361558089808) (lf 130303739125901)) (node (lf 14027448523) (lf 128649974677558) (lf 14027448523) (lf 14027448523)) (node (lf 2007267) (lf 1130500273559961622) (lf 2007267) (lf 2007267))) (node (node (lf 3288473609) (lf 1026926277485690944) (lf 8560036929110215540756) (lf 3288473609)) (node (lf 32439015923739) (lf 13690896460) (lf 32439015923739) (lf 32439015923739)) (node (lf 8120901657) (lf 8486484164185122619456) (lf 8120901657) (lf 8120901657)) (node (lf 2007261) (lf 1103509463195516966) (lf 2007261) (lf 2007261))) (node (node (lf 85232590957989897477251082) (lf 774704900767711256) (lf 101165136855062) (lf 85232590957989897477251082)) (node (lf 15235326147) (lf 900814489111822380) (lf 15235326147) (lf 15235326147)) (node (lf 6778806339) (lf 9372062994310682837068) (lf 6778806339) (lf 6778806339)) (node (lf 3277083) (lf 134703730999366) (lf 3277083) (lf 3277083))) (node (node (lf 3422904355) (lf 123151745450008) (lf 972878685722574886) (lf 3422904355)) (node (lf 972891882211803272) (lf 1117004865827602484) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 136355080093896) (lf 1130507969201946632) (lf 136355080093896) (lf 136355080093896)) (node (lf 9328820248) (lf 7674584199774221926408) (lf 9328820248) (lf 9328820248)))) (node (node (node (lf 79174032212100) (lf 123154362794036) (lf 8560054939110678544396) (lf 79174032212100)) (node (lf 3154468903) (lf 12885426228) (lf 972885277557702724) (lf 3154468903)) (node (lf 123709085556881) (lf 1144039658134208566) (lf 123709085556881) (lf 123709085556881)) (node (lf 2023543) (lf 1130496975293464602) (lf 2023543) (lf 2023543))) (node (node (lf 1812127763) (lf 1008918473160097803) (lf 101165002637332) (lf 1812127763)) (node (lf 12685107357) (lf 125358956118106) (lf 12685107357) (lf 12685107357)) (node (lf 1794139) (lf 8265060189303468556360) (lf 1794139) (lf 1794139)) (node (lf 141304358953151) (lf 1130531061228175402) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 15944730714125) (lf 14630469656) (lf 7969930271034297679894) (lf 15944730714125)) (node (lf 97926681079912863791333380) (lf 8486484153190006341676) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 57181383442468) (lf 1117021358502264916) (lf 57181383442468) (lf 57181383442468)) (node (lf 3309873) (lf 1103512764146368586) (lf 3309873) (lf 3309873))) (node (node (lf 55528894275589) (lf 1117018059967332376) (lf 855777393997496362) (lf 55528894275589)) (node (lf 129206509461699) (lf 1053965465221333044) (lf 129206509461699) (lf 129206509461699)) (node (lf 131407411765419) (lf 1130534357481406472) (lf 131407411765419) (lf 131407411765419)) (node (lf 1008892084880637963) (lf 936849886690279432) (lf 1008892084880637963) (lf 1008892084880637963)))))) (node (node (node (node (node (lf 286725) (lf 11543830572) (lf 855758700689211400) (lf 286725)) (node (lf 94569074278532) (lf 10469408796) (lf 101166881488944) (lf 94569074278532)) (node (lf 8634058124478226456714) (lf 1053968763756265524) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 9224435015574619766954) (lf 1130494775330652172) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 106507) (lf 136347495333899) (lf 8560081960708442816524) (lf 106507)) (node (lf 7449600047) (lf 15033172020) (lf 8560226106682844512324) (lf 7449600047)) (node (lf 1008921229322190992) (lf 1144050653250650166) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 8523800679) (lf 1130514567479771162) (lf 8523800679) (lf 8523800679))) (node (node (lf 12013707411) (lf 119852807913483) (lf 882786895523250196) (lf 12013707411)) (node (lf 1564735) (lf 125359358771296) (lf 1564735) (lf 1564735)) (node (lf 51683154083866) (lf 9371864833728054919240) (lf 51683154083866) (lf 51683154083866)) (node (lf 1153061709118554302) (lf 1130511270421233712) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 10537361557) (lf 16643981336) (lf 1071939182069006358) (lf 10537361557)) (node (lf 112713432342661) (lf 8634085127377715462188) (lf 112713432342661) (lf 112713432342661)) (node (lf 128108474179749) (lf 8634085152666482901082) (lf 128108474179749) (lf 128108474179749)) (node (lf 3195205) (lf 1103512764549021776) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1204363) (lf 1106004) (lf 1071931485487611912) (lf 1204363)) (node (lf 1400875) (lf 1026906483658752028) (lf 7969930285327948841008) (lf 1400875)) (node (lf 114912724082829) (lf 900825483422728246) (lf 114912724082829) (lf 114912724082829)) (node (lf 140203773485287) (lf 1103512759985618956) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 112710479126669) (lf 139646432886795) (lf 76972122750988) (lf 112710479126669)) (node (lf 3557187603) (lf 16643981366) (lf 8781695128555888640080) (lf 3557187603)) (node (lf 48933972254741) (lf 8634058113476532584506) (lf 48933972254741) (lf 48933972254741)) (node (lf 141303956299993) (lf 1103492970386636836) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 83418980732527781374738436) (lf 1053962168901124186) (lf 693636810684973078) (lf 83418980732527781374738436)) (node (lf 139650863194270) (lf 837764092583641132) (lf 139650863194270) (lf 139650863194270)) (node (lf 6510338139) (lf 8634103157169387765832) (lf 6510338139) (lf 6510338139)) (node (lf 3318163) (lf 16443179078) (lf 3318163) (lf 3318163))) (node (node (lf 6375596059) (lf 102258474139672) (lf 7674728324857902694426) (lf 6375596059)) (node (lf 40136939708425) (lf 128649974431796) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407277777123) (lf 9371981940512506298464) (lf 131407277777123) (lf 131407277777123)) (node (lf 3309929) (lf 7010393326728413020168) (lf 3309929) (lf 3309929)))) (node (node (node (lf 4630814725) (lf 17046790270) (lf 7453160222693544607756) (lf 4630814725)) (node (lf 26941055131661) (lf 1026906483659014172) (lf 1044942878038360132) (lf 26941055131661)) (node (lf 8707854109071898083468) (lf 112155823800374) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7382630448) (lf 1130514567077117972) (lf 7382630448) (lf 7382630448))) (node (node (lf 1695889) (lf 1144016568389681163) (lf 7969669061156398088212) (lf 1695889)) (node (lf 531454995955236886) (lf 126456722931776) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 531476438982475798) (lf 8633995066380284166208) (lf 531476438982475798) (lf 531476438982475798)) (node (lf 2056411) (lf 1103489671985922086) (lf 2056411) (lf 2056411))) (node (node (lf 13745439023113) (lf 1035953267949748324) (lf 7969759134248457289750) (lf 13745439023113)) (node (lf 12953526449) (lf 1053936877918666796) (lf 12953526449) (lf 12953526449)) (node (lf 6510329936) (lf 9150566957436944203852) (lf 6510329936) (lf 6510329936)) (node (lf 3260687) (lf 1130531062570352702) (lf 3260687) (lf 3260687))) (node (node (lf 15101075601) (lf 109956800512024) (lf 936849888569327652) (lf 15101075601)) (node (lf 57730333745161) (lf 981894675969933364) (lf 57730333745161) (lf 57730333745161)) (node (lf 8121032805) (lf 1130488177992351752) (lf 8121032805) (lf 8121032805)) (node (lf 94567328481304) (lf 675614715594063880) (lf 94567328481304) (lf 94567328481304)))) (node (node (node (lf 1122439) (lf 1053936877918584843) (lf 6272640659568023879692) (lf 1122439)) (node (lf 130303739076749) (lf 112161729380396) (lf 1071975470918910040) (lf 130303739076749)) (node (lf 5436465225) (lf 1035947767908483126) (lf 5436465225) (lf 5436465225)) (node (lf 2023635) (lf 134700241305622) (lf 2023635) (lf 2023635))) (node (node (lf 11879456909) (lf 1008916276754251848) (lf 7010555462912068419604) (lf 11879456909)) (node (lf 105016045559963) (lf 128656551526476) (lf 105016045559963) (lf 105016045559963)) (node (lf 66526426865689) (lf 9371954901322555981888) (lf 66526426865689) (lf 66526426865689)) (node (lf 9445858999802391134396) (lf 1130500274902138922) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 102814874558611) (lf 1035913683047514136) (lf 855766398881218582) (lf 102814874558611)) (node (lf 46734412128323) (lf 918828887621337132) (lf 46734412128323) (lf 46734412128323)) (node (lf 15772459235) (lf 1144034160575987796) (lf 15772459235) (lf 15772459235)) (node (lf 3211559) (lf 16442441798) (lf 3211559) (lf 3211559))) (node (node (lf 15235063971) (lf 139646433132568) (lf 972868784883286054) (lf 15235063971)) (node (lf 58829979623499) (lf 126450682986548) (lf 58829979623499) (lf 58829979623499)) (node (lf 61030076604459) (lf 1103492968507588616) (lf 61030076604459) (lf 61030076604459)) (node (lf 126452897726488) (lf 6494019600652427411464) (lf 126452897726488) (lf 126452897726488))))) (node (node (node (node (lf 548883) (lf 425995) (lf 8560172030501967134728) (lf 548883)) (node (lf 1026915284114751620) (lf 125354795368476) (lf 1044936280431722544) (lf 1026915284114751620)) (node (lf 44535388921925) (lf 1144042956669141044) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906726061) (lf 1130500272888872972) (lf 15906726061) (lf 15906726061))) (node (node (lf 1155211) (lf 102258474139659) (lf 936849886958714892) (lf 1155211)) (node (lf 3288702993) (lf 16643981364) (lf 972891874627551302) (lf 3288702993)) (node (lf 696403) (lf 8633941019886220738618) (lf 696403) (lf 696403)) (node (lf 7986798647) (lf 1130534358689366042) (lf 7986798647) (lf 7986798647))) (node (node (lf 14161207443) (lf 126452897726548) (lf 936830091722801172) (lf 14161207443)) (node (lf 69823216705591) (lf 139653010145376) (lf 69823216705591) (lf 69823216705591)) (node (lf 1126020867820241098) (lf 1035937872303784008) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 17249067201) (lf 1130514568956166192) (lf 17249067201) (lf 17249067201))) (node (node (lf 86322065875085) (lf 918828887084204056) (lf 7453250302382673575962) (lf 86322065875085)) (node (lf 918844288368394372) (lf 9371972904725949218860) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9003074083391570215076) (lf 9150612001129799385178) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3227975) (lf 1103509466550960216) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1597587) (lf 15033491552) (lf 7231790286609372577804) (lf 1597587)) (node (lf 90068884532267569981440010) (lf 837755296490635292) (lf 882809992917844030) (lf 90068884532267569981440010)) (node (lf 130305886871693) (lf 1008911876090232886) (lf 130305886871693) (lf 130305886871693)) (node (lf 1144045712696983758) (lf 1103473178103300116) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 112711552835717) (lf 102260219002891) (lf 8560199054298754662412) (lf 112711552835717)) (node (lf 12550824083) (lf 12482936890) (lf 12550824083) (lf 12550824083)) (node (lf 48384216432660) (lf 9371981919621785370682) (lf 48384216432660) (lf 48384216432660)) (node (lf 136905775325369) (lf 1103500666968145956) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10000416900) (lf 1144034160575987723) (lf 6272631657866327261206) (lf 10000416900)) (node (lf 532542) (lf 1008900880973856812) (lf 532542) (lf 532542)) (node (lf 6510338127) (lf 9371999941716876279880) (lf 6510338127) (lf 6510338127)) (node (lf 3211529) (lf 16845832286) (lf 3211529) (lf 3211529))) (node (node (lf 1302683) (lf 5637586968) (lf 7969930273233320935450) (lf 1302683)) (node (lf 57730333745223) (lf 1116994970222805044) (lf 57730333745223) (lf 57730333745223)) (node (lf 9076870068535266394278) (lf 9150639028225121796196) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3219847) (lf 8559919828922833928200) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221568645) (lf 837764092583575559) (lf 6125012663782550487052) (lf 13221568645)) (node (lf 26391299309580) (lf 1144000075715477532) (lf 118759604551750) (lf 26391299309580)) (node (lf 6376005711) (lf 1035940071326974006) (lf 6376005711) (lf 6376005711)) (node (lf 974899) (lf 1103509461987557396) (lf 974899) (lf 974899))) (node (node (lf 1695879) (lf 105558753935371) (lf 7674539170375017906196) (lf 1695879)) (node (lf 2031801) (lf 112163608428616) (lf 2031801) (lf 2031801)) (node (lf 8120901717) (lf 1008911876090396736) (lf 8120901717) (lf 8120901717)) (node (lf 2056413) (lf 1130514568285077542) (lf 2056413) (lf 2056413))) (node (node (lf 48380189523988) (lf 1144039659006836836) (lf 7674638250666331865110) (lf 48380189523988)) (node (lf 9445602264933595545776) (lf 8043618180232095678508) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15101272273) (lf 9371954907919625748556) (lf 15101272273) (lf 15101272273)) (node (lf 3162391) (lf 1103496271069052996) (lf 3162391) (lf 3162391))) (node (node (lf 1008911880251736208) (lf 1117002666804314136) (lf 936838887815823396) (lf 1008911880251736208)) (node (lf 128107668906181) (lf 1117002666804314164) (lf 128107668906181) (lf 128107668906181)) (node (lf 136904835916005) (lf 1130494775062216712) (lf 136904835916005) (lf 136904835916005)) (node (lf 9328574488) (lf 8559964864919107715080) (lf 9328574488) (lf 9328574488)))) (node (node (node (lf 40133852209157) (lf 109960223064116) (lf 747674510265991180) (lf 40133852209157)) (node (lf 8707709976289488486540) (lf 125355869110316) (lf 936853181466984510) (lf 8707709976289488486540)) (node (lf 6510223437) (lf 1035951066443415606) (lf 6510223437) (lf 6510223437)) (node (lf 2056371) (lf 1103500666028621846) (lf 2056371) (lf 2056371))) (node (node (lf 14026940553) (lf 1026930672914726923) (lf 8560081965106489327636) (lf 14026940553)) (node (lf 9224227824150620029098) (lf 15033172052) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 136904298930377) (lf 9150620994035402981440) (lf 136904298930377) (lf 136904298930377)) (node (lf 69826975096895) (lf 1130511270018580522) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 120409073868947) (lf 426008) (lf 8560172038198548529174) (lf 120409073868947)) (node (lf 55530505183301) (lf 9371864818334892130348) (lf 55530505183301) (lf 55530505183301)) (node (lf 15504007331) (lf 1117015860944044116) (lf 15504007331) (lf 15504007331)) (node (lf 3326247) (lf 134706147213382) (lf 3326247) (lf 3326247))) (node (node (lf 12013887651) (lf 1144034160575987736) (lf 972868785286086694) (lf 12013887651)) (node (lf 99740291179273090748661770) (lf 1008926169741606964) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 60480320782378) (lf 1103500665089097736) (lf 60480320782378) (lf 60480320782378)) (node (lf 10470121500) (lf 828759097586614280) (lf 10470121500) (lf 10470121500))))) (node (node (node (node (lf 1138821) (lf 12483387450) (lf 74773099495432) (lf 1138821)) (node (lf 10847144907794593103878) (lf 774704901304713244) (lf 7969849220534656024624) (lf 10847144907794593103878)) (node (lf 43985633099844) (lf 918836583665713206) (lf 43985633099844) (lf 43985633099844)) (node (lf 1067481769849749676) (lf 137998105100300) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1155085) (lf 109960223064118) (lf 1071957875780075532) (lf 1155085)) (node (lf 105564995944592) (lf 13422362678) (lf 118753564753990) (lf 105564995944592)) (node (lf 745555) (lf 9371846811632964010042) (lf 745555) (lf 745555)) (node (lf 17114783975) (lf 1130496975964553252) (lf 17114783975) (lf 17114783975))) (node (node (lf 1220629) (lf 136347495596043) (lf 7674755343157132083220) (lf 1220629)) (node (lf 96114251522628260181950494) (lf 139653278580836) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1126020317460381850) (lf 8265123239698251857992) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 1157564758855778496) (lf 1130522265537675312) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 12684861589) (lf 1116987273641295896) (lf 7674638252865355120666) (lf 12684861589)) (node (lf 1026932878649892996) (lf 9371999926323713490988) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 61029942616135) (lf 9371981937213971415130) (lf 61029942616135) (lf 61029942616135)) (node (lf 3195211) (lf 138004682096734) (lf 3195211) (lf 3195211)))) (node (node (node (lf 872488965) (lf 15435874315) (lf 666609716973174796) (lf 872488965)) (node (lf 129205167022243) (lf 1053928081825644572) (lf 104465953439806) (lf 129205167022243)) (node (lf 130306155323533) (lf 109956800512054) (lf 130306155323533) (lf 130306155323533)) (node (lf 139654017630414) (lf 1103478675661520916) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 7527046280383705464964) (lf 981886982677020730) (lf 8781587004781436207116) (lf 7527046280383705464964)) (node (lf 29140413874196) (lf 128655343566906) (lf 29140413874196) (lf 29140413874196)) (node (lf 6376071191) (lf 8043681241621995257920) (lf 6376071191) (lf 6376071191)) (node (lf 136904835801273) (lf 1103512761596231716) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 2080579607) (lf 1035951068658057312) (lf 7674584207470803320854) (lf 2080579607)) (node (lf 106115691389105) (lf 1116987273641361452) (lf 106115691389105) (lf 106115691389105)) (node (lf 6376087631) (lf 1035940071327039564) (lf 6376087631) (lf 6376087631)) (node (lf 3178765) (lf 1103489673596534846) (lf 3178765) (lf 3178765))) (node (node (lf 12819095707) (lf 136347495350296) (lf 1071941381092261914) (lf 12819095707)) (node (lf 57729796874309) (lf 981890277923356724) (lf 57729796874309) (lf 57729796874309)) (node (lf 1108016365720846502) (lf 9371999958209550696550) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 85770966892568) (lf 7231790284410349322248) (lf 85770966892568) (lf 85770966892568)))) (node (node (node (lf 11074183301) (lf 94567060373548) (lf 693631313126834188) (lf 11074183301)) (node (lf 97318390292621) (lf 8634112140179386712092) (lf 936859785516154954) (lf 97318390292621)) (node (lf 6375989319) (lf 119852807913526) (lf 6375989319) (lf 6375989319)) (node (lf 64877763379250) (lf 1130493676490096662) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 1140957193) (lf 1008911878707740736) (lf 7969732111551181389844) (lf 1140957193)) (node (lf 34638576115755) (lf 126457259802696) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510288921) (lf 1144019866924777536) (lf 6510288921) (lf 6510288921)) (node (lf 2105565) (lf 1130522264866586662) (lf 2105565) (lf 2105565))) (node (node (lf 50031738707987) (lf 1117021359509012586) (lf 101165136658454) (lf 50031738707987)) (node (lf 6644359235) (lf 8043645201829859950636) (lf 6644359235) (lf 6644359235)) (node (lf 1859683) (lf 9371981929517390020684) (lf 1859683) (lf 1859683)) (node (lf 3162395) (lf 1103509465208782916) (lf 3162395) (lf 3162395))) (node (node (lf 2617548835) (lf 1035940071326973976) (lf 855785095410728998) (lf 2617548835)) (node (lf 119311039013001) (lf 1008918473160097844) (lf 119311039013001) (lf 119311039013001)) (node (lf 1117020816129425608) (lf 134702523547656) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 109960223064088) (lf 6493992579054663139336) (lf 109960223064088) (lf 109960223064088)))) (node (node (node (lf 9740205138888510980100) (lf 9328820276) (lf 765688907164893196) (lf 9740205138888510980100)) (node (lf 3288719399) (lf 139649520484396) (lf 972881979425620030) (lf 3288719399)) (node (lf 123709085573325) (lf 1035953265466703926) (lf 123709085573325) (lf 123709085573325)) (node (lf 9224480056518695862450) (lf 1130534358420930582) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1204243) (lf 1117002666804314123) (lf 909828289731313684) (lf 1204243)) (node (lf 9224227823600260169882) (lf 16643981396) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16644776136) (lf 9372062987713613070400) (lf 16644776136) (lf 16644776136)) (node (lf 69826907979838) (lf 1130522265135022122) (lf 69826907979838) (lf 69826907979838))) (node (node (lf 8043618171440365453450) (lf 13422362648) (lf 82469680889878) (lf 8043618171440365453450)) (node (lf 46734412128261) (lf 1116987273641623596) (lf 46734412128261) (lf 46734412128261)) (node (lf 1876069) (lf 1144039658134208596) (lf 1876069) (lf 1876069)) (node (lf 3178801) (lf 1103500669518282826) (lf 3178801) (lf 3178801))) (node (node (lf 55528894275619) (lf 1117015860944044056) (lf 101166479032362) (lf 55528894275619)) (node (lf 120410282221763) (lf 1117012562409111604) (lf 120410282221763) (lf 120410282221763)) (node (lf 130307900137643) (lf 1103509461182251016) (lf 130307900137643) (lf 130307900137643)) (node (lf 85770967351324) (lf 882806691161735176) (lf 85770967351324) (lf 85770967351324))))) (node (node (node (node (lf 1138823) (lf 13422878792) (lf 8560226073697495678984) (lf 1138823)) (node (lf 11208507526) (lf 9150359765465805717532) (lf 936845484885590064) (lf 11208507526)) (node (lf 43985633050636) (lf 1035930175722176566) (lf 43985633050636) (lf 43985633050636)) (node (lf 8523735143) (lf 1130517865075179532) (lf 8523735143) (lf 8523735143))) (node (node (lf 81000833945388945089052676) (lf 119855827861558) (lf 855760901323079692) (lf 81000833945388945089052676)) (node (lf 12886352016) (lf 15033172022) (lf 972888576495386698) (lf 12886352016)) (node (lf 14698569923) (lf 981886979388637242) (lf 14698569923) (lf 14698569923)) (node (lf 8121139304) (lf 138001058660388) (lf 8121139304) (lf 8121139304))) (node (node (lf 46731190542357) (lf 1026940568519524363) (lf 972858889681436692) (lf 46731190542357)) (node (lf 140200551866527) (lf 136355146301546) (lf 140200551866527) (lf 140200551866527)) (node (lf 15101305037) (lf 8486511190180933402696) (lf 15101305037) (lf 15101305037)) (node (lf 3227907) (lf 1103512762401538096) (lf 3227907) (lf 3227907))) (node (node (lf 8117414155484147122316) (lf 126450682724376) (lf 936849887898239002) (lf 8117414155484147122316)) (node (lf 1646665) (lf 112155286749236) (lf 1646665) (lf 1646665)) (node (lf 56631493189671) (lf 8634103170363527299168) (lf 56631493189671) (lf 56631493189671)) (node (lf 3211601) (lf 6124949611188743929864) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1409392645) (lf 16643981323) (lf 6493929530858903093260) (lf 1409392645)) (node (lf 8633913990596238000266) (lf 8633941003393546321948) (lf 909834889216999492) (lf 8633913990596238000266)) (node (lf 8117504253868195217548) (lf 1035937872303685686) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449747505) (lf 1130507970007253012) (lf 7449747505) (lf 7449747505))) (node (node (lf 81605370723245044590002182) (lf 1053944574500093963) (lf 8781695091172493295628) (lf 81605370723245044590002182)) (node (lf 34638307581975) (lf 12885590080) (lf 34638307581975) (lf 34638307581975)) (node (lf 7986733127) (lf 8043699256020504772672) (lf 7986733127) (lf 7986733127)) (node (lf 9187586568371679461560) (lf 1103478676869480486) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 86871553228934) (lf 1117015860944044039) (lf 7674593214670058078230) (lf 86871553228934)) (node (lf 17248559295) (lf 918828887084285996) (lf 17248559295) (lf 17248559295)) (node (lf 1843297) (lf 8265123241897275113548) (lf 1843297) (lf 1843297)) (node (lf 3326221) (lf 1130514569895690302) (lf 3326221) (lf 3326221))) (node (node (lf 15101075615) (lf 1144016568389681176) (lf 8560054952304818077732) (lf 15101075615)) (node (lf 57729259970569) (lf 1116998268757737524) (lf 57729259970569) (lf 57729259970569)) (node (lf 57731273498697) (lf 1130480481410842632) (lf 57731273498697) (lf 57731273498697)) (node (lf 1105944) (lf 666607517949919240) (lf 1105944) (lf 1105944)))) (node (node (node (lf 73735) (lf 1008900880973791243) (lf 8559982881516640485388) (lf 73735)) (node (lf 97318390243469) (lf 11543150636) (lf 1044949475108126800) (lf 97318390243469)) (node (lf 16040730831) (lf 136347495596086) (lf 16040730831) (lf 16040730831)) (node (lf 2007251) (lf 138001058545686) (lf 2007251) (lf 2007251))) (node (node (lf 5435957257) (lf 1053947873035026443) (lf 6494019607249497178132) (lf 5435957257)) (node (lf 34088820293674) (lf 119860458373196) (lf 34088820293674) (lf 34088820293674)) (node (lf 53332287332425) (lf 8634058116775067467840) (lf 53332287332425) (lf 53332287332425)) (node (lf 2007229) (lf 1130531060959739942) (lf 2007229) (lf 2007229))) (node (node (lf 85232590957989897410068490) (lf 85765531074584) (lf 1044936278686892054) (lf 85232590957989897410068490)) (node (lf 14161633475) (lf 8265042159511796252716) (lf 14161633475) (lf 14161633475)) (node (lf 7181492323) (lf 1008926169741606996) (lf 7181492323) (lf 7181492323)) (node (lf 3195173) (lf 138002265882694) (lf 3195173) (lf 3195173))) (node (node (lf 6644129827) (lf 125351037141016) (lf 101166210596902) (lf 6644129827)) (node (lf 1044949476249731208) (lf 1144026463994478644) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 136355080077512) (lf 1103489669972656136) (lf 136355080077512) (lf 136355080077512)) (node (lf 119855827861528) (lf 7969732104954111623176) (lf 119855827861528) (lf 119855827861528)))) (node (node (node (lf 900799099506311300) (lf 123154631229492) (lf 828759097855049740) (lf 900799099506311300)) (node (lf 4228243499) (lf 13422362676) (lf 107758448328772) (lf 4228243499)) (node (lf 123709085524113) (lf 1053968763756265526) (lf 123709085524113) (lf 123709085524113)) (node (lf 8523817079) (lf 1130500273828397082) (lf 8523817079) (lf 8523817079))) (node (node (lf 3422773267) (lf 1026932871938015243) (lf 1044936278552674324) (lf 3422773267)) (node (lf 12953559213) (lf 126458467762266) (lf 12953559213) (lf 12953559213)) (node (lf 52232909905947) (lf 8412634141893413404744) (lf 52232909905947) (lf 52232909905947)) (node (lf 141304358887615) (lf 1130534359763107882) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 15944663597068) (lf 15033171992) (lf 8560226081394077073430) (lf 15944663597068)) (node (lf 97926681115941660810297348) (lf 8634058105779951190060) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 55531914428452) (lf 1144042956669141076) (lf 55531914428452) (lf 55531914428452)) (node (lf 3244351) (lf 1130534361910591562) (lf 3244351) (lf 3244351))) (node (node (lf 10773132750418740527108) (lf 1144039658134208536) (lf 8781505956480817807402) (lf 10773132750418740527108)) (node (lf 129207314800843) (lf 1117015860944044084) (lf 129207314800843) (lf 129207314800843)) (node (lf 129207851638955) (lf 1130485979237498892) (lf 129207851638955) (lf 129207851638955)) (node (lf 1026906486276390940) (lf 972878683709308936) (lf 1026906486276390940) (lf 1026906486276390940)))))) (node (node (node (node (node (lf 548869) (lf 11543085067) (lf 882780298453483528) (lf 548869)) (node (lf 125355869642914) (lf 109961632350236) (lf 936849889374634032) (lf 125355869642914)) (node (lf 8634058123378647646346) (lf 1117019159478976564) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 9224444022773874507946) (lf 1103475376589717516) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 221195) (lf 136348770959412) (lf 882806691430170636) (lf 221195)) (node (lf 1450033) (lf 15301640244) (lf 972885277960503364) (lf 1450033)) (node (lf 1008921229322158224) (lf 7379562422871689527354) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1040503) (lf 1130517866014703642) (lf 1040503) (lf 1040503))) (node (node (lf 14161191059) (lf 123151745449991) (lf 7453367392674450538516) (lf 14161191059)) (node (lf 35738356244535) (lf 126458870415456) (lf 35738356244535) (lf 35738356244535)) (node (lf 51683154018330) (lf 981894675970031688) (lf 51683154018330) (lf 51683154018330)) (node (lf 1148555360443678910) (lf 134701986136112) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 10537361549) (lf 17046683672) (lf 8781695096670051434518) (lf 10537361549)) (node (lf 125907571875973) (lf 9150593961442522431532) (lf 125907571875973) (lf 125907571875973)) (node (lf 9003074085041039229124) (lf 9150593986731289870426) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3227973) (lf 1130534362313244752) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1335435) (lf 1138772) (lf 5534689831825006821388) (lf 1335435)) (node (lf 58827831877675) (lf 1035913683047710748) (lf 8781587024572645507120) (lf 58827831877675)) (node (lf 121509793849541) (lf 918839882200645686) (lf 121509793849541) (lf 121509793849541)) (node (lf 131407411994831) (lf 1130534357749841932) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 112711552868493) (lf 864793387331960843) (lf 1044912086343794700) (lf 112711552868493)) (node (lf 3959873587) (lf 17046683702) (lf 1044953867785846872) (lf 3959873587)) (node (lf 48384216547396) (lf 9371927876426256826426) (lf 48384216547396) (lf 48384216547396)) (node (lf 141303956299961) (lf 1130514568150859812) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 85771907383428) (lf 1117012562409111559) (lf 7453178242589612261398) (lf 85771907383428)) (node (lf 139650796044446) (lf 900814488306352172) (lf 139650796044446) (lf 139650796044446)) (node (lf 53332690034767) (lf 8634112164368642523208) (lf 53332690034767) (lf 53332690034767)) (node (lf 3326211) (lf 134703731900490) (lf 3326211) (lf 3326211))) (node (node (lf 4228112407) (lf 105557411676184) (lf 936833390257684506) (lf 4228112407)) (node (lf 48933703852103) (lf 136347495350324) (lf 48933703852103) (lf 48933703852103)) (node (lf 135805726957799) (lf 9150639026026098540640) (lf 135805726957799) (lf 135805726957799)) (node (lf 3285391) (lf 630578719320277000) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9463472261) (lf 94567060111404) (lf 7674521151578461880332) (lf 9463472261)) (node (lf 24741897609229) (lf 1035913683047972892) (lf 1071964475802632260) (lf 24741897609229)) (node (lf 1695823) (lf 981896874993221686) (lf 1695823) (lf 1695823)) (node (lf 6979977264) (lf 1103496267847827476) (lf 6979977264) (lf 6979977264))) (node (node (lf 1302667) (lf 1144016569262653498) (lf 675621314274443284) (lf 1302667)) (node (lf 1573049) (lf 128655746220096) (lf 1573049) (lf 1573049)) (node (lf 1777753) (lf 9150503900445091135552) (lf 1777753) (lf 1777753)) (node (lf 2056379) (lf 134701315047462) (lf 2056379) (lf 2056379))) (node (node (lf 48929945346069) (lf 1053967664244621323) (lf 828759098526138390) (lf 48929945346069)) (node (lf 141300197695665) (lf 1116987273641377836) (lf 141300197695665) (lf 141300197695665)) (node (lf 6510280784) (lf 9371927886321861476428) (lf 6510280784) (lf 6510280784)) (node (lf 3293455) (lf 1130534361105285182) (lf 3293455) (lf 3293455))) (node (node (lf 105563720745104) (lf 981894675969933336) (lf 972878685588357156) (lf 105563720745104)) (node (lf 119311039013061) (lf 1008916274136809524) (lf 119311039013061) (lf 119311039013061)) (node (lf 7047258185) (lf 1103472077786349576) (lf 7047258185) (lf 7047258185)) (node (lf 9060122648) (lf 7674521149379438624776) (lf 9060122648) (lf 9060122648)))) (node (node (node (lf 1237127) (lf 1144008871808172043) (lf 828753600296828940) (lf 1237127)) (node (lf 6936768500368374268044) (lf 11543412780) (lf 127555697705054) (lf 6936768500368374268044)) (node (lf 6510223439) (lf 1053962166686400566) (lf 6510223439) (lf 6510223439)) (node (lf 2023603) (lf 137998776188950) (lf 2023603) (lf 2023603))) (node (node (lf 14026940557) (lf 1008916274136809483) (lf 792714902975676436) (lf 14026940557)) (node (lf 105015911276699) (lf 136353133035596) (lf 105015911276699) (lf 105015911276699)) (node (lf 66526963769417) (lf 8634103152771341254720) (lf 66526963769417) (lf 66526963769417)) (node (lf 2089087) (lf 134702523826218) (lf 2089087) (lf 2089087))) (node (node (lf 120407060603027) (lf 1116978477548142616) (lf 882787995034877974) (lf 120407060603027)) (node (lf 55530505150531) (lf 8265060173910305767468) (lf 55530505150531) (lf 55530505150531)) (node (lf 15369789635) (lf 1026943867054456916) (lf 15369789635) (lf 15369789635)) (node (lf 3227943) (lf 16845094982) (lf 3227943) (lf 3227943))) (node (node (lf 11476983971) (lf 1008926169741606936) (lf 1044926379994955814) (lf 11476983971)) (node (lf 58829979639883) (lf 128649974677556) (lf 58829979639883) (lf 58829979639883)) (node (lf 58830516477995) (lf 1130514566271811592) (lf 58830516477995) (lf 58830516477995)) (node (lf 136348502523928) (lf 765686708141637640) (lf 136348502523928) (lf 136348502523928))))) (node (node (node (node (lf 548899) (lf 1138740) (lf 909801896486158344) (lf 548899)) (node (lf 125355869642884) (lf 126454307012636) (lf 1071957878195994672) (lf 125355869642884)) (node (lf 44535388921869) (lf 1144050653250650164) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906676941) (lf 134702523580428) (lf 15906676941) (lf 15906676941))) (node (node (lf 1269899) (lf 102263909990454) (lf 972878683977744396) (lf 1269899)) (node (lf 4362477585) (lf 17046683700) (lf 114355518177350) (lf 4362477585)) (node (lf 6107603027) (lf 9150449853951027707962) (lf 6107603027) (lf 6107603027)) (node (lf 974903) (lf 1103473179177041956) (lf 974903) (lf 974903))) (node (node (lf 12013756563) (lf 128649974677515) (lf 972858889278636052) (lf 12013756563)) (node (lf 69823216672815) (lf 126459138850916) (lf 69823216672815) (lf 69823216672815)) (node (lf 1126020867820241050) (lf 1053952271081701448) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 17249018081) (lf 1103496269726875696) (lf 17249018081) (lf 17249018081))) (node (node (lf 103914386186381) (lf 94563637493784) (lf 7674611231267590848538) (lf 103914386186381)) (node (lf 8412634141899923931268) (lf 9150620983040286703660) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9003074085041038983332) (lf 9371972930014716657754) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3293511) (lf 1103512765085892696) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1597603) (lf 15301927012) (lf 666609715362562060) (lf 1597603)) (node (lf 102815948431523) (lf 864776894657511452) (lf 104465953243198) (lf 102815948431523)) (node (lf 121510062301381) (lf 1053947873035026486) (lf 121510062301381) (lf 121510062301381)) (node (lf 139654017663206) (lf 1130494775867523092) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 112711552966797) (lf 102263910203450) (lf 8781559983183671934988) (lf 112711552966797)) (node (lf 102266595197074) (lf 119859250413626) (lf 102266595197074) (lf 102266595197074)) (node (lf 5973368903) (lf 9371999934020294885434) (lf 5973368903) (lf 5973368903)) (node (lf 141303956185305) (lf 134701181026340) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 85771907383428) (lf 1144034161448697946) (lf 6493992586751244533782) (lf 85771907383428)) (node (lf 4362584112) (lf 1026915279751774252) (lf 4362584112) (lf 4362584112)) (node (lf 8523620447) (lf 9372062992111659581512) (lf 8523620447) (lf 8523620447)) (node (lf 3227913) (lf 134705745166440) (lf 3227913) (lf 3227913))) (node (node (lf 1302679) (lf 119852807667736) (lf 936833391197290522) (lf 1302679)) (node (lf 48933166964745) (lf 900825483422728244) (lf 48933166964745) (lf 48933166964745)) (node (lf 1071984270166999206) (lf 9371999957110039068772) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 9059893259) (lf 5534689829625983565832) (lf 9059893259) (lf 9059893259)))) (node (node (node (lf 10000375941) (lf 837764092583575563) (lf 6272586616372495335436) (lf 10000375941)) (node (lf 24741830492172) (lf 8634085118581622439964) (lf 12348801094) (lf 24741830492172)) (node (lf 5302214727) (lf 1053954470104891446) (lf 5302214727) (lf 5302214727)) (node (lf 811091) (lf 1130531059751780372) (lf 811091) (lf 811091))) (node (node (lf 1695903) (lf 105562445086784) (lf 6272631656766815633428) (lf 1695903)) (node (lf 16644571321) (lf 13422461000) (lf 16644571321) (lf 16644571321)) (node (lf 5973385241) (lf 1035933474257272896) (lf 5973385241) (lf 5973385241)) (node (lf 2056381) (lf 1103496269055787046) (lf 2056381) (lf 2056381))) (node (node (lf 1269787) (lf 1117019159478976519) (lf 7969786155846221561878) (lf 1269787)) (node (lf 1597507) (lf 8633913990591875072044) (lf 1597507) (lf 1597507)) (node (lf 17248821465) (lf 8634103159368411021388) (lf 17248821465) (lf 17248821465)) (node (lf 3227927) (lf 1103500669115629636) (lf 3227927) (lf 3227927))) (node (node (lf 123158188507280) (lf 1144024264971190296) (lf 972867685371658276) (lf 123158188507280)) (node (lf 119310502109321) (lf 1144024264971190324) (lf 119310502109321) (lf 119310502109321)) (node (lf 128108608659657) (lf 1130496974085505032) (lf 128108608659657) (lf 128108608659657)) (node (lf 102263909990424) (lf 828747002958528520) (lf 102263909990424) (lf 102263909990424)))) (node (node (node (lf 40133852274697) (lf 112159514787892) (lf 8560036924712169029644) (lf 40133852274697)) (node (lf 8707709974640019669132) (lf 126455380754476) (lf 972881979022819390) (lf 8707709974640019669132)) (node (lf 6510223433) (lf 1053965465221333046) (lf 6510223433) (lf 6510223433)) (node (lf 1859795) (lf 1130522263792844822) (lf 1859795) (lf 1859795))) (node (node (lf 1450129) (lf 1035937874518523976) (lf 855785094202769428) (lf 1450129)) (node (lf 9224227824150620029082) (lf 15301640276) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 136354476007624) (lf 9371981922920320254016) (lf 136354476007624) (lf 136354476007624)) (node (lf 69826438225983) (lf 138000118366250) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 6862900449933387776138) (lf 442392) (lf 909809593067552790) (lf 6862900449933387776138)) (node (lf 42336097181701) (lf 981879282807242796) (lf 42336097181701) (lf 42336097181701)) (node (lf 15772442819) (lf 1144037459110920276) (lf 15772442819) (lf 15772442819)) (node (lf 3195179) (lf 138004682096710) (lf 3195179) (lf 3195179))) (node (node (lf 15235113123) (lf 1026943867054456856) (lf 8560262118987189125158) (lf 15235113123)) (node (lf 99740291233317385788735498) (lf 1026940568519524404) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 58830449360938) (lf 1130522262853320712) (lf 58830449360938) (lf 58830449360938)) (node (lf 85770967089180) (lf 792708305905909768) (lf 85770967089180) (lf 85770967089180))))) (node (node (node (node (lf 1204357) (lf 12886007872) (lf 1044909887320539144) (lf 1204357)) (node (lf 10847144912192639614982) (lf 7527046286976412385308) (lf 855780692532379696) (lf 10847144912192639614982)) (node (lf 360330306353922060) (lf 102260219002934) (lf 360330306353922060) (lf 360330306353922060)) (node (lf 1957999) (lf 1103492968776024076) (lf 1957999) (lf 1957999))) (node (node (lf 42334217707533) (lf 109955995058187) (lf 855760899712466956) (lf 42334217707533)) (node (lf 12886352044) (lf 13690830902) (lf 1044953867785797702) (lf 12886352044)) (node (lf 679955) (lf 918836584202731578) (lf 679955) (lf 679955)) (node (lf 139654621749478) (lf 1103478676735262756) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 29139004465171) (lf 136348770959444) (lf 7969930269934786052116) (lf 29139004465171)) (node (lf 106115691405471) (lf 128658296356966) (lf 106115691405471) (lf 106115691405471)) (node (lf 15101305051) (lf 8634058121173113978952) (lf 15101305051) (lf 15101305051)) (node (lf 3162371) (lf 134701986332720) (lf 3162371) (lf 3162371))) (node (node (lf 14832345237) (lf 3624304664) (lf 792718203121172506) (lf 14832345237)) (node (lf 6912811079) (lf 9372062976718496792620) (lf 6912811079) (lf 6912811079)) (node (lf 61029942616103) (lf 9150639022727563657306) (lf 61029942616103) (lf 61029942616103)) (node (lf 3244363) (lf 1103512766159634536) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1409359877) (lf 15704580202) (lf 5682272791614206427148) (lf 1409359877)) (node (lf 837764100167843978) (lf 1116978477548355612) (lf 1044939579503476798) (lf 837764100167843978)) (node (lf 121509793800333) (lf 981894675969933366) (lf 121509793800333) (lf 121509793800333)) (node (lf 1144045712696983758) (lf 1130500273425743892) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 7527046286980976582794) (lf 1026922976333217803) (lf 972854491634925580) (lf 7527046286980976582794)) (node (lf 3557064724) (lf 139650460008506) (lf 3557064724) (lf 3557064724)) (node (lf 7986683975) (lf 8633977051981774651456) (lf 7986683975) (lf 7986683975)) (node (lf 9445854497302812360920) (lf 1130534359360454692) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 3691192343) (lf 1053965467167572064) (lf 7969732112650693017622) (lf 3691192343)) (node (lf 12953575609) (lf 1144008871808237612) (lf 12953575609) (lf 12953575609)) (node (lf 8523604059) (lf 1053954470104957004) (lf 8523604059) (lf 8523604059)) (node (lf 3195149) (lf 1130511271360757822) (lf 3195149) (lf 3195149))) (node (node (lf 12819095703) (lf 139646432886808) (lf 747687702794911780) (lf 12819095703)) (node (lf 44535120437257) (lf 1008911876090232884) (lf 44535120437257) (lf 44535120437257)) (node (lf 1908841) (lf 9372063008604333998182) (lf 1908841) (lf 1908841)) (node (lf 85763786211339) (lf 666607516339306504) (lf 85763786211339) (lf 85763786211339)))) (node (node (node (lf 13221666949) (lf 94563637493771) (lf 7453178237092054122508) (lf 13221666949)) (node (lf 95119232770189) (lf 9371981903129110954012) (lf 111063023206474) (lf 95119232770189)) (node (lf 7449731143) (lf 123151745450038) (lf 7449731143) (lf 7449731143)) (node (lf 2023669) (lf 1130494776001740822) (lf 2023669) (lf 2023669))) (node (node (lf 3288473613) (lf 1008911876090232843) (lf 6494001592850987663380) (lf 3288473613)) (node (lf 34638576115739) (lf 136352864600136) (lf 34638576115739) (lf 34638576115739)) (node (lf 8120901705) (lf 8265123235300205346880) (lf 8120901705) (lf 8120901705)) (node (lf 2105533) (lf 134701315244070) (lf 2105533) (lf 2105533))) (node (node (lf 85231410240267290920763402) (lf 1144042956669141003) (lf 936849887629803542) (lf 85231410240267290920763402)) (node (lf 13624713411) (lf 8633941012189639344172) (lf 13624713411) (lf 13624713411)) (node (lf 6913040483) (lf 9150639015030982262860) (lf 6913040483) (lf 6913040483)) (node (lf 3195163) (lf 1103512763743715396) (lf 3195163) (lf 3195163))) (node (node (lf 2885984291) (lf 1053954470104891416) (lf 101166210400294) (lf 2885984291)) (node (lf 128107132035209) (lf 1035940071326974004) (lf 128107132035209) (lf 128107132035209)) (node (lf 136355080093924) (lf 138001058430984) (lf 136355080093924) (lf 136355080093924)) (node (lf 9060384792) (lf 828752500516749320) (lf 9060384792) (lf 9060384792)))) (node (node (node (lf 9740205143286557491204) (lf 119852807651339) (lf 7453250294686092181516) (lf 9740205143286557491204)) (node (lf 4228259887) (lf 442420) (lf 8781695118660283990078) (lf 4228259887)) (node (lf 123709085573321) (lf 1053967664244621366) (lf 123709085573321) (lf 123709085573321)) (node (lf 2040053) (lf 1130493676758532122) (lf 2040053) (lf 2040053))) (node (node (lf 1543675923) (lf 1144024265575612488) (lf 936849887495585812) (lf 1543675923)) (node (lf 12953559227) (lf 17046683732) (lf 12953559227) (lf 12953559227)) (node (lf 136354476007624) (lf 918844280784126024) (lf 136354476007624) (lf 136354476007624)) (node (lf 69826371108926) (lf 138000118562858) (lf 69826371108926) (lf 69826371108926))) (node (node (lf 8043618172539877081226) (lf 13690830872) (lf 1044917583901933590) (lf 8043618172539877081226)) (node (lf 55531042021381) (lf 1144008871808499756) (lf 55531042021381) (lf 55531042021381)) (node (lf 57731139018789) (lf 1053968763756265556) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211569) (lf 138002266046538) (lf 3211569) (lf 3211569))) (node (node (lf 29140078338053) (lf 1144037459110920216) (lf 1044936280029069354) (lf 29140078338053)) (node (lf 129206375243971) (lf 1144034160575987764) (lf 129206375243971) (lf 129206375243971)) (node (lf 131407411962059) (lf 1130531058946473992) (lf 131407411962059) (lf 131407411962059)) (node (lf 85767544340491) (lf 101164197134344) (lf 85767544340491) (lf 85767544340491))))) (node (node (node (node (lf 1204359) (lf 13422911560) (lf 972852292611670024) (lf 1204359)) (node (lf 126455045701766) (lf 85765531271196) (lf 972874282441424944) (lf 126455045701766)) (node (lf 114912724082885) (lf 1053944574500094006) (lf 114912724082885) (lf 114912724082885)) (node (lf 69826438324327) (lf 1103500665357533196) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 81000834017446539126980612) (lf 123154362794038) (lf 909804095509413900) (lf 81000834017446539126980612)) (node (lf 1466419) (lf 15301640246) (lf 972891875030270032) (lf 1466419)) (node (lf 14698569875) (lf 1116994970223018042) (lf 14698569875) (lf 14698569875)) (node (lf 8121139288) (lf 1130507971080994852) (lf 8121139288) (lf 8121139288))) (node (node (lf 46732801155093) (lf 1026940571136852058) (lf 1071938082557378580) (lf 46732801155093)) (node (lf 105565935583390) (lf 139653681234026) (lf 105565935583390) (lf 105565935583390)) (node (lf 15101304989) (lf 8634085142770878251080) (lf 15101304989) (lf 15101304989)) (node (lf 3252619) (lf 1130534360165761072) (lf 3252619) (lf 3252619))) (node (node (lf 1302559) (lf 128649974415384) (lf 101165405290522) (lf 1302559)) (node (lf 44535120453701) (lf 5637586996) (lf 44535120453701) (lf 44535120453701)) (node (lf 65428391780423) (lf 9150612004428334268512) (lf 65428391780423) (lf 65428391780423)) (node (lf 3342673) (lf 6272523563778688778248) (lf 3342673) (lf 3342673)))) (node (node (node (lf 2483134469) (lf 16644137080) (lf 828744804203675660) (lf 2483134469)) (node (lf 1053944578863022218) (lf 9150449837458353291292) (lf 936856486981271620) (lf 1053944578863022218)) (node (lf 8707800064226900869260) (lf 1053952271081603126) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7047094321) (lf 1103489670777962516) (lf 7047094321) (lf 7047094321))) (node (node (lf 1187979) (lf 1053944576715079738) (lf 828744804740546580) (lf 1187979)) (node (lf 65425170161703) (lf 119859653066816) (lf 65425170161703) (lf 65425170161703)) (node (lf 6375923735) (lf 8265060184905422045248) (lf 6375923735) (lf 6375923735)) (node (lf 9445854496202495295672) (lf 1130500274633703462) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 10134634630) (lf 1117015860944044043) (lf 8560036930209727168534) (lf 10134634630)) (node (lf 106115557171377) (lf 94563637575724) (lf 106115557171377) (lf 106115557171377)) (node (lf 53332690018385) (lf 8412697194487219961932) (lf 53332690018385) (lf 53332690018385)) (node (lf 3162383) (lf 1130517868430622782) (lf 3162383) (lf 3162383))) (node (node (lf 12953297041) (lf 105558753935384) (lf 828759099465662500) (lf 12953297041)) (node (lf 57730333810761) (lf 1144019866924613684) (lf 57730333810761) (lf 57730333810761)) (node (lf 8121032807) (lf 1103463281693196296) (lf 8121032807) (lf 8121032807)) (node (lf 196619) (lf 8559955857719852957704) (lf 196619) (lf 196619)))) (node (node (node (lf 188423) (lf 1026915282100977708) (lf 8781343810401557757964) (lf 188423)) (node (lf 130304007577765) (lf 11543167020) (lf 1071971072872398928) (lf 130304007577765)) (node (lf 16040714443) (lf 139646433132598) (lf 16040714443) (lf 16040714443)) (node (lf 2007219) (lf 1130507970141470742) (lf 2007219) (lf 2007219))) (node (node (lf 5436219409) (lf 1116998269764829248) (lf 828755799856988180) (lf 5436219409)) (node (lf 34088820293658) (lf 123158993305676) (lf 34088820293658) (lf 34088820293658)) (node (lf 66526963769429) (lf 9371927879724791709760) (lf 66526963769429) (lf 66526963769429)) (node (lf 1941725) (lf 1103512761730449446) (lf 1941725) (lf 1941725))) (node (node (lf 87421711769747) (lf 864776894657298456) (lf 1071957876451164182) (lf 87421711769747)) (node (lf 15235375299) (lf 8633977040986658373676) (lf 15235375299) (lf 15235375299)) (node (lf 7181459523) (lf 1035947767908483156) (lf 7181459523) (lf 7181459523)) (node (lf 3227941) (lf 134704133701702) (lf 3227941) (lf 3227941))) (node (node (lf 11208532131) (lf 126450682986520) (lf 1044936279760633894) (lf 11208532131)) (node (lf 1044953874296242312) (lf 119852807913524) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1925227) (lf 1130511267736879112) (lf 1925227) (lf 1925227)) (node (lf 119852807421963) (lf 747672309632122888) (lf 119852807421963) (lf 119852807421963)))) (node (node (node (lf 900799099506311300) (lf 126452897726516) (lf 7674638245168773726220) (lf 900799099506311300)) (node (lf 7449468971) (lf 13690830900) (lf 1044942872669372484) (lf 7449468971)) (node (lf 1008921229322191048) (lf 1144040757645852726) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 8121147495) (lf 1130507970409906202) (lf 8121147495) (lf 8121147495))) (node (node (lf 5570256915) (lf 1026932874555457612) (lf 1071957876316946452) (lf 5570256915)) (node (lf 12953559197) (lf 128657491050586) (lf 12953559197) (lf 12953559197)) (node (lf 52232909840411) (lf 8486421118188385828936) (lf 52232909840411) (lf 52232909840411)) (node (lf 1153061709118619886) (lf 134702523875376) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 1946370068) (lf 15301640216) (lf 972859989193064470) (lf 1946370068)) (node (lf 125907571876035) (lf 9150566939844758159404) (lf 125907571876035) (lf 125907571876035)) (node (lf 57181383196708) (lf 1144050653250650196) (lf 57181383196708) (lf 57181383196708)) (node (lf 3277119) (lf 138002668699728) (lf 3277119) (lf 3277119))) (node (node (lf 10773348923200854310916) (lf 1144040757645852696) (lf 972870983906541610) (lf 10773348923200854310916)) (node (lf 129207314768067) (lf 1144037459110920244) (lf 129207314768067) (lf 129207314768067)) (node (lf 9224444023324234498250) (lf 1130488178260787212) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 1053928081825431563) (lf 101164197330952) (lf 1053928081825431563) (lf 1053928081825431563)))))) (node (node (node (node (node (lf 286731) (lf 11543863340) (lf 7674728314962298044424) (lf 286731)) (node (lf 1026915284114751620) (lf 10469670940) (lf 972878686393663536) (lf 1026915284114751620)) (node (lf 8634058124478159274122) (lf 1144040757645852724) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15906726117) (lf 1130496974353940492) (lf 15906726117) (lf 15906726117))) (node (node (lf 352267) (lf 139646432870407) (lf 101164465569804) (lf 352267)) (node (lf 4362477615) (lf 15435874356) (lf 972888576092618822) (lf 4362477615)) (node (lf 1008921229187940496) (lf 8043645209526441345082) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 8523800631) (lf 1130522264061280282) (lf 8523800631) (lf 8523800631))) (node (node (lf 10403111059) (lf 123154362794068) (lf 7674728321559367811092) (lf 10403111059)) (node (lf 69823350956091) (lf 128657893703776) (lf 69823350956091) (lf 69823350956091)) (node (lf 50033282596890) (lf 1008916274136907848) (lf 50033282596890) (lf 50033282596890)) (node (lf 17249067257) (lf 138000521019440) (lf 17249067257) (lf 17249067257))) (node (node (lf 12684861595) (lf 94561490010136) (lf 738675005982015514) (lf 12684861595)) (node (lf 125907840311429) (lf 9371954890327439704108) (lf 125907840311429) (lf 125907840311429)) (node (lf 9003074085041039229092) (lf 9371954915616207143002) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3162439) (lf 134704670687320) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1597579) (lf 14630469643) (lf 6272559594774731063308) (lf 1597579)) (node (lf 90067113590792198824411146) (lf 1116978477548339228) (lf 972874282844225584) (lf 90067113590792198824411146)) (node (lf 130305886871749) (lf 105558753935414) (lf 130305886871749) (lf 130305886871749)) (node (lf 140203773485263) (lf 1130485979774369812) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 95118293049477) (lf 918836583665713163) (lf 1071933684510670860) (lf 95118293049477)) (node (lf 3691405331) (lf 105565599039546) (lf 1071975465952723032) (lf 3691405331)) (node (lf 48384216547348) (lf 9371954898024021098554) (lf 48384216547348) (lf 48384216547348)) (node (lf 136905775456473) (lf 1103496268921569316) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 85771907383428) (lf 1117012562409111563) (lf 7969687076654419230742) (lf 85771907383428)) (node (lf 1581121) (lf 94563637559340) (lf 1581121) (lf 1581121)) (node (lf 69825498701915) (lf 9371981927318366765128) (lf 69825498701915) (lf 69825498701915)) (node (lf 3350935) (lf 134704134553680) (lf 3350935) (lf 3350935))) (node (node (lf 6375596055) (lf 109955995058200) (lf 972862187813519386) (lf 6375596055)) (node (lf 57729796874311) (lf 139646432886836) (lf 57729796874311) (lf 57729796874311)) (node (lf 131407277777063) (lf 9371999954911015813216) (lf 131407277777063) (lf 131407277777063)) (node (lf 3252619) (lf 7453115184498247565320) (lf 3252619) (lf 3252619)))) (node (node (node (lf 10000343173) (lf 94561490010123) (lf 7969669056758351577100) (lf 10000343173)) (node (lf 26941055082509) (lf 1053928081825890332) (lf 111063023042630) (lf 26941055082509)) (node (lf 5436465227) (lf 1008918473160097846) (lf 5436465227) (lf 5436465227)) (node (lf 974947) (lf 1130517865612050452) (lf 974947) (lf 974947))) (node (node (lf 1695883) (lf 918839882200645643) (lf 828747003763834900) (lf 1695883)) (node (lf 16644571321) (lf 136352327729216) (lf 16644571321) (lf 16644571321)) (node (lf 6510288981) (lf 9371864829330008408128) (lf 6510288981) (lf 6510288981)) (node (lf 2105595) (lf 137999849930790) (lf 2105595) (lf 2105595))) (node (node (lf 48929945346057) (lf 1053967666459263076) (lf 7010555464011580047382) (lf 48929945346057)) (node (lf 17248559289) (lf 1144008871808253996) (lf 17248559289) (lf 17248559289)) (node (lf 15101305049) (lf 8634085144969901506636) (lf 15101305049) (lf 15101305049)) (node (lf 3326223) (lf 134703328313412) (lf 3326223) (lf 3326223))) (node (node (lf 123155906789520) (lf 1008916274136809496) (lf 1044936279626416164) (lf 123155906789520)) (node (lf 128107132035269) (lf 1026930672914726964) (lf 128107132035269) (lf 128107132035269)) (node (lf 8121032777) (lf 1130493675550572552) (lf 8121032777) (lf 8121032777)) (node (lf 9328558104) (lf 7969669054559328321544) (lf 9328558104) (lf 9328558104)))) (node (node (node (lf 1368199) (lf 9328574516) (lf 747674508655378444) (lf 1368199)) (node (lf 8707709976289488486564) (lf 119858310889516) (lf 130854232637534) (lf 8707709976289488486564)) (node (lf 53331750395977) (lf 1117012562409111606) (lf 53331750395977) (lf 53331750395977)) (node (lf 2056419) (lf 1130514567211335702) (lf 2056419) (lf 2056419))) (node (node (lf 1187977) (lf 1026930672914726919) (lf 7453277320681902964756) (lf 1187977)) (node (lf 105015911211163) (lf 139651667968076) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332287234073) (lf 9371972915721065496640) (lf 53332287234073) (lf 53332287234073)) (node (lf 69826975227999) (lf 138001058709546) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 120409073885339) (lf 1144000075715018776) (lf 7674728322658879438870) (lf 120409073885339)) (node (lf 55531042021443) (lf 8633995055385167888428) (lf 55531042021443) (lf 55531042021443)) (node (lf 15369789603) (lf 1035951066443415636) (lf 15369789603) (lf 15369789603)) (node (lf 3260711) (lf 134705744511046) (lf 3260711) (lf 3260711))) (node (node (lf 12013854883) (lf 1026940568519524376) (lf 8560226090190170095654) (lf 12013854883)) (node (lf 58829979607107) (lf 136347495596084) (lf 58829979607107) (lf 58829979607107)) (node (lf 60480320979018) (lf 1103496267042521096) (lf 60480320979018) (lf 60480320979018)) (node (lf 139647037456408) (lf 7969759126551875895304) (lf 139647037456408) (lf 139647037456408))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1105974) (lf 936823494653034504) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 128653330300956) (lf 855780690921766960) (lf 1368103)) (node (lf 42336231399437) (lf 864793387331960886) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906676909) (lf 1130507969470382092) (lf 15906676909) (lf 15906676909))) (node (node (lf 1400971) (lf 105557411676171) (lf 101164465766412) (lf 1400971)) (node (lf 11215908654132681342992) (lf 12482723894) (lf 1044949469739221062) (lf 11215908654132681342992)) (node (lf 5704933443) (lf 8043681238323460374586) (lf 5704933443) (lf 5704933443)) (node (lf 17114800375) (lf 1130494776941264932) (lf 17114800375) (lf 17114800375))) (node (node (lf 14161240211) (lf 136347495596039) (lf 81370169262100) (lf 14161240211)) (node (lf 96114251527134608856825886) (lf 128658162139236) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1126020867820175514) (lf 1117002666804412488) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 17249018049) (lf 1130517867491098672) (lf 17249018049) (lf 17249018049))) (node (node (lf 121506572230797) (lf 981879282806915096) (lf 7969759136447480545306) (lf 121506572230797)) (node (lf 1026930679425286276) (lf 9371981911925203976236) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1892455) (lf 8634112174264247173210) (lf 1892455) (lf 1892455)) (node (lf 3342663) (lf 1130534362850115672) (lf 3342663) (lf 3342663)))) (node (node (node (lf 7158066364012550996100) (lf 15301959780) (lf 7453151215494289850380) (lf 7158066364012550996100)) (node (lf 129204227498147) (lf 85767544553500) (lf 936853188446388286) (lf 129204227498147)) (node (lf 130306155323589) (lf 1144019866924613686) (lf 130306155323589) (lf 130306155323589)) (node (lf 131407344877774) (lf 1103475377126588436) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 6346382602072256233604) (lf 981886982408585274) (lf 7969930265536739541004) (lf 6346382602072256233604)) (node (lf 3557179428) (lf 123157785346106) (lf 3557179428) (lf 3557179428)) (node (lf 6376071239) (lf 7527172407557188288576) (lf 6376071239) (lf 6376071239)) (node (lf 141303956185273) (lf 137999715909668) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10470203524) (lf 1026943867054456843) (lf 828752501456273430) (lf 10470203524)) (node (lf 532528) (lf 1035922479140732972) (lf 532528) (lf 532528)) (node (lf 69825498701903) (lf 981896874993287244) (lf 69825498701903) (lf 69825498701903)) (node (lf 3293449) (lf 134706147819630) (lf 3293449) (lf 3293449))) (node (node (lf 1564831) (lf 123151745204248) (lf 8560226083593100328986) (lf 1564831)) (node (lf 57729259986953) (lf 918839882200645684) (lf 57729259986953) (lf 57729259986953)) (node (lf 1108013067185963174) (lf 9372063007504822370404) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 1105931) (lf 6493920521460625080328) (lf 1105931) (lf 1105931)))) (node (node (node (lf 11074117765) (lf 864785690750451723) (lf 6493947545257412608012) (lf 11074117765)) (node (lf 26391299260428) (lf 8634103132980131954716) (lf 127555697705030) (lf 26391299260428)) (node (lf 6375989323) (lf 1117004865827602486) (lf 6375989323) (lf 6375989323)) (node (lf 811059) (lf 1130534358286712852) (lf 811059) (lf 811059))) (node (node (lf 927828394321723526) (lf 981890277923356679) (lf 6493992585651732906004) (lf 927828394321723526)) (node (lf 16644571321) (lf 119860189937736) (lf 16644571321) (lf 16644571321)) (node (lf 6510288969) (lf 1053947873035190336) (lf 6510288969) (lf 6510288969)) (node (lf 2105589) (lf 1130517866820010022) (lf 2105589) (lf 2105589))) (node (node (lf 50031738724379) (lf 1144040758250029158) (lf 855785094336987158) (lf 50031738724379)) (node (lf 4765294659) (lf 9371783753541599313964) (lf 4765294659) (lf 4765294659)) (node (lf 17248821457) (lf 9371972922318135263308) (lf 17248821457) (lf 17248821457)) (node (lf 3277079) (lf 134703328510020) (lf 3277079) (lf 3277079))) (node (node (lf 123158188490896) (lf 112155823800344) (lf 7969930278730879074340) (lf 123158188490896)) (node (lf 128106595131529) (lf 112155823800372) (lf 128106595131529) (lf 128106595131529)) (node (lf 136904835915977) (lf 1103478674856214536) (lf 136904835915977) (lf 136904835915977)) (node (lf 105562176487448) (lf 693629114103578632) (lf 105562176487448) (lf 105562176487448)))) (node (node (node (lf 9739988966106397196292) (lf 9060384820) (lf 8781397853597086302220) (lf 9739988966106397196292)) (node (lf 8707709976289488437388) (lf 128654404042796) (lf 104459913445438) (lf 8707709976289488437388)) (node (lf 101553310987325458780586000) (lf 1117015860944044086) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1859763) (lf 137998776385558) (lf 1859763) (lf 1859763))) (node (node (lf 1712273) (lf 1117002666804314119) (lf 882806691967041556) (lf 1712273)) (node (lf 9224227824150619963546) (lf 15435874388) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15034163400) (lf 9150639008433912496192) (lf 15034163400) (lf 15034163400)) (node (lf 69826908110942) (lf 1130514568553513002) (lf 69826908110942) (lf 69826908110942))) (node (node (lf 8043492070650799079562) (lf 12482723864) (lf 936831191234428950) (lf 8043492070650799079562)) (node (lf 55531042054213) (lf 1008900880974118956) (lf 55531042054213) (lf 55531042054213)) (node (lf 15772442787) (lf 1053967664244621396) (lf 15772442787) (lf 15772442787)) (node (lf 3244331) (lf 1103496271471706186) (lf 3244331) (lf 3244331))) (node (node (lf 1351717) (lf 1035951066443415576) (lf 828759099868315690) (lf 1351717)) (node (lf 120410416455883) (lf 1035947767908483124) (lf 120410416455883) (lf 120410416455883)) (node (lf 131407546245323) (lf 134699301978120) (lf 131407546245323) (lf 131407546245323)) (node (lf 85765396856843) (lf 7969786148149640167432) (lf 85765396856843) (lf 85765396856843))))) (node (node (node (node (lf 1335429) (lf 12885426187) (lf 1071931485487415304) (lf 1335429)) (node (lf 10847144912193109417990) (lf 774704903452196892) (lf 882802288686039088) (lf 10847144912193109417990)) (node (lf 43985633099788) (lf 981886979388424246) (lf 43985633099788) (lf 43985633099788)) (node (lf 7449960551) (lf 1130514566540247052) (lf 7449960551) (lf 7449960551))) (node (node (lf 42334217805837) (lf 5637586955) (lf 7453340366678639755276) (lf 42334217805837)) (node (lf 11879678096) (lf 688182) (lf 127550328913990) (lf 11879678096)) (node (lf 6107586627) (lf 8043699252721969889338) (lf 6107586627) (lf 6107586627)) (node (lf 2039929) (lf 1130500274499485732) (lf 2039929) (lf 2039929))) (node (node (lf 46732801122323) (lf 139646433132555) (lf 936830092662407188) (lf 46732801122323)) (node (lf 140200686117051) (lf 136354877866086) (lf 140200686117051) (lf 140200686117051)) (node (lf 14832853197) (lf 9150566955237920948296) (lf 14832853197) (lf 14832853197)) (node (lf 3187075) (lf 138000521216048) (lf 3187075) (lf 3187075))) (node (node (lf 12684861581) (lf 109955995041816) (lf 882806692369694746) (lf 12684861581)) (node (lf 6912794691) (lf 102258474139700) (lf 6912794691) (lf 6912794691)) (node (lf 57731273252903) (lf 9371999951612480929882) (lf 57731273252903) (lf 57731273252903)) (node (lf 3342667) (lf 1130534363923857512) (lf 3342667) (lf 3342667)))) (node (node (node (lf 2483101701) (lf 15704612970) (lf 6051207673089068548108) (lf 2483101701)) (node (lf 1053936882281627786) (lf 9150422815860589019164) (lf 1071961177267748926) (lf 1053936882281627786)) (node (lf 130305886822541) (lf 1008916274136809526) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449944145) (lf 134702523645972) (lf 7449944145) (lf 7449944145))) (node (node (lf 385041) (lf 1026922978950807610) (lf 8781623033578455236620) (lf 385041)) (node (lf 34638307680295) (lf 109964048269376) (lf 34638307680295) (lf 34638307680295)) (node (lf 5973270551) (lf 9371846814931498893376) (lf 5973270551) (lf 5973270551)) (node (lf 9445854497302812360888) (lf 1103475378334548006) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 84022336846697872777953286) (lf 1053965465221333003) (lf 828753600967917590) (lf 84022336846697872777953286)) (node (lf 12953575601) (lf 864785690750533676) (lf 12953575601) (lf 12953575601)) (node (lf 69825364451407) (lf 1117004865827668044) (lf 69825364451407) (lf 69825364451407)) (node (lf 3244301) (lf 134702925660222) (lf 3244301) (lf 3244301))) (node (node (lf 12953313437) (lf 864793387331960856) (lf 828755800930730020) (lf 12953313437)) (node (lf 57730333745221) (lf 1035933474257109044) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047274597) (lf 9372063010803357253738) (lf 7047274597) (lf 7047274597)) (node (lf 85771235328024) (lf 7674512142180183867400) (lf 85771235328024) (lf 85771235328024)))) (node (node (node (lf 13221798021) (lf 94567328809004) (lf 7674539165976971395084) (lf 13221798021)) (node (lf 103915460059277) (lf 9150638988642703196188) (lf 972891881070067792) (lf 103915460059277)) (node (lf 7449862223) (lf 126450682986550) (lf 7449862223) (lf 7449862223)) (node (lf 2056437) (lf 1130496975025029142) (lf 2056437) (lf 2056437))) (node (node (lf 5435957261) (lf 1026926274868150283) (lf 7674593213570546450452) (lf 5435957261)) (node (lf 34638576050203) (lf 139651399532616) (lf 34638576050203) (lf 34638576050203)) (node (lf 5973286937) (lf 8412697187890150195264) (lf 5973286937) (lf 5973286937)) (node (lf 2007277) (lf 137999850127398) (lf 2007277) (lf 2007277))) (node (node (lf 85232590831888008332066826) (lf 10469212184) (lf 972878684648833046) (lf 85232590831888008332066826)) (node (lf 14161584323) (lf 7527172396562072010796) (lf 14161584323) (lf 14161584323)) (node (lf 7181475939) (lf 9371999943915899535436) (lf 7181475939) (lf 7181475939)) (node (lf 3244315) (lf 1130534361507938372) (lf 3244315) (lf 3244315))) (node (node (lf 2886000675) (lf 1144026463994478616) (lf 936849888703545382) (lf 2886000675)) (node (lf 128107668906121) (lf 1053954470104891444) (lf 128107668906121) (lf 128107668906121)) (node (lf 128108541542600) (lf 1103486371437723656) (lf 128108541542600) (lf 128108541542600)) (node (lf 5637341195) (lf 738665110377365512) (lf 5637341195) (lf 5637341195)))) (node (node (node (lf 9740205143287027277830) (lf 119856096297012) (lf 765688908775505932) (lf 9740205143287027277830)) (node (lf 7449485359) (lf 12482723892) (lf 936856480001867844) (lf 7449485359)) (node (lf 123709085556937) (lf 1117018059967332406) (lf 123709085556937) (lf 123709085556937)) (node (lf 2007269) (lf 1130494776270176282) (lf 2007269) (lf 2007269))) (node (node (lf 1812111379) (lf 981896874993221643) (lf 972878684514615316) (lf 1812111379)) (node (lf 12685107373) (lf 123159932829786) (lf 12685107373) (lf 12685107373)) (node (lf 136354476007624) (lf 8043699260418551283784) (lf 136354476007624) (lf 136354476007624)) (node (lf 141304358953199) (lf 1103509463463952426) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1286173) (lf 688152) (lf 1071939182068809750) (lf 1286173)) (node (lf 97926090784102505085681668) (lf 8265123224305089069100) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 57181383442500) (lf 1144040757645852756) (lf 57181383442500) (lf 57181383442500)) (node (lf 3244337) (lf 1103509465611436106) (lf 3244337) (lf 3244337))) (node (node (lf 55528894341157) (lf 1035953265466703896) (lf 1071957877793341482) (lf 55528894341157)) (node (lf 129207314784459) (lf 1035951066443415604) (lf 129207314784459) (lf 129207314784459)) (node (lf 131407411962027) (lf 1103512759717183496) (lf 131407411962027) (lf 131407411962027)) (node (lf 85771235786780) (lf 909828288926007304) (lf 85771235786780) (lf 85771235786780))))) (node (node (node (node (lf 1335431) (lf 13690830859) (lf 8560262102494514708488) (lf 1335431)) (node (lf 15436406918) (lf 864776894657495068) (lf 96763332050992) (lf 15436406918)) (node (lf 121510062301387) (lf 1116994970222805046) (lf 121510062301387) (lf 121510062301387)) (node (lf 69826438324271) (lf 137998105296908) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 81000834017453136398098442) (lf 123151745204235) (lf 936825693676290060) (lf 81000834017453136398098442)) (node (lf 3691421747) (lf 15435874358) (lf 8560262142076933308496) (lf 3691421747)) (node (lf 119860928987282) (lf 8265123232001670463546) (lf 119860928987282) (lf 119860928987282)) (node (lf 8121024600) (lf 1103489671851704356) (lf 8121024600) (lf 8121024600))) (node (node (lf 46732801187861) (lf 1035947767908483083) (lf 828747003898052630) (lf 46732801187861)) (node (lf 139650863194298) (lf 139654620758136) (lf 139650863194298) (lf 139650863194298)) (node (lf 14832738461) (lf 9150593976835685220424) (lf 14832738461) (lf 14832738461)) (node (lf 3260675) (lf 138001461477438) (lf 3260675) (lf 3260675))) (node (node (lf 2080595991) (lf 136347495333912) (lf 7674701303260138422298) (lf 2080595991)) (node (lf 48933166964805) (lf 119852807667764) (lf 48933166964805) (lf 48933166964805)) (node (lf 61029808136231) (lf 9371972933313251541088) (lf 61029808136231) (lf 61029808136231)) (node (lf 3318163) (lf 6493884492663606050824) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630618117) (lf 17046757502) (lf 7010438364923710062604) (lf 4630618117)) (node (lf 1417261) (lf 8633977032190565351452) (lf 972885284000301124) (lf 1417261)) (node (lf 8707854109071898132620) (lf 1117002666804314166) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7382827088) (lf 134700107087892) (lf 7382827088) (lf 7382827088))) (node (node (lf 1187975) (lf 1116994970222805003) (lf 675621312663830548) (lf 1187975)) (node (lf 65425170161687) (lf 123158187999296) (lf 65425170161687) (lf 65425170161687)) (node (lf 7986733079) (lf 8412634137495366893632) (lf 7986733079) (lf 7986733079)) (node (lf 2089211) (lf 138001058676774) (lf 2089211) (lf 2089211))) (node (node (lf 10604437638) (lf 1144037459715145824) (lf 6494019608349008805910) (lf 10604437638)) (node (lf 12953559225) (lf 981879282806997036) (lf 12953559225) (lf 12953559225)) (node (lf 53332622901328) (lf 8486484170782192386124) (lf 53332622901328) (lf 53332622901328)) (node (lf 3211535) (lf 138001460740158) (lf 3211535) (lf 3211535))) (node (node (lf 15100780689) (lf 1144019866924613656) (lf 8560081973902582349860) (lf 15100780689)) (node (lf 48933703852041) (lf 918844280247222324) (lf 48933703852041) (lf 48933703852041)) (node (lf 7047274569) (lf 1130484879457419272) (lf 7047274569) (lf 7047274569)) (node (lf 1138712) (lf 828744803935240200) (lf 1138712) (lf 1138712)))) (node (node (node (lf 319495) (lf 1026915279751708683) (lf 828752500785184780) (lf 319495)) (node (lf 130304007577741) (lf 102266124582956) (lf 118759604600920) (lf 130304007577741)) (node (lf 130855844045002) (lf 1008926169741606966) (lf 130855844045002) (lf 130855844045002)) (node (lf 2056439) (lf 1103489670912180246) (lf 2056439) (lf 2056439))) (node (node (lf 9731940489) (lf 1144019866924613643) (lf 7969759133148945661972) (lf 9731940489)) (node (lf 34088820228122) (lf 125358016593996) (lf 34088820228122) (lf 34088820228122)) (node (lf 53332287332377) (lf 8486511185782886891584) (lf 53332287332377) (lf 53332287332377)) (node (lf 1941693) (lf 1130534359494672422) (lf 1941693) (lf 1941693))) (node (node (lf 102815008792731) (lf 900805692213133336) (lf 855766397270605846) (lf 102815008792731)) (node (lf 1613893) (lf 9150485875051465343020) (lf 1613893) (lf 1613893)) (node (lf 7181459491) (lf 1053962166686400596) (lf 7181459491) (lf 7181459491)) (node (lf 3309861) (lf 138002668585030) (lf 3309861) (lf 3309861))) (node (node (lf 11476967587) (lf 128649974677528) (lf 1071957877524906022) (lf 11476967587)) (node (lf 1044953874766045320) (lf 123151745450036) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 61030076801099) (lf 134699301781512) (lf 61030076801099) (lf 61030076801099)) (node (lf 123154362794008) (lf 7674593206973476683784) (lf 123154362794008) (lf 123154362794008)))) (node (node (node (lf 109960827576454) (lf 128652189450292) (lf 7969786150348663422988) (lf 109960827576454)) (node (lf 4228243495) (lf 688180) (lf 7969930296323065118788) (lf 4228243495)) (node (lf 8265082710607389065360) (lf 1117021358502264886) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 991351) (lf 1130511268944838682) (lf 991351) (lf 991351))) (node (node (lf 10134659219) (lf 1053954470104891403) (lf 7674701299961603538964) (lf 10134659219)) (node (lf 12684992669) (lf 136354072559706) (lf 12684992669) (lf 12684992669)) (node (lf 50033349713947) (lf 8633995070778330677320) (lf 50033349713947) (lf 50033349713947)) (node (lf 9445881521099734106302) (lf 1130507971886301232) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1946370060) (lf 15435874328) (lf 8560262110191096102934) (lf 1946370060)) (node (lf 125907840311491) (lf 9371927868729675431980) (lf 125907840311491) (lf 125907840311491)) (node (lf 128108474425541) (lf 8412724223781565628506) (lf 128108474425541) (lf 128108474425541)) (node (lf 3350935) (lf 1103509466014089296) (lf 3350935) (lf 3350935))) (node (node (lf 125905692565667) (lf 1144042956669141016) (lf 855785096081817648) (lf 125905692565667)) (node (lf 8043708269824413548682) (lf 1035953265466703924) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 9224444023324234498218) (lf 1103472078054785036) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 1116978477548142603) (lf 1044936277747367944) (lf 1116978477548142603) (lf 1116978477548142603)))))))
set_option maxRecDepth 524288 in
private def p32469 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x504aa14c0e30525509e36086c5011e094411d54258e5a1cdaa11c4930a46140aa10c5231b3d507e0339330a83b021c113541b8d9a1b2436086c5047a09b2a09c6c10d8a504a3cec0c105351cee3ce877f0e755066029812a8e731e7c39c541781c6096c149541581da0a6a991c67b26454ece04580e304b64ecaa09c1e5047950463b8800f0e431e7c390540f9cde1bb4739540d87524ce605d933900e1502e03280ff027950263188e72a80f19ec34d54059cfa3cc472e4ab38d821b1455986bf163a50141858aa0a80b1b043618afd0d7e2c74a00c6850a6a1bca9ffc2a105614b7619386c10d8a50049ff92dca807017c36086c5267e08449d08e78a8031afc3609401060a0c2c67854018d7e1b04640830718594ffe1848c1c8c574e7c2c7862aa7fb1a1429686f2a7f7023436086c504714fe60d593749e6306c4798418b811a1b0c362818aa7ef023436186c5006600d47078e3b031704040c58172a7eb0a9418582dca66f038499b53f388b618c29f8ce790bc63a0a96ad2d51b854fbe22d80cea7db0d4400753eba79e0c929f4c1b306494f9e35f86c10c614f963628324a79b4f3435f86c5064a4f8e35f86c1279d4f8603281b502714f3e0668630a5ef0cd407381c48ecf0a841574621a5ee017c3a187670176188410c53cda79a083436093cea6c708a405d93630ed94f3635f8a729c034f347008e06a7bf037c03c53dd819a0c929edcb150c322c629ecc05f267e085c2cf8eeca7af1e9c3b253d59cae38c46e693d3828604da9e8c0d901aa36ea9e7c61914dd4f3612382431d251cb63d3872ca77f017c9df53cb8bc63b2a9e4c4bd1dad3da62ca859f1ed14f1e077854b03994f1606c80d526fe1d1c6dd53c38d861b0404884031c26108c7af4e01848238029e0c04700f54efe01a806ea77b3b2c2cf8f5aa7771eac39a53b99cee167c74053b78c2e365a9dac0e52767013c05753b1810e017c0eb939f04521d8c3d5876ca7174e2c3b253af80be4e7a9d6c73d0f521cca9d5c08b008a02ba9c2c6c50d821afc655861919514d2636686cb0f1b0114023819a8e8f11649a4472788a211547ad47238f1e02ec39387468e2f1d843b487170e461ca43c69384a7531d0405d471d81761cf43a087170e3a1ca43c59385a70a01ca9d3c7a70f154e963b4879f0f194e8e02f80611d8d4e860e8823ca73f075c109534981161b0c3609348a73b00a411e539b8bc60d4427e83ec9e630234798539980de000409b539781320a3c39a93958f561dd29c9c091272311640675389a71202ea9c7c61913094e363a6938b8f4e1d029c4c74325ef4bdc09b47798e461de29c3c63b1d094e160028398a70709dc99d805d00c239929c0c085010e39e29bfc0dd01b237a299bc08b03224cda3a5c7a90e954ce699c8728a6fb019c10d47598f4a1d629bdc6c50d7e4de60d78324a69f4d3c3b05377a6764cd47c95375830a4d729b9c7a90ec14dc69b0936f8d9a1b2436286c104d609bc9b5c08f26d54db6137936b83be08f29b4c4090852108c7b68f571f0a0e749b38f928f0f1ea43c35367889201840d1936581761cf438b87990a4611ba9b1c7ab0e7d4d860d7935f8d8a1afc19b8320a6bb1b143618171811a05c29adc6c526b31afc192535783664c9a9aac0ff02714d4e3a787a50ecd4d4609b806f0e964d3e3d48728a69b1b14360934b811e08e29a4c42308054d1e0228078a68b1da405d87230e894cf636286bf063d3cc636286c3267908369a18f30840b081400b820ca6871b1435f8335063d4d06046933ca67f075c108533d820e05d299dc28f01761dcc99cc7a90e794cde02680aea66b114c7b653339d6a4cc60ee821aa65f1b2433386570092012c2c5532d80964b4a995c6830de14ca60738078a64f1b143619325811a05d2991c4e52643171c34c41e983ce07a4339531f8146110a2e0c67d0b821a6298ec14f02f91a26344839509814c6e0f1802ea6331a1c37942c1826a0b0298bc6bf0d1e1bfa98ac6c505da0bbc1548236a62700a40158570a62307b411b530f8d1a134c09a84c2a59b199c32c92cc890f0bf4371447d88fa030c243530d8e0e1ada985c4c92613122c2525307802a00ac1c541e183c2077c9805305a602023c0ef8236a6070c5c17643ab875640641d390108d7b1c3435e43aba5f2406c1d5900e85e31b1417b82f0a6031b1417852ff8d7e1c2c97ec2fb0dc54bee06180cd038d4be61de83a5202901ee03180e700f54bde3d2874ea5eb031c065802e83c707840f18672a5e71acc27b52f180c603bc1e9807aa5df041424f52ed8a3610fa862d11b218a12dc88752eb8d221aea974c0e725cf018c03c43cd81ce018c1e6807a839f146c22141c9839e03040e452e580c60f5403e52e389d61af2970c6750d794b7e33a868f0d714b7635f86c10d8a32b296dc06301d201f296cc0ed25af0d0c14d454f8a9e152437152d59bca13f46f852d181220d5496852d380c603ac1e4807aa5a3107422c83fea59f147c17f86e2a59b0bf4965c51f0dc54b261f18500a58f17c411c52c583ca08d2961c3e30bd54b06334865b0c224afe28d86e2a57b0f8c283447b88ea11ec06752bb8cf616bc2da869aa57319fc26c869ca56f1a0434e464b8d3a192c15752b585121912959c1e504414ac629192af89261402956c28904914aae234846d1a91) (ReplayFast.packedGroup 6 0x3cfc7748f4504fa02ec39f87ab0f2652049cd8f3aa90306ac188942b27024e0c0ce805b03b64f8c7a28ee904fa02ec06680c9018a1b0c360947f880e512c1aa8f34a81f4e0436186bf0d8a51fc652815b01f2503aa3fc2d728b951f63768312a8f74e0c9f183110356033406480c50d861b04a36840728960d5473f54798812100aa2fc40908dd076e188942b03b6517aa3bc4bb0ca550f61d1807283b74f8ca1e946d03560c44a1593812706067402d944d01761cfc3d5876d05ae51dc113823f03b551de18880c903a2086a0edc1db01820a5aa3ac05b01761d043d3878b07460d3c1cc94738b1e087aa38c6c30d7e1b1465284fd28df12f4733546d862250ac0d5946795664fc474543ed8bc60fb2a2fc1ad28bb395ca27c4bd1de9513613d944ea87b033406286c30d82101c016943ca8971d043d3878b069a00b402d83a327320e629c1d3e308aa114c7c95333880e3bba110c1af1e7d076e11093331e0d07660ed81d90ca50f9e13d82d7001600340ad83e704554cce1109332a66b101c016821aa66706b4998ce59097a3c5a110c0cd0d7e1b0431882208e3b0ebc15cc05b0e3908869bd943f04420c44a15937b26ee4ccc15c831126f650ac9bb8221266606ac9c0819d00b602ec39e87a90ee64cd43768ef52662512c757533583560c44a15938126f64ddc0ce805b01761d0c3d2877d035a088418793351cae0b5c728533583560c44a15938126f64ddc0ce805b01761d0c3d2877d04420c3c39e87a90ee61ca40d693330d9a1b2499a944d266200dc133828f00de38040a193371c614cd60d5831128564e040ce8ab3044a4e0a999c1ab062250ac9c0819d00b63bec7c9933501761cf43d487732666512e120828e844308840d68e939ce63e4c25e8f6c8443016c0d5831126f650ac9bb943f2702067496e944b0bc6178415c80bb0e821e9c3c58e9304423a240d68e51097a3a02749c2b90dda187406680c500b61b0c3608f75080e3d941a683551d250ae622b944284431afc16b86c50d8632940d5831128564e040ce805b01761d043a187a70f4a1e2c3be8313035a088424982b8857f09045a742218622088473342b9857e0ae4329544b835a512672b8ef5097a3bb2a21c4551ec950fe79f81ad28963972a1ec3110192086a393c7271eda11347bd54098e7a02eaa01c7471e754ddea2882751dd14d169c08e7903ae1dea99ec4531d013a6e74d828105063b0274dcedf04fe3d12749d4491ea1398625d84b90ca5303e11e81d104251d1636186bf1dd23bbc37684fd1b250af62cf939e856f0af415b86528a73178c6514311835a0c440d5819d00b6394472a8e6f010a14e4a1e87451cae4f8c7398281181e1dec06c80d3287e3962607c59f1cc928b635f86308ef74d1410947458622033435f86c128120c4472a82791cde50f40d58e510d861afc36087451cce13f42f18d970dda4dec72e47458a7206ac7288085033a0334062805b0d861b042038e65005600641a683550b3e398401c83a307321e243c587ab0f4e1c643a0800f017603dc0698e271bf606440934539818a1b0436281d103ae08f472b4311a8ba4cf4a3682bb1d364ddc29c80d30576303c15d827f019a031402d86bf0d821b14a2f82d70622085c108858f03a2074c31a823d26d63a4c77d8e070dda4ecc0db8c2e8623067436187650f4e1dec188852d0a6a516c0dd8c5e8a730aec74d808504fe067402d8c0f145a074c10887690eca1e7c3d387450ef602ec29c8310981f1b147958f170686516ca338c0ea6ef517499e946d05763a6c02d80d927c64ddc7c9808504fe1b14a018ef505ae2a3aa01c19d019a031436186c10d8a08f411c802d047e101c99d84511ee94dde02d827f057603649f18e9b010a06ac0ce80c528be4ddc376845728854dde36086c526ee50ec11f82389d3709fc0d5819d019a031435f86c11d12500c3b287a70ef60c4437686311d1528b635f945f05ae4dac74d834328b630bc0a78527145a06e46154e9b9dce509c74d545f8d861b14a2f8c16a8db4deca35d44b28d151962f18ee8a67b5194a348327267a512aa34d37b1e7d5196a2e82bb28c9519e042827f018a016c36086c505ae053c77a823d047250cc0e8823f1c3e0844069803301321ce639c8768a8cb1afc3628aa528c70c1c547546183ae0b5c11f8226a8bf1afc36285351841517676b84bd1d8d511636186bf0d8a511418283091949516e36186bf0d8a30a466e830b190d515602d9454a8b3186463e54578e5a1dda03bc05b00ed515601b806ea8a73beca138eb4a8a309ec1388efe831700cc01a8e03031638b2a27c2831df55136a1593311d25512e25e8f38a6630324998533381924cca110c0cd0192031402d86c30d82101c732802d069a0d541108e610b1e51261d18398a733163c10e5351864e0a6a3a8c05b0ea21e7c3b482110012000c9a8475180b61cbc3a89398a88f115c99a538ba716085aa22c6c30d7e1b146348307182d510e05d83110e8651063d2877ca87f50cc6fd543d88a639923b8c745044e1e7c3b8536b8d821b1474b936b1dc550eea1d8e8aa84f077ca13543b85ae3beaa1cc335059d1e163d38784a86f077c135413d80ca04f2a1ac1ad02751e3e3bf878ea867022c36086c504a608e29d6d3ad017550c60278255285f077c101542d9dc60b5c77f542b811e)) (q (ReplayFast.packedGroup 6 0x68c02d944d01761d043d3878b05aa23042c7821ea82318ec771421f80ce087a462c091016e1b0436280d101b2034c06d9411047a007c06784591e1e50cc70d431382a20c0c74d865f0d821b0c15b86670b660244a2381a3010a016c35f86c501761cf43d4873306261bb44628239047a00b4203840508b251dc655c14f195a185c655548580660272a3bc409047e016c05d873d0f521ccc32f86670b661afc360809f26d202b452aca590c2e29529b4ce1b1c06384c1d4859f057123163768151288e02140d183031d36016c05d87410f4e1e2c39e87a90e66197c36086c3056e199c2d9809109f61afc3628eed1d72167c655814f05aa2304778941108b200cca3c809a91834fb41a994768627024404286c30d821b1477d8239047a08fc01681df080a3ad42049369006e027471242b7856e054427e8f7b016e1afc36283132932521477786bf0d8a0b5c37688c5118203bc067549982a213f41898eef016e1afc362948527373d6c06582d7027e4e6aa4ac0c305350c4e0a884fd1ef6511c0d18085293203640698f0b2866385a15bc4fd1ee2036c0a88f7b09f6511c0d18085016e016c35f86c5292a5264777827d01761cfc3a187ab0f4a1db43be82b700ce52147b88f7b0d7e1b1416b86ed118a033c076863b1e150ade05b86bf0d8a521476581d704fa068c04282d70dda08ac18985e1056d526602d86c10d8a023ca09823d1d9607441409497a77a1deaa4ac45f02a3523c0a8476f8e5a1dbaa47c45d27cd054699a8150a8db0364226871c82a31afc36081510c614e66223805b06a24e629f6c05b27330ea41cc415182a23dd47be93991e7e4d6e05b935aa73305447b283a906a2031c22380db010a016c35f86c10342326477a827b01761d043d3878b07323abe2c7862c9933016c36086c5282608f476b81df04fe08847574a2d81b2034c70545398806102429c41db83b602ea0a8c6bf0d8218c40a884fd016e1afc362845d2909054635f86c127e605420a9c6c10d8a023c11e801f28d9054635f86c12922054c13d93ed09fa068c0a8808500b61afc36094891ee203e406d844b01761cf439f87410f521eac3d387990eaa1db43c581550c623dc422580db018e032c0618f5b07524e6464c822682a713f40d180850d861b040a98a2d012211740108406a7db1afc36093f327d951b636686c90d821b140478239047a033c0ef948ea7db01940a886bf0d8228b413d94910d7e1b04318808509fa3dc406d81a300b6112c05d87410f4e1e2c39f87ab0eda1d5439e87a90f32019405b80c701863d6c1d49399044e32640aa80f302754e6602d81d1001a075c1cc93991d9532660bb86cb0d9208fc64c80af016a014421c4c999ee2112c36586bf0d921b1421f8e17012e3264293846e945b13f40d1808502a6522ca368eec82a73dc422583111eb505460a88153145a02dc35f86c527da0c9479f5493a75a0262999c021019d28b63608a2d266613f405b86bf0d8a52161928f3aa66713f436186c10d8a0b5ca42801f00360084065823d26654fb604286bf0d821b1416b8ef5011e504ca45823d1dae3dd40e881df04fe3abc01b93ed27e63df29f6c05b01b6111c05d873f0f561c649f68f64a92311743184a2d88ba28b2a42c4fd05ae5214776948b1eb5523e072826ea9171b1404786c1047a00b4361845d080d521616b8151266a51b622984fd010a02dc36586c30d921b04188809108ba100c203835508864d9e07080ce8623016c36086c51dde3dc4047941301b60c4299ac45b27cd14e604280db07524d9a188c23d07523b2c0ef827f1d4a088605d803703b71d043968072816f1afc36080cd0356076c06980db016e37f474287470c6251b205bc1db01b6034c06686c30d821b140d780b727864cd49f3831104423cfc7ba8f9305ae14e2110c311266a076c06980db019a02dc9e181af0d861afc36086c5290a328c652948b0dda0882a45c6bf266a1b143619485194a03340ed80db27ce06b47398f85096614b47c7854b193d52160d780b706220b5c79c4311862202dca425335816e4cd2a0bc54b090902de0d781ad03b6036c069831128561b0c35f86c10d8a4f8c05b945d28e20b5c6518ca5290e178c376939b282e39baa43cf93097a39caa38d4831e7d02de9f181ad035e076c06d80d301b20c44a159411290e500c16b9417273613f405b8f16a82f12f49d9ce1f0e8e3df29cdcf7b1eea1bb4a3840b7862250ac0ed80d301b650440d7940305ae06b4a4380f927c602dc0d5938106a213f47c98e1f0bc64e6c75793b3036e505aa01cf3f1e7a383c27e9402a90f52246fd87471cd1504677a8e071de213f43a38eeea737016c01b81d5282208aa0edc1ab03b63a040ed81ab062250ac9c0819d00b6522c0d681af290e4e6c05d873f0f561d54a47548d9ce652347a2548f9cca3bb479c948d81f20b5c0ad548b83b64cd618880cd0192031499a41d985ae1afc36086c50bc613fc656822b0dd20762a44ce6f09fa399a99ac6c30d823d9427e93351eb5521ea42827b1e715216a158eeca9031e9c38d547ba89a52029cdc0cd27074f9ca238f6483b706ac188942b2702067402d93e32706076c7458e7928f609f405d42218bc63cea0edd39b03b606bc1109483897a3972a40cee904fa3d129cdc1db27064f8c0d5831128564e040ce805b036a) (ReplayFast.packedGroup 6 0x1b042d98f9728961cfc3d587550342054404286c30d7e1b147c9813905ae32940ad8ca10dd603f407d859b0ca508661cb94731d36323c0a886c30cce197c35f85b304323b5c7678edf1a331bb46c984af072a164c7698d1907a23b6a10cc1a1010a016c05d87410f4e1d9406381510d861afc36086c528f2167c6508d9305ae0c2c3768ef527420862a3cc1a1010a016c05d873f0f561d540a880b70d861afc36086c51f263e1409c845927360b5c6518ca502b61794375947781fa03ec329547381960e5c05b845b1efa3d7c25e813f1cd151a604780ce87cf02442014397872e0f9c79c546188963d921f3c3e7072e05449f38f96a76f04eca464f978d86199c32f86bf0d823d947b685b30dda4edc6c94f4980b602ec39e87a90e5201cc001877a9c2703b40e343e7872e3ce41cb815100b60f9c647c1510d861afc7b28f6d0f131bb458043e78342111406380850d821b1422e8f5b1d8e09fc05d873d0e7e1ea43d587330eaa1db43c9878907d200141f38eed286608e4709823f01391e2613f80c3018e0214204840b081a3d24709943300a23bb4a3080b2872f054436186670cbe1afc360878927ce16cc1cb8a559d82512c7a243978f124f9c74d8449010a02dc02d86c30d82068405d80ed072e024452a43978e821e9c3c5873f0f561e4c32f86670b6611240a88085072e4fb464793bd0b3e0fa41f6840d1f1f3ae4a198e02991f1d043d3878b0892054432f86670b660e5c9f6873f0f561e4c1d480850d861b147c98f7b1dbe04e425783e90b2e0b5c7c7840b1f2e323c1e58f56872f1b0c35f8351072e3dd47bd8c998dda364a3c4c1510d86199c32f86bf0d82326479f8ec103461e24a2fcf4528a716cca25c59f2827364c30c8d8e8f1311240a8808500b61afc360845d1e760d443c48eaf27311e263c4878b0f561e9c3c9874107d202ec20682792823383ca198ee899330ea422480b728223a6ca0980850342016c05d873f0f561d540638151029a1b04362940f290e326411e84bd03a2167472a54118342032c0638449010a02dc02d86c10d8a504405d827b04fe3b5c75c84bd047a3954a1ec0290275504e065813ea823117422486bf0d821cfc3a087ab0f4e1d543c581d91d5e4fb20ecc1a102a20214005835102b60b5c0ec540381c63d429d9c6c30d824da60488406a66709dc1408ebc9ea3019c0674f2b9c3650cc7784cad9df650cc7124c0f81860a5a462d4111de1167602d859c82731d043d387651df6023ca098edf06063a6c05b805b0d821b14a2981d3047a084400f8029057604e473948c185761d42188c3111eb6111c99a8f5e8623113422493351ee10ae613a827f1d790ade02d86c10d8a3b1c776808f181d076699a831082a3054415b81d9057208aca34459d8b3e1dea115c59d010a068416b822a8b3b034c06d93b284573e4c13e86c10d863d9422a809100b602ec39e87a90e6608ac78b863b1efa1d1c22c85991c3d08ae7c98f6508aa09f402d80bb0e821e9c3c587650b3a019c3a187a50efa1cfc3d5876d016e32ac7be822b117351cc9f6422b84fa024436186c1069a0034203822b01861864187459d9f2609f47b280b700b6199c32f86c51dae16cc0eb859f043222e415d813f1cdd0ae60a882b71f2607647b284550122021477a94131dae0a042cf859d26b63cfc0d082b88b3b23140ec42b98b3a0ae47b2459d8d863d941d183a91ea24b447be41d9856e076406c8f1725b23caa16cced71f26199c32f86c10d8a3d942d9859f1951076615b8f7528d2054415b8f9308a2021402d81a1050602ec39f87ab0eda0b64a1581d91de90b660a882b71f26114404281a100b60a0c05d873f0f561db476b82d91dea178c16b81d704550b6615b8ed702a23e4c228808503420a0c16c43338bbe194a189c68d0ca50b66047805b0d821b1411e81d10ef6167c7b242b786260ccc15b80d301b64deca0142b78626054415b83331e8a09f404894470346021402d86c30d8202ec39e87a90e660b649bd8eff0c763cf4a1e94028b33090c9b442d982a2511c04281a306260adc1998f4504fa016c05d87410f4e1e2c39e87a90f3202dc65582d928be1b0435f86c50a6a32b4999861709f70ea404886c30d82512a16cc0b7195602140d1827d09f60b64a2f9333118216742cc86529183016c05d87410f4e1e2c460545fa6c23cf2a25d3ed069a148ca2f8404a87b090c22c9369a8f25212655c0910d861b046555333a6c23ce2199c2d706653afe1aa80e308850cce29a8332995711640788a55a666101a199c6bf0d8a2ad2189c0b70d7e1b14189833328560c947744333995605441898f45056e02dc35f86c5118a295474d827705020c8475e83331d7d295636186c101221b1411e802d080a10242038459047208fc32f86670b66511c0d1808500b602ec39e87a90e6652149b48429015a295436086190c364e140a78a529e8b08347a24cab86264d6c7744a558d961afc36486c10d8a110c0568cab0d7e1b0452a453980b63db47ab803928790c4e15b809102a2511c0d1808500b61b0c36088c50626019ca158eed289a02ec29c92d108b23baca2584068a7350aca26809109f61b0c3608ef126a2030c29c5351a8563bc4a2380850346016ca2680bb0e861e943be8efb0dda51dca08830fa85651349a8830ea8ef50ac7789447010a))) (q (q (ReplayFast.packedGroup 6 0x3a3a496c7410f4e1d9422d805b0d7e1b0431542198002054436186c504423cf20ecc6bf0d824fcc07d80010d821b147678ef11e7a09fc04782390342076207dd37b00163c1c0058eff0342021402d80fb1e3a0a0c05d873f0f561e4c0a8821928563b8c7ab822a81f7002c00093351e1d000607d8000918b0b5c15d8c16856f178c57e400180020ada2f2c23903b308fc042805b02a2511499d400183b2000431d8f6c856f002c0008f0683b302dc35f86c5064a00040058151010a016c36186bf0d821b140ec82b728564f9c9bb845d1e3e3d6c7b28f39193e3bb215bc001010a016c35f86c11e3e3b1c79c827f01761d043d387651d5e3b1c02d939f056d07660058f0680034dec78f81d90bca50ac0a8800b0001179600581d902a2086431d948700ca02dc09f94868433197c33385b30d861afc77f8ebd1e3a3c5c106c6ed0b3e364a0ecd3e700160544106942b03b24dec2f282190342231210cc15100160834a1581d926f600062f2947b0752021402d80bb0e7a1cfc3d487ab0e521d5410c800105ae231631d8f4480030544042805b02b6000403945e58d861afc36086c5285a397478e42199dc618ec77d41d9816e1afc362892d016e1afc362832508ba002c042805b0d7e1b042f2845d041a50ac005808500b61afc3608ee91dc609d40ec420d8016086410681a11e8a18ec9ad8efe841b02dc35f86c5064a002c10c820d118a088c1d492d11f2e3b5a968c223001608340a88f971d8204e476f4f97810a016c05d873f0f561d5439e87a90e5205440a68f4900e6167c0008f452876056a7abceff02723c72106ce9b26660832462c6c90d9a002c36080c70d8a118410c88c5047208f40ef826f005a021402d80bb0e7a1ea43948f5708be1b0c3608405085218ec29c48c5918a3bea7abcebd26d63c740e9859c843302dc35f86c5043224b61928f1e843302dc35f86c5064a0862110c2d71559086622e80c70752002c042805b0d821b144968219047a077c7ab8ec11dfe3a7413982209eaf002c042805b0d7e1b0415c81d8925b1174005808500b61afc36085e5a8a207660ec80ba8433002c04286bf0d823b8c7748eb904ea3abc7a4400b816e002c222938301f611142298f7d19564f9c39340fb88925182005c92d016e1afc362832501f6002c10c942b00ce054405b8ee727ce3e5c7b285e51ead3e5e79e8f4501e232ac7cb45e58d861b1416b8139116617927abc6c30d7e3bec7748ef10dda03c4a394ee79dda03f479c86eb9eca04e636186bf0d8a0b5c3768ca481fb3db422d8f5e81f702dc35f86c5064a002c10c942b02a2021405b805b01f64f9ca3d80bb0e7e1eac3c980fd2716021402d82192856002c07d93e728f602ec0338151016e1b0c35f86c502720b5c65288b30dda179606780f11f0903ee00582192856021402d80fb097651ec05d8f3f0e7e1eac3c9800b26a212ee22d8f7c81f7002c10c942b02a2021405b805b1dce51ec05d873f0f561e4c07d80fd9dd23cf47a28cab07da3cea07dc08500b602ec39f87ab0eaa002c10c806702a202dc36186bf0d821b1409c82d719463294a3a815b0dda1bac7ab80fd01f63e14968939b0bca194a09cc00b043250ac0a880b70d861afc36086c502723bc43768cab194a365c25d84b91dde0b541994ee7810a1b0c35f86c10d8a117422d8f711e7a4d7c7784c9f85ae4b5a005c00b125b4d8478f400ba6b6002c7b2800b193e24b479c400b80160864a15808500b63b9c9f3947b01763cfc9c5c73f0f561e4c9a8c219285608ae0a880851f263bd411583ed1ee93b9e00582192856019c0a8808500b61b0c3608c9f28f602ec39f87ab0f2624b47748f4507da3cec048947e925b002c10c942b00ce05440a680b70d861afc36280ed019e22cc49686ed2875327e9f3800b816e1afc362832500150fb61a883ec91731b0c35f86c5194a14b464f400b80163ce410c942b1dce002c0a886c30d7e1b043628f6d11723bd416b8e5d9946186465248b9a8561b0c35f86c50dda329416b8eec8017086405b800b0342067c9c58e5c80170864a158ee728f64d4479f821928563b9ca3d808500b602ec3a087a70f161cfc3d5875526a2019c0a8945305ae056c00588b8a8a750ac77a53519dce086405b93512716520a9a8c08500b602ec39f87ab0eaa030c10c806702a21b0c35f86c526a20b5c652947502b2056c3768f5702ee03cc07b8e4f287b0154093535188c2086425c9350a717019ca1e821a9dcf0864a158151010a016c36186bf0d821b1422e8f1f1dce3ce47768f651eb64d7e16b827b25af328c65280bb0bca1bac39f87ab0eaa51dc0ad4f1f8342068c79f4ee7810a016c9af80bb25ae3b9c13d8f1e9dcf0864a1592d71dcd4d7e22e935ea5af030c96b535f8d7e1b040ecceaf0e821e9c3c5873f0f561d549cc93ed03b23cea769d38b01750e5e13c933e8433086405b935e843308640a8839727ce3b4c79c4f979e76033c36186c1011e51944914ed39e8a3b0436186670cbe1afc3609452872f0e5c10c8f3d1d82054436186670cbe1afc360845b28be3ce210cc151043224a4a238f9308aa3e5a494c44527cd08661cb8151016e1b0c35f821927ce3b4c76b8ecf1dbe1bb4078892928e724b40674ed38342021402d821927ce3a6c76980baa74303b40674ed382a21b0c333865f0d7e) (ReplayFast.packedGroup 6 0x178c7658e670456390a3c4c05b1ce6393c1158ede84431114063805b00d2088475c8e5701120aec05d938d27a91df60008e808e470ea406d8445018e016c09c82211cce390c043803502864ce2169c15105a6027c06586218d861b1406380b70bc917862f18e5684570aec9e9409f9e62197c33385b30d8a1b0406386c3016e05d4014823d289a0404079802b26ba05dc1d480db08c211140008ab300b6056422f840508121784115945d010e02ec39e87a90e661e64237853b1172089404f86210c2e18d69ba8e248c431b0c35f852d1b25178600081590cbe199c2d9944d00b61afc7c98ef51dae39bc72480870b3e075c15d81430c4231f2115d44d0752036c02d822b0b32021c9b245999df6167c75c422b8cbe199c2d9944d01b6016c27d8087045513ee35f8efb1d72395c187c6ed057631f2169c0db088a030c0008ab300b63a2c14184fb28564e0473c85e102b23a2405d86ed0e861e943be830f05a6398227dc0011d161b0c333865f0d7e16cc73b859f1d1232641f6c0011d1639dc2cf865f0cce16cc14180db08c2111402d86bf02b2117c74486ed12a208ae05d873d0e821ea43d387990f1613ea0a8c7230d821afc3189335000208ac0a883ec845700040ac84450196031c99a86eb016e016c36186c504563a04043827b1e6205d405d8e6501e604043a08e410f4e050c3a681370c6a0aec7634151800211742cc8151285600040ac84450196031c99a86eb016e1b0c36287891e6205d4014821d0b1e04e413d945c8f130544a15800102b2111499a86eb1cf209ec0a94151800211742cc800102b2111406380b70d861b04362815102ea00a411e878904f609fc75c4789a66a1dce375815282a300040ac8445266a1bac35f86c11cee09fc0a84723800251aca02471d811a05d400e93a08dd7000405b80d301b6386c9ba8e848c6b000405b86c30d8a3a042f2c1750052086a2ccce831eea3cc4a3745398f0e1ca225dc001016e1b0c36086c51cfa3ba40ecc08d03b10fb674284bb056f3cc425e8e688457000405b86c30d821b1474081d91dd9088600080b70d861b043628e831dde07669ce817482b306940d48e6f1e623a220a9c6bf0d820546757813980b60224391939880034dec00040fb8d8a03ea000c15902a2000406c80d301b6054c09c86c30d8207647078f450e8e0adc79d42199d823d1436186670cbe1b042d98f390b3e363a0ecc6c50d860544110815982a2000406c81530d861afc0ac8eff1e3a1e2478b415982a2000406981530d861afc656941102b250ac3c48ef482b300040698f8f02a632b40a881530cce197c2d98c8f0b3e1b0c35f86c1282504e67878f3d1f0a3cac09c8f7c82a74cd400080db01a603640a886c30d8a3c3c79e82211e5503ee3618aac8017090c5a54009a88a516a000c0010012511ca218f92801324a4000c6bf000202dc9f2400181f600040058151010a016c78f815328564ddc05d873f0f561d543b681d9043208ac79c93771e3e021436186c505ae22cc0ad81590a72002407b8177044e08fc12182410dd61792115c21903b2000478f808500b603ec005815328564ddc05d873f0f561e4c39e87a90e66054436186c104563cf47a283ed1e7602443a384590b32383a115c21903b2000478f808500b603ec005815328564ddc05d873f0f561e4c3b6875502a21b0c36282d71166056c0ac800901ee05dc113823f0486090429c85e5027208aa2f2ce4f1c4a3ad4029892c8a731afc36286c3194a1b0465186191f0908660a9942b1dda054ca158ee903b23c7c042805b01f6002c9bb80bb0e7e1eac3aa806702a2053405b813f281d07660008f1f010a016c07d800b02a650ac9bb80bb0e7e1eac3b687550d7e1b040ec82191e7a116c31a858f0b4e3ce438e8f42843300040a880850d861b1416b88b302b6056400480f702ee089c11f824304824cd47238e1b1d524f9c02980c3015d0766a1586bf0d823bc422d86350b1e169c776871d1df1054e78f80fb010a016c0ec8e9b01761cfc3a087ab0f4e1d543b6876502a6086479c81510002088c7738e9b1e3e021436186c10d8a0b5c651815b0012089c12193c30a724f2c76f45399e3e02140a882d702b603cc36286c3115e1afc65280b700b64e7c30d93b68433054c79c8f1f03b23a6c10c81531dd90af604780bb0e7a1ea43b986c10d8a1dec0e89445047608fc1474219811e03ec36086c50bc9054e0008f1f010a016c0ec8e9b01761d043d387650e7e1eac3b687550e7a1ea439480fb02a208640a9853905ae3b0415e8f448a73197c33385b302a2021436186bf0d821b146518ca51166056c0ac8ca1001203dc0bb861d044e393c29c823f04860154712892d81ca02ba0a9c65f03b2199c2d981510d861afc3608a5502a200040ec82190cbe199c2d986c30d7e054c76f8d191dad054e0a8800b0002076410c865f0cce16cc78f808500b63a6c05d87410f4e1d9405b892d02a61b0c35f86c51df64f642cf8ca10616364a496c1510002076410c865f0cce16cc78f808500b63a6c05d873f0f561e4c07d86c10d8a031c22c85e51df608ac2cf87448433197c33385b30d861afc3608ecf28963e120eccf1f03b20864005945101f60544042805b0d861b1405d873f0f561d543b6892d1d820b5c459815b02b200240bb8227047e090c1208e03276a)) (q (ReplayFast.packedGroup 6 0x1b1405b9359000202dc36186c10d8a03f40038e7d1dfe023479881750056027c79d84071e72117422c81511e89027e00080071cfa1b0c362808d016e05d400e8029013e086c760409f8002001ca02809f034e3cfa04fc0fd000e3bfc00094051cfa1b0c362808d016e05d40808e3b0286054c9df87290f521cf4139808900b602ec2278f3e800f03f400080f3000e019ca15827d291e056436086c30122000405b86c5013e3db47838e8102ea00ac20384590c763d7a04fc6c10d86024405b86c5013e062c0ba815300560404203844508b24cc411081518c760542110c05b1df639cc7278f85010e00d40a1940c831700047288139897a3a2204fc0b71e62027c9d9802b0275027e0008e8b1cf611649c340078002056407e82b90d8603cc0488001016e1b140038f071d023b1c06c8f3102ea040415b400781fa03cc15c81390d821b0c04880b70d8a001c79881750056101c04f845902a339a425e8f7c800f0ae409c800100b63a2c73d8e772772115406c934502a24ecc1aa8e7f07463d2438b8007042505460008e8b08aa4ee473b86c30cbe199c2d984590b3a3a141f6891e82731b0400080b700b61afc22e948b276600ac1aa93271cfe39ec7408e771cf200e41d180d900e61ca43d487610c5503ce09c80f328560b4c36186c5011a02dc0ba802926f903ce000815901fa04e40a88e9b0efa1b0c362808d016e05d408081531e62100c09c8e9b01fa05443be822101e6113c2288f9281e74fec04486c30d8a023405b8175020203cc0a98f3100b602ec39e87410f521e9c394874d0f1208ac27d818b1caa38b40a1806e89f7022402d80bb0e821e9c3b2873d0f521ccc11f8ab32676185ca22877b042e0f8c00181d30576027472982551bf508ae02d8e591c6a08ac75e42218e8e18d20a8c13902a250ac1698f3115661e4c110944f0bc6521a110c5e11ce505460008159027218847988221027203f474d86211e621c740a9872702a24cc49fd823f09f51c7604487928dd712f47ba44fb8cbe199c2d9805b0e3a4cec2cf9385060a3b4a0a8c6211e62054c393805b02a213ec31a808703ae525a310c65f0cce16cc0008e8b1cee167c00086bf1d121bb458c459d811e000402d86c10d8a08f40e881590ef512ee5308a5f060e29ca09cc13927cd0ade73282b71c81100e7658e671c860ade15d81430ea1054e05b9375145905461a8844d01120ae4798805b01761cf439f87410f521eac3d387290e321d940a8815304434f2472a41538d861b1404680b702ea04040798f3100b6075c00780351c4e0aec99f41518d861b1404680b702ea04047988e311cae054c75c413981fa000405b805b0d861b0436280c70196111422d86eb02b204e479881750052040411e827d02a23d6c7328e410112050c05d873d0f521ca49df821b1d8d054607e86c50d82031c36180b7027205d4014823d04fa0404798800102b2116c0658151043a163c2d3822084fb51449bb8ee284431c8c7c08ef11ee23c3c043946c82a31b1436080c70d8602dc07e813902ea00a411e810101e63cc4000815908b61bac222805b0572088404380bb0e7a1ea4394827d02a23b2c73381531c8509f63758ecf1cd2391c0a9c143277d054622280fd057200040ac845b0ee504e6000815908b61bac2228e7b1d063a14740827502a503f60008ab3016e016c36186c10d8a054407e8e7d280a3d14046817527ee00ac0808e3b028604e4043827d0bc63cec2038f39088a11643758f3d1e7e0ea40d39338827312ec07ec151016e1b2c36186c90d8203f409c942b0b3a0adc16984610122100c2038ebf1ea104e607e8001016e1b0c36086c50272188404884071d0200ac0ba462182a23a6c07e80b70b3a18823a3c6c30d8a023405b8175020203cc7988ab300b6022422885e31d7238c472b8143057604dc3a787a50e8602ec06993751c0d18d600081590d861b1404680b702ea04040798f3100b63bec7c98789010e511c3a787a50e8618d405d462180022acc02d8e8b1cee3a0c169808908a2509ca198e751bfa05640e980d30c2e1dea09cc65f02a2199c2d98e9b01fa000405b805b0d861afc360815902720244203802b069a0d549938e7f1d163a249dc83a308aa1bb41cc89510f161e9c3a080bb01a61bac3a38dfc8273054407e80b7027216743104793a8de3dd238ecf31290d18d606986348c43197c33385b3000202dc35f8e851d1639dc74482d301e21bb42cf808f129e033a09cc1510002056474d80fd016e167406d872700023a2c73b8e830b3e04e22cec6c30d8a1c72169c00128cd03f616980fd01960544a158621056f000455980b71d0a3a2c65593f081fb000416980c7156602dc36186c10d8a0adc07e8e8102ea00a411e8eed0bc63d6c6558f5e856f0b4c00080b70b3a32ac74282b71ef91676000815902a23a6c0638ab3016e1b0c36086c50b3a3cc40ba802901e6040411e879301a613ec31a85e326ea385a27dc65f0cce16cc77a859909f5167622280c700022acc36086c51d1639dc74193f1011250cc11e8dfd03a2034c2ce42d38196031c05b86c30d8a0b4c3cc85e50ef91e6600082d302b2054474d80db088a031c05b805b0d861b04362877d1e6205d401480f3020208f47768ec71cca390404382bb02864e223c9c4451566016c110808701761d043d3874d0f12) (q (ReplayFast.packedGroup 6 0x375205bc1dd0411002e0058e83011202dc73e8e770572056473d80011b861b3435f86c90d8a067410c8e751cf2099c12084ba82b339f40ac8e7b00be3a2499e80011b86018c193819d1cea050404f8dfc801702dc0058f3b1e7e13f40008dd9033a086477f8e9d0d9a1b0c3648ee904ce0904533415180c6012403e413f8d7e04fc1838c50827313fc329400b82a202dc000800b1bca3dec7ba86ed043200046f2819d0271002e0058001041a08ac6f8821981ce101a106c151001608641108ef505ae178c96e820c8443002c115421984563e4a005c151016e0ae40d0808500020c9c0058de51d963c2c7ba8063033a017ca238ea50282027c70b41399d4a3c2c36686bf0d921b14777826705ae0afa005c0b702a2002c09c81530316000496a8df10dda1b0c35f8b008283091c06a933a827304e419382b9034202140008df91f26018c0ce94470282027c71241419d6a035412382188273023c00086c10d8a3744073819d0272005c022941b047504e600092e71ba1002e09c80b70d9a054436480c1035a06dc0058141033a099c9d542199dbe017c99d420d8d861b043628c870432322a0a9c08f0d9a1b2436086c526da08e20a8d3e30d921b3405b86c102a2023c3628239047a077c13780e1003e005c15c81a1010a24a4067845b2746054c9ef86c100021afc6e592d526fe3abc15e415380024f7c6e841518d821afc9e78220801702dc106800b02a60b540a8420d8d9a1b2413580010d8637347718eb91dea395c27e82bb041a2cfa110c0b7057206840428001027237947658eef00be075c16b818b1dde3c2c36686c30d7e1b24362826b1c2e090c06a8b4b044e2d3c3b687ab0e7e02ec29b8f74827302dc09c82d305aa002c0c580fb80024b5416b80fa80170b5c05b82b90342021436686c30d921b04362826b0016088412180d51696212c5a684fd07ca3b5c05d81d70ee1002e00086c30d8a4b540058dba85ab0b5c36180010d9a1b243628dd11e2e13f40ce82671d2e2d2c1228e0b008a4cdc96992f11c6a3c0c78984a319350b4e0008dcd1dea03bc16981c70a963bcc2578eec85a74d24974427d8e8602ea115c4fd001104e605b813902a2062e022806327bd054636686cb0d861b24362826b087e054416b822103163c3c7be824309fa2d2a110c6cd0d9209ac36186c51c16387c27e8b4b041b38040cec04925d1062e36186c5081a2d2464b824309fa3c5a0a8c6c30d7e1b147038ef51de213f416c41398572068404280011b9637a46e68dd100be037422382d703ae02ec39f87ab0eaa1db4113823f048609046dd8dc70116013c99b80e11b7e02bc07b817702a902de00086c10d8a04e4062819d016e39f47418dc31cee022402f827f27c6519c7459427286608e411e84511cea37f411f8017007a054415b80d71d0a3a240d692f11ca212cc74341518002370c207840d1cfe4b4c742414180021b0c35f8dcb1b8237e496a8df1057609f209fc6c30d821b1460e8c1707c6304a05bc139287e197c09c80cd27ce199c2d986bf0d82050409f8139019a4f9c06080c9018a1b043628151041a02dc201823c82833b2c7bd93bd035a399c15d945918f504fe0d68138816f02dc77a4139827208ac7458e771cfa199c32f86bf0b663a042cf81411ca20aec63e86ed1d1104e609c8f39028251c209cc65f028208ac33385b30d7e04e47658e671ef64ef41878f7482731b1409c86c1011e08f400f822b041a03a432f86670b66033c22f813f0282005c32b86c30d7e1b1c169822100fa11ec1e9818b0d6a0b541858d971b2636646b1867d0ab60c46245865285a7197c33385b30d860b4c76f8ec71dae3b6c27e859318c50b4e36182d318c63da474942d38d7e1b0436284fd09fe3e4c7b48c7b183631f42ef82d50dd2194a0a0c6c502721b0404781410479083632f86670b66000436186bf1b9637e46f092d5041a37c2115c6c502721b04047823d04563a247408141097a3942115c1390d8a1b04047823d04563cfc79c8141290508ae042822b266a1b0409c808f0d8a08e411f9433284e4e8c18882d327ce030c203c6c50d82023c11e801f0807005c03c43ed801e520439b42d9881a325c6a2830b18890b4e00082d31bc90506014801f02810b4e0008dcb1bd2371c6dd827f007a103406b82b7a75a0272115cf1f02b239f2110c4fd29120aec76b421989fa178c7c94139844204e4a33865f0002199c36086c50b6608ac6ec8f3b1d823ce47a2806301d2167c2f182191952053c529934900f108ae32f81390cce16cc110946701e61b1416b822b1d96399c7bd93bd0576306a115c2210272519c079815185ae08ac27e81511f25088609c946701e63ba47778eb91cae0aec110427d8dda31a2110cefb0d86199c32f86bf0d821b1477685b30b32306c6318c7d18f60b5427f86e9066504e607982211ca204e4740422181e651240a9822128e23ce2110d33505ae08aca4482210dd63d6a115c6c30d8a002460b8343137204d472d42218d961b2436086c5291213f476b8f65057630741f184b718263e2421f8439008a0f320c5c6c30d8a305c45c8ed7057639ba0a9c0010d861b146e58dc11bb24b5446241518bc60b6209fc3d50bae4cbc03e40fd8276005499440f380ca04fa05bcefb0cce197c77685b30b321d1204fc04527bd001e3d287488003) (ReplayFast.packedGroup 6 0x37d6042808302fd37c62ab85ec9bdb11743174de9891a141a6f2c2e727d1378604593669bbb145c2884dd980a202c26eac3e726d20d540e74dd180a608226e6cdd1033e37326e8cdd12242069c8d04dd1834a06840d491289b9b068c0d091629b970d441d78dc78732370e29c80729b8319dc10445698ad217f26dfc0d5081e00fc15b407180720e8c1cc853900e136ee6dd921d0772485a6ddc3a3075a486268cc045016132b63088440995715a43184137834a0aec09b4ca9820206ac0c1816c994b035c01f8411013929563038a54994705b40b8810f0a1532863768642993f0f4c03f456f806e01ca187c56f061d326e2a5847c99330aec07a839726a604da1a0c34906821b8a64bc0ed066e0a4a647c1af0639322e0d781c4990f03c414d4c1d8e52112c3a94c17806601ba19ec33d0dc5304e3048602969f158c2c2421980ca08625a6c33728292d2e2a592f296930b5c0d0815495670c540674aad8c6618c452fc5690c0529562b18602945b00a40954a1581820c724dcc0eb25c9254684e85972155253e1c7860d25d924b6016820885a703840e2426381c20b4a130c26304c21b8a494c6b309e5247e0f08202800f001c38f48c5826a084245cd34f072d22be02492e690970d3c1cc42698c16099a132c2690dbe09923d5c6090dc51ea61c0860d259a16123d3c1b501e51e96396806e8f47039421880b28f43182c135476f8ede01ca1acc35906ae19ca3cfc1a30ea51e6635782c68df71bec19147978e0e4b7a3c9c29f055d1e46073804725cd1e2e139878981aa00f4123877a8f0712343bfc36909490b4e24282d30901085e10b877da74a0e623bdc083272d05060418140856f020c15b477380be3b4a38bc0610e2d0eae2da83aa8ee311249f6476d810652123b4c27927611d961df92f88ec31b14981475f8cea4b8a039c05b00e501be02d806e80eb016c03a407180b601c20aac08502a9084602f8210813b020c04e4229810e08a20abc08502ad056e042815a873301841cc4099810602621f5c08907d5085602f82148427017c109421780be085a09bc05d026d0fa604483e88137020c04d475d88d6104a38dc7a70e351d6e3d387a08eab1e9c3ae47538f52502238ac7a90e291d463d487908e9f1e7c3d1474d8f3e1d7a38cc7ab0e311d263d587828e4b1eac3ad400f8e4a003a38fc71f001d1c6e38d800e8e331c6400747158e2a003a1cbc05f072d1d1e0d792f68e8b023c98847438cea4c3235ec6750d791d0633a92ea87ff02441ff40b3811602ca2c3c6770b0d10060488400880b024420245ff8d8217fa10ec067043908f6047823c846b023c11a4237811e08da39fc08f258908ee047823a8e0b1afc38247038d7e1c0a37fc6bf0dfd0bb636282ec8dfb1afc37e47018d7e1c0235ac6750d691436361850c8c071b04301450f8d86143a288c6c30a21142e361850a8e7b023c963407f80c601fa058c08b016102be04580ae816b022c05a413b80ca04ea2c2c6770b09163633b858c8b1319dc2c4458b8cee162a300c6c10c01181636086048bfb1b042fe407d80c601f235bc6750d6d1aee33a86ba8d7319d435c42f38d8a0bca177c6c505dd0bae36282ea82df02340b7416d811a05b20b9c08d02e5144e36185128e6b0f841104079811e01e2393c04925b50f3602583cc8e47019c9594721800237e238ec0011be11bae0008dec8caf00046f4463580023792315c0011bc118860008ddc8bcb00046e845e1800237322cec0011b9516660008dc089ff00046df44fb800236ea25dc0011b85117e0008df4880f1c2437144038c1a1b8a04fc065013d0f960329354861f15b401742d98862120216ac0d9277d0b4e219854e857f06b407940fd80ca06b407e42b9a72a1db213dc191009a04ba11cc6d30dc20d2a115c1a50ea108869b0800884371dfc3cb41758f521d4a05dc08301aa091c01e80988017003c390876880130024005808d00021b0c36281ab02ea007400a93291bca376404481ab26ba060c0bb93751e6200046e88dc127a236ec6df827500ba069401d821b01321cd43d5873f0176113c6f8421b800208fc12193fb1b99002600480670016023436186c503561792071c26d01c60a6a09fc02b07210026005808d0d861b140d581750052002403cc6c10d8a08f2004c6c30d8a002c04681ab02ea005400e80ed0002002403c8dd880131b0c362808d035605d400a801d01da4dd45598f31001201e407dc0011ba90026076834300f2002400086cb0d92372c6f28dc11b9a0aec1f185e301f637e499a843e81f704fc612400b801603ec7418e8100c211341108e7b1cfa00046e180e7285639e413d938100ce067403c8e75002a00c4022804b0482086c6fe8e7f1ca2035420781a5056d03ee07d800b04563bfc0008dd901ce50ac7748f3b00ce1b3436586c9033a01e474e8267008e01149a4804b048238ec70782391e6908ae0008dd901ce50ac03386cd0d9208aa10dc067286903ee07d800b00ce039c03c8017043503ee07d82b8857b000496a42b9801650ac1108067000237340738eef1dc61b3436586c9033a01e41338047008a4d240258e311c0e38047758239888205e42078a148443002ca1580670d9a1b2407682210457507c113934704d9089e0768296844303b40ac829a843306b4067420d805a0e420acc0010686))))) (q (q (q (ReplayFast.packedGroup 6 0x1f0614487c091930a2446447a581b2019c8da9067006e091c3d2876ca44f489c94e5387834a23020c9c01d0022064c09253858042004428d838aa7071a3c35a47358042004433b838e885f10bc24046358196018c01093b30e6a18d29c0c0cb017e10842404809a65220229bfc02100220e3c306838aa503152c940537b819202fc0e381cd02ee0644193878b2141238e03391e311c6478288dd1cd077e472a88bd117077e0f0494a5117a5160f0c947510f87363eee010801107152026404910e90570e6c9684809901220ac7dd83ad0752446c2a59116a6ef032c05f84809f77018c7dd53759f720e947db536d890a3eda9b5c3a1200d4d9e2b08586a6cb0074008851f0259446605f85db0c1e0a5a6e8c5831ba116c624291188b5b16c433085ac9c7b00840088677071e38f29b0c3a324794b4e2c192d28f4b1e9439b47af8f5e1d4a9afc3f70bf94d7630880ad08854d6e1a883e8a6b307dc2be5355a68a3fd29a9c0c926a5371e00680031b8d4d4e05f81cc9f9701940318fcb074e3f0a9a8c46d10551d0e3478742a68f0e54878534587520ed491c533f8c1e4bfa96dd33f00c6019496d8fc2a67f01941e092dd22e940861d483a720414cf61d4924ca673183c37147df88da1f7a99bc5550aed4cce2e783de80e30d3c03848e380ce018c1d283bf1fb91f4e3e984d309ae238a3e9c7df099e1f4a998c8091055489e6439226a65f12dc8ac5329803a00440955311819202fc0e682fd038d4c367fe9159028643e2981d24d0b3e499a97ec6870ddd32ae06580670d2216bc65585b0a5f30c0c98c52f78c361bba978c30926314bae96b838ea5cb147c0e347ed817e0a6a3d9c7ed0f654b8e28c86e2a5bf1f8c1ca87d2a5bb1eec96dc135101d4b5e03392d58ac216ba969c011003e0822344c48b0d114b4606580bf090920263dd880910464b3608e8e64a5970f5c03f52c78bf217ec2d447178e2e084a962c2f705d94ace140821281730e6405c82128fe701143f952a988520d541ff41e983d24df25f0c2f92595290e27e815a850706a4141947c94470cd419f82ea93b70d74339499980aa0e424b0c10b02751fce06f807c8fab11742fa835d08011f163e287d512c2047452147d58232047c4ed47c59332288c08d8be08f671ecc3ea811f0f891fb695487ed023a1fca954c11b023221ba90cc6c505ea1b8a90bc6930df947ee38892fca3db193c15951a186de45de2ab8576a253192425351218af2191c34d50ab835e51a2838cf8f0c9a179a815c67b0d31128632684a10af53d962b08f649cb7161c2c280571cb53e5e36986d107e210fa7c9c5570bcd3e3e29385009f13185c2ad85e69f0b0bfc30880ad04d50df61be8385005d04fe00a813e9f030c241954a5f8122023c52f4f7d86960a143204f7b8c2a19027bac6911ee31c3c35b494f8122022c0138013129e10ea7b6c68f0e013da608d8f0e9ecb17342c24f5f8d16156c329488586061bfa400c885023e20027adc24720e13d5e048808d0a32143a7a8c2790ea53d2614b834a9e8b11ac29f4f43898a150279fc2ad0ce53cf6048808d0cc6144a79dc11309513ce61b885769e6b0dc42524f318116008c009808d1e5704ac0cd4f1d83ee1d9a78bc51f087d3c4e26e88ad8cfe1a7244cc5150f992236045808f04d609943078f0a90e70a7c08c82b090cf0a7c15848258226066a3f8c5570af11f36048808d0a1d1f1e3e3880d053e1fc43e688ad0fef047415847f1a7fe209408e87be8fb3137c3e5c48d094d1f1e44687cb10ce0a84158811d11311ede3db87f10f8e047c3ec47f18236046443947b78f6e1fc408e87f685831a341604f0f8916133425344c38d1a04d426684c28b47168c3394dcb889a372a785c013004a0822783c485087d3c0e29385029dff01440594efb95da2b641b58acc9df318749954ef5844a0b6a363c6cf0d8e07ae0f581ed0ce53bce0ee821c9cbb397417f80b09de303042414eef80be074c38a4eed86860a4a775c089089e1d4a774c27f03524ea2773c1d303f53b8e0768edf835e033a76dc51b084e1b8a76bc54b09dd3b4e0ef82349d9f480c9168ecb835e0cdc18e4ec786860cd49074ec1a12200ec87d4ebfa55247b42cf92949d7b12342814eb98aae15ea75ac40d081640aa757c2890651086e2aa855b18e9003e10d800e9d530b1435c4ea5a2ea45dc2ca91389d3b0efc1da91689d37067c07c81549d2f509404c4e93821a4c92747c58304113a2638486fc857309c414782b9283908a613881d5048208a2743c4550b260e62742c1b11cff041c09d4e7d83660b9c18e4e7b85ce08d273ac5e90606088c1754e738c8e1bba737c2250c3247ea734ca8b0b862a12733c40b0a7d399624584c7094d39862aa8578825f1c3c3714129825e0054094439381ca120a1c4c38900320e4a72ec0e50165396e1aa838a85bf0c1c16f4e598106021c70f4e5782ce066a72ac23105e1394e30c85ea9ca3158c2fe4e4f8a2e0fdc2854e498a32391e0b3850c9c87159c0174e418a4e141271dc085011237a271ac65105c11e6e33d869c8e931d243cd4e318cc2162a716c089010e17aa713c2f70dc538960df81b9019d387e144824a9c37047c0c04e0f89961a72705c3030655380e11885fe9c0308c41754dfd85420b826fcc089010637e26fdc089010e37c26fcc46b082d) (ReplayFast.packedGroup 6 0x1d560328067028644e401a80590106091c23181191dce45cc3aa844b1dd1118e1398789064e0b2213ec06500ce44e4139839b00c618ac39a8dbf22de01643f681850fb6448c3ac80850342118c13e47ed819202fc00881c5038e02bc0588547086e47ea3edc06500ce44e413980630c56032c02c801f02ee0614891808503422d240ab8155228213e416892a9046a45b411f8259088e4cec19387d28f5b1acca1c413780ca44c48e480f5026d14ce3f180c9017e019c02c87ed028603d43d6882b066a07140bb88530782478490d928d04e6036416a81a70e5205d43a98533063a055c3ed81672349214e0a1806700b247949479221252e09cc06d82d5034e3072415c7ed00ce20ac8f2928f244249c413980db270d20ae03383c123c2486c935827301b24e1a3f6c06522de0f048ba415b85060e6c0ad92951b7e0eea0adc2830326056c7dc87ec8f9f0a24197415b8fc60e6c06580bf003e36fc6dd882b02b63eb4240860d0c22182411b8b4b0f9e2174429836f099249e23e7c8c909921f3c8504b4b83821eca0adc82b0a92018c3158b4b1b7a056a5a5c39b16964e520adc7e300c618ac1cd80c900ce019402c8eed1b7603649ca8fa522e2478c0a180f505aa09cc394874b02ea04dc93692d10a9e0e5c94991a7034602143a98533063a0b440ad4fa5877201948b284b324f53bb62a5935287773bb41da83bb251d3bb693b83c124f93b1e05f802100220a64308860f0719290e1cd9117085e4a523f6c7ed077e0ee493b47eda4f20ed494547e386861fb23efd11708624a523e9c0c9017e4d4c0e285470a9a17c60cb86e289eb0eec7a344bf8a2e10fa141c06300ca3f0c14187d2824700ec0bc8122872f032400e818705c605b2141c0630fbe403c27a819300ca3f0c07a8ff51bbe18ac1cd8021002212fc09a81330a8e153480987e3217e1b8c14186110c1e0e342ed8fc08507112c03380631fba02fc776828304e609fc7f68ec705310a0e7d2806700c63f7402c801f04fa4ea43ac944127ae0e5c7f28235046e0b442f985f1201a405c52182831f9e0b9c8014fa580c6007c04380891fca40342f982369ddb02fc03180dd1dda3fb23f1c063201e404c225854d0a8e019c7ee8ddf0c560e6c06480bf00b20084008801f0d663f049bf838b0dc6102419f81c502ee065c17c82ff1f4a08d4041803b01ae026c7f28f510e6512fe26280630fbe01947e18ff5073600840089013097e430435986ab202a3f041c792d70b7e1f8a860d3210fc942fe19f82ce8fbf13d403180651f86152c3e9d0130966404227ac0631fea018c1cd87d3202213d435992d1201e4b6c3ef4fc180c63ed4802900f076640527dac80920160e7480d4fad819602fc21984809ba301940318fc1073a3f12404c3a726d51f060328063097a16622d8c24701390d162b0858483270074008812b032620246e88fad068a12f42d8433da2320cf22d8c0650a9643021a2cfad1ba21f041cd81931f6a0ebc2d8839b25e50cf63f683450679081e2c182068b63032c05f85b09f6b018c06580bf26d93eb64048dd100ca018c1d484bd1f5937463e081931ba24ca488580631f6a0f048888fb98d663ece1cd84f29c7b186c2d047c18f8237461cd81931b7f032c05f941691833ec487883a921e91f063e0932921e91f06460806307521f02460d32921e11f069948fb08c6b18d47fa83b9247118d61d6839f1fe5064e0c9839b0042007400886350a3614741c587c1025a23023e0c01d002204b403187c11f6a0ee488147c1875a0e7c7d946358c6a064c1cd80cb017e11fc21687c10fa623060318fb9221a0e8c88447c183260e6c31a80cb017e4d9423f463583264dd431a80c9017e06540e34635803a004428e81248327202403280630c6a064c9ba87c111824e8425788c180c6019471e90108f8301943e088c1077e12cc8b748c1a22e238c032801f251648748b883b501b6112c13981a724f2374488d803726f6032405f80590aa21c440e2817703224284041824729251f0603283ad075212f48bc4193873601949cf800110561f041d183ad27162304861916903264e72460c809097a1f06404806700ca1f048f184b322711f069cf882b00020e6c03287c11cc645c485f83b903264e748b247c1901218d43e084b324391f0640481a7273e20ac000839b019602fc02c801f04e61f040a3910d1ec2064c2a7842f24f2098c9c08481195a42849438609089e08dc6df87cf848647f23e0c273273e036440481a7274620ac46084b300020e6c8868f6124da064c9d286e3066a1f3c06580bf090218443e053a581921c443848322a7474e7c40480652746492c25e9156a747202403283ad0966454a9cfc80900c64e7c8088065274312f47e3539fa73e20229a1c0cb00424ecc9a18008a73f019403184af1c7b12cc7e14dbd8e220cfc37146358736032c05f80630c6a4ca49ba8e3d1f6a36f47dc839f1f66321c21793a1090938f699493750c6a0e6c05f939f07460eb471e910925a2321c21793a1a3f60a5a9cfd37521e20d0c6435375a6ea4e7c88683bf22154e7e1d683a922294dd603193751f694e76217854ea7370ea492b5397877e492294ad29524f20f0c93e529587720eec94a53959ec20ee47a3529f875a0ea41d7929ea71b07dc15a538b8e6a3d328dac279275d10be06580bf085d)) (q (ReplayFast.packedGroup 6 0x17e431747179b8e1c5a39ac7090e011aae1b88eb8884f1714213456b87520eea299c47f1a4e185c695447f8c361864692442f95aa16f456943ab885e0eaa231c42f20361d9480f442fa53e445a216cad1084f171c58843c386e20dbc565421183a609fc108438d81be34621c5c67306b215ac01743778cf61bba19fc32506460bd4980433d83ca08da16cc10f0a124c9213ec1b31cfd098e07392ca832708c413340af80a202ba01fc449069e0ec4208803f01ae133426983770e9211ba0adc4cd09a613646b54137838e47ec0e2409b853e194a02cc59f25650006032839b026e000402c809b075a0ea48bc92d100b2000409b815b0736026c1d68065075245e41d19169085e4e1473580630b3236f41d7917f04c6453413e9047019202fc2a792d3226a091c0e282ff1005026e03280631f8e12bc7e4405980ca018c000815b026e0e6c0c9833f00b236fc7e292f31f9501661cd80cb017e0084008838b0736032c05f848507360e8c1c6833d05b20194031859900b210dc04d86e2871b032405f92e4867b0e6c06580bf090a0e6c1d182d9075e0ea403280630b32032405f806700b244ec8bd904525a64d4c0e386b3067a44cc19381770f16452a1c5c47f0716016219fc19326210b6603287351cbd064e2a580650002018c0c98fc502b604dc7e586b3074e131441c867f0d31064e1cd813700020164032815b032600d41d483af22f61acc032806722764e1439a802100224b4c2a6913303a61f8c8a580d904e60b642c0838d0ba6102421b858f208a084c39c85b085b30194033913b00c6166406480bf0dc60cfc0e287d302ee118c822405980ca37441d183a922cd000609b800100b20b641d183a926624a0425e813685b30164000815b026e0b647d94397830a02c216cc39b00c61acc6df8fb480b300040ad8fb900b10b5624684a480b301641cd800102b604dc0c982d502860084008838f05b24b5c35584f285b3019c03182d9072e165c6df8fde872f242c08e887c85b3018c6df901a85ab00040ad81370736008400882d50d564bac96f42d5873613cc0004059826e0e9c22483a9073600040ad805905aa032405f802100224d4c0e3931101360e2c19a834326861cd403380630a3e1b8c21b84270c1a3e6c7d58f9f1f463e9c35985d301ba09cc0d282bb0112163c3b942d580b204dc1d383a907361cd4000815b00c64e149a1854d221e0b547d587ed086e07043e942d58e6a1acc16a85810bb50b563599343217e1b8a02cc1370002064c02c815a81370d1c9a9405980760e6c494839b0e6a0ea49bf80210196024c16a93b300220e2c21282d90812035c04183a70892032405f806700c6016400f8fe10a9a3b6c810833f034e07140bb82ff05f2026c11a87331ea23fa216cc39b09ee1ac498886e285ab0e6c9bf802100220e2c23080c9017e0b5497692e485ab0084008838b26fe10fa141c2030b15000609b8283075a0ea400084bd25390006998839b026e0a0c1d683a32716064c0a1800101ea056c2a482d90e9609f42178dbd05a90b66141813707460eb425e928485ab12f409b83af0752064c01a83ad00ce4a948f590b52536489c041835105aa1ca477792d323a10a0e09b84b7026e018c25e901c82b704dc032806302b63efc25e815b00c63ff213ec0cb017e0b62131c42f0e6a032c05f8c870902121414b842d23f5056e09b83a900ca056c8aa84bd24b1056e09b83ad0736032c05f806502b6505c8ab415b873604dc1d680cb017e505c0ad4207a4ce49542f191f282b704dc25e925e826f0e6c06580bf050604dc0ad8207268a098a103c15b050604dc1cd80cb017e081c92783c104c7505c924420782b6064c032813722a60a0c0a1839b0022007c6df924901b6081c39494551d1e4702103c1370506064c0329153028603d41cd815b1b7e492406d8207249a069c2258263060615342a38f2300c618ac05f801102ea09f49018ecf066e0b4476386e3072e0be417b9199015e3a6c0bc908684fb019c8ea805904e61eba131c06522a6019c8ea8059245a09fc15d87b12711081e09b839b02b636fc9a8924882b7019409b9153249612cc926413780ca1f8c13e8137243a4524259921e826f09f41cd815b0e6a064c141803500c618ac05f80210022081c0a181370786098c47182d50e561c94969911b03a63eec21a8437071e15cc0fe823f015e065c37183470f310f0e031862b0736032c05f80110fbe445c521847f1cba153a09bc207028603641cd806700b204dc88b874b0eaa0f0c8f2928904e60b543948533252d1d560a180d900ce01648f1928704e60b54394853325251d2e0108011083a0e2a09bc2070286036401a839b0eaa238c16a87290e561d2c9dd872525a6446c09b909f077e428209bc1d30042004409b8247081207f42b9838c8eab032c05f8481083a10240a180d9006a01bc394872b0e964eec96987a504e61d5409bc01f013602740bc85b1047e090c09b91871cf646e23aac05921464274299c1a71dd5081e06c803500c618ac1cd80650022007c8b883bf02920f0c8b7806f22ea1cac9dd826320824ddc204809d047e091c103913084c71cd406580bf0022098c2188e5c84fb0e6c0ad873503260a0c3f180630c5601946df85330d664b4c3dd814300da45bc8a491310f5a457c3aa90410fda09f40c280f72245) (ReplayFast.packedGroup 6 0x4ac46cb517b87c245ec6c1438b8d260e2a94ec6c5005e0aa41c5529b8eba2902692c5b50b8e16f42c285611a494a4e5c18d9b03ee4a4a94bc5271cfd37b61a28deca2631c1c898517b8926369c29a85009bdb1c1c3478ded0df9232617a88c90e1645ea94acb7b1b12448c63252938f2631b2946c30927f94a260fb8a68a50f2df48918c66a50b149c978528183ee29c293ec14d262949ee11b9300a4e31994176526b829a489e18182eea44319bc175521f8232060268ccd19046d486e0fb8aeca3fb36949588d9494c307dc53051f38a3e4c7a8f5cb7b1c8e2e0a8f2cd891c8e366a8f1cc511b7a354a8e8c37106de33fa68cc5671a312f863628be0a393015c1c751b98c3a469e34186ee8943128432951a5823a41128c3c14d05dd44660fb87f097ef1bb419447df823626823d6d11917de391c5fb423b8dba1eb411d845d0fbd45ee18b8fe4a2eb05a418d850d0cc61c028b9c29f0d16194a8b7c64f0bcd390e2c68587070e390a8b6c79318b11d6e3ad93a888c71a14245852d08c5459e17c851720260fbc0b387a50a1a19b4338930505da162c1c3823722cb3cac00f90aaa29719bc982514983de161a8a0c48b094d44ee284867292bf04744af51178d8a0be40b391169e57028c79551399cca3692899cbfd0c3a2fda898c68f0df944a630a85e6a00719f4801512383ee1e4a3d2c51905f21e924edc35b13b5446e17a812ea233156c30e85e6a21703c414947e3a2161f8c2f582f902ce3caa88bc50d0cb61b8a888c45d019d443e331850ca21700a411b5109812e1062881c4dd2183047c82250bf809e02c285ac29f202d427e22c8550a0e3132c822d1290d3941061b89027823e408615886510951407e2308550a03b0c0c194501783de0aba809c49d02d61432806c6650ec1400e2dc869a9fdb131c6ce4fe98a5a15027f2c7b10e013f8614f84930ca53f7e62983091ac5389e3628e269fbb0d0c97380fa9f9f148c2a04fcba6d211642214fc9819a0c8a1bbc6190a6a0dda7e2c2fb025d3f063838f6c9f7700044784fb9805208f2775c0cd1dd53ed60d983209f6700ac00c812a9f5b00a49924cd199a233246698fab109e332a7d1c0211f453eae33a870d0dc53e9e34383090de13e966f48113029a066a7d1c0cb26d13e6e38492169ea31c2c37e4eef88ba3baa3e9c7d30bd93bb60f681df0b0d3bae11e802d26d139ee5ee8e7b17c93ba626e84e11a393b9e1c08f649d9f19442534ec781de121274dc69326fa16ca464c31711913a3e6db8e471b2939ee73d8be89d17170c34f4e838c9a17b2730c5cb0ac23982740c5550b6e15da1a2c5cb068939de2e58e769cff1a0c97b4e7b909e2f7a73ccd7b259a27fa73bd37d0b5939ae52c8c991af5398634885a89cbf186c6744e5d8c3635d24b3c11f023a259a728c52708da4a82723c48d1f1d118e25284c1073a14fa1d5c3ab08c5257608f811d12b938f629a92329bf700641044dd18caa1b8a6e3c01f047936fe148826e91931c2c464412f8cea04ba6dec29f1ebd36ee30b8d769a33077c2c54d0988da34aa64cc11f1cc9307623b84eb0aa12d2e2e785aa9693015c2214acb870e08042c54a43a1da43f437690f8929f06ac067492f870e110a494c00110d5242e26d84dd1a5123ee08f84aa91c717148d048d7899e3422464c7030e021a4c39c48b5818208f4014816c90fb115c15b486389b613745e5485f89163d7a42ec36f10d51dee06a877a90ab1a0c71e4853834a32622b5c4610ad5064e3058192824703dc09145b1807a16c2404c3af1011213e30c90709057146c4a744c38916130a3d7c5190f5d207e28f935c900b16dc730476d81a61db23b0c2f50ec11d7e386875e85c302140448e831d02021c73c942b1cee522c74586670cbe0b820b9c6c30d8a05cc01586c102e203349b481b300111f06031862b0f821c723fec6071ca11d1638393828bef17dc3a247ed8e0e4c5a2f5c5eb0fc602ca11dc3e7080200b41ad8e4704751f8e00b82368fbf1b7436886fd0e06198c173850c8fb7167c38b47d38c9a141a3d7c1670a1d1eb636f86dd0f4b059c3ccc50d0ce24c023b9c085010e37f22f5c0c3046e00b420042e18b3e16cc419417f90161e942f580850f320b840418df90ee607040bf87fc8f4b202c3cc85eb05c237e43b981c110160b843cc86070106022420c85eb1bf21dcc30584090252070c05a87af0f8a0dc43fa81190fad1e662f582e10112020c3cc860b0f4a10641b8890c8f331e642f582e10112020c72c87ad08320dc442a47998bd6236c30586070106021c427879911ad1ec633282ea8f5f02240418087204e17cc81747ad8f4a217c30388628f4b183c30589448ee7020c04389370c16181c42d8799125d17ae17087730da202240438dfb0bd6394c7c486151066485c432860f12911dce04480870bd602240418087049618ec20b42e18da20224041808705c2181c307860d11fe21442f58e531f1217b430a89011066193c34986ff04960c0c14488c71dea1dca170c7a50da2020c04388fb0c22182442f894504960a2446b80850112021c2f58e531f1217b430a89491066193c34986ff05c20c5c45a47a58f4a2014308881e8f4b021c041879983ee09323c5c11d1e1d1dce453831712011d9634286ee8eab00a400a82088e97158c30385868e93036438b473988ba))) (q (q (ReplayFast.packedGroup 6 0x21e491353218d1e41c298fcba322962e7a98bc3e72623117489852c3933a2e8c96192f389264c3a96dc55b0c2e17a2912cb2917e22ecc5e18bef051211b430b9224a5a70c6c98a52c38a462fc2958c52d0a462fd2952c2f922f606bc176437797d62fe45fe837717f54a7e17682ef011e47aa949d29305614a6e046808f05dd4a4e328829f22d949f605e80c50399489e17c91eb005e47f60b1927a993332646c251eb85520aac01751e5811a022c0cd508f85de023c847500da01a41c28c3c46d256945ee0cd80e1039945b66338c4f18fe459629192c8a2970f8c9584fcb9f96110289cc7071d5144265a08eaf185543065c18eaf19c1423e18b93148bef0bac2fb8672a0e31c2c18b8700a04f317c95e8c469f4b186497e4f8f86aa1002795c3e312153b9e33b86c50552159c3394c999a92326468f4e7787c6213a73ac5230a7d39862968e518d0a18643774d9b8ab6187473a932a9adf192418185e90a0633461119186997b172c35d4ca1a4aa4904207908e99330f8c2348412985b0a741574a53829a0bb2527c5350ec9150e30c83e32586150c2f38223060619341778a33829a4af250cccbd1f4e311a2f5d0170b1116362c2914b0b190ef61de8412884b4a8421283e1146628645278f890bd635da527c2f907c2242c30c8a4719921c3c51d8a5307ce00b422e8e771f123572523cfa718a528662128a3307c228649588d629433109451982f907c2242c6b08a470ac2286468285cd149a294c016801906aa080c2c44a4d8c1a3b9a523cd5d0b7a501a51dc6770c1a2f82519c2f90d8a0f846b686191476183428f8a33025e1a5c6688fa718a928ee30c8d5b01220f8469885e70a861934181927d257928ce6b68d6b0c1a3e246b38ee71a0e28662e39406941f16d4320490b8a4e39047c7814d0c9a19242f686f30fc7088c91345eba92239822a1c6190bce191c37844258a8610943f185eb1216326450c490b884a150c3f185eb121607dc64c87931465242e64c8a4e8bd72e0c5268d9b023e4e322a1c42505f2150c4649293121614640b387a51c92088c33882ed24f60c0c18d801f141e2d0c14f85eb02260ac22f5c519033617ac1f78de0941f283c0fb8a3b185a290614f8824947f3cac0674825856620941264a3b83ee4ab2507ceaf19c92096049882492170f8495892948fc72dc46b7875d83ee45b22a1c5430eba242c529835b1c921f8a485c51f05f2242c0b387a520260fbc286867105da49ec00b916492170f8421285430eba394494f91e503ee391c3c98c648fc70f8494f8e4715f91d766bd92db0a321e943f1851f05f2059c28686710cfb0bb418193fc8a874a4c212c3e10cfa0d7c485842522f6150c5238c992535150e4648381227223242a1811f10ce30f42368d248a87286451f8a3b08da0a247b68a57226218543214425921619f41af83e1084a150c5238a410eba355a2a1cb83149a44246a34425921619f41af860d084a0e045078543098e0d7c9844a5989b60b522a1c6c516e235ec686846d264635e49528289065232842a14a0f9ad2409c526490b8cfa0d5417c8a59141e242c20284010a32059c3d2823b08ba17ac11b8eed2262066c2da81131f4a41c458d4fa59af23a6e33f869a9217232417c835f0cee0f843068425070210a45f091670e0e3a6c4858fa505aa36527d2d0450226066c0a68de916f6336c68a828908da3db62e386449d3734346bc8c591cd7139495b4a598cfa0d54529860d22ce283c1aa936908ba19dc3068be107020d7c1f08a591cd61c3c4858e8f1d360b546cb4e9b9c8e40ac2e38d149cd70d549b4845d0cee18345f0841d07020f843898e611bda1f3c728d1eb172537b66788cdb196a397c7284d2589b6151252ccd7b1a1a4c8c9694a0f8cfa0d545078a53880a14643f187a4941f35a417c835f07c21834212842922ce360c2468fa5095119f61f08e9b14b239ac33e8a471932283a34fd01d1ed919f6464860d1bda44e433e8a57023e219c63f467d89ba4304306869d0cfa1a7c5298ee71a4944e65b887cf199d39ae6b48a4d023e39ac8388da5226211743ea8c6d0f2618bc0f785cb0b1139ae3068ded1b4a41147748ee71b4216f433e869a94b33a6c1f091fd1cd6291c5208b9314b244e46ab4a419932290496fc46b098e4b2e296853e948f2dc469a8a47227311ac04b8416a207131c7f44e6ba3fa3a6c73591fd1d36440c965860d22720d1496f8e64a5d70a2432152df823e4acc529513994ae047c89c52cb8c1a35ec6bc8345256635d2952d11b199d47f674d917b9ad2293408f886718d9440e9528d7b2206296274dc2f922f63a6c28c81670a1a19b433893050b16183411d4e9b91920f8496592df07ce101422e802d06ba3a6c89891fd1e262dc46678d351aea0a2423585bd0c894b7e3068ded25960f848fe860d25b6137496f869d0cfa1a7c6c78f651a494b7e1f092b0a5b70f849588d5ea5a316d42c452cb91922e0c670828911920cbc670517ba2f64a8628c87a50fc618348b3517ba2f64a8496883e708ba0f8494f92d31d1e398496552d39af2398495452d1a2f60be433b86c50c1a147c37183e125a21c3c7478d78a5a30f843898345253e4b2e9548e471b1e4ace2968e7ea553357c94b8d74a5434a848bd52a58c1a501c3cd85bd1a4a13747738d74a54313441f0879b253f) (ReplayFast.packedGroup 6 0xb546d28db71aaa3a3c2938e66877b35ac6bc914b1a6d03de07b83bd1e262ba21dec37b1ab50ede27191a481ef028c003837b01ed0e2e17c930486f719fc70743618a6a140a07bc0f715b2452c57840418f26010414f809b0abe025207bc39b02ee15cc1688909120a2dbc6b48d3107c6315414f868105620abc0fa81f1012a193424b84990bda1c54122878106f6106204ad2c90ca64af40d1855d01ee1c7a003c0a3000e0e2c04a8bd917962f9c3c18bf2812b001c051838b012a0d8495b8b9e86c3048c3c192b71731048e95b8b9a812b001c1c592b71739001e05180068077136c3bf400785a205dc01d8007012a048c1b08d171a86136c1b9c4670a890d860bb83610d32123416884a705aa045c090836906c630fc47988ef16be34a496492bd0a5205543ab836d8e3607c43c94361891a2da46aa8d01189e136c14f82d51ebe0d7c6a886930ac24aac8388cc50f264ad40f792d0824713740918361256e137461a8369094a192434e43618246123426e82d105aa4adc1b9836906c622544488c3d1672129c95e92c9022e14a40aa87570c960d1e0f8871a8247137495b8b3b18621704625869308da171c95a90711849025664c8c3709c23ba41a38cf91a262d6c47088e507c60a7c340848d1bd20ac415792c90ca603dc09081f10346157438f4007812a00ec1db8c5b1ac2343c6bc890f16e6244c69b829f08ce0f8c209841706da0d842a284e705620abc0f882450fa603dc0038122876f0edc1de8c531cd634121dec3bd09ca30cc5ac8d0d053e1a041f182af0d3607bc2da842506be16242b08f891a1510961f18413083214f41228e830a010ef695b8c33167a119c2e08c570d2641c461382891ed90ede6218e6b19e902566988d6b18aa341c6ad8d690d020f8c34e83b70d3500ee17c83bd00760be42128d2d1a2e319c6ca8925124e2df46a18d9909b60da4233829f094a12ac20d853f082619342478491024202542278531055e07c4122871b0bd2187c9d44d2da6da1d646968d6d89b61e0a696cd2d1c8e34a23accd551ab2313c48586870a4e0a7c09c85df0ddd109626e92b7084a1e6c634442589ba4adc16a842506d231047238c3c884b3144618902b0a4e0ecc29f403b85f20ef40bb82d11ada31bc6a48d1f1b5224f449d87b11b0a36949bb829f06d21a1c964865307c6106421281a30abe157401d81170e3f05543ac871e9adb4d0c61b84e11dd233e42a18d12986f4adc6238c370f06317a1dec3bd1ada358c68293231ac135b69bf8d6d09ca4d4c688537f9af234dc7958d7c9adb35b495b8c591e5631726b6d3531a710ef66988d6b18aa35b46838d5b1ad20f8c340869d280e0ede1db83bca60b3c1c982927b0b16005c36e9374a6f72f3c5ee8e7b97ca0f8c73d53779a921ec46c292bd1b494dd60cd80e101654db67818de91ab20f8c6db4c999a92347c6d2836919314dae24692bca6cb32cc1b48cbaa6bb3c1c9828586a6a71e6c2728cf51a0a3cac6864e4787c6391a9a1cd211b0e4d0c27082d49e07123478153439a960da469053158ace159491341e185f23c1c30685850b0e0dfc0f092269a17342c2728d66925f147c30680a9125d4aa634386f09f97147c306801901520e1c7e552a5a85e080c15482eaa2cf4aa46bd4f078cde159c93d4ee785f2346617682ef055208da431c12b25491ec66c2848d1ad510962548d6a87170e2c5e584cf17f50e2e1c5886309ca2f021c5cbc509c22f7a1a3cc5509c230da051c0a3050718348b387ae814728ec28f860d0cee1b14051837f07020e1c141834725de23c43d891eb244e10940148eed07161762478c08b012202f40638f068f631a6400088ad11e10d1e1a38a3b05061c2c163442585f247ac91382eb0df23b9a1a3c283014628ec385935305f20dfc1c3851f23ca28ec1c0869909da489c77386f9262a455c92f84bd24950a0e05183810d3213b451d84250e260d1c141442581460e1c1bf8a3b1a321ec421249e9811a006c94f47b185f20cec0c1812b003a4a7a212cd1901460e1c1c0837f1476183417c84251f460cec3d889e89f473bb411b49e985f2147c8f2860d14763b9c9138237017e032c7d18485087e061419d82ee884b346451d8347014615fc2da82f90a3e479468c8381070e0dfc51d869906764d0c2ec89e90cca19e4176814d02c6061421249e99dce489c00e849f13d13b9e014849f1dcd4d0e033833d25eb47ac175529d803e033a4f4c6771dce4a7497a80670c6216ca34cc699098e13440ad89e08d334d0c2659364884b028c1c383810a3e13b403d813d0c1a4d74212843f08c21512212c3e1084a37a434c92cd13d14d0e6b584d51a0d34663898a3a86ef0234012927a85070ddc958925e814728ec28f860d26861c2c1418fcb1a32028c06481cc8457455c8ec8ffb240e43dc918827f0576050c06c822aa6cb132468f535da2ae47647fd90f724620aec0a189aea6a302fc9ae53159d0a4c5268cca3b0c1a0be49b286650df2346417553438a3e183417c9351149a0a0c7e5934301521a5477382030b1619bc0c2927aa6cb147c3068fcb2686022c0548ee7244d4d4630682831476147c30682f91f96022c05480a31a324d749a89226a6bb032c7d1848508714d4638982a906760baa9a1c2f90cda19c424f858b02c64c12141c02d00321594141532990f6)) (q (ReplayFast.packedGroup 6 0x16263068fa305f2157e19182ea89cb157c272848d05aa136c6208dbd1a4d13966bb8cd316ea1394688455f8a4e3c0c8dc861918ae3e9c666455d9f96147c3069351262a1612280c3bd0a02157414f928d10be33622aecc630a5a46e2280cd5d19923f7c77c43bd92163c0c29383e319724bc462142838496048c0aa83bd050633c43e78b9285071a442b08283029a1404294c2f90a4e14a43688f430d6914a69ae8587053a405a20bc1550d224b5c2b082f90c1a147c51d8fcb149a07842c3858511e2057c1bf9227254a077437d85aa877b105c8b383bd19e22e4c6ab8db31b2e3204144846b0d16123432286430b22026a1dec3bd0a03336c3e78b7a877b149c1de44178c1a3f2c1c5814d011a105c1c0858509cf4cc498a4417a2ce139c7818d2b1b6616fc20b44e79b1e336c68a8b7b09cb16fc254428385063c0c66d928d18c90a0e6af8ccf250a3162125c1550506092c2e585d10b6a048c2728ac9095229ca272c6190c7e11ac2368caf09522d5a270cd391ac635dc24bc3e31f110a0e141849689630c8c1764497892e3b9c24cc1af0645125e0918fcb02aa147c2e8860d11e2092c2e585b505f2053424b866f0552080c2c5837f266247aa24bc497093229cc7818a668933126456484a985124ad4320846d0a6512666cd8f0315f5125e53284971aee334c30b8384892f366c30c8ccd070b0a24320424b814605542e8824b08fa172c2da8385024511fe00b802910c50e1620b83850c5a12441848dec84970a0c12543bd877a1a1c9788e5f0ddd0ef673f8c7a8497048c0aa85cb14761abc12585d10b6a0ef40a68ee706060e161c28b7b16aa2e4c9428b42870b0e1424886870de2397c8c3847e8923319494b8c7a884b00a4016849e877b0ef420bc38517250ef67818afc870b342495a8cf0849718b414a8ccf16e235ec6ba82890c364832091c15502464c840aa81230e0e28ec17c824b0e8a131458383bd0a32059c78384ef082e0a7c15882af022607bc9ba83850b11105e62a9141023a26ba1dec7071476092c3a284c505f20ef414f82af03de105c56e8af705aa4dac1af814d1e0e162220bcb6f0f9e332a1ded10906db0c0c7e043618ce2127493d801710c5092e3838a3b0b6a17442e58b0715ba123c322864108d2185c68d412396160be40aa81230e1e28ec583824b0a86028c20b842484970be40aa83bd02461c3c51d8b070c3234c462386871f4a1bc418180a305de34ec111836109fa394a091c12306da092c05182f90c3228642a18496884b34c42a18d5a870f0be42da80a30c3219042128b650a862dda125c36d077a05545c18d4719c20a241c380a3170633841448d6905f23c1c6c1848d0922088c124824b03de024c2c385890dba0d7c79d819a89230bbc18190c0870f16d42e8864508d234721b6c3bd02aa0e1c1b68ce3127e2e1c0f082890b6a172c32086171b450db614183bd06da0e2e0f080c906463b9a1b6cfcb02aa0ef41c382f90a3e18342488a3b1e0e172c48f86190b160db41af848d09523b9c089830303364cac2148cdf07162e02248c90716de332c0f086190512283a1c3cb83126a369c670828903c216d42e58da10c3619020f0c51f0c1a0be42c68381070e23c40f0448f94d210961448abe877b05540a68167077a1c3c51d8425091e05342488361082f317c14f82b1023a27921dec167029a0ef4212848f082e12466a5936b1b0d105e20b8cd51f02317a20bc48d1bd24af4281902714321b9c20b448f9ab634c424992bc884b35a46c18da706c312341b043bd82ce055451d8aeb077a123c30c84250922125e66a8fa718bd124630c816705f218347e5814d011a37a41f084911856234c34393150de2161c18192a48923147c7d3889d16824c541c5c289071510960a6836d1bd20f84212448f82ce3f2c28f860d029a0234671893f170e361c14493151bd20f841c586170bc6368c95685cb2291113e30c851f05f2366c144838b0ac224cc98a44258a3e18342da863f08c210660c2843e882f177c04d43bd8a3e059c7e5814d011a360c5c189351b4e338424693150512141c28183e117ee0e2e30686430c8211842da843f0b0e024c0f7824e86db2ddc66a82890b961abc14a862d24190d8e2358544868f0c5c84741f186d24c2a0aac0a3000d048e67187cf170d028e0b385192542143a003c00701462fcc1bd8bdc8147001c0918be701462f645fd848d22ca3022091c0a3000e05540f883470246137495b931e824713740914347a2962f3a0fac6150df907c65f284dd256e2e8a0aac37b17bd03de5fc854317a5025608e87d8800f028c00380f7012a2bfa090c75b0b9102561de848d0242055404a8ae507c64b2429e841309464a4a04ac3bd02420554246817705a2352449e893b170a4b246378793053e07d40f882b1096202520aac4c71b4904861de848d05aa129c08981170242105c58d834702aa452c5b44155891a0d7c20c82f902ee0b442128f5f089e4af41b192c9029a0214294838b02aa19943ab836d0b9a4b5c7b286d10dba1bf4380819b0c520c6c6f0436d929a0db2227cd510ac217342f54425891a45b220cc29d053e0e2c5198c4e868f0d7c246817705a2352449e893b170a4ddc1b192c9029a068c1c58155053a0abc1a38756882f0ef417c841708324db48a58758883335242a18da8882f) (q (ReplayFast.packedGroup 6 0xdbc98445eb8b120dc48bb85b50e8a1646262930889571464255455f8abe474452c858d987a2d748918bc88abf157c246858906e20f8c96482d50a7a104a2c4cb571862448c5df455f89b615761b782d48a870474433453381ce01fa294c37105a9118e990846289cf11ac32244e18d1e44e2255c6130dc5118e2558463000e1c1c17c86c50cea184c371851915d112ae2318707000e1a3c17c86c509c21d14262824b15fa139c56d84ab0f16279a255c3710d5612ac0fb811d131d139e5f68bd109cb0dc498444e18cea184c16286e30d7214641e883cb15f22b6c1b8846b247912a62ab829f0923124c18944638e0e1a3c16286b9098a3f3a227c6c524f64c04014802d093e07aa091c0170052048a1c3c9a1174e4ac498741558d8a17da090c4cf09a6270a07bc4c9099a271a051c46b1985001e0518006807717443a24007807603dc51d8707000d03de01d812102aa03dc9908b2b0e0e2ed4144869e81ef4c841c38bd7166203dc5dc4387870e2f445948bb301ef11ac07b4387a29629f2085c10b027903de14480f6861b03bc0e680cd090503de97583290c2a0c0c3f6403b824203dc5fc803b070e03dc0908bf102422f5c5f2846b133a137c73a40f7824203dc5f580f702422fd430c8b9f0a5a4bf207bc03b02420c3407b8fcb000e18341c085d10b0a159c2b2932881ef0c3409082f901ee2ff2186c03b061a0e1e1c08fcb0c1a001c17c85d10b1a161404684e6861b0c340908be9024212345ed92b125910c36090937b091a149c9648fa5173500ee01d800683c311641f3403b824207842e5803b0e1e28ec9bd830d17a62fe45f58bfd07c61eb2186c30d17ae2f246b68bf0861b2a041868bcd1ada2f6a186c6190a4e0c346b691a717a90c3673b8bbe807707842e585b5024200ec51d86ad061a2fe45da8b2b22660e12186c30d17622c9c8c38bc0861b0a543168387061a2f0c5d98bf11652136c30c828924510e1e3168c0b166a2f345de8c0709b60a2430b9228861b0a543168527061a2cc45e48bb91806136c144861b24510c363168619061a136c953430d964a12a45d6403b83c2172c2da812105f200ec5fc838717f900ee23e82950c5a489401d8baf061a2f5a0f0c1210922118c28f8fcb0c1a23c42ae837f09c22ff45fc8bb517be2cac43c8beb03c247ac0a68de907c2113a270c491024213845938be517822fa42728bb089c31244231860d0a3e23c42ae835f024213845f88bf516522f0c5d984e588da186497544e194b204844358bcd03c2125e293814d1d79118e231812117a6118c0908bd108c612440908bdb175e149c9788b9a88c7048417c846317fa2fe42a18bea88c7118c01dce7b1ada00ec5e4446397ea2f742318bc2892304843878a3b09222f145e98bdf17d60da426482d4892312445ed8b9b17a20d845eb44918922125c6b68e7a892f2f3473b8bc889232f740f88bc2851713bc970403b87c61234485803b179904860518120824704ac9ba412182aa0484990849702aa0484299812309ca0a2c20b8d5e85171c3c51d852905161ad433c86911cf2138414f84908a534b7c6cb446389b6118a272c4970246452c7308b00892f0554090853302464c843878a3b092e355c69a8c4d1a821a1c14f84e18a4e123417c86530de6154c1818f03029a49c429444978e1e28ec17c849709ca05342af84e1188614b47d2455f8abe18642c492b31a7d162617c8f070a4e14a433c86ee8abf31446a28d53053e12342c844978e1e28ec2b086910d6a2b6c2628497091a129c2af811d029a14a44eb455f891a129c781811d13ad13962af8adb091a13948f1455f9a721394697453382aa048409180a30e1e28ec2e885cb0b6a4c842af853308d618fc30c8617163114ce8b3846b0c7e3494299455f95c6157c236863f0c32185c6a9455f99ee340c61883618a4e3e92090c121049739240b3851905f20d82090c15502421c1c51d812304961402298cecf056114be197828916d914061628742892f310c1de89ce871701440cd428b898a0e2c145441798b2277c1dec4930a464c3a145c28b1a690e2e2358e7485070f8c95e864d05050a2e96689d4849716d42e885cb04960e2c55e828b08d618fc95a861716f10e2e1868ab907c63e24561430d85160f8c2358f89256a29b2145ca6305124ad4320846d0c2e33f2141c5e70c2a44c2125cac5049611ac95a8a6e84972d9c8c38cfe8243028c125812302aa0a0c1c5858f0ac21a4420b81211602163c2b086910242452c66387cf16d5048634b8573077a125c30c8e2d0abe0e6c2808b53185232ec46786871f4a11ac37885310a5e18fc321830d051604822afc6190a022d4c6598cbb26ca136c236841b094a190c32682430bd114067d38b3f0abe311224bccc90c32291a1dec2f9077a0534294438b8506048c1c5850109c216242468497171e17063e78cec892f164414f84968b233d7c24bc49718a1140617c85910b821a0c30e855b0de217a4181822305de0534280437d86fa16122e0cc6319b216ae30c8fa68b23242c29383e3237233049788c4a8b1335146c98b7f19ba11ac30b92ea8abf11ac97544e59216149c78183e3237234ca1c5c2830496048c17c860d0716057c27283810b0a3e8c337855e89cb3f2c1c5814d011a15741af84e506fe057c30685890cde47ac2c390b51135) (ReplayFast.packedGroup 6 0xd1c0b3814d0082191c245869d0aae508c6ca469d8952508c6334647a8462fca2f6c3e90c8e0be41a380410bd90fa61f484678082119c1bd8041161119fe245864b8aae12a2233c6491ad50fa6325867f0c96119c26383e889b73ae425182b487d301041f48fcf250d0fa61f48bf288cf192c02084db08ce31fc8918b9088cf010432584db0aae119c0fb83111689119e020864b0d561e4c2338c4e89b72e942638c090d1a122c2ab84a50ca60dc414e84db17b119fe26e8e8a8c97010432386428c93170c74d464789a23a2a233c16708cd136e0b384da8c872dcc30fcbe7082f07dc20b45ed829a059ca118d60882f1e4c62d40a3837a033a020c0a30082001c58140a38082028c5fc8c6d22462e0a196c24f1f25028e02080a3065a4c8420b85f70aae2fac62f8685053e194c2458d5a882f17b45c3432d80820cb4051841688a30be401491fc882f105c2288b870b562d02228c4510bda17de30c8a4e8bdb31c48918bfc88a32fac8918c5e882f338c66a8c2b0a6a3e921b3c6851fc10cb602085570146092c1968b2b16ee2d0424684a8865b0104196833d8b6a1402196d11908fe2ed2125c24b17bd0c561ca917084972dbc8918c54814714640b38675000e0be4125870f0629025634393190ca60c0c19e40418082001c04a80a3065a0d9c20b8d8886cf001c04a80a300823984196cd8d0a4611446b943159c924864338861306ee0bb493d81bd062a0a9e1b3929c812b0a9c04a80a3065a17b420bc52708a2105a2f6cc6522462dea2f1c4c726110cb617c85e30a5a0cb22f5c1f7148102561538041014602546cb8d7b07d3148c22840958aae0fa404a838688a3131c2a0409588a2123404a89b509530a7c189445198ba4bcc4f143e98aae148c1c3cc691ac60c4614f868d06210dd60fb8804854f010415380a325621a14377861925862fc2051c0a3000e0be40b38e490ce20bb4980927b003e0c5433a870f0a32486430981bd28d20d9e1f787ae854f01045d382a717ea124c1c342a78d1a302c2ab8889110e0be427c81671c921224338930124f62fa411181d1098e12946f8865306e20d9c1ba82a707061c6c228879507d10cb67d285ec8147092c003832d0146010425485eb0bee14b430f82f91e564bc463a461f8d0a1bcc1848c488bef353c8a58dac8bd7363429686850de60c2463044a999ca339c65f8e7719ad04e634293fd284604e4181814d067b0a7417640a3865a010412580a309520cf22c4c52705d64c04181814d0de6192428144a985f212a429385890bc61a14379830916851626254852705f20a242f192f1174607dc1248223284649ac9fe44a989522dac8a58b92895312a48a58c0b03ee1e4c64044a997b607dc3c98c50867b0104125832d01460cf4254852d0c3d12a6254861917e207dc29687930bd912a67d3852d0bd90cf62c48b7e81470be42f5852d0952178c051868528461bcc0a683030a7e39fc37782ed05de133c67486150cca19bc19e8b4b196917ae6638cdd229633c2209c5271ce6104a2f1c5270aae186437a8d6f0ddd104e29386f51e0617a41818cd0849f0f84144824f01264ab475c85e306be104c975458997ea07dc3c98c68865b1624003824b00820cb40a685eb2846001c2968e511b1117aea118d8c8b130cb40a6824b0b1217dc2f5461f9ca22dea2fbd4230a5a4bc42f6c6850dde186463245eb8a5a508c2544589865a0534020824b0b12508c5bf45898b12508c5fa458983ee1e4ca118c688953394466d432d800e010419684a90a5a16243428e610de60c2463a45898a5a394467244a999ce1f3c5c5432d8082092c19684a905f2147c2c4830305da0bbc14e82230bda0c242f5855f168517b629685eb166e3e945aa4589a7fa0cb2254c2f909520c0c68c44a98d0a4ac4379432d85f2147c020824b065a12a418182ed05de0a7411185890bd707dc4124589968e2dfc249868d0136155c5c944a9865630bc66e84a919e10cb617c8bbd166a0a242c4819b0126387c3f1832c8b13044c7328be88abf155c30c85e880834c84020452f938a30d42a18d0488ff0a2475783031ef61fb2209c46108750e0e2ab85e880830104383868f09de3aa2020c47f00821384262800704960e0c0a6841328461e2c4f389ad0f2607dc4c7441388263f3c2974413a84633221c1c2f924fa147c20982ab070511fe23f814d02ce508c54044db8a3e12ac17c837724f60bb400b801f00520c6c51f44ab87de143a23fc0410a3e0be493e84e108260aac2338383a5a6147c8bd81cd278e04ac0c880c300320e0c9b4843a88cf147c20984638ce23922209c2f908fe49ea1b9c017145901069908040850707dc157404185060104231800715a22b7c23388d70a890a0e020828305a32f943ae8b708507010414182d106d6119c8bb85b50e8a13142a2428388c60104141824b1a090a0e141837305a32f3c621912316c50a0e16882f90b120f8c1418df1029a088c70582ee85a332c45d882d106e7119c1b583e308250b465a891231849010623180070cea1c1c17c86c50abe01046a68d2306d2136c16a84ab1b1101062af86750e0e0be40bb86c505a2010456884ab09b60dcc69e4041891a01046b68ade80832f1c67d88eb11ce30e41f1829f0562010489886472251157e33a870705f21b142af85eb09562bf22f5c5eb09b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2fcc6048ba50926155c189423b84760932188c01302564792141c1f714c908ee00381c10506001c332832d05a2122c11d4283800e07040038665053a0a0c2318311065a0d8423381f718590cb638684eb1d510c462ab832d09420d1c1888b3e865b1284196422384462eb2233c48d0aae0b541b784a916710d8624685570aba0c4c5cc43478cfe30d41b78360865b238c5e14283853a118c5328557065a0a0c2488b9c867b448c619432d85062f72153c5c50c320d1a11dc4a506de1632111d01f2569048e11d8223049a0be41538123067a14a40208d5882470be40b3927b000e147409142a785f235f415380411ac10a9e2338d78844708ec1968223049f0704003422385f2088c6db8041054e3652111c24f05f21a1430c86f106060bac111838288cf0be40b3930104461ebc1f08df0849f35f42458b9519e6001c28e8289054e366426d814d0a0e093c0fb8c0c854f001c0dc82a688331a4424b432d800e0704196841905f2001c23384a1008215746954467808235ea20cc32d0832001c471849f0d2217dc386851d08ce30745b0446788ce170224fc41909f219d4003851d05f2113c0a684a10bee238c24f8b6089431c3428e8c1c893f238c3868c1d091a32dc283824f03ee2f3224bc70d09d6173c35a44198bee2bd2196c00703820d6455e832d16f6365c632838786123aba196c557000e14741ac8abd08320e1c2d58b3f03ee1864196441995322af42d58bf4854f0be41bb800702ce49ec0df82a686b3001c17c8167037212c20aac2f9000e1c2433a868f02aa0c5c36283590ce5104e17c831b02be0bb21f4d1510d6645aa1acc15f0cea025417c8377000e1b141ac84ab06ba15c400b838f08250d7627584e0847708ec1ae824d07d22dcc2948b6887d30d7411d824d0926125c2ab8419093e14a41f4449f892612a462d44979af23cd46aa441986ba08ec1268be70a522f621aec23b012a09346b0833d89ca350a126c2f9000e147436286131f5508ee04a8007093e093424b849303821a3c33c823b17222d1404dc557013508ee04a868f092e001c17c837703ee0cf40a6815f0a0e0f841ae835f0476448c450435d894a3ae46bc433d8d1e1a4c17c82ed06060d72126c0070382127c250833d049a2dcc3c58992849b124c04a80070e12114417c837703ee09340a6815f0a0e0f8437e86150a061b5c20c84771f7604e220cc51d0831140e0af851d0d8a0ccc33985530af60d7c11d8953065a2372126c095000e1c2417c837705da49ec98081bf089e0c6c00f822328d21b5c09c824d01261bf422e92ec867b0254003845105f20ddc3628675089e0ccc3398553067a124c28184a91091140e36282f9000e19d41bb8451012a113c199867302be124c1ac84ab0ae2005c0a687090a3a141c1f08c1d071e08ea19ec1f7067a15e2250c49f012a4a1c04a800708a20be41bb86c50cea113c19986730aa64a542508b3f06222db2250d1190b6a1d1427585c50a5d127e00384a10382127a250c68f0d26302459984671809127e24f800705f20ddc2508be7166622045dd82d506be0a2426d814d02be140c6f444db85f2407417644a1812a001c17c83770cea113c0a6815f09422cc4593884509562cbc2db91770b1237a2250c2f9000e1c2433a837708a20254227833302aa0c0c36286730942136a2c4c35f0a070f8411d44a1803e0084031886f0ae2128442e82d489b70be41bb84ab1d5e2ee42338bb68957001c38486fd0c5238921aec32b09550d661ac835d047512ae677846719d5128627584772665127e04a80070e12114417c837717e619d4347844f0666127c59487cf1765127e18b815582aa1bfa24bc68f0d2636545be8d9108cf16dc30b8346882708ec98893688667057c3628663093e00841ac835b0477147409c8185087504e623c8473019d0256003870905f20ddc28e816724f645d43d79117003e08ec0df84ab019d010629a8332800f104c09c8007012a01046ce84cb1ac9104e09c8007012a01044568d9c812b001c09c864701290d860fb8eb88667124ca00830314a6140a125c1f709b504e62338095027213443cd413984962a34552912314e502561258041000e0be404a8daf1b3a35c46d581390ce20a7463b86871c92362c246890b0666104a09cc0950082001c1258daf1b3a35c46d582f90c96362c48584130bbe04e204ac041012a2e145fd81f70f2631ba04ac0410c82092c1b08b9516662e442ab80950ce22d147248b7d091a157a04ac041172a0be404a8b7d0a4e125c250455f853e1a1c32944a185da4be45a2409580822e5417c8167168a3924244852d01290d86320824b06c20a74338804109420a0c0208c09174a155c3438e4917e6123432944a1853a0a0c60643618c82010412582f90bd6190c1b08d950a4e3c0c0a682ed25f231fa1b0c5570082190c17c836103ee157c111858918ce0a7c34384a105650d860208ba506c22fca2f5c2f902ce146498082230bd6192e17c81670cf917ae60685eb1905190e6069123190519060208642882f105c5b9424b8496001c325864106f63592325c641000e092c323cf1315d91906125800700822c422f6cc09224631fa1f4cbd92246313a1a3c7f10c8209041c1424b87d217b417c834702ce092c1bd80411b4a2fec3d8864b18dd092e12585ed8bda3c4c2f683e905f2) (ReplayFast.packedGroup 6 0x14323cad09f0a151e0e02b820a8f031b04304812e8eff0c0c7be477d87fa142a3b4c0dd08964cea211c057093d0e4e21183928ecb1c3427586b48ebb0db4195475b8b3e1654927474984e61d223acc1ab011a03bc9c84757835605b22f8c1990be1076e02d81da8e3f023c0458265100d07b69a5823503da17f238ac33b06621b8a318c5f90c611bee2b185fe8deb476415d92308de70c0c38046e781b201ca355cfc109e11a7e925859723b1016622a81d300b11a762fc84008d2b047c43346879192142a33fc5dd0c5d130624584c08cfb0e8c941464b85ee3802196c56100ce0cb2324c21104624882108c60b1c05002e0e9800b0421191e28d8c1c855b02b415646438c222b2a2d8c5f91ddd064e17b81928a5f03542d843298a320ca224bc60f0a5d10f63628496887710f436e843a80b3167c3be805880df01bc00182128c830a44067412780aa4c1c093461fa60e0d6a03ec04700f917de08f93fe8bdb03bc9f745eb8386178618c80ce8bbf43dc7fd814322ad173611e826c8b83149c98c45ab814236fa2c6c04b00f516260458091088115ee04680910a2104463318665022115c617c80c5064627a22aec3071345154e0d783208a5f159c0ff85868a533bb411e450383564c9227dc02f02c64a7a124c225049112862f284a109f513e653f8a7b06d229f2272c08d011e4c0226dd1ef1eb646da26acfad046912ae91592410dda491224fc091093d11462b1858708a212a602b858489434d349e682430bc1127e1aa802e892f00b401486c3264a4d5c0668491a7660022125c563049505760ae81ad02211236918925f0dda498a233c3071821118e5528ab5060a2b22210c42128c62a42228c5630c0650bc2c3444f80a21e8a125c24b0bfd1086184830b154d105e000881a882b0c1c3794413815a3c5a1bbc30513750d9e296853513c90486263812086bb148c4f5435b80aa04aa1acc51d1f55040e08181050ce50d1e16286b6867b030c06681cc865b172c34885ae855b147c656424d8a32142a125c60b0ac60ab42c381ff0b0a015c30183550496024417f86770d82093428c832d0dc61c4c19e85190ac619dc360869125ae19cc017810d0a1909361aa845d049a0ffa156c60b055a092c2b1860b0c0611742c1833d068a169401086c10cee182c17f87130dc6147c2b186030a320ffc01581ff06b63cfa19ec5630c160ce6188860286530594194431383320982125c60b055a0c4c1254329893a1432189cf85037e0a6a156c2ff04da099c050829a84970084360860b05fe14747d585630c06117404881ef03fe0804125831106260ab433c833d06720d1c3c98c830652307a1a3c76719190cf619e8bab17763034194c30706510cf67078a7e865b11740488663093a00bc96b863286270bfc305828504d6024c2b1860308ba08fc010851d0d823eac0ff8201049616141af82c703de02441f085dd0622163c9be82ad0cf20cb4189863d0672106c57243398f26383c54b432d858e08fc189863d082a29f2189d1dd0ed247d2156d2d71c49092e22e80910ac6092c1fe82ad0cc612740178067000218cc2e68fbb257623d2156c45d0122158c33b86c10622169433982ad003a3892188c45d0c65092e22e85630cee1b041ff802b06b60ab433985a50d29008617f8231062600841258231049b50547c240218c16158c11886030bfe11741ff8021049a0bfc05082d181da09aa126c24b0ac6182c11885ff0c06117404882ff049a033c18d82d0849b0bfc19c849905dd092e118832d049a08c42b1860b0c0617fc22e824b05fe02441ff802115660c4219cc15f019d0cce2498506854f14b43b2424d8cee0a9c11885630c16180c2ff845d04960934332809105fe02b428f8acb07ea09b497f91eb0c664b5c2e68583090a110a196c2ff0627059c28c87988623033c168c15f05dd0a9e30586c10a3a47ea126c09105fe0bc4175815f02ce033c01083ff14760ce47c2424b85fe0284148826a8477092c264823a8497278c26b8d10847713344e6415580220084031839107b1048e24d84008083093c3248040812b135426c89888083025409181550081088e21086e280830c4c2ab82f904464a1c1a3829d053e0104641422397e60934606829d0081055617c816702aa118c25841558372001a091c155024602541118b71062213245ae42238aae088c1888467164e2dd459e836716d9088e00383590cca0cb411d4155812a048c153822306220552111c2a7000e1c34262851d0622092c33286b50b6a4464264822284970a9c18882f906b2092c16884c900822f32168c4c917850a9e18882d106662fa41538bc086670cf426b912313550c462508006812b048c04a8417012a001c091835d0477119c532409582460254003823b08ee187c1888671053a392412687f708a10c46003823b08ee3eec17c8377082604e211dc0070e12131428e855082ab133426489c8812b048c262800706ba055404a82ab0a3a0be40dc83110475055649480012246224a04ac68f0cea0be404a833302aa113a233c4cd09922622228c4c91395105e5b984cd13250cce04a845105f20ddc00386630666113a1b0c0c106450c4e2f68b9084771c2428e81390aa1048e745812304760a743388312868f4a1c24986530d0a190c5ca43139c92093420b82af056207dc08e8992849b)) (q (ReplayFast.packedGroup 6 0x46ea19cc3390c5923161f885698c1215a2214c4291dfd21b601c83b510d921de43b902c8007016c3a993a903b61ca49eb8003118a01da49cc54b09ed24562408915090a24c630891fa8e9b0794a0f826c83fb074c01b886d03fa1d3439749238c2e2c7210ac215115300dc454404b80964b9a425c449073a212a48ec5630b1522de077845b116d2456240851b090923f6305826e91b30ebc74348bd81e24fba43bc8bd10ee409245ec8bd01e5233637e86610bf922f60d69025206612f481641eb83d608f245bc3d1282d22ce1288296915b036c0ed48a9a69e01ca43dc06301d2033a43bc4bd206521b606d80729093107442445a38b4a168a274c4e920120ea493f44e9873a0e8c80c44e389c613a46b243778aba0ddc4df455d8aba26d2430cc2b061632223e1c2f70f85215e42b8245048240ea42bd037048644b2429c7b713c520f641e8853142e047450948538232046c593483d931a256408f8986906f3ad4883482f905e444c2079030905f1044205902e9053376c4098de2816f19dc05b482189e23ca240ecf951ece167c76c481980ae0e42409c0510cee0d5448a420d8cee005c106480d8cea201e1678e368ff725ac4bb811f12ad1fae33a87eb15d6132c58447eb8cea131c2688af28fc32bb42658b1086cf398c1b38f608fbf1f7c2ca85971ed51f7e76e85931d891f4633a82c71e591f0e17881b305d51efe4b18a45023a28922aec55d13491ede4b387df14511e0e1838309183119ee0a188528b8f04340b644678612119a2c4ca7914c22b02272c2fd02510a761d4839d201504961c7802d0f050316271904480471474203401b8046006c2e185c7105e207430680c5017a21ec1c0847725ca1622011c80d0cf6031405e8023038a1474092811323ca0bfc14e87cf0fa20474466429d8f86047442b4125804624e414e88d90f7e139409287b68f7f006c2e1891c89cb13941f187b78036170c2de894712860cbc41e828910c1139600d85c311f90a7649c829d1052208415183e3106d0a761518023106e0a741978818853b18e48b782b0824b0ac4197864f0c72179a011c67b03820a743db82a300361a5c1658013004619ec0e08125127213941988337111a1efa272c09121e6023c86e808d218e268c87682d7116622a41f188bc853b19ec0e089390036170c3f087fb123a0464158931d053a139445b467b803619ec2e187e1126223f427483628cf7031405e81cd0cf6203440381c705fa022c047860f04da07bc3f548078cf6031405e81cd038e0bf449c808b011e13944d18317053a0cdc4568265124621dc8f281ef1296044c159886c8cf7006c06280bd038e0734048808f0f8e13944d18007062e19bc18182a30c0a252c30a867b0de11fae3b388128f7f004c0118125011620343f588210f7e201c08c80972051236600d85c311b1252e00d85c31295218600d85c310c124e606280bd1eae22640e349238116023c3d0487b8122022c1c0843a9087091412190ce89cb0bd4272483d8c16297a408c611259d1dee0a190ec877700cc3bd42f38b6a0ebc1dd401b907a248c16280c51246023c04685b50e860c8c00d86b70cca3cf417980c5064620644088843102620a41828e3c803716d43a180c7003602f4048808b004e004c047808d0da21b4c36a870d155a4a7c14d86010a1e09ac05e829b1032210c409887b100d248e3e380c50b6a023c04689a3062e0cfc33283351ee123c630688f10702162243bc08b011e183c43b487f933a21fc7cc82411f3d21fe12182451fa521ee183808f051239bc90a89390a4e248a43bc2f704d521b643f887b10ee39dc43649a3811e02344d0c2f505dd26767ce8fd1048e3f8a4cac29b04c9263e3068e42931318342c2495b84da371ca3444078d7e101a4a9c3ef0a150a8e047809114a904561518115056125366f9893b1efd24fea12876c927b26544d5811f12b524ee1d48f66926b036c06c8f0c842b074c10a492d80ae24b41c74933a5122c0a157c64f055d24a653286772435249e33b86750bb524960e9821384e6084a48fc0a504dd2456214839091e70f741ef88f3121f10c46ec490b81da09ba484cd6709d2277226ec4dd09c627ba483ca49023a289a400c1130db21b6c33a91e510022452482c11f141123ce07280df07bd0d9e25b84b31ec50d761b3835d13e923be8ee915b057648d2475c1ab1c25239e0d5900c91cb0c5c1a548858c2a2212471cfd9075a472a470c60f0b0d237607381c691af0fdc3d748d380b601740308fc2803f00b4012801f002e0be497a48cf8a2a14740b748ad8dba1b84135436589220d54004400d8d8a44ec9804005848e0034002876327761c9429781fd0ab20d942bb48a1811e17b244ed22d0b2e474a10bc34f0b2e09fc10b47db88aa1f6a44dc0d300e5225638585e10e010dae1b58576912303bc2a8415782ae2c44443c5b7162d21e658892811515055e2e185bd161903e607c815690df07ac11a486b83660b9c65148638b061e0a38bc5970e2d217e13f875290bb0d442268398909311647c742dd854a0b7215cc087010a41320eac1d504820ae2422c0eb193d209617f860b06b11fc607381ad03991f8e07583d5090a1fcc23e845908811f662b085cb0b0d07960f2937c8f6306b48bd47ad808e04aa3d1c0e703991bee30386fa8f370fdc6ee47998a2a) (ReplayFast.packedGroup 6 0x1a5c41c85cf1035019e03380bf0e8a1f6a05fc28d19560b22033c83100c720fc41680bf0fb61d1406480bf0fb61d142c780cb0c6616dc03380651652018c25b913d0b3e4612031c06700ca018c80a81471d49032606483230b1e032c31988150fce1f242db861b061249d205fc69710720a343e080c9017e19d435788931006055440881c482ab105c05f883f105a16d4064889d106a071406580bf104a055244ec0630c2e18fc23083d906be4cda41fc697000220fc40d85d1107120fe34b88390196163c03287450c661eec411883f25ba133430d918091271f3c40a4881963a458a407c2ff101d05562418154901f02b4308826e8fcb0bfc30783588fb70b1c14646978d2e0a3641187db051a0dec3f247db851a019400e80110fb604ac1bd8881023a42f487884bd21f11f6e95c828d12211bd637a91568cfb1a4435c428d882e0a343cb832d89d64cc2146c83f101e205419685cf01920c8c0658633017e0a6c1cd830900ce018c8ff9237245a3fc48e98287051a1f6a196cb2b01921d0c191881500022cbc3a18067112623d44748309065a19f444e88ec965f1d0c6558001112623b42db867c96571d7c9984b2980ce3afa33ec06700ca23ba2b5c6170c7d0e2e58e916080ab01541c542e98ce60ba4437429d853a406c33e928e853b15ac14e9014964b1e9c7e045678ace07742c3494f881a1db2499c93315050236046894e95ab3cb4216cad50b8610b256ac42715a91cee120905e88df020c0449054888f0bdc175409d888e1034237873b0139134690984b7241d056e0ad84d0963b2c7425e84b324d92c7693784b724e52c1e8aa8b0722892c6e2579152960312745804b078c764572580c49b005d2bf6931863b240d2bee31c9204958f29c41448ac6809301241044a2b8ba228aa57bc7090e6a1c642a84ae392961174108404f809e082256dc1a70ed11dee3bd8ff095a301cc44d803510ed2b2e17b82310f411a7622e869c8f3f02143cf45c783660b942e3491587521d22078c0f1052e116c48a829a9593034c3ed4ac5818203342424abd8a6a367a4d9c2f505d526ae4d584cd099626ca4d5c9ab09b2316a421c84310ed11065c685b7171107ee22081fa956b021c04190728b7712bc259915e815f10fc057843886d716ec2aa836a8f971ad426287ca949704743e54a2b8702299a3f1c46719251bce99687e286571bcc19549e1835e2722429c08b04c91ede3db8853149604645f4437d892e0df234bc697058d267e5cb8a2b023e30520eac0d903a925960698c16834306840cf9160920f2594483811b02322f9a4b2c9e112ca047c4cf499d860a0caa328d15b225e15d48a842dd860a0b72158c119133a194415845ab8bf619ca240c5ab09012a9e3ea850a947f04249f0471981de1c623cac69b147d0a761d3829c8b5714543ca457385fa16aa020c57300812a66226935a9263146c49844a1a6de12824a9c51512a529ce0459402904b1b04412489b8066226a1c9c459072518c622e86308ae3019ca344027804e15c2323c70d0c8d0f0e38483c294cf181c5a742b981060ae20d8c1b12681243e072890e89f70be427d4a6185f6173252cc6910b65294e06c8dca8ae3004c2b84a4781c237621cbc0e1072d1416029931a89d3141427483ad074a0e7c80345058a0a291c1dc83b1201d291e93b83bf200914162829278948b4d549244a4187aa0f3c40f44bf831a12fa51fc0070c222f8251dc66320e128e62b985d49467186c31f4a2d8e161c02514c69125aa507c9b34a258b9e3dd250cc30b27f9233615282c0880f146c20347638c22389a392c67726711c6622d8ede89831a1426045058a0a4a2a240c89109021542092c057024905f608f817c8883186430d8db083f736d430b8db6822b145c30683f306fe1102002c1d300be091c01e80830ec600149dd87250e3202ec08a81fa8e0b2334287850b0366198c3824a17942e233636e86d31199285e287850b1946198c33690710e0a39f430249d98c6617f207bc12101ee341c26b89d8939f021c9b14857939e215c81c4a1381da0732161c1350585283e09a89be85670a8415949f38b02175a4f5c6ad0dc51a6e3048be08d031a0434d491d8c0e24724f4c4c714c9239638582f511c90abe157857893cf0f4423e49e58232047451c49df8b4e087a1e1c6930c521bf21b4c3c306d22b7a4eac0551f660e3a4e7c09310ae44ac123913e9337024c12184da86d33bec1e1836915a10f0e1e18efa8f7f1efc4e7811b023e266a4e7c9dd02322f8a4e5c6930e01272618e870085af0c141858cb683ab0b5c0ea49c7819a3bc24e1c22525b50406080816e809b013405849bf8232052a4ddc9bb0b6e16fc56849bb95a6171458649b78c124d7a498c6550cbe24c203dc04900f526b6305823105ee09b24d2c61104ca09bc37082f70b6210fa4cec11b094d242604880672221137626e89089287250c8419061048241e236fc6d10dbe0d2a4c6d15521ea050c7fc49878a5a3602268c4d113e6131c4f045df8bbe261c85e81491f7d261e0a381451f61134626884cb13b1259e8c1902302864472282c4e9076a40421f1c3e30a09258e307858a92b306dc0c480f30221252e30582310c05251e1fb8c128abb182430880068827184420943778aba0ddc184830b136d250e4a191f1048a46fa4a1c2470486))) (q (q (ReplayFast.packedGroup 6 0xa8c5cb4b9f88b61c0a5ccca1115ca025c5384a9988d625d2007c351001e2a625cbc627019d2e567f68d708cf747d487d915b23ba3ffc33d923497270c640b64a4988ba1bf250bcb731a6e025c52444df9ae2137c6ce47a78f4e1c020b8c17103661c021fcc3f90c4e17f2382c705142d218642190cc8f073ed428645f58bea393c34b8a20860b0c143c1886090ff0bac19182eb03664c0242bc857028621fa41bc8371f512e460a48ff0971f0e5426b924a86bb0c7c1ae4b6996d2186472e4b8d8d864b8a182cca719c60c146384b7d818618ca5b4cdbb1af5118e2318b688f574aac5be43778d821eaa1aec37706ba49ca5c5d4211b192e2630d86f0970f069c8ce4b518a6a2daa2dcc5b908c616dc2968b5088c7118c2918d928b732da42db85b896d3118c6d14b5f84ca09bc30581ea8ef71dec8a743658d961b0c36486c100120d945af4993a2aa48bc15d91d6885f10bc930483796d242ba417c82f106e441204ac09513252e16015838e970711b42348adc970345e474e8fc696ff3fbc91183a924392df6680846b1a3d2dee4c1813515452da61df83a921412d665b48b7a8cfb1c3c33e415596b22df40a39153207a05548ae4b7da11a492c0aa926296b347640a391368c6b18d45ac4b7ba4964e6c7fd4b79867217fa300c5ff0c0202441874b779fb6473c1d491cc94df29ac53791a114c92dc61c48a4496df4c2c5774b6da3820ea48e14b6ba466456415d91da96bf110c1f3406f81b209cc14787770e5a4f5c03742f3806a00cc43b429d85e60a724c9c4d7132529165228b5f26c23fe25b4cb691ff20e947fa4b69875a4e5a5b3c4bd24a12d665ac923e96cb04d454b482d8a2a20b25b1c5cb1ee92d7e9a2839d1fe52d7699e925896b749448ef859724d12d667fd83a324952d5e36185190e49108e4078f85103e104c0ef808f00ae0d5421184fb1f712d56047808b04d9247e48f80ce96a7124c8b94b43a82a203a4f2c3d10bb526f60a190fa92bb25744f289bc9443198c39a4835903e127c209456b88da15aa046c835011a28820aec13d01e604240ae47c391321f0a565c31715950a067ab82808d37147c34d48e98aca23a21d9c665076500760d9801c8c9f1464327477d85ee1df22b2c565168511be042846e82e705cc9a446cd832a04a203cc6cd0d9201e41364173802a05cc36686cb0d8a1b0c02280470a0525660ca89588017017c00543478e1a0d1a4cdc5cb14511c5e1d78716850b0a144cd493b878224ea228c60708a1092e305824a876719c41d9879893c31c2426cc9e10e690dee26c837b152d136626c92b6954f1b4436a82668c471a4c31149878a722172404c52d0b71118e29a89868843108423145c78a2a198455343b38b8e1cd2179c2f3101240141d9900e96a3148c6c645678ace080a5a7c12910ed2d1e11284a50c9a17a2553c66d154e3a225a2c2ff0e492d0e1bf8988890f147438884869683183c8fd44d9899613644bb437d8c1e0df259fc0ef09052cf62918da29677030c06681ca966f4c4c08145b9957a35fa26ec4dd0b722cd6271897c83db07b43004905920a2baa598c50b0db219ca4c7c267009e09aa311c5150c452056384898e8fc7047c253464985ee1922312c51f1029170618585c088cf189406742d788ce308c23382d71909119e3f1830508ce3102597c0e1217d0e0e1128382941f134c5074b2b88d645524c7c98f0df92ca66478702963b030c06681c49603057c3204af78e160cdc380440f881e2bdc206840b21092bde91d84112111103e8459253081e48f2565c7c70bc1140e281819a95931a3c4c79130919b0c1446647c985fe1f22559c9c912bf06bc38040e381c6099a3d8ce850f61023641a895e80030004046499780022c024c7c00115ed1416000850486fb00041be471980021c62488c0012725108e0008422917b000445e48f580023b7a051c001014522560008894914300044504641800219022f0c0010bc117ae00085ea8bdb00042f6475980021d6227dc00109f5127e000849e91db00045594139800204e2474c001131d22b600090aa913b0004a34489380023b8a435c0011bc120fe0008e24819f0004067447b800211ea017c001005d20e64338a92906b047c08d899690630c3c108469b8ec61a6c020482d8f32048c28747db8fb62b32411cca30a1d206e30892fe902b0004056881f055a1d640cd480380021a4c1e188948fcf18447e2478185fa147c3c047db92e61e2c53d42af83ee0aba3e4c611015a09b23e1c001078638923e0c5d70e851eee31391308f670dc4740477d846248844a546978a2e0fdc4a3886b0a1d1a1e0008b010efa00ba2fac5150cda198428585f51d11193e17c8e56861f000418746238002226457b8e88882f41c433185150d0d0cb6311921685b71194456428d8c161b8a140c0010f4a39241168b00839f1a4c4e586fd0606185416d80c58c9e17a2032c60d039d00761738170802300043058acb0462252c300866f0f8622f2000c7bb10460314000933100ca007400884cd025607043d992dd21850316062832d082d05561408ac880b30d3c02c40c5818a4cc40e08000818b20e43d98823018a1eea065d24b23b2167c93140c98c2a3d4205fc60b0bfd019e3f281c480c7022404291248003000440d93310d2e018c275883880c7019c00080631062) (ReplayFast.packedGroup 6 0x7fc4ad409180f20cf40a0820126d201e428f88f106520242100c02b00320dfc09583f882a704ac2814141882603bc1f840bd80f202460ff8b4280f3024405e80790b060ab440f8459037a06dc06740c78d8a3bac99340798a3e02b440782ff0c1e19dc1a086690cbe199c3358079087a0a4c014835b033502f60488141015a147c17f860f092e15944748153002a29844cb833b09f5024604880bd018e07041f841538282147c33b881b0c1e06740a98f8506820d241a188bd0cbe199c39086b70b5230120a9c0ad0aca080424b81410a3e183c128815287e3104c15683810909054e33b81530a521c5427d41418a3e19dc40d80ad05fe0ddc1518569028206f40db80cf07e23e5c5ee87fc8ad31b0428f860f0cee0d040de81b7101e160c1568911103d050615186c10a3e183c33b8341037a06dc7c28141118a15c42d644818da20bfc050890a88cf183c1188bbe864b2c0c1928b030a5a3d1456f8e61054e4acc5878615161a15a41f083f7255e2be2192c4c715d90bae9338b6722b90a4e33b858b0d9219ca119c37b120d050652f8466824f13840a081270d7a1c3435c85a516fa01fa093c14116b2050435e870d0d72169427085510dc2147428a86650c5a0afc36e86610466049c3198b7d05260cdc09485df139a269c5a889c485270a4c7e487050b7508ce316872316f1049e0a086bd0e1a1ae42d286610aa2146c28e86dd0466175c2c581270bbe0b5e4bb897503e225ca119c70d02821af42a8851b05ae13a411942d78b060e22119c4e102821af438686b90b4a18b433086650cc6154428d851d0dc21b7411982390716120416b87cf05d608c45b08309167108ce597862d035e0c441928603046208cc09488630bbe103c4e044818a3a08e4611848116d50506270870d0aa2147436e853315aa266c3168acf25b218cc0668445163a0c9c19a814114f62a4c56686951409050615f851d0a3613a452393070b06233c6e688e311a60e2c0a084d7099225da0a0cb7f106e09d40a04acf8e1a154428a851b0a3a0eac5338127260e04f4567808d811a2b32567d0c5159e14d456b4ad58e1a154428d838909d20e2415f8bec89c33f043cb833509c122d62d38ef28b770b5c1c5c5bb071515ee2758ac885a317d4308851b0e12196c36d86550a1a1c040d9857b014a22d416849d78bb62b52430c9d708d627d242bc8571087210c4304c0586f607ea5ddcbbb1665300e10288791d612ff615082a514e92fee17e86770d7e1c2c2014bd58d2232f2240ccb70a6a32cc28a80af09012f4e3488bd492972b6c4a54b7797a62b02471cb7711c60efc1d28fd683ff08040ff802e947340f415d90648f0b10441bcc39d0e6e1e149d3834f10960de42c78a38800b074c002821297f30f3c2c64b8b8daa1b4414a879d113a09b255bc5cb11c110fe003934a8117022c048843e92cb3fdc7fe84fd1f991df617b870b062e1df2057c5170c12259405747118e22202633b8ab685cb0b9474941e3884a078a20fc8091715088e20f822297ef06bc7e04bf5867a18ca440c4cd09a62baa268c4d1228d16ee2dd888097e71d5c3cc44c18a6a13025f8d0df1fce050c8a14bed959a25cc5498369026a13348b44bc7978e066a5c2c79d1425126624c92c493b700545c243ff93b60ffa5f5c13515352fa619e8ec6956f183495f4aa992d21f3c4b84a91826a2a42466ca93156e23345544be59f9a466c1d4919897c3421c7d083a921152d765ae8ffc97bf1b54369819b03561e8a5eec45b0c652f5e31e925c97ab172c35b4bd3851229aa4e7c1c102b509e62e886b683af075c13c89ce97a350541374bcd8c5e44c2474c497005e08044744bcb8d86145c3f34bc98d32241c27b812922292f1e0d58a12978b116c4ec4bc38cea1afc3838810978313243f141f583ea0e125dfc56316f115ae2df856a8807147c201449f893e10fa5dec11f15e52eee5b9811f14352ee6709834a8c9b12943268576908721dc421824721b52d264ba837112ed1a1e343896892a70f943d8485387de208a1fac3f505591a1e0fb896a8af307dc2bc46018c02180c22e88f4845f08bc34340eb81d6110a00fc22d003d0a36360828c8af7146c2bd8953019d023e04788528153147c0548b488f9308bc3e448c588ce23125dbc16326012e1ea12889a8d0f146419486868af347b42bc41a383462e1c88f41a3833e068c8ac48bda79e22f4a488412976b0f2c1e8881e966303ac8f94b018cbe374256dc02d1bf521fe836859f21491c16118887e8c4b0fec382456d89962bd2250c38d1bb20f621fcc2ff0c490af62b683f88443002411084a127f20af24d0c05d15b50ba69fd82e88f9b1b0c59846878f9a1a1a078d33501e12456224891491db443c7a8477d84623f92187c60b032626b42b9808b014e1df44768ae30cde0c3c0b18e549297252c57183fe8efb08c43be89a10c9211745804bb38bb63cb25d8c5c314d52ebe17e82cb06952d5e17e8b8c81af0bfc5ab409d81ae02725d6c58b079e161a4cbc6770b0e199c371496587ee145c4a589d9019a208a4a3c947045e265c727493f927e25925d5c6e104dd02be1fb89b713b22df422d80ae89db0f2c27649c3930225a44bf89c312dd2e9e35f85a3053a2e961ed87da8e3f023c00d808b0e3d26562d383dc9287023c04580bd13291c7e4a1871e9747)) (q (ReplayFast.packedGroup 6 0x1c2404689cb0f3206cc05a8693139107de0fb87090a2a003432d8763011a1a4c05a89e083ef0a6410d823703ae023438483c3016a226428a81f722ea033c07684a883ef122410d81d7016a0034384808d0c46131419686c3060220241248907056607dc3f18b728567129c5f341f7858e0acc0fb87e31ae10b1e3f18c9c849328dc51e8a2714ae294450d828903ee092214cc1d7016a0b3a006c08d0c46152c0068899011a0f0c38489cb065a20b40d980cf01da02d410d837b1cfa08dc0eb86230a7621ac07389070592104c27990f31f62437487090f507360bcc121809c801b02341e18709065a20b44e58693043602d40d989c905c60dec73e85c7076608dc0eb800d120e203211bc12904371f0c04641d7811a188c28a8709016a3e6c19684eb11320f0c5fb80cf01da1a4c41f89cb0e3221ac07383b30252278459282c50cea1b0c3a18bd30b6a168c3ed849b148a0e3c1c491c9002e1d8c5378aa9046e215a0bcc87f217505b66f98f6707463d4a046c8990e121454046816d03061e642878663149220fa0b6c129011902f60698e9715a1023604680b511321c2428a80bd1f821cd438186630c2a142c3cc83e11d0a06ac0b68b97121205e40ab837b162e075c2ea88ee83af2a8410d85e682f33f04163416d817a1cd433187991d0a1c2438185150a161ce47e0808d016a039c164821f02d902f604680b50e1214540d780bd018606fc44880ef01ce2854809813b02f213ac5e687db0bea0e240d1c5d7053905e605a82c906f6105a05ec1af016a226405e88f508ba0c743d781c4817b06bc74486630f3202d444c8709017a033a046c0b50e121454361808d01da0a645a28b1d0801023605a87090a2a0234287850b0356198c38089c91d1239f40b38a55163a18ba05ec0bd1639023605a808d22620b243848e890cc61e641bd8e85082e02f60b38b28811b19dc05a88990e121454361845d0e7220fc31785dd0bea158c2f786e3076e100406080d1112203bc07380e108961a3c2758fc11392396c1718e270d66234c0d180bd03ae023441e81790f9e12fe4ae8a1e88970dec25f41d790ee43d486e90e121f2112c12181d6897f02d41648515076e105a254c907158e438220bc90716f642f2200c899000223d45108798816b226405a81bb0386033a0b6c5d502ae19ea05ac0cd018605b420b85150382214c41180b526220dec168cb99082505b620b87090a2a1b0c17d87250952070425f82d10a16100406683fb08ba05b43818029002a0e5c19b823d0eaa0992200c5150e12070444c82d105f6100414686550bd61c02168c4170a2a0b4440d44018a2a1c2420b84a9097e142c200802b0ead12fe331849d17261c02254c2fb0e1214543cc850f11da196c24d92c108ba054c2004203972e20c20a9c2fb051902f6162821f045d02be0a980ae804b172c05e4013804a004c4468202892f267c15a44918952161a239c4c9249505e65f08be502f2230221ecb6f15a510be53a8a5d03ee2a72211c68712f902ae43c91c6805f0bdc1378aa7015608b4017415d8386200a085d40b02160572209c907169d100e08d811917390fe633b8b408453036411480370edd0fd60d788dc87e3156c30e83f0876f3a14085850c865f0cbc20183f922420fd2197c3f50b120cbc144840314ca296c1db868688070b1c5bb8205052a46f4197c32f0b110fe61fa85c315822ddc19743f5852a2b1c1028879058e46f21f8c2250bd10eae45c889a86930d24117437fa3ce4a8c2cf928e86bb47a42cb929086931d6c5ad433b8c36186458a42ad92d23abc4b8429385ce08f2134c37b162109462fc934a845f47548ed84bd045d092e2db85bd13f108be15f91368457509465242019c9a392c37141558cea1c1c3ca415387ee18244db8e4f13b2196c287845b097e0dda0a0c68b06122e2208ac6770805043e38785d10f51008e1fb89b70cda008a086c62d24d1041e11887a4820b2fdc0e640ff8c160bfc1378269014e08ba05ec6910d6902461658bb88117281c03cca7f023225da007c0610112003a016c633174618ba011c51f0a15006603c851f05fe183c33b80190d82158c1bb80230116040c016824b0dee17fa016c0190046022c01686770d82158c0818079067a050407f851f05fe0ddc0568409047e17e4149819d058a024440f8a6717d21a841cd8a4d176a3bcc0ad8ffb211a055449f40918cee008c00c86c10ac6022c0818079005a0cf40a08293033a060c082879b0a3e0bfc1bb8021070210742c1809117861a8c07b835d07562332048c2c509ee1c4c34c83ab0d2610ba045c08b0ac6190c15181ff0f9200ba045c37f07e9008e10082ff0a3e02b40cd81ab00320a8c01686c10ac6190c33b8377004201e40118713128e140c74981b10052043c33986930df208745ef8a1309e2056c164822a805b0064151851f0cee0bfc1bb86c1015a183c2a78f97107d008e17f851f015a066c00c82a30d8219dc1bb80210ac601e45e18825145602f45a18107021e0594086807b0ce61a9435185df01ee0d7200cc0ad0a3e0bfc30786770122008c016802b0032045441a854f0d8a054a011c091015a0bfc3078677004611cc2a793710921008e056860f1e2e0244497851f011609440dc867705fe008c03c94950646108a149c079168509460df81b905fe183c6ea83290502) (q (ReplayFast.packedGroup 6 0x7c63cb82e3154a1c3c970830b0ba207c2185c2e3153a0b8c023830b05f610bc402430b808e186c38792e10b6a1ae433c83018efe1bc2172c32516250b8e03c886683e31e5c33e804704221f6c03c807b03e1084631a87da83e32474075862d248a43f493183b90f224002023c67d05ca2c140f8870f0f2e4b8433e807905ca0c0410885d1008e1ae4330866518764ff4181830b19220bd44d9834b01da0a5c4598962808f368c69384cf08da495c87b8635008e26e2108c70f05c601e433e92e1042216d42bc8b0c84230b9433e8797160a2c6454f8a190e1e1ae433e82e5160a1e5c58c8a6d0a5a2a7c3308ab104223e9458a421195c618cc108430186020b8c38792e10b6a19f41a285d114da0d7c9ac8b0c868b0b9433e8b0505c601e441c81f18cfa1e5c0f88b1886030bec172870f0d72197c33e8675043e0d141808fb313321f9c4088611086a502ca1e875504de0cdc5828aef153e131c37a4301868a1c3c9708bf90cfa0c0409f813d0bbe25fa180c2e500f219f43cb8bcb06010d1638792e10cfa0d7c2e8843c863b11b43ed430188c643e2172c1c105c601e438792e10cfa0b942e883010916219c5188bc118750b9617180790cfa0b94180c86718ad0b9617180790e1e4b842da86b90cfa0b940e08a0d208215e4570893114d90b9617180790cfa219c63942e385c619f45f142e38e1e19f435c866300f21e5c60382e3174225ac094813509861334861852d0a6a3a14541879917dd0b8e03c81c11cca2a0a03cc0790cfa2a1c03c867d0f7e07043cb82e313ba27f44f784c70a5a497a171c11d1aee2bac296830080f30b94171807885cb0b9418e82e3140d0c7617181c115d614b44bb830189a6497a172c2e30f2e2bd2171c2e5023a0b8c3cb898485cb0b8c3cb8a8c85c70b9417181c11406046c02042e585c64acc54142e3823a010216bd2b315d50b3e2a383f88497092c4fb85c3162d0b26384895e858f060c09442b3948a1f6a156c5d10e850a3653182891571086e3b38aae83eb133c96541f1899e0b220b8c4d30a7d045e17f828c815f0c2c954408b8116046c08e8a02808307c44bb80410996260a020c0af12fa05c40208b4922ee26044bb897512d61ef43dc857d0aee07e421181f3204215643fd811f022e1c6c412873712f62a6427380bb083505c6057897d008207c426285b50e8a26145a482ad02e20aca0f8c1f5015e25f4020821b130a07c4156c96b015e25f4348897f12da15548b985b71cfe12e442a41f1855a05c40f8897a855b02bc4be804112ee2d24326421b815e25f4020897512ee2d2416a8979001a0d8c4bd41f5815e25f4745898283e32a649654041858e07c4020898512e23e044b641f180821d744b84041855a01043c082c6808325ac057897d03e2108c020876712dd07c60f881c112f507c6308851f06f6260c5e18bcb043625b44c289790b8225ba0b8c5b50b8a1d943ed40d78a3a2d12057c2c7018a02bc4c280d7029f13ac01d40d785ae183406b899b12fd035e06280af130a00344bc86470fb6183428d8977099216fc1ca8677080e1a3c35f870d01ae25c423f89690fca07d43fd87ca81af25e417e921909ca255c3fd896f02e2053c86440af81ae25d430680c50c8e1f6c386867712ee122c26480af0b6a172c4bf83950c3625ac0fa89690fc6293c4ab897916ae07c20fac60d018a146c32380b50c561f9409487fb221a1acc87841f1870a25c2057c0c50c8e1c34057860d145102be3ed84c9018a146c372897f072a16fc30d92990c5a158c05784c112f1035e062897703e21f6c20c897f0c3625b47d389710382035c4ab40c583ea0b1c06282cf130228ac27742cf818a0ab400c89690c1a07d42628977058e1774003896f13860d141af82cf168d0ab64ab82ad12ed03164bb80c512ae0ab64b680d78d2a25aa062c97b153207d426282e512ea25ec0fa84c51e8a0b1c383897b03ea19dc29186ab226225e4181861501ae03143038b57055903164b48981000e25bc11280c51de90b3e30a9131271d07d616382cf05c600644b4830112fe0c744c287070d1e1d145fd85b503ea25c218ed2b312f50c0630685610d22172c3ec92d50922159a171c97b12ee131c1638a9905c6172c3a282e5a5962612167c2c7059e0b8c34885cb0d6a1c3c0e442e392f62a644bb84c7058e25fc965898500761f6c23e839525150b3e4ab897b12ee131c16382e312fe0b3c3ed803b1456261419d862d0a5a4a9a167c977058e25ec2b589810ac60b3a171c60d068a0d7c47d896a859f131c34482c90a4626147e0869712f10b2623692ca858f0dec4c142b392f6178c4bb4299941a23ec57742498da22f42063c6c3018d08de2b08ab684371b1488d40f9833e03e20d9c1b305c9082e2a68ab283ef138c26f4095873602520ebc4eb0f2d05f65b68fd4821b1d0c086414d8cee4cfa09cc383110a3bd2075c33b124502d63f9807f0b1a03aa046c11d15d500361bd800d043608dc0eb808d0e120cb44e583c3016a226436181f70f3205340d980cf01da21ac483829902722fcc180934b00520054404820b0492210c599817d16e504e605a81d7113202347cd870913960f0c0068799036604e406780e70a2a142c10d83b3046e1b0c17182c91c6e3b6c5d342998436075c384800d120e02d411b85150532201c3b1429983ee) (ReplayFast.packedGroup 6 0x1c1c16d411781fe0214041840102ca045c2a990511bf20c1a08bc401022e0596042808702470eec4a0411786b2182c0b2851901fe045c336824d0bf609b208bc12302ca09541268ca907fa020407f85190c1609b434e8675022e1b0c2408bdf061a07fc40c81e91de605e435683d90bad07a633a869103d22962136c2ff04da09aca0c8bc684ab0bfc07f81610a32022404185092152254c0448083046f410c101c4bd2139048e0b081cc81ff0bfc33a80ff0e0e0b6c0918085010e080c71d88b11bfa21d2101c085010e22ac6fe8870824703fc0c280a1014e02b417f8081010a0224043820305024c5c8c58255024608dc41992db11fe37e449b41238102061407f828105fe029c0508203010a0224043812312361f4c4a24281814e0a02091c08105fe029c05081230407395411882ab05de0c6c1014123810a02240438df1121a37a449040ff815a021404380ff05be048c1db83bb11a90b7e4a08df91201048e17f818501fe028405380ad05be24640918535071d048e05080a705fe020409142df8102041c091ce550c1608c433782ab0c020bba083c0891bf223dc42788fe81ff061428c81070806146405380ad010a022404382810802101c16f91a9231a467c12a825306421e0c06680ff02450b7e042808708d6240416f88a6880f02b4203846b060f240418388a6880f0bfc33a80850112021c8d4918d04b2094c3188b8d232646c431c919b0d5e46ba201c3930a1d10060428087114a0f8e6fe8868820f02240438941077a041c7298936877b250446a8085010e0eee16f8aae876f021404383b311a224ac16f88b08767021404480871c82141c71a88c2871f021447c893707c624621accdf906b10e160448087126e394c4a043598112021c4808e5311fd06060bf86e2818f031c0c04313801a4c5a063c825018e0bfc1894345a0d642e42cf90a283b33bac0ec40c78112020c04386c505c20d1470380c71c2d0d169fc82e08303020c043818105c24fec9fc8e06830305ec0c04333906602140418087209a11bc39f8739209641742cf9052862b1bb4432828911bd060618982f9030221a472c88468303020c0438773109a387c45240c79f72031a0bdc17b010a020c0c088710fae070490f87f48303202c0c0878b03821ed2189c17f06b1060604280831c36060408dc11b12d505ee0bd8313062a38ec3eb8e3b077a225a192c4ef00750c563ee88750f16240a189c17b010a022419989188603124c04280890a0d05ee0428083060220ec33a870f02f62a0c575817f16ae386c3fc417b82f61c3c33a831302fe2d5c3da4313807613144b583131fd2245a189c0850106386a0bdc70f0cea0c4c0bf8b57062a05ec96687ee82f70214041811b02f50c5604280831506487c3fc43138e1e19d4438889702fe21cc5ab87f482f320cc041808702f20c5483190670e72164c837417990660c4c041808720f21ce40bc4315810616542cb90a70bf22ad2189c0890106254483443018602220c1898773117d0c4e51d83131c921ffa189c883010a020c70d89128603202c18087e9010a020c99087731c3622aa180c6750e160bf416dc17f17190a9e870914502863faa0eac61b060106864728c1e80d701ac3ed414ba86e09ba08ec08b084501e671b8e390dc5018e3c28ca4809f07740274047941e150c575403b808200ec0458129008e018c53a8135057e430a031c03b008e04740208a0716ca26fc53f4047808200ec04584cd152e219c53f403b808200ec0e088808077011c031804114ea04d43878079004a2a1c1a182bf03824534541803b062a1f6a01dc04114ea04d401d85d1151a45fc31c82a680c7018c08e81c106c62baa08ec78b0081018e031804114fa2a5456c8135016704740a54079808e018c1938335068606f40e080b3008e01040e083270cea1c3c19a8343057e06845f58063026a01e20d0c23f02ee39b48b0914d04ea068489a819d1f8e0c4c1dd9046834309d4736817700821e24823818b032206142f882591f8e449c0ea8bf081670afc0bb8041040a0b6c89a9161229a24cc13a8789208e062c0c28eff01663f1c89391690062036404281a106d20e6c0ed852b22f90b6e09a8beb00f30d8c54a406385fa011c020870f0cea0c9c3c0851f021601e41928811025e0cd41a181c1049e018c09a8a75153a2a3c78e8a5c80c708140bb8041226a45848a6893304ea1e24823818b03220614219843708563f1c1a29127170245e4031803503420b6a1a2c2052186434c09a842e864b1b2432f86eb02e61ad45fc8b3125cd01e617e870f022a043c03c430b941a21cc54f42e380be217a16bc93d080628bc08e8a1c83e3062c457826e80f314cc375404783e229d40f8896b00f2011c16b82e3008e15540f8870f25c216d43cb8a8d0c3629fc79c82a71506191c53e42e383e21c3c97082e30ba22a12171c04700f20b5e3ed8135072a135c8b8940b221908ee3aa941883e30b8c38792e10476174454e804703e20d7c740423b80f2011c11d8a93038204a49a3423b8476011c549839508e60b5a11dc1f106be011c38792e10f2e08ec2e88e81162508ee185804700f21e5c11d8325068a2e3c4fa43458f2e01e4185823b064a011c1ca84cf24950c960208d21026a134c8ab940b21ed08ee03c81c1047604a487b423b8f2e08ea185c7971549))))) (q (q (q (ReplayFast.packedGroup 6 0x1bc33086630e1e19d417d82bf0082028c0db81af0696096c47082e50b6e0c2c54340a381c20bec0e381990be206440c281530e4a143412f82a70c5a16e431c896680df00ec27582cf1375007e003803b1eea08fc19382bf22b6017410f822f003e038403792650146069c19b81af2416071c13987690a96496a051c01f05f61c3c7ba80a9043e0afc1a5827b04a619ea037c01f015201bc3878f750e8619d40cc815301d6043200fc0071eea02a410f822f00de3ffc15f915b00761d0c11f8327212200cc06980c7066e48d400f81a501fe1d7c0838177036e02640518733088a0b8a083d2fb0c660d2207fc2bf1eea02a410f8327047e00ec84880c7066e23bc07f81c102520b5c87d40ff8e1e0a2a063cfff01a600cc117920b04e60a3c3bb87750e5a4eec373876d073610242348c9b24b502a6003803b079a490c15f915b00ba3dd411f821f033a1e440c58845045e471c87d8ec12122496c0e980f5249e32941a783ec80df01bc7ba821f057e0cdc4778a9e80df3ffc7ba821f045e08fc193920b153e01bc09a82bf22b5025e316863308ce4f7203bc22f241609cc9058fff01b20a3ca2b80768027004c38f408984362a0a043cbbd1515008e349821f0d1e0afc01181570baa23bc1bd8aa280471c2c1a5802301da1a3c35f837b010a020c14b408580822a2c14f87f715e5020e0e082cf135604a416b90f681032bfc2918b0880471a3c1bd8b0915162bcc9668982804349942cb924c803f268c3e34019a536033a008cbd9144e025c599400786f637d43f4883b02f6031c0038301104d001e00c82f90cea059400c8011000e235c40b801f1282216c1c3889e803f39646fc88508033006401080110112020c18f801f00462134461888b0612425c14494292421008e010801f010a008c16e88a2803f021445288df27ea223a00cc021022e021c00c801f0042008c452831f11160c248fc4023803e021c0428685082a0f8a00fc02101510066008843f0046061400882510032007c04190b9216218ec14a9080803f00642fd801104a2008c1c980832172004439f8155003e03fc23e401f8106007c1a28832803317ec00882510e7e008c0108081020e048c0aa910b0031055601083bd02c22b1400f88330c360ecc495401f8d222d2a00cd3fb0cea0b6400c869110dd00662fd8fb504a205544db81b10032007a0aac83305b217ec7da873f0cea020c11a82e9005204ec30d817911be219445189e70d520a2451c84d08247041c04085f30022008c14a801100420ef47da93fb0cea020c09181550c7618dc8418189030e27aa0aac083024614f431d907e8247020c83e83152131041e0c280228103020401140ff936e1352040c01100420ef42f981850102118429688df25d62192040c25127f619d404190b30a7a42dc0c4818703561b8c16c86a30d8e08d2011c011004609440088023010210fa054c3bd0a5a2102040c011010a020c040905923660e4c8d694290c764652040c0110102442c0548393010a020c82e905b0c72413a054c01108b20e4c76385cf0665020601185f305c2004433a80850106020482b91b1015250a48c98639235e03840c885f10852432c35691a32356128c4f48289119502a601083bc8103008c2fd801100420ef423580811cb2237c4638527136e2342040c85110ca26dc2938858804700840428087057246441c9918d015202048c7853d004502a633a82b905c205fc2f84081810a021c35891888047048c46a4021810200849888fc1142a23d2010c7070d7e19d4010802300220214044808723164d2c054817f03d902a60448085010e462c008870700421afc33a873d0be1008e0c6818f030100867e08083011211bc854827d046d0046011801101fe0084041808908de06c4821820321510086008802301fe00840438083057206c481c9077097a2ad2010c011004603fc04185b1226202a4348831f10661c8c083834503620082054c011004616c4898867501520c840838e9305b2076436085aa820f44c401180ff010a020c82c905d00324142054c011004616c489880ff010a020c2a981ab20b2417482886ed022d008600f80830032429c25e9048803f020c84d9095097a40fa00cc6ed1282148c4954011804603fc010801902aa0bfc008851f010a020c04380cd02be41340cd82311f664da200cc0ff00420bfc28f80850106006482c819b20a6502c126401980420554191801f02c603fc01082ff0cea1e542ae8019106a02a4124401982aa1d64008c0190aba02040448083010e3c5c83a846f002208b414993f3212e42b485486ed03d100860108089010603fc0439075045a08c423782931f82425c01182df020e2354184889e8043008411881b2849b12f481a41b380460932010c02301fe0ae40af81b30042093698b824c836706cc12a93111f910956362867507fe1a3c1914021935a008432487d5129509361ac8384804703fc011833d010205fc28c82ff02ce193c194850d283219c413788932589045e46187731111008e08b8bc3003203fc1268161004609540f440238c220224041808707ee008c78b88a120e9095612a8085010e22ec6fe8a8884ab02240438e52849b0214041808708de41341fb86310aa6417482881e90dda1ba430c88bb082a236a0f4c089010e25246f88954822f0bfc33a811702cb) (ReplayFast.packedGroup 6 0x22d407f8f2f00f211540a48070802319d433b8e690cea0dec00841198bb63dfa08bc039006e3a7a082c105089e05b408b84f51bbd045e1d083af1bb504167108e11075e36e2060c37b0181040633b8675085903fe02980b681db2cd45ca40ab81da50541a180aa81db505433a83430382273c41040dd8cea0b2a062c2cb1d31030e2d7815681571b6436d86cf0cea1b5c09480aa818319dc33a8c02816319d40ab40ab846601e204ec94d0fb5024633a8677040a0b2c74c808986f621e2042d4190a05020e28e808280cf1afc5fb80670209020e362817a81030354123828e80571acc4604023804600ac347807786f61e2c4c1402b8d1e00a61bd8a8a80471a3c00cc37b15e500463c98aa2800341c400881c100060dec0068001062e070c4c188e705ea1c2c3328761020205bc00a802b016210144838413004600640c68029173e0e444178bd9189e150c69b40298d7e0fe4165823880470dec7878a168023000c18b82f50e1641c400888e7062e1c2c17a8003012100460c68bae80071a3c8388002800f045c14e4003808244c401d8fc1066a1d0c45b8ecb066200445fb868f0cea000438586bf064e087c3e382630046225498880290ba2075c1e58b25038e001c36e81990a32103c088826b040a000c5314007845e44c43a188b70b6a19d435f86e30c2608fc003868f0cea1afc59b819119523ecc28792ef0a0a2d7a003c98d054e4c3406e8273051e001c3bb83e91f7e1cb443640299f820cd43a1801117ee44c401d82630bae22dc19886bf0052160430f9307025e04ec2a3898d009b2e0c3ed4029a2623f0419a87430076098c45b82b2804744c40088001018618ba008c70b22623f043148335159628945e980e701de2dc43ed40018e160cb4000400389b603fc39d907a80030dec00080030022008c0ab8029047e000400180110046055c04183171d96087c040837b162e1c2c1938f2d02a62a2c5728b11100a07bc47e819901c20e34026836b142243ec08c807681070204385834b031a2bda040c37b05f600a610280aa8047000c00085d480230b2c001c68f20e2000c19a8fc080072fdc89887c7172e06f407380d10bda1a3c57b821f00021c2c3a185d70f4e0e6c09480410116263415390bd1f6243c4117844904e604cc0014001810600041928083000211f41bd8b170f5617643a58ef30022008c0db81bd1745008e1bd8bc88023061c1bf400181060dec00081bd01da0384008802905a20dec545860705f61df4011826e80531fb419a82ac8023000407780e101da06f407380d101820e6c04186070e160c9c00882fb0efa052c3d0826f043a1ce40148bb9059617440948081010a43fc880863d21c50206040808581160312040c23f0102436486a863d21ad020643b827f01023ebc87590e921ce4394179871708ca0272040c28f0eee1cb444d8fb70c7a3ef2014c37b066a0ab4545802383de02241bd890702fd004600080e1037a0dec0088335055a0b42008cfc1000203840de808306f6104c483815b142e14c4008400181060a8c1bd870b0052189c5d185e100022fdc4c187010596198c01186e11612143426980810a8100a60418085226200a2042c7fd0546181c38582fb029a1df437e8703034a17841fd82bd0a4206644ac81ff04dd00a604186070cee1c2c0148b570c4a2b2c38140298ffa1bec2b186070cee1c2c35f870311920c6438a8335046a3b4c0148eed0b162eb409d852109da06540c740838c0e19dc1bd86bf001a121c0d3814f021a260c1658085151628d40418119044e4c740d041a78376070c5d187fd0ac6181c72d91310bb1069617d8ecb0319063e2ef8040831b0d0c011418786ba16542c991e083032cec000849882ff4ffc7328c9c82f70be47d541798ce212c20b8c36d058105962918170800f001c4d04003800e000a005c0070015058e00381da82c3001c3a9415f800e4cea0aac21d0e46079c19f41238ba20e044c486610d75045e3598a44822307ac212823c821b2a04020878b15d1041e0838245048e3b82083ce9104863a5207fc4db050a09148de40eb835a2282063c3a50fb502a61cf87da812f0e743ed406f8496137444381f680b3052c024401f803e00ec7b886610cbe3dd4387874305f601641a5830300de028c2db85bf05ca1f6c3078585012e0f1405440a396324ff4582405980763dc432f8675003e0164063825d0682151c3308f750e860a444598339066e1c3c10f822f01460afc145839b01d61654800915d23ee48dc84982bb075503ae3878f7500763dc432f801f018e09743a186750682151c1458b191ee200ec148801f00b2031c12e865f0cea0d042a382bf0cc23dd43a188b306722de419b821f0146006c075837d0d9a2564475811081d700ec2a3870f0cea0bec56d86cd14861efc5c688110b72101440c930d16d632844d440c79eea3dc4330865f0e86238403782e50b6e0104577878b150d0166051801f1ee2198401d8f750e1e1d0c33a80e7079a0afc10f819d0f2201fc470839b0ebe031c02c80eb0c1618b41a4862d27b60baa02cc22f25f618cc1a482eb0f7e4344878805921dd03ae19b822f003606dc5ab887b0b7211145b592332482085c92640c781ce4b9c0ce82fb069607c413283f50dba37943c640a981522f5c90640a98c6e2bea051c18b0e863dd47b8865f003e)) (q (ReplayFast.packedGroup 6 0x146008803d1d56004c00d8f4d0aea19dc33a8268803701841cd803d0026004400d8deb00aa01447b9405581563c4475586770db61b5c1aa8813083a212402a899904de38741bd80b880a300f400d8deb01563c440088eab006e3d840098a530b1e016a00dc0ab00f2014400d80b1020a3c5200dc0ab0db61b5c0088071089e099c00985b500c200f447980e50cee014403c801b0cb2195433a80bb006e03141b3821901d611d42d4806e81773a840628035032238a2038c07100a201e4008801300c2053405880bb1d4237fc01980c481771b5c05586db04de19dc09f839b0cea00dc373872b277603147088247017605dca1e837b177638fa062c6770cea04cc52940b18022004c05586770cea3c1474a80370266372a038c05100f200440098061073602ac33b8675081211dc2388431029a01c47828e95006e372c2db80ec80e3031401b86e70e521cac3a893bb0a5e3844529844d06a2163c2c983eb0cfe388a028c07900c20e6c00880ab00a2102420e84311d463c240a78e1480a301e4008801300c20e6c01e801b0b6a02ac33b807101ca23cc40980511eb23a8c7848391006e1b9c1a687290f0e23647bc845b016101c603c801100c20e6c038801106f61b5c05586db04de19dc33a80d110f237fa068c37b0cea2e6205cc5dd0b6a19dc32a86750452091c5dd8441258e38ba038c14d015605dc02a8ea31e1238542b794250175015636c86db00e21d6402a40b1907e120a03cc03d01a101860808012807b004405586db0dae00f403081e504cd01d66e285751bb5018601e81e500c2116c00886d700f22ab405880750a960e4a058c37b0cea29c203cc0610026006c32a86cf0e321c0203ac0ab020e38246ff82411c09018600985b50cee196432a86750b52055a02dc0b1002500f600985b50cee196432a86750185004e02d8013007a0f447b386d90db61b3c33a86d71f2212f473881b507ca08041bd880108f613c2009c05b002611d43f580130caa197432d865908b21f3402d84750dae116c2fe86cf0dfa19d433b80111d5602e47c68f8708c607ec801841e8027016c00886770cea004c7c58eab01721752009c0d100b60e6c01e80110026045c1e3804300f203fc030872907361b9c03a406181561e1c9b9813b00c224940a984af1da904ee74691b51d2101867828ebb1e020d3c03040798022079405586db0dae099c03c80898cee19d404440c5818a3a8208bc39b01563c6475883dd1ece036401b80730e521e1c42e8f77109204ec07fc0ef1159035613780888027016c06a83dd0b1e02ac36c86550db61fac23b820d043a004c0a588150c6503562c7811681a303fc6ef409584ce022202dc0110cee19d406a85db1be63ac404a8f8a807b00f402d8df307a2249a02dc03d00b6163c05580d102da0e6c1e283d11ece3d4c78c834f01b215bc39487870732114c7c8416d81aa00f20a9c0ab1e0a249476240d58cea24e2068c03d002219dc33a89e51d6100f6008803d1d423aac062c4af1d5901e633a80c4807b034401e805b1bbe01e405c40d1807a0e6c02d858f015600dc06a8f051ece3cdc06c827500e61ca49b989251d8a169c7b580d11ec5035601b805b007a02e405580d5078e3c647a080d904ea054c7c840d5806e016c01e80b901560f7406a8f331e0209d406c8f4f02a706a40a940d5869e03540b1c0370736163c05580750e521e1c9b9839900c2115475d85a71e3501d61cd80ab00e601d40a6814904f638ca06ac34f006e0e6c2c786550d9e19d406c80730e521e1c9b984af0732115425a86ef00c23b542d386ff0ada2c7a05cc39b0b1e02ac7c58deb1e223d841e3803701b23d34039834f0e521e1c9b9839908aa3e342d38ed100c3074c05c403d802219dc33a87db02c600f42ed8f8a807b1f6c00880ab0cee02546e78dd71bbe09d4030839f1bb60e2420e84310812378c6dc844d007a035412382b7035237ba04ac7db015619dc36d86750dae0ee41d68f471e0a0e24218826f1c22091c04a41639b8a3a841d68eaa80b7016c2a58011022e3e447a081a91be63ac401b80ab1e3209d406c8f8b02a63d9a09dc13b1ded054e1d6845302c504ee2ee8228820b02ac06c84af1e09016e36786550e02004402d847d07362f7408b815280b71b3c32a8701002202ac33b86db0cea1b5c02d826f08620e4c09d81050fb6174c0b641058d9e1954380862d002219dc33a816e80b7102436786550e02004433b8675020a18cc02d816f873617540a9c0ab1be63c647588f411f223e5406c803704ea03460d4845702c5016e00880ab0cee19d424285d301a203946f98f191d623d047c88e211f2a016c01b82750352091c43e414f970e14ba0a6c0ab01b2034c70441058812004405586770cea111423887db0ba604146f98f191d623d047c8803301aa091c02d827503520ada08bc6770cea1752021c1171bb6010c6e2414b8fbe207209dc6590dae2f142fe40b18cee02c2099c58f02ad04be4c782048023037400840ff9bd601e62578dee80e319dc1aa841d072100460088f2100ae02ac33b86db0dae081456d8dc1072210c40a5401183de02ac33b86590caa19d456d8efd1ba600e40088f2d0bb617541e8839b0b1e3c8c7948071045e16cc37387490e5211349b98f25236a3b940ad84770d3901c60558efd01b21b6436d86cf0dae) (ReplayFast.packedGroup 6 0x184405a409588f2269489840638142018c28e851b0a92038425080948143151c031c0ab011e1a3c35f80a10162184405282c900c502c604780ab01421a3c164800305a5028627587f30d7e1c3406b80a117860e242a584eb0d1e0b2405883c3019d02c60d187da8157023c564409d8dba2eaa04ac1272261024e3e287bf06ea20f2008c011022102460088222811300440f1408780222d5a040c01106ed01e6008869a80eb0044078407380221e52038c011102101be008810280c7004409b40618022098202dc0110dc5015615a8867085d014e34682c280a30a0c57640438a2e043201fcef30e9500f62df87da807311a43ed403786de1f6a01ac02320e1006e34185b703a9004606e801b1e4e00443ed8035074e3c8a01ac0110cee19d45d9401180363c9c0088675006a3cb41eb83cf1e463ca4790837b130600fc0c58e0c806b02ac77e801b0c7a3c9a00dc0110cee196432a867500360f5479680c30022006c1ea8f2d07923c841e98f29283e016c74c401b8cee19d44eb401387621f6a008c013002202ac33b86750036163c01c80371b9e3b8475d8935236a4dcc39480350736109c2ed8f18806b02ac33b856f00e63a5401880350eaa04ac71940378cea00e400d858f0026004405586770db61b5c01b82050eaa08fc4c7801703a200f449a80511d9a09cc10993d726e61ddc394828f064e010c1cd84270231014605589350dae1b6c33b8205131e074400b823f0eaa163c0288053064e01540398035025638ac48a8e3e80ab1ca439793730ef2084c14782711d6d014e02886750dae02ac36d8677040a263c0e880170eaa163c021872926e6084c166822e80a319dc33a839b0bb624ea021c073006a04ac406403d80721b5c05586db0cee00dc102898f03a209ac33a801b0b1e004c0088de71b9218f41098df30ed6176c3c7839b008500e601c94310022077c6e0805700a600c433b8205047e006c0098675007a01446f38db91bb618f465284111be60de46ef40518dae1b6422186770cea014470c8f4b1c8a0da41cd80bd06f6021a028c58f00a23b0c48a8f4680a3163c43687290e561e1c9dd884b194a384201ec0ab1e1a373c7048f01045621b201cc01b0026196432a85af015600dc74a80131d76373c00889351e1a19d400d858f0cee16d42ed8039073608fc2b781fd0e521e1c782884b0ee20d4c2bb40378cea004c00d858f002202ac33b86db0dae00f401b8de71b9218f44928df30ed6176c01c878f073609bc021cddf10ba212c4144037803619d4009803d0b1e004405586770db61b5c49a80371d9a18f476c85db00720e6c1378ec50ade1ca43c3939910963b244098ec2806f006c33a803d006e163c33b892526e61ca4373842700a900f62c7801300223714746803d1d4d00e600d858f0cee19d42ed839b007216d400980110156010c6e78e951d7624d410a868110f1010e2c780891b8a3a3401ec9151d4100e600980110156379c7668f0d1d4e24d445489248037004c00880ab0cee19d42ea81571be63c647bf8ed9126a09cc31d8f95013a0e6c00d87391eee00e4758856f0e5e1f443bc8327051e08fc04840398cee0814a18823f1c42226ca12894e803719d433b81570baa006c0f7837b162e2014588401b815619dc36d86750dae02547584013815619dc36d86750dae004c2ea81570e46006c01c8eb104ce21e4536900314d500e605586770db61b5c0ee812e803719dc11f820501563c6475882411ded004e00d8013002200f400980550072006c00880510085015600886770cea0e6c2ed894c80a301442d380c080a31f6c33a8677065e0c9c102858f0cb219542d483cb00a218ec7598f8d10f2132c4948a7e80a33e0c7ae8ea704ee00dc37387290e5e1e1c3bc885d01023dbc4098e18808719dc01c82050036004c00880510b4e010c0304051929a2e92021c0430b1e19dc32c86550cea16a42ed839b0c763dac0378f548073006c0098011007200f66f98de70b4e18ec6fb40398036004c00880391eba3d9c2d3863b1ed500e600d80130b1e004405586db0dae00e42d38f7f129a1f6c1ed803d04de3ac440980370dce01447bb40398036163c00886770cb2195433a85a90bb60e6c02a806100c63d5401c806f90961e3c39886e680c718ec00d40618cea0b2c793405581561b6c36b803d04de204c02a8ea71ede00dc4c386e680ab18ec7598f79006e1b9c028c5392731006e055801100263c647828f0d00a2382400d8e950156373c01b80111e1a3c141d487db01b6163c02a83cb1e02370c4254055802202ac7868dcf1e0a0ea43ed83d91e22204c784835102c501460558f191e1a006c74a86770db619d436b809301a9006e05586770cea00f405b804f040a3c040188e09047e018a009c0dd01563bf42da858f0022004c31e8f5d075e1f6c1ed801b007b015c05b401b815624d433b86db0cea1b5c75380371b963dbc4098e1904de091c5d888788027004431e8de680230044009803d003601446f5807500a9014601e80130036004405580511e223a54780805b8aea015633b86750fc10146009806100360044021839b0cee19d406c80730e524dcc028805502ae163c0ad847706f62c445798ae506e23a7c4928ec280ab01841cd80110036010c06c801300e61cbc3a7803d00b6163c4ca86391d663d542ba837b0b91))) (q (q (ReplayFast.packedGroup 6 0x3fa44d7409580320704038803b098a010455780b31fd23082048c0191eea07040388091008202cc60d409180e21e2c4f789b1143227f2016c00d005a006415f8f75001a07041a4810302020bac09a91550c6e456a016d26524b218dc933400d80320bf40e0870f01222cfc22d8459007604941e8801f1ee200340c48b010cc21d0c0de8297005a0d2c1738605049d024600c803b024a0f440068189058e3dc433181c10e860afc04283d3144a0bf43878781012218b402f8041043e4c341a48094801b006401d8125078a0f447b8866101461b742c2851f03822cfc22c845b032a02243a182bf07a628942308965001a042c1a48ef300824c34058810f0ca215d44de410f803200ec26285451579042e00c803b024a0f440e0851f011206543a182bf07a628942628095261a045a051c019007604941e881c10e860afc51280a3167e1e04004810f0c5a010410f834902162a7a051c019007604941e88f710cc607043a180b905fa1c3c58086610cca0afc1e28a2508e2116422d80a305da049c0cd8373043a0d2400f8095046a081c6508b6b0c0a3132051c01908b600ec09283d10e8628940e081b7060605541a480a2824f0064092803b07a21d0c17e870f27ba0d2c12f802c824b00640e0832480c3006438780608233006401d84c515d63fa44f1410b840a01c4059813500a244ba038c019024a01c4085896b00562a0c5e7811917b614b4245930f1735049600c810b00562a0c01d811d898a0d8a08cc01900e2000a085c019021629fc2c8803a821713e4038c0190076042c03881c109dd01c600c810b0f022a24004810f00e22cb42ab8b2709161c3c015807316462c8434682a50ca501c600c802b1506042c3c0810f0e1e01cc54480711752089473092db1802073c5ff4071803200ac387810b00e61e045448a7700321c3c1c18619151a1a3c5fe813880130064387800900e1028628d80a0821729fc4b58f6914050326064863e8143006409487e70142046206dcfb101aa43c2046c08d150503064c883631315021635f808501b604a4060871d09fe14d43db40c18032036c32f8f710076030427583d303161d1c97d836481b7036c0b992e881b7042c2cc871d097a18aa060c0850d8214cc22f80db0c56030431088490441046602b84fe822f040c4f78f4513a5044600c843b2622225206dc0db08bd02ce00c813500761314059410d9576131c55f41079536131c54b4105a2ba499c2599262819708bc065930309662c6a081c9ef0a5a27f2080cc6b0a5a31f206cc523098e2da493340779fe248c4068922c80533fec91f80d9249500660148077003103fe17d861116aa190448f4083898e00dc041864c819f0bf4044805a81633f54897814321a1029627e9198812b14d459e408b81163fcc06a92388117025c0628ff4805f010c17b826f005e029404a808b019e02c405b40f1811e02e205ec0bd1fe903b604782f905da19c405c4025804a4502075cfb101b243c2072c1c100ad036e31580db0cad038688f84fd22b103761cd839881b70e9c3ed40d987461f6a06ac3a90fb503461d687da818b0ed43ed406d80da1f6a061c3c10fb503061d087da817b0efc3ed40bb872a1f6a05cc50d021902de288810c816b144c08640b187de0432056c169021902ae1f9810c812b05ac086408f82ce0432045c49d0219022628c810c810f145408640858d86043203ec2f900f9020e2e287da810304a402b90ee80fb0aac5db407b83ea1f6a02cc7f30e4e016203cc7930ece125a033c63b2411018e17e851f01010186043810c80bf142c086402d981e4f7436f400980c21b2417e806304de062c03086c905fa018c133942b04de029c407823f0bca03ec2ce805f04e61b0c3608327066a0e5c00484bb07ce4f1478f802c80c71b24030857305fa1b0436280630b9a005c7ee406383160562030c19d01f60bf419a800906861b0c36085e500c207841f3865708ba18ec39040618d961b0c36086c5015a3e147dc8084805b11140af402b89d600ea012c4c90fb50036920923b09fa465a003c4e1164a1a3c39a802509d61f6c006870d005a0f34003812513aa0e2464b8061068e0b1426c802b02fa108c08e82a700f22dda030c025005a13842758007071220ac347873502ba0cd43e040078d1e1cd435f800706621c4400140078e1a1384347802d09d60f3401287db0d7e0d1c16285810afe001c460805701061362016c4e1004a13ac3ed802d0d6614cc522402d8d1e1cd43a18335068d001e3ed806f06b61eb400340258a96138200ec55516a500462c48ac1100a2b0a006d131003a003422d80110e1a2fdc2a480ef15923c2c012802c80af022c3fd400d803a0184031801100ae00743a285830412003434786bf0111018e27483d90fb501860ce8010803b0044275807b0a961a3c39a801d06620bdc105401d8d7e0044386854700c20034347808909d61f6c39280070712015c4ed851b0c22127a008c0110d1e2d3439a4011801a1a3c35f808f00c6099404e801d0af6205439a91310fb602543dd845b0022269483882f705ce2c74033819b071201f4003409580c61a3c132801d115a1cd200ec4e100c6003404a80ab09d61f6c0318265001a043434780030a9606fc39a9131003a02c41628b5d17ca13f49298ff70752491a058c5f9062502ae27585328143) (ReplayFast.packedGroup 6 0x62035d2e1003101a6383801880c71c3400c40618d22006202fc001157501760008ab880b300040e5405580020732029c0010389014600081c88097173c00c404780022afa01fc001158500ee2e88018806b1aec00c40338d720062018c001058900b63c9810680570064386851b0aa1007e0008a78803b000428e831f05f2023c05c81b902f1005e0438550801f0164102400b80160102006c35b13aa0064353857f00dd002e005800d1ff1002e00c800101ce1e4407e8533033a4b9c02590f522aa470c00b8031247a051407a925709d61e8c924937d035e0d3c117922f1326002a006c069001a0074007908a803b00040e481990322065c3d8898c801b003415f898c801f003c15f9154801f00040e4803301a601a4098898d0306466c0008b85240a067c0e4817700ba2fac548828705120264399817502c203e42929258801b000400c800d09d6001ca0593c1025245547fc817700da01ac0048a9103220b1c92c908b2336000400794152409003e02e82870512026439981750f3e14dc07c400da4ae003487a940b22aa051c3c88ff8801b05240a28ff901fa4552004ca8d00821e2c57a4003800600240008abb15d64a3454b4009952e29fc000801900062bd40048aeb0a0216d42e885cf15da00043468abb15de15541ba8805133a007453281ef03e607e4555800d15e2026c30b8f930b4212542568363001d003600082f70462182c071400980062bac090831d0a89000e00c800715ea000455d8f81152d000600c801f000600ec35980850012000438782fd022a2b64016811d15d50026020801f005a01c454b8047140d000600f802d15d6000456c846b0019000600c800100ae007c01680710e1e01cc0048aab00561d9a006c01f152e000402b811315da01c4006912314c9003600c802d003e2bac0208a9702ca01c414f800d155628640b88af48003006400f8041005a2bac038803b098a1c3c9ff8aab16ca26fc503807315b211ac000803502ca003201ac01f006a01c2000c019003e01c401d84c500822d944df8a0727fe2aac11d8001006b00ac15a40018032007c0168aeb0e1e01cc1878af11cc2000457a402d803e03940388867152d00ae0288070803701042a18a9a801b006401d80030d66021438780cf0dba0bec001808f007e066c33882591445000e006805700320034094801b00e2010401a802b005a08bc00190fb00a6165c8784053941a2c145078a9e8007006401a802b005a08bc00681290036000c01d83d107ae0f2c87a8fb121e20204224834f10da1ca43c380dd0b3e43f401bd2fb0c6500d600c800d0252006c038803b098a009487880eb01760a62016c01b043d00962c6884521de43d404b90f0803700645128003004a006c18e808300f62bd200dc019003600945b18a25001a01c401d84c5025201040168037056243bc9c68a01141202841c4402d80820034094801b057e2d9485e4025803201c40068b6314162bb408f8a250049006e072800d120a01c2001c0530032006c0018071001a289404980548007006400180190d1e28b418c803500e2001c006807903de4bec07f401b80321d0c2da801b055a00b2029c01900361d0c2da802d863a006434780c8803700640038035155e01c40068aeb0bee2822006c01905fa006c0018bc30e1e1afc08a87430b6a003401681bd0d1e147c79888950076131400c9311094a0b54244805e805b01c457682830af9003600c801b0d1e06f417e80030a3e3cc4006835f022206440c5801f0032006c00182fd0e1e1afc08a8aed178601c415f8205050602c4020401b8032070401d84ef0032006c38781c100e600ec262802d00a601841b18c5080c30064029802d0e1e070400d80730076131403088610a89018600c8053005a006c15f870f038201cc0068071016604d45958d3880a700b40e0807115d631c405989f4805b00640e0801b144a00b4030806300a62bac038870f016614d44f78089011e1ecc05c89ed0cc609e2029caeb00a601c2031c02d03822bac03189af011a3c3a031c01903822bac512868500e202cc97b89ee80c300640e08aeb0e1e01cc0388c470166274201fc08901e100b600c803b098a3fa200dc019038201c401d84c500361854016803f06c62bac55780af00a71e2c4d7403f805a006c30a803f003e32540578c42807f006400d81bd05fa1c3c3c0800927d63d22016caf5003f00fc020401b80820064038801b003e16d40e0803b098a00b401f8aeb055e0d8c5ba80091a7100fe3c58070805b006c0e08b0b0032006c00f81bd05fa00ec262870f005a174403f80fb022a0d8c573402d80e231e42a18aec8037006400f8041005a00fc512801b00e21e2c576401b80321c3c17e81c100362a7c5828a19156100fe00f8041005a0704038803f009a0c74004808d00a900fe00c800d00e2497430c803f0f021e2c578403f87120da491e402d803200340de81c105fa01c401d84c50e1e17445b1807f01f60454026925d0676186c3038aef1496018200fc019005a083c0e080710076131400f8aeb007e3fa462e829f00a500fe0e08118803f0064016801f038201c42458091012a0a843c580a3007e018c50c8f5f13fd018e4c889f507e227c201fc019003e3dd403882bf038200ec262870f00c600fc06082eb0c360dd44fd40a38032070401d84c5136a)) (q (ReplayFast.packedGroup 6 0x38c1e8800b08d60cac00880a100b90036001800f000600140038a9b160a00f40068009014203aa006c141008d001e18e800b1dae0002002c0510007000c02b800302520014876800700f6033a002c0070002000c002812900da003406d854b001500360128000800b1edc16b8309010e006408d805e8007000403685330006002c0098001008203ec0368007000a02647f8877b0186031491a800d245500160098007004e005c1b98fb309f6005400240178026010400380090a3a4c3429a80ec8027001c0048041011e01ec9bc800300160074456807d000a14d49864005800201b41ad808a8007152c000c00300e6004c2da84610c7e01c40098461000203e430d802d0c89000e0008017000600ec00985b500e2118407c8a330105000e0028003095e00a4117802b00e20004010802d241100a6038821e8007001400b802b00e2000407c804d01a6000a00bc017005100ae0008226802f00041138071002e00ac05d802d94da0a2401f402b80ea481a00bc013249a492c03180330cc603e4259853522a6152474280b8802701c40008017001600a411380390026481c01580c08027002c00b802d007202f401480730fe6004c5fc8001044e01940609200805b002c00b802900560da41c4923f018e48e200bc0f9000200b4039803b00221a1400b92f725e22a7a00bc0630a6a005a016c001044e01fc002802f0076034c035803507be019c3688661175a0f840f7941f08a218b41a4802d150d00be002800101f2000e0088f81020d00060018001019a03ca000c02f00063a14000807101f201fc09e940b02124b143198041091a290c04c8b90805f000c742807f011e01ec51f9379115a0bc2001c00100fe000c047807b26f20bdc0d78041113a014c02a85df0306018c98086650065000e038807f0006026c001807f00e218b403180330cca192c042400380e2000c32480f906760412000c06100fe000404b80a301d202cc44e818b01fa000c2238665055200cc01a80b100760122001c07f01090006001806300c200041ea819d031602742a84003800600bc033804d006e01141cb804307c2001405a84b701c1010e04f803780c2000401783d5033a0204026807100fe00dc5be862d0c6623f406682ff00b100de00284b7160d00be0308001079e0f540ce802f013a01da017c06100022904001800507aa0f3c0ce8091009e01c404f806f04ae00dc0448193005e010c0658b04808701fc06c402f8d8a184402180b90872016c05680ab005d0226005807f000a023429e932f249900de038807f006d01be308807100fe2a9c133803305ee198419c807f26f22a9c019866100e202fc044400380c200041ea83cf033a01fc33186690cda00cc36886d30daa2a9c13780df008a024c21c8a410c620254037807f26f2001400180f880df01bc09640958ce20392049c19d0cc600cc36886d504de0114338806100fe00041ea804f00e2024c1cb80948127019c1f0866300661b443368005001601fc9bc809313b203344b0808d0a7a2dac083409380fe4de43168088800303e40398005020e3e040004003800612aa042c099246248b425b914e8007290c251800280ef1844221406180e2018401480730bae183c0734061817a002c0428071017a002c108802901f6018c03085d701ae243c2c189f300fe09bc17b937900ed01860398028809f02940f280a7043e01840498033009e2a9a044c0f900fe0cec04440a7812e028c53940a5843e018401986d10daa1d32044c099246d020e5438b0d055e29b2038c06100e2012c0198063005101d606380a901a2002c900932d1fd5019e0448067138e020c92a40678112019c03f802900ea499c188925480cf002c0338089809a12bc002404d809a02bc005408381de244203ac04b00e101369018029000a01fc31e863b249e49440258b7d249a14f456e8311248e0f84206840b210e48e46ec8185014a0224923840d0816421c91c8eff014e061405b866306ae00d401d8390805303dc002400f809a11f4005400580fe03c4030809300e200cc02586d10da61b54002800f240e2bf4005847d0de600a492f843100120324496826e801f03c4038804b00c200cc05180850016003c07487270fe602c2007c0d52495001607880710096492c00280750106002c07480d4800b03c4038924b0b4e08bc03080330daa1b4402585b50126163c903800501aa002c22d8ec6800b1fcc007908d000a4712078d25f00fe03c4004852d160903c692580f124c203d44ef822f01f2166c25c852d1506157c54d40c98a5a032207cc07f001103d6931807f0c360022078c21f0d3d02f606a80bd2495035606380d51ff5039e073806300e600cc5fc81511c6103ae0038a6901d6011a03bc09900ed02369bc808d07150006000810c8033000425f4007800e0062008c001002103ae23f801881cb00040c040e3855a006206ec01900021402069c1230031033e0008c8a8193000424740c180020a32059c001064502c60008b8a815f000418640a380025252050cbc30031026e0008bf481330004210409780021e7204ac0010931024e5ea8018812300044a1408f80023f22046c0010609021e000895c810b0004643408380020a6a040c0010fe101fe3cb8018804f0004013407b80020d8203cc743003101ce35e801880e31d0400c406d89d6) (q (ReplayFast.packedGroup 1 0x1e4004928d22062a5a002c05f00824b3400f4001800600140058f4300010016001800500172bac00d8a82800b000400680050a5a0024011806901ba) (ReplayFast.packedGroup 0 0xc415f80030016001c00280010096)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32469 : (runProg 6 (evenMask 217) (s32469,get4 s32469 0) p32469).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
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
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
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
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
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
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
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
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h43 h46 h54 h56 h58 h61 h64 h76 h80 h84 h87 h90 h91 h99 h106 h107 h111 h120
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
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
  have good : Claims4 f s32469 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4116,(R Z6847 u28 28),(R u1 Z5 1)⟩,⟨Z909,(R (R Z4904 u20 20) u84 84),(R Z7689 u28 28),Z909⟩,⟨Z1920,(R Z5407 u90 90),Z1920,Z1920⟩,⟨Z2769,Z6048,Z2769,Z2769⟩⟩,⟨⟨Z194,(R Z4306 u90 90),(R Z6989 u111 111),Z194⟩,⟨(R u7 Z1148 7),(R (R (R Z5080 u20 20) u84 84) u90 90),(R Z7809 u111 111),(R u7 Z1148 7)⟩,⟨(R Z2079 u120 120),(R Z5505 u91 91),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z3022 57),(R Z6268 u99 99),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4551,Z7143,(R u65 Z418 65)⟩,⟨(R Z1547 u90 90),(R (R Z5171 u20 20) u84 84),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z5661,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨(R Z3260 u111 111),Z6502,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z4764 u20 20) u76 76) u84 84),Z7289,(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1750,Z5293,Z1750,Z1750⟩,⟨Z2598,Z5818,Z2598,Z2598⟩,⟨Z3632,Z6684,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4148 u20 20) u84 84),(R Z6881 u111 111),(R u65 Z27 65)⟩,⟨(R (R Z969 u87 87) u91 91),(R Z4940 u90 90),(R Z7716 u99 99),(R (R Z969 u87 87) u91 91)⟩,⟨Z1953,(R Z5430 u91 91),Z1953,Z1953⟩,⟨Z2842,Z6094,Z2842,Z2842⟩⟩,⟨⟨Z287,(R Z4362 u91 91),(R Z7018 u99 99),Z287⟩,⟨(R u57 Z1242 57),(R (R (R Z5098 u20 20) u84 84) u91 91),(R Z7847 u111 111),(R u57 Z1242 57)⟩,⟨Z2145,Z5561,Z2145,Z2145⟩,⟨Z3102,(R Z6374 u99 99),Z3102,Z3102⟩⟩,⟨⟨Z460,Z4635,Z7179,Z460⟩,⟨(R Z1603 u87 87),(R (R Z5193 u90 90) u91 91),(R Z1603 u87 87),(R Z1603 u87 87)⟩,⟨(R Z2396 u106 106),Z5692,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3325,(R Z6538 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4798 u76 76) u90 90),(R Z7367 u111 111),(R u7 Z719 7)⟩,⟨Z1821,(R (R Z5322 u90 90) u91 91),Z1821,Z1821⟩,⟨(R Z2634 u179 179),Z5843,(R Z2634 u179 179),(R Z2634 u179 179)⟩,⟨Z3795,(R Z6721 u28 28),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4187 u20 20) u84 84),(R Z6910 u99 99),(R u1 Z43 1)⟩,⟨Z1077,Z5008,(R (R Z7745 u28 28) u111 111),Z1077⟩,⟨Z1975,(R Z5453 u91 91),Z1975,Z1975⟩,⟨(R (R (R u56 (R Z2900 u54 54) 56) u64 64) u184 184),(R Z6144 u99 99),(R (R (R u56 (R Z2900 u54 54) 56) u64 64) u184 184),(R (R (R u56 (R Z2900 u54 54) 56) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z320 71),Z4418,Z7048,(R u71 Z320 71)⟩,⟨(R (R Z1364 u28 28) u155 155),(R (R Z5121 u20 20) u84 84),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R (R u43 Z2210 43) u171 171),Z5603,(R (R u43 Z2210 43) u171 171),(R (R u43 Z2210 43) u171 171)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6416,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),Z4671,(R Z7231 u99 99),(R (R Z545 u91 91) u107 107)⟩,⟨(R u80 Z1646 80),(R Z5215 u91 91),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176),Z5728,(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176),(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176)⟩,⟨Z3385,Z6594,Z3385,Z3385⟩⟩,⟨⟨(R u80 Z800 80),(R Z4838 u76 76),(R (R Z7524 u28 28) u99 99),(R u80 Z800 80)⟩,⟨Z1837,(R (R Z5353 u90 90) u106 106),Z1837,Z1837⟩,⟨Z2674,Z5964,Z2674,Z2674⟩,⟨(R Z3982 u76 76),Z6756,(R Z3982 u76 76),(R Z3982 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4232,Z6957,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1119,(R (R Z5060 u20 20) u84 84),(R Z7764 u28 28),Z1119⟩,⟨Z2030,(R Z5482 u91 91),Z2030,Z2030⟩,⟨(R u121 Z2955 121),Z6204,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4485,(R Z7118 u28 28),(R u80 (R u71 Z362 71) 80)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R Z5143 u20 20) u84 84),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z2256,Z5634,Z2256,Z2256⟩,⟨(R u126 Z3209 126),Z6450,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z629,(R Z4745 u76 76),Z7261,Z629⟩,⟨Z1713,Z5257,Z1713,Z1713⟩,⟨(R u121 Z2535 121),(R Z5766 u106 106),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3498,(R Z6638 u99 99),Z3498,Z3498⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4866 u76 76) u106 106),(R Z7613 u99 99),(R u65 Z845 65)⟩,⟨Z1871,(R (R Z5376 u90 90) u106 106),Z1871,Z1871⟩,⟨Z2732,(R Z6004 u99 99),Z2732,Z2732⟩,⟨(R Z4028 u76 76),Z6816,(R Z4028 u76 76),(R Z4028 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4126 u20 20) u84 84) u90 90),Z6859,(R u1 Z15 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z4914 u20 20) u84 84),(R (R Z7694 u28 28) u111 111),(R (R Z914 u84 84) u90 90)⟩,⟨Z1924,(R Z5413 u90 90),Z1924,Z1924⟩,⟨(R u126 Z2806 126),Z6058,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4311 u90 90),(R Z6995 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u56 Z1197 56),(R (R (R Z5084 u20 20) u84 84) u90 90),(R Z7821 u99 99),(R u56 Z1197 56)⟩,⟨Z2083,Z5514,Z2083,Z2083⟩,⟨(R u57 (R u43 Z3032 43) 57),(R Z6284 u111 111),(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4563 u106 106),Z7148,(R u65 Z427 65)⟩,⟨Z1560,(R (R Z5176 u20 20) u84 84),Z1560,Z1560⟩,⟨Z2339,(R Z5666 u106 106),Z2339,Z2339⟩,⟨(R u126 Z3293 126),Z6510,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u80 Z682 80),(R Z4772 u76 76),(R Z7333 u28 28),(R u80 Z682 80)⟩,⟨(R Z1759 u106 106),Z5301,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2610,Z5824,Z2610,Z2610⟩,⟨Z3644,(R Z6692 u111 111),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4160 u20 20) u84 84),(R Z6891 u28 28),(R u65 Z31 65)⟩,⟨Z1046,(R Z4951 u90 90),Z7729,Z1046⟩,⟨Z1957,(R Z5435 u91 91),Z1957,Z1957⟩,⟨Z2868,Z6114,Z2868,Z2868⟩⟩,⟨⟨Z291,Z4380,(R Z7024 u111 111),Z291⟩,⟨(R u121 Z1279 121),(R (R Z5103 u20 20) u84 84),Z7851,(R u121 Z1279 121)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z5577,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3106,Z6384,Z3106,Z3106⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),Z4646,(R Z7185 u111 111),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z5200 u90 90),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2405,Z5703,Z2405,Z2405⟩,⟨Z3351,(R Z6554 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4802 u76 76) u91 91),Z7383,(R u7 Z725 7)⟩,⟨Z1825,(R Z5334 u90 90),Z1825,Z1825⟩,⟨(R Z2660 u99 99),Z5852,(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3866,Z6727,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4194 u91 91),Z6916,(R u65 Z64 65)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z5019 u106 106),(R (R Z7749 u28 28) u99 99),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1984 7),(R Z5458 u91 91),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2940 57),(R Z6160 u111 111),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4430 u106 106),(R Z7061 u99 99),(R u71 Z327 71)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R Z5126 u20 20) u84 84),(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨(R u43 Z2244 43),(R Z5609 u106 106),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u126 Z3197 126),Z6426,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z561,Z4691,(R Z7241 u99 99),Z561⟩,⟨(R u80 Z1652 80),Z5224,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u80 Z2495 80),Z5736,(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3417,(R Z6604 u99 99),Z3417,Z3417⟩⟩,⟨⟨(R u80 (R Z807 u76 76) 80),(R Z4845 u76 76),(R Z7532 u99 99),(R u80 (R Z807 u76 76) 80)⟩,⟨Z1857,(R Z5359 u90 90),Z1857,Z1857⟩,⟨(R Z2690 u20 20),Z5978,(R Z2690 u20 20),(R Z2690 u20 20)⟩,⟨(R (R Z3990 u76 76) u91 91),(R Z6761 u111 111),(R (R Z3990 u76 76) u91 91),(R (R Z3990 u76 76) u91 91)⟩⟩⟩,⟨⟨⟨Z141,(R Z4263 u90 90),Z6965,Z141⟩,⟨Z1125,(R (R Z5066 u20 20) u84 84),(R Z7768 u28 28),Z1125⟩,⟨(R u56 Z2042 56),(R Z5487 u91 91),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u121 Z2959 121),Z6216,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4490,Z7123,(R u71 Z366 71)⟩,⟨Z1490,(R (R (R Z5149 u20 20) u84 84) u106 106),Z1490,Z1490⟩,⟨Z2261,Z5643,Z2261,Z2261⟩,⟨Z3229,Z6460,Z3229,Z3229⟩⟩,⟨⟨Z641,(R (R (R Z4751 u20 20) u76 76) u84 84),Z7268,Z641⟩,⟨Z1723,Z5266,Z1723,Z1723⟩,⟨(R u121 Z2544 121),(R Z5770 u106 106),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3505,(R Z6648 u99 99),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z853 65),(R Z4881 u76 76),Z7626,(R u65 Z853 65)⟩,⟨Z1893,(R (R Z5381 u90 90) u106 106),Z1893,Z1893⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z6012,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,⟨(R (R Z4051 u20 20) u84 84),Z6827,(R (R Z4051 u20 20) u84 84),(R (R Z4051 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4132 u20 20) u84 84) u91 91),(R Z6865 u99 99),(R u65 Z19 65)⟩,⟨(R Z938 u20 20),(R (R Z4919 u20 20) u84 84),Z7699,(R Z938 u20 20)⟩,⟨Z1937,(R Z5419 u91 91),Z1937,Z1937⟩,⟨(R u126 Z2818 126),(R Z6074 u99 99),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4321 u91 91),(R Z6999 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1222,(R (R (R Z5089 u20 20) u84 84) u91 91),(R Z7826 u99 99),Z1222⟩,⟨(R u57 Z2093 57),Z5527,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z3046 121),Z6354,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z436,(R Z4582 u106 106),(R Z7156 u99 99),Z436⟩,⟨Z1578,(R (R Z5181 u20 20) u84 84),Z1578,Z1578⟩,⟨Z2346,(R Z5671 u106 106),Z2346,Z2346⟩,⟨(R u126 Z3306 126),Z6518,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u80 Z689 80),(R Z4777 u76 76),(R Z7340 u111 111),(R u80 Z689 80)⟩,⟨(R Z1763 u106 106),Z5308,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2614,Z5830,Z2614,Z2614⟩,⟨Z3661,(R Z6702 u111 111),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4170 u20 20) u84 84),Z6896,Z35⟩,⟨Z1058,(R Z4961 u91 91),(R Z7737 u28 28),Z1058⟩,⟨Z1963,(R Z5443 u91 91),Z1963,Z1963⟩,⟨(R (R Z2875 u87 87) u120 120),Z6124,(R (R Z2875 u87 87) u120 120),(R (R Z2875 u87 87) u120 120)⟩⟩,⟨⟨Z295,Z4391,(R Z7028 u111 111),Z295⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R Z5110 u20 20) u84 84),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u43 Z2195 43),(R Z5588 u106 106),(R u43 Z2195 43),(R u43 Z2195 43)⟩,⟨Z3116,Z6394,Z3116,Z3116⟩⟩,⟨⟨Z493,Z4652,(R Z7208 u99 99),Z493⟩,⟨(R u80 Z1635 80),(R Z5204 u90 90),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2411,(R Z5710 u106 106),Z2411,Z2411⟩,⟨Z3359,(R Z6568 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4808 u76 76) u91 91),Z7391,(R u71 Z742 71)⟩,⟨Z1829,(R (R Z5342 u90 90) u106 106),Z1829,Z1829⟩,⟨(R Z2664 u99 99),Z5864,(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨(R Z3915 u91 91),(R Z6738 u28 28),(R Z3915 u91 91),(R Z3915 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4211,Z6923,(R u65 Z68 65)⟩,⟨Z1103,Z5045,(R (R Z7753 u28 28) u99 99),Z1103⟩,⟨(R u7 Z1993 7),(R Z5463 u91 91),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2947 57),Z6172,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z334,Z4439,(R Z7085 u28 28),Z334⟩,⟨Z1447,(R (R Z5132 u20 20) u84 84),Z1447,Z1447⟩,⟨(R u43 Z2248 43),(R Z5615 u106 106),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u126 Z3201 126),Z6434,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z615,Z4707,(R Z7249 u28 28),Z615⟩,⟨(R u1 Z1672 1),Z5236,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2501 u111 111),Z5745,(R Z2501 u111 111),(R Z2501 u111 111)⟩,⟨Z3428,(R Z6620 u111 111),Z3428,Z3428⟩⟩,⟨⟨Z811,(R Z4852 u76 76),(R Z7561 u111 111),Z811⟩,⟨Z1861,(R Z5365 u90 90),Z1861,Z1861⟩,⟨Z2706,Z5988,Z2706,Z2706⟩,⟨(R Z4000 u76 76),Z6794,(R Z4000 u76 76),(R Z4000 u76 76)⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4275 u90 90) u106 106),(R Z6972 u28 28),Z163⟩,⟨(R u7 Z1132 7),(R (R Z5071 u20 20) u84 84),(R Z7780 u99 99),(R u7 Z1132 7)⟩,⟨Z2057,(R Z5493 u91 91),Z2057,Z2057⟩,⟨(R u121 Z2963 121),Z6226,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z370 71),Z4506,(R (R Z7130 u28 28) u99 99),(R u71 Z370 71)⟩,⟨Z1498,(R (R (R Z5153 u20 20) u84 84) u106 106),Z1498,Z1498⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),Z5649,(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨(R (R (R Z3233 u61 61) u64 64) u191 191),Z6476,(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R (R Z3233 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z649,(R (R (R Z4755 u20 20) u76 76) u84 84),(R Z7274 u99 99),Z649⟩,⟨Z1729,(R Z5273 u106 106),Z1729,Z1729⟩,⟨Z2556,(R Z5777 u106 106),Z2556,Z2556⟩,⟨Z3524,Z6656,Z3524,Z3524⟩⟩,⟨⟨Z869,(R Z4885 u76 76),Z7641,Z869⟩,⟨Z1900,(R Z5393 u90 90),Z1900,Z1900⟩,⟨Z2749,(R Z6020 u111 111),Z2749,Z2749⟩,⟨(R Z4060 u90 90),(R Z6839 u28 28),(R Z4060 u90 90),(R Z4060 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4140 u20 20) u84 84),Z6874,(R u65 Z23 65)⟩,⟨Z943,Z4933,Z7708,Z943⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z5424 u91 91),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u56 Z2827 56),Z6082,(R u56 Z2827 56),(R u56 Z2827 56)⟩⟩,⟨⟨Z268,(R (R Z4332 u91 91) u106 106),Z7004,Z268⟩,⟨(R (R Z1232 u87 87) u120 120),(R (R (R Z5094 u20 20) u84 84) u91 91),(R Z7832 u99 99),(R (R Z1232 u87 87) u120 120)⟩,⟨(R u57 Z2102 57),Z5541,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),(R Z6362 u28 28),(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z452,Z4623,Z7165,Z452⟩,⟨Z1589,(R (R Z5186 u20 20) u84 84),Z1589,Z1589⟩,⟨(R u126 Z2384 126),Z5686,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3319,Z6526,Z3319,Z3319⟩⟩,⟨⟨(R u80 Z693 80),(R (R Z4793 u76 76) u90 90),(R (R Z7355 u28 28) u99 99),(R u80 Z693 80)⟩,⟨Z1788,(R (R Z5315 u90 90) u91 91),Z1788,Z1788⟩,⟨Z2625,Z5837,Z2625,Z2625⟩,⟨Z3689,Z6717,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4182 u20 20) u84 84),Z6905,(R u1 Z39 1)⟩,⟨(R Z1073 u87 87),(R Z4981 u106 106),(R (R Z7741 u28 28) u99 99),(R Z1073 u87 87)⟩,⟨Z1971,(R Z5448 u91 91),Z1971,Z1971⟩,⟨(R u56 Z2885 56),(R Z6132 u28 28),(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u7 Z316 7),Z4402,(R Z7035 u111 111),(R u7 Z316 7)⟩,⟨Z1353,(R (R Z5116 u20 20) u84 84),Z1353,Z1353⟩,⟨(R u43 Z2200 43),(R Z5598 u106 106),(R u43 Z2200 43),(R u43 Z2200 43)⟩,⟨Z3120,Z6404,Z3120,Z3120⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z4660,(R Z7220 u99 99),(R (R Z540 u76 76) u91 91)⟩,⟨Z1641,(R Z5210 u91 91),Z1641,Z1641⟩,⟨(R u43 Z2418 43),(R Z5716 u106 106),(R u43 Z2418 43),(R u43 Z2418 43)⟩,⟨Z3378,(R Z6576 u99 99),Z3378,Z3378⟩⟩,⟨⟨(R u80 Z788 80),(R Z4818 u76 76),(R Z7505 u99 99),(R u80 Z788 80)⟩,⟨Z1833,(R Z5348 u90 90),Z1833,Z1833⟩,⟨Z2668,Z5954,Z2668,Z2668⟩,⟨(R (R (R Z3977 u20 20) u76 76) u84 84),Z6744,(R (R (R Z3977 u20 20) u76 76) u84 84),(R (R (R Z3977 u20 20) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨Z88,Z4223,(R Z6929 u111 111),Z88⟩,⟨Z1112,Z5053,(R (R Z7760 u28 28) u111 111),Z1112⟩,⟨(R u71 Z2007 71),(R (R Z5469 u91 91) u106 106),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2951 121),Z6192,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4448,Z7105,(R u7 Z340 7)⟩,⟨Z1464,(R (R (R Z5138 u20 20) u84 84) u106 106),Z1464,Z1464⟩,⟨(R u43 Z2252 43),Z5627,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u126 Z3205 126),Z6442,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z623,(R Z4734 u76 76),(R (R Z7254 u28 28) u111 111),Z623⟩,⟨(R u65 Z1695 65),(R Z5248 u106 106),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2515 57),Z5752,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3446,(R Z6630 u99 99),Z3446,Z3446⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z4861 u76 76) u106 106),(R Z7593 u28 28),(R u1 Z828 1)⟩,⟨(R Z1866 u99 99),(R Z5371 u90 90),(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R (R Z2717 u84 84) u120 120),Z5996,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨(R (R Z4012 u76 76) u106 106),Z6801,(R (R Z4012 u76 76) u106 106),(R (R Z4012 u76 76) u106 106)⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4286 u90 90),Z6980,(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1141 7),(R (R (R Z5075 u20 20) u84 84) u90 90),(R Z7799 u99 99),(R u7 Z1141 7)⟩,⟨Z2071,(R Z5498 u91 91),Z2071,Z2071⟩,⟨Z3018,Z6248,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z398 1),Z4527,(R (R Z7134 u28 28) u111 111),(R u1 Z398 1)⟩,⟨(R u126 Z1536 126),(R (R Z5166 u20 20) u84 84),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2295,Z5656,Z2295,Z2295⟩,⟨Z3244,Z6488,Z3244,Z3244⟩⟩,⟨⟨Z657,(R (R (R Z4760 u20 20) u76 76) u84 84),Z7283,Z657⟩,⟨Z1735,Z5287,Z1735,Z1735⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z5784 u106 106),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,⟨Z3550,Z6670,Z3550,Z3550⟩⟩,⟨⟨Z884,(R Z4892 u76 76),(R Z7657 u111 111),Z884⟩,⟨Z1909,(R Z5399 u90 90),Z1909,Z1909⟩,⟨Z2761,Z6028,Z2761,Z2761⟩,⟨Z4095,(R Z6843 u28 28),Z4095,Z4095⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4122 u20 20) u84 84),(R Z6849 u99 99),(R u1 Z6 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R Z4905 u20 20) u84 84) u90 90),(R (R Z7690 u28 28) u99 99),(R (R Z911 u84 84) u90 90)⟩,⟨Z1921,(R Z5408 u90 90),Z1921,Z1921⟩,⟨Z2770,Z6052,Z2770,Z2770⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4307 u90 90),Z6990,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1149 7),(R (R (R Z5081 u20 20) u84 84) u90 90),Z7810,(R u7 Z1149 7)⟩,⟨(R Z2080 u120 120),(R Z5508 u91 91),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 Z3029 57),Z6272,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4559 u106 106),(R Z7145 u99 99),(R u65 Z421 65)⟩,⟨Z1553,(R (R Z5172 u20 20) u84 84),Z1553,Z1553⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z5662,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨(R Z3261 u111 111),Z6504,(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R u80 Z679 80),(R (R (R Z4766 u20 20) u76 76) u84 84),(R Z7291 u111 111),(R u80 Z679 80)⟩,⟨Z1751,Z5294,Z1751,Z1751⟩,⟨Z2602,Z5819,Z2602,Z2602⟩,⟨Z3633,Z6686,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4150 u20 20) u84 84) u106 106),(R Z6882 u111 111),(R u65 Z28 65)⟩,⟨Z1023,(R Z4946 u90 90),Z7723,Z1023⟩,⟨Z1954,(R Z5431 u91 91),Z1954,Z1954⟩,⟨Z2862,Z6098,Z2862,Z2862⟩⟩,⟨⟨Z288,(R Z4367 u91 91),(R (R Z7019 u99 99) u111 111),Z288⟩,⟨(R u57 Z1245 57),(R (R (R Z5100 u20 20) u84 84) u91 91),Z7848,(R u57 Z1245 57)⟩,⟨Z2151,Z5562,Z2151,Z2151⟩,⟨Z3103,Z6378,Z3103,Z3103⟩⟩,⟨⟨Z462,Z4636,(R Z7181 u99 99),Z462⟩,⟨(R (R Z1604 u87 87) u91 91),(R Z5194 u90 90),(R (R Z1604 u87 87) u91 91),(R (R Z1604 u87 87) u91 91)⟩,⟨(R u43 Z2402 43),Z5694,(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z3326,(R (R Z6542 u28 28) u99 99),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4799 u76 76) u91 91),Z7372,(R u7 Z720 7)⟩,⟨Z1822,(R (R Z5323 u90 90) u91 91),Z1822,Z1822⟩,⟨Z2640,Z5846,Z2640,Z2640⟩,⟨Z3799,Z6722,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4188 u20 20) u84 84),Z6911,(R u1 Z45 1)⟩,⟨Z1079,(R Z5015 u106 106),(R Z7746 u28 28),Z1079⟩,⟨Z1976,(R (R Z5454 u91 91) u106 106),Z1976,Z1976⟩,⟨(R (R (R u56 (R Z2902 u54 54) 56) u64 64) u184 184),Z6148,(R (R (R u56 (R Z2902 u54 54) 56) u64 64) u184 184),(R (R (R u56 (R Z2902 u54 54) 56) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z322 71),Z4419,Z7049,(R u71 Z322 71)⟩,⟨(R (R Z1365 u28 28) u155 155),(R (R Z5122 u20 20) u84 84),(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨(R (R u43 Z2212 43) u171 171),Z5604,(R (R u43 Z2212 43) u171 171),(R (R u43 Z2212 43) u171 171)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6418,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z548,Z4676,Z7234,Z548⟩,⟨(R u80 Z1649 80),(R Z5218 u91 91),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176),Z5730,(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176)⟩,⟨Z3386,Z6596,Z3386,Z3386⟩⟩,⟨⟨(R u80 Z804 80),(R (R Z4839 u76 76) u106 106),(R Z7526 u28 28),(R u80 Z804 80)⟩,⟨Z1838,(R Z5355 u90 90),Z1838,Z1838⟩,⟨(R u56 Z2677 56),Z5968,(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨(R Z3984 u76 76),(R Z6757 u99 99),(R Z3984 u76 76),(R Z3984 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4239,Z6959,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1121,(R (R Z5062 u20 20) u84 84),(R Z7765 u28 28),Z1121⟩,⟨(R u56 Z2036 56),(R Z5483 u91 91),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u121 Z2956 121),(R Z6206 u99 99),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4486,Z7119,(R u71 Z363 71)⟩,⟨Z1476,(R (R Z5144 u20 20) u84 84),Z1476,Z1476⟩,⟨Z2258,Z5637,Z2258,Z2258⟩,⟨(R u126 Z3210 126),Z6452,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨Z631,(R Z4746 u76 76),(R Z7262 u111 111),Z631⟩,⟨Z1717,(R Z5258 u106 106),Z1717,Z1717⟩,⟨(R u121 Z2538 121),(R Z5767 u106 106),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3500,(R (R Z6642 u99 99) u111 111),Z3500,Z3500⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4867 u76 76) u106 106),(R Z7614 u99 99),(R u65 Z847 65)⟩,⟨Z1879,(R (R Z5377 u90 90) u106 106),Z1879,Z1879⟩,⟨Z2735,Z6006,Z2735,Z2735⟩,⟨(R Z4030 u76 76),Z6818,(R Z4030 u76 76),(R Z4030 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4127 u20 20) u84 84) u90 90),Z6861,(R u1 Z16 1)⟩,⟨(R Z915 u90 90),(R (R Z4915 u20 20) u84 84),(R Z7695 u28 28),(R Z915 u90 90)⟩,⟨Z1925,(R Z5414 u90 90),Z1925,Z1925⟩,⟨(R u126 Z2807 126),Z6060,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4315 u91 91),(R Z6996 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u56 Z1198 56),(R (R (R Z5086 u20 20) u84 84) u90 90),(R Z7823 u99 99),(R u56 Z1198 56)⟩,⟨(R u57 (R u43 Z2086 43) 57),Z5517,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨(R u57 Z3033 57),Z6292,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4570 u106 106),(R Z7153 u99 99),(R u65 Z428 65)⟩,⟨Z1566,(R (R Z5177 u20 20) u84 84),Z1566,Z1566⟩,⟨(R Z2342 u111 111),(R Z5667 u106 106),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u126 Z3294 126),Z6512,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z683,(R Z4773 u76 76),Z7337,Z683⟩,⟨(R Z1760 u106 106),Z5302,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2611,Z5826,Z2611,Z2611⟩,⟨Z3645,Z6694,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4162 u20 20) u84 84),Z6893,(R u65 Z32 65)⟩,⟨Z1049,(R Z4952 u91 91),(R Z7733 u28 28),Z1049⟩,⟨Z1960,(R Z5436 u91 91),Z1960,Z1960⟩,⟨(R Z2872 u120 120),Z6118,(R Z2872 u120 120),(R Z2872 u120 120)⟩⟩,⟨⟨Z292,(R Z4383 u106 106),Z7025,Z292⟩,⟨(R u121 Z1280 121),(R (R (R Z5105 u20 20) u84 84) u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z5580,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3107,Z6386,Z3107,Z3107⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),Z4647,Z7203,(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),(R Z5201 u90 90),(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u43 Z2406 43),Z5704,(R u43 Z2406 43),(R u43 Z2406 43)⟩,⟨Z3352,(R (R Z6560 u28 28) u111 111),Z3352,Z3352⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R (R Z4803 u76 76) u91 91) u106 106),Z7388,(R u80 (R u71 Z733 71) 80)⟩,⟨Z1826,(R Z5338 u90 90),Z1826,Z1826⟩,⟨Z2661,Z5858,Z2661,Z2661⟩,⟨Z3868,Z6729,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4197,Z6919,(R u65 Z65 65)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z5020 u106 106),(R (R Z7750 u28 28) u99 99),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1986 7),(R Z5459 u91 91),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2941 57),Z6162,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4431 u106 106),Z7063,(R u71 Z329 71)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R Z5127 u20 20) u84 84),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R u43 Z2245 43),(R Z5610 u106 106),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u126 Z3198 126),Z6428,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u140 140),Z4692,Z7243,(R (R (R Z569 u16 16) u28 28) u140 140)⟩,⟨Z1654,Z5227,Z1654,Z1654⟩,⟨(R u80 Z2498 80),Z5737,(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3422,Z6610,Z3422,Z3422⟩⟩,⟨⟨(R u80 Z808 80),(R Z4847 u76 76),(R Z7547 u99 99),(R u80 Z808 80)⟩,⟨Z1858,(R Z5361 u90 90),Z1858,Z1858⟩,⟨Z2694,Z5980,Z2694,Z2694⟩,⟨(R (R Z3992 u76 76) u91 91),Z6762,(R (R Z3992 u76 76) u91 91),(R (R Z3992 u76 76) u91 91)⟩⟩⟩,⟨⟨⟨Z156,(R Z4266 u90 90),(R Z6968 u111 111),Z156⟩,⟨Z1126,(R (R Z5067 u20 20) u84 84),(R Z7777 u99 99),Z1126⟩,⟨(R u56 Z2044 56),(R Z5489 u91 91),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u121 Z2960 121),Z6218,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z367 71),Z4491,Z7126,(R u71 Z367 71)⟩,⟨Z1495,(R (R (R Z5150 u20 20) u84 84) u106 106),Z1495,Z1495⟩,⟨Z2285,Z5645,Z2285,Z2285⟩,⟨Z3230,Z6464,Z3230,Z3230⟩⟩,⟨⟨Z644,(R (R (R (R Z4752 u20 20) u76 76) u84 84) u90 90),Z7270,Z644⟩,⟨Z1724,Z5267,Z1724,Z1724⟩,⟨(R u121 Z2548 121),(R Z5772 u106 106),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3506,(R Z6650 u99 99),Z3506,Z3506⟩⟩,⟨⟨(R u65 Z854 65),(R Z4882 u76 76),(R Z7627 u111 111),(R u65 Z854 65)⟩,⟨Z1894,(R Z5390 u90 90),Z1894,Z1894⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z6014,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,⟨(R (R Z4052 u20 20) u84 84),(R Z6829 u28 28),(R (R Z4052 u20 20) u84 84),(R (R Z4052 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4136 u20 20) u84 84),(R (R Z6866 u99 99) u111 111),(R u65 Z20 65)⟩,⟨(R Z940 u20 20),(R Z4921 u90 90),Z7701,(R Z940 u20 20)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R Z5420 u91 91),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R Z2821 u120 120),(R Z6076 u99 99),(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨Z247,(R Z4322 u91 91),(R Z7000 u28 28),Z247⟩,⟨(R (R Z1229 u84 84) u87 87),(R (R (R Z5090 u20 20) u84 84) u91 91),(R (R Z7827 u99 99) u111 111),(R (R Z1229 u84 84) u87 87)⟩,⟨(R u57 (R u43 Z2095 43) 57),Z5531,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨(R u121 Z3055 121),Z6356,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z440,(R Z4583 u106 106),Z7158,Z440⟩,⟨Z1579,(R (R Z5182 u20 20) u84 84),Z1579,Z1579⟩,⟨(R Z2347 u111 111),Z5680,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R Z3315 u120 120),Z6520,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R u80 Z690 80),(R Z4782 u76 76),Z7348,(R u80 Z690 80)⟩,⟨(R Z1764 u106 106),Z5309,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2619,Z5831,Z2619,Z2619⟩,⟨Z3663,(R Z6708 u111 111),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4171 u20 20) u84 84),(R Z6898 u111 111),(R u1 Z36 1)⟩,⟨Z1067,(R Z4962 u91 91),(R (R Z7738 u28 28) u111 111),Z1067⟩,⟨Z1966,(R (R Z5444 u91 91) u106 106),Z1966,Z1966⟩,⟨(R (R Z2876 u87 87) u120 120),Z6126,(R (R Z2876 u87 87) u120 120),(R (R Z2876 u87 87) u120 120)⟩⟩,⟨⟨Z296,Z4392,Z7030,Z296⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z5111 u20 20) u84 84),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u43 Z2196 43),Z5590,(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨Z3117,Z6398,Z3117,Z3117⟩⟩,⟨⟨(R u43 Z500 43),Z4654,Z7210,(R u43 Z500 43)⟩,⟨Z1637,(R Z5206 u90 90),Z1637,Z1637⟩,⟨(R u43 Z2412 43),(R Z5712 u106 106),(R u43 Z2412 43),(R u43 Z2412 43)⟩,⟨Z3372,Z6570,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4811 u76 76) u91 91),(R Z7396 u111 111),(R u71 Z745 71)⟩,⟨Z1830,(R Z5344 u90 90),Z1830,Z1830⟩,⟨(R Z2665 u99 99),Z5865,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨(R Z3974 u76 76),Z6740,(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4214 u106 106),(R Z6925 u99 99),(R u65 Z69 65)⟩,⟨Z1105,Z5047,(R Z7754 u28 28),Z1105⟩,⟨(R u7 Z1995 7),(R (R Z5465 u91 91) u106 106),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z6180,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R u7 Z335 7),Z4442,Z7091,(R u7 Z335 7)⟩,⟨Z1458,(R (R Z5133 u20 20) u84 84),Z1458,Z1458⟩,⟨(R u43 Z2249 43),(R Z5616 u106 106),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u126 Z3202 126),Z6436,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z618,Z4714,(R (R Z7250 u28 28) u99 99),Z618⟩,⟨(R u1 Z1675 1),Z5239,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2507,Z5746,Z2507,Z2507⟩,⟨Z3441,Z6622,Z3441,Z3441⟩⟩,⟨⟨(R u1 Z814 1),(R Z4854 u76 76),(R Z7588 u28 28),(R u1 Z814 1)⟩,⟨Z1862,(R Z5366 u90 90),Z1862,Z1862⟩,⟨(R Z2713 u120 120),(R Z5990 u28 28),(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨(R Z4002 u76 76),Z6795,(R Z4002 u76 76),(R Z4002 u76 76)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4276 u90 90) u106 106),(R Z6975 u99 99),(R Z164 u20 20)⟩,⟨(R u7 Z1135 7),(R (R Z5072 u20 20) u84 84),(R Z7791 u111 111),(R u7 Z1135 7)⟩,⟨Z2058,(R Z5494 u91 91),Z2058,Z2058⟩,⟨(R u121 Z2964 121),Z6232,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z387,Z4507,(R Z7131 u28 28),Z387⟩,⟨Z1499,(R (R (R Z5155 u20 20) u84 84) u106 106),Z1499,Z1499⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),Z5652,(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,⟨(R (R (R Z3234 u61 61) u64 64) u191 191),Z6480,(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R (R Z3234 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z650,(R (R (R Z4756 u20 20) u76 76) u84 84),(R (R Z7275 u99 99) u111 111),Z650⟩,⟨Z1730,(R Z5275 u106 106),Z1730,Z1730⟩,⟨Z2560,(R Z5778 u106 106),Z2560,Z2560⟩,⟨Z3545,Z6658,Z3545,Z3545⟩⟩,⟨⟨Z873,(R Z4887 u76 76),(R (R Z7649 u28 28) u111 111),Z873⟩,⟨Z1902,(R Z5395 u90 90),Z1902,Z1902⟩,⟨Z2755,Z6022,Z2755,Z2755⟩,⟨(R Z4082 u106 106),(R Z6840 u28 28),(R Z4082 u106 106),(R Z4082 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4142 u20 20) u84 84),Z6876,(R u65 Z24 65)⟩,⟨(R (R (R Z964 u84 84) u87 87) u91 91),Z4935,(R Z7713 u99 99),(R (R (R Z964 u84 84) u87 87) u91 91)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z5426 u91 91),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R u56 Z2830 56),Z6084,(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨Z269,(R Z4338 u91 91),(R Z7006 u111 111),Z269⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z5095 u20 20) u84 84) u91 91),(R Z7837 u111 111),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨(R u121 Z2126 121),(R Z5543 u106 106),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R Z6364 u28 28),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z453,Z4627,(R Z7167 u111 111),Z453⟩,⟨Z1595,(R (R Z5188 u20 20) u84 84),Z1595,Z1595⟩,⟨(R u126 Z2388 126),Z5688,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3321,Z6530,Z3321,Z3321⟩⟩,⟨⟨Z703,(R (R Z4794 u76 76) u90 90),(R Z7357 u28 28),Z703⟩,⟨Z1818,(R (R Z5316 u90 90) u91 91),Z1818,Z1818⟩,⟨Z2629,Z5839,Z2629,Z2629⟩,⟨Z3690,Z6718,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4183 u20 20) u84 84),Z6906,(R u1 Z40 1)⟩,⟨Z1074,Z4987,(R Z7742 u28 28),Z1074⟩,⟨Z1972,(R Z5449 u91 91),Z1972,Z1972⟩,⟨(R u56 Z2888 56),Z6136,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u7 Z317 7),Z4407,Z7036,(R u7 Z317 7)⟩,⟨Z1358,(R (R (R Z5117 u20 20) u84 84) u106 106),Z1358,Z1358⟩,⟨(R u43 Z2206 43),Z5600,(R u43 Z2206 43),(R u43 Z2206 43)⟩,⟨Z3121,Z6406,Z3121,Z3121⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4665,Z7222,(R (R Z541 u76 76) u107 107)⟩,⟨(R u80 Z1642 80),(R Z5211 u91 91),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2454,Z5725,Z2454,Z2454⟩,⟨Z3380,Z6580,Z3380,Z3380⟩⟩,⟨⟨(R u80 Z794 80),(R Z4825 u76 76),Z7510,(R u80 Z794 80)⟩,⟨Z1834,(R Z5350 u90 90),Z1834,Z1834⟩,⟨Z2669,Z5956,Z2669,Z2669⟩,⟨(R (R (R Z3978 u20 20) u76 76) u84 84),(R Z6745 u111 111),(R (R (R Z3978 u20 20) u76 76) u84 84),(R (R (R Z3978 u20 20) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4227,Z6930,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1114,(R (R (R Z5057 u20 20) u84 84) u90 90),(R Z7761 u28 28),Z1114⟩,⟨(R u71 Z2013 71),(R (R Z5471 u91 91) u106 106),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2952 121),(R Z6196 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4455,Z7107,(R u7 Z341 7)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R Z5140 u20 20) u84 84),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2253,Z5628,Z2253,Z2253⟩,⟨(R u126 Z3206 126),Z6444,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z625,(R (R Z4736 u76 76) u91 91),(R Z7255 u28 28),Z625⟩,⟨(R u65 Z1703 65),Z5251,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2518 57),(R Z5761 u106 106),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3489,(R Z6632 u99 99),Z3489,Z3489⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z4862 u76 76) u106 106),(R (R Z7594 u28 28) u111 111),(R u1 Z830 1)⟩,⟨(R Z1867 u99 99),(R Z5372 u90 90),(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R (R Z2718 u84 84) u120 120),Z5998,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨(R Z4018 u76 76),Z6802,(R Z4018 u76 76),(R Z4018 u76 76)⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4288 u90 90),(R Z6982 u28 28),(R Z189 u76 76)⟩,⟨(R u7 Z1143 7),(R (R (R Z5076 u20 20) u84 84) u90 90),(R (R Z7800 u99 99) u111 111),(R u7 Z1143 7)⟩,⟨Z2074,(R Z5499 u91 91),Z2074,Z2074⟩,⟨(R u57 Z3019 57),Z6252,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u1 Z404 1),Z4531,(R Z7135 u28 28),(R u1 Z404 1)⟩,⟨(R u126 Z1541 126),(R (R Z5167 u20 20) u84 84),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2308,Z5657,Z2308,Z2308⟩,⟨Z3246,Z6492,Z3246,Z3246⟩⟩,⟨⟨(R (R (R Z674 u16 16) u46 46) u142 142),(R (R (R Z4761 u20 20) u76 76) u84 84),Z7285,(R (R (R Z674 u16 16) u46 46) u142 142)⟩,⟨Z1736,Z5288,Z1736,Z1736⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z5785 u106 106),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨Z3609,Z6672,Z3609,Z3609⟩⟩,⟨⟨(R Z885 u20 20),(R Z4893 u76 76),Z7659,(R Z885 u20 20)⟩,⟨Z1911,(R Z5401 u90 90),Z1911,Z1911⟩,⟨Z2764,Z6036,Z2764,Z2764⟩,⟨Z4100,(R Z6844 u28 28),Z4100,Z4100⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4123 u20 20) u84 84),(R Z6856 u99 99),(R u1 Z7 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z4909 u20 20) u84 84),(R Z7692 u28 28),(R (R Z912 u84 84) u90 90)⟩,⟨Z1922,(R Z5410 u90 90),Z1922,Z1922⟩,⟨Z2771,Z6054,Z2771,Z2771⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4308 u90 90),(R Z6993 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1182,(R (R (R Z5082 u20 20) u84 84) u90 90),(R Z7812 u111 111),Z1182⟩,⟨(R Z2081 u120 120),Z5509,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u57 (R u43 Z3030 43) 57),Z6276,(R u57 (R u43 Z3030 43) 57),(R u57 (R u43 Z3030 43) 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4561 u106 106),Z7146,(R u65 Z422 65)⟩,⟨Z1554,(R (R Z5173 u20 20) u84 84),Z1554,Z1554⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R Z5664 u106 106),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨(R Z3263 u111 111),(R Z6506 u99 99),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R u80 Z680 80),(R (R (R Z4767 u20 20) u76 76) u84 84),Z7292,(R u80 Z680 80)⟩,⟨Z1754,Z5296,Z1754,Z1754⟩,⟨Z2607,Z5821,Z2607,Z2607⟩,⟨Z3635,Z6688,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4152 u20 20) u84 84) u106 106),Z6884,(R u65 Z29 65)⟩,⟨Z1032,(R Z4947 u90 90),Z7726,Z1032⟩,⟨Z1955,(R Z5432 u91 91),Z1955,Z1955⟩,⟨Z2863,Z6100,Z2863,Z2863⟩⟩,⟨⟨Z289,Z4371,(R Z7020 u99 99),Z289⟩,⟨(R u57 Z1248 57),(R (R (R Z5101 u20 20) u84 84) u91 91),(R Z7849 u111 111),(R u57 Z1248 57)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z5565,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3104,Z6380,Z3104,Z3104⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4641,Z7182,(R (R Z487 u76 76) u90 90)⟩,⟨(R (R Z1605 u87 87) u91 91),(R Z5196 u90 90),(R (R Z1605 u87 87) u91 91),(R (R Z1605 u87 87) u91 91)⟩,⟨Z2403,Z5698,Z2403,Z2403⟩,⟨Z3327,(R Z6546 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4800 u76 76) u91 91),(R Z7378 u99 99),(R u7 Z722 7)⟩,⟨Z1823,(R (R Z5325 u90 90) u91 91),Z1823,Z1823⟩,⟨Z2644,Z5848,Z2644,Z2644⟩,⟨Z3823,(R Z6724 u99 99),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4190 u90 90),Z6912,(R u65 Z62 65)⟩,⟨Z1082,(R Z5016 u106 106),(R Z7747 u28 28),Z1082⟩,⟨Z1977,(R Z5456 u91 91),Z1977,Z1977⟩,⟨(R (R (R u56 (R Z2904 u54 54) 56) u64 64) u184 184),Z6150,(R (R (R u56 (R Z2904 u54 54) 56) u64 64) u184 184),(R (R (R u56 (R Z2904 u54 54) 56) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z324 71),Z4420,(R Z7050 u111 111),(R u71 Z324 71)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R Z5123 u20 20) u84 84),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2242,Z5606,Z2242,Z2242⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6422 u99 99),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z550,Z4679,(R Z7238 u28 28),Z550⟩,⟨Z1650,(R Z5220 u91 91),Z1650,Z1650⟩,⟨(R (R (R (R Z2480 u16 16) u46 46) u64 64) u176 176),Z5731,(R (R (R (R Z2480 u16 16) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u16 16) u46 46) u64 64) u176 176)⟩,⟨Z3388,Z6600,Z3388,Z3388⟩⟩,⟨⟨(R u80 (R Z805 u76 76) 80),(R Z4841 u76 76),(R Z7527 u28 28),(R u80 (R Z805 u76 76) 80)⟩,⟨Z1855,(R Z5356 u90 90),Z1855,Z1855⟩,⟨(R u56 Z2678 56),Z5974,(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨(R (R Z3986 u76 76) u90 90),Z6759,(R (R Z3986 u76 76) u90 90),(R (R Z3986 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4251,(R Z6961 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1123,(R (R (R Z5063 u20 20) u84 84) u106 106),(R (R Z7766 u28 28) u111 111),Z1123⟩,⟨(R u56 Z2038 56),(R Z5484 u91 91),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u121 Z2957 121),(R Z6208 u99 99),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z364 71),Z4487,(R Z7121 u99 99),(R u71 Z364 71)⟩,⟨Z1485,(R (R Z5146 u20 20) u84 84),Z1485,Z1485⟩,⟨Z2259,Z5639,Z2259,Z2259⟩,⟨Z3211,(R Z6454 u28 28),Z3211,Z3211⟩⟩,⟨⟨Z632,(R Z4749 u76 76),(R Z7265 u99 99),Z632⟩,⟨Z1718,Z5261,Z1718,Z1718⟩,⟨(R u121 Z2541 121),(R Z5768 u106 106),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3501,(R (R Z6644 u99 99) u111 111),Z3501,Z3501⟩⟩,⟨⟨(R u65 Z849 65),(R Z4876 u76 76),(R Z7616 u99 99),(R u65 Z849 65)⟩,⟨Z1885,(R (R Z5378 u90 90) u106 106),Z1885,Z1885⟩,⟨Z2738,Z6008,Z2738,Z2738⟩,⟨(R Z4042 u76 76),(R Z6822 u99 99),(R Z4042 u76 76),(R Z4042 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4128 u20 20) u84 84) u90 90),(R Z6863 u99 99),(R u1 Z17 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z4916 u20 20) u84 84),(R Z7696 u28 28),(R (R Z916 u84 84) u90 90)⟩,⟨Z1928,(R Z5417 u90 90),Z1928,Z1928⟩,⟨(R u126 Z2815 126),(R Z6062 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4316 u91 91),(R Z6997 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u56 Z1202 56),(R (R (R Z5087 u20 20) u84 84) u90 90),(R (R Z7824 u99 99) u111 111),(R u56 Z1202 56)⟩,⟨(R u57 Z2089 57),Z5519,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 (R u43 Z3034 43) 57),Z6350,(R u57 (R u43 Z3034 43) 57),(R u57 (R u43 Z3034 43) 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4575 u106 106),(R Z7154 u99 99),(R u65 Z430 65)⟩,⟨Z1571,(R (R Z5178 u20 20) u84 84),Z1571,Z1571⟩,⟨(R Z2344 u111 111),(R Z5668 u106 106),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u126 Z3302 126),Z6514,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z686,(R (R Z4774 u76 76) u106 106),Z7338,Z686⟩,⟨Z1761,Z5305,Z1761,Z1761⟩,⟨Z2612,Z5827,Z2612,Z2612⟩,⟨Z3649,Z6698,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4166 u20 20) u84 84),(R Z6894 u99 99),(R u65 Z33 65)⟩,⟨Z1054,(R Z4953 u91 91),(R (R Z7734 u28 28) u99 99),Z1054⟩,⟨Z1961,(R Z5439 u91 91),Z1961,Z1961⟩,⟨(R (R Z2873 u87 87) u120 120),Z6120,(R (R Z2873 u87 87) u120 120),(R (R Z2873 u87 87) u120 120)⟩⟩,⟨⟨Z293,(R Z4384 u106 106),Z7026,Z293⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z5107 u20 20) u84 84),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u43 Z2191 43),Z5583,(R u43 Z2191 43),(R u43 Z2191 43)⟩,⟨Z3114,(R Z6390 u111 111),Z3114,Z3114⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z4648,Z7204,(R (R Z491 u90 90) u106 106)⟩,⟨(R (R (R (R Z1630 u16 16) u30 30) u64 64) u160 160),(R Z5202 u90 90),(R (R (R (R Z1630 u16 16) u30 30) u64 64) u160 160),(R (R (R (R Z1630 u16 16) u30 30) u64 64) u160 160)⟩,⟨(R u43 Z2407 43),Z5707,(R u43 Z2407 43),(R u43 Z2407 43)⟩,⟨Z3353,(R Z6562 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R Z4805 u76 76) u91 91),(R Z7389 u111 111),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1827,(R Z5340 u90 90),Z1827,Z1827⟩,⟨(R Z2662 u99 99),Z5859,(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨(R Z3895 u76 76),Z6731,(R Z3895 u76 76),(R Z3895 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4199,Z6920,(R u65 Z66 65)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5038,(R (R (R Z7751 u28 28) u99 99) u111 111),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1990 7),(R Z5460 u91 91),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2945 57),Z6164,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4432 u106 106),Z7083,(R u71 Z331 71)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z5128 u20 20) u84 84) u106 106),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨(R u43 Z2246 43),(R Z5612 u106 106),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u126 Z3199 126),Z6430,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z599,Z4701,Z7244,Z599⟩,⟨Z1659,Z5231,Z1659,Z1659⟩,⟨(R u80 Z2499 80),Z5739,(R u80 Z2499 80),(R u80 Z2499 80)⟩,⟨Z3425,Z6614,Z3425,Z3425⟩⟩,⟨⟨(R u80 (R Z809 u76 76) 80),(R Z4848 u76 76),(R Z7548 u99 99),(R u80 (R Z809 u76 76) 80)⟩,⟨Z1859,(R Z5362 u90 90),Z1859,Z1859⟩,⟨Z2695,Z5984,Z2695,Z2695⟩,⟨(R Z3996 u76 76),(R Z6769 u28 28),(R Z3996 u76 76),(R Z3996 u76 76)⟩⟩⟩,⟨⟨⟨Z159,(R Z4272 u90 90),Z6969,Z159⟩,⟨Z1127,(R (R Z5068 u20 20) u84 84),(R Z7778 u99 99),Z1127⟩,⟨(R u56 Z2047 56),(R Z5490 u91 91),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u121 Z2961 121),Z6220,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4494,(R Z7128 u28 28),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1496,(R (R (R Z5151 u20 20) u84 84) u106 106),Z1496,Z1496⟩,⟨(R (R Z2289 u106 106) u107 107),Z5646,(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3231,(R Z6468 u99 99),Z3231,Z3231⟩⟩,⟨⟨Z646,(R (R (R (R Z4753 u20 20) u76 76) u84 84) u91 91),(R Z7272 u99 99),Z646⟩,⟨Z1725,(R Z5269 u106 106),Z1725,Z1725⟩,⟨(R u121 Z2550 121),(R Z5773 u106 106),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3519,(R Z6652 u99 99),Z3519,Z3519⟩⟩,⟨⟨(R u65 Z856 65),(R Z4883 u76 76),Z7628,(R u65 Z856 65)⟩,⟨Z1897,(R Z5391 u90 90),Z1897,Z1897⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z6016,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,⟨(R Z4058 u90 90),(R Z6832 u99 99),(R Z4058 u90 90),(R Z4058 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4138 u20 20) u84 84),(R Z6867 u99 99),(R u65 Z21 65)⟩,⟨(R Z941 u20 20),Z4926,(R Z7702 u111 111),(R Z941 u20 20)⟩,⟨(R (R Z1947 u54 54) u166 166),(R (R Z5421 u91 91) u106 106),(R (R Z1947 u54 54) u166 166),(R (R Z1947 u54 54) u166 166)⟩,⟨Z2825,Z6078,Z2825,Z2825⟩⟩,⟨⟨Z263,(R Z4323 u91 91),(R Z7002 u99 99),Z263⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z5091 u20 20) u84 84) u91 91),(R Z7828 u99 99),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨(R u57 (R u43 Z2099 43) 57),(R Z5532 u106 106),(R u57 (R u43 Z2099 43) 57),(R u57 (R u43 Z2099 43) 57)⟩,⟨(R (R Z3069 u91 91) u107 107),Z6358,(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩⟩,⟨⟨Z446,(R Z4584 u106 106),Z7163,Z446⟩,⟨Z1582,(R (R Z5183 u20 20) u84 84),Z1582,Z1582⟩,⟨(R u126 Z2377 126),Z5683,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3317,(R Z6522 u111 111),Z3317,Z3317⟩⟩,⟨⟨(R u80 Z691 80),(R (R (R Z4784 u76 76) u90 90) u91 91),(R Z7350 u111 111),(R u80 Z691 80)⟩,⟨(R u43 Z1773 43),Z5312,(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨Z2620,Z5833,Z2620,Z2620⟩,⟨Z3665,Z6710,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4174 u20 20) u84 84),Z6901,(R u1 Z37 1)⟩,⟨(R Z1070 u87 87),(R Z4964 u91 91),(R Z7739 u28 28),(R Z1070 u87 87)⟩,⟨Z1968,(R Z5446 u91 91),Z1968,Z1968⟩,⟨(R Z2877 u87 87),Z6128,(R Z2877 u87 87),(R Z2877 u87 87)⟩⟩,⟨⟨Z297,Z4399,(R Z7031 u111 111),Z297⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R Z5114 u20 20) u84 84),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u43 Z2197 43),Z5594,(R u43 Z2197 43),(R u43 Z2197 43)⟩,⟨Z3118,Z6400,Z3118,Z3118⟩⟩,⟨⟨(R u43 Z503 43),Z4658,Z7211,(R u43 Z503 43)⟩,⟨(R u80 Z1638 80),(R Z5207 u90 90),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u43 Z2413 43),(R Z5713 u106 106),(R u43 Z2413 43),(R u43 Z2413 43)⟩,⟨Z3373,Z6572,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4812 u76 76) u91 91),(R Z7494 u99 99),(R u71 Z748 71)⟩,⟨Z1831,(R Z5345 u90 90),Z1831,Z1831⟩,⟨Z2666,Z5868,Z2666,Z2666⟩,⟨(R Z3975 u76 76),(R Z6741 u99 99),(R Z3975 u76 76),(R Z3975 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4215 u106 106),Z6926,(R u65 Z70 65)⟩,⟨Z1108,Z5050,(R (R Z7756 u28 28) u111 111),Z1108⟩,⟨(R u7 Z1996 7),(R (R Z5466 u91 91) u106 106),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2949 121),Z6184,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4443,Z7096,(R u7 Z337 7)⟩,⟨Z1459,(R (R Z5136 u20 20) u84 84),Z1459,Z1459⟩,⟨(R u43 Z2250 43),Z5625,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u126 Z3203 126),(R Z6438 u111 111),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z620,Z4719,(R Z7252 u28 28),Z620⟩,⟨(R u65 Z1692 65),Z5243,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2509 57),Z5748,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3443,Z6626,Z3443,Z3443⟩⟩,⟨⟨(R u1 Z817 1),(R Z4855 u76 76),(R (R Z7590 u28 28) u99 99),(R u1 Z817 1)⟩,⟨Z1863,(R Z5368 u90 90),Z1863,Z1863⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z5992 u28 28),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨(R (R Z4010 u76 76) u106 106),(R Z6796 u28 28),(R (R Z4010 u76 76) u106 106),(R (R Z4010 u76 76) u106 106)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4283 u90 90),Z6976,(R Z165 u20 20)⟩,⟨(R u7 Z1137 7),(R (R (R (R Z5073 u20 20) u84 84) u90 90) u91 91),Z7796,(R u7 Z1137 7)⟩,⟨Z2061,(R Z5495 u91 91),Z2061,Z2061⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6240,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4510,(R Z7132 u28 28),(R u1 Z389 1)⟩,⟨(R u126 Z1530 126),(R (R (R Z5156 u20 20) u84 84) u106 106),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z5653 u106 106),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨(R (R (R Z3235 u61 61) u64 64) u191 191),(R Z6484 u111 111),(R (R (R Z3235 u61 61) u64 64) u191 191),(R (R (R Z3235 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z651,(R (R (R Z4757 u20 20) u76 76) u84 84),(R Z7276 u99 99),Z651⟩,⟨Z1732,(R Z5276 u106 106),Z1732,Z1732⟩,⟨Z2576,(R Z5779 u106 106),Z2576,Z2576⟩,⟨Z3546,(R Z6664 u111 111),Z3546,Z3546⟩⟩,⟨⟨Z881,(R Z4888 u76 76),(R Z7650 u28 28),Z881⟩,⟨Z1903,(R Z5396 u90 90),Z1903,Z1903⟩,⟨Z2757,Z6024,Z2757,Z2757⟩,⟨(R Z4083 u106 106),(R (R Z6841 u28 28) u99 99),(R Z4083 u106 106),(R Z4083 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4144 u20 20) u84 84),(R Z6878 u111 111),(R u65 Z25 65)⟩,⟨(R (R Z966 u84 84) u87 87),(R (R Z4937 u90 90) u91 91),(R Z7714 u99 99),(R (R Z966 u84 84) u87 87)⟩,⟨Z1951,(R Z5427 u91 91),Z1951,Z1951⟩,⟨Z2836,Z6086,Z2836,Z2836⟩⟩,⟨⟨Z270,(R Z4342 u91 91),(R Z7016 u99 99),Z270⟩,⟨Z1235,(R (R (R Z5096 u20 20) u84 84) u91 91),(R Z7843 u111 111),Z1235⟩,⟨(R u121 Z2128 121),(R Z5549 u106 106),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z6368,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z456,Z4628,(R Z7171 u111 111),Z456⟩,⟨(R (R Z1600 u87 87) u91 91),(R (R Z5189 u20 20) u84 84),(R (R Z1600 u87 87) u91 91),(R (R Z1600 u87 87) u91 91)⟩,⟨(R u126 Z2390 126),Z5689,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3322,Z6532,Z3322,Z3322⟩⟩,⟨⟨Z705,(R (R Z4795 u76 76) u90 90),(R (R Z7359 u28 28) u111 111),Z705⟩,⟨Z1819,(R (R (R Z5317 u90 90) u91 91) u106 106),Z1819,Z1819⟩,⟨Z2630,Z5841,Z2630,Z2630⟩,⟨Z3696,Z6719,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4184 u20 20) u84 84),(R Z6907 u28 28),(R u1 Z41 1)⟩,⟨(R Z1075 u87 87),Z4989,(R Z7743 u28 28),(R Z1075 u87 87)⟩,⟨Z1973,(R Z5450 u91 91),Z1973,Z1973⟩,⟨(R u56 Z2897 56),Z6138,(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R u71 Z318 71),Z4408,(R Z7043 u28 28),(R u71 Z318 71)⟩,⟨Z1359,(R (R Z5119 u20 20) u84 84),Z1359,Z1359⟩,⟨(R u43 Z2207 43),Z5601,(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨Z3123,Z6408,Z3123,Z3123⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),Z4667,Z7225,(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨Z1643,(R (R Z5212 u91 91) u106 106),Z1643,Z1643⟩,⟨Z2459,Z5726,Z2459,Z2459⟩,⟨Z3382,Z6584,Z3382,Z3382⟩⟩,⟨⟨(R u80 Z798 80),(R (R Z4828 u76 76) u106 106),(R Z7512 u28 28),(R u80 Z798 80)⟩,⟨Z1835,(R Z5351 u90 90),Z1835,Z1835⟩,⟨(R u56 Z2671 56),Z5958,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨(R (R (R Z3979 u20 20) u76 76) u84 84),Z6746,(R (R (R Z3979 u20 20) u76 76) u84 84),(R (R (R Z3979 u20 20) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4230,Z6931,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1115,(R (R (R Z5058 u20 20) u84 84) u91 91),(R Z7762 u28 28),Z1115⟩,⟨(R u71 Z2019 71),(R (R Z5472 u91 91) u106 106),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2953 121),Z6200,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4462,(R Z7108 u28 28),(R u7 Z344 7)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R Z5141 u20 20) u84 84),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨Z2254,Z5631,Z2254,Z2254⟩,⟨(R u126 Z3207 126),Z6446,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z626,(R Z4738 u76 76),(R Z7256 u28 28),Z626⟩,⟨(R u65 Z1704 65),Z5254,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2524 57),(R Z5763 u106 106),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3491,(R Z6634 u99 99),Z3491,Z3491⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4863 u76 76) u106 106),(R Z7595 u28 28),(R u65 Z840 65)⟩,⟨(R Z1868 u99 99),(R (R Z5374 u90 90) u106 106),(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨Z2719,Z6000,Z2719,Z2719⟩,⟨(R Z4019 u76 76),(R Z6811 u99 99),(R Z4019 u76 76),(R Z4019 u76 76)⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4294 u90 90),Z6987,(R Z190 u84 84)⟩,⟨(R u7 Z1145 7),(R (R (R Z5077 u20 20) u84 84) u90 90),(R Z7801 u99 99),(R u7 Z1145 7)⟩,⟨(R Z2077 u120 120),(R Z5502 u91 91),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u57 Z3020 57),Z6260,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z405 1),Z4532,(R Z7136 u28 28),(R u1 Z405 1)⟩,⟨(R u126 Z1542 126),(R (R Z5168 u20 20) u84 84),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2310,Z5658,Z2310,Z2310⟩,⟨(R Z3258 u111 111),(R Z6494 u28 28),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142),(R (R (R Z4762 u20 20) u76 76) u84 84),(R Z7287 u111 111),(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142)⟩,⟨Z1741,Z5290,Z1741,Z1741⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z5788 u106 106),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,⟨Z3610,(R Z6680 u111 111),Z3610,Z3610⟩⟩,⟨⟨(R Z887 u20 20),(R Z4897 u76 76),(R Z7669 u99 99),(R Z887 u20 20)⟩,⟨Z1914,(R Z5402 u90 90),Z1914,Z1914⟩,⟨Z2766,Z6040,Z2766,Z2766⟩,⟨Z4107,(R (R Z6845 u28 28) u111 111),Z4107,Z4107⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4124 u20 20) u84 84),Z6858,(R u1 Z13 1)⟩,⟨(R Z913 u84 84),(R (R (R Z4911 u20 20) u84 84) u106 106),(R Z7693 u28 28),(R Z913 u84 84)⟩,⟨Z1923,(R Z5411 u90 90),Z1923,Z1923⟩,⟨(R u126 Z2803 126),Z6056,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4309 u90 90),(R (R Z6994 u28 28) u99 99),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u56 Z1191 56),(R (R (R Z5083 u20 20) u84 84) u90 90),(R Z7819 u99 99),(R u56 Z1191 56)⟩,⟨(R Z2082 u120 120),Z5513,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 Z3031 57),Z6280,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4562 u106 106),Z7147,(R u65 Z424 65)⟩,⟨Z1557,(R (R Z5174 u20 20) u84 84),Z1557,Z1557⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z5665 u106 106),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨(R u126 Z3291 126),(R Z6508 u99 99),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u80 Z681 80),(R (R Z4768 u76 76) u90 90),(R Z7313 u99 99),(R u80 Z681 80)⟩,⟨Z1757,Z5297,Z1757,Z1757⟩,⟨Z2608,Z5822,Z2608,Z2608⟩,⟨Z3642,(R Z6690 u111 111),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4159 u20 20) u84 84),Z6889,(R u65 Z30 65)⟩,⟨Z1044,(R Z4950 u90 90),(R Z7727 u111 111),Z1044⟩,⟨Z1956,(R (R Z5433 u91 91) u106 106),Z1956,Z1956⟩,⟨Z2865,Z6104,Z2865,Z2865⟩⟩,⟨⟨Z290,Z4379,(R Z7021 u99 99),Z290⟩,⟨(R u57 Z1251 57),(R (R Z5102 u20 20) u84 84),(R Z7850 u111 111),(R u57 Z1251 57)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z5571,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3105,Z6382,Z3105,Z3105⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),Z4643,Z7184,(R (R Z488 u76 76) u106 106)⟩,⟨Z1606,(R (R Z5198 u90 90) u106 106),Z1606,Z1606⟩,⟨Z2404,Z5701,Z2404,Z2404⟩,⟨Z3328,(R Z6550 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4801 u76 76) u91 91),(R Z7379 u99 99),(R u7 Z723 7)⟩,⟨Z1824,(R (R Z5326 u90 90) u91 91),Z1824,Z1824⟩,⟨Z2646,Z5849,Z2646,Z2646⟩,⟨Z3854,Z6725,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4191 u90 90),Z6913,(R u65 Z63 65)⟩,⟨Z1088,(R Z5017 u106 106),(R (R Z7748 u28 28) u99 99),Z1088⟩,⟨(R u7 Z1981 7),(R Z5457 u91 91),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2939 57),Z6152,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4427,(R Z7058 u28 28),(R u71 Z326 71)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R Z5125 u20 20) u84 84),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u43 Z2243 43),Z5607,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u126 Z3195 126),(R Z6424 u99 99),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z555,Z4680,Z7239,Z555⟩,⟨(R u80 Z1651 80),(R Z5221 u91 91),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u80 Z2493 80),Z5734,(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3390,(R Z6602 u99 99),Z3390,Z3390⟩⟩,⟨⟨(R u80 (R Z806 u76 76) 80),(R Z4842 u76 76),(R Z7529 u28 28),(R u80 (R Z806 u76 76) 80)⟩,⟨Z1856,(R Z5357 u90 90),Z1856,Z1856⟩,⟨(R u56 Z2683 56),Z5976,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨(R (R Z3988 u76 76) u90 90),Z6760,(R (R Z3988 u76 76) u90 90),(R (R Z3988 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4256 u90 90) u91 91),(R Z6964 u99 99),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1124,(R (R Z5065 u20 20) u84 84),(R (R Z7767 u28 28) u111 111),Z1124⟩,⟨Z2041,(R Z5486 u91 91),Z2041,Z2041⟩,⟨(R u121 Z2958 121),Z6212,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4489,Z7122,(R u80 (R u71 Z365 71) 80)⟩,⟨Z1487,(R (R Z5147 u20 20) u84 84),Z1487,Z1487⟩,⟨Z2260,Z5642,Z2260,Z2260⟩,⟨Z3228,(R Z6456 u28 28),Z3228,Z3228⟩⟩,⟨⟨Z635,(R Z4750 u76 76),Z7267,Z635⟩,⟨Z1720,Z5264,Z1720,Z1720⟩,⟨(R u121 Z2542 121),(R Z5769 u106 106),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3503,(R Z6646 u99 99),Z3503,Z3503⟩⟩,⟨⟨(R u65 Z851 65),(R Z4877 u76 76),Z7625,(R u65 Z851 65)⟩,⟨Z1888,(R (R Z5380 u90 90) u106 106),Z1888,Z1888⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z6010,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,⟨(R Z4046 u76 76),Z6825,(R Z4046 u76 76),(R Z4046 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4130 u20 20) u84 84) u91 91),(R Z6864 u99 99),(R u1 Z18 1)⟩,⟨Z917,(R (R Z4917 u20 20) u84 84),(R Z7698 u99 99),Z917⟩,⟨Z1931,(R Z5418 u91 91),Z1931,Z1931⟩,⟨(R u126 Z2816 126),Z6068,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4319 u91 91),(R (R Z6998 u28 28) u111 111),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1203 u20 20),(R (R (R Z5088 u20 20) u84 84) u91 91),(R Z7825 u99 99),(R Z1203 u20 20)⟩,⟨(R u57 Z2091 57),Z5524,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z3045 121),Z6352,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4581 u106 106),(R (R Z7155 u99 99) u111 111),(R u65 Z431 65)⟩,⟨Z1577,(R (R Z5179 u20 20) u84 84),Z1577,Z1577⟩,⟨(R Z2345 u111 111),(R Z5670 u106 106),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u126 Z3303 126),Z6516,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z687,(R Z4776 u76 76),Z7339,Z687⟩,⟨(R Z1762 u106 106),Z5306,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2613,Z5828,Z2613,Z2613⟩,⟨Z3651,Z6700,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4168 u20 20) u84 84),Z6895,(R u65 Z34 65)⟩,⟨Z1056,(R (R Z4956 u91 91) u106 106),(R Z7736 u28 28),Z1056⟩,⟨Z1962,(R Z5442 u91 91),Z1962,Z1962⟩,⟨(R (R Z2874 u87 87) u120 120),Z6122,(R (R Z2874 u87 87) u120 120),(R (R Z2874 u87 87) u120 120)⟩⟩,⟨⟨Z294,Z4390,Z7027,Z294⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R Z5108 u20 20) u84 84),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u43 Z2194 43),Z5587,(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨Z3115,(R Z6392 u111 111),Z3115,Z3115⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),Z4651,(R Z7205 u28 28),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),(R Z5203 u90 90),(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2409,(R Z5709 u106 106),Z2409,Z2409⟩,⟨Z3357,(R Z6566 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R Z4806 u76 76) u91 91),Z7390,(R u80 (R u71 Z739 71) 80)⟩,⟨Z1828,(R Z5341 u90 90),Z1828,Z1828⟩,⟨(R Z2663 u99 99),Z5862,(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨(R (R Z3903 u20 20) u84 84),Z6737,(R (R Z3903 u20 20) u84 84),(R (R Z3903 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4203,Z6921,(R u65 Z67 65)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5043,(R (R Z7752 u28 28) u99 99),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1992 7),(R Z5462 u91 91),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2946 57),Z6168,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),Z4437,Z7084,(R (R u71 Z333 71) u87 87)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5130 u20 20) u84 84),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u43 Z2247 43),(R Z5613 u106 106),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u126 Z3200 126),Z6432,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z609,Z4706,(R Z7248 u28 28),Z609⟩,⟨(R u1 Z1663 1),Z5234,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u80 Z2500 80),Z5742,(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3427,(R Z6618 u111 111),Z3427,Z3427⟩⟩,⟨⟨(R u80 (R Z810 u76 76) 80),(R (R Z4849 u76 76) u106 106),Z7557,(R u80 (R Z810 u76 76) 80)⟩,⟨Z1860,(R (R Z5363 u90 90) u106 106),Z1860,Z1860⟩,⟨Z2700,Z5986,Z2700,Z2700⟩,⟨(R Z3998 u76 76),(R Z6772 u99 99),(R Z3998 u76 76),(R Z3998 u76 76)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4274 u90 90) u106 106),Z6970,(R Z162 u20 20)⟩,⟨Z1128,(R (R Z5069 u20 20) u84 84),(R (R Z7779 u99 99) u111 111),Z1128⟩,⟨Z2052,(R Z5492 u91 91),Z2052,Z2052⟩,⟨(R u121 Z2962 121),(R Z6224 u111 111),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4505,(R Z7129 u28 28),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1497,(R (R (R Z5152 u20 20) u84 84) u106 106),Z1497,Z1497⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),Z5648,(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,⟨(R (R (R Z3232 u61 61) u64 64) u191 191),Z6472,(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R (R Z3232 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z647,(R (R (R Z4754 u20 20) u76 76) u84 84),(R Z7273 u99 99),Z647⟩,⟨Z1726,(R Z5270 u106 106),Z1726,Z1726⟩,⟨(R u121 Z2551 121),(R Z5775 u106 106),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3521,Z6654,Z3521,Z3521⟩⟩,⟨⟨Z864,(R Z4884 u76 76),(R Z7633 u28 28),Z864⟩,⟨Z1899,(R Z5392 u90 90),Z1899,Z1899⟩,⟨Z2748,(R Z6018 u111 111),Z2748,Z2748⟩,⟨(R Z4059 u90 90),Z6835,(R Z4059 u90 90),(R Z4059 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4139 u20 20) u84 84),(R Z6868 u99 99),(R u65 Z22 65)⟩,⟨(R Z942 u20 20),(R Z4927 u106 106),(R Z7705 u99 99),(R Z942 u20 20)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z5423 u91 91),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R u56 Z2826 56),Z6080,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨Z267,(R (R Z4331 u91 91) u106 106),Z7003,Z267⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R (R Z5092 u20 20) u84 84) u91 91) u106 106),(R (R Z7830 u99 99) u111 111),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨(R u57 Z2100 57),Z5534,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3071,Z6360,Z3071,Z3071⟩⟩,⟨⟨Z450,(R Z4587 u106 106),(R Z7164 u111 111),Z450⟩,⟨Z1583,(R (R Z5185 u20 20) u84 84),Z1583,Z1583⟩,⟨(R u126 Z2382 126),Z5685,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3318,(R Z6524 u111 111),Z3318,Z3318⟩⟩,⟨⟨(R u80 Z692 80),(R (R Z4787 u76 76) u90 90),(R Z7354 u28 28),(R u80 Z692 80)⟩,⟨(R u43 Z1779 43),(R (R Z5313 u90 90) u91 91),(R u43 Z1779 43),(R u43 Z1779 43)⟩,⟨Z2623,Z5834,Z2623,Z2623⟩,⟨Z3670,Z6712,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4176 u20 20) u84 84),Z6903,(R u1 Z38 1)⟩,⟨(R Z1072 u87 87),Z4977,(R Z7740 u28 28),(R Z1072 u87 87)⟩,⟨Z1969,(R Z5447 u91 91),Z1969,Z1969⟩,⟨(R u56 Z2884 56),(R Z6130 u28 28),(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u7 Z305 7),Z4400,Z7033,(R u7 Z305 7)⟩,⟨Z1352,(R (R Z5115 u20 20) u84 84),Z1352,Z1352⟩,⟨(R u43 Z2198 43),Z5597,(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨Z3119,Z6402,Z3119,Z3119⟩⟩,⟨⟨Z514,Z4659,(R Z7217 u28 28),Z514⟩,⟨(R u80 Z1640 80),(R Z5209 u91 91),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2415,(R Z5715 u106 106),Z2415,Z2415⟩,⟨Z3375,(R Z6574 u99 99),Z3375,Z3375⟩⟩,⟨⟨(R u80 Z787 80),(R Z4813 u76 76),(R Z7502 u28 28),(R u80 Z787 80)⟩,⟨Z1832,(R Z5347 u90 90),Z1832,Z1832⟩,⟨(R u56 Z2667 56),Z5871,(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨(R Z3976 u76 76),Z6743,(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4216 u106 106),Z6927,(R u65 Z71 65)⟩,⟨Z1110,Z5052,(R Z7759 u28 28),Z1110⟩,⟨(R u7 Z1997 7),(R (R Z5468 u91 91) u106 106),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2950 121),Z6188,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4447,Z7102,(R u7 Z338 7)⟩,⟨Z1461,(R (R Z5137 u20 20) u84 84),Z1461,Z1461⟩,⟨(R u43 Z2251 43),Z5626,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u126 Z3204 126),(R Z6440 u111 111),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z621,(R (R (R Z4733 u20 20) u76 76) u84 84),(R Z7253 u28 28),Z621⟩,⟨(R u65 Z1694 65),Z5247,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2512 57),Z5749,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3445,Z6628,Z3445,Z3445⟩⟩,⟨⟨(R u1 Z823 1),(R Z4858 u76 76),(R Z7592 u28 28),(R u1 Z823 1)⟩,⟨Z1864,(R Z5369 u90 90),Z1864,Z1864⟩,⟨(R (R Z2715 u84 84) u120 120),Z5994,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨(R (R Z4011 u76 76) u106 106),(R Z6799 u99 99),(R (R Z4011 u76 76) u106 106),(R (R Z4011 u76 76) u106 106)⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4284 u90 90),(R Z6979 u111 111),(R Z166 u20 20)⟩,⟨(R u7 Z1139 7),(R (R (R Z5074 u20 20) u84 84) u90 90),(R Z7798 u99 99),(R u7 Z1139 7)⟩,⟨Z2067,(R Z5497 u91 91),Z2067,Z2067⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6244,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4523,(R Z7133 u28 28),(R u1 Z392 1)⟩,⟨(R u126 Z1535 126),(R (R Z5165 u20 20) u84 84),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2294 u76 76) u106 106),Z5655,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3242,Z6486,Z3242,Z3242⟩⟩,⟨⟨Z652,(R (R (R (R Z4758 u20 20) u76 76) u84 84) u106 106),(R Z7277 u99 99),Z652⟩,⟨Z1734,Z5285,Z1734,Z1734⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z5782 u106 106),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,⟨Z3547,Z6666,Z3547,Z3547⟩⟩,⟨⟨Z882,(R Z4889 u76 76),(R Z7651 u28 28),Z882⟩,⟨Z1905,(R Z5398 u90 90),Z1905,Z1905⟩,⟨Z2758,Z6026,Z2758,Z2758⟩,⟨(R Z4084 u106 106),(R Z6842 u28 28),(R Z4084 u106 106),(R Z4084 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4147 u20 20) u84 84),Z6879,(R u65 Z26 65)⟩,⟨(R (R (R Z968 u84 84) u87 87) u91 91),(R Z4939 u90 90),(R (R Z7715 u99 99) u111 111),(R (R (R Z968 u84 84) u87 87) u91 91)⟩,⟨Z1952,(R Z5429 u91 91),Z1952,Z1952⟩,⟨Z2840,(R Z6092 u111 111),Z2840,Z2840⟩⟩,⟨⟨Z271,(R Z4343 u91 91),(R Z7017 u99 99),Z271⟩,⟨(R u57 Z1239 57),(R (R (R Z5097 u20 20) u84 84) u91 91),Z7844,(R u57 Z1239 57)⟩,⟨(R (R Z2131 u106 106) u107 107),Z5559,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),Z6370,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z459,Z4631,(R Z7178 u28 28),Z459⟩,⟨(R (R Z1601 u87 87) u91 91),(R (R Z5192 u20 20) u84 84),(R (R Z1601 u87 87) u91 91),(R (R Z1601 u87 87) u91 91)⟩,⟨(R u126 Z2394 126),Z5691,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3323,(R Z6536 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4797 u76 76) u90 90),Z7365,(R u7 Z716 7)⟩,⟨Z1820,(R (R Z5319 u90 90) u91 91),Z1820,Z1820⟩,⟨Z2632,Z5842,Z2632,Z2632⟩,⟨Z3756,Z6720,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4186 u20 20) u84 84),Z6908,(R u1 Z42 1)⟩,⟨Z1076,Z4998,(R Z7744 u28 28),Z1076⟩,⟨Z1974,(R Z5452 u91 91),Z1974,Z1974⟩,⟨(R (R (R u56 (R Z2899 u54 54) 56) u64 64) u184 184),(R Z6142 u99 99),(R (R (R u56 (R Z2899 u54 54) 56) u64 64) u184 184),(R (R (R u56 (R Z2899 u54 54) 56) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z319 71),Z4415,(R Z7046 u99 99),(R u71 Z319 71)⟩,⟨Z1360,(R (R Z5120 u20 20) u84 84),Z1360,Z1360⟩,⟨(R u43 Z2208 43),Z5602,(R u43 Z2208 43),(R u43 Z2208 43)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z6412 u28 28),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),Z4670,Z7227,(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R u80 Z1644 80),(R Z5214 u91 91),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),Z5727,(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,⟨Z3384,(R Z6592 u111 111),Z3384,Z3384⟩⟩,⟨⟨(R u80 Z799 80),(R Z4837 u76 76),Z7520,(R u80 Z799 80)⟩,⟨Z1836,(R Z5352 u90 90),Z1836,Z1836⟩,⟨(R u56 Z2672 56),Z5960,(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨(R (R (R Z3980 u20 20) u76 76) u84 84),(R Z6754 u28 28),(R (R (R Z3980 u20 20) u76 76) u84 84),(R (R (R Z3980 u20 20) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4231,(R Z6949 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1118,(R (R Z5059 u20 20) u84 84),(R (R Z7763 u28 28) u111 111),Z1118⟩,⟨(R (R Z2024 u99 99) u111 111),(R Z5481 u91 91),(R (R Z2024 u99 99) u111 111),(R (R Z2024 u99 99) u111 111)⟩,⟨(R u121 Z2954 121),Z6202,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4467,Z7114,(R u71 Z361 71)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R Z5142 u20 20) u84 84),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨Z2255,Z5633,Z2255,Z2255⟩,⟨(R u126 Z3208 126),Z6448,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z628,(R Z4739 u76 76),(R Z7258 u99 99),Z628⟩,⟨Z1712,Z5256,Z1712,Z1712⟩,⟨(R u57 Z2525 57),(R Z5764 u106 106),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3495,(R Z6636 u99 99),Z3495,Z3495⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4864 u76 76) u106 106),(R Z7596 u28 28),(R u65 Z843 65)⟩,⟨(R Z1869 u99 99),(R (R Z5375 u90 90) u106 106),(R Z1869 u99 99),(R Z1869 u99 99)⟩,⟨Z2731,(R Z6002 u99 99),Z2731,Z2731⟩,⟨(R Z4022 u76 76),Z6813,(R Z4022 u76 76),(R Z4022 u76 76)⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z4300 u90 90),Z6988,(R (R Z192 u76 76) u84 84)⟩,⟨(R u7 Z1146 7),(R (R (R (R Z5078 u20 20) u84 84) u90 90) u106 106),Z7808,(R u7 Z1146 7)⟩,⟨Z2078,(R Z5504 u91 91),Z2078,Z2078⟩,⟨(R u57 (R u43 Z3021 43) 57),Z6264,(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4539,Z7140,(R u65 Z415 65)⟩,⟨(R u126 Z1546 126),(R (R Z5170 u20 20) u84 84),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2313,Z5659,Z2313,Z2313⟩,⟨Z3259,Z6500,Z3259,Z3259⟩⟩,⟨⟨(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142),(R (R (R Z4763 u20 20) u76 76) u84 84),Z7288,(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142)⟩,⟨Z1744,Z5291,Z1744,Z1744⟩,⟨Z2589,Z5817,Z2589,Z2589⟩,⟨Z3613,Z6682,Z3613,Z3613⟩⟩,⟨⟨Z897,(R Z4900 u76 76),(R Z7688 u28 28),Z897⟩,⟨Z1919,(R Z5403 u90 90),Z1919,Z1919⟩,⟨Z2767,Z6046,Z2767,Z2767⟩,⟨Z4115,(R Z6846 u28 28),Z4115,Z4115⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32469 ok32469)
