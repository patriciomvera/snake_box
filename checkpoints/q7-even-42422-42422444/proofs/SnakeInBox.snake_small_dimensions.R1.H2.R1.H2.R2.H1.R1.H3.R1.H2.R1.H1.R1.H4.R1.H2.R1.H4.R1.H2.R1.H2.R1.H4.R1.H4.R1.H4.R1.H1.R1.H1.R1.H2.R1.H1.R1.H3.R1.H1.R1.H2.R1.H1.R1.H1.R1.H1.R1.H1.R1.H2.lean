import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s38020 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3342681) (lf 747678904554356756) (lf 155653)) (node (lf 11216124826914660876304) (lf 125351439925288) (lf 1071984267011932264) (lf 11216124826914660876304)) (node (lf 7449731143) (lf 131954281152576) (lf 7449731143) (lf 7449731143)) (node (lf 136905372803273) (lf 111058929401888) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 774698310208405636) (lf 126452897726504) (lf 828753601236353050) (lf 774698310208405636)) (node (lf 34638576115739) (lf 8412679162496524402732) (lf 34638576115739) (lf 34638576115739)) (node (lf 122610110882003) (lf 123158993305676) (lf 122610110882003) (lf 122610110882003)) (node (lf 1153054011731837160) (lf 1130531062570352702) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 12416376981) (lf 1008918476045942860) (lf 1071965570347876384) (lf 12416376981)) (node (lf 97926090784102505085681668) (lf 8855401025763917086774) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6510321749) (lf 126450951569498) (lf 6510321749) (lf 6510321749)) (node (lf 2105581) (lf 101164196823048) (lf 2105581) (lf 2105581))) (node (node (lf 1017911383730471075) (lf 963870381587218472) (lf 1071957877524906022) (lf 1017911383730471075)) (node (lf 4899512329) (lf 14362001466) (lf 4899512329) (lf 4899512329)) (node (lf 129757943210210) (lf 1130488178260787212) (lf 129757943210210) (lf 129757943210210)) (node (lf 3227943) (lf 8560181037701221892104) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1204363) (lf 3457381) (lf 8560145015501272629268) (lf 1204363)) (node (lf 3691405331) (lf 7379517379178834346028) (lf 8560262136579375169606) (lf 3691405331)) (node (lf 7584096329) (lf 8265105225299742343240) (lf 7584096329) (lf 7584096329)) (node (lf 109412288176133265261412394) (lf 1130496976098770982) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1187857) (lf 100064886734902) (lf 1071957876719599642) (lf 1187857)) (node (lf 174826644299830) (lf 11543593004) (lf 174826644299830) (lf 174826644299830)) (node (lf 1777753) (lf 8412679184486756958292) (lf 1777753) (lf 1777753)) (node (lf 2056419) (lf 1130534362850115672) (lf 2056419) (lf 2056419))) (node (node (lf 3959644179) (lf 117656804606038) (lf 909820588183601188) (lf 3959644179)) (node (lf 125907840311429) (lf 1035927976967716918) (lf 125907840311429) (lf 125907840311429)) (node (lf 1576312652513853518) (lf 131956428636256) (lf 1576312652513853518) (lf 1576312652513853518)) (node (lf 3260675) (lf 1071931485487136776) (lf 3260675) (lf 3260675))) (node (node (lf 126456052375686) (lf 963875879145439272) (lf 828759099868315690) (lf 126456052375686)) (node (lf 128107668906121) (lf 16107044922) (lf 128107668906121) (lf 128107668906121)) (node (lf 131407277777123) (lf 137998641692692) (lf 131407277777123) (lf 131407277777123)) (node (lf 3309873) (lf 828747003226963980) (lf 3309873) (lf 3309873)))) (node (node (node (lf 4630814725) (lf 3359091) (lf 6494001593950499291158) (lf 4630814725)) (node (lf 65425170161703) (lf 94565114003500) (lf 65425170161703) (lf 65425170161703)) (node (lf 14295916691) (lf 125357748158536) (lf 14295916691) (lf 14295916691)) (node (lf 15906676941) (lf 138001058709546) (lf 15906676941) (lf 15906676941))) (node (node (lf 1543675923) (lf 112159514787898) (lf 12348325920) (lf 1543675923)) (node (lf 141300197744817) (lf 9150449851752004452406) (lf 141300197744817) (lf 141300197744817)) (node (lf 14564384981) (lf 8855464092651374805076) (lf 14564384981) (lf 14564384981)) (node (lf 7986667575) (lf 6124985639985762959368) (lf 7986667575) (lf 7986667575))) (node (node (lf 4093911061) (lf 123154631311456) (lf 909831583300042788) (lf 4093911061)) (node (lf 56630687883331) (lf 1080969471201902650) (lf 56630687883331) (lf 56630687883331)) (node (lf 6510288929) (lf 1117024657037197418) (lf 6510288929) (lf 6510288929)) (node (lf 3326217) (lf 8191120055436793167880) (lf 3326217) (lf 3326217))) (node (node (lf 1342130966965354539) (lf 1008918473160097832) (lf 1044936280431722544) (lf 1342130966965354539)) (node (lf 12175328519692063694914) (lf 7896161332227578953792) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 9076870067985174806694) (lf 138001058545686) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3522881) (lf 7453232280287582666764) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1188989886728896521) (lf 3416479) (lf 7453340372176197894166) (lf 1188989886728896521)) (node (lf 9076653869361651826838) (lf 109962706092076) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 972894631594852500) (lf 9150539935839179931724) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 131957436235982) (lf 1130525564072607792) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1220741) (lf 1035933476740448320) (lf 108863999754272) (lf 1220741)) (node (lf 13624713411) (lf 8412634131997808754742) (lf 13624713411) (lf 13624713411)) (node (lf 16711885001) (lf 8855446079352376918102) (lf 16711885001) (lf 16711885001)) (node (lf 1153058410315055288) (lf 7453160220494521352200) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 4362346513) (lf 1106026) (lf 8560054953404329705510) (lf 4362346513)) (node (lf 8486430125394151096454) (lf 1035940071326974010) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15504007363) (lf 137997836353544) (lf 15504007363) (lf 15504007363)) (node (lf 3326231) (lf 999900281473581064) (lf 3326231) (lf 3326231))) (node (node (lf 130304007577741) (lf 117654858416168) (lf 972885284000301124) (lf 130304007577741)) (node (lf 130305886822541) (lf 1026926274868363328) (lf 130305886822541) (lf 130305886822541)) (node (lf 66527500738601) (lf 1130507970409906202) (lf 66527500738601) (lf 66527500738601)) (node (lf 3490125) (lf 8560172032700990390284) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 548883) (lf 3490139) (lf 909808493555613716) (lf 548883)) (node (lf 132504104607917) (lf 126450951569448) (lf 8560199081786545356862) (lf 132504104607917)) (node (lf 16040714443) (lf 918844281186779208) (lf 16040714443) (lf 16040714443)) (node (lf 1117024664621465800) (lf 138004682096672) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 918828891447050372) (lf 131950724382760) (lf 6494019610548032061466) (lf 918828891447050372)) (node (lf 94905178124558541550665754) (lf 94565114265644) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 122610110881943) (lf 9150611993433217990732) (lf 122610110881943) (lf 122610110881943)) (node (lf 1153054011597586608) (lf 1130525565414785092) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 14564139159) (lf 1080976070084001868) (lf 999917870841004064) (lf 14564139159)) (node (lf 117111478853827) (lf 1026920777310224438) (lf 117111478853827) (lf 117111478853827)) (node (lf 761941) (lf 16107044954) (lf 761941) (lf 761941)) (node (lf 17249018097) (lf 972852292208558088) (lf 17249018097) (lf 17249018097))) (node (node (lf 10773348921001831055364) (lf 1116992771199516712) (lf 8560145025396877279270) (lf 10773348921001831055364)) (node (lf 5973286921) (lf 131948912263226) (lf 5973286921) (lf 5973286921)) (node (lf 1892455) (lf 1130496974353940492) (lf 1892455) (lf 1892455)) (node (lf 3162411) (lf 8781559980984648679432) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1597587) (lf 3408231) (lf 8560181044298291658772) (lf 1597587)) (node (lf 12282388643) (lf 819749696221659180) (lf 8560289168072744091736) (lf 12282388643)) (node (lf 12396716463577138528272) (lf 117661166649416) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 7315742821) (lf 138001058676774) (lf 7315742821) (lf 7315742821))) (node (node (lf 139277) (lf 954863185889493046) (lf 8560172040397571784730) (lf 139277)) (node (lf 12886466718) (lf 864791188308705334) (lf 12886466718) (lf 12886466718)) (node (lf 53332287348809) (lf 9150548947436481200212) (lf 53332287348809) (lf 53332287348809)) (node (lf 1859763) (lf 5534653800828964536328) (lf 1859763) (lf 1859763))) (node (node (lf 86871821664394) (lf 1117010364392734806) (lf 891809487940616228) (lf 86871821664394)) (node (lf 8412634141899923931268) (lf 12214681654) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 123160269340878) (lf 126459138850916) (lf 123160269340878) (lf 123160269340878)) (node (lf 3326211) (lf 7010510420318724866056) (lf 3326211) (lf 3326211))) (node (node (lf 57727112241189) (lf 1116998268757737512) (lf 909828291207708714) (lf 57727112241189)) (node (lf 8560262138234951729288) (lf 8265042170506912530496) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 131407277777095) (lf 138001058529300) (lf 131407277777095) (lf 131407277777095)) (node (lf 3359035) (lf 7969687071156861091852) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10000375941) (lf 3252619) (lf 6494019608349008805910) (lf 10000375941)) (node (lf 11437512784544503578646) (lf 7379562415175108132908) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 51133264076869) (lf 1080973869248757832) (lf 51133264076869) (lf 51133264076869)) (node (lf 1957999) (lf 1130514568553513002) (lf 1957999) (lf 1957999))) (node (node (lf 10134659219) (lf 123154631229498) (lf 101166210138144) (lf 10134659219)) (node (lf 140750441922744) (lf 7896107283534492270646) (lf 140750441922744) (lf 140750441922744)) (node (lf 136903762043081) (lf 8855473099850629562452) (lf 136903762043081) (lf 136903762043081)) (node (lf 16577781975) (lf 7305577260705321746440) (lf 16577781975) (lf 16577781975))) (node (node (lf 4093812749) (lf 1035953267949748324) (lf 909835981346619428) (lf 4093812749)) (node (lf 12027736550504451858498) (lf 954873077803057210) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 123709958095064) (lf 137999045009434) (lf 123709958095064) (lf 123709958095064)) (node (lf 3293453) (lf 7231916385199915925512) (lf 3293453) (lf 3293453))) (node (node (lf 11476942986) (lf 13690830888) (lf 7453376415266868084784) (lf 11476942986)) (node (lf 113263389532298) (lf 8486457142587358347328) (lf 113263389532298) (lf 113263389532298)) (node (lf 57731273498697) (lf 1130514567211335702) (lf 57731273498697) (lf 57731273498697)) (node (lf 3162439) (lf 8560054939110678544396) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1155211) (lf 3539325) (lf 8781541974282720559126) (lf 1155211)) (node (lf 16711622839) (lf 8412634126500250615852) (lf 16711622839) (lf 16711622839)) (node (lf 48934106587159) (lf 8412679180088710447180) (lf 48934106587159) (lf 48934106587159)) (node (lf 7584211049) (lf 104465953677374) (lf 7584211049) (lf 7584211049))) (node (node (lf 1237015) (lf 1116998270033264704) (lf 127555697704992) (lf 1237015)) (node (lf 14161600707) (lf 7896161326730020814902) (lf 14161600707) (lf 14161600707)) (node (lf 52232909905947) (lf 125358687682646) (lf 52232909905947) (lf 52232909905947)) (node (lf 1007723) (lf 693629111553441800) (lf 1007723) (lf 1007723))) (node (node (lf 2617548835) (lf 16107266160) (lf 7305703377987562766374) (lf 2617548835)) (node (lf 1646665) (lf 963886874261880890) (lf 1646665) (lf 1646665)) (node (lf 57731139264581) (lf 1130500272620437512) (lf 57731139264581) (lf 57731139264581)) (node (lf 3490077) (lf 7305766411889671651336) (lf 3490077) (lf 3490077))) (node (node (lf 129753983303820) (lf 123151745499176) (lf 972886383511928902) (lf 129753983303820)) (node (lf 1062970472097464460) (lf 8486511185782886891584) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 62129453998121) (lf 1130522264061280282) (lf 62129453998121) (lf 62129453998121)) (node (lf 3260753) (lf 8191327223218675843084) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 1138821) (lf 3342687) (lf 7305658332095684329492) (lf 1138821)) (node (lf 131954281685164) (lf 131948912394280) (lf 8560181070686570725444) (lf 131954281685164)) (node (lf 1071978770998051014) (lf 112163608428616) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 59930565173291) (lf 16845832228) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 1302673) (lf 1138728) (lf 7305703371390492999706) (lf 1302673)) (node (lf 499771) (lf 9150593961442522431532) (lf 499771) (lf 499771)) (node (lf 135804653068487) (lf 9150621000632472748108) (lf 135804653068487) (lf 135804653068487)) (node (lf 974931) (lf 1130525565549002822) (lf 974931) (lf 974931))) (node (node (lf 14564139145) (lf 116557561413716) (lf 855775192826560548) (lf 14564139145)) (node (lf 125908377182403) (lf 12214550582) (lf 125908377182403) (lf 125908377182403)) (node (lf 14832804045) (lf 8855464099248444571744) (lf 14832804045) (lf 14832804045)) (node (lf 17248952513) (lf 747672307484622856) (lf 17248952513) (lf 17248952513))) (node (node (lf 1324087979945549858) (lf 117653516009512) (lf 7969885243834116915238) (lf 1324087979945549858)) (node (lf 128106595147973) (lf 15033172026) (lf 128106595147973) (lf 128106595147973)) (node (lf 57731273252903) (lf 1130512367516958732) (lf 57731273252903) (lf 57731273252903)) (node (lf 3309867) (lf 8781650052977196253192) (lf 3309867) (lf 3309867)))) (node (node (node (lf 872488965) (lf 3391851) (lf 7453178242589612261398) (lf 872488965)) (node (lf 12349489300) (lf 9150404810258172526636) (lf 12349489300) (lf 12349489300)) (node (lf 1728595) (lf 1117002666804461640) (lf 1728595) (lf 1728595)) (node (lf 7584194637) (lf 909818392046288934) (lf 7584194637) (lf 7584194637))) (node (node (lf 3288604689) (lf 1008906381418037302) (lf 8781541976481743814682) (lf 3288604689)) (node (lf 35738356260913) (lf 100061598400566) (lf 35738356260913) (lf 35738356260913)) (node (lf 66526963769429) (lf 14227816532) (lf 66526963769429) (lf 66526963769429)) (node (lf 958565) (lf 828739306377019400) (lf 958565) (lf 958565))) (node (node (lf 2214813717) (lf 125353654517850) (lf 1071953475719790628) (lf 2214813717)) (node (lf 1630279) (lf 918839882200645690) (lf 1630279) (lf 1630279)) (node (lf 1008928926440472734) (lf 9150666049822886068324) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3514795) (lf 7969741112153366380552) (lf 3514795) (lf 3514795))) (node (node (lf 26940786647049) (lf 109957203165224) (lf 7453340383171314171946) (lf 26940786647049)) (node (lf 58829174317131) (lf 109964048269376) (lf 58829174317131) (lf 58829174317131)) (node (lf 131407143526599) (lf 1130525562193559572) (lf 131407143526599) (lf 131407143526599)) (node (lf 3522875) (lf 855760899175350284) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1237127) (lf 3449251) (lf 7305703369191469744150) (lf 1237127)) (node (lf 101717107859607) (lf 8265006130714777223212) (lf 101717107859607) (lf 101717107859607)) (node (lf 102762974726246480931749908) (lf 131954818023496) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 61030076833871) (lf 1130534359763107882) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 12013756563) (lf 136348770959418) (lf 101166478606368) (lf 12013756563)) (node (lf 4765294659) (lf 900819988146356278) (lf 4765294659) (lf 4765294659)) (node (lf 136904298930389) (lf 131955623329876) (lf 136904298930389) (lf 136904298930389)) (node (lf 13872496543863466164312) (lf 675614713043927048) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10478164998020239884300) (lf 15301959780) (lf 1071965570347876388) (lf 10478164998020239884300)) (node (lf 127007083520195) (lf 109958276907066) (lf 127007083520195) (lf 127007083520195)) (node (lf 140752589652184) (lf 138001997799494) (lf 140752589652184) (lf 140752589652184)) (node (lf 3260687) (lf 8191147077034557440008) (lf 3260687) (lf 3260687))) (node (node (lf 26941055131661) (lf 1035944469373550632) (lf 891817192172601406) (lf 26941055131661)) (node (lf 5167996997) (lf 116561118134336) (lf 5167996997) (lf 5167996997)) (node (lf 62129454243881) (lf 1130534358420930582) (lf 62129454243881) (lf 62129454243881)) (node (lf 3293511) (lf 882806691430170636) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1155085) (lf 9328607272) (lf 855768595756744730) (lf 1155085)) (node (lf 1581241) (lf 112161729380396) (lf 1581241) (lf 1581241)) (node (lf 52232641470535) (lf 112157300310092) (lf 52232641470535) (lf 52232641470535)) (node (lf 7584161841) (lf 138003206307928) (lf 7584161841) (lf 7584161841))) (node (node (lf 152837888065559) (lf 109960491647048) (lf 972881979022753824) (lf 152837888065559)) (node (lf 8338874188302428700867) (lf 8486457137089800208438) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 104576584825608357357961242) (lf 14362165334) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1007709) (lf 7010456377123196321800) (lf 1007709) (lf 1007709))) (node (node (lf 6644097059) (lf 864785690750451752) (lf 8560081975002093977638) (lf 6644097059)) (node (lf 40136939708425) (lf 1035944469373550650) (lf 40136939708425) (lf 40136939708425)) (node (lf 107598678076773038304280644) (lf 909801899371872264) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3244321) (lf 7305793433487435923464) (lf 3244321) (lf 3244321))) (node (node (lf 26941055115281) (lf 737320) (lf 972888582535184458) (lf 26941055115281)) (node (lf 647243) (lf 1026926275271098432) (lf 647243) (lf 647243)) (node (lf 136904835916005) (lf 16844619808) (lf 136904835916005) (lf 136904835916005)) (node (lf 3424597) (lf 7969669061156398088212) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1138823) (lf 3514795) (lf 891813891221798932) (lf 1138823)) (node (lf 1080969475564863632) (lf 16107044904) (lf 8781695121958818873412) (lf 1080969475564863632)) (node (lf 7584096335) (lf 8412670170690432434248) (lf 7584096335) (lf 7584096335)) (node (lf 61030076604459) (lf 138002265882660) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1302663) (lf 94567328989228) (lf 891813891624452122) (lf 1302663)) (node (lf 1564735) (lf 125355869110316) (lf 1564735) (lf 1564735)) (node (lf 9076798002144061571222) (lf 9150666036628746534988) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056439) (lf 1130525565817438282) (lf 2056439) (lf 2056439))) (node (node (lf 972878684649324680) (lf 1080980468130512980) (lf 1044926379994693668) (lf 972878684649324680)) (node (lf 117111478853765) (lf 9150593966940080570422) (lf 117111478853765) (lf 117111478853765)) (node (lf 53332690001999) (lf 9150621011627589025888) (lf 53332690001999) (lf 53332690001999)) (node (lf 3195139) (lf 909801896485879816) (lf 3195139) (lf 3195139))) (node (node (lf 127005875298467) (lf 136347495383080) (lf 8191264187117543702566) (lf 127005875298467)) (node (lf 128106595147913) (lf 1080990361923141690) (lf 128106595147913) (lf 128106595147913)) (node (lf 65428391780391) (lf 1130534357749841932) (lf 65428391780391) (lf 65428391780391)) (node (lf 3178801) (lf 7453151215494289850380) (lf 3178801) (lf 3178801)))) (node (node (node (lf 2483134469) (lf 3342703) (lf 891795194289324054) (lf 2483134469)) (node (lf 34638307680295) (lf 954857684640153644) (lf 34638307680295) (lf 34638307680295)) (node (lf 5839151123) (lf 8486529204579442917448) (lf 5839151123) (lf 5839151123)) (node (lf 7315497005) (lf 1130525563401519142) (lf 7315497005) (lf 7315497005))) (node (node (lf 11879456909) (lf 1080963975456096310) (lf 8191327230915257237530) (lf 11879456909)) (node (lf 1441187619047702576) (lf 12214288438) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 12691900407449987498056) (lf 8855446078252865290324) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 8121147479) (lf 7453115184498247565320) (lf 8121147479) (lf 8121147479))) (node (node (lf 1812111373) (lf 136348770959450) (lf 122058139484196) (lf 1812111373)) (node (lf 47834058006599) (lf 1008911876090232890) (lf 47834058006599) (lf 47834058006599)) (node (lf 6510338137) (lf 15435907174) (lf 6510338137) (lf 6510338137)) (node (lf 3211529) (lf 6494019600652427411464) (lf 3211529) (lf 3211529))) (node (node (lf 1400875) (lf 1080973869248479272) (lf 855785096081817648) (lf 1400875)) (node (lf 58829979607107) (lf 918839884214009920) (lf 58829979607107) (lf 58829979607107)) (node (lf 9076870068535266394278) (lf 137998775910422) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3350935) (lf 909804095509135372) (lf 3350935) (lf 3350935)))) (node (node (node (lf 40134926016521) (lf 3187075) (lf 891813891356016662) (lf 40134926016521)) (node (lf 7010591510958326464662) (lf 9150449846254446313516) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311307415701) (lf 8412670172889455689804) (lf 119311307415701) (lf 119311307415701)) (node (lf 1648378493627318350) (lf 1130512369932877872) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 5704425477) (lf 954868683447631936) (lf 909823886718533664) (lf 5704425477)) (node (lf 5033746499) (lf 7822338321638029361206) (lf 5033746499) (lf 5033746499)) (node (lf 16711885013) (lf 14362034262) (lf 16711885013) (lf 16711885013)) (node (lf 136905775456473) (lf 828744803935240200) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12819095703) (lf 1117019160754192486) (lf 1071984262045827108) (lf 12819095703)) (node (lf 118211393151171) (lf 954875276826345530) (lf 118211393151171) (lf 118211393151171)) (node (lf 6913024035) (lf 1130480481410842632) (lf 6913024035) (lf 6913024035)) (node (lf 3211543) (lf 882806691161735176) (lf 3211543) (lf 3211543))) (node (node (lf 26941055082509) (lf 14227767336) (lf 1044939579503476798) (lf 26941055082509)) (node (lf 5167947789) (lf 8486466149786613104704) (lf 5167947789) (lf 5167947789)) (node (lf 66528037642341) (lf 765696606900404250) (lf 66528037642341) (lf 66528037642341)) (node (lf 3195211) (lf 1044936278015803404) (lf 3195211) (lf 3195211)))) (node (node (node (lf 5167751181) (lf 117656804573224) (lf 1071941381091754010) (lf 5167751181)) (node (lf 34638710399019) (lf 954857686116761644) (lf 34638710399019) (lf 34638710399019)) (node (lf 65426780905495) (lf 8412724216084984234060) (lf 65426780905495) (lf 65426780905495)) (node (lf 132507192074417) (lf 1130512370872401982) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14429905047) (lf 1117002668079775816) (lf 909835981346619424) (lf 14429905047)) (node (lf 55530505183301) (lf 116560447045686) (lf 55530505183301) (lf 55530505183301)) (node (lf 6510321755) (lf 123152416637018) (lf 6510321755) (lf 6510321755)) (node (lf 14020074998952721350716) (lf 8191047997842755108872) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 12013854883) (lf 1080958476085461032) (lf 909828290939273254) (lf 12013854883)) (node (lf 48933166964745) (lf 117653784674362) (lf 48933166964745) (lf 48933166964745)) (node (lf 107598678076773038304034852) (lf 1130531058946473992) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3195173) (lf 8560172030501967134728) (lf 3195173) (lf 3195173))) (node (node (lf 35737416572945) (lf 1080987063388209192) (lf 1044953873154637912) (lf 35737416572945)) (node (lf 5302214727) (lf 8855473088855513284672) (lf 5302214727) (lf 5302214727)) (node (lf 136904835915977) (lf 16845832224) (lf 136904835915977) (lf 136904835915977)) (node (lf 3408215) (lf 7010456383720266088468) (lf 3408215) (lf 3408215)))))) (node (node (node (node (node (lf 286725) (lf 3359067) (lf 101165002129428) (lf 286725)) (node (lf 11216124835161333661712) (lf 1080989262411497512) (lf 7453376422963449479230) (lf 11216124835161333661712)) (node (lf 7449862223) (lf 136352327729216) (lf 7449862223) (lf 7449862223)) (node (lf 1117024664621465828) (lf 138002265882656) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 918813498284261508) (lf 126453166161960) (lf 7305658335394219212826) (lf 918813498284261508)) (node (lf 34638576050203) (lf 963864885371519020) (lf 34638576050203) (lf 34638576050203)) (node (lf 119311441748167) (lf 8486529206778466173004) (lf 119311441748167) (lf 119311441748167)) (node (lf 1085498367919587504) (lf 1130534361105285182) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 14563860629) (lf 1035940073541779532) (lf 972888576092618784) (lf 14563860629)) (node (lf 97926681079912863791333380) (lf 9150548930943806783542) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6510321741) (lf 15435874394) (lf 6510321741) (lf 6510321741)) (node (lf 2105565) (lf 882780298318970888) (lf 2105565) (lf 2105565))) (node (node (lf 55528357437477) (lf 1026920777309929512) (lf 7305766428382346068006) (lf 55528357437477)) (node (lf 48933166948361) (lf 123151745499194) (lf 48933166948361) (lf 48933166948361)) (node (lf 127558718603460) (lf 137998104789004) (lf 127558718603460) (lf 127558718603460)) (node (lf 3260711) (lf 8781541966586139164680) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1335435) (lf 3506533) (lf 7305793440084505690132) (lf 1335435)) (node (lf 1499315) (lf 7527091331768779194412) (lf 8781623065464292442182) (lf 1499315)) (node (lf 6510157841) (lf 8412679177889687191624) (lf 6510157841) (lf 6510157841)) (node (lf 109412288167125515646877738) (lf 1130500274633703462) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 1140957193) (lf 864791193341919286) (lf 7453340374375221149722) (lf 1140957193)) (node (lf 174826577150006) (lf 9150666019036560490540) (lf 174826577150006) (lf 174826577150006)) (node (lf 53332287348821) (lf 8486466160781729382484) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056403) (lf 1130531064717836382) (lf 2056403) (lf 2056403))) (node (node (lf 6107127827) (lf 1008923973335646294) (lf 1044928579017981988) (lf 6107127827)) (node (lf 125908377182341) (lf 8855473083357955145782) (lf 125908377182341) (lf 125908377182341)) (node (lf 1576312102422495310) (lf 136354475212896) (lf 1576312102422495310) (lf 1576312102422495310)) (node (lf 3285391) (lf 6272640657369000624136) (lf 3285391) (lf 3285391))) (node (node (lf 1035927981061849222) (lf 1008911876090232872) (lf 7010555475006696325162) (lf 1035927981061849222)) (node (lf 1044953874296258756) (lf 16643981370) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 128108608643271) (lf 1130494775867523092) (lf 128108608643271) (lf 128108608643271)) (node (lf 3359031) (lf 7010456379322219577356) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9463472261) (lf 3391859) (lf 828753600967917590) (lf 9463472261)) (node (lf 65425170161687) (lf 1080958476085575724) (lf 65425170161687) (lf 65425170161687)) (node (lf 14430134467) (lf 1035937872572366920) (lf 14430134467) (lf 14430134467)) (node (lf 15906676909) (lf 1130507971483648042) (lf 15906676909) (lf 15906676909))) (node (node (lf 1812111379) (lf 116557561364538) (lf 108856349065248) (lf 1812111379)) (node (lf 141300197695665) (lf 105565330604086) (lf 141300197695665) (lf 141300197695665)) (node (lf 123709622509769) (lf 9150611997831264501844) (lf 123709622509769) (lf 123709622509769)) (node (lf 16712130791) (lf 828743704423596040) (lf 16712130791) (lf 16712130791))) (node (node (lf 6241394709) (lf 1117015862219309152) (lf 972881979022753828) (lf 6241394709)) (node (lf 56630687948871) (lf 1116998268757737530) (lf 56630687948871) (lf 56630687948871)) (node (lf 12986944728738600517664) (lf 16107044970) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3178765) (lf 8560054936911655288840) (lf 3178765) (lf 3178765))) (node (node (lf 1342130966965346338) (lf 1026932871938015272) (lf 7453340386469849055280) (lf 1342130966965346338)) (node (lf 113263389532354) (lf 954868680159297600) (lf 113263389532354) (lf 113263389532354)) (node (lf 1908841) (lf 1130507970141470742) (lf 1908841) (lf 1908841)) (node (lf 3547567) (lf 6494019602851450667020) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9731907717) (lf 3441021) (lf 7305793441184017317910) (lf 9731907717)) (node (lf 9076653868811560468630) (lf 7822338316140471222316) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 990909030104334484) (lf 116561923440716) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16040902862) (lf 1130531061630828592) (lf 16040902862) (lf 16040902862))) (node (node (lf 14295408773) (lf 105562445267008) (lf 111063023042592) (lf 14295408773)) (node (lf 14161584323) (lf 8486421108292781178934) (lf 14161584323) (lf 14161584323)) (node (lf 9150593986187843240136) (lf 9150593984532266614870) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 1121531562716496056) (lf 7969669054559328321544) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 6510092321) (lf 1138794) (lf 8781415882289246978086) (lf 6510092321)) (node (lf 8486466154191170060422) (lf 112157300195386) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15504007331) (lf 137997836386312) (lf 15504007331) (lf 15504007331)) (node (lf 3195163) (lf 1044936277747367944) (lf 3195163) (lf 3195163))) (node (node (lf 96768634470540) (lf 1080981565829988392) (lf 999906881764573252) (lf 96768634470540)) (node (lf 1062970472097464516) (lf 105560230543424) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 57731139051561) (lf 1130511268944838682) (lf 57731139051561) (lf 57731139051561)) (node (lf 3178833) (lf 7453376395475658784780) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 548899) (lf 3539291) (lf 891794094777729044) (lf 548899)) (node (lf 132503030833297) (lf 1080990361923141672) (lf 8191327250706466537534) (lf 132503030833297)) (node (lf 14966972615) (lf 8265060189303468556360) (lf 14966972615) (lf 14966972615)) (node (lf 1117024664621449416) (lf 137999849668644) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 18120032272) (lf 136348502523944) (lf 828755800259641370) (lf 18120032272)) (node (lf 94905178115550791936065562) (lf 11543461932) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 135804250415303) (lf 125358016593996) (lf 135804250415303) (lf 135804250415303)) (node (lf 974965) (lf 1130534361507938372) (lf 974965) (lf 974965))) (node (node (lf 12416360585) (lf 1117004866834595916) (lf 765703198936973348) (lf 12416360585)) (node (lf 125907571876035) (lf 1035927976699183158) (lf 125907571876035) (lf 125907571876035)) (node (lf 761933) (lf 16643981402) (lf 761933) (lf 761933)) (node (lf 17249018081) (lf 999873890375434248) (lf 17249018081) (lf 17249018081))) (node (node (lf 1368103) (lf 12214255656) (lf 8781505954281794551846) (lf 1368103)) (node (lf 7047028745) (lf 737338) (lf 7047028745) (lf 7047028745)) (node (lf 57731273482311) (lf 1130500272888872972) (lf 57731273482311) (lf 57731273482311)) (node (lf 3195179) (lf 8191327221019652587528) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1597603) (lf 3457383) (lf 8191264177221939052564) (lf 1597603)) (node (lf 12282388627) (lf 8264961094718503436332) (lf 12282388627) (lf 12282388627)) (node (lf 12396716473472877428752) (lf 1026930672914874440) (lf 12396716473472877428752) (lf 12396716473472877428752)) (node (lf 7315742797) (lf 1130507971215212582) (lf 7315742797) (lf 7315742797))) (node (node (lf 2214731785) (lf 963870384875814966) (lf 7453376403172240179226) (lf 2214731785)) (node (lf 105565935550622) (lf 900819985864540214) (lf 105565935550622) (lf 105565935550622)) (node (lf 66526963769431) (lf 117661971955796) (lf 66526963769431) (lf 66526963769431)) (node (lf 1728691) (lf 5682227753418909384712) (lf 1728691) (lf 1728691))) (node (node (lf 10604470410) (lf 14362402902) (lf 909823886718533668) (lf 10604470410)) (node (lf 8412670170696942895236) (lf 131953610063926) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1008928926440472734) (lf 1080989262411546724) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3350935) (lf 7231871349203642138632) (lf 3350935) (lf 3350935))) (node (node (lf 26940786663433) (lf 12885426216) (lf 972878685991010346) (lf 26940786663433)) (node (lf 1044953874296258696) (lf 8412616123096857378880) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 131407277777063) (lf 1130507970007253012) (lf 131407277777063) (lf 131407277777063)) (node (lf 3391803) (lf 8781343810401557757964) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221601413) (lf 3375481) (lf 828755799991205910) (lf 13221601413)) (node (lf 105015777091763) (lf 7527136367765052981292) (lf 105015777091763) (lf 105015777091763)) (node (lf 102762974726248130400632900) (lf 1117002666804592712) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129856929895) (lf 1130522265135022122) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10403094675) (lf 125353654517818) (lf 891803990382395424) (lf 10403094675)) (node (lf 140750441922736) (lf 900819987072614454) (lf 140750441922736) (lf 140750441922736)) (node (lf 14564384969) (lf 126458065109076) (lf 14564384969) (lf 14564384969)) (node (lf 16577781943) (lf 7453151213295266594824) (lf 16577781943) (lf 16577781943))) (node (node (lf 10478164998020239933460) (lf 1080989264223535204) (lf 972886377069330468) (lf 10478164998020239933460)) (node (lf 12027736550504854519879) (lf 109957203165242) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 1153045214564942040) (lf 137999850315814) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3162383) (lf 7305703361494888349704) (lf 3162383) (lf 3162383))) (node (node (lf 1417261) (lf 963886874261880872) (lf 7969885249331675054128) (lf 1417261)) (node (lf 112163810721930) (lf 954868681233039424) (lf 112163810721930) (lf 112163810721930)) (node (lf 57731273498665) (lf 1130522263792844822) (lf 57731273498665) (lf 57731273498665)) (node (lf 3211591) (lf 7453277316283856453644) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1269899) (lf 3383707) (lf 8560199059796312801302) (lf 1269899)) (node (lf 12953526455) (lf 918828889097732140) (lf 12953526455) (lf 12953526455)) (node (lf 52232775721031) (lf 8855401037858544992332) (lf 52232775721031) (lf 52232775721031)) (node (lf 62129856913457) (lf 138001461477438) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 47832446984211) (lf 12886007872) (lf 130854232637472) (lf 47832446984211)) (node (lf 15235342531) (lf 954863182601158710) (lf 15235342531) (lf 15235342531)) (node (lf 52232909840411) (lf 8855473100950141190230) (lf 52232909840411) (lf 52232909840411)) (node (lf 1007707) (lf 6125012661583527231496) (lf 1007707) (lf 1007707))) (node (node (lf 2885984291) (lf 16644104312) (lf 7453277330577507614758) (lf 2885984291)) (node (lf 4899528773) (lf 116554273030202) (lf 4899528773) (lf 4899528773)) (node (lf 59930162520133) (lf 138001058430984) (lf 59930162520133) (lf 59930162520133)) (node (lf 3522845) (lf 7453340364479616499720) (lf 3522845) (lf 3522845))) (node (node (lf 129754184654988) (lf 7114276904) (lf 999907981276201030) (lf 129754184654988)) (node (lf 8707854107422429315212) (lf 8855446067257749012544) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 66527500509225) (lf 1130525562596212762) (lf 66527500509225) (lf 66527500509225)) (node (lf 3342673) (lf 8560262104693537964044) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1204357) (lf 3408225) (lf 7453232284685629177876) (lf 1204357)) (node (lf 131953275011216) (lf 136347495776296) (lf 8781541999571487998020) (lf 131953275011216)) (node (lf 5302231113) (lf 7896161336625625464904) (lf 5302231113) (lf 5302231113)) (node (lf 59930564976683) (lf 138001460477988) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 1695889) (lf 94567328596012) (lf 7453277323980437848090) (lf 1695889)) (node (lf 4362575917) (lf 123156845821996) (lf 4362575917) (lf 4362575917)) (node (lf 122609976533143) (lf 126457528238156) (lf 122609976533143) (lf 122609976533143)) (node (lf 1007715) (lf 1130531063107223622) (lf 1007715) (lf 1007715))) (node (node (lf 101165137297544) (lf 1008922873824018516) (lf 891803990382395428) (lf 101165137297544)) (node (lf 117111747322053) (lf 8412724203990356328502) (lf 117111747322053) (lf 117111747322053)) (node (lf 123160135106764) (lf 125359358771296) (lf 123160135106764) (lf 123160135106764)) (node (lf 17248821441) (lf 792708304429416456) (lf 17248821441) (lf 17248821441))) (node (node (lf 1324114368224616482) (lf 6040272936) (lf 8191246172719034187814) (lf 1324114368224616482)) (node (lf 110514274869385) (lf 125351439925306) (lf 110514274869385) (lf 110514274869385)) (node (lf 61029808365639) (lf 1130514566540247052) (lf 61029808365639) (lf 61029808365639)) (node (lf 3326251) (lf 8781695088973470040072) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1409359877) (lf 3457387) (lf 747680004065984534) (lf 1409359877)) (node (lf 1458324) (lf 100067101294636) (lf 1458324) (lf 1458324)) (node (lf 5839167571) (lf 13422510152) (lf 5839167571) (lf 5839167571)) (node (lf 7584194605) (lf 909818392448942118) (lf 7584194605) (lf 7584194605))) (node (node (lf 270353) (lf 1026920779927552054) (lf 7969903251635556663322) (lf 270353)) (node (lf 35738356260897) (lf 1035927976698921014) (lf 35738356260897) (lf 35738356260897)) (node (lf 66526426865737) (lf 8412724220483030745172) (lf 66526426865737) (lf 66526426865737)) (node (lf 958549) (lf 7010393326728413020168) (lf 958549) (lf 958549))) (node (node (lf 2214813709) (lf 126453166162010) (lf 104465953177636) (lf 2214813709)) (node (lf 43435608825923) (lf 954868679756480570) (lf 43435608825923) (lf 43435608825923)) (node (lf 122609909481630) (lf 131956697071716) (lf 122609909481630) (lf 122609909481630)) (node (lf 3547567) (lf 8191102041038283653128) (lf 3547567) (lf 3547567))) (node (node (lf 57727649128485) (lf 1008916274136809512) (lf 8560172049193664806954) (lf 57727649128485)) (node (lf 50032947060803) (lf 7822338327135587500096) (lf 50032947060803) (lf 50032947060803)) (node (lf 135805726941383) (lf 1130534358286712852) (lf 135805726941383) (lf 135805726941383)) (node (lf 3211583) (lf 891789696731185164) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1368199) (lf 3473785) (lf 7453277321781414592534) (lf 1368199)) (node (lf 105015642841255) (lf 8486367059599694495788) (lf 105015642841255) (lf 105015642841255)) (node (lf 102762974726248130400518164) (lf 136352864600136) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 13503521126143666995278) (lf 138001058758704) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 14161240211) (lf 1138746) (lf 909820588183601184) (lf 14161240211)) (node (lf 5033730115) (lf 8855337975369133785142) (lf 5033730115) (lf 5033730115)) (node (lf 15101272277) (lf 136353669906516) (lf 15101272277) (lf 15101272277)) (node (lf 1693419988264583272) (lf 675614713312362504) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10671579287) (lf 126453166194790) (lf 972888576092618788) (lf 10671579287)) (node (lf 118211393167559) (lf 1080973869248479290) (lf 118211393167559) (lf 118211393167559)) (node (lf 6913040483) (lf 138002266234954) (lf 6913040483) (lf 6913040483)) (node (lf 3293455) (lf 8560081958509419560968) (lf 3293455) (lf 3293455))) (node (node (lf 59926672416811) (lf 116555346772008) (lf 909831590682116158) (lf 59926672416811)) (node (lf 6241755211) (lf 963875879414054976) (lf 6241755211) (lf 6241755211)) (node (lf 66527500755017) (lf 137999044313114) (lf 66527500755017) (lf 66527500755017)) (node (lf 3342663) (lf 891813890684928012) (lf 3342663) (lf 3342663)))) (node (node (node (lf 24740152582149) (lf 105562444922920) (lf 891797393312579610) (lf 24740152582149)) (node (lf 16711688377) (lf 7896161321232462676012) (lf 16711688377) (lf 16711688377)) (node (lf 47834326425623) (lf 1080976068271882316) (lf 47834326425623) (lf 47834326425623)) (node (lf 13577312605488510992432) (lf 138003608961118) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1252047979033059346) (lf 1035937874786959432) (lf 999903577189629984) (lf 1252047979033059346)) (node (lf 1613893) (lf 954863183674900534) (lf 1613893) (lf 1613893)) (node (lf 104576584825608357357895706) (lf 131955757547606) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 893021) (lf 7231817306008113594376) (lf 893021) (lf 893021))) (node (node (lf 3422904355) (lf 954857684640038952) (lf 855785095410728998) (lf 3422904355)) (node (lf 5973286983) (lf 116555346772026) (lf 5973286983) (lf 5973286983)) (node (lf 107598678076773038304280612) (lf 909801899774525448) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3277089) (lf 7453367386077380771848) (lf 3277089) (lf 3277089))) (node (node (lf 62125695672361) (lf 1026943867054456872) (lf 999910180299456586) (lf 62125695672361)) (node (lf 647239) (lf 8855464081656258527296) (lf 647239) (lf 647239)) (node (lf 128108608659657) (lf 137999849668640) (lf 128108608659657) (lf 128108608659657)) (node (lf 3473749) (lf 8191029990041315360788) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1204359) (lf 3375461) (lf 909828289731313684) (lf 1204359)) (node (lf 1466419) (lf 16643981352) (lf 8191264204709729747014) (lf 1466419)) (node (lf 6510190665) (lf 954873079279550536) (lf 6510190665) (lf 6510190665)) (node (lf 58830516477995) (lf 138003608223780) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1695879) (lf 1080958477897957420) (lf 909828290133966874) (lf 1695879)) (node (lf 35738356244535) (lf 8855473077860397006892) (lf 35738356244535) (lf 35738356244535)) (node (lf 9076770979996205891734) (lf 131955086458956) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2023651) (lf 1130531063375659082) (lf 2023651) (lf 2023651))) (node (node (lf 118759605059720) (lf 1117009264881107028) (lf 1071947978161569828) (lf 118759605059720)) (node (lf 125907571875973) (lf 123157516910646) (lf 125907571875973) (lf 125907571875973)) (node (lf 52232909938767) (lf 126458870415456) (lf 52232909938767) (lf 52232909938767)) (node (lf 3219847) (lf 972852292208590856) (lf 3219847) (lf 3219847))) (node (node (lf 100066766635142) (lf 475176) (lf 8560199068592405823526) (lf 100066766635142)) (node (lf 128107668906181) (lf 15435874362) (lf 128107668906181) (lf 128107668906181)) (node (lf 61029808136231) (lf 1130485979774369812) (lf 61029808136231) (lf 61029808136231)) (node (lf 3211569) (lf 7453160222693544607756) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4630618117) (lf 3408241) (lf 909809593067241494) (lf 4630618117)) (node (lf 34638307680279) (lf 94564040261676) (lf 34638307680279) (lf 34638307680279)) (node (lf 6107586579) (lf 1026930673317609544) (lf 6107586579) (lf 6107586579)) (node (lf 16175177957) (lf 1130531060959739942) (lf 16175177957) (lf 16175177957))) (node (node (lf 11879456905) (lf 12214919222) (lf 8781623041275036631066) (lf 11879456905)) (node (lf 1441187619047702560) (lf 7379562420672666271798) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 123709622509781) (lf 9150593983432754987092) (lf 123709622509781) (lf 123709622509781)) (node (lf 8121147447) (lf 8190984947447971807240) (lf 8121147447) (lf 8121147447))) (node (node (lf 4093861901) (lf 1106010) (lf 127555697704996) (lf 4093861901)) (node (lf 56630151028807) (lf 1026926274868150330) (lf 56630151028807) (lf 56630151028807)) (node (lf 53332690018337) (lf 9150666050922397696102) (lf 53332690018337) (lf 53332690018337)) (node (lf 3227913) (lf 828755799051681800) (lf 3227913) (lf 3227913))) (node (node (lf 58827831877675) (lf 1117002666804314152) (lf 909828291610361904) (lf 58827831877675)) (node (lf 12175256455500821782594) (lf 8855355995265201438784) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 8781695141208057757862) (lf 1130494776001740822) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3375425) (lf 1044912086343516172) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1188972292932182020) (lf 3219847) (lf 909828289865531414) (lf 1188972292932182020)) (node (lf 9076653869361651925158) (lf 105564659515436) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510330671253) (lf 8486457149184428113996) (lf 121510330671253) (lf 121510330671253)) (node (lf 16108085478) (lf 1130514568956166192) (lf 16108085478) (lf 16108085478))) (node (node (lf 1220755) (lf 105562445135936) (lf 999895880608120864) (lf 1220755)) (node (lf 5570617411) (lf 7896125297933001785398) (lf 5570617411) (lf 5570617411)) (node (lf 136904298930377) (lf 8412724221582542372950) (lf 136904298930377) (lf 136904298930377)) (node (lf 136904835801273) (lf 7010438362724686807048) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14966579351) (lf 15436177510) (lf 828755801064947750) (lf 14966579351)) (node (lf 127008023044291) (lf 963882476215304250) (lf 127008023044291) (lf 127008023044291)) (node (lf 15504023779) (lf 1130484879457419272) (lf 15504023779) (lf 15504023779)) (node (lf 3227927) (lf 891813890416492552) (lf 3227927) (lf 3227927))) (node (node (lf 59926672416805) (lf 117653784674344) (lf 1071961177267748926) (lf 59926672416805)) (node (lf 100344827939107644646129676) (lf 8855401031261475225664) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 62129454227529) (lf 1130496975293464602) (lf 62129454227529) (lf 62129454227529)) (node (lf 3293515) (lf 7453340366678639755276) (lf 3293515) (lf 3293515)))) (node (node (node (lf 9887797121270329483268) (lf 9328869416) (lf 101165404815386) (lf 9887797121270329483268)) (node (lf 34638710399003) (lf 8855392013067104190508) (lf 34638710399003) (lf 34638710399003)) (node (lf 103367511432038939215151174) (lf 1008918473831350348) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 141303419363505) (lf 1130514569895690302) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 118209782145171) (lf 13422878792) (lf 972886377069330464) (lf 118209782145171)) (node (lf 55531042054213) (lf 963870381855916086) (lf 55531042054213) (lf 55531042054213)) (node (lf 6241869909) (lf 15033172058) (lf 6241869909) (lf 6241869909)) (node (lf 2105595) (lf 74769206870024) (lf 2105595) (lf 2105595))) (node (node (lf 15235080355) (lf 11543085096) (lf 972878685722574886) (lf 15235080355)) (node (lf 57729259986953) (lf 1008923970718318650) (lf 57729259986953) (lf 57729259986953)) (node (lf 128108474425541) (lf 1130534357481406472) (lf 128108474425541) (lf 128108474425541)) (node (lf 3227941) (lf 7453376393276635529224) (lf 3227941) (lf 3227941))) (node (node (lf 62126769446953) (lf 1117015860944044072) (lf 1071975470918910040) (lf 62126769446953)) (node (lf 6375989323) (lf 126456722931776) (lf 6375989323) (lf 6375989323)) (node (lf 136905372803301) (lf 138001460477984) (lf 136905372803301) (lf 136905372803301)) (node (lf 3490135) (lf 7453178241490100633620) (lf 3490135) (lf 3490135)))))) (node (node (node (node (node (lf 548869) (lf 3391835) (lf 855765297221861396) (lf 548869)) (node (lf 11216124835161333628944) (lf 1117018059967332392) (lf 7969885257028256448574) (lf 11216124835161333628944)) (node (lf 13893198023) (lf 7822338331533634011208) (lf 13893198023) (lf 13893198023)) (node (lf 1080992019110461640) (lf 138003608223776) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 7527046280383705464964) (lf 9329000488) (lf 7453232287984164061210) (lf 7527046280383705464964)) (node (lf 32439015923739) (lf 8855401020266358947884) (lf 32439015923739) (lf 32439015923739)) (node (lf 122610110881991) (lf 1026932872340865100) (lf 122610110881991) (lf 122610110881991)) (node (lf 1153054011731837104) (lf 1130512371275055172) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 12416376969) (lf 1035940073810214988) (lf 999910174259494944) (lf 12416376969)) (node (lf 97926681115941660810297348) (lf 117659958689846) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 794717) (lf 131948912394330) (lf 794717) (lf 794717)) (node (lf 1941725) (lf 891787497707929608) (lf 1941725) (lf 1941725))) (node (node (lf 10773096719422698307588) (lf 100062672109608) (lf 7453340380972290916390) (lf 10773096719422698307588)) (node (lf 57729259970569) (lf 125351037190202) (lf 57729259970569) (lf 57729259970569)) (node (lf 129757741859012) (lf 137998104821772) (lf 129757741859012) (lf 129757741859012)) (node (lf 3309863) (lf 8191264170624869285896) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597579) (lf 3539301) (lf 7969885233938512265236) (lf 1597579)) (node (lf 1466531) (lf 7822239236948668891180) (lf 8560289158177139441734) (lf 1466531)) (node (lf 7583899665) (lf 963880278534307912) (lf 7583899665) (lf 7583899665)) (node (lf 1941613) (lf 101166210785318) (lf 1941613) (lf 1941613))) (node (node (lf 2214731789) (lf 900819990360948790) (lf 8560145018799807512602) (lf 2214731789)) (node (lf 105565935550622) (lf 131952938975276) (lf 105565935550622) (lf 105565935550622)) (node (lf 48934106603593) (lf 963886875604074580) (lf 48934106603593) (lf 48934106603593)) (node (lf 2056371) (lf 1130534363252768862) (lf 2056371) (lf 2056371))) (node (node (lf 6107389979) (lf 1008923973604081750) (lf 1071950177184858148) (lf 6107389979)) (node (lf 8412670172896167502018) (lf 126456051843126) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 123710025162959) (lf 8855473108646722584676) (lf 123710025162959) (lf 123710025162959)) (node (lf 3293443) (lf 6494001586253917896712) (lf 3293443) (lf 3293443))) (node (node (lf 26940786663461) (lf 1035933474257109032) (lf 7453277332776530870314) (lf 26940786663461)) (node (lf 972888033719779464) (lf 7822320312737077985344) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 128108608643239) (lf 1130496974890811412) (lf 128108608643239) (lf 128108608643239)) (node (lf 3424567) (lf 7305604284502109274124) (lf 3424567) (lf 3424567)))) (node (node (node (lf 10000343173) (lf 3473779) (lf 7010510428015306260502) (lf 10000343173)) (node (lf 65424633159703) (lf 1116987273641410604) (lf 65424633159703) (lf 65424633159703)) (node (lf 14430134419) (lf 9150620998433449492552) (lf 14430134419) (lf 14430134419)) (node (lf 15906480301) (lf 1130511270018580522) (lf 15906480301) (lf 15906480301))) (node (node (lf 1812127763) (lf 117656804573242) (lf 111055640756256) (lf 1812127763)) (node (lf 106115624272048) (lf 7527172402059630149686) (lf 106115624272048) (lf 106115624272048)) (node (lf 136904298930391) (lf 125358553464916) (lf 136904298930391) (lf 136904298930391)) (node (lf 16712130775) (lf 7010429355525432049672) (lf 16712130775) (lf 16712130775))) (node (node (lf 4093911053) (lf 15033491552) (lf 891820483057057828) (lf 4093911053)) (node (lf 12027664488512367419458) (lf 12885426234) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 123710025212121) (lf 16643981418) (lf 123710025212121) (lf 123710025212121)) (node (lf 3195149) (lf 8781415865796572561416) (lf 3195149) (lf 3195149))) (node (node (lf 11544125578) (lf 1080976068271767592) (lf 7969849220534656024624) (lf 11544125578)) (node (lf 927853687049044106) (lf 8265096213702441074752) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 62129454243941) (lf 1130511268676403222) (lf 62129454243941) (lf 62129454243941)) (node (lf 3178821) (lf 828755799320117260) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13490004101) (lf 3473789) (lf 7453376400973216923670) (lf 13490004101)) (node (lf 12953526455) (lf 7896125292435443646508) (lf 12953526455) (lf 12953526455)) (node (lf 990910679573102740) (lf 963882476483821644) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 1974385) (lf 1130534360165761072) (lf 1974385) (lf 1974385))) (node (node (lf 1745045) (lf 1080969473014235200) (lf 118759604551712) (lf 1745045)) (node (lf 15235326147) (lf 8855355989767643299894) (lf 15235326147) (lf 15235326147)) (node (lf 52233044189211) (lf 123159664394326) (lf 52233044189211) (lf 52233044189211)) (node (lf 1153058409375531192) (lf 8191029983444245594120) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 1297089473536073744) (lf 1117024658312331376) (lf 828759099599880230) (lf 1297089473536073744)) (node (lf 8486466157489772093574) (lf 1080976068271767610) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1876069) (lf 1130494775062216712) (lf 1876069) (lf 1876069)) (node (lf 3277083) (lf 1071957875511640072) (lf 3277083) (lf 3277083))) (node (node (lf 129754184655018) (lf 1117010363385823272) (lf 1044942878038360132) (lf 129754184655018)) (node (lf 990904631520952460) (lf 12885639232) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 66528037642313) (lf 1130512368456482842) (lf 66528037642313) (lf 66528037642313)) (node (lf 3211601) (lf 8560199054298754662412) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1161964990027153412) (lf 3277151) (lf 909808493555646484) (lf 1161964990027153412)) (node (lf 132504104607889) (lf 1117019159478976552) (lf 7453376426261984362564) (lf 132504104607889)) (node (lf 16040714439) (lf 918844282260521032) (lf 16040714439) (lf 16040714439)) (node (lf 61030211084363) (lf 138000118136868) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 1187979) (lf 136348770959400) (lf 7453250302382673575962) (lf 1187979)) (node (lf 4362575931) (lf 8412724198492798189612) (lf 4362575931) (lf 4362575931)) (node (lf 119311441649815) (lf 1035940071595622476) (lf 119311441649815) (lf 119311441649815)) (node (lf 1007735) (lf 1130514570432561222) (lf 1007735) (lf 1007735))) (node (node (lf 14563844233) (lf 963886877550231636) (lf 792724797103849508) (lf 14563844233)) (node (lf 117111747289283) (lf 100062672404534) (lf 117111747289283) (lf 117111747289283)) (node (lf 15101305045) (lf 8486529217773582450784) (lf 15101305045) (lf 15101305045)) (node (lf 17249018049) (lf 1044909887320227848) (lf 17249018049) (lf 17249018049))) (node (node (lf 30239321546787) (lf 105557411708968) (lf 7305793449980110340134) (lf 30239321546787)) (node (lf 99135754527523827993837576) (lf 1026943867054456890) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 61029942616135) (lf 138001058463756) (lf 61029942616135) (lf 61029942616135)) (node (lf 3244331) (lf 8560262102494514708488) (lf 3244331) (lf 3244331)))) (node (node (node (lf 7158066364012550996100) (lf 3309929) (lf 6125012669280108625942) (lf 7158066364012550996100)) (node (lf 12416606357) (lf 8486322023603420708908) (lf 12416606357) (lf 12416606357)) (node (lf 12396716473472877395984) (lf 109958277054536) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 7315742765) (lf 1130511269750145062) (lf 7315742765) (lf 7315742765))) (node (node (lf 3288473609) (lf 963870385144250422) (lf 8191246166121964421146) (lf 3288473609)) (node (lf 12819284126) (lf 918834384642457654) (lf 12819284126) (lf 12819284126)) (node (lf 66526426882121) (lf 1080980466318393428) (lf 66526426882121) (lf 66526426882121)) (node (lf 1126035161941164210) (lf 630578716770140168) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 10403070090) (lf 14362435670) (lf 972874282441244708) (lf 10403070090)) (node (lf 8412670172895966150788) (lf 136351656640566) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 123160269340830) (lf 1117018059967381604) (lf 123160269340830) (lf 123160269340830)) (node (lf 3449251) (lf 7305658325498614562824) (lf 3449251) (lf 3449251))) (node (node (lf 57727649128487) (lf 918844280247222312) (lf 999900283755282474) (lf 57727649128487)) (node (lf 1044953874296242312) (lf 900825485704495168) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 135805324288199) (lf 1130512368053829652) (lf 135805324288199) (lf 135805324288199)) (node (lf 3440955) (lf 747674506507845644) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13221666949) (lf 3408249) (lf 7453250300183650320406) (lf 13221666949)) (node (lf 105015777091751) (lf 7822284272944942678060) (lf 105015777091751) (lf 105015777091751)) (node (lf 102762974726248130400632852) (lf 13422641224) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129856929871) (lf 1130525563669954602) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 10403111059) (lf 9329000506) (lf 909818389160312864) (lf 10403111059)) (node (lf 140750441873584) (lf 8265042165009354391606) (lf 140750441873584) (lf 140750441873584)) (node (lf 16711885015) (lf 1080980466318524500) (lf 16711885015) (lf 16711885015)) (node (lf 16577650871) (lf 8191020976244990836744) (lf 16577650871) (lf 16577650871))) (node (node (lf 10478164998020239933452) (lf 1117018060974129252) (lf 999907975236206628) (lf 10478164998020239933452)) (node (lf 12027736550504854511682) (lf 1008916274136809530) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 140752589668572) (lf 138000118751274) (lf 140752589668572) (lf 140752589668572)) (node (lf 3211535) (lf 7453277314084833198088) (lf 3211535) (lf 3211535))) (node (node (lf 26941055131685) (lf 1008922871206674472) (lf 8781695110963702595632) (lf 26941055131685)) (node (lf 113263322349706) (lf 8855392024062220468288) (lf 113263322349706) (lf 113263322349706)) (node (lf 66528037642343) (lf 1130525562327777302) (lf 66528037642343) (lf 66528037642343)) (node (lf 3227975) (lf 8560081960708442816524) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1400971) (lf 94567328481320) (lf 765696601867157530) (lf 1400971)) (node (lf 136902151184567) (lf 8855355984270085161004) (lf 136902151184567) (lf 136902151184567)) (node (lf 52232775720983) (lf 9150548943038434689100) (lf 52232775720983) (lf 52232775720983)) (node (lf 7584210993) (lf 138001998348358) (lf 7584210993) (lf 7584210993))) (node (node (lf 152835740327954) (lf 12886040640) (lf 891817184522125344) (lf 152835740327954)) (node (lf 14161633475) (lf 8265096208204882935862) (lf 14161633475) (lf 14161633475)) (node (lf 50033349713947) (lf 126458199326806) (lf 50033349713947) (lf 50033349713947)) (node (lf 1007675) (lf 6272586614173472079880) (lf 1007675) (lf 1007675))) (node (node (lf 2886000675) (lf 16644137080) (lf 7969786164642314584102) (lf 2886000675)) (node (lf 48933166964805) (lf 1008922871206674490) (lf 48933166964805) (lf 48933166964805)) (node (lf 59930430971973) (lf 1130507969201946632) (lf 59930430971973) (lf 59930430971973)) (node (lf 3178785) (lf 7969849198544423469064) (lf 3178785) (lf 3178785))) (node (node (lf 1450033) (lf 131948912263208) (lf 1044943977549987910) (lf 1450033)) (node (lf 1062970472097415308) (lf 9150593972437638709312) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 108807456308923179341512744) (lf 1130531060154433562) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3375445) (lf 7305586274501646270484) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1335429) (lf 3440993) (lf 7453250299084138692628) (lf 1335429)) (node (lf 1080969475564863632) (lf 868392) (lf 8560199085085080240196) (lf 1080969475564863632)) (node (lf 6510207049) (lf 954873078205808712) (lf 6510207049) (lf 6510207049)) (node (lf 61030076801099) (lf 138001863180324) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1302667) (lf 864785695783780396) (lf 855785094605422618) (lf 1302667)) (node (lf 532541) (lf 1026915280154820652) (lf 532541) (lf 532541)) (node (lf 9076798002144061571270) (lf 1080976068272013388) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 811091) (lf 1130534361642156102) (lf 811091) (lf 811091))) (node (node (lf 118757323341960) (lf 1008922874092453972) (lf 909818389160312868) (lf 118757323341960)) (node (lf 125907840344261) (lf 8486511180285328752694) (lf 125907840344261) (lf 125907840344261)) (node (lf 1826911) (lf 1035951066711900256) (lf 1826911) (lf 1826911)) (node (lf 3162371) (lf 101164196855816) (lf 3162371) (lf 3162371))) (node (node (lf 1324114369164148775) (lf 7114014760) (lf 8560181054193896308774) (lf 1324114369164148775)) (node (lf 128107668906183) (lf 15301640250) (lf 128107668906183) (lf 128107668906183)) (node (lf 61029808365607) (lf 1130525561656688652) (lf 61029808365607) (lf 61029808365607)) (node (lf 3457325) (lf 828743704692031500) (lf 3457325) (lf 3457325)))) (node (node (node (lf 2483101701) (lf 3285391) (lf 792716001010778134) (lf 2483101701)) (node (lf 1507476) (lf 864785690750566444) (lf 1507476) (lf 1507476)) (node (lf 6107603027) (lf 9150593976835685220424) (lf 6107603027) (lf 6107603027)) (node (lf 7315693645) (lf 1130514568285077542) (lf 7315693645) (lf 7315693645))) (node (node (lf 401425) (lf 1035927979182309430) (lf 8191264180520473935898) (lf 401425)) (node (lf 35738356162593) (lf 100062672142390) (lf 35738356162593) (lf 35738356162593)) (node (lf 66526963769417) (lf 8486511196778003169364) (lf 66526963769417) (lf 66526963769417)) (node (lf 2023543) (lf 7231754255613330292744) (lf 2023543) (lf 2023543))) (node (node (lf 4093911067) (lf 9329000538) (lf 108863999754276) (lf 4093911067)) (node (lf 47833655337027) (lf 963875879145439290) (lf 47833655337027) (lf 47833655337027)) (node (lf 1843297) (lf 136354743648356) (lf 1843297) (lf 1843297)) (node (lf 3383707) (lf 8560036922513145774088) (lf 3383707) (lf 3383707))) (node (node (lf 57727112224777) (lf 1026930672914726952) (lf 7453376411968333201450) (lf 57727112224777)) (node (lf 58829979623499) (lf 8265060184905422045248) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407143297191) (lf 1130488178931875862) (lf 131407143297191) (lf 131407143297191)) (node (lf 3244351) (lf 909804095509102604) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1630343) (lf 3506553) (lf 7969786155846221561878) (lf 1630343)) (node (lf 105015642841239) (lf 864785693569187884) (lf 105015642841239) (lf 105015642841239)) (node (lf 119311307530437) (lf 7896161338824648720460) (lf 119311307530437) (lf 119311307530437)) (node (lf 1648379043718709326) (lf 1130507971886301232) (lf 1648379043718709326) (lf 1648379043718709326))) (node (node (lf 7748434236364146507923) (lf 900825487919087680) (lf 101166881308704) (lf 7748434236364146507923)) (node (lf 5570601027) (lf 9150485880549023481910) (lf 5570601027) (lf 5570601027)) (node (lf 136903762026697) (lf 1008923970718351446) (lf 136903762026697) (lf 136903762026697)) (node (lf 1693419988264583256) (lf 6124994647185017716744) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 12819095707) (lf 1080990363735162982) (lf 1044946171204288548) (lf 12819095707)) (node (lf 127007486189767) (lf 1117002666804314170) (lf 127007486189767) (lf 127007486189767)) (node (lf 7181475939) (lf 138003608412254) (lf 7181475939) (lf 7181475939)) (node (lf 3326223) (lf 8781442887394336833544) (lf 3326223) (lf 3326223))) (node (node (lf 24741897609229) (lf 1080980466318344232) (lf 972881985465417790) (lf 24741897609229)) (node (lf 5167996941) (lf 8265105220901695832128) (lf 5167996941) (lf 5167996941)) (node (lf 66527500754985) (lf 137999044345882) (lf 66527500754985) (lf 66527500754985)) (node (lf 3457353) (lf 909828289194442764) (lf 3457353) (lf 3457353)))) (node (node (node (lf 3020038157) (lf 109960491499560) (lf 909811792090497050) (lf 3020038157)) (node (lf 2039993) (lf 8265096202707324796972) (lf 2039993) (lf 2039993)) (node (lf 65427317907527) (lf 1117004865827717196) (lf 65427317907527) (lf 65427317907527)) (node (lf 132507192107185) (lf 138004682702958) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14429642899) (lf 109960491778120) (lf 891820483057057824) (lf 14429642899)) (node (lf 55531042021443) (lf 8855392018564662329398) (lf 55531042021443) (lf 55531042021443)) (node (lf 104576584816600607743361050) (lf 136353804124246) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 892989) (lf 7305604282303086018568) (lf 892989) (lf 892989))) (node (node (lf 6644129827) (lf 1035922479140667432) (lf 882806693175001126) (lf 6644129827)) (node (lf 7047028807) (lf 1080980466318344250) (lf 7047028807) (lf 7047028807)) (node (lf 107598678058756990325784612) (lf 1130514566271811592) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3326241) (lf 7969876220142187741192) (lf 3326241) (lf 3326241))) (node (node (lf 62126769446957) (lf 1035951066443415592) (lf 1044946176573243466) (lf 62126769446957)) (node (lf 778319) (lf 125357211287616) (lf 778319) (lf 778319)) (node (lf 136905372803303) (lf 138000118136864) (lf 136905372803303) (lf 136905372803303)) (node (lf 3490133) (lf 6272586620770541846548) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1335431) (lf 3391845) (lf 972878684514615316) (lf 1335431)) (node (lf 3959873587) (lf 819749694074175532) (lf 8781560015069509140550) (lf 3959873587)) (node (lf 7583932489) (lf 9150539933640156676168) (lf 7583932489) (lf 7583932489)) (node (lf 109412288176133265261609034) (lf 138004279394340) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 1695903) (lf 1116987274916986924) (lf 972878684917268506) (lf 1695903)) (node (lf 1432179870104240182) (lf 126455380754476) (lf 1432179870104240182) (lf 1432179870104240182)) (node (lf 9076798002144061472918) (lf 136353133035596) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2023635) (lf 1130534361910591562) (lf 2023635) (lf 2023635))) (node (node (lf 118759605043336) (lf 14228185172) (lf 792726996127137828) (lf 118759605043336)) (node (lf 125908377247941) (lf 8855464076158700388406) (lf 125908377247941) (lf 125908377247941)) (node (lf 12913153249393756520526) (lf 1080987063388291168) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3227907) (lf 999873890375467016) (lf 3227907) (lf 3227907))) (node (node (lf 126455045701766) (lf 918839882200645672) (lf 8781559997477323096102) (lf 126455045701766)) (node (lf 119310502109321) (lf 131948912394298) (lf 119310502109321) (lf 119310502109321)) (node (lf 108203214782563847118798886) (lf 1130488178797658132) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3244337) (lf 6125012663782550487052) (lf 3244337) (lf 3244337)))) (node (node (node (lf 2483200005) (lf 3457393) (lf 891795194289356822) (lf 2483200005)) (node (lf 30239992635415) (lf 1008900880973905964) (lf 30239992635415) (lf 30239992635415)) (node (lf 14430150867) (lf 8855464086054305038408) (lf 14430150867) (lf 14430150867)) (node (lf 16175177933) (lf 1130534359494672422) (lf 16175177933) (lf 16175177933))) (node (node (lf 96766755176584) (lf 12214951990) (lf 91262015537184) (lf 96766755176584)) (node (lf 1441187618913386528) (lf 7822284278442500816950) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 119311441764553) (lf 123159530176596) (lf 119311441764553) (lf 119311441764553)) (node (lf 7986798679) (lf 5534689829625983565832) (lf 7986798679) (lf 7986798679))) (node (node (lf 6241345549) (lf 1138778) (lf 130854232637476) (lf 6241345549)) (node (lf 56630687899719) (lf 1035933474257109050) (lf 56630687899719) (lf 56630687899719)) (node (lf 6510338081) (lf 131956831289446) (lf 6510338081) (lf 6510338081)) (node (lf 3260681) (lf 7305676339897124077576) (lf 3260681) (lf 3260681))) (node (node (lf 1342104577746755618) (lf 13422362664) (lf 972878686393663536) (lf 1342104577746755618)) (node (lf 12175328513094859710530) (lf 9150503900445091135552) (lf 12175328513094859710530) (lf 12175328513094859710530)) (node (lf 9076843046387410583718) (lf 1130496975025029142) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3408193) (lf 828753600296828940) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1188989885118226436) (lf 3375485) (lf 1044936278686892054) (lf 1188989885118226436)) (node (lf 9076653869361651925142) (lf 7527172396562072010796) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 990910679573217476) (lf 954875278302806092) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 131957436235982) (lf 1130522265537675312) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 14295408787) (lf 1008911878976176192) (lf 104465953177632) (lf 14295408787)) (node (lf 6644359235) (lf 918834385582129206) (lf 6644359235) (lf 6644359235)) (node (lf 15101272265) (lf 8486511197877514797142) (lf 15101272265) (lf 15101272265)) (node (lf 1153058410315186392) (lf 7231799291609604079624) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 14966841503) (lf 131950724382826) (lf 7305676356389798494246) (lf 14966841503)) (node (lf 127008023109831) (lf 112156226453562) (lf 127008023109831) (lf 127008023109831)) (node (lf 15369789635) (lf 1130485978969063432) (lf 15369789635) (lf 15369789635)) (node (lf 3277079) (lf 909828288926007304) (lf 3277079) (lf 3277079))) (node (node (lf 90673421238059478307651620) (lf 1008923970718318632) (lf 891820490707484740) (lf 90673421238059478307651620)) (node (lf 112713566560397) (lf 117660629778496) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129454227497) (lf 1130500273828397082) (lf 62129454227497) (lf 62129454227497)) (node (lf 3342667) (lf 8560145011103226118156) (lf 3342667) (lf 3342667)))) (node (node (node (lf 112711552868493) (lf 123154362794024) (lf 909811792090529818) (lf 112711552868493)) (node (lf 33539064422427) (lf 116559775957036) (lf 33539064422427) (lf 33539064422427)) (node (lf 103367511432038939215151126) (lf 8855446073854818779212) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 132507057856689) (lf 1130522266477199422) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 7896026205551422750854) (lf 954875280517398604) (lf 999907975236206624) (lf 7896026205551422750854)) (node (lf 55531042086981) (lf 8265105215404137693238) (lf 55531042086981) (lf 55531042086981)) (node (lf 6241869901) (lf 125351439925338) (lf 6241869901) (lf 6241869901)) (node (lf 2056429) (lf 747672307484590088) (lf 2056429) (lf 2056429))) (node (node (lf 12013887651) (lf 864791188308672552) (lf 999900283486847014) (lf 12013887651)) (node (lf 5973286981) (lf 1026938369496236090) (lf 5973286981) (lf 5973286981)) (node (lf 130307766132933) (lf 1130484879725854732) (lf 130307766132933) (lf 130307766132933)) (node (lf 3162407) (lf 7969885227341442498568) (lf 3162407) (lf 3162407))) (node (node (lf 62125695639569) (lf 15033172008) (lf 1044957171689521246) (lf 62125695639569)) (node (lf 7449731147) (lf 1080969471202246720) (lf 7449731147) (lf 7449731147)) (node (lf 132506789388489) (lf 138001997414432) (lf 132506789388489) (lf 132506789388489)) (node (lf 3178841) (lf 7969687075554907602964) (lf 3178841) (lf 3178841)))))) (node (node (node (node (node (lf 286739) (lf 3473755) (lf 891794094777696276) (lf 286739)) (node (lf 106114751766673) (lf 15301640232) (lf 7969903271426765963326) (lf 106114751766673)) (node (lf 14966972619) (lf 7896125307828606435400) (lf 14966972619) (lf 14966972619)) (node (lf 1117020816129425608) (lf 138004279394336) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 918828891648401546) (lf 131950455947304) (lf 8560036932408750424090) (lf 918828891648401546)) (node (lf 94905178124558541550665770) (lf 117659287601196) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 135804653084887) (lf 8855464088253328293964) (lf 135804653084887) (lf 135804653084887)) (node (lf 1153054011731804336) (lf 1130514570298343492) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 14563860617) (lf 112159515033676) (lf 1044946171204288544) (lf 14563860617)) (node (lf 112713432342723) (lf 1008906378532306998) (lf 112713432342723) (lf 112713432342723)) (node (lf 6241820749) (lf 868442) (lf 6241820749) (lf 6241820749)) (node (lf 140754267504860) (lf 909801896485847048) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 88255274378863047984037892) (lf 1080963973643681832) (lf 7969849215037097885734) (lf 88255274378863047984037892)) (node (lf 7047159881) (lf 7114276922) (lf 7047159881) (lf 7047159881)) (node (lf 129757943210180) (lf 1130494775330652172) (lf 129757943210180) (lf 129757943210180)) (node (lf 3326247) (lf 8560199052099731406856) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1335443) (lf 3359079) (lf 8191246162823429537812) (lf 1335443)) (node (lf 1466515) (lf 7896026213243641315372) (lf 8781695123058330501190) (lf 1466515)) (node (lf 12396644405983100600336) (lf 9150548940839411433544) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 7584194667) (lf 101166210834470) (lf 7584194667) (lf 7584194667))) (node (node (lf 3288473613) (lf 918834388870463542) (lf 7305793443383040573466) (lf 3288473613)) (node (lf 12886466742) (lf 136350985551916) (lf 12886466742) (lf 12886466742)) (node (lf 66526426882133) (lf 8855401042256591503444) (lf 66526426882133) (lf 66526426882133)) (node (lf 1859795) (lf 1130534363923857512) (lf 1859795) (lf 1859795))) (node (node (lf 1270064576834265106) (lf 117657073172566) (lf 101166881308708) (lf 1270064576834265106)) (node (lf 7822338331541218279556) (lf 1080963973644107830) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 123710025162911) (lf 9150621013826612281444) (lf 123710025162911) (lf 123710025162911)) (node (lf 3318163) (lf 828753600028393480) (lf 3318163) (lf 3318163))) (node (node (lf 22542605918217) (lf 105560230330408) (lf 8560081977201117233194) (lf 22542605918217)) (node (lf 1044945627757707400) (lf 7896107289032050409536) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 135805726957799) (lf 1130500273425743892) (lf 135805726957799) (lf 135805726957799)) (node (lf 3522871) (lf 7453178237092054122508) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13221568645) (lf 3506547) (lf 7453232285785140805654) (lf 13221568645)) (node (lf 11437512784544503578662) (lf 11543199788) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1744981) (lf 126457259802696) (lf 1744981) (lf 1744981)) (node (lf 1080994217999302828) (lf 1130512369530224682) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 5570224147) (lf 9328869434) (lf 792724797103849504) (lf 5570224147)) (node (lf 1153027620231119024) (lf 7822320307239519846454) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15101272279) (lf 1035944469642133588) (lf 15101272279) (lf 15101272279)) (node (lf 16712130743) (lf 7231790284410349322248) (lf 16712130743) (lf 16712130743))) (node (node (lf 6241394701) (lf 15033524320) (lf 909834881834975268) (lf 6241394701)) (node (lf 12027736546106405347394) (lf 918844280247222330) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 141302345490649) (lf 136355548954736) (lf 141302345490649) (lf 141302345490649)) (node (lf 3244301) (lf 828759097586614280) (lf 3244301) (lf 3244301))) (node (node (lf 94569476931722) (lf 1117004865827602472) (lf 7305793455477668479024) (lf 94569476931722)) (node (lf 927853687049044106) (lf 8412670166292385923136) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 66527500755045) (lf 1130512368188047382) (lf 66527500755045) (lf 66527500755045)) (node (lf 3195205) (lf 7453250294686092181516) (lf 3195205) (lf 3195205)))) (node (node (node (lf 900799099506311300) (lf 3506557) (lf 8560181045397803286550) (lf 900799099506311300)) (node (lf 1515703) (lf 8265060173910305767468) (lf 1515703) (lf 1515703)) (node (lf 1761367) (lf 8265105227498765598796) (lf 1761367) (lf 1761367)) (node (lf 62129856946225) (lf 104465953628222) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 14295408773) (lf 1116998269764829248) (lf 122058139484192) (lf 14295408773)) (node (lf 13624729795) (lf 112162400469046) (lf 13624729795) (lf 13624729795)) (node (lf 51133398212635) (lf 8855464093750886432854) (lf 51133398212635) (lf 51133398212635)) (node (lf 2056315) (lf 8559964864919107715080) (lf 2056315) (lf 2056315))) (node (node (lf 1335331) (lf 16107233392) (lf 7010555472807673069606) (lf 1335331)) (node (lf 8486466157489704943750) (lf 13690830906) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 59930430972003) (lf 1130496974085505032) (lf 59930430972003) (lf 59930430972003)) (node (lf 3391773) (lf 7231979435594699227144) (lf 3391773) (lf 3391773))) (node (node (lf 1062946280693907596) (lf 14362001448) (lf 909835988728627270) (lf 1062946280693907596)) (node (lf 1062962225558880396) (lf 8412724209487914467392) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 66528037642281) (lf 1130514567479771162) (lf 66528037642281) (lf 66528037642281)) (node (lf 3244369) (lf 8781559983183671934988) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1106053) (lf 3318163) (lf 828753600833699860) (lf 1106053)) (node (lf 105564995944592) (lf 15435874344) (lf 7969885260326791331908) (lf 105564995944592)) (node (lf 16040845519) (lf 9150503904843137646664) (lf 16040845519) (lf 16040845519)) (node (lf 61030211084331) (lf 138000520839204) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 1187975) (lf 1105960) (lf 7969759136447480545306) (lf 1187975)) (node (lf 4094124077) (lf 1008900881645305900) (lf 4094124077) (lf 4094124077)) (node (lf 122609976631495) (lf 8855473095452583051340) (lf 122609976631495) (lf 122609976631495)) (node (lf 974947) (lf 1130522267014070342) (lf 974947) (lf 974947))) (node (node (lf 14564139157) (lf 963886877818667092) (lf 101166210138148) (lf 14564139157)) (node (lf 125907840311491) (lf 1080963973643976758) (lf 125907840311491) (lf 125907840311491)) (node (lf 15101305037) (lf 1026943867457142880) (lf 15101305037) (lf 15101305037)) (node (lf 17248952545) (lf 1071931485487104008) (lf 17248952545) (lf 17248952545))) (node (node (lf 56628540153895) (lf 116553870164008) (lf 7453376409769309945894) (lf 56628540153895)) (node (lf 119310502125765) (lf 123152416636986) (lf 119310502125765) (lf 119310502125765)) (node (lf 61029942616103) (lf 1130507969470382092) (lf 61029942616103) (lf 61029942616103)) (node (lf 3260715) (lf 8560289124092278980616) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1089541) (lf 3359083) (lf 828747003898052630) (lf 1089541)) (node (lf 1507506) (lf 8855256905078282829868) (lf 1507506) (lf 1507506)) (node (lf 12396716473472743178256) (lf 1080973869248626760) (lf 12396716473472743178256) (lf 12396716473472743178256)) (node (lf 7584194661) (lf 1130512369261789222) (lf 7584194661) (lf 7584194661))) (node (node (lf 139273) (lf 100064886997046) (lf 8560181047596826542106) (lf 139273)) (node (lf 1581121) (lf 954863182198292534) (lf 1581121) (lf 1581121)) (node (lf 53332287332425) (lf 1117009263874228308) (lf 53332287332425) (lf 53332287332425)) (node (lf 991349) (lf 6124949611188743929864) (lf 991349) (lf 991349))) (node (node (lf 86871821664394) (lf 123154631229530) (lf 1044931877552914468) (lf 86871821664394)) (node (lf 8412670172896167501956) (lf 900825483422728250) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 123160269275294) (lf 15301689444) (lf 123160269275294) (lf 123160269275294)) (node (lf 3482023) (lf 7453232278088559411208) (lf 3482023) (lf 3482023))) (node (node (lf 57727112241161) (lf 954873077803057192) (lf 1044936280029069354) (lf 57727112241161)) (node (lf 1663051) (lf 9150485886046581620800) (lf 1663051) (lf 1663051)) (node (lf 128108608413863) (lf 1130514567077117972) (lf 128108608413863) (lf 128108608413863)) (node (lf 3506491) (lf 101164465258508) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1122439) (lf 3424633) (lf 828759098526138390) (lf 1122439)) (node (lf 105015777091735) (lf 7896071249239915102252) (lf 105015777091735) (lf 105015777091735)) (node (lf 102762974708232082422267924) (lf 9150666034429723279432) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 62129856897103) (lf 1130531061228175402) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 12013723795) (lf 131950724382778) (lf 999890383049900064) (lf 12013723795)) (node (lf 1597507) (lf 8412616117599299239990) (lf 1597507) (lf 1597507)) (node (lf 123709622493385) (lf 14227947604) (lf 123709622493385) (lf 123709622493385)) (node (lf 2039929) (lf 8559955857719852957704) (lf 2039929) (lf 2039929))) (node (node (lf 10478164998019837231116) (lf 1117018061242564708) (lf 1044943972181000228) (lf 10478164998019837231116)) (node (lf 118210990497987) (lf 1026930672914726970) (lf 118210990497987) (lf 118210990497987)) (node (lf 140752589668568) (lf 138001460928574) (lf 140752589668568) (lf 140752589668568)) (node (lf 3244303) (lf 7969786148149640167432) (lf 3244303) (lf 3244303))) (node (node (lf 33538393350187) (lf 1026937269984591912) (lf 882809992917844030) (lf 33538393350187)) (node (lf 1679437) (lf 9150539929242110165056) (lf 1679437) (lf 1679437)) (node (lf 62129454243913) (lf 1130531059885998102) (lf 62129454243913) (lf 62129454243913)) (node (lf 3260743) (lf 855785093665898508) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1663115) (lf 100064886702120) (lf 101165404782618) (lf 1663115)) (node (lf 16711622839) (lf 9150503889449974857772) (lf 16711622839) (lf 16711622839)) (node (lf 48934106488855) (lf 1026932871938129996) (lf 48934106488855) (lf 48934106488855)) (node (lf 7584194609) (lf 138002266783818) (lf 7584194609) (lf 7584194609))) (node (node (lf 152837887811602) (lf 918844284475113544) (lf 909831583300042784) (lf 152837887811602)) (node (lf 15235375299) (lf 8412670160794827784246) (lf 15235375299) (lf 15235375299)) (node (lf 104576584825608357357961290) (lf 1080981565830152278) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1007725) (lf 828747002958528520) (lf 1007725) (lf 1007725))) (node (node (lf 3422871587) (lf 94561892663336) (lf 8191147093527231856678) (lf 3422871587)) (node (lf 57729259987013) (lf 1026937269984591930) (lf 57729259987013) (lf 57729259987013)) (node (lf 57731139018789) (lf 1130512367248523272) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211553) (lf 8191210127429340741640) (lf 3211553) (lf 3211553))) (node (node (lf 35737416605737) (lf 136347495645224) (lf 1071965575314260038) (lf 35737416605737)) (node (lf 1695823) (lf 123158187999296) (lf 1695823) (lf 1695823)) (node (lf 132506789404901) (lf 1130534358689366042) (lf 132506789404901) (lf 132506789404901)) (node (lf 3391829) (lf 7453160227091591118868) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1597573) (lf 3490145) (lf 7453277320681902964756) (lf 1597573)) (node (lf 131954281685136) (lf 1117024657037197352) (lf 8560262135479863541828) (lf 131954281685136)) (node (lf 7583948873) (lf 8265096218100487585864) (lf 7583948873) (lf 7583948873)) (node (lf 61030076801067) (lf 138001997414436) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 1695883) (lf 918828891312324652) (lf 882806692369694746) (lf 1695883)) (node (lf 499757) (lf 9150611975841031946284) (lf 499757) (lf 499757)) (node (lf 8191327264458147414166) (lf 13691076684) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 111830139851395718072385586) (lf 1130522267282505802) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 118759605059732) (lf 116557561544788) (lf 972868784883023908) (lf 118759605059732)) (node (lf 125908377215173) (lf 1008906379203444790) (lf 125908377215173) (lf 125908377215173)) (node (lf 53332690034775) (lf 8855473106447699329120) (lf 53332690034775) (lf 53332690034775)) (node (lf 3187075) (lf 891787497707962376) (lf 3187075) (lf 3187075))) (node (node (lf 1324114369164140578) (lf 131948912001064) (lf 8781541983078813581350) (lf 1324114369164140578)) (node (lf 119310502125705) (lf 126450951569466) (lf 119310502125705) (lf 119310502125705)) (node (lf 65428391780423) (lf 1130531059214909452) (lf 65428391780423) (lf 65428391780423)) (node (lf 3522861) (lf 7010429357724455305228) (lf 3522861) (lf 3522861)))) (node (node (node (lf 4630585349) (lf 3309935) (lf 101165136347158) (lf 4630585349)) (node (lf 1499191) (lf 918828887084318764) (lf 1499191) (lf 1499191)) (node (lf 6107619411) (lf 123158724870216) (lf 6107619411) (lf 6107619411)) (node (lf 7315693613) (lf 1130522264866586662) (lf 7315693613) (lf 7315693613))) (node (node (lf 9731940489) (lf 100064887128118) (lf 8560199061995336056858) (lf 9731940489)) (node (lf 35738221944865) (lf 1080963973643714614) (lf 35738221944865) (lf 35738221944865)) (node (lf 12691792317210438565960) (lf 1008922871877861460) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 8121147495) (lf 7305541231908302716936) (lf 8121147495) (lf 8121147495))) (node (node (lf 6241394715) (lf 131950724382810) (lf 111063023042596) (lf 6241394715)) (node (lf 56629748359235) (lf 105559156588602) (lf 56629748359235) (lf 56629748359235)) (node (lf 6510338141) (lf 1080990361923174502) (lf 6510338141) (lf 6510338141)) (node (lf 3178761) (lf 8781397851398063046664) (lf 3178761) (lf 3178761))) (node (node (lf 57727649128457) (lf 1035937872303685672) (lf 8781541985277836836906) (lf 57727649128457)) (node (lf 58829979639883) (lf 8412634137495366893632) (lf 58829979639883) (lf 58829979639883)) (node (lf 9076870068535266394310) (lf 137998775877654) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3277119) (lf 101164465291276) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1122313) (lf 3539321) (lf 855785094336987158) (lf 1122313)) (node (lf 105015642742935) (lf 8855301941074556616748) (lf 105015642742935) (lf 105015642742935)) (node (lf 121510599237829) (lf 8265096220299510841420) (lf 121510599237829) (lf 121510599237829)) (node (lf 1648379043718676558) (lf 1130511270421233712) (lf 1648379043718676558) (lf 1648379043718676558))) (node (node (lf 1220629) (lf 918839886428602432) (lf 891809487940616224) (lf 1220629)) (node (lf 6644342851) (lf 109963377180726) (lf 6644342851) (lf 6644342851)) (node (lf 14564368585) (lf 1117010363385856086) (lf 14564368585) (lf 14564368585)) (node (lf 1693419988130267224) (lf 6493929528659879837704) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 14966579355) (lf 1117019160485757030) (lf 1071967769371164708) (lf 14966579355)) (node (lf 127008023060679) (lf 13422362682) (lf 127008023060679) (lf 127008023060679)) (node (lf 7181492323) (lf 138004682154094) (lf 7181492323) (lf 7181492323)) (node (lf 3162391) (lf 855785093397463048) (lf 3162391) (lf 3162391))) (node (node (lf 59926403964941) (lf 1117009263874179112) (lf 999903583229689918) (lf 59926403964941)) (node (lf 42336231399437) (lf 8412679173491640680512) (lf 42336231399437) (lf 42336231399437)) (node (lf 57731273269289) (lf 1130494776270176282) (lf 57731273269289) (lf 57731273269289)) (node (lf 3162443) (lf 972878683977744396) (lf 3162443) (lf 3162443)))) (node (node (node (lf 42334217707533) (lf 112159514787880) (lf 972862187813208090) (lf 42334217707533)) (node (lf 16711688377) (lf 8412670155297269645356) (lf 16711688377) (lf 16711688377)) (node (lf 52232641372183) (lf 13690945612) (lf 52232641372183) (lf 52232641372183)) (node (lf 141303419363561) (lf 1130511271360757822) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 14429708439) (lf 1080973871060746312) (lf 1044942872669356064) (lf 14429708439)) (node (lf 46734412161093) (lf 9150539923744552026166) (lf 46734412161093) (lf 46734412161093)) (node (lf 1810525) (lf 1026943867054456922) (lf 1810525) (lf 1810525)) (node (lf 761917) (lf 7453178234893030866952) (lf 761917) (lf 761917))) (node (node (lf 11476983971) (lf 94565113888808) (lf 891813892429758502) (lf 11476983971)) (node (lf 4899528713) (lf 14227767354) (lf 4899528713) (lf 4899528713)) (node (lf 107598678076771388835266596) (lf 1130525561388253192) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3178789) (lf 8191237149027105013768) (lf 3178789) (lf 3178789))) (node (node (lf 62125695672337) (lf 123152416636968) (lf 999917876880851032) (lf 62125695672337)) (node (lf 909391) (lf 1035933474525855808) (lf 909391) (lf 909391)) (node (lf 132506789404873) (lf 138000520839200) (lf 132506789404873) (lf 132506789404873)) (node (lf 3359063) (lf 828747003763834900) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1597575) (lf 3424613) (lf 7453340371076686266388) (lf 1597575)) (node (lf 3691405347) (lf 7084369473998944649260) (lf 8191327255104513048646) (lf 3691405347)) (node (lf 7584096333) (lf 116561655005256) (lf 7584096333) (lf 7584096333)) (node (lf 109412288176133265261609002) (lf 138004682096676) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 927828394321723526) (lf 11543863340) (lf 999900282681540634) (lf 927828394321723526)) (node (lf 174826644299834) (lf 1080958476085968940) (lf 174826644299834) (lf 174826644299834)) (node (lf 9076798001593970114710) (lf 8265105231896812109908) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023603) (lf 1130525566756962392) (lf 2023603) (lf 2023603))) (node (node (lf 1269787) (lf 14228217940) (lf 101166478606372) (lf 1269787)) (node (lf 117111747289221) (lf 125356540198966) (lf 117111747289221) (lf 117111747289221)) (node (lf 1576312652513886286) (lf 9150666047623862812768) (lf 1576312652513886286) (lf 1576312652513886286)) (node (lf 3252619) (lf 1044909887320260616) (lf 3252619) (lf 3252619))) (node (node (lf 1035927981061849222) (lf 954868679756480552) (lf 8781695105466144456742) (lf 1035927981061849222)) (node (lf 128106595131529) (lf 868410) (lf 128106595131529) (lf 128106595131529)) (node (lf 108203214755541699262988326) (lf 137998641659924) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3260721) (lf 6272586616372495335436) (lf 3260721) (lf 3260721)))) (node (node (node (lf 4630683653) (lf 3482023) (lf 909809593067274262) (lf 4630683653)) (node (lf 34638307581975) (lf 1026915279751823404) (lf 34638307581975) (lf 34638307581975)) (node (lf 14295916739) (lf 9150611991234194735176) (lf 14295916739) (lf 14295916739)) (node (lf 16175177901) (lf 1130500274902138922) (lf 16175177901) (lf 16175177901))) (node (node (lf 1204243) (lf 105562444922938) (lf 96760244764704) (lf 1204243)) (node (lf 106115691389105) (lf 7896071254737473241142) (lf 106115691389105) (lf 106115691389105)) (node (lf 136903762043093) (lf 1026937270387376212) (lf 136903762043093) (lf 136903762043093)) (node (lf 7986798647) (lf 666607513789169672) (lf 7986798647) (lf 7986798647))) (node (node (lf 2214764557) (lf 1035951068926492768) (lf 891817184522125348) (lf 2214764557)) (node (lf 47834057990211) (lf 105560230330426) (lf 47834057990211) (lf 47834057990211)) (node (lf 53332555800609) (lf 136354877866086) (lf 53332555800609) (lf 53332555800609)) (node (lf 3293449) (lf 7453250292487068925960) (lf 3293449) (lf 3293449))) (node (node (lf 1342130966025822242) (lf 954875276826345512) (lf 999900284157935664) (lf 1342130966025822242)) (node (lf 12175328519692063703115) (lf 112163071557696) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 9076870068535266164902) (lf 1130500273559961622) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3440961) (lf 7305658327697637818380) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9740205152083120300036) (lf 3391869) (lf 1071957876451164182) (lf 9740205152083120300036)) (node (lf 9076626847213796245654) (lf 900814490588217388) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 990910679573217428) (lf 8855392030659290234956) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 16108085454) (lf 999895882554654768) (lf 16108085454) (lf 16108085454))) (node (node (lf 14295408787) (lf 1026926277485690944) (lf 107764488110112) (lf 14295408787)) (node (lf 13356277955) (lf 8265060179407863906358) (lf 13356277955) (lf 13356277955)) (node (lf 16711950553) (lf 1008923971389489238) (lf 16711950553) (lf 16711950553)) (node (lf 1153058410315186360) (lf 7305586267904576503816) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 999903581552459926) (lf 136348770959466) (lf 7453250308979743342630) (lf 999903581552459926)) (node (lf 7896134315035445444742) (lf 1026932871938015290) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15369789603) (lf 1130488177992351752) (lf 15369789603) (lf 15369789603)) (node (lf 3293463) (lf 972878683709308936) (lf 3293463) (lf 3293463))) (node (node (lf 97318390292621) (lf 1035945568885194792) (lf 909834889216999492) (lf 97318390292621)) (node (lf 121509793800333) (lf 1008911876090445888) (lf 121509793800333) (lf 121509793800333)) (node (lf 66527500738633) (lf 138001058578458) (lf 66527500738633) (lf 66527500738633)) (node (lf 3391821) (lf 7453367388276404027404) (lf 3391821) (lf 3391821)))) (node (node (node (lf 112711552835717) (lf 125353654517800) (lf 972862187813240858) (lf 112711552835717)) (node (lf 34638576115755) (lf 8265105209906579554348) (lf 34638576115755) (lf 34638576115755)) (node (lf 103367511405016791359471638) (lf 9150593979034708475980) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 141303419314353) (lf 1130525565012131902) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10134659209) (lf 112159514902604) (lf 1044943972181000224) (lf 10134659209)) (node (lf 55531042021381) (lf 8486466144289054965814) (lf 55531042021381) (lf 55531042021381)) (node (lf 761947) (lf 15301640282) (lf 761947) (lf 761947)) (node (lf 2056413) (lf 792708304429383688) (lf 2056413) (lf 2056413))) (node (node (lf 15235113123) (lf 954863182198259752) (lf 1044936279760633894) (lf 15235113123)) (node (lf 7047028805) (lf 1080981565829988410) (lf 7047028805) (lf 7047028805)) (node (lf 1062977070778040516) (lf 1130485979237498892) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3211559) (lf 8191246156226359771144) (lf 3211559) (lf 3211559))) (node (node (lf 11215908654132547092496) (lf 1035953265466703912) (lf 1071978769453793374) (lf 11215908654132547092496)) (node (lf 6375989319) (lf 12885770304) (lf 6375989319) (lf 6375989319)) (node (lf 136904835899593) (lf 111058526748704) (lf 136904835899593) (lf 136904835899593)) (node (lf 3277145) (lf 8781343814799604269076) (lf 3277145) (lf 3277145)))))))
set_option maxRecDepth 524288 in
private def p38020 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b40e281cb1be602c49bdc66d25914de638d8dbb26da4b641fb8df301624de411b82a7055e4b2c0e68e0aa6f30fdc39153338e3e4cca9bbce35192238ba9bac08b263e03ca9b6c0bf018a4db29b9c46708ee14cc71c5371816a022a9b7c86b0f514db69728dd6a6d702741565369816202b46b053298f164ca410053678066016a9b2ce350b363a323a2c85b0e894b5e6eb8de70b3632446f252458d2e1be49228840903715cc34b92d710354d8e3258d068eff05b49a281bf0efe4d8642d878aa63b4c743c0533788164cda9afc74b10b21d0a9aec04b01094d6e034804301014d66018872700be064c39b800b0e2e1f241a3535787fa100474647d18fa61cae045872b0ea91c9e3be87850e2e1c9c39b87d126294d5638f93538e9e022a9a8c0b51c8e359c200934f81161d2c3a787170e3e1cdc3e69315a62a017a9a6c08b068e1d3c9a5c8490f992e661fb866d1a6e2e640dd92c9a59208029a4c7170e96022a9a3c16703914d160b68192a687166c16c834ca6831bec352869904be0b34153533f85b211dc1a6533d8b360d1a99dd2b1004e072299cc191259e059c0e48e3ea66f124c299533587fa1004983ce5b192239626c6cc911d211c6e98392f925aa4b6438d8d8d1c814cce3ad80eca66302fc06292e51bb54cb66f28c911bcd4c9e06287229b1b4c9c96c93070e364be49968d8c932f28440dd8996a65f016c00080eca63702d41fb931aa6334c64045532d83a24cae37e86fb0d0a19b4552532990b61e6a993d2d9260e394c38dd2f925aa014c12682ad0336025404e815d02aa00ac0b383cd0e3637dc6ee93258266362a38dd325264e1c6c0e681d11b094c9e7018d930266379a992cd891bb604cc6fa5323a63e022a391c72301154c86424875aa63f1d6c98ec8490e9d1c8e3918750a637022c33693198ea6080c98bc7270f414c560028346a61721643ab5307a60e014c352930b03354c4e01a80ab2623016c987c08b258b4b1439b530d88ee03ca38dc3fd0c322a240df878b0e361d3404580b11ba613ac70253078d4a4c1c985c24d045d385670a8d6306e2385a984c1bb13354c1e00a86fd00d24c140f292b701014c160bb81c8a6070afc12682a68e471c8c3ae80eca603022c965874f055e4bfe38f82a70f0208dc0c852dda5ba1df297ec8590ef94bee42d8762a5f31bf40f55253879e32441ee8e951d160fcc168836b25ea3a94203852f0a6614d42339252a5ef21643e452f587e6022c3a5874f0e2e1c7c3f187cd084e145c1a252f390b61d32978c74d01154bbe962876ca5db01ac09552c1a58204cc0348d98a5d71a9434c805100a6097c95c52e98122083a973c7170e6e016a972c15525614b8e0d580ed03224b863ae88350f054b7e076805b0eae4b7642c8736a5b709c415352d9a5b209c473a52d9854e099c73a52d790d6210296ac06d03894b4e39387849063218441852d18f0a022c3938752a59b01ac96652cf82da0642966c0cd025d4b2e0ff92c981164b1e3cc92c590b21d2a961c0b503fe1e6438b874b01160fc41f992baa58304c40998db31b324afe0248080a57b0ffc1fd92bb9d2a324474e52b981320ab295bc09105594ad613486de907b19cc397c72f10794ace16682a8a56301ac09747a78626144422e47338e661e9a957c17902f61ab2956c5f90db91cc63988854a5571eec15d52a981f2097a953c12502954a3e94787a8a54b1af419e847aa547088c11852a184d21b82946c70925194a7e07c849aa53b0aec124929b8f761e8e43587a2a5330574155529784ea08c294ac6010d011b5635786d4a5271b14266870d252309cc37047f190a21fc23d7c80910321eba401c86b10054a3e435884aa51b17d436e48278c021b72396c72d0f4a09223fbc47b0fda1f1643587f68e6b083404f443b8df2217443187350e5a200c413881f09de15c42b9869105aa01042ce816908751346268870b0db910ee21a843b060200343e288590e294a2e427885110294a2635984a50866112a1e2c2e707893246037840505ce0f32641cc83251217142ec8c90a51332642e38c8e9907322464385cd19054a1e93b83751ef94a1638586e4a5071df4940c8590f3149fe048927d812614ba93dc40b02b649e6249852aa4ef0e1c1b98f80a4eb03bc939c7cf24e320d43ae526f8b4616b4356526d812e026c016526b8df2207c4288862a4d30154202835ea4cf1a04932c40f013d498e34d86a70931498638686e4a4bf1b0c371525d87e210aa92dc50f07d9496602780bb00cd495e0279255873e019a929c34524a3109c34ec7c9093b21643f143c580de10141e24497893a1a7424b452d9aea13ac6bb45298a5a0274294524f8d5608ba926c6f90572217c43087bca49713f437583b50c56492627792478df2200c922c86b10b91886375862b076a1882921c6af0da615cc920c84d103b218440e479583ba1be43ca883f10c948fe322923d8a1e1c1a91dc6eb09fa0ed427a4ce18e1609bc094c4df0dc1034e0698128994f329c65c84a719c1329e25584b1194d48e635786bb0da948de14a8291168148d614a829714ad110621f8441005948ce326808aa4631bb410e829b051a0a1a917c4f90dd6145c21b84eea45b48b425584ad175148b65d384b517a92bf69168ac9096a2bf2916c4ab095a2b32368c6af0da148ae20e842118fd) (ReplayFast.packedGroup 6 0x25411b941f1c7238149f080ab1c9a386c01a816b28524c4c02d873710b21f2438a94371d3232441e68e9100560b3c17081a3001a3a242c480eb06e20d22a1bc09d07f20ff47488ea5286716d43315429a83e055c11b818b1c72386c9f08e4d023e367c04e8099012a06d40cd8ea3005650741e68ea50c323a62a0fc18b012a50a4716ce2d1c424f9ea0f81c89c5b062ca199377262a4f9c08f8d9f013a022c3a5874f10b2212439b87cd1c5a38d430c8e3d0cc6162499f8e2f0b5238eca1ac38b00b950ce019932b1b4538b60c59377262a027404a8c91079a38bc16782e108ee0d141b88e2ca8631f34424874f285f02bc045542d856a081270ac09d012a015c70c8c91079a385c16782e108ee38541a2542ba7c23832a14c237013202540cd941f804e04b2a0dc5b5283a385c0da8e92a62b062c08f8d9f02ae4b346dd8db71b9a4f8405594071b7a022c3a5874f10b2212439b87cd283e08dca148dc90c323744a0d9314a853027404c809519220f346e3802b059e0b840d18dc50b12508e1b88346a83f4b340ab8dcd280e05546e1818b1b764f846de8db70156022c3a9880f106e1d4441a87b70e9e21243e6874b10b21cdc08f8d9f013a026404a941f262a374430c82a11b920ad41e68dbf0056508ca13c58903394c5604e86630b6a50742c48dc71b9e0dec98a541fa59a507c6dc54258a7a10b2a11c0910cae50861508665055e085aa0fd2cd031636ec9f08dbd023e367c04e8095036a373ca0e8dd10c3237241e680290259507604e85ab0cc5506e966818b1b764f846de811f1b3e027404c8095033606846dc802b036a0f346e78dc90b5618646e85347812a4b3c0c893471b7950660d581a71c1d505e04a92cf032250569a38df4a5bf4cbc40787850322001c00192dea8174d1c726532f8e7e1d7c997540588064af20c5d40b280a4b340aa86a50d32062c131898aa63b4c740ca4e079c0e19e4704540b834e055ca0292cd02aa1a9434c818b04c6502aa09ce03192237f2a05cdf10dfe1bec70d854d0a7a2c6a9f2c09527ca03b2a02c155281608fca029411834e384aa07c53d25df022c9778164a81b072c107540ba59a055c6e694071b6e02ac045874b10b21cdc9958d9b0066016ca04c1a71b71501e1fd83ff1b9232446e3540582aa08fc9c98dfb0156016c39b88590e9605546fd80ab02ae39fca01c3f50115500672a823f1b7d4ffe0b687510f06022c0cb85890ca2198c95e8ea4a7fb4e7459f53fb901e1e429fcc6790cb54fde12793b0a7e74fcc6f753f5879a38629f9c2831ca14fc61e68e5a8fa71ee43e953ef80d2077c0e253ed87de0fdc71e93eb8cf2197a9f4d35f01151276045842d093a1d2a9f3c0ab1be54e369c680ed00d64f9605f812ca7c738fc1418e54a7c301b498253dfa78e0af26d0c0331b414f7697c8746a7b7031407653d9850606f29ebc4f9086e145c27853d582aa0aa2095c06b041e024409553d3852607bc15e53d183de07cc5fe4d9f8f4a4f2402b8267259a1a9434c81131b3e09723d5c8610f554f3e37f86fb279b154429453cb806a37529e4c7a504ce377a9e3c84f0f7d1cae39587eaa78b1e440068725901e1c929e1c6d327831be4426886110bd1e963d286a504654efe1bb92c581164b1402e53bd802604b23d2d32b0f4a4e749d082711bbd4eee37d810b05914ee637d93b782020b22398c7310fe94a2e9458542a76b069470953b1857e0a9a3d2c7a5173d4ea638b8e22900b09c411747bb8b5e06823d4c86110091e963d28bff04e21a949d48e6a8f4b285437382af051a0a9c6a78e6b1652087414487a90f5a21ac42887bb10961e949d882751a894ece0fd82b8a7631aec3698247035a0ae2955c7a910d64aaa427c851109d4ebe3a9808aa75b37849668dc2a7574b346ef47ef90c21fba9d4c2311b3e377a9d3c27105914e961e68e7aa7470724721539d855e4e745cf52818f124a040ff53a1a73a2cfa9cfd2cf03224d1c6ed539d96520a6c5ff539b9cf60ff4741539980d607129cbc15505594b360a992cca65701ac995539380d600cc6d5932b819604b296dcddb0c32379a959d2b325b207b499552b3a5b607b437d9393256514b62968d5ea72b1bec37e840f0d12197a9c9d2db03da1bec04e815502b2057433182cd268216d4153823714b639b4739897b07fe07e46e08ddf08ee4cc60629374a61b3934723933126194dde1ff83fb26ed4e460ac824f05594afe05b935a9b3f032c9724d9d8122025495f4d7d9b3e36746be81311b01367609f81331b39367e6cf8dd30272360a9c7c65b0cc619941f79318a70f4e1c156538d81da03140608d9ca71706fc979c08b25e61e2a9c4c8590f114b6e13392daa70f099415453099c923244723530182da4c049848a14a70b01b40e281c90396059c980538382da166c0cb5381a63a4b3a9bfc8490f014de60768dbca6db06940d58d62a6cf1dc497cc8490e751c7e0d593668e2f1c6c38b8159259a375c6f981010262368a38bc71b0e2e02c46f94717a6f21c6c6dd92d907ee022c3a5874f0e2e1c7c3b6875b25f238846f9936d01da03bc11b8467054e0abc0b285350a5238e423b85171c5e341c648937d8c3238d297cd36d00da07140e492f9002a007470581b10366359471d80b700ce0e841cc8e371c5e11bc07753798e364b641fb93791c42)) (q (ReplayFast.packedGroup 6 0x1e2c72e8dbd050618640e14651a46636dc0558dc30df607b416593a1268237443289416a46702540b3816d039236f23c1c18d02b605746e180eb1b6a36ec6db80ab0f061a9434c8263013a1bec3c2877d101e21643a9879926025004165820527421994919865f1ba14c060ad818d01d636d40ae8dc30f0221243da8e5d1b7a0a0c14f4e5d81d6056c6da8db727de1e860998d7e8f07027404a93470f0a1e0440788490ea61ed4045829d050636f40e4802b079a0fc46e4418d8d4a1a64074818d0f421e0c9808299047e098c72e939f047e025455c8283287a06440b3816903923832a23c3fd0802504a941d28303294e7e0758095273e50f63c088490f6a0a82a0fc28315714c06980818d1bf5505e056808b0e961d3c42c88490f321e0410281930c962ffaa0ace43039a384a9a0c09d0cc6197c2c4866503264a0e9418204a6030634a018e050f061e840758dd31cba4d0404e80951bf20afc6fb80ad26023824331865f0b121994102879d10921e040c9934528294fb60e48df4a60337dc2019385260237d23c1c18d01d61e0ca0193ed1ba5500e0ae8dfaa7db1e840c68e5d031a1e0c70282af0f424d049d180c5013a026405783f501161d2c3a6874f10b2216c42487370e321f643c081930b12198c741859b1cf2324473d84eb27da0b3c00293f186c20da402f53ed8122025400683bb005e00c41e780831b1d210e43088430d2d4d063d0818d054e08dca0b875f8f0a203c3af93da8f071e840c680eb1ba608fc9ed875d106a1e0ca0b8e5d834e37c2716c16d05062c360e581bc8f4306346f9479f96221c5e14d8b8a831b4fb4586818d0e2e1e7c11b93b11c511e7e9f68b0d031a057471c80eb1bae02ac9ed875710b21db498a4717961a05749f6818d01d2027437d86fd1c464d0438b86630cbe1a2471c80e90dfe1a6437d86a30b5217dc2a68e2f093e14f423b8377184106360ae80ab01d6027404a8e2d283e511c3d087710ee6212441a871d0e761e043a8879f1cba016c0d5818d1bba3984062808b001a0fec16793f09cbb02ac72e81ab2806398272ece0f0062000c01780ab28911e86a0f815d015605943d087570eba216441a87370f321d443c1943d00b600bc00180311cba512604e8091012a07fc102808b0326072c332864f0102197c6cc543d82ba06ac72ec53d1cc11e8605581650df638b411b82a7283e0b340ae80eb0f4206ac6ee8e61026214ec6d3810f1cb91e860558165288e507c0758dd5287a1e743d08849101e1cec3a98061082a022aa23d41f015603ac04a81a7161e1cdc39d885910921d5c3b8879d02ca50f46ee81ff039607340e28ddaa87b05740628131026603bca1e8e611b2a36c40ff944383963672a1ec51713e1507e716823702ba02ac9d88e731c222c3c39d88490ee24c5629e81649c5b03ac98a941f01564f6c3ab88591c5a1cdc5878e0f057e3842587c1a7006a016a586c0ab01d6510c5868de127b61d5c42c94410e6e511c02e4b0da88650f4a0f93ed0156025496f81a7035e2c340e28b0f27b61d6c42487b5053a0a0c7064b0f81d602540e280911b3e37746f68ddb042605b433c8def07ee186404592d70e9e4dfc0cb4b0da87a510c05592df034e03a4352869904c64fb40758dd501564b7c0d3809d0df64f6c3ae875b106a212471687510f6a0b2c104808b053a197c0928e1f161a1934587543da88603ac9f680ab1bae38ac9ed943d0eb6361c09888491b461ed46ce94491c42512e141829ca88703ac9f680ab2886375c71580c51c5250f46c381311b4636740e594491c420a0c705810f006a05ac71b81bd0f1a1e2c424885b0e761d6c3b7805d01de12a40b2544983964fbc7118e0b036200d40ff805b25f21e72a1ec0eb0266375a9f6c2af27da08dc153943d288708fca2093a32886511e01a8e12a88b4c3c030544381d6378406280e902be02ac04e8099012a1bfc37d805d0e6e216438a8757001a03bc1678467079a14a473d855105a60b6473b8e79071e0d7a9d1c09502ce05b49d1544181d203ac0af83770712510473c84851cf951061b4809d01320ddc1c08e791cee0b7c1af543f88ce14d4294543d855e4fb411b82a71c560a6c71480eb1bae1bfc37d813102c6368c5c8943b821e15429f6c2af015603a40758e2d1bae4f6c3ae88350ea2022c04e86a50d421a641fb93771c7a38e4331815d04c638ac58882b5273a0edc7118e3527da32442de4e2d81d638b498acdd50156069c96f4e2da83e38b405593db0eae216439b93151b16383c01881a700b5507e05581ab25bd4c569ed875d106a38b40559315283e4b7aa1cc5890cc5507e05581a7283e02540b381c9285304cc6c4541f8ea2022c3c1809d032e16243318e1f0ca24ffe6838125173d4c569ed875d106a1e3c3c1875101560274048816d0116065c2c4820f0cc6072c0df81bd27fe1944141815d1d0538b605580911c5a4f6c3ae88350ea21e0c3c793150356069c0d78e0f27de083c10b81cb1c1a38740b68679037e022c0cb86511c3d4c5605592de9c5b02ac96f80eb034e37521a4c3f30115068e1bb818b806e0172075c09502ae062c0758e2d1c7103ae0d183f5015e03ac1a49314a7cb1d4404541a381d64c540ab8e050156068c1a4c08b0e9e21243ad93e48347055ca1b8e9919220fcc74840eba62a062c0ab809d0132) (q (ReplayFast.packedGroup 6 0x390c735866b1d02505401583cd03ca39ec30c8976a82b06340758de1013206740cd85af046e094473c8dc308024c9a9fad377031a027432f871b0df60b2c4cb944927c203ac37e941527ea37bc72881e5258d4fd60c6809d01320254a2892cb0362515c0cd942b274200ac30c93f4a8af51440458751106a1edc11b82a0a82b3a0ca289415259551463268bfea89307cc0fa89aa932f1bec0c6809d26ee197c38d82cb289230049f082b503de265c7215449831a02749bb865f0e361bec1658c01056a3a0c1fb82b5259250560d88e12a6ef1bec37e93770d094d5e9ab8e9507f23a72a09ce7f02b6370aa05c0350362016c39d88490f3a0804a1681cd1c854dde0c686fb0dfa4af2963c2b5050628d295ed41d0d11194604592c90e9621643cc942d28290636075809d012a1bfc37d8651031a056495e865f0cca4b1c6eb8df31c5638e49bb80ab28160b2c71182b52632072c0e28e210a9a0a0c29e8b38a8174b1c6f980ab0ca238e49bb808b0e9621643f1809d257a197c33287831c764cf629e838b08594b1e04e92bd0cc616243288095267a4b1c70280ab2892502ca278e61056a4d040b3816d2825513e04e86630d421a643c185bd19220fc474c5449a58e4af432881ab035e39843c18ea2a817022c3a788490f02025491993452815504e0e48e4ca7db376c0b69232a65b0fec1ff932ca58f514404e92bd0cc6162496393ed015e48cc1fd83ff28254fb604a816702da4fb2963d451013a4af43318589012a1a8434c80ab258e170c2de83312892059c001816d03924c241fd9310a5cf4b9c3a552c78156514404e92bd0cc61624963816928930fd491952c78156514499e809d257a197c332944928ae513c04582b5258e0812a2bc09d0cc602541fd83ff28aa0ad49a0816702da072498454559cc616a472c5451813a4af432f86490356069c0d7945101560fd4a27d2bd0c92027432f94510e56513aa29cddd0f0637b2a28ce071bed513e04e92bd0cbe199433194491cc616a472c853d289b0ddc21654498f063872a0cc28317054cf604e92bd0cc616240c681590ca237ec9d18e7f01560fd491981ab035e39543c18e80a57b02bc0c681590ca2025499e8e3d1c123a0c75292bd01161d2c42c8777283239440e481c502ce072c70f81a7284700d40c2541981d637bc95e808b0e9a216c3c58091050605b49cfc1bd03964b0299ec0af031a056432880eb267a38e473f8deb273e3934141941907fa10046c6cd8d1d3150669cf8e4d02da027404a808b0e9a1d3c42d88490f161f340e186191d3232441e68e91059e0b842cd9417a8463a229cfc09d013202540e4802b02ce0f3470d8e99034e00d41fe9233011616242cd874b1d2221649f8533d815e06340ac86fb08065124165933d289a022c3a788490f9a4e7ca0b8df31c5638d4a278e22a82f5144a0c9416a8a31bec0ac82cb012a059c0b493a30392383c6fa8e49289f0ad42758be4a82f100c0458751106a20343a788490f021bec0ac82cb246606442cd823728a2513ca0b8e0309d61e7aa28c5890806027404c80951cf639e472184eb039200ac1b384670a45513ea0b82b5289e1e7aa0bc40317ca505ca27c4eb1cb5513637d818d02b20b2c20180eb012a375c6f08dd31bba376c0d582b50392059ca0b533d8df606340ac94490596100c075933d1bae37846e98ddd02da06ac15a9416a893100c05780eb013a0254a248d9f1bae51346ed92db0116186464883cd0e9e4b5c6f282cf05c221246f187cd28455136075809d013202540e493ef0056059c6c08dd50062069c04592330e9616242cd88591bca4fc639b93f0a893100c057808b0e96216439b94491be62c3c6f85449880602bc045874f10921f3499e939f0ea220d4406943d09d639249f781331b2550f629e851ea81339242758d02a73f027404a83af079a00ac16782e103923914710939f26114cf6057933ca73f166ca11533d812a02740c681590806022c3a888350f6e4e7c1e682cf19221d3c42487cd281237cc6fe837726795026328818d0df61bfc2a68095013a0564201808b0ea220d43db939f07920f3c648874b10b21f8ca048283285f14f45c854099cf214f41bb8426a73f3714159939f1cf50ace3738283053e2e2c1518b9f056613ac27484e50c2e183c71a8d53280f090411c92449b8b37146fd53eb8c322e1a6e2ce03050618642758b86831b06340758db50ca2373404a809d1b8a36f40e4802b079a37242758dbb1b72069c37f86fb1b6e153429e89e8a4674b440c94dc5831a19446e694071b7648cc04e8dc51ba2198c2c493eb03261e144078753285d4fae0d581af1b7e1e0c6e74dc5831a36ec3288dcd280e03ac6da8dc51b924e7e27593478c32341a6e2c09d012a32441e68dc7059e0b842cd8dc506e20d1c3e688490e9e022c0558db68ca306340ad8dbb28121942980cdd10d421a640e18b970f16170442d8c910e9a37241fe808a8f0702749f54651831a056c6dd923302ba370c6db80ab0d3202743508651056a36fc3c18dd10cc6197c2c48679032616f43c28c91101e37243a98e5d87e2022a3c1d23301561e0c3c2880f0ea60fdc045478383220a6c4cd4651831a056c6dd923301d636d40ae8dc31b6e02ac352869904c602743c181930b1219443318dbf1ba2166c6e38c911b920ff4045874d10b6) (ReplayFast.packedGroup 6 0x38649bbc08b034e00d4960c74f1c2b4be402f40eb815e03aa4cbcea508ee37420c6c03502d64f140e140eb831a03ac04e9377132e3794648943328ed36a69a38e7a9b3b371c7238e79018a355e1418126932f36744cb815d1aae4ddc6d48e1525823244a48939aa5830fdc74a4e159b5236749bb899702ba056c6ab809101161d2c3a6885910b61cdc3b1878b0fb24b045868c911c2a031409382831cf65104a3893b9800a017270acdc31b92362ca384b0d9cf20a0c5864da99b3a06349bb899702b64f846d48e149b3b02740c69377132e05749f094331c8e39e41418d9ca67b4c0c7204997a67a06344cb9377282a355c07593e101164ee4981815925b2022c3a6885b0fb2355ca4b94991922526c00480c528e23722a4dd499292e3244045874f10921d6c3a6885b0fb21d2c42c87371aae37040778467293651c4737549b813a0264167800506be0da402e5499a6ee39b2a4bc18d27c239029dcc751106a20343a6885b0fb21e2c3b193b902bd50f63a88835101a50f46fa53b9812202549dc92c1292239e46fd8c91026204cc73d8dab1b1e186402483bf079e020aa48c28317154b067048e8325820a0c0e58127000e06f29dccdf5291a393428f816327722f9299ec18d26ee5054395933ca9170a0ca2c541d9b9a13ac6e4541b9d4a13ac95d539d9ba20ff46e44d57824a355c6ce937707ee0fc495d4db190921c726d4d30907fa39426ced377031a4f8404e8663283a50cc7498e4707162c343c68849283652426abcda902b636c4092937701220254045874b0e9a1d3c42c885b10921cdc3b687630f161f643ad8e15161a32446ab8e092806380c6c58619077a07041e780790396021c6c14d57824613fc092815b02ba4ddc0c693e10dce04d409881331b3a03bc9ed8467086e08dc294853502ca355c9ce860f0c2e186473d8d5328914e760e1939d0006510402e4d57846e1b9c6ab8e8325764e7430d861328913676a458d9a961b37f409881331b5a36446ce8b0d1c2d38560c693e101161d3c424875b26ee02647238df51b7a4f6c7068237262606d40d085af1c9d36c69bb818d013a198ca198dfd28364c4c70b4da981d606349f09377282a510c6d4815f292e4b64045874d10b61e2c0928e151b623a4270ac125031a4f849bb9415288636a4a4b808b0e9e21243ad87cd0e9a216c3c584eb293232447018dc9026204cc6d78d931b3a072c70a54998246049437f86fb1b8e03bc28b854d1721525e4cb818d01d6057c9819377013a50cc73654918e7601826d4c18d26ee36a4a0ac09d1b8a5014748943728293716a1983f51d2136a60c693e126ee510c0ac946d0506022c3a5874d0ea2216442d88350fc61e2c3db933d1b523a447528db19c0a324409881331d3236c46ca86191b3a072c0e04da9a8da0a0c27592bb053e36a46fe8c911b8936a637f86fb0262058c5c8854b0212040c6d4533da6ee063404e865f283a50cc3328e911bfa4cf4749546d9cf239fc64884eb1cf5510e98484eb1c994dde1f993772922022a9bbd37728862e2aa0bc3cd28da0b8473b537782424ddc0ae9416a90711dc66c5417a6ee05644cb818d26060fcc045874f10921d6c6e080ef08ee39ca9bbd48307e6505c7418dfb026204cc0458dab1b1e1d346ce885b1c26072c38c878b26ed520e1f9808b29065242a4acb8b050636f472684770a45524e11b82a29c2b06f40e0816b1c3e386c30c8e14a9230fcca0b818d01d6027404c809528ee0f34a3682e11bc550f6a1e8e4ca91b37d40988da4a907510c1f9808b0e9a216c3c58763291a0a0c0938009000e06f40e58377290552360c693e107e6022c3a588590e6e0ddc7069489806a0172a21c18d27c20fcc045874d10b61e2c0929489291a000c01a8da11c1a3614a2181bca91f0f3c213548d87e64efaa45cdbd1afe36e46ce8b0d82d62c32a44c1331bea37c4a43c16b03aa06f2a42c4752489520e0c683f301161d4441a87b70e9e21243e68997012202641a394818b1251fe0d0820f046e0abc14e547d802a0672a3dc6a30a2a1a64198849f17162e04275947988ee3722a3bc18d27c203aca3acd9f28e74b6c6f754718c320f02a37c4eb0a4551b63a788490f9a0b3c0158371284e0d1a0d1c1a31bc551ae11b819aa82f0fcc04e865f0cca198c2c4818d283a0254a0b837701161cac3a7842910920f3c3e683c9068e0b6474d5417813a198c2c4809506f6505c3e88347059e0b641e68e02a8cb13ac5c55417813a198c2c4837b0e56197c3329465085a14d43e89416a8d3119ca33c0c501dd505e1a5834708ce0b642949416a8cb02741bd872b0cbe518e33294248eab1d5404554618a7a1272a2fd4031c0951769818e72a8b74be43f354598c322e7a95ec2972489362e14180090016049c1dc81c2932f03ac4cb8ddd031a4f8437e8df7026204cc6d38d8b03ca36724cbc18d013a1bec37e8997257a197aa2bc2831689514601a81b100b5265e075818d132e1c6c9f08dfb1bea51446e95417813a025474c8c91079a3a4416782e1282d51461418997031a4f8437e8df103ca07345235449848608ec922542b861e1612a0acc911d314fd60e99244a74b11dc9ba5377831a4f84721809d012a00d40b5800d037e0b3c30c93a4932f06349f0809d012a1bec37e93770cbe1c6c165899728924fd415a81fb1d06)))) (q (q (ReplayFast.packedGroup 6 0xddca128df29a9b02bc71e869919221a842e0940501161d4441a87b717360a8c32cc18f133513961598c9101d61a6435184e50cb24f84a218e43055a095c6de849f08ee04945c046599a9a19442728e83056602bc32c5253857e38a232cc06f039200ac1e583cf038a072c34c8c910d421704a02808b0e9621643a194ab29524fbc32c4e83a5b23a0a6a6c4e50566324432894051c8602bc9aa875b01d60ab411b930d1b7a4e4472046598df61bf43428125173e2e6c3258ba08b2738f474a8e651d1606ac01b837100bd13961598651015e494c9f0944300de139427484eb05ba024ca2042dda7c20ddca02808b0ea220d43db874b10b21f8c72886fb0dfa0b74150868527e238fa150c29f055e2d5c37d86fd042e1a042fb82a085bb4f841bb940501161d4c40788370ea220d43db874f10921f343a588590fc639446a686e70df61bf4140827b05ba16242c985970d2e211441f883305421a1471f866d1a8610a431586228543014c03781a1033a08dc01582a107960abc1e782170cca10a216ec65905ba195a929c6510d320acc64886a10b8201bca0286fb0dfa022c3a588590e86494ca4281c50392072c01583cb079e04945cf8b9b0c962e8434293ef295252ae018807aa953361c6c88d85294f0ddc2cd81a7269d5216328940501161d4c40788370e9e21243e686990566324435085c109ca13a437394431a9a38842cd8d391736195c140827b05bb189c1bb949b06960b74a42525380de03ac72881c50392072c01583cb1c3e0f3c929803500f636620cac08b0ea6203c41b874f10921e0491981950cae05c412086672489502e74e86a10d321704973d36517350ace27580af0ca23a7427284e9280a03ac1598e891c92022c3a6874f0ea2216c42488350f161d6c3c087b725ce501c73d82ad046e502aa03c28326ed4fc63368ba0a6ef1bfc37d854d285e380a973c0eb1c6a4b9c73d82ad055208dc3dd52e79c6a05b46a986e7050606f40e1829f054618b41498617280d3a260369305039238d400e802b02ce386404581a7006a1d2c91988590b124fc49b242b389d602bc328940501d6026c049841106623a24724808b0e9e1d4442488350f021edc159946d055a0aa411b87bb1c6a093473747bba59e06ac73782bf1cb50ace2758e9d0df61bf4141829f05460abc11b82b325ce1eec34052e7974219b410b8e5a856713ac1598e029d13025c32884eb280a4c1471a8e190116069c01a92e68ca319449bb806f192210241e483cd1d220f3c16782e11d120dc4a0a5497a5f21e32a0ac3f3015e197c33186650b1210a434e949aa6ef194474c83f126ee525c72686630b12194474c83f1015e5054a528e91286616a471c8ea302da06bc91954a587e20b64a4d549d8cc616241f880af01161d343a7885b10921d8c3c587cd0f02362ca4d8e91286616a471c94a51d45526e1bb8346a92f197c3328651015e03ac0369305038a072471c81cb003a027c70d820b034e4b2473053778ca24ddc74c547b90b216243cc949d0cb551de15f8e72a82b3a641f89430a817095c9ed941ca6ef19442068e9106ee0b64049809707e202bc09292f51c9a022c3a5874d0e9e216442d88490fc61e2c3e683470b12196c3328429079e0ed41e883d503823a246ca935d83964d7297ad3051c724ddc70d52c1a582022a975c85925c71f8c21452b3835648ca328c651024a03ac37f86fb0dfa4bd4a05865f0cc64b8c0378c9107920f3400f82e1013e0fb403e80b90d1217dc959837716ad4b8ea0586630cbe049432892f509d603ac37f86fb1cf6526c154941d018a4b8c975854d1c06232629e88c8a5c703ac15682370df61bf43448e5b0b5638d40b692e2a5d71cd415f92eaa817049432884eb081a1024746949b28f54bd627592f50cbe502c03783c929320f341e794152611502e0758e7b1c920aa405783f500da4c140e28e350412396c0d59384a5eb025c1f784091cf6392405793051c6a38640d393851cb64fbc6c981331c05194614c80eb0dfe1bf4a3b81b90ca201bc648840907920f3432f83cf003e0b3c1708665013e0fb405080b925ea385c6fe940b1cb11946a3b865109d60494a0e80af07ea022c3a5874d0e9e216442d88490fc61e2c3e68781292e197c33186650b12528c74694331c6a08fc0b68196a92f0fd404b809b292d52866c981e7258f0744963465180a20a6409280eb0dfe1bec37e9477037252840378c9108120f241e6809f0cbe198c1e782cf05c2028433283ed01721a242d592f51c5e37f472c83f503561942a50c4eb015e0fd4045874b0e9e216442487e30f9a1e04a50865f0cc619942c494a31d1a50cc2d48e351d3652960d79344a9470fd40578377085a145c1a554a189d602bc1fa808b0e9e21243e6874d10b61e2c0288097292f024c2068e8d06ee509ca4b81bca93f000402e542782ce002c0b68347284e38d2a4bc6ff0dfa072ca4b8081010e012c1f154978dfe1bf41f48d9300f22d9aa3bc4eb292e5264a3b9308a92f39241fa806d260a07249e28167292d52763328204a56751b470b8e59039a4acaa4dce7b272239baa4cc06d039200ac20483cca92f3a3471a8e19081a02bc1fa81a70cc61624919547787fe13aca3b93c59c9201b498280af278951de037840928830f241e683cf282b0b3c97ac0af06ee4bd29e2c3771c6a) (ReplayFast.packedGroup 6 0x526a2cbc535085905cea26864906623554045874d10b61f643c587630506502c324869906621a842e082830dce13b42738d8b0c320ef40e18b97038218e40b6817502e6165c6a592bca89b065437d86fd289a531ca668e9d081e532e32f86630b561a22a63d44d1aaa0a0ca638e351cb606ac4cd544d81161d2c42c87e3032a03aca6594cd1d3a103c32f852f0cca14d4a2654cd80a63554045874f10921f343a6885b0f161d8c3a588590fc60a0c0ca80eb1b160ddca529423068a16241e783b507aa119ca3e88cd038214cc0e58093081e02146cc54cb866206543508699298e3a7420794c98cbe198c33c85bca98f3554045874f10921f343a6885b0f161d8c3a588590fc60a0c0ca8d8b01d60ddca118345076a119c0e1853302da103c71e542386ee0d14a1f84269aab0654a1183af1aaa4944a4c83f3297b0fdc95d5251875e0fcc9844d55880e01bc1e6802b039203ac203852f0a6a01bc1e682e1059e0f241e783af261239146aa837124a1508ea5e83f7297a0654075808b0e961d3c3a88859109220d43f187cd0eb61edca1193e11c9250847239337081651a46de5421a7c20b646aa94211c7e19b41bb94bb885a50fc1a24d5581d63552a10c2d900a6024c1bb94a5068a162423385290a6a068421682372841508ea5e81952976048ca63819501161d3c424875b2846530e0758e2f266e102c6dd9469a8d214caa11c08b00da03ac37f86fb038a07240e5816729861d2c42c87771cb2385c0d59422a98f022c3a788490f021d2c42c87370662382c71a93651cb606ac0c994bf8006016a705c08b0766382c7114d558a66119c6aa4e0b80da1d2c42c8777038a07240e581671c1600d40d881848767022c3a788490f9a52fa091c06d0116065407593ef038a07240e58167024653141d98e8ca98b1bfc37d94c38816361629982b30a5d0ece3a6885b0e321d2c42c87431c2e364401a83b28247022c3a6885b0e32361401a94c11c6a0b6409154c18b36069c9194d858e9a216c38c8e191b0a0b640188122a977022c3a788490f9a03ac7248e21297e391c99b840b297636f2a5fc59b294952f60ca92d11d3a0fc4a3b808aa97714cc062823f08ce4dd2a5cc37700be00d470f54778e96216439b8e5100da4c1471e8b0f1c3d4b46075840f0a5e14d4a3b93e12866197c3318e47295a19942d592d11c9e1f241bd94b790b21f8c216547781d6103c3289477296b5174a5654b3835652c611f92dea95b0fcc1f88e8ca8ef03ac328840f01161d3c42487cd0f024b44a3b9493a87250baa3bc40f28bb1bec37e865f0cc616a4344542f9c5e391c72c806d039206ac0b38192a5a303ac207853308ce4f1416c8d5586ee0d12328c40f0b3314cc29786ff0d421a6437d865f0cc619e42de82b3890a1542158c0c5050308fc9ba41958ca20acc0ca8c911d220a0405785951cfe3a94158840102da09042cd85992465165605782831d4a165473086678df61bf433686851741165664885951d4a3a44200808b0e96216439b874f10921f3433380530ea220d43db87e31aaa526c2c494930341355603782cf079a024c15046679d4a3a442008e390b3619669dc8346850319441598ea5032a324474884011c9a02bc1404599835639822cacc9106ee3a42140cc911d2201bc1bb92f4832b0acc0ca80ab1c0908e62cd8b96832b19441598ea51d320ff40ca8e7f0472393430c8281056338e4a2e871a85030acc1208e6103562852120c0eb28ee0aa211cc0eb00da4c1471c81c9055a059c11b8e1b034e076e9688190832b19441598ea5032a4f84a458e4c832b19441598ea507fa022c3a6885b0f1638e40ca8e4d0c320a0c0b681c2832b0acc71c86511d4a0ff40458751106a1edc27384ed1aaa1b9c32c8e610356076c333819505460a7c5cf824104720ac430a9244832b199c140827b032a16642ca924483b701b4045874f10921e043a588590f323554373820525920ac40e581c702ce48cc0c88e1b0b32165411c81db24891966036874d10b61c643a588590e860acc9f781c5039236540e5816700620ecea5583b30247048c00642b3815e0aca272c66d295e1952159c651280a13941598659295a3a0c045874f10921f343a588590fc6049464886ff0df62e7ca1794af80de0ddca47864b295d523e1bb806f291d52be21684290a2e0f3c1a282cf079552b614180af03725014045874b0e9e216442487e30f9a52b4a578b9f192201bca0286fb0dfa1a145d0864b0cda39641bb948fa9360d2c1678517291e0f2aa57d40501161d4441a87b70df61bf47328685053e2e840fd899aa95b50140458753101e20dc3a888350f6e014ca5682a3053e08dc15794af0dfa195c3328217017207a410854ada80a022c3a888350f6e014c6488e9505460a7c11b82af295a52be2c481a0a95b022c3a788490f9a1d2c42c87e300de526ca5182cf0cca0f349d4c093042d19660578658a6ab4ea471446598ca2501432c8e8301161d2c42c87e30d320acc64886a10b821bfc37d812517362e7c3259355285f37f42a6942ea95339e41549485857e39b2a20c53d1bf9494e0758e2b24a60aa26a6c2370559196632882b309ca0a0c6a680af280a022c3a5875110b220d43f187b70cb20a8a9f8c2e101720fb232cc69919221a842e08b9b280a4fc432c8e2ea7e32e7c32593558b36)) (q (ReplayFast.packedGroup 6 0xf241e683cf059e10a49b1949aa98f0ddc1f9833102464ee4a4d93650b360f0471c8df30c965092a0cc6fb0dfe15340918ea51c1251dc29e9418a88b0cc41a2834b059e0b649a893651d39065619881230d421a640ca8e2b288a3a0ca60c5c1292b166c681544587e6102473d87d1294a16242c8865b0cf23a026d0cd8f27de390a0cac37707e65114045874b0e9a216442d87370ec6531c23394950136048c07586a50d32065407e825b0202017401a8da0a92b022c3a88835101a025c0919495132e4bd40e484771b72059ca608dbaa98f1d3c42487cd0e96216439b837707e6165aa42c74d0e9e216c42487630f9a05cc1a2544587e6022c204837707e60cc409180eb00ae1d343a7885b10921d8c3e68173068a526c23385890cb619e499883c3075630ca998d3310b2238e423b8dbaa6633a8c23b8dce8787026c3528699032a03f4084825a832b025c01380bf019207240938283291905ce091800905b2049c14193c4824702bc0b98123032a03ac299852f07865114a428e8307ee119c37f86fb298e0ab411b82570aa212149988dc6a98f05cc09183c3288a521474183f7298d521607586fb0dfa50cc32f86631cf216ac15494850d1151161e1819501d6048c297853302e61bfc37d94451d060fdca6394c90566532e37d86fd0d0a38bc72c81ab0cda2862a64c52f0a661bfc35286990df60aa41568551057e122412f54c78786065407581230a66119c0b994c39cf24cdc6e194bd818a52a6045931f01dd51160ca817302464cf41e192831cf2511464883f11cf54a0e07586fb0dfa0aa4156865f0cc60abc11b86650d1216242e185a928aa38bc0d59282a88b0f0c0ca80eb024614cc0b98e2b1cf239540d584851cfa0e24a22533d81d61662929c08b0e961d3c42c88490e6e1f342cbc05d000a0d1224ec6fb0dfa532a1e1d253032a03ac091852f0a6a14cc233817307e60ddc1e1869d1d061c6c72a866d09390f0e1bb83f324a6065407581230a5e14d4299846702e64cf4741808b0b2e0f0a99ec3770d39494e99e80eb032a048c29794270a66119c0b983f324a639ec156823704ae4cc46e4525382460654075853308ce0ddc1f992528d3b0fcc32f86630cca162434e535180de0f3299ec123032a03ac29984670a5e14d40b98331039e3a0c1bb933d07861004045469d86961a7421643c388020cc43a5874f10b221243f187cd084e0d141a583cf059e0f0c9b2533d86ee05cc1988123039e3a0c200819501d614cc233925385b21f441a2412382e6065437d86fd0816103c74181231cf2494c72c86850e3619b471781ab1431494e0758173032a102c09194a8973306ac507412382e606542078e83080e1bec37e812324a61a145cc871b1cf6395430c866d1a852e660ca840f0df61bf4929868502e63a0c091840708160fbc35086990b822e642cb808a9733396c71a936503562e622cbc74f10921f343a588590fc60ddc16c94a5068a166c2338e230a5219b42cb525382e606542039253267a39ec9818e6ea67b04940b98195081e3a0ca2c8122a4a705cc0ca840f1d06048c20383ef01d6022c3a788490f9a1e04929816d0b3652940cb8d4d1cf5048e0ca840f02e6048c99e93e10e36390a99ec195081e048c1bb81731d06101c20583ef012e4b9c0e281cb1c17382c72d8e3503564dea973c0571c7e38840d5859b26a1048e0b9812327c24cf4721412382e606542078e83080e102c1f786a10d32170409292e72902048c9f783b31c41520637f86fd00e20f541f48b66824705cc0ca840f1d06101c1f781231b1105ce05781729aab08fc6a8c61915691e26029809e8efb39449f78d98839f1a8434c94c882e706540758d55050605cc1d784070a5e5204a6181cf284e10ee37d86fd07ee532c95d41cf80de065420383cd05c232447428d5101d614bc29a82cf07920f3c1d785150dce38bca5e86490b3239640d5816d006e0e0402f87370e721cec42c885b10921df43c487c70fce064c0e181bd06020c0c21785570c5a073c27d85c5087552f61d794bca9870fcca40c19501d605cc203852f0a6a01bc1e682e1059e0f241e78c9101161d2c3a7885910921f8c3e694231d0a51a61c08426a84f01bc1e682e1003e0f2437e809f0172496a0b9cd5505060654075817307de0fcca138e8d266e51a4a1983f71d3951a66e482990d4a1a6471a8263289b08fc55c542787e205ca9cac2b5167d4d9e0308667a6ce05920b9cd55032a03ac045874f10921d6c0b9866729163a3499b840b28d23722333c17301161d3c424875b0e9621643f1819501d60b6c299846724924af4a61866705623a3499b8dc8a57b03ac29785350cc63a4c2d59394a49303ac16d853308ce519c9244e93a866197c3328679085a0e2c7494667832a3554045874f10921d6c3a6885b0f160a0ca61816d03860ed433352499d2a4cdc6e8466781161d2c42c87e301d60b6c29785350a66497421386650712197c75084851d290b6e205840f1d2905ce6aa808b0e9e21243e6874d10b60a0c0ca851501d61b9ca26948b1aa605cc299846706ee0d143c5800b05b6070c0de84ff052e183c92441739aaa022c3a6885b0f165134a45817300a619243a788490f9a0a0c1bb9427037a072c95e86671cb54af61bb809300a6022c3a888350f6e1d3c42487cd0e96216439b93b92902) (q (ReplayFast.packedGroup 6 0x203416e8123268e52449a7ce4d0816391a9a3d3e1267b2e2c28f931d850614f46fa42dd832a048c04582dd0e9a216c3ec931d1cfe3a0c2038e7b05b2504298ec00b032a022c3a888350f6e1d3c42487cd0e9a216c3c5876305ba024c0298123263a0a0c0938009000e526c0de8589039651fa98ed3e11c9a101c74fc751106a1edc3a788490f9a1d2c42c87e327c251dca108e4885bb0ddc0ca800b024603ac045874f10921f3416e931d1d3e39aa98ec51506621a64351849f2906370a16ec08b0e9a216c3b1874b10b21cdc198851508220ddc049812329aa1d4441a880d075e002c09185230a3e11c429b82dc9d3f014c128819b0342009c2c480fd08ce0d2a0cac00b27c2048c20681951d1f39e4a488e469d0b1bfc37d8d978a7a535a0cac19500164f847208e6b0483048ca4841958812103c045819500160ddc02981730b1206841288dfb1c0a36dc23b9484832b022c005837700a61d2c3a7885910921f8c3ad81730b12196c0d08665046e0944a1293db1b9905ce3a788490f9a1d3442d8763294a526c0b98e7a801703ac0ca800b07de0fcca648e888017002c0ca80eb29920902005c00b032a03ac15482bf0482531473642419b2e03ac15482af281e09026cbc0eb05520afc6fc400b8016065496c80eb05520afc6cb8e289c2f14f467d4d9781d60654156823705520afc2cd82b3034e3842159d31d0115002e0ca840d01d60aa415f8e6d032a03ac15482bf1c52103c0ca80eb05520afc739819506ee03ac156823701161d2c3a7885910921f8c3e687810566526c0058196856719242c485910cb6518c7034195832a0acc1f783f307ee0fc499e92ba85670acc7158195024603ac6cb8533267a119c74194c30d421a6419894c09b2f048c205840f080e39e47418e7b0b360b64a5294110f962de642d87d88567065407582b307de0fcc1fb83f10b324aea159c19501d61bfc37d8b790a6614bc15980eb0a66119c2cc808b0e9e21243e68d970e9a216c3ec874b10b21f8c39b852f0a6a38bc74a82b11b8e12247478389084e0f3c70b8e8d1c5b01bc1e44e1782464d8c1ea94711b224fbc7234d9786ee51125bcc1950246102c207840701161d2c3a6874f10b2216c42487e30fb21f345bc8e2f1c6a38f416c94c728452de6045874d10b61f643c5874b10b21d0c203840b012e048c5bc837705b63a3471683bf077618640028e8496f3022c3a6885b0fb21e2c3a588590e6e103c205840702462de47468e2d26c60eea5bcc08b0e9a216c3b1874b10b21cdc09194d501161d3c42487cd28ee166c9a794a5034e38620cac123032a2de47448d971c5639e402a8c911cf63a7c741808b0e961d343a7885910b6212439b87d90eb6504416780091c2e0da41c4835f1cfa119c24680ef1b853a7e32f86630cf216247408e1d87163872744c3f507e236326cbcb79032a048c0758d9701161d4441a880d268e5344648808b02463a241c48e9f29221d4441a880d0e9a216c3ec812329b13a7e1b4805501161d4441a880d02460b3c005836106be162423392330562069c2918e111d3e04246e64e898e9a216c3b1874b10b21cdc09193b91d125356141949fa93e049a744cc9100aa1d4441a880d0e9a216c3ec812301d651dca6a851f186614e4a6d8e89299e0eec20f8d08a9b74c2472583bb071e0f4472253478d421a6474a85c11a062e2c683893b0c960a0c68494cf1c8d365e09180eb039e197c3318055192219e42c494cf268e365ca488e209b2f048c075808b0e9a216c3ec8e1d07163a6c72783bb07aa0a0c6cb88c70172027a70ece1d29a7022c3a588590e6e017c0019232a68f00149a38e3b07164b12a67c06d038a5336105809ea68f002c9198e1d835e069c70e4b79832a048c04b83ef16f239e4648840d1cf63a0c045874b0e9a216442d87430fb2504400294cd268e390aa66d3ef038a363c0e583d500f55046a3883bb1c860f549f78d8e9c2f0014a08805e96f30fbc0ca8123299a022c3a6875110b620d43ec880d1c2e3244a698b79299e5244a6cc6ff0dfa535428f841b077631dc98493ef07d1535674c8e4d07764fbc1ea8d94a99f065409194cd07de022ca678e1701d61d3442d87630ea220d440694d316f20e241b48753101e20dc04d86ff0df60b3ca6a846706c6162432b842129af153467d54d587de0ac42918dcd1d3e12341e154cf8e9a216c3c58763257651dc6c594cea9a70fbca68ce390a3e14f46f94b798e9621643f183ef02461bec37e93b916f2533c6838c3306aa340c35e85570b1e192c68484290d0217f4300862b13e233fc68581a72485533e3a6885b0fb20fbc049809702464aec1dd83cf07a20f547458d990096020a5bccc910ea220d4406874d10b61f6409194cf28ee0a0c5a5835316f1533e1f780970246148c97a8e9928e239329dcc74b10b21cdc9dc4e17824638bc70b81a713e153361f78097081210347468e2f01161d2c3a6885910b61d0c3b1878b0fb238b41dd80051b163a1672393ef038a36440e5807a9c5b024c04b83cf07a20f547428d9127de012c7238e2d01094d8e002805f034e385a0cac1230d421a641988195039e17049b18e2b292a3a0a9b1c19507e64d8c04554c7a8e20f54a0cce2127de361a9b1c3f306ee0cc40e7874f10921f343a6885b0fb21d2c42c87e30e6e048ca0c94c700de) (ReplayFast.packedGroup 6 0x20d440693e100161bec37e82570d0a05cc0918b8908164d1c6d447bba57639449f98d8b1d1e1eea5c4ce951c8e19b41418b889d27048c0b9825700161bec37e8685078239b464880971d263a0c7158e7b0cda06ac68292c90c32072c0e28e429d27048c12b800b0df61bf434280971ca607240e2816703961c5c1208e3c8e2f022c3a788490f02048c0d592cb0e2e0642729c08b0e9a216c3ec878b0ec61d2c42c873700161bec37e82570d0a05cc091811f04824aec72893f31b16394c747cb89083a0eea736c2411d290f0600586fb0dfa095c34281231cca0f04005806d260a388c09181c91c1e059c0d392331a0e192c684425782e6002c0758e8f055a095c24e824d1cd9095e0058257250603ac1568237081a38bc0d5938501164e047234e8f82e6002c0918e9327c212742068e8e9d2705cc7498e9f00164af4a2e8e78a57b048ca48800b02e63a4c045874f10921e0474f945d29253a7e0058123012e10347178e790356022c3a5874f10b221243cc87811d3e162432d8665259208140e5879f038a08dc9678e469d3f38bc9a2942e9d27002c12bce59081a51720b9c00b02461a8434c86fb0dfa0cc40b9868504ae1c6c96c85c104825254711425782e63a4c9f081230016095a749c00b02e6048c04586fb0dfa1a141bb874b10b21cdc74f82411d2638f274fc3310d321a842e08e23292a39920b9c17306ee002c09186fb0dfa197c33186890bee30ca749c1ab00c1394e091949e832b39ec30c8d0482e7048c005819527c205cc38d82578df61bf434283c106ee022c3a5874d10b2216c39b87630f16095c3dd82831c17090474147bb8246049c5c48001000e017c0f981bc87834f8c5c542578df61bf43428e3f1ca209063368d0882e71024207819527c20ddc075817305520ab41578237049a095c12083770016022c3a788490f9a1d6c9b185931ce60f04a3c45939cc211dc6df4241866239347248dbd05b24c3423b87610fa60d120b9c409081e0654049809b012e0ddc00586fb0dfa1eec045874b02e621642c487e30cb651f43328689085a10a41e782411d320f540418d9484830ddc0918539048239f473d83d10b2639da3ddc409081e06549f083770016048c37d86fd1c86393472482d901161d340b9948510b6162423587d90cb6392c1dd868907a239142c9c39b18650656005819501d6022c2c9874f10921e043dd82ad25b208dc9c193548f7706542c983770372002c09187bb1c1652447154e0b81161d3442d87630e96216439b8123023e06aca69805f0b36000474193f3024d1eeea488e548b271bf4005809706ee065472981c5039207ac0e5802b01161d2c42c87370fc61eec2c98e0b1c7a06aca5c459386ee0cc41e583cf07ba10a433685929ca70cc49738e508f77388c70794a71cc90656207800b01d6065415682370f7638e473081ab01164e0474947bb9d3e03ac0ca82ad046e0aa4157840906ee002c045874f10921f343c08e5307821eec71a43c181161d3c42487cd0e9a216c3ec812305b252941e0858924934e3c0dd8b8a9ca7396c16c83451ca611dc9c88dbe9d3f06540058e93812e0ddc07582a9055e3a4c0e281cb0812022c3a788490f9a1e0474f938f259616240d594a51c693a7e07582ad046e025c7118e0f034e4ce2749ce3f1c4206ac04594d328f61d2a0cac40f012e0ddc0058123032a38e47308e7f03564bd47268d578506264a0cac40906ee002c0ca8d571c56395470981ab006a4b026abc64906ee002c09186e70df61bf49e2808b05b21d340b9948510b6162423a846b0fb2196c1e083bb0d12155c31585c30c3e20bc619886b0c02212c3688d0a832b1024049809706ee002c045874b02e621642c487e30cb619942148241079e38ac73d8e5507aa0f440d592c91b1e4d7473b400b81d6002c0ca83ef07e60fdc1f88e89257614bca1994271d192d2e0458b790e99165629e892e832b065400580eb260506560ca800b01d61654045874b0e9e216442487e30eb62d2c6ab8e931cfe531473c4e93a7c2048c0758da90a6614bc92494271d260a0c5c38619298a3a32749c4671c8e124ca338dbc9b533a447268ea519220a0c9f58e989aaf50cc95e8e909697002c2ca808b0e9621643f193e102462d2c99e8da896970654005943328823a4a2cac19500164f8409180eb06ee503c5a5808b0e9a216c3ec85951c863a0c73f93b90a5e509c73d45958e9e21243e6874d10b61f643b1800b27c2048c07585950a6614bc2339427068a3a7c0048d568b2b048c7528e4d0b2a4ee474c4b4b86ee0cc400593e10cbe19e4a0b8b4b1cfd505e1bb80eb0a6614bc23385350d392d2e09180571c9a52741418b4b1d31503e0ca800b27c2014c091940f01161d3442d87d9267a390c74193b91cf601bca0b533d8ea220d4406800b27c2048c99e540f8246503ca088dfaa8430f5447f54118a2a3a12a07c00b032a198c2c4865f0cf219949f083770662048c02b94611bea022c14181731697231c5a583c9079a0c1c1d34195801603ac0ca9303855a4c0c11b825701161d3c424875b27b63702736c40d1cd94ee616c9470a6c70d1400482d901e6372266ac47701dd0b7635186990662127c37d86ff0a9a37d46de853d08ee33520cac2dd00164f840ca812326c636a67218e791d0632446d4536380164f840458751106a))))) (q (q (q (ReplayFast.packedGroup 6 0x8dc9994e8b8b124f8400580af07de367c20885af06aa3a2c045874b0ea621644078737106e3a3c30c8e9b0cd2195a747c0af1b663a9c01994349d171bec37e86811ca2393c334838b18a139b613c85991cd9340604b800b1b3e03ac16d94c5080e340430c8e8c9cdb02bc1f7809701d61964966812f004e02fc0e48e53192238bc6e3823f0e45394e1f7800b1b3e3524045874f10921d6c70e86191c6a2e246e44e1d9ba22e2471e4d4987de38846de823f01164c7c9bc4659815e0fbc04b800b1b3e37946f78c9125b6379c9f781c51baa36040e5808b006a0f549af807a85030ddc05783ef13da36bc01992c484f3166413c81230136025c075812f004e06742c48377015e0fbc045874b0e9e216442487370f9a1962091c09701d604bc01381c9017e4b34352869904c60a0420381228c2f18646de4123815e0fbc0058d9f0c2e11d4045874f10921d6c091859b1ba22e2611f80ec8c2f0cc434c86a10b8202bc1f789ed1c6a14de13f8dc885034b34352869904c60cc435085c1012e03ac09780bf00520ddc05783ef0016367c20883cb079e14dc140808b0e9621643f18429084e14f4681864b1c1114de19886990d4217047528e391b9a166c13f428186ee02bc0058d9f01161d2c3a7885910921f8c3e68427295e145c6e882811c7911d6728859b1c410a867108dbd04ff08fc592427986ee02bc1f780930016367c3738d491bde2e249f08ddb25b6185c30784071bd6022c3a5874f0ea2216442488350fc61f343db880d295e0a8428f852304f209fc29b847188ea11c49224b89801637bc1bb8331015e0fbc6cf86a10d3217046eb859b1c3a4b6c2038b891a05387600593ef1baa36040d393589713002c6f78dd70b360cc405783ef082237ac045874b0e9e216442487e30f9a523a2ccc00b01d62e2470e8599001603ac7318e531d16073c73694c51d113a2e32f800b01d6014ca1987890e6a3794105812a9cdb387432f86790cc616242cc80af001603ac3528699039e0154a6787350e2e098c9668dd71bda06bc9f64e538cbe02bc19883f306ee073ca0b8e529cc71bfc37e806b00d201bc6c083e92842379a729c00b00a6199405780eb0f121cd4105812b1bd651846e94e1d9c3a002c20683ef0136025c05780eb1bca4b34097808b1b8e02fc3a788490eb603b4736823f1c5d3876005840f081a10242cc86990d4638746f38e99259a372424f94829c3b38741f7809b012e02bc0758e53025e009c0ce858913d9394e1bb800b07de02bc4f6808b0b121d2c32d88590cf21cdc6f693cb1baa06d402f4e1d8016103c20483ef012e02bc0758e53081e0fbc70e92cd05b20ddc05789ed011616243a7865b109219e43e693310689387600583ef015e375c4f685890b22196c616c6791bd9166600580eb0b322e269768de08b3302bc616800b01d62e242cc943325da37922ccc0af185a073c6488b890cbe19e4331858901d61664744808b0e9621643f18e631c6a387474d4e638cf2199405786490016367c1da925d08520e2c751853d1c0d2e260578c2d0cbe1994331858900160fcc1bb941701162e243a5874f10b221243f187cd294610a46f58e99079e01ac1e44c2d881e103420483ef0136025c045874f10921d6c6168e631cdb002c0758de5259a04bc6e38027017e51ac0764e63801603ac5c48de71d324b340978dc9017e3352616cc2d07de022c3a6885b0e32103420480971cae002c6cf80eb1bca38bc746812f02da0ee405f80cb001a00cc6d64e578016103c20483ef012e03ac5c48e539bce3a6471a92cd025e372405f8e0f847e4e92616c00b01d630b49f092ed1bb5382e02e83451b534bdc39b4d57801603ac6f08e4300d64cea616c0af01d630b40e786630cbe015419885890b52533c9848e211c9e0fc470e4c2d815e025c204840d1a0230b41f78b889a03002c0758de52676391a616c00b01d6379c99d8e489713002c6cf83b506ee27b404585890e96196c42c866525c527b63e894a4801702bc00547bb9c563a0c35086990b8239e42cd8d008e370ad459b47178f3e2f921e0c2b517c9095e99a8e6482e70fbca4c94b482474df471e400b8016048c07586a50d3205cc1f783f307ee0fc474492bb08764a0c98383c119224cdc73d8e3504ae4b421e0c3f707e60fc495d81231c5e39e474681ab2932355c928425784c637240cac283047e2ac20b9c00b02461bec37e82570d0a065438d92d902e619b44f681ab26a905ce0b9800b04ae065438d92d929961bec37e86851c46022c075874d0e9e216c42487d90f020f0471f806d03920ab47078167046e069c0c843c19922396c091861928e20efc4f58d0505a606bc20e8e571cc60e44616419580161bec37e82570d0a048c1e0824104ae1c5c9f0812302e6002c37d86fd0d0a0f040ca808b0e9a216c3ec878b0ec61d2c42c8737023e1eea38bc2570782002c37d86fd0d0a048c70582570782002c37d86fd0d0a048c1208da900da095c045874b10b21cdc091817300161bec37e8685078239b402a8b89257638f40d5871700be0da41c483811d423a2c16f835f08ce12341588dd08e2f022c3a6885b0fb2048c0178005000600c41dd87171b320f3c0e580889b53394c1e04b898782002c37d86fd04ae1a140b981231d264f845c481959d0639e4721866d192206525c4c08b0ea2) (ReplayFast.packedGroup 6 0x391c7268df509d614f428e846708d6048e1e18e4a81d7103c0e7400b8c2e03ac09180af049a185c13c81a31922048c0058dd71bca37740d582a125b210042cd938527d909e630b812304f203ac126c2ad049a002c6ef427982461a9434c8279079a4b344d8843ba7aa4e5c15f825e879b02ac0058dd284f3185c0d1800b1bba379c6eb83f10e4d068e091800b01d61a9434c82a9055a0afc9d5825e8247002c07582790246378472a806b025e26c401481a31cf632441e683cb1cf20fbc20483cf09ca3a0a0d1c00b02464eb46f0806b01d604bc05f801b004e09e44d88d9f034638ac9f08e430c323a0c1408e928693103c24e428187de0fe4a198e78834709e40918e5500164eb46f0806b01d604bc0658dab13621c7c39b88590eae1d2c05f808b01de0fbc1fd84670a6639fa091c2790502048c1a48c9100de0ebc00580eb0d321bec37e86a303464aec9838de5015a4b340978029079a0f2c1f78407079e022c3428d8d093e1d2c336824110b233cc3f185170855068e07581a325da10ea272c08b0e9621643f183770cda10a221dc00b01d637746da8def015a1004045874b0e9e1d4c42c8849101e1f8c3e6883708764d4416782e11bc60dc41a2846708ee14cc6f541a380164b346ee8def015a1004045874b0e9e1d4c42c8849101e1cdc3f187cd106e10ec9a882e1034510ee0058def0802377405686fb0dfa101c3428deb09ca09021a4c4090939048e13c828119220ebc0058123260e379471780ad259a3522091c27905020a8403780eb069204bc014812307990ece23b8b0486930a841d7800b1bde37746eb92d7080202b40d593ed001637bc20083af25ae0ecc6eb42a19922002c075840926a200a417092b11bc637746f28dd7006e0dc405681ab00be1cdc42c874b06910a06140879f27c2196403580eb025e02fc013827913624b3415089ed1b922e6404583ef08752e660298e8e93db0a043cf93e10cb201ac075812f019602fc014802704f226c4966800b1b3e0f241508e5d0016367c9f0859300a61d3c424875b13da1864a35937893db1d3c424875b0e96216439b80531b663a54019805b00ba03bc0db836908ce3a9c2d783628f3f0a0413c86170f3d265e11f8db88f3f002c6f78ddd1bce375c1fe80ad0e4f022c3a588590e6e02b40058b0f1ba90a8614082a127c2196430bc0eb25d9164e30b8dd08793396c71f86191cc90a8613c8281079201ac075812f017e009c34c92cd13620cc435187270b320a0413c83c900d64b344d880eb025e009c05f872706624d5c045874f10921d6c4f6828104f20f24966806b01d604bc05f86a50d32098c4d8833126ae0a842c99399039606ac19886990d4217044cb92cb0b362e6c14d82b28b2750046df859326e90a861e4806b259a26c4075812f004e02fc393833126ae1e7c1508d011cb605b49b292b28e4f072472943c986621a6435085c1001637bc6eb859b00162e646ee43b380da07240b3819306ee1c9a140c279050212741d9828104f20f2496689b10df61bf4331865f0d12170c2d494551c5e3526a598dc68793002ca2e8de487670a0413c849d05020ecc96682790d4a1a6413183c8936302ac0568df68f3f0b641fc806b01d604bc05f92cd01161d2c3a6874f10b2216c42487370e321d6c3c0879f136227b66dd937301dd26c603580eb025e032c05f92cd02da00340198da71b3606ac11f92ce8f3f01ac075812f019638fc6d2871f1c410f2603580eb025e006c96683310d321a8c331809f0b1202841e485998a6639b429743c986621a64351849f0792396c71a8dc91d3206ac23b823f13010f261fc89ec87670a0413c800b1bce127413c800b1bba002c6eb81ab05b20cc40058d9f0d421a64331865f0b7a17dc1bb9415076a26c2140c27901d6025c04d83ef081a02bc1d992cd025e009c05f80cb050239646e38dad01161d2c3a7885910921cdc3ad871f01da51ac7174281812e03ac1d9812f004e032c04d83c9033a162414043c9812e03ac13c83b3025e032c05783ef01161d2c42c87370792396c71a871f1b5d0f2616c83ef04f2002c20780af012e03ac1d9812f004e072496680bf01963524045874f10921f34352869904c6367c1bb82811cae0d142c4879f2492164a1d9c00b081e02bc20683ef1bce37ac6f289ed06ee0b6404585890e961d3c32d8859109219943f187cd085a0d1429c84771bd236d40848dde84f3002c6cf80eb0b3209e46f08e8300d604bc9c980290766186473d8c91079a39e41f780af277d0ece6ab82798b3203ac37f86fd04f20ecc9f092ed0cb201bc1e483cd27e21e221d9c279001603ac1d98e1d00de32441e68de5005204ba70ec3b30b3209e407592ed1d3d340603580eb025e02fc9668ea51c3a50143ae88350ea234040454e9f8016367c0758de51bde375c6f3865900aa0ff49f794cf1baa36040b481a7014648cc745c64b143139b6263849a8767166413c800b01d60ecc1d7806f079a00a416782e12562378c6f792d706e21004a188346932f01ac075812f017e4b346e889971c7a08fc9ba8d01815638221d9c59901d64bb4057833126ae002c6f78dd70766379a32cc00b28e90a8634c86a10662170423a82a084f30fbc04d80970b3203ac05782791a0239b432c92cd025e009c05f80cb033a3a2c6488dc71d27022c747c19b0e9e)) (q (ReplayFast.packedGroup 6 0x6569ab81948e4303ac9ab802f00da07140e593ef032a165607f8d7c820f1a6435085c1001635946bd8d6f0a5a5252075c02f00da07249f7800b0dfe1a9434c86fd0d460fa42ca840f081a03ac6f58de51bc2379c6af8dd71b02041c1ea82631b6a127c11f847715b503ae0178595081a103c37e86ff27de0fa403681c90372002c34c86a301d635b473d8da11cfe39e408383d509d6370c24f859988ee31922cac06d03920074a67865e81d700bc03681c5039607249f780eb295a065408385951c6a37247468d931d3208fc062847701524dd22cac0eb0d321a9413193ef00da07240b381c5039606e41d980c50b2a13ac38b8b11277608fc6d18139283116567488e1b1b2a0ee616c803907aa02a403d800d1b621d1a1d9c6fd0dfe0fa4a0e8d7f07aa31da0cac00b024635d2083c027003a1a9434c86a3020a096c08380fc8247002c6b18d5900720f5405480f3a7d201ea017c6ff0df6048c0ca8651076616640178e7b1d0618640798d8505b70cc4a3689b081e7102c2ca402f8d4a1a641318283005e38d4a268dc8805f1a9434c826306620a0c29180bb005e27b411f948b1ba101ce275941d047e38e2017c28311422ac455a83b709d6164c30c83b9018a38f475282db02da14cc23382b101e61d7441a87210f1e00340de802f00e6072c0408d988b330ecc0ca86510d32048c00586a30b3235b473d8e830c321eec2758e7f1cd6044424d93ce8b331a640ca86a10b820ecc32886a50246098c14185991c6a372474e9365047e2aca2ccc3b3032a194435286990246098c46487270d321a8c2cc4239847e371c6e8859304711c9e1418727170e2ac430c89db1c791c9e14185230e4e276c4f6d48b1c79276e0b6823f1b8e36dc6e885930b3602cc98047278126026c34c86a10b821bfc37e8ab5156618641da8e3d1d2a2ab42c883e907c63a9c02192548a47002c6b28d5d1aaa35ea1d9c1950ca21a9434c812304c6390c7108dbd047e068c19894c5076511d61f1839300cd0ecea218b1083471a8434c8e470b8211d459241958d4a1a64091826300161bfc37e8195279237846f38d5f1bae36d402780bb047e068c206809f00d2148c73141a39bae36d411f86990d4603ac6f2849f076637aa0cac12303461c9c02a8331081a53140ca49018506234a0cac6a50d32098c37f86fd032a02ec04f806907d2240473d946d2842363a480c2831142231c46688c1283a0ed411f8e348e4f1a9434c82630d46073c07583ef093e1c9c73d8e2b1cf239fc6e182d908ee13ac57d89db031e0d3415087d08e4f03ac0e7828307de2e2ca0e8727018a38d47468e9909ca383a393c3ef09d6507471c8e05018a08fc0598722832b1a9434c8263001635946ae8d6d0a5a06520d1c6a50d32098c00586ff0dfa359c7218e491c4236f402780bb047e068c206809f00d222dc457852387d20ed445341a39b7a1a6435180eb1c8e127c726847709d62bea091c123034619442918727266e0cc44808e7b28da3a0c30c89b19cfe37ec37f86fb0a9a14f467c4901a66e0cc432882831202522c9bb8d8c92034cdc198941b29211c9e34c86a10b8224043938e7a92030a0ca0586ff0df62324297853309121542464c28328b210047524651a8e64f22291c1230346148c328879f820a39ba328c69903461a840918595266e170432887279c5639e4741859b0c3219663dd8125172d1946141948b07de024c71e8e0902da02cc045874d10b61e2c9cf45958b2a39eca038e988b2b1bec37f854d0b2a39fca458ea48b2b13aca488dfb1d0614f430c8cf88a47002c35086991aca35b46ba8d7b050618645c3852d266e170411c8d6e8347014400586ff0df61bf429193c91bce357c6e980bb0166068c0e7809f266e01a4731854d1bd60fa41da853d1201148e0918523039e4cdc2ca8617801635dc0828e728b2b1bec37f93370a9a0cc4028800b0b2a14b4a3684eb01760a0c70188c9013d165637d86ff266e1534028800b17160a0c6b68dfb017614f4497809e8a47048c20781a30542139420080b31c0913960598e0288030a0ca324107820e1252150c0b31bf509e600580b31ac1093635086991c8e170423a9408824739241268e5107fa376c6fa812304f239441fe874f10921f3415093370a66391c23382d908ea0d32150ce5107fa3934275943c824737d47248e5107fa048c13cc0b30115048e72883fd0016359c3a788490f9a048c9a782d908ea0d1c1b981071c95048e3a88835101a1d3442d87631bea0ff472184eb0a46147c233853b024509360058d670176376c72480510dfe1bec6fa80b30346194404f854d1c9a13ac2ca41a3881a103c1f7809301161d2c42c87e303460934150823704f24f246f08de71ba637ac38b853d076a10ac3328216879b13ac739427987de1034045874d10b61e2c3b1874b10b21f8c2078093042e083c3328679039609e41418dfb1cfe39e474083c386ea5092150c3ef081a022c3a788490f02024c1508dd71bca05b40cb8591185a085a150c3ef01161d3c42487810e9a216c3c58763081a103c0498217041e19e40e58279050638ac73c8e8102da16440cb4279837a001c0b681271c6a13ac71c424d8df6103c00582c904f2002c126800b050604142968b8a84f304146af424d820a35b20d1c751106a20343a6885b0ec60fbc7218e491bb6) (q (ReplayFast.packedGroup 6 0x5b4045874d10b61e2c0de81cd1ac500be017809501d637846f381230ca237bc9f781c507fa37546c081cb00720f5407980a51ba5048e6eb8de7013a02540f6866328a616241f8812327de07246ea8d8102ce0b6a091cde707e2027433185891bae048c0598dd28247376c0b6800b1abe022c3a78ddf10921e040828197047e36d2075c02f012a002c07581231ada38ac9d181a31d064e6c0af8e431b4207247098b0b1d02163c16dc1a9015248ca0afc02f024603ac7158e7b03463a0c30c82db0d32057ca01939b2746002c6b6809d0122026404a86ff0d421bf4150808b0e9a216c3c581bf039611d4021808515c60f8c2dc82df07260d8223ac1331b1d0b6e0ad82da8347048c73d83f1005e027433185890f063a0471593a3054248cc0d48e12832b010c0488099012a1bfc37e8474824703ac017809500161a9434c81231aea38d40ca82631b9208fca0f8e4903922c2c3938e9a832b048c005879f1ae9048e0178095032a072401581c503961bfc9f781b90d4a1a642918263091a03ac04e80990d421bec37e812307d22c2c34085b90b020d841cb86dd03462c843908617047e5204a0c4721824a35f49dd871683471bec37e86811b323a9c1ea8c82832b00bc0ca86a50d32148c131848d034603aa1aac61927f9068e1aa8091013209fc0218ae305620a0ca2c86a10d3216e437d86fd0d021bfc71e8dd11d4e08fc55981a3156e0f8c2e7839315551236075802f013a1a9434c87830cbe19943908e351d3612341318dc9047e1c9e70c81a913151236198809d0132056c70184e51d323a24045874b10b21f8ca12836906fe0e1c7438e9705be12341af4721805e027432f866301d6024404c809500161bfc35286990df61bf429182630e424fbc0e281c907d2082400a87170ea61df43d08d6500ce1c9c71447a1847e185a3bec717024a068a3a9c4eb013a198c2c487831c363654039944f1c723a8c0d480a905651c8635286990a46098c01780eb0122026404a800b0dfe1bf40ca827f05620a0c3908d65008611d623a80828e43027433180910132002c37f86fb0e4208fc6ae8dc10086019c393c11106ae4f32390c16d013a198c2c486ff0dfa068c55a8ab1032e0f8c1db87850096203c3a9808b04f20e4c92c42b18122026400586ff0df6359c6fa8e211b7a010c1f880b30562119c29480670cb313742a8427f8dfe1bf41f485950506068c30b823f04fd185e3d08db68b2b50a46fa4195832a148e29193ef0b2a002c29bcd5902663582291c02f02b603ac1988523050651940ad86168a471bec37f854d1bea510c70b8e4c877336540998e04849b1bec37f854d001614b46bb8d61047314f45c141a3956a2ac41da8aac81d700bc04e81cf26ae03ac73d8e2b1d0639e49d182d90b36068c6e180c5047218646d08e130072003438c885b0e9a1f2c045933f014a517a11cc6991c5602740e78e831cf2166c35085c10cb1068e04e81cf1d0603a4a098dfb09d61eec30c81331b41041e0d4923281d71a64017809d039e1a842e086a501d638d474e9365020e098c29b41078dfe1bec0ad8e030a9a3a6429e8d1a81d700bc04e81cf0d321a842e086a5020e098c075807127de09340d182392916506211cc23f04720a0c6de41a383460ece1418d5086ab002c6b382830a45093634c86a10b824d5c00586ff0dfa35ec71e8dd11d2a38249f9823f018a02cc55a8ab115664dd41da8591067a2ab47538aab073e0f8a075c6990d42170437f86fd07d203ac126827f985a361a126c6fd0dfe0fa45cc8b970e4d03ae71e8dd11b3203ac11f83d505062ab20cac15f005d041e017809d039e1a9434c86fb02b6041c4648195020a096c164871709d638149f781331b2906561268e4c81d71df40998e08805f002c37f86fd005e01b49f781c9002a007407581951bce357c6eb8def1b0202ec04f827f16160d541f48ded07aa163c649427f832a03ac6f78dd71bc21a9435086990b8237942cd83b304c609fc6da43b3832a002c6af81051bbd0656075802f00da072400586fb0dfa06546b68e8307660cc4a628b0b28da1a0474086691a110ece01781b9032a3684709803901d64e6c73d806d0392059c73c82d90766370c062800d0e32216c3a680a901150ece0058d6d005e4fbc2ca419581d600bc03681c9003a00540e281cb27de06e435286990df61bf40ca8331298a1c8405d83b9013e098c1aa8b0b0d020ecc74d8e351d3a19a42c78d3c87671bec37e86810dfe0fa41d989db164201cc11f8d090cd238ea590c7271652192c59549db9c7a08fc4ed4b0b8176007400a8ae38732019a1aac0bb06aa019a4edc77d28360f5456e47218016048c6ba43b9805e01b40e4801d032a009c00a86a50d3202ec082809f04b603f41a980668247002c6bd83fd02450656075802f27de1bfc35286a10d321bf49ab85c10e42098c0ca851507d20ee46a98e351b923a749b28d93047e2c2c5908ab315c602a413d82b1086e492a1dcc6fd0dfe4fbc1f4806d038a072c0e486990d4217040b381b90772276c5cc9419185b04cc6f94b998dfa1bfc1f4823f1afe371c1ea859b1925276e9f781b90e4e2e5c4ed94188e4f1c9c5854b978b3636444edc3d515cd1c9e59083b515c50ee66e8877d1c3e3a5406283b8832b00bc03681c9003a4fbc0e281cb01d6065405d8411013d) (ReplayFast.packedGroup 6 0x39347518e9105064f641ba81c1000e10a41da812684a34f84275871704a236745c5828305b905ce12d824d02e5096e1f783f91b8909369f080b31bea10047024239881a50ca0b9c0bb011605cc332867904121a8437e858101161d4441a87b70e9e21243e6874d10b61e2c3b1874b10b21f8c37d86ff0a9a4f840e2824d09d608e44c9931d13d109369f080531c9a3a8c1418d8b28fe16242da8e9106ea0d1a11cc4eb04720a0c0b581bd03062e1211ccdf51c9e14f4a1285e319ed07167068e1b1be20a0c275823882e71d3442d878b0e9621643f186fb059202ec9f080530dfa197c1098097039607a4021806704d60da40cd808302ce0f3c9ec8df51c9a14f421340738016359c141824c805f01cc6f3802f1bc2377437d82cb1ba60ad40e2825b1bde05cc6ee425b9bc2375c9e4825b076e0f0212dc25b0162022c3a888350f6e1d2c42c8799056a50b498c81cb04f64b546ed427b835a37b40058d5f009e4f240dd81d1053a2d046c0818f016e28ec59e425b881e199432f41c5805e01cc6f08ddd1ba602c46f5932d01161d2c42c876d056a37ac6e980b1262901ce039802f1cf6096c9cd8e551bf602c47158e830df60b2c37e86850cda09ec03681c503964ed4964427b8162022c3a6885b0f16390c0b68619037e4f44508425b84ae103c6fd86fb001635b402786fd04b60244331865f0d1228ec23a425b8dfe1bec30b42579bf639fc2758e8483470a0c1aa415f88161702075c64b1a0501ce01786fb059601cc72d8e03056a057a039c0eb012a1bec01782cb00e61a9434c81a302b6098c12b81c504b637cc6fb8db71be208fc0d2898a84b7072c352869904c61c5c27384ed0dce096c15a80b127420edc15886150c1a0ecc6a58dbb1586512413d8b4487674b2c0d2899715850ac671e8e1f034a4b2a12dc6a50d32098c71194011572049438b42578d4a1a6413186fb0596095c12d8df31bea38246db823f0765096e38b82b501624e841db859301161d4441a87b704b61864710823f1585096e71e8e51047e512a12bc3c927c64ff20d1c6fb005e0b2c00581a30e4e35a2120cb37167e13ac30c8ea481d700bc03980eb1cb63a7470182b504ae1e0a0afcbe5024a2d12075c6fb005e0b2c03980eb02be09046f98e09288e01b40e281cb016a19b46f881a52591090615a82411c7a05ce37d86fd0d0a05ca120c2b50482095e03681c503964c6a120c2b500da07140e592c3034a387a0d1c02f00e61bec16586ff0dfa1a142a681a31c123814275824083471bec37e8685056a05cc0d18ea482bf1bec165800b0dfe35a471182571cca057c730825b008602dc30b800b1ad2013c2058e5907720b642cd874f10921f340338369068d096e03686fd03d607120afc6a50d321c82075c6fb005e0b2c03986fd01d6048c0af868504fe0a0c12d874d10b61e2c158816d13d90ac605b804300d21bfc37e81bd0386072c30c80851c120f8c15a9257168219c4753427f9ca237d415a81738cda30020afc02f00e61bec16580eb0dfa079c2ca89db005e01cc075859502da057c42d874d0771057e141878b291606f40e88d988247002c6bd8d671ac21864141939481d70f249f18b9e80e703ac03681c5039600bc0398e351cb6386470181a5056a02c40b992ca80e71bec01786fd01d601b40e48167003a00540398091013a198c32f81230f42002c6b28d6126d24db415a93408247007400a800b0df61bf43d08d6880e71bf403681c5039207ac0b3801d0396002c0b98073081e027c05b82b11ad101ce37d82cb0dfe057c158854d00e637cc13f8e3880e70ee43a788490f021bec16586a50d32048c131871709d601cc70d81a50321048e1dc874f10921e043a588590f321df42c4865b0cca1eec275810502451eee7028e1b01620694a16477d832606940828e108563002c6b28d6126d24db415a92ca82bf1bfc37d8df71cc213ac6cb40eb805e03ac0af8e351c9205b472d800b1aea027432f86630122026437d82cb1c060ad4058877d268228ec0d68e9a82bf03ac04e865f0cc6024404c802f0d4a1a6437d86fd059623240ad826302be0ac414187bb001635946b48d611aba0ad411f8aa89477010c3cf42b182b60ac20afc6a50d3203ac04c8091013a198c32f88c902b6057a4edcdf3258e361a464c6fb005e0b2c37e85230e361eee02187a18d121e7e2fb806681d700bc07587839c920a0c72d86fb0596380c15a8b448efb392472d86fd29411d4e0f280848e4f1a9434c8e610e4313ac0918717020a098a38dc6fd03ce1654141871b0e4213ac70292c71b291c8659b8a3b056a07446c1471ba64a37da291c00b1ace35a46b0852d05061c6a075c0eb1c420a0c0178e230dfe1bec1658df3056a2cdc27587211c71096e1f8937082471a9434c86fb04b60b1c38b40eb805e03ac37f86fb0596048c2918721881e185e2978533098e1542291c0b705b60a0c0b683b90e9a216c3c581bd091b072c9ad43b987e2022c05a80b31bed0b6e37d86ff0a9a38fc6fa8e4d04ff0ad40d1c4eb0a7a2f7a091c6fb005e0b2c37f86a50d321bf41f48123081e14bc29985510912057e131827e82471bf40f386ff0df615340918283077213ac5ae8b83166e28ec03c81631b05048e37d86ff0a9a38fc6c48df51c9a0f5415a853d176903ae0058d651ace35a405a83f10506)))) (q (q (ReplayFast.packedGroup 6 0x2b8c1d0839f022e0bc4065802c820f02ec02792cd0dfa08640f4932b0086045c03384e1020d093603593bc820f010c128824d1c6a39242728e9d1c323a6c0b683f70b1e041a126c59307e2095c30c8db30562030412642579c4237d47288e0d1c9e08fc059858f03520aca128c0bb009e019c35086990dfa2b8c1cf85c10b0a180a126c59307e2022c3a788490eb603b411f8e210c3238f2003c02f00d64f9c00341a3876a37041268ae6800f00bc96686a50d32098c0b380bb009e047c3d286ff0d421bec37e86a3000e060412082c9042e083c38b867903d24cac021811700ce0e741cb82f107c6073c93683ef017e068c12680ed0eba20d43a8808b09ca0ed4573424d847e38a2120c1670d4a042c11941a39b7636dc6dc8dcf1b8e05b405981a90b2248ca0cbc08b25d61d2a003d2cd1c9238846fa8dbd047e0fc4059808b0e9e21243ad878101da02fc00392b1032e0274a1c4167823e1e94966806b001635946ba8d611aba08fc0398d7b07fa18646b3939927de072c6b18d59014a00e407983b5162101ce005827907e2022c3a788490f0201cc0cb816702da07246b340738016162432d86630cf210346bc85911add00be01793e100e619440d18de11ba6377405882b50df60b2c6ee93e11bb61bf46ea81e5039a25c49c781b30b5637b20d1c0731bce00bc9f086510472379416c83f9024637b41ba8dd30166022c3a5874f10b221243f187cd068e162432d86630cca103ca128dea824716ac9fc4073824639ec01793e11c8601cc0d18e830c32395437d86fd0d0a19b45ce81251a09068e1408dfb1caa02c49f082391cf2022c3a88835101a1d3442d87d905b2390c6a786fb0dfe1b9c24e840f0a9a39fc275853d13620eec5c1851d0c26186c1e9827d050a11c2091c6fb00e60b2c01793e10246396c7018e49056a515a091c02f00e61bec165812327c20934128824100a61bfc35286990dfa095c03381a304f6102c1c9855107c614a4297927b06ae02540d0825d03ca042c0428d7c84af1bfc37d80910126185a0d1d3e10df60b2c12b824100a61bfc34c86a300ce09ec2a885290936041407c81a31ce909ee26e84cb0a51095e37d86fd0d0a09fc71f424185b610041418e611c0a0ad41204251808a010c6be424d805e01cc37d82cb02464f8402986ff0dfa127404b8093081e1c6c16d804307721d343a7885b10921d8c3c587cd1b16093432d868900ce0e7c1f18752849b08e40298589049a0da4033424d87e20d1c7488dfd09d65042091d3e1001635a42918349024501ce1288e7b005e4f84721824d1d0618640058d6d017637ec03980530dfe1bec37e827b08ea1a04021806707420e7c73e855107c639dc2a083d118f509460398251001635d4017824d1d3a4f8472486fb0dfa09ec272868107ee022c12b80bb0e9a1d4442d88350f161edc9ec829d2819095e9f08e4902d63862128c24d005e094412b948b056302cc7044257a7c202cc6fa4251805e01cc12682510176014c37d86fd04ae09ec34082b105ba102c57183990b5e005c1b042dda6ae022a158c28301761d343a8885b106a1e2c3db829d041e072c0e093d902d6186470f429d850602ec02982af0412512ca3f82370f3e00540cd427b81764f8402986ff0d321bec37e86a3042e084c16481e90086019c1358105022206842a8852904b70d5c24d4257a7c2014c37d86fd1ca20ff412d8e4704ae1a0458585af0339096e05d82d901161d2c3a7885910921f8c3e682570cca52ec9f0805306d20dac03380471c89095e9f080bb042e4eeca464251a7c2002c6bd948b1acd0936039802f00a6002c20782390cbe198c33286790b1209346b68e7b1bf60a041508e791d0202ec16c8375068e1f2442c87e3085a10a42a083d11cfa095c73b424d805e01cc20786630b12197c33c8665047209342728e8d1d360fcc1ba808b0e961d3c42c88490fc61f34216943f069509360178073081e198c2c4865f0cf2199411c8649038a02ec1f8824d041e072c12d8251016637f470382d906ea0d1c3e58df110b605ac3c593d884a30a0c0e583f10cca022c3a5874d10b2216c3f187630f1607049ec8007024e0ed412884291bfa0dd4703425185060fc4332825101161d2c3a6885910b61f8c3b1878b03824f640038127076a058c92e425b87e24f840298df51c9e391c059837505b20d1c3e488590fc610b4214854107a2392c7228257808e0e74033424d805e08e41f88073081e197c33c86630b12071433286fb055e0b24104824d04a2095c05980a91b05095e05d935a84a302ec029808b0e9a1d3c3a8885b109220d43b1878b0f9a1edc6c5944b046e066c00a802300ce1e241b483471619093611c93e11bea52b47278e4701660dd416c83470f9221643f1842d0a82044472541c5801609e46b78d7907e20b640b9c375269901ce03982571cf501ce01793e100e63a64a038e4880e700bc03993e102e6381405983f10df61bfc2a681c502e63a9472682830c3205ac97981c282e71bec37f854d09d6100470b8df480e700bc9f08073017608e412d8173041e085c0e586650cf2093412880b31bf10946045874d10b61e2c3b1874b10b21f8c73984eb04f637d472383c31c9d093605d82170cca083c0e5824d01161d2c3a6885910b61f8c3b1878b04a109ee14193d9000e049a128d3e104a2) (q (ReplayFast.packedGroup 6 0x2dc85190ef02da031402781c5037e1e34424875b032a06b4033920902220e64077920708de480a0cac0b10329071605b848c832b05b402781bf0efe1e343c585891092216c3ad874d0f3603bc045820108ce0d0c1f7920306ca0e643389208820f041c849916b234a414c141816d0431041e08381c5032a423411ccfc70266434a0cac19520623e6c099903a832b05b411f82391f4e07440df81950f1908e611f816d0506070c3c6878b1092216c3c087b3259e512c0d282b5218908660e182038f1a073e424875b0259071684281359f8204cc8664107820e04d4846904d016e04b43ab875d10b220d43b687990ea2434c05882b5011605949ad81cb0832080a09ac135206208fc0b681c5032b21240ca909a838b02dc3c6848d037d06563ad812b02eb042c7fd413582da0a0c0e1878d10921d6c096905b207604c40858fee825b08fc9ed4107a10a457c14181950f16216c3d9811f2199035606a9185238646c47b580ad02da06ac08380eb837e1e343c5884910b61cec3a6879b01d60182083c1cd2281035606a916b22be3cbc8429047050602b4062812d048608ec0e2812709fe433415a8135020e46640ca878d0f16212442d875b0ede03bca1f8164820f03147188e3309d2041c0e181c102ea4fd2083c78d0f16212442d875b0e9a041c07741c585061d9441a878f032b070c0b59114825b02b414193db0eae1d743ad8859106a212439b812d0f1e1ed40e081ef289504b6997880f0f2252fc0e140d581aa08fc8189053209a0a0c0b681c30f16216c3d9903b023f0ad414f40d5823e3bdc84980d52061047e096811f234906068e4816780aa0d9a096c28302da070c3c5885b0f660a8a08fd04d1e7e03560d580d4820f146c04540eb8116105c10040d5815a4b7a039c23f20b500be00386a50d3200bc966843a805f00bc9ff93c8805f001c01792b725720ab404e82a7020e4b54104865f012a072400a93ef00e6047c96c80eb000e00bc156815d2762035208fc6a10d3216e457185c0820f041c9e48007005e4ec46838007055a05741e64107800e00bc9d88ddf005e001c08393b1055a02741538e410c324b6432f8209171606ec5454107800e0ab40ae93b1079903561e68dde805f035434c86a5005e097c35280ff046103b63dc87dc81d703ac68440d5828200be0768007057e0aa40488099012a4fdc37f86a50d421bf4351802f020e010c033810b030203540168083060e0f8a083c007057e0aa4048820f0dfa07a2017c237005e001c15f82a902ba02440058d651aee359c1fd816d041e072c0df878b10b61d3413c808a805f00bc076d3ef01da01ce00585371abd00be00382bf05520254017809d00e6186496c81cf01da001c15f8195055103b60858d7c80e7376c085948c805f002c6b28d670c3201cc6bd400781da39bc0768e6b005e001c076814102ce047c3528699259a09743d286fb058e01ac083812d009e009c0cd4167805e093402780ed259a1bfc37e82410122019c9958117073a0f8a097c00d0e4a1e12076c007005e047c005812f01da4eb46b68e7b1bf6395408580b11b5603040888e7d0482055c73f8239038903b637d8007059600bc966800b0dfe1a6435180ed1aea396c7018dc9056a044474b92ed02ae3a642a5849908da14ec5ea40ed800e04bc37d82cb005e086408880ed02cd08e61fd943681db01ac0968053004e02fc0cd8237047203b2120d2ed005d08e63ae88350ea20ee20b3c007005e4b340b383f9273a08e46e34219a59a002c6b493691aba358415a932b1ab6030497681571aee0fec045874b0e9e2164424876d0eb6059407680ef046e145c38b412f800e00bc08f800b025e4eb46b68dfb1caa042c0588dab0182044473e92ed02ae39fc1fa81c588da52a2097c02f259a001c005812f1aea38d472d8e031b92042c11f80b1056a36bc09581110eae3a5c42c876d0a820592097c02f000e4b34352869904c61bec1658717023e1e941db812f021604440b383b90e9e21243ad92ed02ae01ac096938d017e08fc0778e3708da38e20b3d2cd1b6e36fc05882b501161d2c42c876d02ca372c29d8dcd02ae4bb2097d2cd001635946b48d5d1ac208fc15a936d12f904ae06080ec800f001c017812b1cf639ac08f93ad001635b412680530176042c6d580c1022239f403383691bf64f8472182a107e2150409787a5033618640138e83256208e404e81571cf239fc23b869c825f08dc13580ed042e1d5c33294b68257001c9f08053005e4b3408f86a50d321bec37e81c50592097409587a5033607a40978015004e02e403392b1042e0da40ab86651cde047c3d28717076e37e40b38e72838b00bc003805304ce066c01381a380d604b2097c00727c200bc0058d751ace04bc30c8d7a82cf02cca30412f80a601ac11c8123038a1624331819d013a009c0974141801635aa003c02f000e39ec03593e7001635b4126804f0176019c1b48dfb023e4eb471592cd0d4a1a6413187a51c86184c30d82a107e2022c3a5874f10b221243f1875b1cd60fc40058d6d1a9e1b9c08581111b5639f4060854101da03bc213823d048a11a41e981412489041e0d18716800f00bc03593e7005e4b34352869904c6059c003811f0f4a1bec12082c90d421a940c082190df61bf434081068433013c05d824d00ce4b3403586a10d46) (ReplayFast.packedGroup 6 0x93e1278419026606ac3a78fb8883304cc7e3434182663ae2127c1331d7209060858244838b071483a42059dee06ac018805a838b1de48694181a10a10648af408b838a022c8b59093234a3d3486c80ab0302090482941818302069c8954181818a060401a912a830305b402d873726164bf49a483c101de4d141f783f3059e119c2c4818081170714045915f211a3cfc0d580ad01d64054080904d018a434c8908169161e00d498987370e720f0c1f7930b25fa0b3c077819308ce0d042c48167236903ae846813121a503569b7841681171d9c0e2876f038a1e0407580d5014202443b3808b049e1d3c3b4810f0f121cdc39e873f26921c6c24e9317055e08123c4c0610712454a3c2c02b0651035606a907481d71d9c0e2876f038a1e043c28767049e03ac024876881d702c40b6878301d51e160e280d50f033bdc3a7907c8ed31d3c098900c8ecf106484241c5838a424c08590d90262405a0e2c1c50ecb423408590d3026240520e2c043016e1d94842816d016a019c0e281bf0ed24d840d687668ed302d40df876926c219c43b3d2f1216e0fcc1cc90aa8ecb010c05b804f00d2022c20c877902da02c4085877d0f09193e0218779016210640b6808b0ece1e0c0b681bf25fe1e32127c08b08321de4127810b016205b43b28f1907de05b40e6877f0ed21624332864f0cc23e223b2d3af27f61d940df475187de0fd41f98f851ef6057402a809e849f1d4405b824e8ea31e0476587511e311e06034816d00861e043c2c1bf0f07072c0404781809e02c43bed36125e204c41f783f52056057404f424f81220ab411b824f04c23b823bcc4190ef203523bdc2df02cd1de60d290c48ee7069489b476f834a06ac78c475f846e4dd238dc16d25fa1d7a13ec49302cd035606a874f218904f616f836081ab02d420c816d01160a6406a8dff1c023ed40e8827d0ed243140df878d0e3600e409d813d030e1dae317875281ab106404580d51e0d1da699481be81ab4afc0b680b7009e01a40e581bf26c24fec06a815d25e20fd488240d581aa4eba3a8c16d039a1d440df4767855e071413e4765839a3c623afc191046e0aaa3a8c16d0f1a1c6c3a84757a4d615da3a8c03d0309106686684190eae1d44797465188f619441e64419a19a1d6c3af8f2e840b059420c82048ebf1d7c0e691148ec70b7c195475f816244543aec16b006a06fca4b805a8eb743343abd179021604c4809475388e21c5c15d42e585ca0b8c3564751836244523a7c035039a05ac0df878d0e360612130c75f259d096612c869f04c11d3605794688e970fd4a12473b87f64cfa394c5c3250d1c9e02a8ae28a5b002c2964725871249da311c6e90c45187e374861e8c3b1ba430e44f38dd613ca277c6eb09dd15d635885748aef1ac42bb444f8d66113a229c6b308a511463598450889b1acc22646d38d5e1b4a143c6ed050d13d637584f489e31bac278428b8dda0a2a144c6ed05111b5e35786d688971acc22545798d6215e22b8c6b10ae115ce35885728e43214440f443b90c210ea38fc8610fbd1c764308766878f21241e3471b90921dea1e0c85907811c6642c87d68e2f1f0c3e047158f861ec237cc7c30f2d1b9e3e1876a8d3b206440b469790322022328c8190ff5186e40c87f48c2f20643f0461590321da2309c83f106516d641f882a8b5f20fc3ea45ab907e20821e4c86b07911656435882e8b271ee441c45378f722042291c7b91001146e3dc87ea89db203c41b44e9901e20b2273c8351019139641a87fe893b20d43b943c390b60f0a246c85b0f8d11d642d877888e321a437c446990ce1be221dc85f0df1105e42e86f88803219437c43d390c61be21e6c8470d2d0f2e42286968793210434b400d8e5200321e3c71d00190f0e38c800c87831c5400643b98dd64f5a1dbc709104d02260348088810b01a4042419b80a6066a1d9c06f078d0e8603783ca833f014c0cf419d80a606720d0c0530341071e03681c686c301541b040fd80a203f2041c069010502060348080810f01a40434067809e019a069c06b01a50d8e02a836286cb01541b2435f80aa0d7a017c3af005d072603681c886cf1b0c946435585ce49a21a4c00b1af50cde0058d7685bb002c6ba42db801635ba165c00b1ad10ace0058d668563002c6b242a38016358a150c00b1ab90a7e0058d5a853b002c6ac42858016357a140c00b1ad909fe0058d7881ab0fbc04f408b81aa022c87790a30262407c08091d284fb4a040df427b8c821c1a045c0d50116424c8dd90d9048304c4080901681170354045908d21a604c480a81012351047e2a0838926cd022e12080d504fa047c77b907501163fec080909a823f05b4028828304f6070c3c5885b0f6609fc080811f21c509fe141811f201109f684290cd0262404c080917881170ad40d580ad0e3e1cdc39d885910921d2c3b8879d0116059420c942c84f705b414181c30f16216c3a6878d10921e0439d871d018604c478380ad035600cc0459345001a017c1f78589059e0cdc1b4836121f1098e056871e84af1c4c91e424184820352128c64503c9093636286dc848b091409981311f3109167da8139201109061208243820a426a120c10501fe065687181078262406a06ac0d5020e46148e190a323624184877819502663f6a100d01f0216474a0cad1d30086))) (q (ReplayFast.packedGroup 6 0x16d41e542c38096020a160ce2d26a20b8492d42bf806e02b40db838500bd098601b8371068e36a402e42398086020a10cc4dd0403153c3818548839f083c10982c10665070e06892b0832b02ec0239256807702a401d83d900f504be0978192830b0574298413587ea0fcc90d40eb8b6216cc356408b85d60ba43564073811601cc05990d2811701cc057808a81870b94193408b80e6022c0599074811701cc09a808b01d6030c0c280b31e0d061608581848187030c05980a91f69030e11c80c3030b02cc87140c3808605b405082bf020a019c10782170222072c0df878d030a02cc86280c3035217dc883418582da028410781cb037e1e343bf85890166030e99090092076030c077846720124314881803d08da11bc1e3910521f20b3c09e40eb826a03ac0c28f5d040203fc0e741858216040410c412d85861c1a075c13502da03ac14181c30f1a4c840968185047204140ca41cf82da073c10cc16d1ed63b841418218839f3f5495f81cb037e1e348e981cf20b508e676581311e0d061681d81311fdd03ae80f813121dd01ce09a808b00e609841a0908d01d608e480a80b9009244840b48035161e1ce423a81848683069c890419182d22c3c96e8190830b02040e58184867f088c117426180e63cfc3b291a88257084c083c711059101ce09a808b00e604ac083833f020e426c15f907d161e1cdc9a4871b07ea057485a413d8816059a083c16d020e04f40d381af04c244da13ec39106c109861308091057e0aa2130c2bf041e085c0e581bf0f1a4d849fd92f925e21d2413080312956104c02e42619fca19e41fb8fe6827b041c09e424587ea4d2209ec13d06823f5209ec16d027a06fc0e582bf27ee083c048871b054a1cdc11b805b04c200c47cd4107848a1cdc0b69389037e072c13e90e3020e1c9e05c83c18092020219dc05102b2027a13ec2450e6e05b49c481bf039602e415f820e848b2c3c13e8245057e44da13ecb0f00b601840008033226e0da405c816d057e083c80681cb020206fc3bf903f0f1a4d842c4932125e203bc1f7833b08ce0d948a44245817205b40d7820f042e45540e58679037e09148ab412b80e604ac045813504fa0cfc7d3816d027a06fc0ea907c84fb428c19f94b1206202e483e875d161e072c39b808125fa4d2400b93450b120fbc1f983f5215609f485a433f834e41f20c6c7410a3610b2095c13500e604ac0d3914102da0a0c0e1878d264204b40c6903e848719fc383418da26e43140988101201904f63c6936125f24dfc978805b00c24d141f7803700620da419d85891fbe04f47f1412b826a01cc095818d23a6063487781310202407a101d29b057106360b6828303861e349b092f926fe4bc4587805b00c24d141f7803706d20cec2c49147027a4522095c16d0256418414181c30f1a4be4587903e82574b7c11f80c522824b7c11f816d006a2c3c39b930b25fa4d241e080ef268a0fbc1678467067e16240b3920280e704d40458073031a3bdc12180bb02da1c9c10781cb037e1e349b0932125e20fd485a815d04063fec152823702551c9e15f909a831b063404880bb05520afc7ae4241857e0a920c6c18d048109169b083f725e109067ae8245057e05b4120872725e109060348750831b063412083418266438a120c071048106360c6834127ee3f521a0c15902da0d020c6c18d04823f520c6c75b02da06341a081cb02ba06fc3c6932120b6031407790e323e611b409891f1021a406a3adc04302da0afc085820f042e019c0e581bf0f26146c1b48665008601a40278083079e1df4214834107ea05748824727841e4d840e581be8683013c03492bf013e072c1f7938a80e7022c03980bb01723bdc122c3411e0d01ce09a807321463bdc1228fa720ea080c09f8ffa848b05b495f81cb037e1e3499082450487090c8184245847e04ac7fd82038216426a039c13500e60806038816d0266091478390ef0506070c3c69321025a03fc81d4073826a05b40398f6b1d720a0c03481c30f1a4d8499092f1025a0fbc7708051013e056c1fa8f8480e705b4101816d257e072c0df936125e20804027806907de027c0b692bf039606fc3c6937f264204b4039815b01fe0fd48158131220901ce021903b207e04c41f98fef20ca1c9c83581a9259e042c0394201a1de04c410042039fb6091414180ff0386080c7cd418da57e0204783804902623b2a09ad085031a04d2199c63d0e0d06363b3808b01721d6c797908522be44540b581b522f2466c86680ab0262404c02480810396063415f82170cf246741fb938a831b022c05c9085219a04c480980490102072c3ad8f2f015644548bc803522be05ac8c2828327b21e349b092f926424bc402e818d018a1da20c6c36907de457c0c682cf0666463c1af846701de1da608090468ecf022c3ad8f2f210a457c86680ab017204c48099115009202040e5875c8eb71d6c842474f82ba4992327c4bd087a1e9a20cc541084d05d616883448117022c0ba91ba849f032407e4175811605d48d4420585ca0caa0e2c40f0cc10606205849306c905d6045909b02ea04cc3bc41758116426c0458fd50302022c0ba8f5d03561d3c89b4175816e060404587730c9d022e045817521263f2c09990d882eb022c0c081c50162093c8468fa702da07440df878d25f208147d3813f02e9) (q (ReplayFast.packedGroup 6 0x13043d084b51089218e1478637043a06ec43180d490370a3c31b891703760354092891080eb1aec2828535051e1abc376806f00d201b4035881b0876213436a84b5095621140dd908b20963f148d4807507e252f2422c4a100d201ac422892711ea10f442d87a710ca3e8240dc06f00d2189431c862d0d2e254448b8511063a0faa38dc505113e0a3c35786ed04e212c44c9871b0d761b54426843b0c6e254238dc4b10a0a1abc034806b0c2a22cc21d871b109a035c36a86d710361ae42ef88ad099622924c9c06d0962141414786af0dda01a40358993132e27a491c884d087618b442d908b03ae3e824f4c06d116e06ec8d785e70baa22e445a89db8c7626c62ad8580932f22f4011819b051e1abc376806b2472213421d862d10a217bc4a9885b031e42024c9c50509620a3c35786ed132610ec426923910dd264e316888492fb04941444947a0063fdc0998f94920f18f442e47498e92150a44cc62b113123fe28584ff11fd2376034806d1193190c0f447ad80d201b410487ac91631c140f3486b8d92096a434c50d09761da232bc65710cf13b49d7486580f2241a27ac4f507a52176037806907d120e63578838907b025403782ad000d20e69e088278bce1b4a38dc5010d5e12c423483d30c361c6a34bc62d120d13ce21a844c85170a2c27988268b43168435644f391a6183c145c4f30042025407e8697051613344b646978e1a25b2145c095004203f4279869681ab1bb4036806b0516376406a47ad8c7e079a3cbc83d08011a5e3cb896c8a9710042d5857089e713cc469854b0f5a0a6434b884110c6227c41c81bb12c520e6034806d00d63e7c836813f1fe91a5e469860f0f5913ce3d6854b11a613cc42e860f907222f2306c29b114d13ce2a5806d11a60a4427b86af0dda025c037806b0cbe219449e896310ce21a4306908d0c1e11a434b84f3070a247c2868539128d21a603588691ffe0404850486980d601a44358faa90cf0a44034806b10d2219c85d8fab02063ffc435c13f20f121a6037806900d642cc7d381031ff604fc83a48678d5e1836376860d0c3211c438a828b043a22f2432c8d310c7049449e486183ce217e046821690bb1c14034806d0412079a40ac6ed051e20523d6c8270a96025415687ac90b7049449a48598d5208ca428c85112ba18cc44c48518c4e18b444d47ad8f5a210638193b6906f17842ec888890571bb440a4827812a0a94034806b0f5a0404410c82721291eb6034806b0e5b1cb4415454b91a6152c08181090f5a24f22a5c54b12791cb6410900502723ec22a5c0950a96234c39682a5117a20dc41cc29b11d920de074812500d201ac7fc8fa3027e20dc476472d8e5a1c4c2a8482b905641c23d0c29910711cb604a802101fa152c3b488d30f421cb40928851128d1e8642081250f411cb607482710e591e86034806b10b23ff2396c7a10e591eb6092806900d641bc7d0813f1fed1cb635d821d05220494144872d0f59216683b813f1f51152e04a82ad0a9520fe30d88552471207e09280d50511185631688b68a9720fc037800702021c1c164862501ca216408080d70d5e234c376881f1152228c14884ff024a10d423486150d2e052c27881630a2a152c458481f903e23b242cc10110b622ba41fc83f10b1216e40f88da90b3040445e881f11da1c4c4a3483f8202234c03580e5107e22a44578125096241dc0b18851114520fe49e8535103e0494428883f1071214604b806f00da01ac388891f0cbe12c485d90b3211e18644b148498062211e02e93dd2955211648b84b1128120de1468836908322a425888b0907f236425888dc907301b4035909d23560a0c8ea48378d76087414d929c906b1cc422648338d8a1b82417c08d04251d6e3ad83d28f331e64225482d903a10ec349857290573fe409f8fa2904304c40998f96903f01a4410881f104f3f3c09990dc904301ac84a881f8536234a40dd01d213a04e47eb417782ee067240cc9cf137e0be44d7481781f210f422e84990936102c13e48158c5a06ec20b936f050d05fe0be817f0d590b8e171843d065a17cc193427d85be09f2408c3fd2685203e0708234901b10341b2480ba4821b4a175c44309220bac356480180a22002404c4b90a461d02400c055092d1ffe27583ba8ff70174a2d84288feb1c5c40547eb87861ce23f0c0930cbd054e2c286410c860222066c153019a03f23efc4850fbb102c1b2479f880a1e7a3eccff11fe612147f647d7a64603c23eac50d0aa11f3614a8b328f93154c2b947c78866128c22647c38aa6206a3e0c70d0e0d1eee28687068f7314341e547b78a1a11723dac6c70bf61ece38486de8f63032c95847a58d321c1a3d0c29905911e7e1738360865f1c2438343258c761a2200bc325002e0cba3cec04b07ba0b84193479b8d5216123ccc61b08d11e5e36292908f2313e42a1478f8fde20742b8869508951e2e2fe857e8f1309c411a47818d9a09723bec3170ef310f42304773862e11923b7c70f0aa11da621e845e8ecf0c742c247658c2a11a23aec55f00591d6e3f8844c8ea31c443834749902620543f7871b909e113434886d48c47157c2ae802c870b13ec1c245b1a78e0aea2a7c271059915269e086d089eb213c36a44138aaa188a1e5c7130e0d0e1621a84f486e30ff49a4434185be0e3c1af43338b3a) (ReplayFast.packedGroup 6 0x4c47d2403388ce07c41c0801d082a108c1b4805500a6014400f800f16661204019832b04811206028804f09820452019c03308ce0e0402a805300a209065cb9063231a030407792710e7a2c3c8a2403388ce0e2c1c4805500a60144019919520ce40a406080ef24e21cf4587914e8067355c02a805316ba00cc8658241202111d61ef8706848301540298099003604c49589082806715ec2b2805500a209043ec903d0066092e0b481a7161e062639c8475031109062338055261e2c3c8a6900b090e120413186ad2252354404c824b048135466ac913e96bb01440278114966707c41c4801d082a015408790fb00aa014c8c8914b0cef069c98941f1803a013c02a8ab11efd007621089670136026400e852f16b900761bb8415166619dc33f809b0132014c027801f003a14bc7998f911ea2166c9a88f8503e207247a04b3386d60ddc0278b3315623dda599c37706d235446a98b329ab7026400d92b09aa7007c00783271aa6355c0278ab11ec2043c76687070132013c00d83df25623552599c373166535461b98d571aa22cce5588b329ab308fc3eb4d5781360264027852f066d35461b48d531aa135566aa8ead02723ba26aac13f02623aaa6a9c01f001e18f42be83289aa3115c3834d4f970a3d6a6a5c055009e3b3c1ba8ec89a9314c47854d0180aa01440278ee706ea3b7a67bc055009e3c341ba8f04992700dc02e8303091a1ce2456c6371159320e21992a4985b08241664b99813602642984b9780aa2e5c1bb838120452e5e02a804f1d920dac7634b8586ee0e048ee4b83803e003c2be832a84db1b1c13688c296bb01540278b5d244a0e2c7bf4b5d86ee0dd47c74b418c861c1a599c055009e3e2c1bb921e964310cc2254b0d8d8e09a44934b0b83f60af2130c2d104c12b8e88981b122d12ade02a8053009e0dcc1c48f2c956b06940d38f4e9567197c2df4ab1813602642974aada3d6166c8ff4a3b834a3d4a4f6c1ab034e449a4f4c64312a71e6c117492780a60144111825e9183156c2de48b780aa013c7ad81a72269165e39e87cf06ee165a45ac2d106da0d12433c4270f2738543f34787a4da0d823bfc40d06c11a1e04986628d070b841d94653807205ac0ea83c70f1a06fa2c9d2af0335049e275812683fb1a0c380868683ef02dc03341f18c3205b40f8923303261dfc3c381f70b26194a0f8c1f1037e1e4c9b0859325e207f432941f183e607c4433865285df1ab420482ef0765201e3098806915310f436686ac85f318d417c48a785f622962aa857090b7099c95142f985f2177c2b846d98ab6216a06fc22701be08ca26ac30b063600b2044c04b01110b1e448827100ea247c4a989e90e1a1b6445a88c111660b1c2a9862f00d201b42b881e90c8a08bc453869f05f20bf437088a509aa22a2163c075123e254c4f486d9118222cc31788b5116e1c3440e883b04e2025415682c703da19ca460c8dd00e91b664ad807511ba063c138807512a627b403a87ad012e197413888c1123e254c4f4802303360a2c04a802500da1b140b382ad14761b644938963155a192c8b14927a08a462c8c191870c9611bc4934aad80d60a0c8bd892d205a11bc8414a3b80da01ac8b09087050646224f6c7ad0e1a230c37084e10c0927a63d6896892a701d43d6895311ba180a4c9d15b22f218648c04953923e008c0cd80750f5a09c44a988b91112264c4aa4953923e01d43d6827112a6220c04b88850cba192c9004953923e01d43d68271012e01bc03689e9235e47d432e89530c3248024f4c91f00ea1eb413880970cba008c0cd8993240222de32588b69327063c8bf494192b21744446491f923e170c03a87ad04e2264c44489550baa175c4b2894111ed264e48f8993132f179c2e688829327247c44885c304e217a42e8895911e625062709260923f01d43d6891f0d8625a44b685e71121247e2e180750f5a09c4461891f12ca22242f088dd1295247e03a891f0bb2179c46e887e923f09c42e188c300ea22342ee88dd129d232e36188c38e1a1b7a460c07504e21e2407288dd1196230c0378069004a004403681e90c8a230419688cd118e0bf41da91de922f0bcc2304911a09e459411f91b880eb01d4469485b8be615fa03ac85b00ea25b2483c7a70b0123d60ec8fc4915b060c2bc4865899220ca42dc2710e1a216a431c6c30dbd20f6011819a8f7301bc034864107d1075e262883280eb01d445e40d58a1e241a03ac28b107a09c444f807510c603540eb87b9125d075e357806900da008c03584ff024a087414786ed21163e8481781d708e21c54144823f0336420206ac89f04e20874147806900d6189443284ff024a03547d081d520f5219603a8863125e1c1438084d30aa1218e44f827110c6247c0dd862d043a0a3c034806d0a1203547e2813321a1218e03a89410e2609c442dc095108b0ab4164481b8d2a08d406b84508f4f1aa411743cd879a1e8630d844a8e37141c27a46978c761c1a30ac3b5245d053e31c869680eb227c14786af0dda09c414585050e3601d430a88a908e2105c3738803115e04941dc88ad087a053c034806d00d613047d4908f03aa41fa0a7c505094212d445287a7114e01e40a780d7022d01d61458271113e1c6c3578505051e1bb403a8637082e200c2388715043a14d440d8863126a216c1dc8289124e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c0c88d5316ba0f840c48d4b0eb20da4060804f003a134c5cc8b8302863c1c67b800d05b204b419e8efb1dfe00f40b481a5025d050e1b48189003e003c5ae801d09a60c9c1e7800b03220f846a58b83173214d41f980c108460cf419a847708f211cc3e980b307e6030402793af06722e24391842b25a62de40b2823d0cde19b415b81fb0262050c919934502e21fd46b88d7324891fd61dd83bd09e2201c30f47d3801606446a983e11a9602cc1ba83f30eb203043e9833917121c8c5bc8165047e0eec14a813102860ae43fa84f08fa7013c7a6812d1f0d00760c8800b07c2352c1f980c1003a119c0068423816652a2006c3f30182026c0278f0705b23bec01e8169001a1f4c408834d28723c3a00ec19100160fcc0608d4d1a9200742118477295135261f08191009e026c04c892308ee35226a6cd4d1289151e26985469a97007c04d93508eb302649c3800686731d6419c92f08313013c1f081910312002c04c801b06d604c49588ef297131dc43b6932126920ce619c80ee84870da412145479706151c3834b5d8016035c5ae4457a64203ba1f0c3770321098e00f800f07be115a0ffd1ff23e618648d6411980a204620f8c1f505260af20f0c381071648420c8cd4b001601541f090e10322435c0f881e1011e003c04141e184c6078402a804f05b60e2c87f812d07be07fa131c08f001e02020ffc38121e907c602a8d5b03e1064600580550132006c0c892b103e106460058d4b07c2015402890390182014c86582630e6e4c2c5c490ed0e7e4c5c0d580ad011e003c04081cb03fe0abc02980552196430c04c81909a9b14d46a643e1803602640058d4b07020e2c95883e088af115c19343e1826202ac02a804f05b6023c029800f03e2420c84c90a7215e020c1ef83dd07c242ac09683f121224c3c1314d538482002a6a8c1a72251352e02780550016352c7824d4d8a7a00726a5c04f00aa026400d92b102623bd25ccc01f001e14345cc4b978d4e118a0c4c055009e3c0c1b58f0480670dac7bc400b8312002c02a804f00663d6c490c36b1eb11cae02a80530d9216f229bc051009e0dac76e4033801600cc0878b968a5b145404d809900aa0144027801f00361a8c34c82a126a24ac424f84770a5a2482212cf2d06d63caa0c4c3810311076e0ec807a83130ddc005803300aa47740879022801700cc1b4801f001e062419384591a96002c028804f09a613041bb8ebd03b63afa0c4c1890066043c212448180a6013c0598efc84871204096c12d048621f2212c00b1a960ffc028804f06ee3af423b8d4d009e0f3c212842b01663afa215c72b0855109621285370ea9353629e8ebe9a97002c6a58055009e3b241fa80532022401c33b900a9a9706240878032925706ec91848e78e621b5a400c517125506260198055009e062422c8ec306ee40620c4c00b0312013c019805106ee3b6423b8f010a7a2514263892a8a6f14dc2904189809e01547ad818921c11f5e35c86d48067002c28a80550402200401988e7071243ec29e87d690031454100880080b702b40d5934929521cdc000805a916f11dc0d5887890030ddc1b98515100201440278f091dc6076e29e8477124500ce28a880100aa01440278f051efa150476f846d1245002e0ed8377006622dc00581db1a960e2402a83690702353490748178d9a205a6a5c7130e1e352c1bb805510fa0e248e54d4b86ee239c0d5888e83230aac11b819083b7002c45b803306d2015402781db1efa239c1be8f711e2e3534389870f10fa35447a541db809e0da41b9836b07e63dd46a58f1b0aa2014c0278f3102d2014477180990e261c3c43e8f091e9e02cc0d28d531eda0aac11b81da9aa708fc0ed4d51834a223a6a6c5511a97007c007845b1733143c1934ab78c7e1c1a13dc04f156e0b2a005c00b0066013c13d810f1ec121f6047821684f700cc45b800b10fa0da402785450a8e0dac08784d3028209ec7ac4ab78136014c027801f26a200be01782dc90fb002c43e803289e713ec279400b801622dc019836900aa2adc2a28547021e134c13d8b848313007c007836906561594055805500a60ddc0c491769707007c007832b0c820c9a599c37721c12ade02a8377021e47aa13dc01f001e0cac13d8326916f22dc4a2487d80aa013c0878f5a8faf1f5c43e48e780aa014c55b919090fb0e248a5429f87120e2c9104033916e0a7c0198055009e3b2402990110fae402a019c29f00aa013c7648389204a02bc5cb805320220da400f800f09a60cac019900a8faf069c43e429f86ee0a7a019c56500650a7e027829f08ce014c76080511d7a02641f98ebf016635643eb8d4d1d8905be0b8816f07910a7e0278ecd00a20a7c1b4811511ce15142a384d3172e352c5c1870694771cc436848e7809e2e6476648b78a6a00723ecc5550c5215ca2dfc6a70d36126a2ddca3b1e6915ee0b188e6890f182c304855b0b091206047867d0c16190c10944158b7e1a6c2dd424b8a221da2019c035049500761b4805500a6013c00f800f084600740198f5b22ee0e245c291e9082a406422c832b0aca062645b9135006a2c3c0b48188882b00cc120c051009e035c089403380660074599809b013201541208531204d090600e809900aa006c12090fd02624ac4856424180662e620f8c1f120e604e47d941f1827e) (ReplayFast.packedGroup 6 0x361c65e4dd59baa348227cc50109f232c21dbc6c509920eda6f6c1fb1bd937be26486e29bdb1774339461f8aaa187a6f5c6e924d62292682c6eb0dd234126f4c5570d7e192c2cec18f0b39379e203852a990b201c30e4a6994d232126b2c6b11ac937960fd8a489bc718ec2c04de1880e38b2221c4430d59377e3f7844d01ae08ca3cbc1f50f2d377640184f084ef138413b92609bb713542bf4dd984de1b8a6ebc31b0b0537563258d1a9ba71ba46a24d698ab635a23c5c63b0f1537461ab83aa878f05ac1e3878d0379373e2ad85829ad30d5c6b44dcd8d7235226e5c63b0b0d35b631d8d6c9b93372431c862b14f1372662e862d14c536ae00a802b064d338e3748daa94cf338c315862d14cd338e63d8639151d32ee35d86b715e1327e65e84b5183d239e58c84af15a9113e473844e982f305c5e24c2183de0ae260bc4b51749304e57684b31599226660b8899182637225c4c5011711305e60b8c2119c5305e64f8cbb095a305a610c4a709663082671cc35094a338a6e4cca9095230726e3c6bb0d6e2c926e2c6af09e9370e05c82129b83118c6dfc6ab046536f635385849b77024c2954db98a7215048794db7a1e214f49054db58d761ae455f4db38126084a6d8c6eb0dd22f8a54fca9f0c562a963168a70953f2a8431c8c9694db2a7c3168627154929ae535862b0c5a189c5364a2f8c5a189c5174daf8c760cba6a5c6411a9536b658384fd15bd36ae3758d069b4f138492f4c9588761ef415e4a9f9a8618cc5504a6b94d6325431c8a9e98930b841d04a6b8c6218cc53544bf887a12fa61dcc490bb2179461d4c499a56177c624414b8a0a052a6a9c517160912fe25f8d528ac71b2c2b186ac9b4b02e404045498d5e15226d1d28b0da93686179880a9b3f49043684d9d8c76156c2f7857e9b3314146cc4d9b8a0a142c5da4d998a1631e26cbc5050a1632026bec63b1af9365665884fd18c5364e315862918b1090e31f8242901718a440588a49b2318dc21d4823914a1e863d0882299af10cc66b4d8f8abe16122b4c5692489363627d850718ed1c8639087be9b170bf43c74d898306490a6c3c4fb0a0233ea6c2c7090c021b926c1c4b11625360630084e10dc91d762c3858106421d72126c4cd04991e6635987989aff1b3407c849882a301c40a847c78bbe1f1a6bec7090bf61a026bdc4a70962336a534c62914d1321664286370c6a29aa642ca950c723212534c62d0c5629a26bcc43108a1185e03c84690c2e0f6a6bbc5850b0217f41934d758a1214142858c5698c3142c6304bb38a162eca6b9c1630ea535c60f681e49adf18a45db4d6d8ab617bc2c04d6b88121a126b4c6c90b6d359e1d180470755359637485550c5215ce93585729ac717ac2e989fe9ac302741554d5f8bb2176c6254d5d896a12b466f4d5b85362d7247dc00b11f535669ef86d4882718a42094d578bc228526aac6c90929340637485570d6e210c6804d538d8a12526a8c61b10450e1692383849a9b1a9c34d84949a970c5436c4d49894e13d2680c84d0da533de21d884d0dad321e36185b6985b435429e91be982712ac25a8c128a8f1114356429f853e151a613c0b5032d2e66387854c971312c4229424f849e046a5c1c2fb25112d762d8923895c70c842c249238bfa0c541d342438412090a489c62f08e1229e42686d08297058c0a54899895e12c42518c2690cf189c3148cc0825b006c0964817815e219a08fc0af023d0cd605783348b2f02bc2cb48118982205a23fc6b908fd0ce6034833885cb0a4417241db8072076a3e3c629114d1d7e38786888e9702cc3a545a582ae4ac2296c71118590a8628087c684f7068c01492ed013a4d440aa80068037006c04c92b100a2013c1508285018a015416d801f01364d4416e83f904f614b419b853308ce001c9b4875f055905a62d2816883af1c2c0eb47f58c7222623e9c6ed11a507de02181f681a7055c06947cd881612141a047c98996125a3c1c5cb030618dc3e4477f8c5e15c2127c24f02391dde14887cc8eb31d643bb86310c5e32123bbc7591a5618d464a47598c4e18ac3148c8688ff129c219847e8e53143422f44238bb6108a392c37703c11b6e365855b0b6d0a7e14f87288cdf02ec10b4547853e1c947c6429f86ee0a7a29bc6cd0926097a240c423187e179c4da44238bd2179450243e185fa0bec4d64339809e02dc9324335871215042164239816e08e2181c1570f6103ce05483f701e50b9627f92a6856f1ab417282638ac600b2121c7110d09064e2d4877e83232b8c0d58d50808301041bf856f06050626384818784ea1b7a0b8c159055505a634d86a10d4e050e957819c825f012c040403d8c6a15c2006c00d122612ac486400d8962129c491400b83220034005837700a2013c1b98ee280170144027800d0322002c1bb8ed08017353400581911aa6003409783e11a021b6c1b48b9900a2013c150801f001e134c2638ed106561594769803d04863b5a01ec04f00a2014c76a8169034a050c027805100a63b540d28169007a023c0078777027e061c3c18ea882874bf40c9833d10f104be1bb8536803b13ec21a844a801b002c02783e1001a01c46ad8d54801b06440058d5316ba0f840c48d4b07e61d64029804f001a120475780c129520da4131804f00a6026c04c846708ee3ccc2a38530801b)) (q (ReplayFast.packedGroup 6 0x10ea771c2fd0ecd3b763d680749b5336a47464deb8aa6152a0c5c0af031535c63148dea8b631aec2d8459d8d7e16723dac2690f6906e6146829b24620ae40dc8d709dab0a6c769c6ed051a4932278c1ed09e13b460cd817982f208ba767c48506a90bb6176935083bb0a3c0ee478f8f1e229a129c6ad0b824abc1294785802a1e12129c25303353b36112822e9d97190c4d84ec78c861602762c511063a11722a3c547005916ee76285bb1e3d3b1676281ab034e44ba762d119036245c2001d19722d2000c7df4329865a133c1944085887a1b3494f404380860212760cc1305c2001a3fbcb2108661fda413c6bb104d3496207865e82733b0409c8d249d8719042c34ec1827e34923aac0b30ea93afe35f818f048d3af628884649a771acc284843a9a6334c48c7858d233934c62c8858f243934967d781311f4104e609c906e9417282c6988a05142e17145064a0b9a4a282c50185cd13fd282e2e385d9141534962ea85e10bce3492698cd3b1a6217446934d3b8b96177469d4eaf8bc634c241ec83d013d3a9e7bf84eb1ef53a962038682850b1b3c305427b84f60a12751c2d907f20d1a750c03100b93a7e35d86b9159136e60098db88513087414447e18c7a1f826dcc029065136de6dc8db69d3b156c2f88580880b101417381669d374ea4330416982d2161220cc37308313a6638081e481f303e408d4e9781ca08d23c8c5170f213a5639887d69d27212c3eb4e9187e210a2262c70b098937be3628dee99ef38d401680db0461305e13487b28fb7039426b84608f5f101c1d944998d561a7c24c461f852210ea309c265067d13c6309861e877f1abc285829519ed0ef63d784f08777015c6528c168383166c2c791ec837b189c31589c481db0b641fc875525e203b49b083bb024a06f2001c61907fa0f540e081d1000a000c1de81bf27f61f6a0e0c3d503a2186405a83fd00f61d0c9c48719038204941df4e8fa55e067a45ac3f308de22d2746c3f905b20d1223ed0db21ae11dc81a4439818210e423e4e89a3b6166c8e84e87824a0ee2742c43308f53a0618b878a9cff49ac01e4da38a0212c46d14e7b84360f22705c7eb00bd20d62848433106a1b42700c4770b2d091e10e829b048d187e30f81b903c91b6631d83170db10b06716863d058105fe0bf81c882970a540a544c58d8a131230fc6290c3d2b8e2888e00914b191457147678c52229219cc6410ecd076e0ae8338814f029c0ed4ce18c8639721f3c6c719c10f961f3870507c9062e1c0818a8b2f165c1bb927101de00240008e0a9b231ac46c84e7986ae132c1d5482d8d6220b22b0c56106bd131626286dc9cef07ec9264e75809a0c9a739c4d30e5116c62d886d29b1b17346c6454382c614142a14e6f8cc61a02736c09d0cbd0fae034806f07d5399607d825e9aff48a490f837b1f15151e71985468f0303e46bf86ab0f01021605b80849cc71574188857e9cc3161c2c0855d064d2b3621a845091cf2b344734e5d8abe1602721ce431805396e8b981a71ead39662af8e4488871b342214e578d0e1a1272ac1c903d107760dd81dc9c3b387425384b3174d394e89d8fd903aa46ba728c33d19e9393e0e682b888c70c4421f84629c9b18e43168b629c9718e43168bb89c8b18ec72248f5a34223d488f4e49811a083a2e9c5eb0ba6283a723c5ef0d11361e343820e984b024c1074b4d984a2d342598b6c984b12c46c343a1874215746124e45802a00ac6bb4c13a6a2001a566cc13096a2b32610c293184138260488e0886c3102c1b04e399c722a9a721cba305362cb266bc6af19ed2cce5998f00995332a466b8cae9ad735ac7164acd958e2b342588ad49c8326ec4fd841b138d38fe14d8b9e9c7b311c2ea89bc9c770b7c71a4e1f9316266c14d89aa93db387c78a89ed221d361e25a8b4889f313e46c34e399a8a06ec5d14e3786ea0e2c7ad45478d9a151a71ac225044e00b227ac6af1b8e13d2719c2291c65388e0ad811a9a031abc6804e1f9c46387a719c22b005938c62ea8a149c5f150486e4e2b81be08cc112802c9c4706c40d28f269c430a6c1468b5c927717f42c04801928a200449d4c9f9ec6305e8e081ab22fd2f3e7118e21193d2ebe36692a891cf239c57b4ba997522ebc5e784af17d92ea660b84b309622ea2711cc5319a612bc6914e21896612c461b4e1fa2ca27b47a34ca5994a45940d78f469b2b033c24d4d1993f6063c68c4d8d8c621522652c1ad036e3c9a38dc6af094e1c6a41cc631107130961708584803f36346ca400f801e007c0278055065a0e921d4c00f003e013c02a832d0751306e60d84b3094e309260dcc1b095a329270ecba5095a2f0270dc2fb1bd5377621a84fb1bb90be62aa82f89c331aec5954e1781220aaa70ad11f227a186489b4e1385be0d8a708c5df0bc217644dc4bd3886a10cc5e94e0f89ba1dba706c4c30edd37766ee841689b71b0c26d482385f6176c41144db8e16136c9564e09812614ca654c435086e32a2403c8072475381e3168a98994312ac6504e058e221cd41664e038d921ab4131c56104c5380631e831307c5362635d8d889bff17844fe4dfd861a118a6c4c5550c5236226fdc4ab096229ca6fcc2f308c937de2f089e69b1317846c44df58bc225ea1d1c357074537ce05a937a9be318dc3148a788a3b4f94273851c9b0f) (q (ReplayFast.packedGroup 6 0x21cc43681bb00de01a4036806b03ea01dc30691a280ef06ec8d2908920923f0c8d183b1018a01dc14d87228b1b246448488e5119e22e44ae889b0a0e0a3410e829b105501e604688dd042a01a403682670b1a2424437889b00f23f122c6c267000601b42f38873110a16340fa88710376468239dc613123d1b6e36d80028e371ae438d46e58dca129c25889248dcb243c25589148db71b6c498812711e217ac43d46db8006178443d46cb8866129c226458d91ba21b2268c89b10de134448443d78c820f5a277d239251e48c226dc8e311b6235c45f81bb09a301bc034806d00d601e47e38f9f076a049446644cf8e1e1eea194c295052e0a4445f832911250356284850b0a0a23f406a8914897f141427f88ff01aa24ba1f5c4cf0edd0f5e288831d07d50eee47b85eb11110dee00189370bce21ea1a6c9090bce21da1a5c50d099e1dca0a7c14f0fea29c21a3c27700050ca600187ad11ba09de13b887f0bce252a13bc837000509ae26080e5049509a61da862b190a13ba093c06f00d20c541f2400392da000c04b80250042004401185c3024e1e1c0b381e184ea37ba093c003012e00942e186c303c20d7c266812683c313840f042658c1e22820f0c6c30b86049e13a86e28033170c1bd81e08007000c093801902e7088c134822e803309d400c8095012e023441e826500de008403585c302e609ac36f86c501fa14cc3318891035e45f48219179210245dc8c0858d116509ae2e1808d0e12085c1dd889082e71b0c3d9817284cb170c136827111960b1a12ec1af036e06d4886412791a222344af8003036a06dc0d78023024e066c12e861311ba0234036820f113a06ec88e425d8046066c446895f000606dc02b85c3129e1ac42f185dd0c5223e44b283291286079c30988e883cf141414886ed02c63252093d11303ce049c036910a83cf01bc88a4127800601a4035837b024e3e740928938824f06ec051803107aa211a001c09700da008c09381e704ba0674001834712be256446888dd113a06ec33182768007097413281e7024e170c1a686c700061c2c95a40038b860d2c36380970cba000c3dc87032569000e011819d0006255449f841f1209000e001826b1e6d0c9646381bb1269000e036827700de34c4034806b0b1e1634001908284ef09dc2c7858d22b909de8db859122c509ae2c88f8284cb09740f385c304ca25b43638c1684cb02342e1821704da0d3212ec1e7024e02342e186db04ba09ac6b6812684bb097413b88dd00da1ed44af888d11a222740dd8f3903de23a41328f3a84ef025c32f425d812e170c1eb865f06961b2c192871111d209dc12e43d79ada0234135c8dd0425079e09385c303ce09ac04b8095003202341b780750f5a20f432f841486df2374724426b83ce09ac46e8126869b25044b2426b811a0b1c10741e783ce025415641e7824e079c46988bd04d60a0e46e889e84d70a6c4b1806d0376468c0f7889083cf23b4034806d00ea190c0f34127824e09ac4b6808d0022170c141870900ce138413a86e48507025c04a8019011a20f41a685c302e60a0a1a6c6c3050509ae09385c304d60d2e363808d0022019c2708dd885073cd44ad426b824e253c036888d0b9617744ac89650d96257c12e827711d21eb413588d1113a060c0dd911e84ef025415782a884bb216c133822301fe0972093c277024e0a0c4a48959068e25542ee8882868f1b1c2e18c16850709dc2e189510b96171444686c7182e25a213bc12704ee0a0c011819f012a01b40358f231dd60ab44808f28850716444ad4173812e2aca093c127012a0ab430982a8824f162413b806f00d225b443a828b0506049c7548ee51dc20ffc16c80a902e50a0e2e18097012a14bc2628532824f21d414583d70b1201a4036806b024e3aec77c8f4105060d1c3e59361290e3c721a3c06f1f0a0b641fc80250022170c1a6834708de0da41b78d7f1eee136419541278b1201bc012801100da01ac1ff8477024e3bdc79f828309a20d341a582d106d23dcc19584bf12591346037806d1e7e01a475c87cb26c2521c78c41278b1201a4035873b0f964bec26d84d11d560a0c062812689b71cec3e784e708ee0ffc036806b28de3bb2268c5890e764d2c1ff80a926a50f5e2c4806f00d63dac77883d71db622cc7b743d780de3dac0348eb30d86009400885c3190e136c268832b06ea3d9c1f283d711dd321e04b80950a5d22ce062847724ea1cea43ac6c3012e170c13486df0e12197c3d38c8690df226c4ae81bb119d09de13b896d00d63bd40368f3d00de3dec04b80950b861b0c13a8ea684ef170c4ad8f331e5e3cd445985cb0b9202540108023033a21d479683b704de03f44378edf047e3da413b82aa91673cbc011887f033a3cb40c7826911653cd679a85cb0b8a222279ac94b0ba221fa799c94f0b962232194c025002203541d58329074d3cbe0358ef500da3cf40378f7b012e02542e18f2f1d4f1b7c38587090cbe14bc7c18ea70c3224d2797c09700461b1c331819f1f06163c796475d8c821d72795c69f045d3c7e320857e865f18fc1974b978a220c745cb83389e1b1ba4315850b08753c2e2ef86b91b3d3c26282850916d93c1e2828bc49b3f367c3b34b6b89fe14245b54bdf8a0a13fc5ef4f038172020a779c50509fe33e2774c6e90c4e3712773c2970a0a) (ReplayFast.packedGroup 6 0x33846ed43bd8a12049421a83bd05110fee27583fb0a391ede21e87b6932f14146b9497b85360a224b4d1b90cda476a4b2c5091e0d258e62e862718bd25766598629196d256e6a186291a65256631786271a5d25565f9862917f9254634f849a929f1a7c35286ab02fd0a1e144828728ce4b849a240cf819e1dba4a5c0d10345252635d8b0481c71b0459640dd81ba038c01649058c6a241212dc6c904b51f2e05987ca876302cc1d841dd8c5a077248ac4d7122905d61f98174928f039c6df493b8c7624ea4a1c1df1b851eee03787ba928314446fe493f81463a82042c4c101091df625e877c926318f449849398d6e363249bc6b31b990f3635983cc926b18fc72a48238c52208a499c3f71be5196631d8d768ac7143c32c42298452158a498c709252924be2ef8d62906f143c41b855086c71a6c35486a106c51e3e2878641062a0f8a139c70d04e5140e28182fd09621e3a496c0e510dd1dce26b8772924b1364950491f882e4dbc14449199cba067248ac0e306321182390c7830e424f4a2dbc55b1a4a16da487c21b10852426359875a920b141c6c5481f843a207a480c2951ced23fe14a83d291fb1c3c287854c91f3175c0c7919491ef103c73748f58bf2369a479cd3f1a8e192c6a248f18d92126a477c6b10d663062476ce2f23a9097e2e88de88287050c12f48e98e1220ca472d2b7042509ce1398807845e1a7c370461d876a201c30e48e3824a0a22470c2990511236e376821d1085235e1378833899a20ca33dc4ab0fad165e1f985968ceb19ec33a870691ab18a470d48d3862a3b0a467c297052a2942203c297052229120e8c40703a1233602a8e3a90330f547b943e187c220644e1408b81160d7a40cc81907c20bdc4da43e187c2206230fc6ed0c3d231e9a883e491830a6c5d847ff87f61ffa45fc525040122f631a862b1a5d1d96311884885cb0a443b282e491730124041436381160d8a459c21b04651e6e4de85e118810c4638283110bb71e6c11945cf9c6a304c356425b8996096a2e2c5db0b8a173c4da45db936e176c4ff48af915e22cc77f81a7218d22ce0d881a51df922be85f8efb035642f2451c6ed05223712450c63d0e1e48f212ec25d233e45640d38f9284bb097479b81b52235227e388863f04121a2244dc5ff1e561b8a44ace350465224e42c858291230bf401e488d8d26490a444c55b0be6375a442c6910d1a14243ad48838d762c4443fc267067d21ee1118267175d21de1ab88c083a30b849a841cd83a23f347dd81cd1f9121d628b8cf290e7055c6f34871887a3b12437c4c10ed10c46188832308b638aa30bc2970c72185a436c3131d79214618b84610d4e1e2a424c6430b09211e6ff8d12907b039c11948378e020f8a415c6eb0d6637722ccc3dd18910766275859883a307448d381d5225d07460ec81d1224509160598244902b02ac70045218a7a14823fac4ab09622f023e9c2df06bd05ee01b838102f5017e1bb805e8fa33a2c50a47cf8c2606823e5c3f306e611bc19447bb88121c8a36dc2df0db51ee615792988f6b0fdc9a947b3815601723d6c51b084d05d61b581748f2702b4a2847818cca19820b3c40d02cd1dbe0ac80fc8e770fd4a304723809e02ec04f46e58126198202fc0af00bd169e05a867108590bb620382ec8b43169c2d046db8722064a335c131213918865f384b1178d183e2588a8c8c1b12c451241398272251a2ddcbfb17360a6c5924595963e2fd414d8b948b1b122c24186ac89b7296c268ca330536291a25fcbd117de12c460143bb954e2a4c2588a7c865b25ec2ea8a9c82f702bc3c9834c805700ac0bd8e4506590ec61f9854106e610b2060c0c10e450dee0518848869b0f447484347815e0e24216945b00b905de0bb81e8865352a43e881af80120d120d4c1a9227645fc0d38f6283530ca40d781a91e290ca688781b51e4d0a0e6528c9e84bb06a40d78f20842b16ec141825d042a16ec141825d1e250c9657c8b7705362f42152cb81160a0a6c5ee42838b7606cc0da81a91e4908560d68f10829f0a545d841278dda2d5a03cc6c7256900ce1ba8377006501de023806680d7137c26685288007234c046873b0506072c10785c3000601e403b82a50c7601ac3758095051e049c47188e110e618b46ce85eb05e60aa425f88d5064a053c3af8317086a1e641338214824f023439d82830396083c001807900ee0a9403588910bd607bc4b1806f00da06ec8d283b51ada23cc093890485070a0c03b432591c2235436c88d8854b000c2ea889084ef058c17242158942025c04a852f0f021b920a7c8bf0d5e228c10e860f102901e6001827700d623740a783cf09a201ac375800311ba21440a784fd0d5e0ca420b859500f2179c04688710426000c2f38215037621b210ac06b076a01bc03686210cd646920a7c21512120a946a5814e854b0eec0014215842a170c00185e50b9a190476189b1062a23ca10ac34d0005053e0018997111217544aa40d589b6225203cc00312ba179c442406b86f621ec03580030bc217ac2ea893111e21b64499406b80d6237403bc003112217844a8406b811a1cec194820f0e7623b444f86db029e231c03587d301aa000c357841726de01a40368325246222bc13388f480d71b6c00186af012a02341a388dd0e76085403c82a5051616342f3888510e2)))) (q (q (ReplayFast.packedGroup 6 0x1524368884d0fde236c2b58b208a071e643488dc4807b141c17e85030d1e1a443d0803c8a63241445341dd83ba1f62278c8db0ad6007223ec72f0c5e13c43394287851a087414d86bb048e24dc143824888f71aec6434439851a21343d5897c87531e0c0c181ef03bb0774412437b8bc2171c4db43438e1e1a0211fc8191d6908561688300837f10cc484416f8c86241a096c2710e260b2204dc64104ad002e005888e813347a48bd859b23f5015638182cc80a71aac4a8400b801623ea028c21d052225f2027c69f1009002e0058271009e04b4028809b0132014c298880122fa069c89c404f80a204b44a2800b01360264027853104e23c0429e8f6080a3015402887c9025a2ac200dc01b046504b645582710015023e2198822807f0bec2a98b831aa21dfa00dc6ab0e510036149829b1c9e48c2005c00d04ce23ec005891d00a2013c26b867a801f36fc739400b9176003c00d812d007e013c02a816f094223ac35d829500160af43df884f0bae1b4a005c4a10d76023c02a805300a2013c10b800b0da6170c10a888710f217342df872b1101002e047821711d6058414a800b00aa014c02888570e2e0ae40df90410f9645a20dfc05500a2013c11f8ed720a20fcc929416f91d60a5435d808f00a6014491c8d5910ae058c38b89450572137410b916d047e415201fc12d0036003c45d81bf094e48e442687ef128a0a842808b21007e212c3e2843308ce1aec359809b013221f41a1843908f60b442958053009e397c7a8916f02de1fac0c5434380aa014428a853d08f906fe00d88bb094e04b400784dd10fa0264029805122da415411f82ab238904b6007888f11d607ec4b3401b916e25aa007c8b712d622ec1d4800f037e0154028804f025a17dc00d8902837f1aec33288eb052a06fa096c055009e0eaa007c3a9117604b433286bf0e92003c0dfc8eb0016128426e9239128a215c0b18da30e2e0af41fa8c26801f111c02a8051009e003c00dc3a505e6045400d80d7107e22844a2412d916e0ea433288bb001a002c475801b011e0154029804f1216248c31e894d1116063c1a183ab074a22844a281630e423bf4457837b025a06fc7d64343801a002c475805500a6013c26e84cb021e2514494816320023bf486580d9015e0d0c3fd43a991d60a5422383cf1222251435988bb001a15ec49382750752255c258891a875317dc6b683a8924f1284270896b123748e44268f0d12c1244626e800e8af722ec00682751222128426e84cb128a15ec44788eb0d7e063c0b188eb0016015402980511b46356481990cb07fe02d423b83288af7251404d809900aa014c02889290af6222c0c79033219611dc29590ce92230f3c223800e907f12c441f8b888a0718d4281400f80aa013c1d585fd001d24362538e95118b142450648b784ea003233dc0e5022915a62b48798848318d42a98e7e82330a344bd400d848223ac4888119128a231448d890d001a1ae433d88550d3a058c45b854292372c3447d48c5918a23ea08cc241123a23ec26e81189223090447d89111236231626b811981ca0462120c91112d609044a288fb1157014402784dd02351d2614a88ea8baf170c1d5424191d6058c12084b111f61d2449386b5116e368a120c4b111d623ec1208d2d0e92175c45586d510ae1c5c462828d1a830a6c15d48b791d601540298051009e40dc87090c91e020a5445b8d588e9312c4280805500a2132c3e481190a2a035c3a44d2d82c623aa586c051009e132c08d42418866140425887d7109a1fbc120844c92232c344884d279a4e44d2488c8fb1a5a1804047821711d6026402980510556259c45d888f03f62442696c8fb1bde026402784e1049d349e2cd913c988b1c3c3424a0d894e2c82392c1b11e610fae28683ea8baf1ae435d88aa8b9317242eb8d270bc631122ebc5d70b9630fa2e4c9bb140a172450645bd8d521a7c35286ab0b2616f208cc04f023100ce39280331f0133ae072878899870a5c50e4c958aa6178c64a49258d8e249261ecdfb14fe129c53a4815a3fa47b41ff91ed21d2417440a8f62987701140334a17898e080237ccc3b1a5a357c6a0448189c622648fc41dd8df20772211c4231c22120461e85eb1405108e2118c4f1d5e285a211c423090217744dd4c0183de30025e1c4a719d5110e366849b0b7e1a8c355844292931ac43598cc28a8f1ae44a444438886151a21bc437178535ce235905885cb0a441724d71896227526b1c4a709622772698c271058933ce1f983f707e24872652c40f0a65327e1fb866d085932562d585af0b6a15d41c681a70b3d06fe1ef82c282db05b40df4c898bfe37ba643c6af27850ece20483b2990b05540e14c618a2e30a260cd2192366186490a436186c2498a60bc3e123c929ce25684b314e5304e2848c60825702440ac812b25d12fee939946697e7190c2fe858719c213525e3c69f0d5216e2097c3e9025e0f8a54bcbc7191218e454b4bc78c6e18d4537461d886e049430e4baf9d8a1a9c19c4b9b89ae21b2592c539249520ae358862f0c3d080e14d82031d7d1d6e3588d7085cb10d409286ed10561d6c29d82e490df0a6c955897a810b10f443784c1010a037416f845c960b12c42794ab38d6e17543694a9d8be626c2538cccd0c56317a528c29b0b61270e318862f19150d861b085be8a3b) (ReplayFast.packedGroup 6 0x1c8e6cc85e10a1614144e041e79ada079a32bc4030cad158643f85950bc21e6c5a7829b1315079e2e9856107d62cbc47085df10fe1abc3cd884711022d3c39181630ea6079c14d81ef13151c8e31b862d1a5d15862b08b2f11c2170c2e985df10561d7c3128705114e24dc706845c8ac32cbc5a988e125d2309445385df0ba61abc26e8723103e158422e8a691a912d4e59788e1105721fc3cd8847114e058c2588b4f1ab620aa5a7c99b0bc22e52391c0030b861c8c73c4b2f8ba609c443f80030b8608bc11a85bd06a22c36070872e95ff21fc4154a779be229dc3168cbe95ab14242858ad892fb14244be48778d9221da568c5050a1232ca567c0030b8610f41ab891504b62aee2de80f50e9120ae4c585e1163d177e3748d571055174e2ef85d29563058c9e94a2195a218b45104aab8d721aec57f4aa580521cd2493c6af0daa249c4264a9b97ee18b45294a5f8a1a24b252eca9b14ba18ac52f4a9b8c5a18e460643758a1613fc639401980320dd41bf8f708bd7142c27f8adc8bcb13fc63745df8bbe179462885e7137917962ef85e50bd6286254cce6d055929c614b829512e1177e6b685de948706ec27745b984c616e251ac789100a0384506c0030b8616f41ad872e93bf043c16449d18dda1ba452049cf861e3c7a4d5c9ab0baa33224b1c9630c6229c24dac293051a25bc2f38a42929b25342f385d517f106f64da85d50b9a06f450849b5936a34dc3158c8e9397129c66e49b58c4e18c464649b18dd234e24d5c9d10b9a27524cec5b70b9a274425389de8b6f275425389e28a9b26c438287011b9e15442db854c92fb142c4df4089934e26744cf8089134125ee32181ea92cf175454d48e392ce25ac2e688e313e925ae6b889f892cf179c2ea8d17096233224b0c0030b86160c44989578aba03724a8c5d51a79253650c85cd134925163748a148a0325142f385d51992140468b4945928a17344fa850113a125164fc850113a924be14789709253329c2f3888b9ac6222a2dbc7cd0b6d130e2618dd0924f1ba421d8f0d1549161e31d85870b023984354804d0465248e25884a718cd24766128e6e92373fa485c81332211244668d85d513f9242e66585d513b124165b484ab16d91fd63fa8bd5094e2f12481ca670962372247dc0c9046523be28b8d1a90e3170c44f40dd8abe037238dc4c110e10d862ae83608ba7174c71e40898dd21c6a021c08900860eb2475c4ab0962328a471c4b113a1238614a88c185220a5c51a48018a1631622e3c5c7140e175469445c78b8e1784507437b925e0dec4978801136922ee0488dba916f0a5478643ab82160eaa455c2f31641229e4ec85e11989223e6508cb29117272c25589cc910337d454c479b935617845fa45618d7211766fb8ce8861b1444220845f08ba0c3406e44418a2210fc22080dd063e119220ac4150b72102c2b045df8f3617ac2ef8a068acf1424219856690fb1ba449b400b81f6002a437c0d710b520ae3748d2e8f6f33042f389ce8eff0a5469d46bf8512314a21cc4bb0f6d0a2656b843910de3b745ab888b19d6310435d86af183e14241448bcf0daa228c42687ef186613c621a84f08513307c62082890942129c614881f002e304417e882b025a09c445f86bf02aa425a144c289053204b2144c6bb051221343bf86d085131eac415828890df10e441f887d15ae053c5ab8c411762220461b816310dd220635d81271102128440f8c110c6a142c3bf8c8690df20ac437488197621aec91c8b5d109a134c3d5881f0512304409b86351145207e387881e90fb2b5c0a786af024e2d5c6208c1f17621424415897b0e2a11c43148c4c90570494619481f8a1e15423bfc5e1137910e66298423087233ac56b8b57111e20fc40f84a10efe20ac42688808eff20fc15384390efe0394305887c903f20fc56b86bb16ae223c368884d0f560a2440f882b8f560a246288bb11056225609b85b0911f10e45ab828d19d62ec2443c713059910e66298423111610e44438b5710f223bc0938c4115ae31446198bcf0c5e049420b936f11c204b2443cad70d7623bc4438c4091170a445ab4887824e314460f8c330da218bc27d93c08873108c21c481f824a30aa21cc83f029e207c43c814f107e23bc0938881109a1eac21d84390c5e221c5a988e3185d221e5698aab0f4220aa21cc83f17562d3c5678c2b043a10e240fc8ef024e307461f8c4f15aa2d5461885090c5e207a440c6d30d762b5a43ed021027e04c47ee90a503ee4b3408a48798a1213fc60a483f907e2aec41f88c1165d20fe5ab829b15ad152e358854a9033141464348018baa30e23fdc4ff0a1630223f5c0e510b51f2607292a28f4313fc56547839d623cec0ea8f14847f08fc1e883d91d711dfe61f8bab0b622b3a221c6b9190d021e05c80868017002c22140858016021206ec00b01b91d960058bf28a3b002c28e475d801622523a7c00b0ec9098e00582628e93002c701431180160c422e7c00b0b9d188e00586228e6b002c67b472f801638d2395c00b1c551c860058e328d7f002c702467b80161d7215bc00b056d135600584d48ce7002ca6645d780161d3a2bdc00b0e6915b60059266813f002c04f402d801600b2220c00b088107c60b181f08ad70a5414b8a488ad31ae4219821d0ad6159e2b485670ada0f322b5c6b90866)) (q (ReplayFast.packedGroup 6 0x19ee475867a921717cc6b448778be621da475c55d139d22363578948819f09540674885887e2502438c6fd1ca9185e28586168d171a2c44246ef8dde2232415c0b1269100ae00a802a84d313f413447f1895a3c2a20cc3f308311f5e46e83108e9f23743a747b7852a1eda14bc297149d1e6e2aa879a8f7f0a4459c47b785222cd23cdc4331cf6377a399c29714991c5614a829714951b9e14a829714a91b562f085310eed178614a82911661177e14a8291167d175636486a90baa1cba2ecc54908f62bf22e6c5cd1852129c60f45d586b617022e9c505196d173625684b31955171e28484ff15d516de27f8b088acf13fc5f041f583ea38fc15c454d9a76333a21bcd3b17810f6e21b8bc0877b13fc2858c70875714142858c7a835b151c643408987560ef404485c304e205ba06ec1ad2379022604480dd0a9a0a5c1ed454d90fe174c1d5888904ee20141de450185220a5c4b743bd8756022406e83bd0b863b2c14a894c87b714042e685e712e90ef604480dd246a179c4da892f13190eae1ed856686eb0a4414b8a3e85430a4414a8b3a850f0a545f541978a0a2e32044c08907b6065a0f8c507124506f66678b7717a224ac53e40898ba60a840cb85e70b9a0224507419781ba065c41580dd032e177c2a683ab03e1065e35d854d01ba174c35781bd050e065c0728b9b1a0a0dd43ac843b109a21fc36a88eb125a1bfc56742878b8e06f62a683ab03e21abc0de82870dd203742a683bd0a0a10ec42686bb11c61b522a6c54d14be022406e8951143115362a6856781ba242c50c454d90fe037470c80dd0d5e06f41d5808910e226ac14386d50a121ba49e0451982ba0ab2280c96712f10ef64fc85d51a2d0eae2e982a1862e2582143c0dd1422175469b41bd81ba174c2e1828711a606f2143cd4b1d9629aa0a8c6d51ab221340f6871d02a207aa044c58901ba174c43f86af0b8607c41508ecb1a9629ac1d58519077a179c4a2897d08e21c54044828712fe274c4b9892b131d0a1e35784710e2a1ccc49b8981050e26421dec87f0ba603740f882a10a320eac2e18ecb1a96386468283bd14d61abc2388dc50e2a140228cc5c30d921532280c501094e333457a8bcd14f624ac5ba4501960233bc5ed8a8512562dfa150c2a107b7179c2ec8a06854303741508509198217844ea43ab89ba170c138812d0756130c08e43ab80ca09dc402411d823604743b742a181ba07c42e98d0510fe170c1d582a087a716f411743ab86ae13741d542b7820a08c2150c87f01ba386415085b71b890a8606e895a83e3174c43f85c30542222413b81f1045e08cc0858e7883e321fc2e982a1111209dc40281f084ef000c2e181f883e303742e982a1125209dc2f38d4b0b863b2c53585010d5e0adc3df83d30dd227dc4d381f112ed0ade43f884f0fae48e44c042778ba60a846a585c31d96222406e8a6b0a0221fc357800307b61b2443b8a0d0336009c72e8a351b9e1bf417982b7046610c406b8d0508e20f4c37387f108a22dd465c8bcd04ee32b21edc87f01ba1e6c65385d30542352c2e18ecb14d614046828dc48543140406e887f032e179c2ec89f314021edc4c184b11339065e28080dd10561aec15086e907b6065c6e243db87b625ac25885e119810f6e2b38d108543037469585e11421065e2e9887f0b86065c1ab84cb0755065e06e882b07b6280c68887b70eb20f3c2e98369194e339c91c884d10aa215c3f7869d0e2e0a8406b81970f1225520fcc5bd06a21cba0cbcd1102c6150c15e851903f2065a1edc0dd0bc218a4508413b82760f6a4e5cd950d59179628585e48ac71c4c2b148a792c612c468e862b18f9140606e85d31aea14044538d4b0bb22b424d8c5090a1631721dec5090779267635d8ee89223141458945df90fe177c4c3482b90fe2c742f089868b6f16dc2f0882a9217178469948eb91d617844fc84ab13c523ae68884ab19cd229e2848505197121c64ce85d517863322415ccc1094e339a3cdc6b90d762c022efc5d51645159e2f089f888bb33840cd8876823b0474064811a877b142c62f40dd8ba60ef422e80dc877b174c1de887f0006170c2ef85bd06a2159c39745df81ca08ca2b3c31909ae01941d645618d561a7c2c98bc688bb171c00188f6877b03742e9800311ee21fc475854701ba174c35785df10e220ac10c85610a2a2bfc453845d0f362d3c14a821d077a129c2b38cfe90570374438879b052a20aa475c0dd0ba6000c47588f78eca0cb406d823291d7174c43f85c70996170c1ab83ab8b7a08cc1d5822e90031424400488f91d6272c65a48519af6223a3c5c6b715550cb63548225044e13543c540dd8b86174c0f380dd0e1e383c382821911ee0d0a06ec90b0ba62aa406e84a10659037600185c30c763a0473180dd10a1242e19681e712150cb60f385d30b86171c488850511a60cb2493c295052e294a27acb1509622bc2196c4f5052e0cb227aca9f10fe371c27a89271c6226c2485c9110962242a571c297148d2aa60f385c691031ec4118425b81ee096a423c12b0592057424f4753963612c457c415982ba056424b47238e460a4c1468a1c8e472aa41478a1e8db314146d643eb8a122eca189c5090a0a2bb20f3c1e709ee174c3a986d906260fac39143138b8618f41898ae307da4afc64883a68ea735b40f38509114d) (q (ReplayFast.packedGroup 6 0x219c308c29508f508f618f80430dd21aec044878f1aea08f44708611190d08f66ba86bb01121b4c42b871710961f1442985b5109a1fbc3d586e90c8606e43e38c871dd218ac5ad8b5916ca1dcc6b68b47047a2d823e3c7770f6e17662ec8b208c231aec04486d3109a1abc316862b1b92299451b843309df13bc30888da8f1f0c7c02180890f1e35d437482950e5211ea3c7c31f1aea1aec02180890dd2104e3148462878f0f1c209431f863e003e072800e88c70a54643431f863e0ce402186bb01120c7c26b80e501be1ba46cb8c870c5a18ac5338733146d0c8e2318dc106461caa26bc0e509ad065e0cb862d151a28fc399c1631c410c7e044804301ca1ccc14a871f063e381c044804301ca1ccc14a871f063e065e374847b032e1ba43578a430536265c546431f8c8a0394442851110ba0c7c6e0473381ca010c14a86bb01121ba438f8d99190e1ca63158c8a8e3f1ba435d86291b3e11ec17984f71b81185604486e90957007c23d43178942147418b84aa8a3b1aec369884d0d5e3c32255c4ab096a12b463344ab980e12ac605443f8c8213746a583150f1e496c20292bf07490f5e7ae8f650c323cea17cc62b077d0a5e62d8c0518aa0a5c2ab896a852f316c0c789be829307dc0ca81ea827704ec66d84b5184504ee2568c4081ab31e42558c6880871aec17c813b07ae035437480890da62134021895517a2230469d40438086387435d86d30c8605242ad858505e62f44284890d17b61edc774414990a616d438f861480871aec36988530b6a21343f786e909ba14744aa8297087e352c2f983eb0086321c39984a70d9605247f5443f92aa1ba421f8d3b246a29c412f89268a3b190c54e843f0a12147430acbdb130226822b5c8dd13d208bc185831b0e5d0356269850d01ca037c394846308ca251c18e80d50e5510fe5e68bc904be267a1ebc6bb087e0be409d820f1c3a0224368884d07ae36741798bd117ba1fbc46243d78d76387404486d1109a1ba41eb856b149e18b414b456b8d760224368884b0f8a214c2da86e90c2a14243e385490ad608f449347c7811218b454d823d14910f5e35d8e1d0da221343f783d70e3e2f045ec8509089a340406b88b28e3f214c2da884d0fde1aec30a85090e2b23142ecc6cb05e6035c2b3c8591091083e31d85fd0ee61d7c10784cf9c12086221fc13b0c760be426983db81ca1ca435184ce82772fd45ee86bb02760224369884d0aaa1abc1ed88db16890f6e2198bd087af2f4c1ed413b85f2134c072850d08be119435d82f3087e10c407280890d5e1b4c405884d11be159c5f0813b063f0c7c3ae413b8f521c7c5db899d0c560ed409d923a85f30f5c91686e90d76022435786d1109a214c42585b50f8a0be42ec89650e2a20f44708c870c5a25545268a49121a08f41798d9d15351c5638a8bdc8ecb0bcc3a7471585f21aec1eb8089245a17644b286e90d9e1c543b28c871dd225245e6890d05e6121a3b2c965245a1b4442687ef0eca08cc3548777115621223b2c965245a1b4442687ef01ae1b2c3bb471585f2190c35d83d7011248b4368884d0bb2259442985b50fde35b430a890d0d96176e17980d70bb518565d28bc912de267a2ecc0e517be1854374808909ae176230ac0df0672254226bc8e101bf1f5c46e80df0466118c191872e85f3022435d83d7245a0be4368884d103a135c5d38bd70f8e2f0226bc2f901120f5c35d922d17ea25944c842f98d760f5c0448bdf245a0be404486e9136a176217cc0e505421b44426881d10160bcc6e08511029e0be42f043d78c2a1ba435d80890d5e1b4c42688530b6a135c3fa88d307ae2f6c41e864313422a744c043d792ca1aec36988530b6a21343f786e90a3a25343f789650a3a48d446783d704be249c6a5841f0e29147646e851d04661aa411387648a3b035c07080db0d961472469c9650d760224374877311a6238464348d38bfa234c4a8477391ba23da26bc61508c3039426b8317862e1dcc23087051b792646369884b109a1ba435789908c2b1ba435d80890d5e1b4c426861512ca26ac21d89b58c522fd24d5c7b70d7618545fa89650fea1aec369884d10961ba4357879b0eed1856369884d0f521abc07284d71736185448bc8b3122d2676374843b1e1a35ba48bc5550dd2207442187670862245a46cc30f0e5d121e32084871d851d9611284d51091147632188d90c461d9428e8bcd133e17cc12f8bc893231e6c5e84615976e2f9c5eb861517c1260e3ad8b1e9303097c5ec497992f229e24bbc977001b00344ca497998420a6c5b949758e5e08ba22ec5f308b925c65f5923712ad0f5e37486af13460f5c4b849738c5a1dfa4b7c557031e25ae19e859e92cf18fc38382a70b2a39aa4b0c1ab2371256e4a781e48b93172408c49578a0a335a4aac62d0c4e295a47fc62711fd2546316862b149525366438ee90c5a295a4a4c6270c562eea11ec4330d7608f24a0c431089d24be3158ae488ff1ba456a843b086f18b43158a22852f0a5c21b423d8aae340419e859f047a11fa41eca4f17aa0f5e3168ee686730ce41eb883c92473934520483d92ae2e5a2e4c1311c41037e06f874f10921aa441e43618ab60d82144c6cf051100f6258803c86f70dec2e448eb816a327a071c6b901c51bbe34686ee8a430fd42904419816610622cbc0ab0b2d) (ReplayFast.packedGroup 6 0x2fd435d86d3109a09ac36786af097e09ac4b2862903e210d40a741f18aaa1ba44878dde829f187c59b413b84d62f4206ac4c7103d010e021801b14be0354470801f01121ba454f847a81ab1aec06a80890da621343d5801b029e190c42b87170372010c52f86af052a07c409d8b6683e33c34631414f81aa0224374814f0a120a5423d813b078d053e00d804314be02243748d930eee12aa06ac14f07d607c4374808901aa11ea0f8c2911689053e0218a5f0035010e00d86e90112010c0a788e103e2240c6ba847a83e302240f884b514ce11ec27b892c83e30224072892d09ee11ec534877d14b9053e021801b0dd202240a781f11aea11ec31486270c56229c11e8c7918ae1dcc2598c0a847b18ac25a84b1180a1dcc6c941f18112128407280df125a1de427b851d05e61d6c645414f8086006c04482950d9e1aec0a78ba90da62134429881d0b6a07c42588bb51dc6268c310877308ba0a1c12f8be883e31aec3bb814f894203943bc82f301be202c5fa404380361ba435d8089008623840a78d75153e15220a7c6e90d760224072892d09ee14740f885490c5a225c188404380861ba435d8089029e037c6ba82950a9218ac91c884d0f56190c42b871703722d9a0a7c6e90d7602240a781f11aea1524314872883e3039438f851d1915053e14a804282771ba4315850708f5010e37486bb0112010c4a88d9b11c21522021cd9b0dd21aec04480430a9203563158bbe8087366c021808900361bd406a85e10f7e106c0a740d58d761b4442985b50dd21dcc22e88a3131a2cf412f897080871aec0448d9b0086006c0448bf50d761b4442686d509820c7a021c6af0da22674426401b8d76022402186d3109a215c3d58717047a128406a813b00362ebc0f8843f0b9907c62508baf0c8206e42e4401b808608f406a86bb01121b4c42686e9003607c414a8297094e0a844b98a8085431ba4314880b0892321a14bc089008608f406a801b037a07c60f8862909dd07c635d86d3109a1ba43bf883c803704ec07284a1003504ee25086bb01121b4c42b871710a616d442687ab0dd204ec2318baf187a0a4c316892b111611ec9e9853f16da129c5bd413b8276214420986bb0276214431486d310ae1c5c42687ab0dd219140dc877f120904ee25086bb01ca21b475e8da10275035611e8043052e03540f882a1062e18b43158dc9094e299218bc043047a0a5c0f880d50c2a0a8604480e506960a54150862d0c5629742568a6485431aec369884d0dd21abc23d87fb095a3c3427f8c6483e30a5c11e86bb00860224369884d0f561ba41508c3d12060a4c495847b03e22412150c0d5047a022407284d7062d035614b823d0d76010c04486d3109a1ba43578a6901aa003c3088295054220044be8f0d1b12298a06ac0d510a2104e61e8d891115035625086bb01121b4c42686af01ca245c06a4297847a1aec02180890da6213437486af08260a5c3c784a7052a3c343bf862718d51e3e021823d08260a5c06f89630c290a5e35d80890da6037c42686af0ee635b414b84a7096622dc60342978d761b4c42985b5109a1abc45b829688c7037c32186cf11321dcc54e8ca71116097c44740df81ca037a209c23d0942010c231875908261e3c30ac2950c291e3e072801a8b932ddc2538b8089df33142538ce888c708f42508043011218fc20983db003e1aec369884d0dd21abc23184a7052a3c343bf862918d1118e35d86e91b26118a209c23d09421aec044841309ee36646ba880b01ca37e2209c23d0d76010c04486d3109a1ba420980d4863f1abc072891681ab1abc14a8f0d01a908f6277823d063e14240dec6bb01121b4c42687ab037913be11e831f0d76010c04486d3109a1fbc3d586e911c211ec31681bd148e0a0454342a18112372423142818b921b2a11ec31f00860224150823d0502142435d86d3109a1eac32188570e2e1e3a140c6bb01121b4c42687ab0c86215c38b81b90fde213c5bb86e90d5e176447f8b7e847b1aec02180890da621343d582a10c86215c38b81b9047a0c7c42985b50fde199414087b685430c7c0218089054213bc284883d8c8a1fd635d86d310ae1c5c42687ab0f1f06e45bb44ef863e007a140c4f70e1e2adc5b582a705360a0473542a1847a0c7c0218089054213bc3c7879b0f8f18a43138d328f371aec3698733909a1846374877e89df143c38788a10f3616541538967050339f4088828085430c7c02186bb01121b4c42687ab0dd21e6c150847b0c5613bc637812502310f1e3148c8a844308841e344ef8c5218ac5af423d863e1aec02180890da621343d5823d0c221f1c47084ef1e12046409b8e2089df1aec369884d0dd2321c31687330fea18b453f84ef14791fd60b18e21148d13be21984ee8e6728e43998a748f8f190435d86d310ae1c5c42985b5109a1fbc3d581b91e121f1c77487b78f6e17645c047b796ea2da43b98d6d1692263c4b78b708c231edc04486110dee1bcc56885090dd2255c4e68d8914e9184635d80890dd2184414a8e07190d184637486290c211ede04486450f6e1aec36988570e2e21343d587d783723c223dbc6bb01121b4c42686e90f360a8464387b70fae2df43998cda8faf10cc5ca84ef8d761abc27747b796de1ccc4ae479b8d761b4c425884d0dd21abc314847b0eee1e6c3db478f8dd2))))) (q (q (q (ReplayFast.packedGroup 6 0x5600686d9002904de3068a2a802b1ba400680150112048466b87530112003409086e9002a335c25080e5035a1de417989828243003408cc2951585010e6c18aee80371d4c66b40158c5218ac570400d8036003400a80430d760224369884d06721bc437986f70a99010e00a801b0779005600a801b0d76022402186d310ae1c5c08c86e7154207d46a14119801a048419c86bb0086022436988570e2e046400a801b01aa10fc60d8137027605b471f8c2082db1aec04486d3109a1fbc3d589950502278209bc6bb01121b4c42687ef0f5629e452082811505048600a8a9f002a006c37381208233003400d811907560ce417f4119802a006c373800d0d76022408c80430da6213442b87ab0e2e0ce409b847b03722e3c547829b02da48c20dcc6bb01121b4c42b871703a606e4258816327a638844ca41d3854229020dcca791562274a08cc01500361b9c35d808902321b4c42b8717026e11ec49182a114cd04de35d80890da6215c38b86ed13a22e3c0b193d31329046600a801b0dce1aec0448a551c960462006c01500361aec04486af00861b4c42688570f561c5c373800d152a04dc5c9829b2462187c0b6c1d3057104de27f8cfc801b005400d821d0d76010c04486d310ae1c5c42687ab103a06e409b84f704420034284816c801b0394269846505e615e4456800c826f006c00a86e70d760224369884d08f604dc416422189fe2a2210ec6bb0086022436988570e2e005400d821d152a343c0b193d31401087637382211de60872110c0890c6e2a3c520816314a1087637386bb01121b4c42b8717109a1eac4168c8713a2060c4bb41b98c6e2a820b6c6bb01121b4c42b8717027725e44e941378dda27440c189948243022414b41199b62321a06cc6ef190d005600d86bb011204ec322801501be07c406b80db01c21d3c179831501b21b4c42688570f561fbc38b81b916e62d4428484b308a5036606f808917962eb428484b31476088200ac13b00361aec044811900861b4c42688570f561c5c00a82950242142406c8b728243006c697801b0086022414a8ce308f625646a1813b0232006c021801519c60a5435780d519e2333c5cf84a70ad1005632284d3002a0f6c036806910c1005607284d31ce6048400a844082430394442875c823304ec0e5801b00860a5409b82ff0d76022436988570e2e212c3d1884d0fde1eac18b8cb7171e087414d81192462091c12482bb024205b4098878d0d96115a18bc08902c638fc2d841378d76022436988570e2e21343d586cf01ca09ac5cd86bf1aba0c5c3228136862f058c7108b9e85ff14242e942f58fde13c209dc01b0d76022409d86d3109a215c3d5871705fe190c0dc8b6300361aec09d80890da621343f782f505fe1eac32188570e2e06e44d883170c622dcc5ce877316a22e1c18fc4b300390c5e0448295052d0bfe17f801b192d0bfe45e801b192e04ec044801b0d761b4c42682f5052a26c423d8693103a34bc4488cce85eb003c06f82f5117a325a17ac6bb01121b4c42686af05ea31ec282861f16c50bd614a80890a160a5e671847a850f1bb423d413b80361aec5dc850b0276190c06f8bcb17c636c4143863117fa1dcc6b68bad134e2fdc2598ab30e620072143c0890bbe321a12fc4a7037b28ec2ec413b80362ee42858bf10c6a1aec04486af02761b4a0cbc81d0fde15c434a84508277213430f8b3e826f06e45c7404397fe006e00d813b032e097c09b80430e3606f435d80890da621343748a6d0efd097e0cb86bb0276022436988570e2e21343f787ab0086006c3678645026e1c6c0f888dd01ae038406d81b90c4619ec3a782f3061e0c54397822f0c12043c364825f117e0a9c5bb8b6b1af2173a12fcf09169a08843bb8ee916e904de021801b032e04ec04487c70d761b4c13587330d761b4c42b8717109a1eac3bb81370dd21ddc433847a826f2ddc06cc119026e097a03dc0d900f5065e09d80890086006c0cb871b050e238406a829709a216c40b18a928543058c6a042978d761b4c42687ab0dd218b44958f0908f50a1e00d8043032e1c6c31e86bb0276022436988570e2e21343f787ab050e1dcc0f888dd01c2036c0dc874f061e1cbc117810f103e2d347848220850f1c6c31e87f484bf0c9415d423d80da01a40f441978276010c00d86e90d76022411e80d511c209ac12f8c870c5218b453b860f032d097e35d86d3109a1eac784829b112a046211ec04300360354044801b008604ec31e86bb0da6215c38b884d0f5609ac3eb823d0f361bd431485950b62058c689423d81121ba43bb8c870c52331209dc043003609ac09d823d12aa238437486bb0112321c2848bd0847b022435d801b008609ac09d80d512ca23843748c870c5a296a09dc01b008609ac35d80890d9e04ec46e81f101ae038406d867b0c461d3c179830f0e5e08bc18a810f047a22fc40f8609054e1b4c364884d0b9e1fbc2188bd1089e11442598878847b1aec367896517521b4442687ef04422f420f8c645046607c4354942a8443035c07080db0eca114a0f8c8dd04661d7435488a4803b13cc2ed801c829f070c440413b8036010c09d808917ea1aec369884d10622074135864517a2143c0e586e90d5e155440587d905e60bfc17a83e3075e053c42188db0441053e21a8be48277006c02180890276) (ReplayFast.packedGroup 6 0x81e7c38f430c323e4a0ffc6471b4a0f920face3703e905460a88d4e83eb3d8c1bb91ec83bb1aa417841d3938e0ed44f741bd83060772047c08f035a07fc62981ad037a081c66941bd84e2221c0d681bd03a639c404d8c1319a633d411a80d701c205840fa41d399a6074c103c4a519e907fe04781ad18a6023c0de84a1035a074c25081ad04e2221c11a80d701c204340a0809b1826334c0b081f5083a31b20b0cf0304e227a4321816083eb10cc31386e9080e24220e9ccd30a12074c4118d3483a710cc67a41bd9a8e06b6138871309be201a047c08f18a6348c2108d4682db106c64c408f84e6184c0b681ad04e2232c2f884a109f2348461b8ce51a26023c65e41ad84e21c340d682710d8614649b5865f037a201435586a50d52253c129835503fe318461941bda6d6197c28c82710d861e2406d80e1021a0504156809504c606e41aa835f05d205fc0ff842110ea34220dcd24f04a5013e138804e835b277c11a416d84e205b4027c04f118505b6302870d04e20b3400d823513d2190c0218207117205866d58e5482a32e14490414d9a4a094a0a5c06900de0f9209dc38121bd04de35888d4824347bc8c085912401046657989d3031e331a028c271023a04b201fcceb25261c3413880511196498446184df0d3e08c40868103059a350c626803f02de084c04988bb06ca38dc40a403f84e20144465803f0bd2171201fc27100a2498426f88cb252600fa028c27300a2313201fc2ff0842337c65b8d15007e343a028c613023209c411a84df0e1a277c14c8d4305fe4a4c2108cdf196e2c5c6878b830fda4dbc67c8051171d04663098c4d04e208d42f88271034204349498119164e33bc69b8a11031e0cf479391770702384c8ba411989be046421089f682331c3413882cd0be2068426f929319e2108420e8d15162e31ec19e818f008645dc109809306c90356148899480f7343c5c786ed00f501fe1488b9e80f71acc20085ab05f615c434a879880370b3447282c8801f14243748627001d005627f8cb0801f1a2c2a4400d801e0034594400f801a003c2e3800d01aa005403d800f00361ba4044812100fe04643918a2f026d046626386e90d9e23740f8804301ae036c070822d02320a9c33d874f117e04dc30482f31d82189c3a48af50296250203fc0150242006c320800d01aa1ba40448d4b062a371c92d807f0e4604ea03fc1f100fe036c3a7414b95ea12cc56941218296003406a8121001e1ba40448119026d052e00680d5024201ec00d86e901121abc0a58723190e38646e38ac31466242c32487968297003406a812100f6006c374808908ba371c0a6413799ae2be42598ad681ab003c00685c7002a006c03d800f001a0224357813701aa1c8c23f884d0dd21abc3698dc7110628cc5738d9d076a0bcc30b4137801a01ec00a801b0c76131c00780890ee635b46e3881f0dd21b4c0a6884d0c561fbc56c8add063e2b1203dc00f001a171c007801b002a1ba4006808900f61c8c09b8a2f035904de044800d002a006c007807b041e052c0a881370c5a28845138a73121a1ae421986d105e6212c6ce87c5145a4a9428a88fc826f1c8c3748161026e2b220b0c72310f905465748a25155e2b1c35c862d095a228a0a5c7230dd210dc0a58937157e2b6c56484b3077d01ee374815100f607c42a380db01c20464369874f190e213417986270fde2bd44628b0080f7190c374812102c201ec0b68adb052a0efc64384b30f162a7474f416d8d72097a03dcdb500f50586574816d0885054638781510a1e07c4a1d804282a335b43c587730dd2052c369884d0fde0534315871515b5053608c8c8680f701ec0de8abe82971ba455e8ae915b22b1c25682f8826f12cc66b41218c4e24ba00dc00d002a006c2e384f709a6297c072846505e616dc2f58b9b0f421fc427f8afa80f72af42538abe8037003c006808900f6006c0908b1f002a131c1e785350dd2003404486af0c521d6c6b2843b0802321c17987bd15f22b0c6e388d515ae262c1d181830bee28cc70c86450299006e08c801b15f101ee0068121163e1ba404486290359006e4c18b1f05fa2b9a007c00f002b01ec00d8015001a0ce4189407b8112003400a801b00f61d4c13580e517362bf203dc4f70dae0c4c42680e5103a24443b382f31b81010e0f888dd13d208bc07088d88037005400686e901121b3c00d833900861c8c03d88e71a9613d435b8c870c5a04da03dc00d0112005400d80430e460ce41e786e90dae335c426885510ae18b438e869d0e2e289450f8a2b02c6150c15e83f5016a4d243a1807b143a049451440438672190437486cf03e2035c06d80e10e9e0464179831511ce1b5c66b884d0c4e1fbc2298abd15da2bd40b181511ada32ea00dc1d30242003437480890296010c314801a829b11f40fd864d057a05843d687548297048400686e9011206e203dc163029601ec0a641d38242005400686e9011209ac0728b9b15fa06e666b8629163d04ee5178c86802b003436c813b002a00343a940158112003400a813b02421ba466b86d70c4a18ac4268ad90fde007456e416d852a2af209dc13b002a0034374808901ca037c21b8c8719ae1a4425081ad0efa1de4179816d158a12d456f416d8dd21abc0b68a2b160e0ed430b416d8d5e12d45928aca8277005400680df0e45)) (q (ReplayFast.packedGroup 6 0x64138822f0b7a0924305411987c61c0432281ff0599041e03a864510b90066309800f25260062041c107093d0066041801919d61824138822f03360b1c354811902de160c093820f119a07d2041c271046a07646758271001e08bc0a68dcf010639d20a6c00f04e208bc0ec8ceb01c205341ad8e750e5e27a403a414d82fe003c13880190d92076411786ab0b26038478182250ab617040a6857d1caa36cc32f414d845e1aac2ad89530e02053416441d9803209c43058119033708bc0d48225033505fe13881d90469049e6ba8127135e26ec4d984b102fd076600c81d90c1209c411786ab0d3e3a3c1418119120e1c04166411982321afa0ecc01904e20384117822503b21cd4036806903c601d20ecc22f0d521aac00786c906b60b14129814d8d9234940a6810782061252041c35b0b79006600792930c261c441388019059101fe24c822e8033006404e80d4803309c411a8271020e00640ec820d041201d404f8ceb010e1c44138800f02aa144c34b87510cea1afc00b867d00fe122c24180e101b6164c2dc837b0352020a00cc1d919d61c4428986970ea21afc00b867d0031079610788cc83b31c442a741d58cb609720e9c2330d523b1a0e7c5270a4a15ea0d6c1d3142504ee2d1858c80ff04ec1c3807e82ff26ec4db89ad1372140449c416187020ddc8e3414d8d92053424f413b80fe0df41c48f78825700a4195411d86220c8a08cc119083610844e2411993f210744e040ed851226ea06ac613055901fe03f837f07023e32067cc4f181e107c61a400f99d6003a061c63b1b1d02960528f2681070f8404140a586ee45da040c0190d7d01fe90b838b1ee901ce0398ab51e3606ac8964073a2da1c9488b400f84e207940398271001e01fc0708613045e1a7c11281890d52378c35287110a5a0b34164812b041a066c64284e3010206a4450801707c2020c1bd8a69178e19240f38a0513ca284c4cc89c713de155430e4083a1ee42a40998fe080ff1c4413880cf059101ce13881e504e2003c38882cd04e2003c3098235045e089c352867d0ea2020c08d8271046a08bc11386130d4a003c33e875101060384106820901024b54112819b0cf23b7439a80730e22199415784e313be151429a88a101aa4dac160807f0d7e26f42f78365014a030c0d38ed91ec23d6c7778eb11eba0f540ec40c39c2a44d489e859b188501fe03f82df014a046407680c3166504660b08a1481db069c1bb9134814b43248c080a51f790356138871125ca0b22041c76f108101fe08d84e30a6a01fc11f808301873d9475880a587ee01ea041cead1e1e0fdc054842a80ff01fc09d83810266425a03fc3811fa101ee05292ee80e709c40078711035a17d42fd8613045e08d413986ab0d4a1a7c11382251dba035c07084a113be040c747802d0a5a0b344a78c85041a19f433c80810ea213dc03f807b189a0b3c0a882f3002e0b841e780730106046422987ed0f8a035459980c31db23cec7588eef1e2a031432940c3834e030a06ac9e113ee28244f584330a2e4a92041d10f21923ef4793915b22ee420405581d502d603b203dc07f00f629844de80830f06069c86080c3a0f604cc7db4083a21e3ef40ea915a80ff4dac1b2407b82a20b844c98e15166602cc1eb8b0f06ee1cdc8f7837123cd014661d8234801f09c40f2800e807f0884212400f807e09c400786130255003e138803f001e09cc309805100f6182c37c848080f7201434f86a50d5609c4321808302fd00fe250800f04e2184c4028789044a035c07080d500f601d4466803f0d3e230c2de819f0352284c4e9898513c2022435d8834807f20143c480e10c2601ec03a80d5119a1a7c352803f09c6182438981ce80f70354007807f00f6313203fc8050d523b1c03f407b900a0894354869f0d4a01ec08e857d09c6030c3e040d584e20354309803f09c6095e389801a81ab2014354800f109201fc03d8c4c80ff2014112869f04e2184c250800f1186095c4d88759033606a450989d3128a03541f0850280f7170c305800f09be12846a1807b0c5e1084687407b85fe108465b807f00f5095e27186f90e2609fc91f403f801e00fa0e7c27101b6277c1568a9903720254131411d9092190c1e580c39caa012c1ef8f0312b6030a04dc5ad0115003e007808f84e20792007c09b04e208d406b822f044a0cfc04780890d9e066c0d4848100a2128408e816f0492003a08ec08f04e20cfc04d828904e208d4070822f044a0cfc04486cf023a066c0e781a90902005c78183e1025a43dc7f08c85026642a208ec271110e34c4271811c839f09c411786a5067e022436784810e2604b412b923f0a1e073c04987e10ac20d940fa424984e208d4070822f044a0cfc124416187ae385459980b319e600d4988409b84e208bc11a80e1067e023c1428281110e1a94389809b02c2006a007c0890a0225f412f8987001e25fa140c271067e1b3c271811d058a0b2438080828257047409582c484bf1aec53580890dd214042a441e5867e08d40228067012202ec1568d3082ff05fc0f24083846a03841178225067e093c09580910086020c72a4249890e010c18780750e6904ae08d812b049d091e35982e4822730cc6308c36819f08c4067811284430e041bb918c843b3d241b58f4a806702ac0b24019803200ca107c04d0469) (q (ReplayFast.packedGroup 6 0x4f8435286a10d321a8c1e7864303960bdc18a830f029209ec151807d03d60a740178039293203cc1a4407da7c20ac403683cf0396166403e81df000e0b7416583f1016a069449983490326175c16d833705b22d2c3ff41238d42229432181cb03d2054c1288599032a001c01782b305ba0a8c13c8299024605ac1f88e830c324e2a17bc5850dfa1ab217ad1d723a211ac8ea427793da286a111c369001e088c1538e4300ab01541c4827685e34be449f42e9995e31d417b8c3085cb19a421442c7801e0a9a149c4cd0525020607282c7010104a63858128859f09d40eb42cd84ea1f22127c6c3049d0b2636181898bea0622163c6ab252d0b060558060857b18ec2c281950d090aee1fc935285730d442de42ad9ec213ac77741978866065a0fcc1f9001d0a860c18988852f172c2a9859e85271b14371428f8b522032143c3f107a21d32125c24b058506be98592f708ee0ffc0d78cd4850b024410b427786e63da2134c70b247d04ae009812a82bf103c0af408f811e257a073d2a30d9a088c21e88a901ce4abc07d424f8be21b7a0ccc19909a903ee35386a10aba1b3439080fb005906660ce819883cf190c6c74085810a20420ccc6cd03cd05a69748c250a65002e43b81990be60d5c1d18d6700161352015c63b123205a4015819c8457155c134422986c6384c2bf41ff89c2003a042c43d045202120f3c22b1cc9078e358850703c505b664e82fd19a5020e0418d1f02da313a0ddc1bb1a7d065e35887c2826304c41dc4143813a198a00bc00d0112007c00780170d221aec2a3864f0b8e2be42b187530dae21343f78197089900964028b0d0f11005e6758143002e1bd437b86d3109a1fbc35880250c3e2e2c5bb8b05032f035c3c440178da621340a18197002e338c13b40178d6218bc66880171656342417a8ba0832f04b40a181970d1e1a3435d8a33163607fc4c586370a0a079a0cbcceb049e065a13bcc870a12206465e4197828613e4369884d0d9e1ac46718c871b2229f41dd8a33148e0bd45454143803e158c007401f90fe007c00640d5844609da01ec0b30e75007e0448ceb003d009630f8b90803f009414280d51b2e184c00d878901ae007c01e8ae71902326c5b386bb0962270c451403d8c6a050c01e82fd002e1d4c4fe8197109a209a142c0d51b2e184c00d8b1f1a66344c66286bb138612c44518b94804b0094096c2710a59007e00f86bb15f10356007812d09ba03540ae8200850309c4443420d801e1e2440280e104ed00963098024828700f429886bb1635009603a802481f703ec0a141918322083478b4213899e084a13fce131892104212fc5f31b9d095e152883f067a16ea129d13322e606948dc4227801e0032112c1631585036610382328037006c06c800f04e215aa00fc01f16ee318c4ec8cd10dda0a4441c40d990fe003200dc87f003601d4006402580360034044824f14d2089411380d90049093e1488ae281b333ac00f402581b21bb4643868f0d7600940c18a3281b32ae452386bb03060362113ca6906ea17945ca8287163d08962808a691392262c4cd850b0d761bb40448c8680370034007880504e20894113832d09aa254c380801a8493396c8994241a2c644940d38f44847f17f46e542218c7617f43af421d89821de2106c1911e5a06947a54209852a265a103c0db01c200b20ffc291198507e62f98eca83eb22242f981f883cf060c01241e59d9a067a0f1c2fd0481077619e88f882ff05fc53786311545076614a8291168505860b0821c8377394462941b98a1632720cdc6b10ead05fe31c86331931017e01a805e802b142400a416f8d0e31120acc6b11bd504666258c0f076a30c2083c119020d0536711824e824f0c8446c4119851e0a4c5a14107948a0a3452c40f98d560772076cb9117de0a6c58d40cf86e60e247c1408f913a06ec4684083a456033a040c4d908be1c0c37040559eda0ddc90240258d6215ca00bccd109623482008c63b0b09003e0478271001e1a94117400f802e0044138800f098e03e200bc01104e2221c00b820900ea0834008871304e2003c16484c7023622fc19d401780221c4c02a923f04e208bc00781d7004a006400b89e911ba131c0f2815901a9005e138860b0846005c0cd8c1680ab09c412b8010804b04b4008401989761f52008c2710282003c949861300221c4413882cd04e208d400882090e4e0154012879f00ea0064138822f03ca0f9202ac271046a00441388209004a0064393800f06b60d741048075045e07944634011804a00641388011010208d4304879f010609c411786a903ca3c7c07080550231020600c8011010609c40408234810701b403480751162041a008c271046a00646758025002202040414011802201a4037807507ca23743b140838c121e7c138800f045e066c113822503ca19ec0708735084603b41ac83e51286198450a8c190702081a040c025001e0d6c1388b0d045d009613880250e220b34012871104e208240078235045e1aac34f80830592211c0a6402599d600940938609003209c40078235045e1aac34f82271d1e19ec0408082829b4dac29740818d7e108c30481a9038a020450c8a1508423752040d22706ee3e4a012c011004a01d476e88dd0c160cac040412784e2049c117800f0d9216f43548711059a0b2433c81b8824f) (ReplayFast.packedGroup 6 0x48e4041403b8086001401d917480bf182c211917e808703940218bcf22f5010e02185290d9e45ec002917508ce0df402f8f2703161cf427284b900d7150486440438d9e00048be804300d630ec793406ba2f645f4233800522ea00dc1c190c90a7620243d94043a2f600148ba80431e4e0e0c0894043800a45d407f904308da0df46144005800a45ec021917706e643242a08c36800b039400290c90206410c0868f2709c6010c8bb859708ee00ce035917c800b010c8bb8467000a0434793810302f64322002c467008645dc8bd808f1e4e00cc1e790c907e60de420c87e726964be400283448067010c8bb80e5000239d4170917900660b0c7de408f809a0004033404381ca008e011804d0135008e02682df064e1d8c011806d0042025c001878722b60d7c8bf85f1001e010c43d800d011d026e16f897480f7119c236835f081645f202fc0011875011e8bb82d306aa45e201dc381021a3c9a019c3791b5224fa000c05f1f7a02dc79380b9000245f486483f5027602844f6930f05810006704803308ce00048ba803b1e4e062c39b92f7261605d48bb84932086519c84080d10b4900ee05b8fbd219204fc807813300630c0c840400188ce00c41fb83f3230245dc36d84932086000412c803b22e604ec05d8393058a20fa01dd0c900761cdc98580ef28ce02fc2d2908080773c9c09d893f05823ef405c8282800300c41f991770926410c3e6917b0142011c793800121924c842a0877102ca21fc3dc4031806245ec0d28f27007a4322018c0310076011e25080330d3e1aac046804700f6126c16f8721256d01ee03d8032807700c40198f270076410c03dc255256d00ee86485410532119c09d80a11c4a389c0008761264249c428d85230ee21cf419a8427096e059416086310a0e2402000d0c908ce04ec05080f101de08dc00082a7055e00ea018d0c922e6119c09d80a1006245ec242848922ee0ca4821403180623c9c05d9165056a026c7de854100f500c604d8fbd02760284018930f0f65026e05b80b91e4e459486482b5007a45ec053811e807b12140f691768077150433387b2806700f402f8fbd006645d404d803b1c520fdc1f983f1230245dc8bc848f09220f74177403b8136017c7de803322ea012c01d917b04a23c9c86485410172459401e813b014238a405e87b3068e1d04332866d0ce2146c8c0917f084e07141e782e30b4102f61288f27006a443a053c82b02d5026e704803c806700ec8bd82511e4e017c7de90c90a8202e48b2803d02760bcc04d818b0e7a1d0424e851b11d60a1c8c0917905ce00cc15782b522e6385c29b8355027a16a41d6408b87e245e2038c46f01fe410a02fc1cb219100ee0d2805f00e245dc01e90c91f7a3c9c1f984a10276028471382b103da1d1c3f3803b22ea022c21383cf07aa3a948bc403b927e1ce4246873725ee00c41f983d9007605d409f8429042a05140a38633037d017e0389177016e02e402f803d00e245dc04d917507e604ec05087370e82146c0538429085a0f3c05e41ed88ce12240bdc597208502f629a92f70276024c34191791176119c74640a7a5ee00f403880b7013645d405c91651e4e45dc71486650cda19c48c0917f073607142c485a1294a11543ce9178813702dc79391770276028401b805d25f20fcc050935280e300f409d80931c521f342429175013645fc0388fbd016e02e4793828322ca0afc338873f02f613a48bc84050b1217b42b7910e80e338a4049803d013645fc3e69175090a04ec05083d900e2459405d8f27056602f48c080a7080a45e43c0834c817b0fdc17240a7a2ea0f6401e813b014238a407582ed22f20fc4213808b8a6a22ea038c03d00e238a4049809b22fe121409d81ed0ce2022c1cb80bc81171f740458c510b6607f204dc485072a026c3ee403da2fa00f429e90c8807b45f413c917704f63ef401e83f502760b2c79380bb22ca0a8c3f387e526962de43a280a722f20b641ea8e8d0ffe11dc84092cd2085029e05383cf07b20ecc1709174854704ec050809305450b2e1fa813b0142024c15887e70547109c1e783d507b245e43419174807b460401e916501760a8a159c7e7056304ec17842a39e4e432409d829d848a1cdc49f403d827619b401e90c884f709e48bb917d027602e48b290c904f60a748c0866d00790a768be9179017202dc793829d00bf3c9c4f6805f221d0a761fa813b01421cdc3a092f70a36529421685890cca1b9213dc3f502760284049829d084e0f3c7164005800a1eca13cd17d07ea09e47de80b922ca09ec14ed0c9048a1f8a13dc13b014210b447585a70cca46048bf85a90dc909e68be83f5027602849a487e303be109a09dc13b22f60e247938251a19202dc7de81cb812204fc0c9900e8277072c09d917f07160dfc7939175017602dc3e691651f7a43248be86710a7a0fd4050842b03bf0f3c1ea83c522f104ee0e58093027616a4331413b8396024c0468e2904a2077c8ba827d0682162409d827922ca02e47de90c9027e403c02685d484f345f48c080a10cda195a128c1cb0f9a45d40efc381034a3c9a0e5c0a5034b02dc7de90c9021a04fc807419382661ec484040a7814e443a0b5c7e30eda02b42a0816503f60cd20a9c2752371048e384886281e71b0c36e407d894a320a01cc389102d00be3508ec70246)))) (q (q (ReplayFast.packedGroup 6 0x9c39a4023803623ca004c38301564c3c01940058bea048a000c235004600248ba803122ee000482180ff1e4e011c1fa917d092621fc0a6400181b603a401a908100763c9c02290c9006245dc0048023000a0004033839922fe0174022806707324a141e088b90e9e207c50580d5045d00ee011803a806b0c0c0118201000900ce01b87b280630cc40048023000a0004714803500623ef402483c10066410c06480ff103e1d3c13483a500bd00ce002802322f600248ba836d08de00f461480332102032c2d28218807b008c8bd846f01d20cc40049175000a125c29387b10066420201ac00111723ef4018c02322f600248ba836d000a14d41f9803d0152011c2138f270fce03fc9a588b52085002601a9177004645ec00083f306e600c43f387e325f201048bc80431f7a24fc79380ff208611bc004404387ba22e2018c03522ee00c4011917b06e60fcc0028535009a3c9c05780570086109c7de9179079e24fc39e84e5003e12e423587af22f9013601a9177004645ec07f90430f964322018c02322f60dcc1f9800105c245e402087e700863c9c03b830721920b0c01884188087001429a80af00ae00c42134041804645ec1b980050a6a4d2c97c8e8d00e23c9c49f90c900de3ef201ac035009a3c9a01ac0411f7a010c0ef802322f60e2449f87410a36028c0028535084e0fd48be85a500690106011917b009a3c9c05783890082015a026c04d00020e4c033404385be008c8bd80050a6a000405f80c9208601847de88b9008601ec07787610a36015c03b8f2680af000445c802322f6001429a80af0712015a021c36907260e4479380af00ae010c3f34061819600d601a908080470184035808322ea1164011408380d601840868f27008e0fd41f8917d1d9e45e2030c005021a3c9c29a917700d602941f980af008e45d422c8083079e0182041c04722ea02bc002853500020b0c73a8fbd05c224fc8bc874107aa1eb2035c4dd0009011e0028535008d015e1e783dd0116109a01ac1332191001601a917b00d60012018c3d51f7900160189175006a45ec0028369219202cc02b8393073e03fc8bb917f208611bc1f980090eda1f8c0b283b10b4e0abc332866f22c9002697b930b068a00240774057a192015c8be803122ea00d400283691e4e01bc7de811b02b6064a037c0b3000222e41e783dd22f20fc4030c041084d015e8648035006245d4002805722f6410c23685390a2a0da408d8393073e45dc24b917f035e27743fe84b90fc6179c3a5405781660fd401a917b0a7200c48ba800506d2000407f8f2700ae109c1e782c3053a3ef202bc0b300831f9c97c9489221d00c601a917b000a0da4018917d0a720fd48648041208603fc793804783161d0428d804680830fd429c846d0a4202cc27387e9007a109a018d0c905e600d400280312086056c07f83a5081649e2018c031007a00140208f27006a45ec2a080b306d2039402b846728ce00cc3b091770a36148c1cc8357085e12e48bf866511c5015e02b803522f615040998fbd0166059401e800500823c9c074836901ca01bc3f38419084e10bc8bb83f707e219941cc918122f245fc0ed84051252096403088f5163101be02b803522f615040998fbd016605940208f27000a4d2c99088b527b645dc2058399030a01868bf800111720bcc8b9829b221e3b0c2b78b8c80af00f400280411e4e03a401a917b0a8202cc1b480010ee21dd49a593210a3622d4213842f22ee0fdc1f88665073246048bc917f00de0b9c33885d722ca09643dd8157050a4204a338467041a059a020c0e9006a00ee02b811a806b001425084cb021a040c8648f27208600d48bb838f072a45d48bf806122fa010401d908080c3062c3a0851b0a7a0fd4023c03d0e99010620581570a5500ee0c58739091a1cdc9858003016600047128e2728ce4f6c3608245269245f41fb91810bae45cc11d803b221e00f4020403b85aa0b5c3284035a192040c821810d1e4e02cc00284cb0b2e11dc8be803b0736011c840803500bb04cc7de4035821a3c9c8648103208602cc00284cb0b2e11dc8be803b0736011c8408369018a45fc179847308f2138425080e51c4a389c0d482c10e6e4bdc98593db221e00d402e917907ba3a9202ec4f905b23a8c705858b043e0f341e48e9313ad011e793800506d221cc8bc82bb00874be40d480608077040c82190c9021a3c9c2cb847722fa0fcc19880b3000a38947139175074e00dc0c582d104c2170c39b873925f24c2c018859708e611e405980c527b60f0c10f85590f6a0cca019cbfb02e900168648005007600ca002c00522ea00f600083cf11720f647de40338086040c821803d099a30a4002917508ce00cc1688046806703940218467021a3c9c0029175006e02ac02e8739091a1cdc25084f901ae0c04219844d0fda1f14019917706aa45e404190811296044c8bb8467094238a48be8e850fbe034c35a80eb24de1052041c71926164f6c3ff86c11d0900ce021810d1e4e00148ba80370156017439b803d035e00ca01ec043000a45d407284e3021a432479380830cca00ec01b80ab00ba1d0428d803d0e9645f2041c00522ea010c072810d1e4e00dc86480ab0206410c2718467094213e406b803b00ba1cdc39c930b091a03c40778009018e017c2b28c93060a0f3c226861b10aa) (q (ReplayFast.packedGroup 6 0x340a041c0351a0501a668689f3031e2c4a01dc2910075011e38584df008d00ae362802a80971ac4489402d83fe09ca00bc87f002d008607284c100fa10f422f87790e0a1e1472a80e5047201a403e87eb087a21a4260821d010600843c2804b24fe00b416f8d550d7e181c14f408384960872040ca0b02b101f621e87db125a0c2421e89150e0a116c11e872a80f726a40b189fa801717cc005407781c633d2038c445139500860108db8803b00743f9406f84260a02035c0e519d6216c0064067812e098c0af4065937a31440f98de48043009c010830d02550186098879080bf058c4d2405989f62b3202bc39f0291015627d8246809b13348ea404784ea201a022c5f113b501061538152807f346458c403583ca00d2015c2750101007617d8c94803317fc0f040078be203ca001c01b003a17ec00c85ef000e000c50b81ba8033000c00e8019040201042f7802b000e18ec263806a8057001c00e8003142e0a3a00cc003008200641f78e2d07e204d200cc01d0bf617bc00d8d3f008a006400380030082011c33c804d0402015408c81ad00ae05840158151007e042408781ab031e3b7c0608ec8805717bc01540579b5606740c84055803200740238679009a1c3c020863b1ad6472402a8f7a808f011400e85ef008218ec33285350056015c02c805f231e02bc0238c492319017e02f8c49229219dc87c405f8a6a017c87a80af008d017e0558535008e0e84906405980ae010431d801907423dea02bc0410e1e18ec34280190cca14d402b8f05016610ac1ea83d11d6e3dc405c82c280af010400e85fb003606b402285ef0056000c02b9193034e453202bc01d008201142f7802b000e17ec00d81ad00b214d402b4059a32e069c8a840578bf606b408c80590cca4ebc9f284ed09ce147c32a83b5193901569a992f90f264522026c04d1e0a02c47a5404d815a02ac86b404783160e040c64045800614345cc401d800e007426980410b0d007600182008033000c100810d022208d2003c219000701046f0870f008e01540ae8007000615145a040038006013402a85ef0286056c0ab80190bfa1f7400e80411bc21454387801b1a7e154450d8cf50a1a00ac6548045067a44048cb90b120d233cc059818f264d015600c80030bde17f43ee804d003a14540208e09194a006c69f8cf500aa14342a28ca9008a0cf4911806506fa01dc90940558032329402382430e1e01046f082a9000e2d02022cd3f1896303c1158c3080070064001863b0e1e0114023863b0e1e02747658e6e809b17ec00c80030c761c3c0228d6d028635f2023c047003218ec3878169009a17bc02a81430d0901566528684809b006402381690099011e0418019000638242eb870f274d0116704856c8033000c00c81cf00ad006602f800300aa1c3c00e85250c7635b47378d87003601143878019008239640e38d87008e00ac50d8e39048101162fe870f01760af403384c7008a1aa415b836080bf1c3c31d86851ada149433140558a4a149c31d870f0ce60154723816e80ab1494293809e8007237402a8003001e18ec3878e491ada017c34240038c7617f41a180030986017a02ac097012a14ca00ec01d0c9218ec38786850c9201c4007836e803b1924020863b0e1e01ec340801d00aa01842f781a101ce00aa030c06f0082015429285270ce6192400d8d7d00e20074387863b0d0217bc69f8de10cca14d40308485092609f41b0858480c31924000859b21c2479c67980b3010e3f4c1ea842a80ab1924387863b0d0217bc03887dd003a006c03d8d7d1a7e314c67a833d0d2e14342a28cd3094a47a200ec649003601ec0458d7d0e1e18ec34085ef1a7e01c428a804118a606e402a806119ea00742a28696803b34fc629833d0aa21434669807d094a1fdc3fc82e90fde007202ac70f00321c3c31d868100e2015408588590579015629382670556131c2f7805503020404111823280ab131c133804106c20454070822d0cb2390c175805481171924041c071001d01ee324807100823784003815d001e0aa2038c63b0bfa0d0a037c70f0c9218ec342404191fa143c31d870f1ada1c1c3d286a30d421a9401782f703a20102036c69b030d01ae1b283a1082209fc1b1858480cb033c91140618d7a33d202fc0970cc5017600d8c5280af0884007404d8c761d7a024c9611ead011e2fd84c48087069c69340418c7a0fa409780b91cad00f660181631a4500ee35884690a96186c40d4035831e0002019c6c71bb1008e0f280008017002c11f830b0036078449d855f0d5225b406c400b83c2006c50d800b000639e2005c00b03c2008a005c0030016196c019400b8016000c1088db30cba1f3c12e4033806600d47c981b122b100d60db81b31e4100ce8e68f55036a44c2005c1e100063384763855b033a006c50d88f303a9000e0f0801b006a002c03680691192000c034806d105e073444e400b801600cc18d830b02161d72019c00b0216224a005c00b0f4e160a005c1e10036002c43b8d3f000200d41c9865b0065002e03284cb00760e4c01e800b07a500f6032803b02f206640cf403b8b06097c2af80fb033d00d611f893b07260c6c1ce86a90b7e00d447d8622806b08fc1ce893b072616fc31d801b03c201b4034800303d222740828e52806309c4018403383820482018c0290042) (ReplayFast.packedGroup 6 0x29404f809b08d2186c00f8435024a21bc073808300b224241d782f3016e128441b4015800e000c008888d013e02a404d80b301b60172008c63f0021000e04380ad007a000c4468013011601140f7801f014a027c00a80a70f2900f600980a5010e02b427c809f003e022c359843b0f7a00f2008c0a30021027e04f80e3017d027e31280170c5a027c05180110025027e0428627002d02264778cec81030174027c271001900d6359801e8043013c01587eb001e02a4052802b010202fc027800f0d6209ac52f809b016602ac01080bb006a11c404b87170112308404f40ab810200ac01080aa80fb039403e408181ca00ac03ec0a30239019e3888844809f1184072843d097a013c43587eb0516019c2fb80e8809f00ac03e804f19d602b2027c02b00fa037c015809b017e02f42a9804f00fa02ac0408439000e0bcc375819a810300ac05f80bd0aa6013c03e80ab087a33ac04082f30fb502062bb88250e2e022c0098087007b00f49e9406781ca019c25e80070dd600ac04d877905e61df403e804f015e33ac0568081014603a2040c0bf010202f2074c4bd0ed21bfc3bc83190fd610f41ab8abb10d5019e25e87690dfe00ac21e877906321df443487eb0722180c6aa88f10d92096c07a852f0b26019a073c6b301c1038e314801681c313ec1c240df808a004a06dc125018500fe1c6803e81b30ddc01f40d5870200fa069c38b007d03462f1803e819f108401f40cb871200fa064c4a9007d031e257803e81871bb448f40c190fe02a204dc4ff000d025e20d803e806b026c1048096801b003401a40bf801a34d2022c00d0089020e006808280ef003403b403d801a00f205ec00d1a7d02ee0068e408173003415040b7801a05b2059c00d03b102be006817e815b003408340ab801a2a5a054c00d1c85029e0068e38814b00346e940a3801a25b2050c00d1605027e0068bec813700345de4097801a31fa04ac00d15ed022e0068a1a811300345484087801a300a042c00d1a8d01ee0068c9c80e700345d1406f801a33d2035c00d1a4501760068b2c803f0034669401b801a28c200bc00d1a89004e553800d803621fc009800d044e158c00f401380d6022400b8d13198a12c436b88550d3a21343d487ef00ba001c58280d700c2216c674800d099609c400990e5034619aa036c00300dd00d611b80351a7d01968f191df09d6425a02ec87f044d015e17d803e809f03945cd4041821a07dc09c403f809e00fc020870b04ea137c37086c3188d010643f800f1762017401f86c30312015c0208c410d6226f456b8c5103f618bc76a8b56808301740208e9d007d012e58587170095015e02b84f880bb311c027c58910fe26f456b818f10fe023c01f4041937a010401f86fd0e0a0cbc628800f009e07ec5d8404f8082190c007887f107e310435886450c4a013c6088b571da613f4003404f801e2ec2020c041001e2ec45308c4d137a013c6208b57007e0ea41648c4680af00ac01f4041801e0102027c00f0e0a1bf401f8daf00830844032887f001e00fc41f8040807f0174629887f05110046008803e808b286c0c18d34807f33840e985810aba081a017c02f0bf6013a017c5fb0e1200fc31d802f008a247201fc5fb0c761c24344402f8e1200440368ec7002300fc321801100ae07a40be802f03e2043c117402f80ae190c00880c30bde07ac0ca8177005e17f42fd80870006006c43f8e43054e2f3c87891431eda461c0d3807a80af004449a402f807e190c288831d07d9004643f85fd03ee00fc017864300ae19fc23a801080af17bc0d085fb010e003401f80030bfa015c13b810f03e1015e0068baf179e01cc50d403f90fe037c72c803f0cfe072474c403f8006037c72c8011007e082c16188710a262ada01fc6430022021c2fd80570bde006c00181a112f60b0c70b8e43143622bc01f9111010a459a01fcd3f007e063c0b18ac0802300442ae81e711ba081c2b34087801e17f444f408583623ca2037c06f001d020e6698d2300aa2e8a03cc80f12e900c66b081848027004c0184033849e1c0474e401d8e123602003c01d1a1605cc4f88b11003a342c0038c3304ea23d4041401d803633fc367808a800f007467f800701150076003801b1a15001e00386c3031200cc26f801c8067001c361803304ea04a2019c00706ce0076684842119f5001e019800706d2181400e80791621007667f826d17ca021c1668cb0800f00cc67f8d0313e2001c384807916220f9c46b892509f2336465886bd067a00745c1407993e2340c0c78237011d00ce68189f106d200cc68487090c7617ec03c824d03422c4466c822903b900ce4f88d03084233ec26f83e704e62c440428be4800f001c68584b3096a12b46588cfb14be3362003c4a104e62f940038cff010e32c4015c2751d2d001e0038cb1095e129467d82cf19b1001e4f884a104e62f940198b11005633642548cfb0e16000c0038d091a0602160fd829504062e2a019c4a1127a0f9c363826f006633ec37084af09521bec3818cb1010a3362043c9f1010e0a5400a86b1002e342c0b98b1119c6341c16485550c52340c21d85cb03c620a409b8c770b3a30cc3248930811f09d40114015888e0052043c0870117005c685408799c634244f885dd0c5e111c6838015052a34ec09b883b186637b4325827511ea))) (q (ReplayFast.packedGroup 6 0xc163800d001600447ab400980060034163800b1eae00248e880130023032c0264009858e003400580d91ead001e0068589000e002c1638f5700220024009ce1301aa473a008c007058e002c2c481a1001a00448ed80130492006a009c8e90005004600185890012103447486608013003400580251ead001e0018589034200040068015000e119c94983b700124a6400881c51d120d4c29740118b12003404e815702b60a14330909520ae43748dc91db018a02c41fb94a88013000c0039293054e000c2c48007001213246f7801900420684000800d002a476c8ea8e8923ae0d4c1cc827d08063d5c8e780370a7232f403482fd049200e2004c00310ca1bec1db84c925261b14233800d1d36198404e8d6106a610248ea91d323ae46e46a68539016a01c41fd92b12129001e0018589001a00a401682731b0a001c3308d61081e103417a4007800600b413980290b120684000800d002a009c20280070062102c8ed91d523a61dec86e858f07fa473c00491d907323d5a003c0030b1200a40168027080a09cc0068011019a05c484a91d323ae13ac0034011805200b4013858903420004006802f0b1e00448ea905708da475a008c003034200042028273002a3584155877b02aa001c032801123ee47f48f990e707320ff400482ac8023004c008402fa0be47fc23691fa804f000c13985890342000400680151d1205c401880268053000c2c4802909c2000c006801504e636143308ce51ac2103c01940298006003400a8029005a09cc017817100663392014c00300521384017c003001a0054139803111da3392014c015005200b4672802f0a7a15048fb402fa1d6000c6c2858903420004006858f21d20e641fb802f0067475c29c91d4805f000c1398e17042e30b481b805b1e0100b627080028053000c2c481a1000200545568ce509c2000404c853b21c2166c875402780020264556846d1ae5009606c91d08047002c06a8f568027004c0c78088803f0a9c00bc02d00050036001802d001900466a98b1a801b21fc001800d0066000c00b8011001a00bc70f85bb003e217c1088e9b00f227a404782df0085007e70f801703ca27b200bc00300560c94006802f1c3e0054076800b0ad632242ff801709c2084415281e50946000406e91f8802f000c127870115390046006801713d215ac11788dd024e004200bc003001a00bc70f821109b6005c7a34011800600340178026801b000c0158595001a0c9402b8023054a005407680c909f22c843f788130fda200c01280110006007c2dd8005001a009e00a80ed012e033c64d4011819200540a58079000e00a40d18010804b000c2ca800d064a015c01182a5002a03b406484f91642203c3f788130fda200c00f85bb0d86002c0a082051296001c0648015002301840084023800600342ca801501da008419280c700ae008c26691e1041e1d8c06c91e88047000c0068021064a005407680c7001613347af401f800600342c4801f0c0a1c244198003001a165470f801500560a9435e80ed0192162412b855301a213e419280570866112c3f985ab0b5e16d42ba803f034e0a5a00fc0031c3e165400680d100560a4c192825700ae47b470991e4801b000c2ca8e1f002a03b400685f90c0216ec00f82a5004213e4011818f004a2ae45618b2b0dda0a342a0804a804b000c2fc85bb1c3e008c0c7826503ca132430080251d3602641a78078804b000c2fc85bb1c3e008c0c784c90c0246f456181fb1655007e001801501da00ac19284a309c200342fc85bb1c3e023c0c7822521c900360018def054a0054076800d0056138419284a323f10036001800d11ea16ea00dc7d1141d005e0f98c00802b011c001401393ce145c4fe40118a52003c43f8325054a03b406384f30a2e427c3f781251026150c5a2400b80160144001802b03ee024400884cd029e005400b801301fe01fa009c00303ae004a00ac0030122075c93e401390fe003c15380ed0e59004604980910a66000c0088091005607dc10080130f62005400bc87f001e0a9c6db8325018e246c29e90e4802b21fc00782a701da2082009c01100c60244046887f022e03f40138aa480230244086823103860102006c5950b96387a005c2750007000c03e8073001a21fc02e800b016602fc35880e30136030c0928006801b0304005cceb0007022c006800b0ba202f400185dd017e004401e8014801700340088003001e004c00b800b1a9601ec036841f00d5005e01e805d0116013c0014013802202fc045800d002607cc03981bd002d0056007807503ea2012008c08b0006184c0068003002a07e405f85dd0022007c03d80b70a0e007c001809f04e2029401d8072802b02040014011806a027c039801f014a0a440088015000d004600180730522029404d800f013e0ebc2b1806b082e200c00380a3003e000c039800f013e015474380d700de09c403c834f04620c1c07c400d810a00440458003001e04b43098075045e0cb405f821b014a011403b800d00a60092006c09f017a00342e580950142006c05c819680a717dc15c40458006003c265812d0c2601d44028025069e014c07b8066807b184c001401184e2000e0018085003e00440434015824a0382008c295013e02943bf87bd10fe02a49d9808a800701cc00a80070006004444680bf0166) (q (ReplayFast.packedGroup 2 0x138427c889b0016094c3378248801727d450c89a5052a27fc02f876a8013000c00e8000800b000c47a80019da2000c0088009000a0b1c006800b1eae003c0008019239e004c02493a90fa6009200cc2c7001a008a009c003000a2864006800b1eae003c06580d301b247548ec91d1051e0d049d489688023) (ReplayFast.packedGroup 0 0xc13a833f003e000c0008007001a00547338e69000a0684004802b002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38020 : (runProg 6 (evenMask 217) (s38020,get4 s38020 0) p38020).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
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
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6327 := (m.poolC false [15, 36] [60] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6523 := (m.poolC false [23, 46] [60] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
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
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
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
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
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
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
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
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h3 h5 h14 h15 h23 h28 h40 h63 h64 h76 h80 h82 h84 h87 h90 h93 h94 h104 h109 h117 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u78 := (R u14 Z652 14)
  have u26 := (R u90 Z1288 90)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have good : Claims4 f s38020 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3732,(R Z7069 u80 80),(R u1 Z5 1)⟩,⟨(R Z1205 u23 23),(R (R Z5179 u84 84) u117 117),(R Z7768 u28 28),(R Z1205 u23 23)⟩,⟨(R u7 Z1996 7),(R (R Z5651 u63 63) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2709,(R Z6327 u80 80),Z2709,Z2709⟩⟩,⟨⟨(R Z294 u78 78),(R Z4170 u84 84),(R Z7322 u28 28),(R Z294 u78 78)⟩,⟨Z1459,Z5279,Z1459,Z1459⟩,⟨Z2216,(R (R Z5737 u63 63) u127 127),Z2216,Z2216⟩,⟨(R Z2925 u104 104),Z6596,(R Z2925 u104 104),(R Z2925 u104 104)⟩⟩,⟨⟨(R u76 Z575 76),Z4528,(R Z7473 u80 80),(R u76 Z575 76)⟩,⟨Z1734,Z5478,Z1734,Z1734⟩,⟨(R u62 Z2360 62),(R (R Z5828 u109 109) u117 117),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R u126 Z3201 126),(R (R Z6783 u28 28) u80 80),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z859 u82 82),(R Z5093 u84 84),(R Z7596 u28 28),(R Z859 u82 82)⟩,⟨(R u40 Z1831 40),(R (R (R Z5558 u63 63) u93 93) u127 127),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R (R Z2608 u82 82) u122 122),Z6040,(R (R Z2608 u82 82) u122 122),(R (R Z2608 u82 82) u122 122)⟩,⟨Z3501,Z6867,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3780,Z7143,(R u65 Z28 65)⟩,⟨(R u57 Z1251 57),Z5210,Z7828,(R u57 Z1251 57)⟩,⟨(R u40 Z2047 40),Z5673,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨Z2743,Z6404,Z2743,Z2743⟩⟩,⟨⟨Z334,(R Z4316 u93 93),(R Z7361 u28 28),Z334⟩,⟨(R (R (R Z1578 u15 15) u23 23) u63 63),(R (R (R Z5309 u63 63) u117 117) u127 127),(R (R (R Z1578 u15 15) u23 23) u63 63),(R (R (R Z1578 u15 15) u23 23) u63 63)⟩,⟨Z2242,Z5755,Z2242,Z2242⟩,⟨(R u121 Z2958 121),Z6700,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u14 Z605 14),(R Z4590 u109 109),(R Z7506 u82 82),(R u14 Z605 14)⟩,⟨Z1757,(R Z5499 u117 117),Z1757,Z1757⟩,⟨(R (R Z2426 u15 15) u63 63),(R (R Z5851 u63 63) u127 127),(R (R Z2426 u15 15) u63 63),(R (R Z2426 u15 15) u63 63)⟩,⟨Z3323,(R Z6805 u82 82),Z3323,Z3323⟩⟩,⟨⟨(R (R Z968 u84 84) u87 87),(R Z5118 u84 84),(R Z7633 u28 28),(R (R Z968 u84 84) u87 87)⟩,⟨Z1864,(R (R (R Z5585 u63 63) u93 93) u127 127),Z1864,Z1864⟩,⟨Z2640,(R Z6116 u82 82),Z2640,Z2640⟩,⟨Z3550,(R Z6922 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3833,Z7216,(R u1 Z45 1)⟩,⟨Z1359,(R (R Z5231 u93 93) u117 117),Z1359,Z1359⟩,⟨(R u121 Z2119 121),(R (R Z5697 u63 63) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z2815 126),(R Z6456 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4380 u93 93),(R (R (R Z7401 u28 28) u80 80) u82 82),(R u1 Z389 1)⟩,⟨Z1641,Z5441,Z1641,Z1641⟩,⟨(R u76 Z2272 76),Z5776,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u57 Z3034 57),Z6735,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u14 Z664 14),(R Z4660 u117 117),(R Z7533 u82 82),(R u14 Z664 14)⟩,⟨Z1779,(R Z5518 u93 93),Z1779,Z1779⟩,⟨(R u40 Z2472 40),(R Z5869 u117 117),(R u40 Z2472 40),(R u40 Z2472 40)⟩,⟨Z3359,Z6826,Z3359,Z3359⟩⟩,⟨⟨(R (R Z1047 u5 5) u23 23),(R Z5141 u84 84),(R Z7695 u28 28),(R (R Z1047 u5 5) u23 23)⟩,⟨(R Z1897 u5 5),Z5608,(R Z1897 u5 5),(R Z1897 u5 5)⟩,⟨Z2665,(R Z6196 u28 28),Z2665,Z2665⟩,⟨Z3619,Z6965,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R (R Z166 u3 3) u12 12),Z3875,Z7259,(R (R Z166 u3 3) u12 12)⟩,⟨Z1392,(R (R Z5257 u63 63) u127 127),Z1392,Z1392⟩,⟨(R Z2186 u122 122),Z5715,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R (R Z2876 u87 87) u127 127),Z6524,(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),Z4452,(R (R Z7446 u28 28) u80 80),(R u90 (R u76 Z480 76) 90)⟩,⟨(R u65 Z1692 65),Z5458,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u76 Z2288 76),Z5799,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R Z3120 u122 122),Z6758,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u14 Z772 14),(R (R (R Z4718 u63 63) u117 117) u127 127),Z7576,(R u14 Z772 14)⟩,⟨Z1814,(R Z5537 u93 93),Z1814,Z1814⟩,⟨(R u121 Z2547 121),(R Z5972 u80 80),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3430,(R Z6845 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z1118,(R (R Z5161 u84 84) u117 117),(R Z7744 u28 28),Z1118⟩,⟨Z1969,(R Z5626 u109 109),Z1969,Z1969⟩,⟨Z2681,Z6260,Z2681,Z2681⟩,⟨Z3677,Z7014,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3739,(R Z7076 u80 80),(R u1 Z16 1)⟩,⟨Z1223,(R (R Z5183 u84 84) u117 117),Z7785,Z1223⟩,⟨(R u71 Z2019 71),(R Z5655 u109 109),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2717 u84 84),(R Z6348 u80 80),(R Z2717 u84 84),(R Z2717 u84 84)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4180 u84 84),Z7332,(R Z298 u78 78)⟩,⟨Z1470,(R (R Z5288 u109 109) u117 117),Z1470,Z1470⟩,⟨Z2222,Z5741,Z2222,Z2222⟩,⟨(R Z2930 u104 104),Z6620,(R Z2930 u104 104),(R Z2930 u104 104)⟩⟩,⟨⟨(R u76 Z582 76),Z4544,(R Z7483 u80 80),(R u76 Z582 76)⟩,⟨Z1740,(R Z5482 u109 109),Z1740,Z1740⟩,⟨(R u62 (R u14 Z2367 14) 62),(R (R (R Z5836 u63 63) u109 109) u127 127),(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨(R u126 Z3301 126),(R Z6789 u80 80),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R Z888 u26 26),(R Z5100 u84 84),Z7603,(R Z888 u26 26)⟩,⟨(R u40 Z1836 40),(R (R Z5563 u93 93) u109 109),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2613,Z6056,Z2613,Z2613⟩,⟨Z3517,Z6873,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3786,Z7156,(R u65 Z32 65)⟩,⟨(R u121 Z1276 121),(R Z5214 u109 109),Z7849,(R u121 Z1276 121)⟩,⟨(R u40 Z2053 40),(R (R Z5679 u63 63) u127 127),(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R u62 Z2777 62),(R Z6412 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),Z4332,Z7375,(R u40 (R u7 Z338 7) 40)⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),(R Z5418 u93 93),(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨Z2247,Z5759,Z2247,Z2247⟩,⟨(R u121 Z2962 121),Z6714,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),Z4614,(R Z7515 u82 82),(R (R Z647 u78 78) u109 109)⟩,⟨Z1761,(R (R (R Z5505 u63 63) u117 117) u127 127),Z1761,Z1761⟩,⟨(R (R Z2448 u109 109) u127 127),(R (R Z5856 u63 63) u127 127),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3327,Z6809,Z3327,Z3327⟩⟩,⟨⟨Z974,(R Z5125 u84 84),(R Z7646 u28 28),Z974⟩,⟨Z1868,Z5591,Z1868,Z1868⟩,⟨Z2645,(R Z6132 u28 28),Z2645,Z2645⟩,⟨Z3589,Z6928,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3854,Z7227,(R u65 Z66 65)⟩,⟨(R Z1364 u28 28),Z5235,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2147,(R Z5702 u117 117),Z2147,Z2147⟩,⟨Z2825,Z6472,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z415 65),(R Z4396 u93 93),(R (R Z7413 u28 28) u80 80),(R u65 Z415 65)⟩,⟨(R (R Z1655 u80 80) u94 94),Z5445,(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨Z2276,Z5780,Z2276,Z2276⟩,⟨(R u121 Z3058 121),Z6741,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u14 Z669 14),Z4676,(R Z7546 u82 82),(R u14 Z669 14)⟩,⟨(R Z1789 u3 3),(R Z5522 u93 93),(R Z1789 u3 3),(R Z1789 u3 3)⟩,⟨(R (R Z2502 u80 80) u104 104),Z5890,(R (R Z2502 u80 80) u104 104),(R (R Z2502 u80 80) u104 104)⟩,⟨Z3378,Z6831,Z3378,Z3378⟩⟩,⟨⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z5147 u63 63) u84 84) u127 127),Z7712,(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨(R (R Z1921 u109 109) u117 117),Z5612,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨Z2669,Z6212,Z2669,Z2669⟩,⟨Z3642,Z6980,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3879,Z7277,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u90 Z1424 90),Z5262,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2193,Z5719,Z2193,Z2193⟩,⟨(R u40 Z2884 40),(R Z6535 u28 28),(R u40 Z2884 40),(R u40 Z2884 40)⟩⟩,⟨⟨Z493,Z4464,(R (R Z7451 u28 28) u80 80),Z493⟩,⟨(R u65 Z1700 65),Z5464,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2308,(R (R Z5806 u63 63) u127 127),Z2308,Z2308⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6764 u80 80),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4728 u63 63) u127 127),Z7581,(R u1 Z814 1)⟩,⟨Z1818,(R Z5542 u93 93),Z1818,Z1818⟩,⟨Z2563,Z5988,Z2563,Z2563⟩,⟨Z3456,Z6849,Z3456,Z3456⟩⟩,⟨⟨(R (R Z1127 u82 82) u94 94),(R (R Z5165 u84 84) u109 109),(R Z7750 u28 28),(R (R Z1127 u82 82) u94 94)⟩,⟨(R Z1974 u104 104),Z5633,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2685,Z6280,Z2685,Z2685⟩,⟨Z3692,Z7031,Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3757,Z7100,(R u65 Z20 65)⟩,⟨(R (R Z1230 u84 84) u87 87),(R (R Z5187 u84 84) u117 117),Z7801,(R (R Z1230 u84 84) u87 87)⟩,⟨(R Z2024 u104 104),(R (R Z5662 u63 63) u127 127),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2726,(R (R Z6364 u28 28) u82 82),Z2726,Z2726⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4188 u63 63) u84 84) u127 127),Z7346,(R u71 Z320 71)⟩,⟨(R u62 (R u14 Z1510 14) 62),Z5296,(R u62 (R u14 Z1510 14) 62),(R u62 (R u14 Z1510 14) 62)⟩,⟨Z2232,Z5745,Z2232,Z2232⟩,⟨(R u57 Z2940 57),Z6644,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u76 Z592 76),(R Z4560 u109 109),(R Z7492 u82 82),(R u76 Z592 76)⟩,⟨Z1746,(R (R (R Z5487 u63 63) u109 109) u127 127),Z1746,Z1746⟩,⟨(R u126 Z2391 126),Z5840,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨(R u126 Z3305 126),(R Z6793 u82 82),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R (R Z938 u3 3) u23 23),(R (R Z5106 u84 84) u93 93),Z7614,(R (R Z938 u3 3) u23 23)⟩,⟨Z1847,(R (R (R Z5571 u63 63) u93 93) u127 127),Z1847,Z1847⟩,⟨Z2623,Z6076,Z2623,Z2623⟩,⟨Z3524,Z6882,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3803,Z7182,(R u1 Z36 1)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5220,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2083,(R Z5685 u109 109),Z2083,Z2083⟩,⟨(R u62 Z2786 62),Z6425,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u7 Z342 7),Z4344,Z7382,(R u7 Z342 7)⟩,⟨Z1608,(R (R Z5423 u93 93) u109 109),Z1608,Z1608⟩,⟨Z2254,(R (R (R Z5767 u63 63) u109 109) u127 127),Z2254,Z2254⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6721 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u14 Z653 14),(R Z4628 u109 109),(R Z7521 u82 82),(R u14 Z653 14)⟩,⟨Z1765,(R Z5510 u93 93),Z1765,Z1765⟩,⟨(R Z2452 u127 127),Z5860,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3337,Z6814,Z3337,Z3337⟩⟩,⟨⟨Z982,(R (R Z5130 u84 84) u109 109),Z7654,Z982⟩,⟨Z1874,(R (R Z5597 u63 63) u127 127),Z1874,Z1874⟩,⟨Z2651,Z6160,Z2651,Z2651⟩,⟨Z3596,(R Z6937 u80 80),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3861,Z7241,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1375,Z5240,Z1375,Z1375⟩,⟨Z2161,(R (R Z5706 u63 63) u127 127),Z2161,Z2161⟩,⟨Z2837,Z6492,Z2837,Z2837⟩⟩,⟨⟨(R u65 Z430 65),(R Z4416 u93 93),(R (R Z7424 u28 28) u80 80),(R u65 Z430 65)⟩,⟨(R u1 Z1663 1),(R Z5450 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2280,(R (R Z5787 u63 63) u127 127),Z2280,Z2280⟩,⟨(R Z3092 u64 64),(R Z6749 u80 80),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u14 Z678 14),(R (R Z4692 u63 63) u127 127),(R Z7551 u82 82),(R u14 Z678 14)⟩,⟨Z1794,(R (R Z5528 u93 93) u117 117),Z1794,Z1794⟩,⟨(R (R Z2506 u80 80) u104 104),Z5926,(R (R Z2506 u80 80) u104 104),(R (R Z2506 u80 80) u104 104)⟩,⟨Z3386,Z6836,Z3386,Z3386⟩⟩,⟨⟨Z1079,(R Z5152 u84 84),(R Z7734 u28 28),Z1079⟩,⟨(R u40 Z1925 40),(R (R Z5616 u63 63) u127 127),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z2673,Z6232,Z2673,Z2673⟩,⟨Z3649,(R Z6993 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z247,(R (R Z4136 u84 84) u93 93),(R Z7298 u80 80),Z247⟩,⟨(R u90 (R u76 Z1432 76) 90),(R (R Z5267 u63 63) u127 127),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨Z2200,(R (R Z5728 u109 109) u117 117),Z2200,Z2200⟩,⟨(R u40 Z2897 40),(R Z6556 u28 28),(R u40 Z2897 40),(R u40 Z2897 40)⟩⟩,⟨⟨(R (R (R Z518 u3 3) u12 12) u15 15),(R Z4484 u109 109),(R Z7457 u80 80),(R (R (R Z518 u3 3) u12 12) u15 15)⟩,⟨Z1706,Z5468,Z1706,Z1706⟩,⟨Z2318,(R (R (R Z5813 u63 63) u117 117) u127 127),Z2318,Z2318⟩,⟨(R u62 Z3182 62),Z6770,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u1 Z827 1),(R Z5060 u84 84),Z7586,(R u1 Z827 1)⟩,⟨Z1822,(R Z5546 u93 93),Z1822,Z1822⟩,⟨Z2581,Z6005,Z2581,Z2581⟩,⟨Z3471,Z6856,Z3471,Z3471⟩⟩,⟨⟨Z1194,(R (R (R (R Z5171 u63 63) u84 84) u109 109) u127 127),(R Z7755 u28 28),Z1194⟩,⟨(R u40 (R u7 Z1981 7) 40),(R Z5639 u117 117),(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨Z2694,(R (R Z6296 u80 80) u82 82),Z2694,Z2694⟩,⟨Z3710,Z7049,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3763,(R Z7130 u28 28),(R u65 Z24 65)⟩,⟨(R Z1234 u84 84),(R (R (R Z5191 u63 63) u84 84) u127 127),Z7817,(R Z1234 u84 84)⟩,⟨(R u40 Z2038 40),Z5666,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨Z2735,(R Z6380 u82 82),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z327 71),(R Z4240 u117 117),(R Z7355 u28 28),(R u71 Z327 71)⟩,⟨Z1553,(R (R Z5302 u63 63) u127 127),Z1553,Z1553⟩,⟨Z2238,Z5750,Z2238,Z2238⟩,⟨(R u121 Z2954 121),Z6664,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u76 Z596 76),Z4580,(R Z7499 u82 82),(R u76 Z596 76)⟩,⟨Z1753,Z5492,Z1753,Z1753⟩,⟨Z2406,Z5845,Z2406,Z2406⟩,⟨Z3319,(R Z6800 u82 82),Z3319,Z3319⟩⟩,⟨⟨Z958,(R (R Z5113 u84 84) u93 93),Z7620,Z958⟩,⟨Z1854,(R Z5578 u93 93),Z1854,Z1854⟩,⟨Z2631,Z6100,Z2631,Z2631⟩,⟨Z3545,Z6895,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3825,(R Z7195 u80 80),(R u1 Z41 1)⟩,⟨Z1352,(R Z5225 u93 93),Z1352,Z1352⟩,⟨(R u57 Z2099 57),Z5693,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u62 Z2792 62),Z6440,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z363 71),Z4360,Z7392,(R u71 Z363 71)⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R (R Z5430 u63 63) u93 93) u127 127),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R Z2267 u12 12),Z5771,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u57 Z3021 57),Z6725,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u14 Z657 14),(R Z4644 u109 109),(R (R Z7528 u28 28) u82 82),(R u14 Z657 14)⟩,⟨Z1770,(R Z5514 u93 93),Z1770,Z1770⟩,⟨(R u40 Z2459 40),(R (R (R Z5865 u63 63) u117 117) u127 127),(R u40 Z2459 40),(R u40 Z2459 40)⟩,⟨Z3352,Z6818,Z3352,Z3352⟩⟩,⟨⟨Z1023,(R Z5135 u84 84),(R Z7688 u28 28),Z1023⟩,⟨Z1888,(R Z5604 u117 117),Z1888,Z1888⟩,⟨Z2661,(R Z6180 u82 82),Z2661,Z2661⟩,⟨Z3613,(R Z6953 u82 82),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z160,Z3866,(R Z7250 u28 28),Z160⟩,⟨Z1388,Z5245,Z1388,Z1388⟩,⟨Z2177,Z5711,Z2177,Z2177⟩,⟨(R (R Z2851 u23 23) u63 63),Z6508,(R (R Z2851 u23 23) u63 63),(R (R Z2851 u23 23) u63 63)⟩⟩,⟨⟨(R u14 Z458 14),Z4432,(R Z7438 u80 80),(R u14 Z458 14)⟩,⟨(R u1 Z1672 1),Z5454,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u76 Z2284 76),(R (R (R Z5795 u63 63) u109 109) u127 127),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3105,(R Z6754 u28 28),Z3105,Z3105⟩⟩,⟨⟨(R u71 Z748 71),Z4704,(R Z7566 u82 82),(R u71 Z748 71)⟩,⟨Z1802,(R Z5532 u93 93),Z1802,Z1802⟩,⟨(R u57 Z2522 57),Z5956,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3424,(R Z6840 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z1088,(R (R (R Z5156 u63 63) u84 84) u127 127),(R Z7739 u28 28),Z1088⟩,⟨(R u40 Z1937 40),Z5620,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2677,Z6245,Z2677,Z2677⟩,⟨Z3663,(R Z6999 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u14 Z267 14),(R Z4154 u84 84),(R Z7306 u80 80),(R u14 Z267 14)⟩,⟨Z1449,(R Z5273 u117 117),Z1449,Z1449⟩,⟨Z2209,Z5732,Z2209,Z2209⟩,⟨Z2911,Z6576,Z2911,Z2911⟩⟩,⟨⟨(R u76 Z529 76),Z4508,(R Z7468 u80 80),(R u76 Z529 76)⟩,⟨Z1724,(R (R Z5472 u63 63) u127 127),Z1724,Z1724⟩,⟨(R u62 Z2351 62),(R (R Z5819 u109 109) u117 117),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R (R u62 Z3194 62) u64 64),Z6776,(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨(R u65 Z851 65),(R Z5070 u84 84),(R Z7591 u28 28),(R u65 Z851 65)⟩,⟨Z1827,(R (R Z5551 u93 93) u109 109),Z1827,Z1827⟩,⟨Z2586,Z6024,Z2586,Z2586⟩,⟨Z3489,Z6861,Z3489,Z3489⟩⟩,⟨⟨Z1199,(R Z5175 u84 84),(R Z7764 u28 28),Z1199⟩,⟨(R u7 Z1990 7),Z5644,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2700,(R (R Z6312 u28 28) u80 80),Z2700,Z2700⟩,⟨Z3718,Z7059,Z3718,Z3718⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3733,(R (R Z7072 u28 28) u80 80),(R u1 Z6 1)⟩,⟨(R Z1206 u23 23),(R Z5180 u84 84),Z7776,(R Z1206 u23 23)⟩,⟨(R u7 Z1997 7),(R (R Z5652 u63 63) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2714 u84 84),(R Z6328 u80 80),(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4172 u84 84),Z7325,(R Z295 u78 78)⟩,⟨Z1461,(R Z5281 u117 117),Z1461,Z1461⟩,⟨Z2217,Z5738,Z2217,Z2217⟩,⟨(R Z2927 u104 104),Z6600,(R Z2927 u104 104),(R Z2927 u104 104)⟩⟩,⟨⟨(R u76 Z576 76),Z4534,(R Z7475 u80 80),(R u76 Z576 76)⟩,⟨Z1735,Z5479,Z1735,Z1735⟩,⟨(R u62 Z2362 62),(R (R (R Z5831 u63 63) u109 109) u127 127),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨(R u126 Z3202 126),(R Z6785 u80 80),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z877,(R Z5096 u84 84),Z7598,Z877⟩,⟨Z1833,(R (R Z5559 u93 93) u109 109),Z1833,Z1833⟩,⟨(R (R Z2610 u82 82) u122 122),(R Z6044 u80 80),(R (R Z2610 u82 82) u122 122),(R (R Z2610 u82 82) u122 122)⟩,⟨Z3503,Z6868,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3782,Z7145,(R u65 Z29 65)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5211,Z7829,(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u40 Z2048 40),Z5674,(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨Z2744,Z6408,Z2744,Z2744⟩⟩,⟨⟨(R u7 Z335 7),Z4320,Z7364,(R u7 Z335 7)⟩,⟨(R (R (R Z1579 u15 15) u23 23) u63 63),Z5310,(R (R (R Z1579 u15 15) u23 23) u63 63),(R (R (R Z1579 u15 15) u23 23) u63 63)⟩,⟨Z2243,Z5756,Z2243,Z2243⟩,⟨(R u121 Z2959 121),Z6704,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u14 Z606 14),Z4594,(R Z7510 u82 82),(R u14 Z606 14)⟩,⟨Z1758,Z5500,Z1758,Z1758⟩,⟨(R (R Z2427 u15 15) u63 63),(R (R Z5852 u63 63) u127 127),(R (R Z2427 u15 15) u63 63),(R (R Z2427 u15 15) u63 63)⟩,⟨Z3324,Z6806,Z3324,Z3324⟩⟩,⟨⟨(R Z969 u87 87),(R Z5120 u84 84),Z7634,(R Z969 u87 87)⟩,⟨(R Z1865 u104 104),(R (R (R Z5586 u63 63) u93 93) u127 127),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2642,Z6120,Z2642,Z2642⟩,⟨Z3572,Z6923,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3835,(R Z7217 u28 28),(R u65 Z62 65)⟩,⟨Z1360,(R Z5232 u93 93),Z1360,Z1360⟩,⟨(R u121 Z2123 121),(R Z5698 u117 117),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z2816 126),Z6460,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4384 u93 93),(R (R Z7404 u80 80) u82 82),(R u1 Z392 1)⟩,⟨Z1650,(R (R Z5442 u63 63) u127 127),Z1650,Z1650⟩,⟨Z2273,Z5777,Z2273,Z2273⟩,⟨(R u121 Z3046 121),(R Z6738 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u14 Z665 14),Z4668,(R Z7535 u82 82),(R u14 Z665 14)⟩,⟨Z1782,(R Z5519 u93 93),Z1782,Z1782⟩,⟨(R Z2477 u64 64),(R (R (R Z5870 u63 63) u117 117) u127 127),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3372,Z6827,Z3372,Z3372⟩⟩,⟨⟨(R (R Z1049 u5 5) u23 23),(R Z5142 u84 84),Z7699,(R (R Z1049 u5 5) u23 23)⟩,⟨(R (R Z1918 u109 109) u117 117),(R Z5609 u109 109),(R (R Z1918 u109 109) u117 117),(R (R Z1918 u109 109) u117 117)⟩,⟨Z2666,Z6200,Z2666,Z2666⟩,⟨Z3620,Z6971,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3876,Z7265,(R u76 Z178 76)⟩,⟨Z1393,Z5258,Z1393,Z1393⟩,⟨(R Z2187 u122 122),(R (R Z5716 u63 63) u127 127),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z6528,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4456 u117 117),(R (R Z7447 u28 28) u80 80),(R u76 Z481 76)⟩,⟨(R u65 Z1694 65),Z5459,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2289,Z5800,Z2289,Z2289⟩,⟨(R Z3121 u122 122),Z6760,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u14 Z774 14),(R (R (R Z4720 u63 63) u117 117) u127 127),Z7577,(R u14 Z774 14)⟩,⟨Z1815,(R (R Z5538 u93 93) u117 117),Z1815,Z1815⟩,⟨(R u121 Z2548 121),(R Z5976 u82 82),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3443,(R Z6846 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R (R Z1123 u82 82) u94 94),(R Z5162 u84 84),(R Z7745 u28 28),(R (R Z1123 u82 82) u94 94)⟩,⟨(R Z1971 u104 104),(R (R Z5628 u109 109) u117 117),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2682,Z6264,Z2682,Z2682⟩,⟨Z3689,Z7016,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3741,(R Z7088 u82 82),(R u1 Z17 1)⟩,⟨Z1224,(R Z5184 u84 84),Z7791,Z1224⟩,⟨(R u71 Z2021 71),Z5656,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z2718 u84 84),(R Z6352 u82 82),(R Z2718 u84 84),(R Z2718 u84 84)⟩⟩,⟨⟨(R (R (R u7 (R (R Z317 u3 3) u5 5) 7) u15 15) u23 23),(R Z4182 u84 84),(R Z7333 u28 28),(R (R (R u7 (R (R Z317 u3 3) u5 5) 7) u15 15) u23 23)⟩,⟨Z1472,(R (R (R Z5291 u63 63) u109 109) u127 127),Z1472,Z1472⟩,⟨Z2223,(R (R Z5742 u63 63) u127 127),Z2223,Z2223⟩,⟨(R u57 Z2933 57),Z6628,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u76 Z586 76),Z4546,(R Z7489 u82 82),(R u76 Z586 76)⟩,⟨Z1741,(R Z5483 u109 109),Z1741,Z1741⟩,⟨(R u62 (R u14 Z2368 14) 62),(R (R (R Z5837 u63 63) u109 109) u127 127),(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨(R u126 Z3302 126),(R Z6790 u80 80),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z917,(R (R (R Z5101 u63 63) u84 84) u127 127),Z7604,Z917⟩,⟨(R u40 Z1837 40),(R (R (R (R Z5565 u63 63) u93 93) u109 109) u127 127),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2616,Z6060,Z2616,Z2616⟩,⟨Z3519,Z6878,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3789,Z7160,(R u65 Z33 65)⟩,⟨(R u121 Z1277 121),Z5215,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u40 Z2054 40),(R Z5681 u109 109),(R u40 Z2054 40),(R u40 Z2054 40)⟩,⟨(R u62 Z2780 62),Z6416,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 Z339 7),Z4334,Z7377,(R u7 Z339 7)⟩,⟨(R (R Z1604 u87 87) u127 127),(R Z5419 u93 93),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨Z2248,(R (R Z5760 u63 63) u127 127),Z2248,Z2248⟩,⟨(R u121 Z2963 121),Z6715,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R (R Z649 u78 78) u93 93) u109 109),(R (R Z4618 u63 63) u127 127),(R Z7516 u82 82),(R (R (R Z649 u78 78) u93 93) u109 109)⟩,⟨Z1762,(R (R Z5507 u63 63) u127 127),Z1762,Z1762⟩,⟨(R Z2449 u109 109),(R Z5857 u117 117),(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3328,Z6810,Z3328,Z3328⟩⟩,⟨⟨Z976,(R (R (R Z5126 u63 63) u84 84) u127 127),(R Z7648 u28 28),Z976⟩,⟨(R Z1869 u104 104),Z5592,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2646,Z6136,Z2646,Z2646⟩,⟨Z3591,Z6931,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3858,(R Z7228 u28 28),(R u65 Z68 65)⟩,⟨Z1368,Z5236,Z1368,Z1368⟩,⟨Z2157,(R Z5703 u117 117),Z2157,Z2157⟩,⟨Z2826,Z6480,Z2826,Z2826⟩⟩,⟨⟨(R u65 Z418 65),(R Z4400 u93 93),(R Z7416 u80 80),(R u65 Z418 65)⟩,⟨(R (R Z1656 u80 80) u94 94),(R Z5446 u109 109),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R u76 Z2277 76),(R (R Z5782 u63 63) u127 127),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u121 Z3059 121),Z6742,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u14 Z675 14),Z4684,(R Z7548 u82 82),(R u14 Z675 14)⟩,⟨(R Z1790 u3 3),(R (R Z5524 u93 93) u109 109),(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨(R Z2503 u80 80),Z5902,(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3382,Z6832,Z3382,Z3382⟩⟩,⟨⟨Z1076,(R Z5148 u84 84),Z7714,Z1076⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z5613 u117 117),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨Z2670,Z6220,Z2670,Z2670⟩,⟨Z3644,Z6986,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3881,Z7281,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u76 Z1426 76),(R Z5264 u117 117),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2194,Z5722,Z2194,Z2194⟩,⟨Z2885,(R Z6536 u28 28),Z2885,Z2885⟩⟩,⟨⟨Z509,(R (R Z4466 u63 63) u127 127),(R (R Z7452 u28 28) u80 80),Z509⟩,⟨(R u65 Z1701 65),(R Z5465 u109 109),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2310,Z5808,Z2310,Z2310⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6766,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4730 u63 63) u127 127),Z7582,(R u1 Z817 1)⟩,⟨(R u40 Z1819 40),(R (R Z5543 u93 93) u109 109),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2566,(R Z5992 u28 28),Z2566,Z2566⟩,⟨Z3458,Z6850,Z3458,Z3458⟩⟩,⟨⟨(R (R Z1128 u82 82) u94 94),(R (R (R Z5168 u84 84) u109 109) u117 117),(R Z7751 u28 28),(R (R Z1128 u82 82) u94 94)⟩,⟨Z1975,Z5635,Z1975,Z1975⟩,⟨Z2686,Z6284,Z2686,Z2686⟩,⟨Z3696,Z7032,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3759,Z7101,(R u65 Z21 65)⟩,⟨(R (R Z1231 u84 84) u87 87),(R (R Z5188 u84 84) u117 117),Z7802,(R (R Z1231 u84 84) u87 87)⟩,⟨(R u40 Z2031 40),Z5663,(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨Z2729,(R Z6368 u82 82),Z2729,Z2729⟩⟩,⟨⟨(R u71 Z322 71),(R Z4200 u93 93),Z7347,(R u71 Z322 71)⟩,⟨(R u62 Z1515 62),(R (R Z5297 u63 63) u127 127),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2233,(R (R Z5746 u63 63) u127 127),Z2233,Z2233⟩,⟨(R u57 Z2942 57),Z6648,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),Z4562,(R Z7494 u82 82),(R (R u76 Z593 76) u80 80)⟩,⟨Z1749,Z5488,Z1749,Z1749⟩,⟨(R (R Z2396 u78 78) u109 109),(R (R Z5842 u63 63) u127 127),(R (R Z2396 u78 78) u109 109),(R (R Z2396 u78 78) u109 109)⟩,⟨(R u126 Z3306 126),(R Z6795 u82 82),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R Z940 u3 3) u23 23),(R (R (R Z5107 u84 84) u93 93) u109 109),Z7615,(R (R Z940 u3 3) u23 23)⟩,⟨Z1848,(R (R Z5573 u93 93) u117 117),Z1848,Z1848⟩,⟨Z2625,Z6080,Z2625,Z2625⟩,⟨Z3525,Z6883,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3806,(R Z7189 u80 80),(R u1 Z37 1)⟩,⟨(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R (R Z5221 u63 63) u127 127),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122)⟩,⟨(R u57 Z2086 57),(R (R (R Z5686 u63 63) u109 109) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u62 Z2787 62),Z6427,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),Z4348,Z7384,(R u40 (R u7 Z343 7) 40)⟩,⟨Z1609,(R Z5426 u93 93),Z1609,Z1609⟩,⟨Z2256,Z5768,Z2256,Z2256⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6722,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u14 Z654 14),(R Z4632 u109 109),(R (R Z7522 u28 28) u82 82),(R u14 Z654 14)⟩,⟨Z1766,(R Z5511 u93 93),Z1766,Z1766⟩,⟨(R (R Z2453 u109 109) u127 127),(R (R Z5861 u63 63) u127 127),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3339,Z6815,Z3339,Z3339⟩⟩,⟨⟨Z983,(R Z5131 u84 84),Z7665,Z983⟩,⟨Z1876,Z5598,Z1876,Z1876⟩,⟨Z2656,Z6168,Z2656,Z2656⟩,⟨Z3608,(R Z6939 u80 80),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3862,Z7242,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1378,Z5242,Z1378,Z1378⟩,⟨Z2162,(R (R Z5707 u63 63) u127 127),Z2162,Z2162⟩,⟨(R Z2848 u23 23),(R Z6496 u28 28),(R Z2848 u23 23),(R Z2848 u23 23)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4420 u63 63) u93 93) u127 127),(R Z7428 u80 80),(R u65 Z431 65)⟩,⟨(R u1 Z1666 1),Z5451,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u76 Z2281 76),(R (R Z5788 u63 63) u127 127),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6750 u82 82),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4696 u117 117),(R Z7553 u82 82),(R u71 Z742 71)⟩,⟨Z1796,(R Z5529 u93 93),Z1796,Z1796⟩,⟨(R u57 Z2509 57),Z5930,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3388,Z6837,Z3388,Z3388⟩⟩,⟨⟨Z1080,(R (R Z5153 u84 84) u117 117),(R Z7735 u28 28),Z1080⟩,⟨(R u40 Z1926 40),(R Z5617 u109 109),(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨Z2674,(R Z6236 u80 80),Z2674,Z2674⟩,⟨Z3651,(R Z6994 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z259,(R Z4140 u84 84),(R Z7300 u80 80),Z259⟩,⟨(R u90 Z1433 90),Z5268,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2204,(R Z5729 u109 109),Z2204,Z2204⟩,⟨(R Z2900 u64 64),(R Z6560 u28 28),(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R (R Z519 u3 3) u15 15),Z4496,(R Z7458 u80 80),(R (R Z519 u3 3) u15 15)⟩,⟨Z1712,(R Z5469 u117 117),Z1712,Z1712⟩,⟨Z2319,(R (R Z5815 u63 63) u127 127),Z2319,Z2319⟩,⟨(R u62 Z3191 62),Z6771,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u1 Z828 1),(R Z5063 u84 84),(R Z7588 u28 28),(R u1 Z828 1)⟩,⟨(R u40 Z1823 40),(R (R Z5547 u93 93) u117 117),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨Z2582,Z6007,Z2582,Z2582⟩,⟨Z3472,Z6857,Z3472,Z3472⟩⟩,⟨⟨Z1195,(R Z5172 u84 84),(R Z7756 u28 28),Z1195⟩,⟨(R u40 (R u7 Z1984 7) 40),Z5640,(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨Z2695,(R Z6300 u80 80),Z2695,Z2695⟩,⟨Z3712,Z7050,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3775,(R Z7131 u28 28),(R u65 Z25 65)⟩,⟨Z1235,(R (R (R Z5192 u63 63) u84 84) u127 127),Z7820,Z1235⟩,⟨(R u40 Z2041 40),(R Z5668 u117 117),(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨Z2738,(R Z6392 u82 82),Z2738,Z2738⟩⟩,⟨⟨(R u71 Z329 71),Z4244,(R Z7356 u28 28),(R u71 Z329 71)⟩,⟨Z1554,Z5304,Z1554,Z1554⟩,⟨Z2239,(R (R Z5751 u63 63) u127 127),Z2239,Z2239⟩,⟨(R u121 Z2955 121),Z6668,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),Z4582,(R Z7500 u82 82),(R (R u76 Z597 76) u80 80)⟩,⟨Z1754,(R (R Z5493 u63 63) u127 127),Z1754,Z1754⟩,⟨Z2412,(R (R Z5846 u63 63) u127 127),Z2412,Z2412⟩,⟨Z3320,(R Z6802 u82 82),Z3320,Z3320⟩⟩,⟨⟨(R (R Z964 u84 84) u87 87),(R (R (R (R Z5114 u63 63) u84 84) u93 93) u127 127),Z7621,(R (R Z964 u84 84) u87 87)⟩,⟨Z1858,(R (R (R Z5580 u63 63) u93 93) u127 127),Z1858,Z1858⟩,⟨Z2632,Z6104,Z2632,Z2632⟩,⟨Z3546,Z6911,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3827,(R Z7196 u80 80),(R u1 Z42 1)⟩,⟨Z1353,(R (R Z5227 u93 93) u109 109),Z1353,Z1353⟩,⟨(R u57 Z2102 57),(R Z5694 u117 117),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 Z2809 126),Z6444,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4366 u63 63) u127 127),Z7394,(R u71 Z366 71)⟩,⟨(R (R Z1629 u28 28) u64 64),Z5431,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨Z2269,Z5772,Z2269,Z2269⟩,⟨(R u57 Z3022 57),Z6728,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u14 Z660 14),(R (R (R Z4646 u63 63) u109 109) u127 127),(R (R Z7529 u28 28) u82 82),(R u14 Z660 14)⟩,⟨Z1771,(R Z5515 u93 93),Z1771,Z1771⟩,⟨Z2461,Z5866,Z2461,Z2461⟩,⟨Z3353,(R Z6819 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z1032,(R Z5136 u84 84),(R Z7691 u28 28),Z1032⟩,⟨(R Z1893 u5 5),Z5605,(R Z1893 u5 5),(R Z1893 u5 5)⟩,⟨Z2662,Z6184,Z2662,Z2662⟩,⟨Z3614,(R Z6957 u82 82),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u12 12),Z3868,(R Z7251 u28 28),(R (R Z162 u3 3) u12 12)⟩,⟨Z1389,(R (R Z5246 u63 63) u127 127),Z1389,Z1389⟩,⟨Z2180,Z5712,Z2180,Z2180⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),Z6512,(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),(R Z4440 u109 109),(R Z7441 u80 80),(R u90 (R u76 Z469 76) 90)⟩,⟨(R u1 Z1674 1),Z5455,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2285,Z5796,Z2285,Z2285⟩,⟨Z3117,Z6755,Z3117,Z3117⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4708 u63 63) u127 127),(R Z7568 u28 28),(R u71 Z749 71)⟩,⟨Z1805,(R Z5533 u93 93),Z1805,Z1805⟩,⟨(R u121 Z2535 121),Z5960,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3425,(R Z6841 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z1089,(R (R Z5157 u84 84) u109 109),(R Z7740 u28 28),Z1089⟩,⟨Z1949,Z5622,Z1949,Z1949⟩,⟨Z2678,Z6248,Z2678,Z2678⟩,⟨Z3668,Z7003,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R Z270 u5 5),(R (R Z4160 u84 84) u109 109),(R (R Z7310 u28 28) u82 82),(R Z270 u5 5)⟩,⟨Z1450,Z5274,Z1450,Z1450⟩,⟨Z2210,(R Z5734 u117 117),Z2210,Z2210⟩,⟨Z2913,Z6580,Z2913,Z2913⟩⟩,⟨⟨Z535,(R (R Z4510 u63 63) u127 127),(R Z7470 u80 80),Z535⟩,⟨Z1726,(R Z5473 u109 109),Z1726,Z1726⟩,⟨(R u62 Z2354 62),(R (R (R Z5822 u63 63) u109 109) u127 127),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R u126 Z3195 126),(R (R Z6779 u80 80) u82 82),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5072 u63 63) u84 84) u127 127),(R Z7593 u28 28),(R u65 Z853 65)⟩,⟨Z1828,(R Z5552 u93 93),Z1828,Z1828⟩,⟨Z2589,Z6028,Z2589,Z2589⟩,⟨Z3491,Z6863,Z3491,Z3491⟩⟩,⟨⟨Z1200,(R Z5176 u84 84),(R Z7765 u28 28),Z1200⟩,⟨(R u7 Z1992 7),(R (R Z5646 u63 63) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2703,(R Z6316 u80 80),Z2703,Z2703⟩,⟨Z3722,Z7062,Z3722,Z3722⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3735,(R Z7073 u80 80),(R u1 Z7 1)⟩,⟨(R Z1207 u23 23),(R Z5181 u84 84),Z7778,(R Z1207 u23 23)⟩,⟨(R u71 Z2016 71),Z5653,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2715 u84 84),(R Z6340 u80 80),(R Z2715 u84 84),(R Z2715 u84 84)⟩⟩,⟨⟨Z296,(R (R Z4176 u84 84) u117 117),Z7326,Z296⟩,⟨Z1464,Z5282,Z1464,Z1464⟩,⟨Z2220,(R Z5739 u117 117),Z2220,Z2220⟩,⟨(R Z2928 u104 104),Z6604,(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R u76 Z580 76),Z4536,(R Z7476 u80 80),(R u76 Z580 76)⟩,⟨Z1736,(R (R Z5480 u63 63) u127 127),Z1736,Z1736⟩,⟨(R u62 (R u14 Z2364 14) 62),(R (R Z5832 u109 109) u117 117),(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨(R u126 Z3207 126),(R Z6786 u80 80),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z885 u26 26),(R (R Z5098 u84 84) u117 117),Z7599,(R Z885 u26 26)⟩,⟨Z1834,(R (R Z5560 u93 93) u109 109),Z1834,Z1834⟩,⟨(R (R Z2611 u82 82) u122 122),(R Z6048 u82 82),(R (R Z2611 u82 82) u122 122),(R (R Z2611 u82 82) u122 122)⟩,⟨Z3505,Z6871,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3783,Z7154,(R u65 Z30 65)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5212,Z7830,(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u40 Z2049 40),(R Z5676 u117 117),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨Z2772,(R Z6409 u28 28),Z2772,Z2772⟩⟩,⟨⟨(R u7 Z336 7),Z4324,Z7368,(R u7 Z336 7)⟩,⟨(R (R Z1600 u87 87) u93 93),(R (R Z5311 u63 63) u127 127),(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨Z2244,(R Z5757 u117 117),Z2244,Z2244⟩,⟨(R u121 Z2960 121),Z6708,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u14 Z609 14),Z4596,(R Z7511 u82 82),(R u14 Z609 14)⟩,⟨Z1759,(R (R Z5502 u63 63) u127 127),Z1759,Z1759⟩,⟨Z2432,Z5854,Z2432,Z2432⟩,⟨Z3325,Z6807,Z3325,Z3325⟩⟩,⟨⟨Z971,(R Z5122 u84 84),Z7637,Z971⟩,⟨(R Z1866 u104 104),Z5588,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2643,Z6124,Z2643,Z2643⟩,⟨Z3575,Z6925,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3839,Z7218,(R u65 Z63 65)⟩,⟨Z1361,(R Z5233 u93 93),Z1361,Z1361⟩,⟨(R u121 Z2125 121),Z5700,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z2818 126),Z6464,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4386 u93 93),(R (R Z7405 u80 80) u82 82),(R u1 Z398 1)⟩,⟨(R (R Z1653 u80 80) u94 94),Z5443,(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨Z2274,(R (R Z5778 u63 63) u127 127),Z2274,Z2274⟩,⟨(R u121 Z3047 121),Z6739,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u14 Z666 14),(R (R Z4670 u63 63) u127 127),(R Z7539 u82 82),(R u14 Z666 14)⟩,⟨(R Z1787 u3 3),(R (R (R Z5520 u63 63) u93 93) u127 127),(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨Z2481,(R (R (R Z5871 u63 63) u117 117) u127 127),Z2481,Z2481⟩,⟨Z3373,Z6828,Z3373,Z3373⟩⟩,⟨⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R Z5145 u84 84),Z7701,(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨(R Z1919 u109 109),Z5610,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2667,Z6204,Z2667,Z2667⟩,⟨Z3632,(R Z6972 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3877,Z7272,(R u76 Z182 76)⟩,⟨(R u90 Z1421 90),Z5259,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R Z2188 u122 122),(R Z5717 u109 109),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z2878,Z6532,Z2878,Z2878⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),Z4460,(R (R Z7449 u28 28) u80 80),(R u90 (R u76 Z482 76) 90)⟩,⟨(R u65 Z1695 65),Z5461,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2299,(R (R Z5801 u63 63) u127 127),Z2299,Z2299⟩,⟨(R Z3123 u122 122),Z6761,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R (R Z783 u12 12) u15 15),Z4724,(R Z7578 u28 28),(R (R Z783 u12 12) u15 15)⟩,⟨Z1816,(R Z5539 u93 93),Z1816,Z1816⟩,⟨Z2560,Z5980,Z2560,Z2560⟩,⟨Z3446,(R Z6847 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R (R Z1124 u82 82) u94 94),(R Z5163 u84 84),(R Z7746 u28 28),(R (R Z1124 u82 82) u94 94)⟩,⟨(R Z1972 u104 104),(R (R (R Z5631 u63 63) u109 109) u127 127),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2683,Z6268,Z2683,Z2683⟩,⟨Z3690,Z7025,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z3754,(R Z7089 u82 82),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1228,(R Z5185 u84 84),Z7797,Z1228⟩,⟨(R u71 Z2022 71),(R Z5659 u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2722,(R Z6356 u82 82),Z2722,Z2722⟩⟩,⟨⟨(R u71 Z318 71),(R Z4184 u84 84),Z7337,(R u71 Z318 71)⟩,⟨(R u62 Z1504 62),Z5292,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2224,(R Z5743 u117 117),Z2224,Z2224⟩,⟨(R u57 Z2938 57),Z6632,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u76 Z587 76),Z4554,(R Z7490 u82 82),(R u76 Z587 76)⟩,⟨Z1743,(R (R Z5484 u109 109) u117 117),Z1743,Z1743⟩,⟨(R u126 Z2386 126),Z5838,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨(R u126 Z3303 126),(R Z6791 u80 80),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z919,(R (R Z5102 u84 84) u93 93),Z7605,Z919⟩,⟨Z1842,(R Z5566 u93 93),Z1842,Z1842⟩,⟨Z2619,(R Z6064 u28 28),Z2619,Z2619⟩,⟨Z3521,Z6879,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3799,Z7175,(R u65 Z34 65)⟩,⟨(R u90 Z1317 90),Z5217,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u40 Z2055 40),(R (R Z5683 u109 109) u117 117),(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨(R u62 Z2781 62),Z6420,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z340 7),Z4336,Z7380,(R u7 Z340 7)⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),(R Z5420 u93 93),(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨Z2250,(R Z5765 u109 109),Z2250,Z2250⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z6716 u80 80),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R (R (R Z650 u78 78) u93 93) u109 109),(R (R Z4620 u63 63) u127 127),(R Z7518 u82 82),(R (R (R Z650 u78 78) u93 93) u109 109)⟩,⟨Z1763,(R (R Z5508 u63 63) u127 127),Z1763,Z1763⟩,⟨(R (R Z2450 u109 109) u127 127),(R Z5858 u117 117),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3333,Z6811,Z3333,Z3333⟩⟩,⟨⟨Z977,(R Z5127 u84 84),(R Z7649 u28 28),Z977⟩,⟨(R Z1870 u104 104),(R Z5594 u117 117),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2647,Z6144,Z2647,Z2647⟩,⟨Z3593,(R Z6933 u80 80),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3859,Z7232,(R u65 Z70 65)⟩,⟨Z1372,Z5237,Z1372,Z1372⟩,⟨Z2159,(R (R (R Z5704 u63 63) u117 117) u127 127),Z2159,Z2159⟩,⟨Z2828,Z6484,Z2828,Z2828⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4408 u93 93) u117 117),(R Z7417 u80 80),(R u65 Z424 65)⟩,⟨(R (R Z1658 u80 80) u94 94),Z5447,(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R u76 Z2278 76),(R Z5783 u117 117),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u121 Z3060 121),Z6745,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u14 Z676 14),Z4686,(R Z7549 u82 82),(R u14 Z676 14)⟩,⟨(R Z1791 u3 3),(R Z5525 u93 93),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨(R (R Z2504 u80 80) u104 104),Z5906,(R (R Z2504 u80 80) u104 104),(R (R Z2504 u80 80) u104 104)⟩,⟨Z3384,Z6833,Z3384,Z3384⟩⟩,⟨⟨Z1077,(R Z5150 u84 84),Z7732,Z1077⟩,⟨(R (R Z1923 u109 109) u117 117),Z5614,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨Z2671,Z6224,Z2671,Z2671⟩,⟨Z3645,Z6990,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4124 u84 84),(R Z7295 u80 80),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1427,Z5265,Z1427,Z1427⟩,⟨Z2196,Z5723,Z2196,Z2196⟩,⟨(R u40 Z2888 40),(R Z6544 u28 28),(R u40 Z2888 40),(R u40 Z2888 40)⟩⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u15 15),(R (R Z4468 u63 63) u127 127),(R Z7454 u80 80),(R (R (R Z514 u3 3) u12 12) u15 15)⟩,⟨(R u65 Z1703 65),Z5466,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2313,(R (R Z5810 u63 63) u127 127),Z2313,Z2313⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6767,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4732 u63 63) u127 127),Z7584,(R u1 Z823 1)⟩,⟨Z1820,(R Z5544 u93 93),Z1820,Z1820⟩,⟨Z2572,Z5996,Z2572,Z2572⟩,⟨Z3469,Z6852,Z3469,Z3469⟩⟩,⟨⟨Z1182,(R (R Z5169 u84 84) u109 109),(R Z7752 u28 28),Z1182⟩,⟨(R Z1976 u104 104),Z5636,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2689,Z6288,Z2689,Z2689⟩,⟨Z3707,Z7046,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3760,Z7112,(R u65 Z22 65)⟩,⟨(R Z1232 u87 87),(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),Z7806,(R Z1232 u87 87)⟩,⟨(R u40 Z2035 40),(R Z5664 u109 109),(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨Z2731,(R Z6372 u82 82),Z2731,Z2731⟩⟩,⟨⟨(R u71 Z324 71),Z4204,(R Z7353 u28 28),(R u71 Z324 71)⟩,⟨(R u62 (R u14 Z1516 14) 62),(R Z5299 u117 117),(R u62 (R u14 Z1516 14) 62),(R u62 (R u14 Z1516 14) 62)⟩,⟨Z2236,(R Z5747 u117 117),Z2236,Z2236⟩,⟨(R u57 Z2945 57),Z6652,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),Z4564,(R Z7495 u82 82),(R (R u76 Z594 76) u80 80)⟩,⟨Z1750,Z5489,Z1750,Z1750⟩,⟨Z2401,(R Z5843 u117 117),Z2401,Z2401⟩,⟨Z3317,(R (R Z6796 u28 28) u82 82),Z3317,Z3317⟩⟩,⟨⟨(R (R Z942 u3 3) u23 23),(R (R (R Z5111 u84 84) u93 93) u117 117),Z7616,(R (R Z942 u3 3) u23 23)⟩,⟨Z1852,(R (R (R Z5576 u63 63) u93 93) u127 127),Z1852,Z1852⟩,⟨Z2626,Z6092,Z2626,Z2626⟩,⟨Z3531,(R Z6891 u28 28),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3823,(R Z7191 u80 80),(R u1 Z38 1)⟩,⟨(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R Z5222 u93 93),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122)⟩,⟨(R u57 Z2089 57),Z5691,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 Z2789 62),Z6428,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),Z4352,Z7385,(R u40 (R u7 Z344 7) 40)⟩,⟨Z1614,(R (R Z5427 u93 93) u117 117),Z1614,Z1614⟩,⟨Z2259,Z5769,Z2259,Z2259⟩,⟨Z3018,Z6723,Z3018,Z3018⟩⟩,⟨⟨(R u14 Z655 14),(R (R Z4636 u109 109) u117 117),(R (R Z7524 u28 28) u82 82),(R u14 Z655 14)⟩,⟨Z1767,(R Z5512 u93 93),Z1767,Z1767⟩,⟨Z2454,(R (R Z5862 u63 63) u127 127),Z2454,Z2454⟩,⟨Z3341,Z6816,Z3341,Z3341⟩⟩,⟨⟨Z986,(R Z5132 u84 84),Z7667,Z986⟩,⟨Z1879,Z5601,Z1879,Z1879⟩,⟨Z2658,Z6172,Z2658,Z2658⟩,⟨Z3609,(R Z6940 u80 80),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3863,Z7244,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1379,(R Z5243 u117 117),Z1379,Z1379⟩,⟨Z2164,Z5708,Z2164,Z2164⟩,⟨(R (R Z2849 u23 23) u63 63),Z6500,(R (R Z2849 u23 23) u63 63),(R (R Z2849 u23 23) u63 63)⟩⟩,⟨⟨Z436,Z4424,(R (R Z7434 u28 28) u80 80),Z436⟩,⟨(R u1 Z1668 1),Z5452,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2282,(R Z5789 u109 109),Z2282,Z2282⟩,⟨(R (R Z3094 u28 28) u64 64),Z6751,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z745 71),Z4700,(R Z7555 u82 82),(R u71 Z745 71)⟩,⟨Z1797,(R Z5530 u93 93),Z1797,Z1797⟩,⟨(R u57 Z2512 57),Z5942,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3390,Z6838,Z3390,Z3390⟩⟩,⟨⟨Z1082,(R Z5154 u84 84),(R Z7737 u28 28),Z1082⟩,⟨(R u40 Z1928 40),Z5618,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨Z2675,(R Z6240 u82 82),Z2675,Z2675⟩,⟨Z3656,(R Z6995 u28 28),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u14 Z261 14),(R Z4144 u84 84),(R Z7301 u80 80),(R u14 Z261 14)⟩,⟨(R u90 (R u76 Z1436 76) 90),Z5270,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨Z2206,(R Z5730 u109 109),Z2206,Z2206⟩,⟨Z2908,(R Z6568 u28 28),Z2908,Z2908⟩⟩,⟨⟨(R u76 Z523 76),(R Z4500 u117 117),(R Z7461 u80 80),(R u76 Z523 76)⟩,⟨Z1720,Z5470,Z1720,Z1720⟩,⟨Z2320,(R (R Z5816 u63 63) u127 127),Z2320,Z2320⟩,⟨(R u62 Z3192 62),Z6772,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u1 Z830 1),(R Z5068 u84 84),(R Z7589 u28 28),(R u1 Z830 1)⟩,⟨(R u40 Z1824 40),(R Z5548 u93 93),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨Z2584,Z6008,Z2584,Z2584⟩,⟨Z3475,Z6859,Z3475,Z3475⟩⟩,⟨⟨Z1197,(R Z5173 u84 84),(R Z7757 u28 28),Z1197⟩,⟨(R u40 (R u7 Z1986 7) 40),(R (R Z5642 u63 63) u127 127),(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨Z2697,(R Z6304 u80 80),Z2697,Z2697⟩,⟨Z3713,Z7056,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3776,(R Z7133 u28 28),(R u65 Z26 65)⟩,⟨(R u57 Z1248 57),(R Z5208 u93 93),Z7822,(R u57 Z1248 57)⟩,⟨(R u40 Z2042 40),Z5670,(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨Z2740,(R Z6396 u82 82),Z2740,Z2740⟩⟩,⟨⟨(R u71 Z331 71),Z4248,(R Z7358 u28 28),(R u71 Z331 71)⟩,⟨(R (R Z1574 u15 15) u23 23),(R (R Z5306 u63 63) u127 127),(R (R Z1574 u15 15) u23 23),(R (R Z1574 u15 15) u23 23)⟩,⟨Z2240,(R (R Z5752 u63 63) u127 127),Z2240,Z2240⟩,⟨(R u121 Z2956 121),Z6672,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R (R Z4586 u63 63) u127 127),(R Z7501 u82 82),(R (R u76 Z598 76) u80 80)⟩,⟨Z1755,Z5496,Z1755,Z1755⟩,⟨(R Z2423 u15 15),(R Z5847 u117 117),(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3321,(R Z6803 u82 82),Z3321,Z3321⟩⟩,⟨⟨(R (R Z966 u84 84) u87 87),(R Z5116 u84 84),Z7622,(R (R Z966 u84 84) u87 87)⟩,⟨Z1859,(R (R Z5581 u93 93) u117 117),Z1859,Z1859⟩,⟨Z2635,Z6108,Z2635,Z2635⟩,⟨Z3547,Z6919,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3829,(R Z7208 u82 82),(R u1 Z43 1)⟩,⟨Z1355,(R Z5228 u93 93),Z1355,Z1355⟩,⟨(R u121 Z2112 121),Z5695,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 Z2812 126),Z6448,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R (R Z4368 u63 63) u127 127),(R (R Z7398 u80 80) u82 82),(R (R Z386 u80 80) u104 104)⟩,⟨(R (R Z1632 u28 28) u64 64),Z5433,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2270,(R (R Z5773 u63 63) u127 127),Z2270,Z2270⟩,⟨(R u57 Z3032 57),Z6731,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u14 Z661 14),(R (R (R Z4648 u63 63) u109 109) u127 127),(R (R Z7530 u28 28) u82 82),(R u14 Z661 14)⟩,⟨Z1773,(R Z5516 u93 93),Z1773,Z1773⟩,⟨(R u40 Z2463 40),(R (R Z5867 u63 63) u127 127),(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3355,Z6822,Z3355,Z3355⟩⟩,⟨⟨(R (R Z1044 u5 5) u23 23),(R (R (R Z5137 u63 63) u84 84) u127 127),(R Z7693 u28 28),(R (R Z1044 u5 5) u23 23)⟩,⟨(R Z1894 u5 5),Z5606,(R Z1894 u5 5),(R Z1894 u5 5)⟩,⟨Z2663,Z6188,Z2663,Z2663⟩,⟨Z3615,(R Z6961 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),Z3873,(R Z7255 u28 28),(R (R Z163 u3 3) u12 12)⟩,⟨Z1390,Z5247,Z1390,Z1390⟩,⟨(R Z2183 u122 122),(R Z5713 u117 117),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R (R Z2874 u87 87) u117 117),Z6520,(R (R Z2874 u87 87) u117 117),(R (R Z2874 u87 87) u117 117)⟩⟩,⟨⟨(R u76 Z470 76),Z4444,(R (R Z7444 u28 28) u80 80),(R u76 Z470 76)⟩,⟨(R u1 Z1675 1),(R Z5456 u109 109),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u76 Z2286 76),Z5797,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R Z3118 u122 122),Z6756,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u71 Z751 71),(R Z4712 u117 117),Z7571,(R u71 Z751 71)⟩,⟨Z1808,(R (R Z5534 u93 93) u109 109),Z1808,Z1808⟩,⟨(R u121 Z2541 121),Z5964,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3427,(R Z6842 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z1098,(R Z5158 u84 84),(R Z7741 u28 28),Z1098⟩,⟨Z1957,(R (R Z5624 u63 63) u127 127),Z1957,Z1957⟩,⟨Z2679,Z6252,Z2679,Z2679⟩,⟨Z3670,Z7007,Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z289,(R Z4162 u84 84),(R Z7314 u82 82),Z289⟩,⟨Z1455,(R (R Z5276 u63 63) u127 127),Z1455,Z1455⟩,⟨Z2212,Z5735,Z2212,Z2212⟩,⟨Z2917,Z6588,Z2917,Z2917⟩⟩,⟨⟨Z545,Z4516,(R Z7471 u80 80),Z545⟩,⟨Z1729,Z5474,Z1729,Z1729⟩,⟨(R u62 Z2356 62),(R (R Z5824 u109 109) u117 117),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨(R u126 Z3197 126),(R Z6780 u80 80),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z854 65),(R Z5089 u84 84),(R Z7594 u28 28),(R u65 Z854 65)⟩,⟨(R u40 Z1829 40),(R Z5553 u93 93),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨Z2598,Z6032,Z2598,Z2598⟩,⟨Z3498,Z6865,Z3498,Z3498⟩⟩,⟨⟨Z1201,(R (R (R Z5177 u63 63) u84 84) u127 127),(R Z7766 u28 28),Z1201⟩,⟨(R u7 Z1993 7),(R Z5647 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2704,(R Z6324 u80 80),Z2704,Z2704⟩,⟨Z3725,Z7064,Z3725,Z3725⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3738,(R Z7075 u80 80),(R u1 Z15 1)⟩,⟨Z1222,(R (R (R Z5182 u63 63) u84 84) u127 127),Z7783,Z1222⟩,⟨(R u71 Z2018 71),Z5654,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2716 u84 84),(R Z6344 u80 80),(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4178 u84 84),Z7330,(R Z297 u78 78)⟩,⟨Z1469,(R (R Z5284 u63 63) u127 127),Z1469,Z1469⟩,⟨Z2221,Z5740,Z2221,Z2221⟩,⟨(R Z2929 u104 104),Z6608,(R Z2929 u104 104),(R Z2929 u104 104)⟩⟩,⟨⟨(R u76 Z581 76),(R Z4540 u117 117),(R Z7477 u80 80),(R u76 Z581 76)⟩,⟨Z1739,(R Z5481 u109 109),Z1739,Z1739⟩,⟨(R u62 Z2365 62),(R (R (R (R Z5834 u63 63) u109 109) u117 117) u127 127),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z6787 u80 80),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨Z887,(R Z5099 u84 84),Z7601,Z887⟩,⟨(R u40 Z1835 40),(R (R (R Z5562 u93 93) u109 109) u117 117),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R (R Z2612 u82 82) u122 122),Z6052,(R (R Z2612 u82 82) u122 122),(R (R Z2612 u82 82) u122 122)⟩,⟨Z3506,Z6872,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3784,Z7155,(R u65 Z31 65)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5213,Z7832,(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u40 Z2052 40),Z5678,(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨(R u62 Z2774 62),(R Z6411 u28 28),(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u7 Z337 7),Z4328,Z7370,(R u7 Z337 7)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R Z5312 u63 63) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨Z2245,Z5758,Z2245,Z2245⟩,⟨(R u121 Z2961 121),Z6712,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z625 u5 5) u15 15),(R Z4608 u117 117),(R (R Z7512 u28 28) u82 82),(R (R Z625 u5 5) u15 15)⟩,⟨Z1760,(R Z5503 u117 117),Z1760,Z1760⟩,⟨Z2434,Z5855,Z2434,Z2434⟩,⟨Z3326,(R Z6808 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z973,(R (R Z5123 u84 84) u117 117),Z7641,Z973⟩,⟨(R Z1867 u104 104),Z5589,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2644,Z6128,Z2644,Z2644⟩,⟨Z3579,Z6926,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3840,Z7221,(R u65 Z65 65)⟩,⟨(R Z1363 u28 28),(R (R (R Z5234 u63 63) u93 93) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2136,(R (R Z5701 u63 63) u127 127),Z2136,Z2136⟩,⟨(R Z2821 u117 117),Z6468,(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4392 u93 93) u109 109),(R Z7412 u80 80),(R u1 Z402 1)⟩,⟨(R Z1654 u94 94),Z5444,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u76 Z2275 76),(R Z5779 u117 117),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u121 Z3048 121),Z6740,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u14 Z667 14),(R (R Z4672 u63 63) u127 127),(R Z7540 u82 82),(R u14 Z667 14)⟩,⟨(R Z1788 u3 3),(R Z5521 u93 93),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨Z2486,(R (R Z5872 u63 63) u127 127),Z2486,Z2486⟩,⟨Z3375,(R Z6829 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R (R Z1074 u93 93) u117 117),(R Z5146 u84 84),Z7705,(R (R Z1074 u93 93) u117 117)⟩,⟨(R Z1920 u117 117),Z5611,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2668,Z6208,Z2668,Z2668⟩,⟨Z3633,Z6976,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3878,Z7276,(R Z190 u84 84)⟩,⟨(R u90 (R u76 Z1423 76) 90),Z5261,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2189,Z5718,Z2189,Z2189⟩,⟨Z2882,(R Z6533 u28 28),Z2882,Z2882⟩⟩,⟨⟨(R u90 Z486 90),Z4462,(R (R Z7450 u28 28) u80 80),(R u90 Z486 90)⟩,⟨(R u65 Z1698 65),(R (R Z5463 u63 63) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2304,Z5804,Z2304,Z2304⟩,⟨Z3124,Z6762,Z3124,Z3124⟩⟩,⟨⟨Z811,(R (R Z4726 u63 63) u127 127),Z7579,Z811⟩,⟨Z1817,(R (R (R Z5541 u63 63) u93 93) u127 127),Z1817,Z1817⟩,⟨Z2561,Z5984,Z2561,Z2561⟩,⟨Z3452,Z6848,Z3452,Z3452⟩⟩,⟨⟨(R Z1126 u94 94),(R (R (R Z5164 u63 63) u84 84) u127 127),(R Z7748 u28 28),(R Z1126 u94 94)⟩,⟨(R Z1973 u104 104),Z5632,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2684,Z6272,Z2684,Z2684⟩,⟨Z3691,Z7026,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3756,(R Z7097 u28 28),(R u65 Z19 65)⟩,⟨(R (R Z1229 u84 84) u87 87),(R (R (R Z5186 u63 63) u84 84) u127 127),Z7799,(R (R Z1229 u84 84) u87 87)⟩,⟨(R u71 Z2023 71),Z5661,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2723,(R Z6360 u82 82),Z2723,Z2723⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4186 u63 63) u84 84) u127 127),Z7339,(R u71 Z319 71)⟩,⟨(R u62 Z1509 62),(R Z5294 u117 117),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2226,Z5744,Z2226,Z2226⟩,⟨(R u57 Z2939 57),Z6640,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u76 Z588 76),Z4556,(R (R Z7491 u28 28) u82 82),(R u76 Z588 76)⟩,⟨Z1744,(R Z5485 u109 109),Z1744,Z1744⟩,⟨(R u126 Z2388 126),(R Z5839 u117 117),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨(R u126 Z3304 126),(R Z6792 u80 80),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z926,(R (R Z5105 u84 84) u93 93),Z7612,Z926⟩,⟨Z1846,(R (R Z5568 u93 93) u117 117),Z1846,Z1846⟩,⟨Z2620,Z6068,Z2620,Z2620⟩,⟨Z3522,Z6881,Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z35,Z3801,(R Z7178 u28 28),Z35⟩,⟨(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),Z5219,(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122)⟩,⟨(R u40 Z2056 40),(R Z5684 u109 109),(R u40 Z2056 40),(R u40 Z2056 40)⟩,⟨(R u62 Z2783 62),Z6424,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R Z4340 u109 109),Z7381,(R u40 (R u7 Z341 7) 40)⟩,⟨Z1606,(R Z5421 u93 93),Z1606,Z1606⟩,⟨Z2253,(R Z5766 u109 109),Z2253,Z2253⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6718,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R Z4624 u109 109),(R Z7520 u82 82),(R (R Z651 u93 93) u109 109)⟩,⟨Z1764,(R Z5509 u93 93),Z1764,Z1764⟩,⟨(R (R Z2451 u109 109) u127 127),(R (R (R Z5859 u63 63) u117 117) u127 127),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3335,Z6812,Z3335,Z3335⟩⟩,⟨⟨Z980,(R Z5128 u84 84),(R Z7650 u28 28),Z980⟩,⟨Z1871,Z5596,Z1871,Z1871⟩,⟨Z2649,Z6148,Z2649,Z2649⟩,⟨Z3595,(R (R Z6936 u28 28) u80 80),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3860,(R Z7238 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1373,Z5238,Z1373,Z1373⟩,⟨Z2160,Z5705,Z2160,Z2160⟩,⟨Z2831,Z6488,Z2831,Z2831⟩⟩,⟨⟨(R u65 Z427 65),(R Z4412 u93 93),(R Z7420 u80 80),(R u65 Z427 65)⟩,⟨Z1659,Z5448,Z1659,Z1659⟩,⟨Z2279,(R (R (R Z5785 u63 63) u117 117) u127 127),Z2279,Z2279⟩,⟨Z3071,Z6746,Z3071,Z3071⟩⟩,⟨⟨(R u14 Z677 14),Z4688,(R Z7550 u82 82),(R u14 Z677 14)⟩,⟨Z1793,(R Z5526 u93 93),Z1793,Z1793⟩,⟨(R (R Z2505 u80 80) u104 104),Z5918,(R (R Z2505 u80 80) u104 104),(R (R Z2505 u80 80) u104 104)⟩,⟨Z3385,Z6835,Z3385,Z3385⟩⟩,⟨⟨Z1078,(R Z5151 u84 84),(R Z7733 u28 28),Z1078⟩,⟨Z1924,Z5615,Z1924,Z1924⟩,⟨Z2672,Z6228,Z2672,Z2672⟩,⟨Z3647,(R Z6992 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4132 u84 84),(R (R Z7297 u28 28) u80 80),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u76 Z1430 76),Z5266,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2198,(R Z5726 u109 109),Z2198,Z2198⟩,⟨(R u40 Z2894 40),(R Z6548 u28 28),(R u40 Z2894 40),(R u40 Z2894 40)⟩⟩,⟨⟨(R (R (R Z515 u3 3) u12 12) u15 15),Z4472,(R Z7455 u80 80),(R (R (R Z515 u3 3) u12 12) u15 15)⟩,⟨(R u65 Z1704 65),Z5467,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2316,(R Z5811 u117 117),Z2316,Z2316⟩,⟨(R u62 Z3181 62),(R Z6769 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z5059 u84 84) u93 93),Z7585,(R u1 Z825 1)⟩,⟨Z1821,(R Z5545 u93 93),Z1821,Z1821⟩,⟨Z2576,Z6004,Z2576,Z2576⟩,⟨Z3470,Z6853,Z3470,Z3470⟩⟩,⟨⟨Z1193,(R (R Z5170 u84 84) u109 109),(R Z7753 u28 28),Z1193⟩,⟨Z1977,(R (R Z5637 u63 63) u127 127),Z1977,Z1977⟩,⟨Z2693,Z6292,Z2693,Z2693⟩,⟨Z3708,Z7047,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3762,Z7122,(R u65 Z23 65)⟩,⟨(R (R Z1233 u84 84) u87 87),(R Z5190 u84 84),Z7813,(R (R Z1233 u84 84) u87 87)⟩,⟨(R u40 Z2036 40),Z5665,(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨Z2732,(R Z6376 u82 82),Z2732,Z2732⟩⟩,⟨⟨(R u71 Z326 71),Z4212,(R Z7354 u28 28),(R u71 Z326 71)⟩,⟨(R u62 (R u14 Z1520 14) 62),Z5301,(R u62 (R u14 Z1520 14) 62),(R u62 (R u14 Z1520 14) 62)⟩,⟨Z2237,(R (R (R Z5749 u63 63) u117 117) u127 127),Z2237,Z2237⟩,⟨(R u57 Z2948 57),Z6660,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R Z4576 u117 117),(R Z7497 u82 82),(R (R u76 Z595 76) u80 80)⟩,⟨Z1752,(R Z5490 u117 117),Z1752,Z1752⟩,⟨Z2402,Z5844,Z2402,Z2402⟩,⟨Z3318,(R Z6799 u82 82),Z3318,Z3318⟩⟩,⟨⟨(R (R Z943 u3 3) u23 23),(R (R Z5112 u84 84) u93 93),Z7617,(R (R Z943 u3 3) u23 23)⟩,⟨Z1853,(R (R Z5577 u93 93) u117 117),Z1853,Z1853⟩,⟨Z2630,Z6096,Z2630,Z2630⟩,⟨Z3534,Z6892,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3824,(R (R Z7192 u28 28) u80 80),(R u1 Z39 1)⟩,⟨Z1341,(R Z5224 u93 93),Z1341,Z1341⟩,⟨(R u57 Z2095 57),(R (R Z5692 u63 63) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u62 Z2790 62),Z6436,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4356 u117 117),Z7386,(R u71 Z361 71)⟩,⟨Z1620,(R Z5428 u93 93),Z1620,Z1620⟩,⟨(R Z2264 u12 12),(R Z5770 u117 117),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u57 Z3020 57),Z6724,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u14 Z656 14),(R Z4640 u109 109),(R (R Z7525 u28 28) u82 82),(R u14 Z656 14)⟩,⟨Z1768,(R (R Z5513 u93 93) u109 109),Z1768,Z1768⟩,⟨(R u40 Z2456 40),(R Z5863 u117 117),(R u40 Z2456 40),(R u40 Z2456 40)⟩,⟨Z3351,Z6817,Z3351,Z3351⟩⟩,⟨⟨Z989,(R Z5133 u84 84),Z7672,Z989⟩,⟨Z1885,Z5602,Z1885,Z1885⟩,⟨Z2660,(R Z6176 u80 80),Z2660,Z2660⟩,⟨Z3610,(R (R Z6949 u28 28) u82 82),Z3610,Z3610⟩⟩⟩,⟨⟨⟨Z141,Z3864,(R Z7248 u28 28),Z141⟩,⟨Z1384,Z5244,Z1384,Z1384⟩,⟨Z2173,Z5710,Z2173,Z2173⟩,⟨(R (R Z2850 u23 23) u63 63),Z6504,(R (R Z2850 u23 23) u63 63),(R (R Z2850 u23 23) u63 63)⟩⟩,⟨⟨Z440,Z4428,(R Z7437 u80 80),Z440⟩,⟨(R u1 Z1669 1),(R (R Z5453 u63 63) u127 127),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u76 Z2283 76),(R Z5794 u109 109),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R (R Z3097 u28 28) u64 64),Z6753,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z746 71),Z4702,(R Z7556 u82 82),(R u71 Z746 71)⟩,⟨Z1799,(R (R (R Z5531 u63 63) u93 93) u127 127),Z1799,Z1799⟩,⟨(R u57 Z2518 57),Z5950,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3422,(R Z6839 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z1086,(R Z5155 u84 84),(R Z7738 u28 28),Z1086⟩,⟨Z1931,Z5619,Z1931,Z1931⟩,⟨Z2676,Z6244,Z2676,Z2676⟩,⟨Z3661,(R Z6997 u28 28),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z263,(R Z4148 u84 84),(R Z7303 u80 80),Z263⟩,⟨(R u76 Z1439 76),Z5271,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2207,(R (R (R Z5731 u63 63) u109 109) u127 127),Z2207,Z2207⟩,⟨Z2909,Z6572,Z2909,Z2909⟩⟩,⟨⟨(R u76 Z526 76),Z4504,(R Z7466 u80 80),(R u76 Z526 76)⟩,⟨Z1723,Z5471,Z1723,Z1723⟩,⟨Z2348,(R Z5817 u109 109),Z2348,Z2348⟩,⟨(R u62 Z3193 62),Z6773,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5069 u84 84) u117 117),(R Z7590 u28 28),(R u65 Z849 65)⟩,⟨(R u40 Z1825 40),(R (R (R Z5550 u63 63) u93 93) u127 127),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2585,Z6020,Z2585,Z2585⟩,⟨Z3488,Z6860,Z3488,Z3488⟩⟩,⟨⟨Z1198,(R (R Z5174 u84 84) u117 117),(R Z7763 u28 28),Z1198⟩,⟨(R u40 (R u7 Z1987 7) 40),(R Z5643 u117 117),(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨Z2698,(R Z6308 u80 80),Z2698,Z2698⟩,⟨Z3716,(R Z7058 u28 28),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3778,Z7139,(R u65 Z27 65)⟩,⟨(R u57 Z1250 57),Z5209,Z7827,(R u57 Z1250 57)⟩,⟨(R u40 Z2044 40),(R (R Z5671 u63 63) u127 127),(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨Z2741,(R Z6400 u82 82),Z2741,Z2741⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R (R Z4252 u63 63) u127 127),(R Z7359 u28 28),(R (R u71 Z333 71) u87 87)⟩,⟨(R (R (R Z1577 u15 15) u23 23) u63 63),(R Z5307 u117 117),(R (R (R Z1577 u15 15) u23 23) u63 63),(R (R (R Z1577 u15 15) u23 23) u63 63)⟩,⟨Z2241,Z5754,Z2241,Z2241⟩,⟨(R u121 Z2957 121),Z6692,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z599,(R (R Z4588 u63 63) u127 127),(R (R Z7502 u28 28) u82 82),Z599⟩,⟨Z1756,(R (R Z5498 u63 63) u127 127),Z1756,Z1756⟩,⟨(R (R Z2425 u15 15) u63 63),Z5850,(R (R Z2425 u15 15) u63 63),(R (R Z2425 u15 15) u63 63)⟩,⟨Z3322,(R Z6804 u82 82),Z3322,Z3322⟩⟩,⟨⟨(R Z967 u84 84),(R Z5117 u84 84),Z7632,(R Z967 u84 84)⟩,⟨Z1860,(R (R (R (R Z5583 u63 63) u93 93) u117 117) u127 127),Z1860,Z1860⟩,⟨Z2637,(R Z6112 u80 80),Z2637,Z2637⟩,⟨Z3548,Z6920,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3830,(R Z7209 u82 82),(R u1 Z44 1)⟩,⟨Z1358,(R Z5229 u93 93),Z1358,Z1358⟩,⟨(R u121 Z2117 121),Z5696,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z2813 126),Z6452,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z387,(R Z4372 u93 93),(R (R Z7400 u80 80) u82 82),Z387⟩,⟨Z1637,Z5434,Z1637,Z1637⟩,⟨Z2271,(R Z5775 u117 117),Z2271,Z2271⟩,⟨(R u57 Z3033 57),(R Z6733 u80 80),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u14 Z663 14),Z4656,(R Z7532 u82 82),(R u14 Z663 14)⟩,⟨Z1776,(R (R Z5517 u93 93) u117 117),Z1776,Z1776⟩,⟨Z2467,(R (R Z5868 u63 63) u127 127),Z2467,Z2467⟩,⟨Z3357,Z6823,Z3357,Z3357⟩⟩,⟨⟨(R (R Z1046 u5 5) u23 23),(R Z5138 u84 84),(R Z7694 u28 28),(R (R Z1046 u5 5) u23 23)⟩,⟨(R Z1895 u5 5),(R (R Z5607 u63 63) u127 127),(R Z1895 u5 5),(R Z1895 u5 5)⟩,⟨Z2664,Z6192,Z2664,Z2664⟩,⟨Z3616,Z6964,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3874,(R Z7256 u28 28),(R Z164 u3 3)⟩,⟨Z1391,(R Z5254 u117 117),Z1391,Z1391⟩,⟨(R Z2185 u122 122),Z5714,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R (R (R Z2875 u87 87) u117 117) u127 127),Z6523,(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R (R Z2875 u87 87) u117 117) u127 127)⟩⟩,⟨⟨(R u90 Z476 90),Z4448,(R (R Z7445 u28 28) u80 80),(R u90 Z476 90)⟩,⟨(R u65 Z1689 65),Z5457,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u76 Z2287 76),(R Z5798 u117 117),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R Z3119 u122 122),Z6757,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R Z754 u80 80),(R Z4716 u117 117),Z7572,(R Z754 u80 80)⟩,⟨Z1813,(R Z5536 u93 93),Z1813,Z1813⟩,⟨(R u121 Z2542 121),Z5968,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3428,(R Z6844 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z1105,(R Z5160 u84 84),(R Z7742 u28 28),Z1105⟩,⟨Z1968,(R Z5625 u109 109),Z1968,Z1968⟩,⟨Z2680,(R Z6256 u28 28),Z2680,Z2680⟩,⟨Z3672,Z7010,Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z292,(R Z4168 u84 84),(R Z7316 u82 82),Z292⟩,⟨Z1458,Z5278,Z1458,Z1458⟩,⟨Z2213,Z5736,Z2213,Z2213⟩,⟨Z2922,Z6592,Z2922,Z2922⟩⟩,⟨⟨(R u76 Z574 76),(R Z4524 u109 109),(R Z7472 u80 80),(R u76 Z574 76)⟩,⟨Z1732,Z5476,Z1732,Z1732⟩,⟨(R u62 (R u14 Z2358 14) 62),(R (R (R Z5827 u63 63) u109 109) u127 127),(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨(R u126 Z3198 126),(R Z6782 u80 80),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u65 Z856 65),(R Z5092 u84 84),(R Z7595 u28 28),(R u65 Z856 65)⟩,⟨(R u40 Z1830 40),(R Z5556 u93 93),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R Z2607 u122 122),Z6036,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3500,Z6866,Z3500,Z3500⟩⟩,⟨⟨(R Z1203 u23 23),(R Z5178 u84 84),(R Z7767 u28 28),(R Z1203 u23 23)⟩,⟨(R u7 Z1995 7),(R (R (R Z5649 u63 63) u117 117) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2706,(R Z6325 u80 80),Z2706,Z2706⟩,⟨Z3729,Z7067,Z3729,Z3729⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38020 ok38020)
