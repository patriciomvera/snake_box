import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s23371 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1026937269984591896) (lf 155653) (lf 155653)) (node (lf 828759099600830600) (lf 123152416637014) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 5302214727) (lf 1071957877524906022) (lf 5302214727) (lf 5302214727)) (lf 3244315)) (node (node (lf 1155085) (lf 9150566931048665137180) (lf 1155085) (lf 1155085)) (node (lf 16174686381) (lf 91268592222216) (lf 16174686381) (lf 16174686381)) (node (lf 123709622493385) (lf 1071978769453793374) (lf 123709622493385) (lf 123709622493385)) (lf 126452897726488)) (node (node (lf 117108525670547) (lf 954862084163272756) (lf 117108525670547) (lf 117108525670547)) (node (lf 35738356244511) (lf 999900281742016524) (lf 35738356244511) (lf 35738356244511)) (lf 57181383196708) (lf 1026922978950807610)) (node (node (lf 53330676293657) (lf 1116998268757917760) (lf 53330676293657) (lf 53330676293657)) (node (lf 8412670170696942895236) (lf 101165807435802) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 974899) (lf 1117015861950873696))) (node (node (node (lf 1597579) (lf 1026943867054456856) (lf 1597579) (lf 1597579)) (node (lf 837764100167843978) (lf 9150666044325327929434) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 14698586323) (lf 101166479114282) (lf 14698586323) (lf 14698586323)) (lf 3309867)) (node (node (lf 1187975) (lf 7822338316140471222316) (lf 1187975) (lf 1187975)) (node (lf 3557179428) (lf 1071957875511640072) (lf 3557179428) (lf 3557179428)) (node (lf 14899962066) (lf 13288407110) (lf 14899962066) (lf 14899962066)) (lf 981870490002604060)) (node (node (lf 13745439023113) (lf 9150593965840568942644) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362469408) (lf 1071938082556821524) (lf 4362469408) (lf 4362469408)) (lf 1108012517094375590) (lf 105562445267008)) (node (node (lf 1008911880453062800) (lf 1026930672914841672) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1035941177416278150) (lf 130849266532378) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 974951) (lf 1026906483658555416))) (node (node (node (lf 13221568645) (lf 7379508363183486566428) (lf 13221568645) (lf 13221568645)) (node (lf 11879686285) (lf 6493884492663606050824) (lf 11879686285) (lf 11879686285)) (node (lf 118761551708308) (lf 7453340386469849055280) (lf 118761551708308) (lf 118761551708308)) (lf 3260747)) (node (node (lf 2214731789) (lf 94565114232876) (lf 2214731789) (lf 2214731789)) (node (lf 855785096216887446) (lf 8191327221019652587528) (lf 855785096216887446) (lf 855785096216887446)) (lf 123160269373646) (lf 954857688331354156)) (node (node (lf 18143888236565) (lf 954865381355978810) (lf 18143888236565) (lf 18143888236565)) (node (lf 13624729795) (lf 909828289731313684) (lf 13624729795) (lf 13624729795)) (lf 60480320979018) (lf 981896878281670732)) (node (node (lf 55528894341157) (lf 1008918473160179788) (lf 55528894341157) (lf 55528894341157)) (node (lf 118760746303684) (lf 8781505950983259668512) (lf 118760746303684) (lf 118760746303684)) (lf 16711876792) (lf 981883680853491736))) (node (node (node (lf 1122313) (lf 9150503880653881835548) (lf 1122313) (lf 1122313)) (node (lf 12819226791) (lf 8191029983444245594120) (lf 12819226791) (lf 12819226791)) (node (lf 53332287348809) (lf 972886383511928902) (lf 53332287348809) (lf 53332287348809)) (lf 105562176487448)) (node (node (lf 5570256915) (lf 864790091615698996) (lf 5570256915) (lf 5570256915)) (node (lf 34088820293674) (lf 7010483400919983849484) (lf 34088820293674) (lf 34088820293674)) (lf 1859683) (lf 1035926879402246196)) (node (node (lf 4228112411) (lf 9150611983537613340730) (lf 4228112411) (lf 4228112411)) (node (lf 117111747289283) (lf 7453250300183650320406) (lf 117111747289283) (lf 117111747289283)) (lf 131957436039342) (lf 125353386082390)) (node (node (lf 10847144907794593103878) (lf 9150566961834990714964) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 927853687049044106) (lf 972878685588357156) (lf 927853687049044106) (lf 927853687049044106)) (lf 3293449) (lf 1008911876090232856)))) (node (node (node (node (lf 548899) (lf 119852807929880) (lf 548899) (lf 548899)) (node (lf 101166882275464) (lf 1080989262411497558) (lf 101166882275464) (lf 101166882275464)) (node (lf 7449731143) (lf 7453376409769309945894) (lf 7449731143) (lf 7449731143)) (lf 3244321)) (node (node (lf 112711552868493) (lf 1026906484061798428) (lf 112711552868493) (lf 112711552868493)) (node (lf 16174686353) (lf 828755799051681800) (lf 16174686353) (lf 16174686353)) (node (lf 1117015867454554312) (lf 118760007204926) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 136348502523928)) (node (node (lf 117110136283269) (lf 1008905279020646452) (lf 117110136283269) (lf 117110136283269)) (node (lf 11732417495893935505438) (lf 108861046964236) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 125909249589412) (lf 1116994970222804999)) (node (node (lf 106113677910173) (lf 8486529200181396406336) (lf 106113677910173) (lf 106113677910173)) (node (lf 56630151028807) (lf 909820588183601178) (lf 56630151028807) (lf 56630151028807)) (lf 64877763379250) (lf 1117018061242564708))) (node (node (node (lf 7158066364012550996100) (lf 1035953265466703896) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055131661) (lf 1117015860944126048) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698569875) (lf 7969876238833885413418) (lf 14698569875) (lf 14698569875)) (lf 3277107)) (node (node (lf 1302667) (lf 8486421102795223040044) (lf 1302667) (lf 1302667)) (node (lf 12148056213) (lf 107761266884616) (lf 12148056213) (lf 12148056213)) (node (lf 1826911) (lf 8191327257303536304202) (lf 1826911) (lf 1826911)) (lf 1035913685531148316)) (node (node (lf 48929945346057) (lf 9150620987438333214772) (lf 48929945346057) (lf 48929945346057)) (node (lf 106115691323553) (lf 828750302298767380) (lf 106115691323553) (lf 106115691323553)) (lf 66527500755045) (lf 1116998270033264704)) (node (node (lf 3422904355) (lf 9150566955237920948296) (lf 3422904355) (lf 3422904355)) (node (lf 40136939708425) (lf 7010528447911373914144) (lf 40136939708425) (lf 40136939708425)) (lf 2040055) (lf 1116978477548142616))) (node (node (node (lf 11074183301) (lf 810733701947621404) (lf 11074183301) (lf 11074183301)) (node (lf 3288719399) (lf 828743704423596040) (lf 3288719399) (lf 3288719399)) (node (lf 52232775721031) (lf 8781541988576371720240) (lf 52232775721031) (lf 52232775721031)) (lf 3342697)) (node (node (lf 3288604689) (lf 8855419034664868462636) (lf 3288604689) (lf 3288604689)) (node (lf 1107989974287171734) (lf 828743704692031500) (lf 1107989974287171734) (lf 1107989974287171734)) (lf 122610177917086) (lf 94567328989228)) (node (node (lf 17594132414484) (lf 8855392020763685584954) (lf 17594132414484) (lf 17594132414484)) (node (lf 15235375299) (lf 101165002719252) (lf 15235375299) (lf 15235375299)) (lf 1957999) (lf 1080976070084001868)) (node (node (lf 11611185315) (lf 9150611993433217990732) (lf 11611185315) (lf 11611185315)) (node (lf 118760746287240) (lf 118757993938976) (lf 118760746287240) (lf 118760746287240)) (lf 7919616062) (lf 98963160465432))) (node (node (node (lf 9740205143287027277830) (lf 8412670146501176623132) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 35737416605713) (lf 909801896485797896) (lf 35737416605713) (lf 35737416605713)) (node (lf 48934106505241) (lf 13557497930) (lf 48934106505241) (lf 48934106505241)) (lf 112159514787864)) (node (node (lf 12013723795) (lf 8265042163909842763828) (lf 12013723795) (lf 12013723795)) (node (lf 1581243) (lf 738667311682322444) (lf 1581243) (lf 1581243)) (lf 15504023779) (lf 1080962874132037643)) (node (node (lf 10805829783) (lf 900825484362317888) (lf 10805829783) (lf 10805829783)) (node (lf 125907840344261) (lf 972878684648833046) (lf 125907840344261) (lf 125907840344261)) (lf 62129856913457) (lf 136347495612423)) (node (node (lf 1892519) (lf 1026937270387376212) (lf 1892519) (lf 1892519)) (node (lf 1679437) (lf 7453340379872779288612) (lf 1679437) (lf 1679437)) (lf 3293453) (lf 109956934729752)))) (node (node (node (node (lf 1204357) (lf 7114244120) (lf 1204357) (lf 1204357)) (node (lf 58826892337187) (lf 136347495776342) (lf 58826892337187) (lf 58826892337187)) (node (lf 16040714443) (lf 8191327237512327004198) (lf 16040714443) (lf 16040714443)) (lf 3211559)) (node (node (lf 6346382602072256233604) (lf 1116978477548781596) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3557187619) (lf 96766150443016) (lf 3557187619) (lf 3557187619)) (node (lf 136354476007624) (lf 7969885260326791331908) (lf 136354476007624) (lf 136354476007624)) (lf 810733704162213916)) (node (node (lf 954862087049461892) (lf 1080962874132316212) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12819325103) (lf 1071933684510949388) (lf 12819325103) (lf 12819325103)) (lf 61029942616135) (lf 900825487650652224)) (node (node (lf 123705863938193) (lf 1116998268758081600) (lf 123705863938193) (lf 123705863938193)) (node (lf 98531217785703672605851654) (lf 111063023042586) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1859795) (lf 1117019160754192486))) (node (node (node (lf 1409392645) (lf 1080990361923141656) (lf 1409392645) (lf 1409392645)) (node (lf 26391299309580) (lf 1117018059967381604) (lf 26391299309580) (lf 26391299309580)) (node (lf 48384216547348) (lf 111062083518506) (lf 48384216547348) (lf 48384216547348)) (lf 3350935)) (node (node (lf 1433735) (lf 8265096202707324796972) (lf 1433735) (lf 1433735)) (node (lf 12819308695) (lf 8191246156226359771144) (lf 12819308695) (lf 12819308695)) (node (lf 6510338135) (lf 15972810856) (lf 6510338135) (lf 6510338135)) (lf 1116978478823964700)) (node (node (lf 48930482233353) (lf 7822320309438543102010) (lf 48930482233353) (lf 48930482233353)) (node (lf 869299194036617376) (lf 8781370836397368541204) (lf 869299194036617376) (lf 869299194036617376)) (lf 66527500755017) (lf 109960491614280)) (node (node (lf 15235063971) (lf 9150611991234194735176) (lf 15235063971) (lf 15235063971)) (node (lf 57730333745221) (lf 891813892027105312) (lf 57730333745221) (lf 57730333745221)) (lf 66528373178456) (lf 1008900880973791256))) (node (node (node (lf 73735) (lf 9150422815860589019164) (lf 73735) (lf 73735)) (node (lf 4228243499) (lf 8191020976244990836744) (lf 4228243499) (lf 4228243499)) (node (lf 4353854988144777773126) (lf 8191327243009885143088) (lf 4353854988144777773126) (lf 4353854988144777773126)) (lf 3187075)) (node (node (lf 10805715081) (lf 9150593961442522431532) (lf 10805715081) (lf 10805715081)) (node (lf 1581241) (lf 7453160222693544607756) (lf 1581241) (lf 1581241)) (lf 6510329888) (lf 864790093830291508)) (node (node (lf 88521223348365) (lf 1026922976333447226) (lf 88521223348365) (lf 88521223348365)) (node (lf 46734412161093) (lf 9932963860) (lf 46734412161093) (lf 46734412161093)) (lf 7449960551) (lf 1026937269984591883)) (node (node (lf 11611185285) (lf 981901273039814740) (lf 11611185285) (lf 11611185285)) (node (lf 58829979623499) (lf 7010528450110397169700) (lf 58829979623499) (lf 58829979623499)) (lf 3252619) (lf 102260353220632))) (node (node (node (lf 900799099506311300) (lf 9150539909450900865052) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11216124826914795126800) (lf 87970057289736) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 53332287332377) (lf 14497022040) (lf 53332287332377) (lf 53332287332377)) (lf 5771558923)) (node (node (lf 29138736029715) (lf 9150485879449511854132) (lf 29138736029715) (lf 29138736029715)) (node (lf 1581237) (lf 765688909446594572) (lf 1581237) (lf 1581237)) (lf 15504007331) (lf 1116991672963498036)) (node (node (lf 14966579351) (lf 954868679890862144) (lf 14966579351) (lf 14966579351)) (node (lf 125907571875973) (lf 107762206408726) (lf 125907571875973) (lf 125907571875973)) (lf 7584153648) (lf 1026940571136852058)) (node (node (lf 11208532105) (lf 1080980466318524500) (lf 11208532105) (lf 11208532105)) (node (lf 42336164282380) (lf 8191327236412815376420) (lf 42336164282380) (lf 42336164282380)) (lf 3260687) (lf 1080973869248479256)))) (node (node (node (node (lf 1335431) (lf 1026940568519524376) (lf 1335431) (lf 1335431)) (node (lf 90068884532267569981440010) (lf 1026940568922259546) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1728595) (lf 8781442906086034505770) (lf 1728595) (lf 1728595)) (lf 3162411)) (node (node (lf 7527046286980775231620) (lf 7822284272944942678060) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1532083) (lf 12349145096) (lf 1532083) (lf 1532083)) (node (lf 51683154083914) (lf 111063962566726) (lf 51683154083914) (lf 51683154083914)) (lf 918820095219302428)) (node (node (lf 10256524826167014998022) (lf 9150566944242804670516) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 35738356162593) (lf 720657306387431444) (lf 35738356162593) (lf 35738356162593)) (lf 4353927054535982596166) (lf 105562176667712)) (node (node (lf 1008894837821505680) (lf 8265096218100487585864) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 127007486189767) (lf 12348882970) (lf 127007486189767) (lf 127007486189767)) (lf 2023543) (lf 1117024658312331376))) (node (node (node (lf 4630814725) (lf 1117024657037197336) (lf 4630814725) (lf 4630814725)) (node (lf 11879686315) (lf 1117024657037197418) (lf 11879686315) (lf 11879686315)) (node (lf 119311307530389) (lf 1071950177185366058) (lf 119311307530389) (lf 119311307530389)) (lf 3293511)) (node (node (lf 1695919) (lf 9150539918246993887276) (lf 1695919) (lf 1695919)) (node (lf 12819161239) (lf 8781559980984648679432) (lf 12819161239) (lf 12819161239)) (lf 6376054863) (lf 900814492802809900)) (node (node (lf 85232590831888008332066826) (lf 8412616119798322495546) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 13356277955) (lf 8781415872393642328084) (lf 13356277955) (lf 13356277955)) (lf 66528037642313) (lf 1035937874786959432)) (node (node (lf 8338730055520019054755) (lf 1080973869248757832) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 119310502125765) (lf 7305766425083811184672) (lf 119310502125765) (lf 119310502125765)) (lf 136905775325369) (lf 1116987273641295896))) (node (node (node (lf 1122439) (lf 7822320292945868685340) (lf 1122439) (lf 1122439)) (node (lf 16040468655) (lf 7305586267904576503816) (lf 16040468655) (lf 16040468655)) (node (lf 53332287348821) (lf 104465953521726) (lf 53332287348821) (lf 53332287348821)) (lf 94567060045848)) (node (node (lf 1543675923) (lf 9150666019036560490540) (lf 1543675923) (lf 1543675923)) (node (lf 16711688377) (lf 909804095509053452) (lf 16711688377) (lf 16711688377)) (lf 123709958062240) (lf 98965106901044)) (node (node (lf 87971467526284) (lf 1116994970223034426) (lf 87971467526284) (lf 87971467526284)) (node (lf 55530505150469) (lf 828750302432985110) (lf 55530505150469) (lf 55530505150469)) (lf 132507192058031) (lf 1117009264881107028)) (node (node (lf 15369281669) (lf 116555346788436) (lf 15369281669) (lf 15369281669)) (node (lf 120410416455883) (lf 8781415881189735350308) (lf 120410416455883) (lf 120410416455883)) (lf 3350935) (lf 1080966172666970136))) (node (node (node (lf 614411) (lf 1080949679992782876) (lf 614411) (lf 614411)) (node (lf 12953460911) (lf 6493992579054663139336) (lf 12953460911) (lf 12953460911)) (node (lf 66526963769417) (lf 999917876880851032) (lf 66526963769417) (lf 66526963769417)) (lf 123151744958475)) (node (node (lf 29138736029701) (lf 8043735278220454035508) (lf 29138736029701) (lf 29138736029701)) (node (lf 1482909) (lf 8781442889593360089100) (lf 1482909) (lf 1482909)) (lf 57731139018789) (lf 954865384912748602)) (node (node (lf 35736342732825) (lf 981890277923536960) (lf 35736342732825) (lf 35736342732825)) (node (lf 125908377182341) (lf 8191327228716233981974) (lf 125908377182341) (lf 125908377182341)) (lf 16175186096) (lf 1117012563415990362)) (node (node (lf 12416589989) (lf 1080983764853276758) (lf 12416589989) (lf 12416589989)) (node (lf 13758972044) (lf 8781442903887011250214) (lf 13758972044) (lf 13758972044)) (lf 3227927) (lf 1117004865827602456))))) (node (node (node (node (node (lf 286725) (lf 1035944469373550616) (lf 286725) (lf 286725)) (node (lf 101166882275492) (lf 1080987063388209238) (lf 101166882275492) (lf 101166882275492)) (node (lf 6375989323) (lf 104464745218086) (lf 6375989323) (lf 6375989323)) (lf 3277083)) (node (node (lf 42334217805837) (lf 8412724189696705167388) (lf 42334217805837) (lf 42334217805837)) (node (lf 132504104607917) (lf 747672311913824264) (lf 132504104607917) (lf 132504104607917)) (node (lf 136904298930389) (lf 130854232637544) (lf 136904298930389) (lf 136904298930389)) (lf 126453166161944)) (node (node (lf 117110136283283) (lf 8855392017465150701620) (lf 117110136283283) (lf 117110136283283)) (node (lf 4362592315) (lf 101164465848332) (lf 4362592315) (lf 4362592315)) (lf 125909316706469) (lf 1035930178205564986)) (node (node (lf 87045020344130017658339344) (lf 9150566950839874437184) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 8412670172895966150788) (lf 909815090625380378) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 811091) (lf 1117015862219309152))) (node (node (node (lf 1335443) (lf 1035951066443415576) (lf 1335443) (lf 1335443)) (node (lf 837765199679471754) (lf 1026943867457142880) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14295916739) (lf 1071957877793341482) (lf 14295916739) (lf 14295916739)) (lf 3178801)) (node (node (lf 1302673) (lf 918828887755554860) (lf 1302673) (lf 1302673)) (node (lf 3557179412) (lf 7305766411889671651336) (lf 3557179412) (lf 3557179412)) (node (lf 14899962058) (lf 8191327255104513048646) (lf 14899962058) (lf 14899962058)) (lf 1008892087766876188)) (node (node (lf 48929945346069) (lf 8486529193584326639668) (lf 48929945346069) (lf 48929945346069)) (node (lf 12953575601) (lf 6051252713483388846100) (lf 12953575601) (lf 12953575601)) (lf 1108016365720617126) (lf 1080969473014235200)) (node (node (lf 2617548835) (lf 1035937872303800392) (lf 2617548835) (lf 2617548835)) (node (lf 1035941177349128326) (lf 7010501426313609642016) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 974935) (lf 1035913683047514136))) (node (node (node (lf 10000375941) (lf 8043591149838238384156) (lf 10000375941) (lf 10000375941)) (node (lf 11611185293) (lf 7453115184498247565320) (lf 11611185293) (lf 11611185293)) (node (lf 972894631594852500) (lf 7969849220534656024624) (lf 972894631594852500) (lf 972894631594852500)) (lf 3293515)) (node (node (lf 3288473613) (lf 1080958476085805100) (lf 3288473613) (lf 3288473613)) (node (lf 1107989974287270054) (lf 1071931485487693832) (lf 1107989974287270054) (lf 1107989974287270054)) (lf 1008928926708908190) (lf 94567328825388)) (node (node (lf 18143888236557) (lf 8043735281518988918842) (lf 18143888236557) (lf 18143888236557)) (node (lf 14161600707) (lf 12349243412) (lf 14161600707) (lf 14161600707)) (lf 60480320978986) (lf 1008918476045942860)) (node (node (lf 55528894275589) (lf 1117004865827684428) (lf 55528894275589) (lf 55528894275589)) (node (lf 110514207752328) (lf 108862389141536) (lf 110514207752328) (lf 110514207752328)) (lf 7449862207) (lf 1008905279020367896))) (node (node (node (lf 9739988966106397196292) (lf 954848888681562140) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 16040583343) (lf 675614717875765256) (lf 16040583343) (lf 16040583343)) (node (lf 66526963769431) (lf 999907981276201030) (lf 66526963769431) (lf 66526963769431)) (lf 105562444922904)) (node (node (lf 10134659219) (lf 9150449850652492824628) (lf 10134659219) (lf 10134659219)) (node (lf 34088820293658) (lf 7453205258689818394636) (lf 34088820293658) (lf 34088820293658)) (lf 6913040483) (lf 1035926879670681652)) (node (node (lf 6375596059) (lf 9150620990736868098106) (lf 6375596059) (lf 6375596059)) (node (lf 125907840311491) (lf 8781442895090918227990) (lf 125907840311491) (lf 125907840311491)) (lf 1080995317645164718) (lf 125353654517846)) (node (node (lf 1324114368627269638) (lf 8412724220483030745172) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 981897982156300426) (lf 999900283352629284) (lf 981897982156300426) (lf 981897982156300426)) (lf 3326217) (lf 1026926274868150296)))) (node (node (node (node (lf 77978150488493595035746308) (lf 123151745466392) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 101166882259080) (lf 1117018059967332438) (lf 101166882259080) (lf 101166882259080)) (node (lf 7449862223) (lf 108862791794726) (lf 7449862223) (lf 7449862223)) (lf 3277089)) (node (node (lf 112710479093893) (lf 9150611967044938924060) (lf 112710479093893) (lf 112710479093893)) (node (lf 8855301943827497320592) (lf 7305676339897124077576) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 123159866671304) (lf 8191327250706466537534) (lf 123159866671304) (lf 123159866671304)) (lf 136347495104523)) (node (node (lf 810733704834072708) (lf 1026919677798563892) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12953575611) (lf 111060070252556) (lf 12953575611) (lf 12953575611)) (lf 125909249589412) (lf 1116994971229945914)) (node (node (lf 123705863954589) (lf 1026926275271098432) (lf 123705863954589) (lf 123705863954589)) (node (lf 56630687899719) (lf 1071950177184858138) (lf 56630687899719) (lf 56630687899719)) (lf 2023651) (lf 126453166194790))) (node (node (node (lf 872488965) (lf 1080989262411497496) (lf 872488965) (lf 872488965)) (node (lf 24741897609229) (lf 9150666047623862812768) (lf 24741897609229) (lf 24741897609229)) (node (lf 1744981) (lf 7453376411968333201450) (lf 1744981) (lf 1744981)) (lf 3244351)) (node (node (lf 1433739) (lf 8855355984270085161004) (lf 1433739) (lf 1433739)) (node (lf 828761849185206420) (lf 882780300735184904) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 53332690034775) (lf 122060286967896) (lf 53332690034775) (lf 53332690034775)) (lf 85771235967004)) (node (node (lf 18143619751945) (lf 1116991671688314932) (lf 18143619751945) (lf 18143619751945)) (node (lf 12953526433) (lf 7453205263087864905748) (lf 12953526433) (lf 12953526433)) (lf 57731273498697) (lf 954873081225707592)) (node (node (lf 11208532131) (lf 9150593976835685220424) (lf 11208532131) (lf 11208532131)) (node (lf 57730333745223) (lf 7305676353091263610912) (lf 57730333745223) (lf 57730333745223)) (lf 2023655) (lf 918828887084204056))) (node (node (node (lf 13221666949) (lf 8855247889082935050268) (lf 13221666949) (lf 13221666949)) (node (lf 4228259887) (lf 7453151213295266594824) (lf 4228259887) (lf 4228259887)) (node (lf 48934106488855) (lf 111062486171696) (lf 48934106488855) (lf 48934106488855)) (lf 3285391)) (node (node (lf 9731940489) (lf 9150566939844758159404) (lf 9731940489) (lf 9731940489)) (node (lf 1107989973884518550) (lf 7453151215494289850380) (lf 1107989973884518550) (lf 1107989973884518550)) (lf 1843297) (lf 1080958477897957420)) (node (node (lf 17594132414476) (lf 9150539925943575281722) (lf 17594132414476) (lf 17594132414476)) (node (lf 8338874188302428700867) (lf 108861583835156) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 62129856929895) (lf 1117004867103031372)) (node (node (lf 12148056227) (lf 9150621000632472748108) (lf 12148056227) (lf 12148056227)) (node (lf 1663051) (lf 8191327234213792120864) (lf 1663051) (lf 1663051)) (lf 7382745150) (lf 1080962874132037656))) (node (node (node (lf 9731907717) (lf 8486457122796149047324) (lf 9731907717) (lf 9731907717)) (node (lf 62126769446957) (lf 6051252706886319079432) (lf 62126769446957) (lf 62126769446957)) (node (lf 66526426882073) (lf 972888582535184458) (lf 66526426882073) (lf 66526426882073)) (lf 116557292929048)) (node (node (lf 14161207443) (lf 8412616116499787612212) (lf 14161207443) (lf 14161207443)) (node (lf 1532085) (lf 828755799320117260) (lf 1532085) (lf 1532085)) (lf 15369789635) (lf 1080962875944468532)) (node (node (lf 12819112095) (lf 8265042170506912530496) (lf 12819112095) (lf 12819112095)) (node (lf 112713432342661) (lf 999900282413105174) (lf 112713432342661) (lf 112713432342661)) (lf 7584202856) (lf 136348502523990)) (node (node (lf 15503515811) (lf 9150611997831264501844) (lf 15503515811) (lf 15503515811)) (node (lf 42336231399437) (lf 108862657576996) (lf 42336231399437) (lf 42336231399437)) (lf 3162383) (lf 1008916274136809496)))) (node (node (node (node (lf 1335429) (lf 131948912230424) (lf 1335429) (lf 1335429)) (node (lf 58827831877675) (lf 1117024657037197398) (lf 58827831877675) (lf 58827831877675)) (node (lf 14966972615) (lf 828759099868315690) (lf 14966972615) (lf 14966972615)) (lf 3227943)) (node (node (lf 7526974222789667537028) (lf 9150666010240467468316) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3557187603) (lf 8781442887394336833544) (lf 3557187603) (lf 3557187603)) (node (lf 1117015867454554312) (lf 122058944790596) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 837755301926486044)) (node (node (lf 7822230220957683957892) (lf 1116991671688151092) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12819325087) (lf 828744804740546580) (lf 12819325087) (lf 12819325087)) (lf 61029942616103) (lf 900825487919087680)) (node (node (lf 123708011454621) (lf 9150666030031676768320) (lf 123708011454621) (lf 123708011454621)) (node (lf 98531217821735768159698950) (lf 1507354) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1859763) (lf 131950724382826))) (node (node (node (lf 2483134469) (lf 1117019159478976536) (lf 2483134469) (lf 2483134469)) (node (lf 24741830492172) (lf 9150666049822886068324) (lf 24741830492172) (lf 24741830492172)) (node (lf 46734747664404) (lf 7969903260431649685546) (lf 46734747664404) (lf 46734747664404)) (lf 3162439)) (node (node (lf 1695879) (lf 8412670155297269645356) (lf 1695879) (lf 1695879)) (node (lf 16577454265) (lf 8781541966586139164680) (lf 16577454265) (lf 16577454265)) (node (lf 6510338127) (lf 999917871512141912) (lf 6510338127) (lf 6510338127)) (lf 810742500255236140)) (node (node (lf 396334361072549908) (lf 900822185827434554) (lf 396334361072549908) (lf 396334361072549908)) (node (lf 4765294659) (lf 90169885884436) (lf 4765294659) (lf 4765294659)) (lf 66528037642341) (lf 981894679258415176)) (node (node (lf 11476983971) (lf 1035937872572366920) (lf 11476983971) (lf 11476983971)) (node (lf 57729259970569) (lf 972878685319921696) (lf 57729259970569) (lf 57729259970569)) (lf 8121139304) (lf 1026915279751708696))) (node (node (node (lf 188423) (lf 864776896133988380) (lf 188423) (lf 188423)) (node (lf 4228243495) (lf 675614712641273864) (lf 4228243495) (lf 4228243495)) (node (lf 4353854988144777773078) (lf 1071953475720249392) (lf 4353854988144777773078) (lf 4353854988144777773078)) (lf 3219847)) (node (node (lf 11879456905) (lf 9150611975841031946284) (lf 11879456905) (lf 11879456905)) (node (lf 16711688377) (lf 720652908340920332) (lf 16711688377) (lf 16711688377)) (lf 6510280736) (lf 900818890849321012)) (node (node (lf 10805813397) (lf 1035930175722405946) (lf 10805813397) (lf 10805813397)) (node (lf 55530505183301) (lf 8191327227616722354196) (lf 55530505183301) (lf 55530505183301)) (lf 7449960527) (lf 1026937272601968724)) (node (node (lf 15369347237) (lf 1008922871206690900) (lf 15369347237) (lf 15369347237)) (node (lf 99739700883462732043010058) (lf 7305676355290286866468) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 3260675) (lf 1008908577555300376))) (node (node (node (lf 106507) (lf 1008892084881113116) (lf 106507) (lf 106507)) (node (lf 11216124835161333678096) (lf 7969714090555602108424) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 66526426865737) (lf 14899675230) (lf 66526426865737) (lf 66526426865737)) (lf 9328836632)) (node (node (lf 29139004465171) (lf 8855355988668131672116) (lf 29139004465171) (lf 29139004465171)) (node (lf 1581229) (lf 8781415867995595816972) (lf 1581229) (lf 1581229)) (lf 1035953273856082082) (lf 864793392365174842)) (node (node (lf 14966841503) (lf 8265096213702441074752) (lf 14966841503) (lf 14966841503)) (node (lf 125908377247941) (lf 108861718052886) (lf 125908377247941) (lf 125908377247941)) (lf 1974510) (lf 1035947770391609434)) (node (node (lf 12416589991) (lf 1117009263874359380) (lf 12416589991) (lf 12416589991)) (node (lf 5167939596) (lf 1071946878650482724) (lf 5167939596) (lf 5167939596)) (lf 3326223) (lf 1117002666804314136)))) (node (node (node (node (lf 1597575) (lf 1035947767908483096) (lf 1597575) (lf 1597575)) (node (lf 6862972516324592599178) (lf 9150612001129799385178) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5839167571) (lf 909828291207708714) (lf 5839167571) (lf 5839167571)) (lf 3195179)) (node (node (lf 385041) (lf 9150449846254446313516) (lf 385041) (lf 385041)) (node (lf 1466531) (lf 972878683709308936) (lf 1466531) (lf 1466531)) (node (lf 51683154083866) (lf 8781560015069509140550) (lf 51683154083866) (lf 51683154083866)) (lf 954848891969896476)) (node (node (lf 10671546515) (lf 8412724202890844700724) (lf 10671546515) (lf 10671546515)) (node (lf 4362584112) (lf 765693303332225044) (lf 4362584112) (lf 4362584112)) (lf 1108016365720846534) (lf 981890281211904064)) (node (node (lf 1008911880453079196) (lf 954873079279550536) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 927851487757353094) (lf 13288128538) (lf 927851487757353094) (lf 927851487757353094)) (lf 991351) (lf 900805692213133336))) (node (node (node (lf 9463472261) (lf 774704904928591900) (lf 9463472261) (lf 9463472261)) (node (lf 11611234445) (lf 5534653800828964536328) (lf 11611234445) (lf 11611234445)) (node (lf 117112149942421) (lf 972878686393663536) (lf 117112149942421) (lf 117112149942421)) (lf 3342663)) (node (node (lf 7600842271574581133446) (lf 1008900880974135340) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16577454247) (lf 118756383326216) (lf 16577454247) (lf 16577454247)) (lf 6376054815) (lf 918828891043889196)) (node (node (lf 85232590957989897477251082) (lf 8855337977568157040698) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 13624713411) (lf 828759098391920660) (lf 13624713411) (lf 13624713411)) (lf 13282160193960349040712) (lf 109960491778120)) (node (node (lf 1351717) (lf 1117002666804592712) (lf 1351717) (lf 1351717)) (node (lf 110514274869385) (lf 7453340377673756033056) (lf 110514274869385) (lf 110514274869385)) (lf 16712122584) (lf 900818886352863256))) (node (node (node (lf 1237127) (lf 8265042150715703230492) (lf 1237127) (lf 1237127)) (node (lf 11745452199) (lf 7453160220494521352200) (lf 11745452199) (lf 11745452199)) (node (lf 48934106603593) (lf 13154844740) (lf 48934106603593) (lf 48934106603593)) (lf 94567328481304)) (node (node (lf 1812111379) (lf 9150422829054728552500) (lf 1812111379) (lf 1812111379)) (node (lf 1531963) (lf 6272613637970259607564) (lf 1531963) (lf 1531963)) (lf 15101313184) (lf 981883684142137396)) (node (node (lf 2214846491) (lf 8486484160886587736122) (lf 2214846491) (lf 2214846491)) (node (lf 112713432342723) (lf 7453205264187376533526) (lf 112713432342723) (lf 112713432342723)) (lf 131957436235982) (lf 1117009265149542484)) (node (node (lf 125905692565637) (lf 1080980466318360660) (lf 125905692565637) (lf 125905692565637)) (node (lf 120410282221763) (lf 792723701350400036) (lf 120410282221763) (lf 120410282221763)) (lf 3178761) (lf 1116994970222805016))) (node (node (node (lf 1155211) (lf 1116978477548617756) (lf 1155211) (lf 1155211)) (node (lf 16174686383) (lf 6272640657369000624136) (lf 16174686383) (lf 16174686383)) (node (lf 53332287234073) (lf 118759604682840) (lf 53332287234073) (lf 53332287234073)) (lf 123154631229464)) (node (node (lf 46732801155093) (lf 8265096207105371308084) (lf 46732801155093) (lf 46732801155093)) (node (lf 1417373) (lf 909828289194442764) (lf 1417373) (lf 1417373)) (lf 57181383442500) (lf 102263910219834)) (node (node (lf 53328528777241) (lf 1008911876090413120) (lf 53328528777241) (lf 53328528777241)) (node (lf 8412670172896167502018) (lf 1071939182069088278) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1974448) (lf 1117012563684425818)) (node (node (lf 11879620745) (lf 1117012562409111638) (lf 11879620745) (lf 11879620745)) (node (lf 112713499443340) (lf 12349390886) (lf 112713499443340) (lf 112713499443340)) (lf 3277079) (lf 116554004594712))))) (node (node (node (node (node (lf 548869) (lf 1080980466318344216) (lf 548869) (lf 548869)) (node (lf 96768164659336) (lf 1117015860944044118) (lf 96768164659336) (lf 96768164659336)) (node (lf 7449731147) (lf 7969849215037097885734) (lf 7449731147) (lf 7449731147)) (lf 3293467)) (node (node (lf 80999653353768227677749252) (lf 1008892085552283676) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12953460881) (lf 8781397851398063046664) (lf 12953460881) (lf 12953460881)) (node (lf 136903762026697) (lf 108864402407486) (lf 136903762026697) (lf 136903762026697)) (lf 9329000472)) (node (node (lf 117108525670533) (lf 9150539922645040398388) (lf 117108525670533) (lf 117108525670533)) (node (lf 4362592303) (lf 1071957875780075532) (lf 4362592303) (lf 4362592303)) (lf 15369781444) (lf 102263910383674)) (node (node (lf 87046200935750735069642768) (lf 8412724209487914467392) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 8412670172896167501956) (lf 1071944679626637338) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 811059) (lf 125353654567012))) (node (node (node (lf 1597587) (lf 1080987063388209176) (lf 1597587) (lf 1597587)) (node (lf 1417261) (lf 9150612004428334268512) (lf 1417261) (lf 1417261)) (node (lf 14295916691) (lf 7453340383171314171946) (lf 14295916691) (lf 14295916691)) (lf 3211569)) (node (node (lf 1433745) (lf 8043699245025388494892) (lf 1433745) (lf 1433745)) (node (lf 3557064724) (lf 7453340364479616499720) (lf 3557064724) (lf 3557064724)) (node (lf 14698561738) (lf 118760812511306) (lf 14698561738) (lf 14698561738)) (lf 1026906486276390940)) (node (node (lf 18143619768329) (lf 9150611980239078457396) (lf 18143619768329) (lf 18143619768329)) (node (lf 12953575585) (lf 6272613642368306118676) (lf 12953575585) (lf 12953575585)) (lf 9076870067985174806694) (lf 1116998269764829248)) (node (node (lf 2885984291) (lf 1080973869248593992) (lf 2885984291) (lf 2885984291)) (node (lf 1646665) (lf 7453223284083444187168) (lf 1646665) (lf 1646665)) (lf 7986798679) (lf 85769020735512))) (node (node (node (lf 11074117765) (lf 8412526031313100505116) (lf 11074117765) (lf 11074117765)) (node (lf 792728653582860428) (lf 76974940848136) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 117112082825364) (lf 107763951239216) (lf 117112082825364) (lf 117112082825364)) (lf 3318163)) (node (node (lf 2214731785) (lf 1116987273641639980) (lf 2214731785) (lf 2214731785)) (node (lf 1107989974287270038) (lf 666609712409772044) (lf 1107989974287270038) (lf 1107989974287270038)) (lf 123160269373598) (lf 981879286095626284)) (node (node (lf 15944730714125) (lf 8265096210403906191418) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235342531) (lf 972878684514615316) (lf 15235342531) (lf 15235342531)) (lf 60480320782378) (lf 1035940073810214988)) (node (node (lf 10773132750418740527108) (lf 9150566957436944203852) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 972888033719779464) (lf 8191246169420499304480) (lf 972888033719779464) (lf 972888033719779464)) (lf 7919747166) (lf 1026919677798285336))) (node (node (node (lf 79791760533807327459983364) (lf 8043735265026314502172) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1450033) (lf 738665108095582216) (lf 1450033) (lf 1450033)) (node (lf 53332287348761) (lf 108864000032838) (lf 53332287348761) (lf 53332287348761)) (lf 109960223064088)) (node (node (lf 12013707411) (lf 7822320306140008218676) (lf 12013707411) (lf 12013707411)) (node (lf 32438948806682) (lf 8191075021639542636556) (lf 32438948806682) (lf 32438948806682)) (lf 7181475939) (lf 98965375500340)) (node (node (lf 4228112407) (lf 1116994970223198266) (lf 4228112407) (lf 4228112407)) (node (lf 125908377182403) (lf 891813891356016662) (lf 125908377182403) (lf 125908377182403)) (lf 131407076245678) (lf 126452897726550)) (node (node (lf 1368227) (lf 1008922871877861460) (lf 1368227) (lf 1368227)) (node (lf 981896882577490058) (lf 101166076461092) (lf 981896882577490058) (lf 981896882577490058)) (lf 3178765) (lf 1116998268757737496)))) (node (node (node (node (lf 1106053) (lf 125351037157400) (lf 1106053) (lf 1106053)) (node (lf 1400875) (lf 1080990361923141718) (lf 1400875) (lf 1400875)) (node (lf 13893198023) (lf 111061815083046) (lf 13893198023) (lf 13893198023)) (lf 3227941)) (node (node (lf 112711552835717) (lf 1035913683316555804) (lf 112711552835717) (lf 112711552835717)) (node (lf 1466419) (lf 7453250292487068925960) (lf 1466419) (lf 1466419)) (node (lf 136354476007636) (lf 1071961172301643838) (lf 136354476007636) (lf 136354476007636)) (lf 136348770959384)) (node (node (lf 954848892909928580) (lf 1035926877187522612) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12953575599) (lf 7969903243938975268876) (lf 12953575599) (lf 12953575599)) (lf 15369535652) (lf 1116994970222805003)) (node (node (lf 123708011454623) (lf 9150611986836148224064) (lf 123708011454623) (lf 123708011454623)) (node (lf 56630687883331) (lf 909823886718533658) (lf 56630687883331) (lf 56630687883331)) (lf 2023635) (lf 1080990363735162982))) (node (node (node (lf 1409359877) (lf 1117018059967332376) (lf 1409359877) (lf 1409359877)) (node (lf 26941055082509) (lf 8855473108646722584676) (lf 26941055082509) (lf 26941055082509)) (node (lf 48933972254741) (lf 108863060230186) (lf 48933972254741) (lf 48933972254741)) (lf 3277119)) (node (node (lf 1695883) (lf 9150503889449974857772) (lf 1695883) (lf 1695883)) (node (lf 12819308723) (lf 7453376393276635529224) (lf 12819308723) (lf 12819308723)) (node (lf 53332690034767) (lf 14496366680) (lf 53332690034767) (lf 53332690034767)) (lf 1080949681804935196)) (node (node (lf 48930482233365) (lf 9150666023434607001652) (lf 48930482233365) (lf 48930482233365)) (node (lf 12953460897) (lf 7969714097152671875092) (lf 12953460897) (lf 12953460897)) (lf 66528037642343) (lf 954873081494143048)) (node (node (lf 11476967587) (lf 8486529204579442917448) (lf 11476967587) (lf 11476967587)) (node (lf 48933166964745) (lf 7453250305681208459296) (lf 48933166964745) (lf 48933166964745)) (lf 2039929) (lf 954857684640038936))) (node (node (node (lf 13221798021) (lf 9150395794262824747036) (lf 13221798021) (lf 13221798021)) (node (lf 7449485359) (lf 81372987424776) (lf 7449485359) (lf 7449485359)) (node (lf 52232641372183) (lf 8781560002974881234992) (lf 52232641372183) (lf 52232641372183)) (lf 3309935)) (node (node (lf 10805715085) (lf 1008900881645305900) (lf 10805715085) (lf 10805715085)) (node (lf 1515701) (lf 81373255860236) (lf 1515701) (lf 1515701)) (lf 6510329944) (lf 1116987274916986924)) (node (node (lf 15944663597068) (lf 981886979388653626) (lf 15944663597068) (lf 15944663597068)) (node (lf 1613893) (lf 8191246162823429537812) (lf 1613893) (lf 1613893)) (lf 7584211051) (lf 116557561380948)) (node (node (lf 15369281699) (lf 1117004865827848268) (lf 15369281699) (lf 15369281699)) (node (lf 50033081294923) (lf 8781650066171335786528) (lf 50033081294923) (lf 50033081294923)) (lf 3187075) (lf 1116991671687872536))) (node (node (node (lf 13490004101) (lf 954848890023739420) (lf 13490004101) (lf 13490004101)) (node (lf 62126769446929) (lf 828750301493461000) (lf 62126769446929) (lf 62126769446929)) (node (lf 53332287332425) (lf 111063023288394) (lf 53332287332425) (lf 53332287332425)) (lf 116557561364504)) (node (node (lf 945853788350218387) (lf 8486403092794760036404) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 1532077) (lf 7305676342096147333132) (lf 1532077) (lf 1532077)) (lf 15369789603) (lf 1116991672695062580)) (node (node (lf 14966595743) (lf 9150485886046581620800) (lf 14966595743) (lf 14966595743)) (node (lf 125908377215173) (lf 101165136936982) (lf 125908377215173) (lf 125908377215173)) (lf 62129789796400) (lf 136348770959446)) (node (node (lf 11879637157) (lf 8855473099850629562452) (lf 11879637157) (lf 11879637157)) (node (lf 5167988804) (lf 111061680865316) (lf 5167988804) (lf 5167988804)) (lf 3211535) (lf 1026930672914726936)))) (node (node (node (node (lf 1597573) (lf 136347495612440) (lf 1597573) (lf 1597573)) (node (lf 90067113590792198824411146) (lf 8486511200076538052698) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040714439) (lf 7453277332776530870314) (lf 16040714439) (lf 16040714439)) (lf 3260711)) (node (node (lf 7527046280383705464964) (lf 9150395803058917769260) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11289668610479358230546) (lf 891813890416492552) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 1794139) (lf 13154189380) (lf 1794139) (lf 1794139)) (lf 864776899690758172)) (node (node (lf 954862087519248516) (lf 8412697181293080428596) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 864796144299262110) (lf 7969669061156398088212) (lf 864796144299262110) (lf 864796144299262110)) (lf 57731273252903) (lf 918839886428602432)) (node (node (lf 123708011454609) (lf 9150503904843137646664) (lf 123708011454609) (lf 123708011454609)) (node (lf 113812943986883) (lf 118759604551706) (lf 113812943986883) (lf 113812943986883)) (lf 1728691) (lf 136348770959466))) (node (node (node (lf 4630618117) (lf 131948912394264) (lf 4630618117) (lf 4630618117)) (node (lf 26391299260428) (lf 1117019159479009382) (lf 26391299260428) (lf 26391299260428)) (node (lf 48384216432660) (lf 909820590197129258) (lf 48384216432660) (lf 48384216432660)) (lf 3211591)) (node (node (lf 1433759) (lf 954857686116761644) (lf 1433759) (lf 1433759)) (node (lf 16577405079) (lf 111059801817096) (lf 16577405079) (lf 16577405079)) (node (lf 6376087639) (lf 8781650096957661364312) (lf 6376087639) (lf 6376087639)) (lf 837764098019508268)) (node (node (lf 50031738724379) (lf 8043681238323460374586) (lf 50031738724379) (lf 50031738724379)) (node (lf 5033730115) (lf 828755799856988180) (lf 5033730115) (lf 5033730115)) (lf 62129454227529) (lf 1026930675532202056)) (node (node (lf 12013887651) (lf 8855473093253559795784) (lf 12013887651) (lf 12013887651)) (node (lf 57730333745161) (lf 999900283084193824) (lf 57730333745161) (lf 57730333745161)) (lf 8121139288) (lf 1035922479140667416))) (node (node (node (lf 319495) (lf 8412580074508629049372) (lf 319495) (lf 319495)) (node (lf 11879702699) (lf 828744803935240200) (lf 11879702699) (lf 11879702699)) (node (lf 4353854987594686316566) (lf 909831590682116158) (lf 4353854987594686316566) (lf 4353854987594686316566)) (lf 131950724382727)) (node (node (lf 11879587985) (lf 9150620983040286703660) (lf 11879587985) (lf 11879587985)) (node (lf 2039993) (lf 765688905285713932) (lf 2039993) (lf 2039993)) (lf 123710025179297) (lf 918833289358835764)) (node (node (lf 10805813389) (lf 102261695627322) (lf 10805813389) (lf 10805813389)) (node (lf 55531042054213) (lf 972858890352525332) (lf 55531042054213) (lf 55531042054213)) (lf 110620845065368920025317422) (lf 1035944471588290644)) (node (node (lf 12148056197) (lf 1026937269984608340) (lf 12148056197) (lf 12148056197)) (node (lf 99740291179273090748661770) (lf 7453250307880231714852) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 3293443) (lf 1026922976333217816))) (node (node (node (lf 221195) (lf 1026906483659030556) (lf 221195) (lf 221195)) (node (lf 11879702701) (lf 8191075019440519381000) (lf 11879702701) (lf 11879702701)) (node (lf 48933972287513) (lf 1507432) (lf 48933972287513) (lf 48933972287513)) (lf 119856096296984)) (node (node (lf 29139004497941) (lf 9150503893848021368884) (lf 29139004497941) (lf 29139004497941)) (node (lf 1581213) (lf 96766418878476) (lf 1581213) (lf 1581213)) (lf 1876069) (lf 900822189115768890)) (node (node (lf 1318945) (lf 8412670166292385923136) (lf 1318945) (lf 1318945)) (node (lf 117111747289221) (lf 111060741341206) (lf 117111747289221) (lf 117111747289221)) (lf 16175186096) (lf 119856096428122)) (node (node (lf 11879637129) (lf 9150666041026793046100) (lf 11879637129) (lf 11879637129)) (node (lf 13758972100) (lf 7453250308979743342630) (lf 13758972100) (lf 13758972100)) (lf 3195157) (lf 1008918473160097816)))) (node (node (node (node (lf 1204363) (lf 1080983764853276696) (lf 1204363) (lf 1204363)) (node (lf 783720904639398026) (lf 9150621008329054142554) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6107603027) (lf 972878685991010346) (lf 6107603027) (lf 6107603027)) (lf 3244331)) (node (node (lf 81605370723245044590002182) (lf 7527172396562072010796) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1466515) (lf 999900281473581064) (lf 1466515) (lf 1466515)) (node (lf 50033282596890) (lf 118760544075846) (lf 50033282596890) (lf 50033282596890)) (lf 954848892238331932)) (node (node (lf 86871553228934) (lf 8486511179185817124916) (lf 86871553228934) (lf 86871553228934)) (node (lf 4362584096) (lf 101165002080276) (lf 4362584096) (lf 4362584096)) (lf 1108016365720846502) (lf 1026926277485690944)) (node (node (lf 8265006124671624773776) (lf 9150539933640156676168) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 8486430125394151096454) (lf 13556596762) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 8121147495) (lf 85767678558232))) (node (node (node (lf 10000343173) (lf 8855211860285916020764) (lf 10000343173) (lf 10000343173)) (node (lf 11879686309) (lf 6051162634893771505672) (lf 11879686309) (lf 11879686309)) (node (lf 119311307415701) (lf 101166881767472) (lf 119311307415701) (lf 119311307415701)) (lf 3195211)) (node (node (lf 1187857) (lf 1026915279752052780) (lf 1187857) (lf 1187857)) (node (lf 16577454231) (lf 122054918258696) (lf 16577454231) (lf 16577454231)) (lf 123710025195727) (lf 918828891312324652)) (node (node (lf 85232590957989897410068490) (lf 9150485882748046737466) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 14161584323) (lf 7453277320681902964756) (lf 14161584323) (lf 14161584323)) (lf 13282196226605860028488) (lf 1117002667811340360)) (node (node (lf 29140078338083) (lf 9150666034429723279432) (lf 29140078338083) (lf 29140078338083)) (node (lf 119310502125705) (lf 7969849211738563002400) (lf 119310502125705) (lf 119310502125705)) (lf 16712122552) (lf 954862082686615576))) (node (node (node (lf 1368199) (lf 8412616103305648078876) (lf 1368199) (lf 1368199)) (node (lf 12819226795) (lf 82472499068936) (lf 12819226795) (lf 12819226795)) (node (lf 66526426882133) (lf 999906881764573252) (lf 66526426882133) (lf 66526426882133)) (lf 98965375057944)) (node (node (lf 3422724115) (lf 7822284277342989189172) (lf 3422724115) (lf 3422724115)) (node (lf 34638576115755) (lf 6493974566855176880140) (lf 34638576115755) (lf 34638576115755)) (lf 123709958062240) (lf 1008905281637974068)) (node (node (lf 2214846487) (lf 9150566947541339553850) (lf 2214846487) (lf 2214846487)) (node (lf 117111478853827) (lf 7969714098252183502870) (lf 117111478853827) (lf 117111478853827)) (lf 131957436235950) (lf 119855827861590)) (node (node (lf 8412526040113556504708) (lf 1117009263874195540) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 120410416439491) (lf 8781442902787499622436) (lf 120410416439491) (lf 120410416439491)) (lf 3211529) (lf 954868679756480536))) (node (node (node (lf 1400971) (lf 8412697168098940895260) (lf 1400971) (lf 1400971)) (node (lf 12953460909) (lf 7231871349203642138632) (lf 12953460909) (lf 12953460909)) (node (lf 66526963769369) (lf 1071975470918910040) (lf 66526963769369) (lf 66526963769369)) (lf 125353386082328)) (node (node (lf 46732801187861) (lf 8412670159695316156468) (lf 46732801187861) (lf 46732801187861)) (node (lf 864793395117523100) (lf 12349177868) (lf 864793395117523100) (lf 864793395117523100)) (lf 57181383442468) (lf 981886982677020730)) (node (node (lf 35736342732817) (lf 1026926274868330560) (lf 35736342732817) (lf 35736342732817)) (node (lf 7822338331541218279556) (lf 765699900402040858) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 974947) (lf 1035951068926492768)) (node (node (lf 12416491657) (lf 1026943867054456918) (lf 12416491657) (lf 12416491657)) (node (lf 13758922892) (lf 972878685722574886) (lf 13758922892) (lf 13758922892)) (lf 3293463) (lf 981901273039798296))))) (node (node (node (node (node (lf 286739) (lf 1117009263874179096) (lf 286739) (lf 286739)) (node (lf 101166211170440) (lf 1035953265466703958) (lf 101166211170440) (lf 101166211170440)) (node (lf 6375989319) (lf 107763280150566) (lf 6375989319) (lf 6375989319)) (lf 3211553)) (node (node (lf 81000834017453136398098442) (lf 9150593952646429409308) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 16174817457) (lf 6494019600652427411464) (lf 16174817457) (lf 16174817457)) (node (lf 136904298930377) (lf 111063425695806) (lf 136904298930377) (lf 136904298930377)) (lf 131950724382744)) (node (node (lf 117110136348821) (lf 981883680853770292) (lf 117110136348821) (lf 117110136348821)) (node (lf 4362592287) (lf 7453340366678639755276) (lf 4362592287) (lf 4362592287)) (lf 15369781412) (lf 1080966174479351866)) (node (node (lf 87046201075363972919787536) (lf 9150593972437638709312) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1630279) (lf 909817289648668698) (lf 1630279) (lf 1630279)) (lf 679987) (lf 1117018059967332359))) (node (node (node (lf 1597603) (lf 1117015860944044056) (lf 1597603) (lf 1597603)) (node (lf 26941055131685) (lf 9150621011627589025888) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698569923) (lf 8781505956480817807402) (lf 14698569923) (lf 14698569923)) (lf 3309873)) (node (node (lf 1695889) (lf 8412634126500250615852) (lf 1695889) (lf 1695889)) (node (lf 101716973625493) (lf 7969849198544423469064) (lf 101716973625493) (lf 101716973625493)) (node (lf 122060489244874) (lf 122059347443786) (lf 122060489244874) (lf 122060489244874)) (lf 1035913685262712860)) (node (node (lf 48930482233367) (lf 8855473082258443518004) (lf 48930482233367) (lf 48930482233367)) (node (lf 106115691389089) (lf 6493974571253223391252) (lf 106115691389089) (lf 106115691389089)) (lf 62129454243941) (lf 1116998268757737483)) (node (node (lf 2886000675) (lf 1117002666804428872) (lf 2886000675) (lf 2886000675)) (node (lf 57729259987013) (lf 8191102054232423186464) (lf 57729259987013) (lf 57729259987013)) (lf 16712130791) (lf 1080949679992307736))) (node (node (node (lf 13221601413) (lf 8486313007608072929308) (lf 13221601413) (lf 13221601413)) (node (lf 3288719403) (lf 5534689829625983565832) (lf 3288719403) (lf 3288719403)) (node (lf 118761551593620) (lf 108863462883376) (lf 118761551593620) (lf 118761551593620)) (lf 3228009)) (node (node (lf 3288473609) (lf 981879283881033772) (lf 3288473609) (lf 3288473609)) (node (lf 1107986675349635222) (lf 6272559594774731063308) (lf 1107986675349635222) (lf 1107986675349635222)) (lf 123160269275294) (lf 1026915282369413164)) (node (node (lf 18143888187405) (lf 8412670162993851039802) (lf 18143888187405) (lf 18143888187405)) (node (lf 14161633475) (lf 999900282278887444) (lf 14161633475) (lf 14161633475)) (lf 58830449360938) (lf 112159515033676)) (node (node (lf 10773348923200854310916) (lf 9150593979034708475980) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 118760746303624) (lf 111061412429856) (lf 118760746303624) (lf 118760746303624)) (lf 7919747134) (lf 1035926877187244056))) (node (node (node (lf 9740205138888510980100) (lf 8265096193911231774748) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 35737416622125) (lf 891787497707880456) (lf 35737416622125) (lf 35737416622125)) (node (lf 66526426882121) (lf 1071965575314260038) (lf 66526426882121) (lf 66526426882121)) (lf 109960491499544)) (node (node (lf 14161191059) (lf 900818887292551220) (lf 14161191059) (lf 14161191059)) (node (lf 104466155454634) (lf 7453223273088327909388) (lf 104466155454634) (lf 104466155454634)) (lf 7181492323) (lf 1080962874132037639)) (node (node (lf 6375596055) (lf 9150666026733141884986) (lf 6375596055) (lf 6375596055)) (node (lf 117111747322053) (lf 909828289865531414) (lf 117111747322053) (lf 117111747322053)) (lf 1974385) (lf 131950724382806)) (node (node (lf 1433767) (lf 9150593983432754987092) (lf 1433767) (lf 1433767)) (node (lf 981897982089117834) (lf 1071957877390688292) (lf 981897982089117834) (lf 981897982089117834)) (lf 3244301) (lf 954873077803057176)))) (node (node (node (node (lf 1138821) (lf 126450683002904) (lf 1138821) (lf 1138821)) (node (lf 58827026571307) (lf 1117019159478976598) (lf 58827026571307) (lf 58827026571307)) (node (lf 14966972619) (lf 8781559997477323096102) (lf 14966972619) (lf 14966972619)) (lf 3162407)) (node (node (lf 112711552966797) (lf 9150620974244193681436) (lf 112711552966797) (lf 112711552966797)) (node (lf 3959857203) (lf 8781415865796572561416) (lf 3959857203) (lf 3959857203)) (node (lf 136354006204616) (lf 108864805060676) (lf 136354006204616) (lf 136354006204616)) (lf 774704907143184412)) (node (node (lf 954862087519248530) (lf 98963160743988) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12953575583) (lf 909804097522712588) (lf 12953575583) (lf 12953575583)) (lf 1892455) (lf 1116994971498381370)) (node (node (lf 106113677893777) (lf 9150620994035402981440) (lf 106113677893777) (lf 106113677893777)) (node (lf 56630687948871) (lf 1071953475719790618) (lf 56630687948871) (lf 56630687948871)) (lf 2023603) (lf 1117019160485757030))) (node (node (node (lf 2483101701) (lf 126450951569432) (lf 2483101701) (lf 2483101701)) (node (lf 26391299309604) (lf 9150621013826612281444) (lf 26391299309604) (lf 26391299309604)) (node (lf 48384216547396) (lf 8781541985277836836906) (lf 48384216547396) (lf 48384216547396)) (lf 3309887)) (node (node (lf 1302663) (lf 954857684774584364) (lf 1302663) (lf 1302663)) (node (lf 12819308711) (lf 108860778528776) (lf 12819308711) (lf 12819308711)) (node (lf 6510338139) (lf 130856380121176) (lf 6510338139) (lf 6510338139)) (lf 1116978477548142603)) (node (node (lf 48929945329673) (lf 9150449853951027707962) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115288670369) (lf 8191075026037589147668) (lf 106115288670369) (lf 106115288670369)) (lf 62129454243913) (lf 109960223178824)) (node (node (lf 12013838499) (lf 8855464086054305038408) (lf 12013838499) (lf 12013838499)) (node (lf 57729259986953) (lf 8781415878990712094752) (lf 57729259986953) (lf 57729259986953)) (lf 66528440295513) (lf 94563771711512))) (node (node (node (lf 7231862348606289805445) (lf 8412553052910864777244) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3154468903) (lf 7969660047360073564168) (lf 3154468903) (lf 3154468903)) (node (lf 65426780905495) (lf 118759067680816) (lf 65426780905495) (lf 65426780905495)) (lf 3252619)) (node (node (lf 11879456909) (lf 8855446056262632734764) (lf 11879456909) (lf 11879456909)) (node (lf 16711622837) (lf 8781316788803793485836) (lf 16711622837) (lf 16711622837)) (lf 53332622901280) (lf 837768496066019380)) (node (node (lf 17594132365324) (lf 1008908577555529786) (lf 17594132365324) (lf 17594132365324)) (node (lf 46734412128323) (lf 111060607123476) (lf 46734412128323) (lf 46734412128323)) (lf 7584211047) (lf 1026937269984591879)) (node (node (lf 125905692565667) (lf 9150666036628746534988) (lf 125905692565667) (lf 125905692565667)) (node (lf 50032947060803) (lf 828755800930730020) (lf 50032947060803) (lf 50032947060803)) (lf 3195139) (lf 954865381221548056))) (node (node (node (lf 13490069641) (lf 8855392004271011168284) (lf 13490069641) (lf 13490069641)) (node (lf 11215908654132681342992) (lf 7453205256490795139080) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 66526963769429) (lf 1071967774337515594) (lf 66526963769429) (lf 66526963769429)) (lf 9060401176)) (node (node (lf 1220629) (lf 8855337974269622157364) (lf 1220629) (lf 1220629)) (node (lf 1532061) (lf 7453250294686092181516) (lf 1532061) (lf 1532061)) (lf 15504007363) (lf 1116991671687872523)) (node (node (lf 12819095703) (lf 9150503900445091135552) (lf 12819095703) (lf 12819095703)) (node (lf 117111478853765) (lf 7969849206241004863510) (lf 117111478853765) (lf 117111478853765)) (lf 7584202800) (lf 1008926172627337306)) (node (node (lf 12416508069) (lf 9150621005030519259220) (lf 12416508069) (lf 12416508069)) (node (lf 5167988748) (lf 7969903257133114802212) (lf 5167988748) (lf 5167988748)) (lf 3244303) (lf 1035937872303685656)))) (node (node (node (node (lf 1204359) (lf 1008926169741606936) (lf 1204359) (lf 1204359)) (node (lf 90068884478223274941366282) (lf 9150593986731289870426) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040845519) (lf 792726999885283370) (lf 16040845519) (lf 16040845519)) (lf 3309863)) (node (node (lf 7527046286980976582794) (lf 9150422824656682041388) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1482931) (lf 909828288926007304) (lf 1482931) (lf 1482931)) (node (lf 52232909840411) (lf 1071964470836527172) (lf 52232909840411) (lf 52232909840411)) (lf 900805696709787676)) (node (node (lf 1237015) (lf 981883681927544884) (lf 1237015) (lf 1237015)) (node (lf 1581121) (lf 8191029990041315360788) (lf 1581121) (lf 1581121)) (lf 61029808136231) (lf 954868683447631936)) (node (node (lf 864779649745649808) (lf 954873077937373256) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 127007083520195) (lf 122058139484186) (lf 127007083520195) (lf 127007083520195)) (lf 135255098540210) (lf 1117024658043895920))) (node (node (node (lf 4630683653) (lf 136347495776280) (lf 4630683653) (lf 4630683653)) (node (lf 97318390292645) (lf 9150666050922397696102) (lf 97318390292645) (lf 97318390292645)) (node (lf 119311307530437) (lf 8191327239711350259754) (lf 119311307530437) (lf 119311307530437)) (lf 3227975)) (node (node (lf 1695903) (lf 8855392013067104190508) (lf 1695903) (lf 1695903)) (node (lf 12819259559) (lf 8191264170624869285896) (lf 12819259559) (lf 12819259559)) (lf 6376087631) (lf 864785695783780396)) (node (node (lf 85231410240267290920763402) (lf 8265042167208377647162) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 5033746499) (lf 7453250299084138692628) (lf 5033746499) (lf 5033746499)) (lf 66527500738633) (lf 1035937874518523976)) (node (node (lf 15235113123) (lf 9150620998433449492552) (lf 15235113123) (lf 15235113123)) (node (lf 468422744657674308) (lf 101165808025632) (lf 468422744657674308) (lf 468422744657674308)) (lf 8121024600) (lf 1080958476085461016))) (node (node (node (lf 581639) (lf 9150449837458353291292) (lf 581639) (lf 581639)) (node (lf 12819243183) (lf 7231799291609604079624) (lf 12819243183) (lf 12819243183)) (node (lf 1777753) (lf 972881985465417790) (lf 1777753) (lf 1777753)) (lf 85771235328024)) (node (node (lf 1204243) (lf 1116987273641803820) (lf 1204243) (lf 1204243)) (node (lf 16711622837) (lf 101164465209356) (lf 16711622837) (lf 16711622837)) (lf 15101313240) (lf 954862086377865268)) (node (node (lf 10537312397) (lf 1080966172667199546) (lf 10537312397) (lf 10537312397)) (node (lf 55531042086981) (lf 909809593067192342) (lf 55531042086981) (lf 55531042086981)) (lf 132507192058063) (lf 116557561544788)) (node (node (lf 15369412773) (lf 1035944469373567060) (lf 15369412773) (lf 15369412773)) (node (lf 113813212455107) (lf 765702103586127908) (lf 113813212455107) (lf 113813212455107)) (lf 3318163) (lf 1035930175722176536))) (node (node (node (lf 352267) (lf 85769021210652) (lf 352267) (lf 352267)) (node (lf 106114751783085) (lf 6272631650169745866760) (lf 106114751783085) (lf 106114751783085)) (node (lf 66526426865689) (lf 15973417070) (lf 66526426865689) (lf 66526426865689)) (lf 123154362794008)) (node (node (lf 46731190542357) (lf 954862082821095476) (lf 46731190542357) (lf 46731190542357)) (node (lf 1482925) (lf 792710507210866700) (lf 1482925) (lf 1482925)) (lf 55531981545509) (lf 918836587893719098)) (node (node (lf 35736342749213) (lf 9150539929242110165056) (lf 35736342749213) (lf 35736342749213)) (node (lf 125907840311429) (lf 10067181590) (lf 125907840311429) (lf 125907840311429)) (lf 16175186096) (lf 1080983766665396314)) (node (node (lf 12416508041) (lf 1035947767908483158) (lf 12416508041) (lf 12416508041)) (node (lf 112713499443340) (lf 8781415882289246978086) (lf 112713499443340) (lf 112713499443340)) (lf 3162391) (lf 1080976068271767576)))) (node (node (node (node (lf 1335435) (lf 1117012562409111576) (lf 1335435) (lf 1335435)) (node (lf 837765199746654346) (lf 1117012562409242714) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 6107619411) (lf 999900283755282474) (lf 6107619411) (lf 6107619411)) (lf 3260715)) (node (node (lf 1187979) (lf 9150485875051465343020) (lf 1187979) (lf 1187979)) (node (lf 1482805) (lf 101164197412872) (lf 1482805) (lf 1482805)) (node (lf 122610245066955) (lf 122059079008326) (lf 122610245066955) (lf 122610245066955)) (lf 85771235803164)) (node (node (lf 18143619768341) (lf 1008905279691817012) (lf 18143619768341) (lf 18143619768341)) (node (lf 35738289045536) (lf 909808493555564564) (lf 35738289045536) (lf 35738289045536)) (lf 1071983720075411622) (lf 1035933476740448320)) (node (node (lf 1008911880453079184) (lf 1008916274136924232) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1035937878814244998) (lf 111057654333466) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 8121147479) (lf 1008892084880637976))) (node (node (node (lf 11074084997) (lf 9150359765465805717532) (lf 11074084997) (lf 11074084997)) (node (lf 97318390243469) (lf 6272523563778688778248) (lf 97318390243469) (lf 97318390243469)) (node (lf 118761551708356) (lf 1071957878195994672) (lf 118761551708356) (lf 118761551708356)) (lf 3244363)) (node (node (lf 1140957193) (lf 1035922479141011500) (lf 1140957193) (lf 1140957193)) (node (lf 16577257623) (lf 9127657480) (lf 16577257623) (lf 16577257623)) (lf 123710025195679) (lf 954857684640038923)) (node (node (lf 1286173) (lf 9150503897146556252218) (lf 1286173) (lf 1286173)) (node (lf 15235326147) (lf 891813891221798932) (lf 15235326147) (lf 15235326147)) (lf 61030076604459) (lf 1117002668079775816)) (node (node (lf 55528894275619) (lf 9150539935839179931724) (lf 55528894275619) (lf 55528894275619)) (node (lf 119310502109321) (lf 855771897110446112) (lf 119310502109321) (lf 119310502109321)) (lf 136905708208312) (lf 98961818288152))) (node (node (node (lf 1630343) (lf 9150485866255372320796) (lf 1630343) (lf 1630343)) (node (lf 16040452267) (lf 7969669054559328321544) (lf 16040452267) (lf 16040452267)) (node (lf 48934106603545) (lf 13289062470) (lf 48934106603545) (lf 48934106603545)) (lf 102263909990424)) (node (node (lf 1812127763) (lf 8412580087702768582708) (lf 1812127763) (lf 1812127763)) (node (lf 34638576050203) (lf 828750301761896460) (lf 34638576050203) (lf 34638576050203)) (lf 15101264032) (lf 1026919680415924276)) (node (node (lf 2080595991) (lf 9150593969139103825978) (lf 2080595991) (lf 2080595991)) (node (lf 125907571876035) (lf 8191075027137100775446) (lf 125907571876035) (lf 125907571876035)) (lf 1080995317645164718) (lf 123154362794070)) (node (node (lf 1324083581831888902) (lf 8265123246295321624660) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 8043708269824413548682) (lf 909828290805055524) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 3227913) (lf 105558888153112))) (node (node (node (lf 1663115) (lf 981870487788011548) (lf 1663115) (lf 1663115)) (node (lf 11879686289) (lf 7305658325498614562824) (lf 11879686289) (lf 11879686289)) (node (lf 66526426767385) (lf 122058139566174) (lf 66526426767385) (lf 66526426767385)) (lf 125353654517784)) (node (node (lf 83418980732527781374738436) (lf 8486457135990288580660) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1564735) (lf 972878683977744396) (lf 1564735) (lf 1564735)) (lf 55531914428452) (lf 1008908580441292858)) (node (node (lf 53330676293661) (lf 1080969471202082880) (lf 53330676293661) (lf 53330676293661)) (node (lf 8412634141899923931268) (lf 792721498568917018) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 974931) (lf 123154631311456)) (node (node (lf 12416589961) (lf 1035951066443415638) (lf 12416589961) (lf 12416589961)) (node (lf 1695823) (lf 101166210678822) (lf 1695823) (lf 1695823)) (lf 3195163) (lf 1008922871206674456))))))
set_option maxRecDepth 524288 in
private def p23371 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x33ce011811c8bf718f42fd8cf29abb089c0fe8bec8593085c0d382470591356e2ef80628ca7056c0a0802d0ca5355e0218115021602640118cef03b9338e0d2802f042e338c0314d49895a12626a3c033034a34be04285d1042d09be18e826e867f0cfc19e85969a33018c6938cf28c9b0b7c3264cb781c60472620c41d06a210ba5c6c2170c3a34e431e4611981a2e343088c30982b0b440cf460b8086182a308cc0d190e069c124863d0c22176410c82df17392e366208b8d182a25a6128864f85be069c326c2190593187469c81de85830b042c782c884df091c137464b80e6355a139c24904e5001602b80048c93057468c413784a204da10ac0770429191e4b48cb68c8b05746ad45e182ba17822f9c24f0be5019e028806680c70144031406580a201920efc05503bd085e03b8216827301d409c413d80ea04f21c8c05707210216039808487ab01e41ea439380ae0e4a09dc07502750466029811887a701e41e9408780e6021a10cc077043118c632786468c1b193c30646298c6219222eac6450c990a5632586290529002e2ea800a8ba7174c0054653818a0144329430985be058412883088c7b015431e4cf381be014c6974cf180fa33c266bc07d19e50f7e03f83de813301ec04c409580f602521f0c07f07c10f9603f83e4844701f4111421b80fa086a10ec07d0439087e03e821e998f01f4663422180fa08821cec05f073901c602c8070812701ec049409180f6024204bc07b012d047602d811c873f017c1cf43a180be0e82595c5a70b75188e1a08cd68c170544305426f84de085a307c0c904920154095860f0c45194e6a480628c37031c311460b819a01ec04882f3032d078602a861d03c2186a303c0d701c604dc301c60302860504565460395c6051459545ff83fa2b9a09bc07702c20b7c3018136800f01dc30586070c96194c30f85ff000d2fa65f481fd18a934fe0b080551a8d34760b684d503310e8e02f83a28c5705b426446038c06086230bccdd098d180e69f86028c27094c02a81610c2e3474309864f0c5518960b2800083c3193c329860d0c2618940e381e104e3149c1384d5b81b2047c08c4d5982d202ea6abc22d0186346a2f8c05503c102762f8809c8c03015430041e380aa078a664c41f1991355613c80ba9aa709ec05d46338c66176a139c05104e534ae14385608c7b093c68e46358c6a194c31e43e380fe0f8a328c32f032d0f9e03f83e68c1f176c328860f1a39001e10c8007026d338e2ef861c84e709cc6718d1c929b0b7c226894c8bd702742f586510bb6019a694c2ff059517f602885fc8c2f0b7c184406980a201a22fec02f00c5178609280c50492000602880010c8a185c0ef8007000634a2000c0510bc217f4000462d8c9618b2300c0df02be01dc16f81371a8e17e430045cf8016027469585ce8c4319143104d5182de0b0a6a7c0e30c5d353612c85648c5f016c0b8811c8c0b058403a8309026e18bc32286048bdb17b404e4d4b84b215ca6a4cd350305351e06f8118842b0b7c10a4d4584ae0c526a1c07704293506181831a9a7f192c30f45d18c4219142f4423f80f6033c11f85d099c3107423b84308c330a3c151426f8c32338413742e5851e0b9269ec5a30962172269dc1ef0595345e0668d168baf032c2eb4d398c9e184a69ac6090bbf193c2ef462380aa188a31dc28f054118e601e8cda8c4700b403145ef8c4609c22e8c0450121078e04e85ef0ba2184c0f145f380ee01540d38d35042e18442ecc6530c35175e03d803b0121173631d809d0bb217ca002c60f0c2e17342eb85db0c72001269bc5ef0139001600280668c6f193c31b4d35834e0782699c0bb003a0472000c063000204622fcc64f0bf1189e2eb8626800b00141c84d1780f6054468b45f78ca217da68cc053005e03140928063013a34642ed4d318c96180a692cd250c1d34be0af81189a5b194430746338ca218ca695c6530bd91856301864b0c8117ee2fd864b0c2934a608c80631a4f17dc692c6510bb517d632985f49a47168c2e34d1f80fa347a66ac07f19a9348627285409a3f097410f4d1d834e077a68dc26f0c4702743118d198ca217aa68bc043012134562d085c69a27104c2644d118b3616ca687c2870af534361b3843e9a1712142dd4d0982f6133a683c34d07f934162ce85310b61052609a81489a07166c2e44d01883610c2169c5a905a616f267fc173062a02e426345bf8b5216fa67ec181099d33ee0c0831c99f305fc18e45bf85b216fa67bc19309bd33d6011802509e533ce12e821a99e3096c10e4cef86e60fd2676c45b19d7106c2174ce9802200941be4ce780fe10341a083e699cb038c0854abb95762afc1d58aae99c7183c670c6510c45337e20981710985337605380b703310e6e02f839a99b70164068807099b3192c2fd41b1815a02cc01441af835e06c42cb4cd780be10341cd4cd5881e0f9a669c0d119a305a40cb4ccf8ae615ec12c8b53882e02ea5a6cb53162e112c5a64ccd895e13420d0c0e30219066e0d080a30335332e12c8562898b075c28644c1898a02dc2604cc987a21262663c1b3043533161e8854499870f4424e4cc18b3e32fe23585b4997b108c2128028997716d42c082a08ae309ac2b84cb98956107c24c496992d2118c233896a92d325a423c897a996f26044c3846112d9) (q (ReplayFast.packedGroup 6 0x13f208ac5a90b79043e08a8011021d2ad62a685c6954b16a42dd4a97869a10ba537c5910a0929a62108d0c9497108421f438586820e721bdc37b002a0e12521c33b06f925a621084408ca3161427d464f88421112326c3730889191614385748c670db4223462d8b3617a2313c5910a0e1414026833d06f9187e0e680288c3b0a5c155461186e6142a307c4a90941183622b84d68c1714cc2d9460788ba10c2300c28d054517fe27680288bfb166c2da425d84ba0c522bfc4310afe16d22fdc105088917e627684eb005117de683842e8be7108425345ed8b3e16d20c8c191031602ea2f4c4570b69053607e814c8bcf11742da45e589020db421f45df85fe0c722ecc5990b6912b62728546871301ec06680ba86130ce41dc839a84eb011c049427187c60f9c19d83fc843302fc0638af482770cdc1d780c1872218cc03340318062014c060813b0c8a17dc2f2413b828e021204dc03b012500d62cb81af005213ac0ee400798622e7401a809b181a04ec003418582de047209dc13b030a05bc10c4185830a32dc10c4253994e101c64c42199ad22f1a0e2c5a3083e11420d3c495099106165a7812b178d00d65ce8035181a035409d8257065205ac0708196827725a464340bd84ae0a2a04dc03502762ad2034c3450686165a003cc31173a001c03480bf0136303405e864f1a5a2c1a05ec0bd000e01a40628c0d01362f1c0d383091a2d02f660680bd030a31a20d1c33f06f9061615885fb16e902f60038069018a2f1c003809b017a303401a81a7190e2d3c16f80db043204dc30e813f0bf234fc5ba81c518d101a601a8069181a00d40c281a2842f333c26b41a3981a001c04d80350346069c13a41a383fe31540d3809b0c99001e01a8007042e068c60d8b8905622d840fc8bd5005e34620d1c0071836001c6068217006a068c61241df81aa07120d1c25303f22f540d181df0bf9085e0038035151a07fc60d4007981a00d40038d25042d090602d816f0175085e2fe8c6903f22fb20e2c1690ca1001e6068035000e01a40c2c13b0bf6296c1588a96827707fc63440e185de0c52003c035000e034c55a4007806a001c034ca6903fe2e42003cc0d049e069c03b8055006a085c1208389038a01a45528a6f05be04dc003821901c2061430f85d91a6217b46a4813a80d3093c03481fb03fe2f7a0e2c081049e069c09f81430c0629bc5dd803d05be086430e85f90c1a34fc5ad860703f6042c5d2829f006608ac0e24241849e069c120827104eb19345524271849e01a44b48be88483093c0d3813f04ea2a9416f82190c3a187c2fc862d1a7e09c46688a5a842f303412781a700ee015401a8241042e0e242ef8aa5148629bc16f860100f6001c10c8a5b030a187c2ec805b099634c42f6813b07fe12542568ab702e2337c05d8aad04b2102455c45df981a00d413ac9690bcd085e1208c0d049e069c10b8aa514860b7c09b86010432036c52d861f149605a4316815104e2065a10bcc0d049e069c10b864d160d085e1208c0d006a07fc10b815118aa069c09b80db1681090601a8c0d04ea09042ef81ff15f5179e0ff8c548bbf069c127813f0bae0c261128b8c84eb09d409f8c0d049e069c03b8055042e2a9452182df02c201ec10c861d0bb217e42f68d3f07fe296c13bc05b1ab1085e606824f034e00d410b8b0705be086430e85f91a7e2b441968cd2842f093c0d385d7044a085c30e85f904fa334c0ff8c551a7e2d9a13ac13f006a09dc13a8241948609041844275961604fc13a438982c2056c5dd4309827e175c0488a6f008605045254277806a09dc164c0b5032d09d613a85d684ef09dc1978afb0bae2a5a138c317061109be0b9826316a5078620983a0810f34d40c2403598d200d462540698456351a01ac0690c223034124826f019200d45c48ad9034e08a410b861d0bbe0ac45ab808714d200ac0928062810f03245c481a704922b64114821703fa2e1c01981e1173d00d601a8087056217845b041c7851e0b82043c249034e2c2c0158388806b032401a8aef151a050c0fe808700662f52043c24903fa30d45ea81a3045a02142f385e90c1a34e431381c704e217c201ac5f3156a0b240a18035019208a40d38249042e18842f483ed010d0b2616485fe8be7069c06482490712290c2ff81a70492089c10b81e1161d0e260648143045234ba137c26f186101a66258d670c2201a45fa8a8d07122cdc1588b610be617845d645f382d6182a1c4c02d1712031c1588b6102423462034cb9d04de30343088d5d056235a4034860e854f0ce41be406980d208946718bed054e055c6ab406982b603240d38055048e01dc10b85f30c3a176428785df0bda01a41ff8389074a0e8464c460f8c1e2d3a6b4c12516e9359e6258c3100c235726b1c02303b935766068d5d1569176e19c83a284df176c6b18c0d0c22031c0d3807705fe09bc5854d2d95f60ac42fd8ad08bb72f1c6b18c0d0c22176c6968c689acb06bc0ee4d259a4a18f2696c0cd02d60c9c0cb815105622d3c0908b748bb705ac69681a7048e182c2ed8b4099c7031c123822719c534b60b58327019a186e0aa81968bb7186c0efc5db1a5a077a6b1cab5181a358c1018d5d834e091c6ae8b8c9ac707f4634426f845209ba6b0c36707e90b260d38247044e0b22121c045019a090c6afc1550121) (ReplayFast.packedGroup 6 0x15e21f1c3e307c2108419d844497d707fc2bc4bc380ea01dc1724bb180e601e403a8ad89737139c2a34b7781de0a925a9c48109ad2d460e0823296130a641614abb81f62fa2541c5a30b892a062d38d8c94e303346af4a5d8b261482002c595058d000e0018004949b31b4641853f18411d561ab8b5a8cdb1a34336845d0ce51a9e25a8cc88cb314d42978539145d18962a7854d13650ed655d8d05076918564f78357139517d629385350a6626da065c9b1135e26b204dc0cb0135068601e81a08b731084250455d89e200a22adc1b319e1148e0168b5282bf156c05c855c808f011c04840df80ea037c0af85ce889f117c232846b13cd0eb62ce85b2810f0f4c30a81388003016c02c808714ba0004043805b075e2dda043c001075a0ea41d7808719290eb60438a8287571074217408787560eb4000852300b2113c2fa81211b4e021c538805d00b22a0428a8d7b09aa1d942268abc810f0e9400d800d010e29341bf4087874a04842dc8d77086e01642488a710166006c26a832b010e0fe430dc4a107cd16e600d800d0702186c6b885b9091d186e02e80591b4e186c28a8a808c371d5407d80f70d4d17d66bb83ab08ae2ec2227c523023e00041d2805f00ba19bc6ba844d089e147c2a485c480c735dc34440198b1a1654165400180be317c0008dab16a100062918b5100c6006402f805d0bea048430d83271b3613546058c47193e092406381670001186e2fa805f00ba302c6238c850492031c31245f580be016c5b945dd84d60c82197cc8f0766328207fc1f90a0d006607f832f00be02c405780a100b600640cb82ef05f6086c0fc8b7317d62c2461681210456196207fc32f010f02bc050861a80c7018c02f8bc280c72e6c5a8852300b6017c5b9815d01b204ac062802d074a0eac03180870bba132c2fa80ff0856122a5cdc52300be05045cd46099ab618225a8c05900be2aba5a5c59108892aae1b98a6f0889148e5a585231507017c02c8aaf00b22a0c5548aaa95070e9c6d34a7f8952136a531c3a714c529f653f8a7d074e2a0a043c125010e018a5a5cd9f07662d2c5a84d9f9696148c02f8c8e96970ebc1d48523192929362d58d708a470eac6d18b4b0a4601645264b4b80be2d2c6d183aa9b33366452443ad80b20eb46cf8a98875b017c62f43ab80be01646d683ab1b562aba1d5c3ab075a2afa6d6cdb11b5a36aa6d8c05f00b22aea6d7c1c1054936b61d78cac9b57017c1da45ef845a17ba6d1c43d1b4536a605784c89b3f0ebc63a4d05875e367a64ec58105450ed664e83b519412aa61d38aa897631a242da8d050b6e166434085371761369e02c8abe9b4b13a42834da3802e00346d0c11105f204326cfc3ad195936761d48c9496a3017c6504523875e2d4228fc5230b16147a6cdc0af0142067a6cccb3f075e2d226cbc3b5075a31926cac3af18f5364e2c3858108a136462cd85c4811f023c1fe46358c6a0f4a6c7c3031a0503060e08500801302bc050819f1afd000e00480030181363616a85bc9b17138c27d4d7f80b601646bf4d898b4617226c3c05f00b601645608a6108962ac26c2c5610a45360e2d0854f0b89049e54d812714a935fe3708d7f1492016c02c8d81823e29526bfc05b0dc2016453646e18dc204940958b128dc32ca40908b588d4f1b8417c86a69afb04945da4d7b815e028453ac19f05ea0662528c05b00b2298453a811f14a135e654e8b6b02422d1a6bbc2d502292ec66b8867c96cb017c02d805916ca2a540928bb09aeb1a04332838b0cdd35ce02e805b052e0b1a6b8c05f00ba17c62748520800b00142f84d6f8b2216540dc403b8076032c0384643816e029c0cf45d5814e02942b2455581b6051409c43d587aa15542ea8642827b125c09e4d6d8692165a6b5c19509b535a61e584a29acf09c41fc4d5d879615026accd591aba1e8407d88689abb03d407e88009ab31f1442280f711f934ce02d8d329aaf020c0a74d4989ca13ea6a3c4fd0afa16ca6a1cd2d0b06150269fc59b0b6134be27485049487141c282804d1485194632882a29a5b12bc24c4d278a96139c2a04d2586be0dc40144d19808e0262683c4790b69338e6108b03045230f266fc0f717d12bae1168aea99a701fc2514cd18b4e16f2661c3370b9d19ee33a84ab0cf5329e23b868499330d5c27d4c87838218ea62ac5490b8d312e0eb8506963b2ca458e8143159130d6240843e879f074c12243cd879a0f3c2e74b2580fe01ec1fc4b1b89ca13f2563c07d16362b1c0a1814516492b1e58d807b00fa2b1c0a08ada986311bc2bf4c2587a21502606c07f17752fb65f68c0d0cba03f43364c0d81ee03d436b4bed8cae1a4407d869c97d3106c22f843097ab084c1e88bd497bf139410983d10a8d2f1e07d8430977710842524bad883e330a58dc07b00fa2b545be8147163504ee015840102750b8e14782e2974b10742184b9f9a4e046204ac04701292e462a88d14971b084c17041b7836a06dc2cb4b8981aa05ac05d4b8781aa05b405d4b7584aa08dc0d6821a96cf00fc0384b618a6e14cc4da49af8a5a14c429489ae96b7139427f4b5784d60c6a5a9c0c700c52cde0d2822b1a852c3e2778b0b8b56165a583c0a7014a158257dc4090a220e421c2c40d07092bd604183f28aa715f42e244b7896e154c2e24ad1883611642184ab989c6))) (q (ReplayFast.packedGroup 6 0x4fc2bd823f111a0ff2259c321096608d229dc50d0a0e0ddc2ff44d38b36341a0d7c0ff035e35dc26b8457079620ec2fe8e2513d506be6bb81ae8967051c15241af8796350c70f80ff035e12cc1e584d30d7e18c41e5853b13b11afe2fe863185d225da29dc53b038234845ad8549069a39242bc453b9a1e25d2269c8b3116a38bc44c44b38796350c70f80ff035e0ba446e41af835e134c25989d913e512ce269885b08ae04fc35f84b313d6070458d8b5b069a0ec4444899c8967166c2d984b31b9e278c29b89988967166c2d98e310ace0e94470831d06420c14183826504d215e42a48d211b221d3c4f1853b096618c469b48e182f205fc3ff485b917222c423188ae907717f44f944d38bfa279c0bf84d2835f240447e88fb120a05fc69081af0b87118c47b41af8a92133c2e18e270af103fe6a18e1f107601fc70d803501fe06ba245cd4b0af506be6a18e1f107601fc70d8035091606ba36ecb2b0c3f15cc6a6857a835f350c70f883b05de01fc70d8035035e187c2fe847308de216a30fc3cb1122217c718888f09d214141a68ced10f503fe07f84d6806b0bbc01a41af9c3e06bc26b883b027e01fc6a18e1b006a03fe247857b094216342c880ff0b7917de14c825b8b560b1a0d7c1af1a86387c30f807f1c3620ec09f803504b6122c1e58a29135638c451384891b4a188c470425b81fa350c70f807f1c3604fc01a825b1c3217da12dcd5f04b5122e2d4848a8bef03f412dce35086106be6a18e1f0c3e01fc70d883b027e00d41ed83cb04b6248448f86dd1c6224746d28b2b0b4e34bc22b834d06ee10bc0148419035d096e12d8d8d027e0f641e585730af6152412c85410aca160c6d2823f0bed187e30f80fd00fe350c70f8e1b107604fc01a8c310afe280622e8473133d187e03f8d431c3e386c41d813f006a0f6c70a86dd11d211cc69f8531123a36940ec861e91c315ec0fd83b4806b0da41fe85050bae164c6d9805f006922361bb861e91130ff42eb83c8909313a42d58e2a806b0da41fe85050a1a16442c58045006920ee50088e11c3e350c722888905de212441d8891038222341a6857b1c930ff413280810469222617788889c8b28044708e2d1c891e6e07d879a9c8b0bbc7224e4785fe1722722cd77111528064708a011c8318b426b4a0185de17f422e846f10e5246e144857891c3350c470891b140238f47208e438382367a720cd7711ad38f66bb8a30940303f4618857f08ae117426b8a009237350c470891b0796389471e82e91aee263271ec299079638f407e82a5054616142a3820d044e0c6c71fc2ff05cd38f66bb88d29237238407e891b08670a9415185870b0210cc27c85b29237238407e891b1bd718342bf491b81fa30c46f5857e91c3246c4708d8d9aee24aa470c57b04ca363417488e09b1b385448f84db02ea0c826a9c2891aa5246e1e58e251235248e22e890892370f2c71889230b56246c6c68924923716b42cd8e33124a385448d45bb890e16ea4cdc34d0b6a38f468883b1133538f62cd85b508ae0f02717ce2f1a4138ee2a482650af1223627f858309c610bc44684571655340622b8d009adb0d1c6b64e399b4a147c0f685789c6f06ec6d24e3588321282719c60d0b6938c627385510a8138be2a486449c5b0f2c712ce251a412c262d58b088467020c1194e1f89420d1c70f49e581060fc24ecc9e513b138ae0f485209c5303f46784e2784ca0c7a712c5490ae5388e2588d029c430d242794e1f87c2387620885729663375c1f04acf96422cc40a18ace9c3710a42504cf199e210ca4f2c45708c6135c4f24e1988ae2a9270bc41b06ae10ba70ac46f0bf9384e0bf8e118962133a707c4110ac93836131857685070a0c2bd4e0b82fe05e44104e09896a1262703c17f1bb138162d184b50b9137e603f8df90051239e47388549c0710442bc4df9867637e2700c2d1058137fe0cb84da9bfb000439e471180021c426fdc3671bf3042c2224df781de18626fac4b5121d37ce07784309be3166c6f7c4770b69378e00d8de29bdb118c4ea4deb88ba27f26f4c5870541379e0f4851e9bcb009400a81109bc702cc1f34de186920f9a6efc41b13f1377607e86189baf0d246eb4ddb86d234ba6ecc4ab099d375e19d85049bab373450f4dd386d235d26e8c17f029d13ee271852709f526d62a68551136927b62a6855113d9274625784b113a1373e2318479132d373620e8d2c9b970a042bc4dc9896a27fa6e3c17f099d181e20d86069b8b0c0c2e34dc388c617b26e0c38b0a3136fe18189569b7b0c0c4b04dbb860634f24dcc625137130c607e8c309b7311742f6436b86d60ff26dbc1db0a1536d62998d3e9b670da41e14db18b0a0a8a6d6c89301fa27d26d5c54f1a29369e0dd82a49b4703f41514d9f81fa0a926bdc59d0b6935d60e9850c91cf05ec3f1472b80021caa12dc46d08b2239a0d9c1b304b6088a6afc46d08de11644d3448b891616ea6adc4630ff5350e140857a9a0b10c4678c5870545331e236846f11e1101623784710f990f5620283d4875b14a41d64273818e09ca554c3af15512e262a68d42827b058c09e4b618a522d8212bc2571711194e0958652842b094410a4c9582d20472647c52715711d4612d8cc68d7f1d44039807704661afa3a8c6bf03821d42642c04503b9097e10e825f04aa) (q (ReplayFast.packedGroup 6 0x11e623c89309d5b25dc181894a9d3f0b1c72cc0eb0b2d389e05280a3062924ae46d8213125525e614d897893a301740588e9e92f30a74014496b92f225aa40bc9d1102d23a64748e271cb2279a755c2c3058e05bc18a4e9792ca15444b147dd8fba3a5a4efccbd005204042204935929624fc1a8893c926724d425a893285c30c0c170481793a612d44ef48099012205c25a880a9d53012c1be8111052e0cfa753c1710581250e4a084b51285039607280e70b2d3a9614e82c29d47067c0ac4ea1860636aa74fc05b015e0c541604e979d2e25da3eec7dd08ba1f7423b87de9d3b0bfc55a4e9b88260f1a749c46b10091f764b8846b0fb9116e749845b08ea117c4d34e9993ea20e422f8a129d2f260422f87e487af0fe413883d719a93a562398e94915f22bc22e84770f5d22be457846b0f593a5623f87fa9d2329a47484e9393ba201c234899c88b71fcc22d88149d230d9c68684470846137c26b815119aa0fda747c5a1141d3a362a48e649d1708245b382029d1314ac51b44538b46114a6efc41d1bbd3a061ab8e809b83152c6e04e8791b207044964e858952135a2ddc5a70b753a0e05384c8852b0a542e94e8186aa265243fc41d10fd15b6293854b0ad939fe23589fc9cfb139c2a14e4788c611f4406460581b618122aec4ef0ab934a62d18e46885b07042164453883e12d422985c9022e34a273dc361088939e623e84630f5d39ce0778e729cef070473ac2a5054203bc2c28e69088939ce1a684469bab118c6ea4e718396075401443978b5607a427783970a41098613182610a3d15b658d856d044e3992216cb5b085a0a92737c47708ba202a736c2ff1c0939ae25485c89ccf116470b45538aa6150a2dec4ab1ccd0b3e2d482cf0b7938b61358e2c9cd30d3427f4e6788ca133a404c4af096220224bcc4af12f137a66f4849a9ccb13942a14e63882235b41f34e6183820a8272fc57b03f60f0a72ec0690745386670c84a49cb7131c2514e5988f6267272bc48d079139560eb85089ca709ac2b74e519a4a1412727c3d11a4d39362a58e4b84d615b21b8c3710a11392607d82a29c8b029c2634e418a9a171271ecdd71c6b103c1f0421d835a0872717c4770c19270622e89c09c5b06041904b0b89d22c2a663c1d90a1923a64748e26940311bc50048e988e211d44d5446d91d223c4490846d120923a64748cc708f22392474c8e908e623ea713c8270fe611b44034e2587b20fd26afc0010cc926664cc8d5f133e201c22789dc933326645008e249333274c4f38467133138964d5845b1409387e08e82c09c3b139c2a585429c33103c26347c38bfa38643e1846b1211386623e84630f7d38564888cc10f9523b629c88ec9c131ee423288c49bf3207c23289fa933f11f423184790fd11fae3f5846b08fe267a3f5c7eb08ce202a6fac3d11971087612a821c9bdb0764284434b869600a26f5c33b07c12e261e88b889bc7118426744cd896211842664a8389622a0a6eac47d1011373e23e85fc9b9b16ac0f484e90a3925e625889789b670f4471841ab8b3e06aa6a6c4b51505352e25a8d909a0f148428e8415073533b625a85c4993f0dcc697457d8a9a15042be85c6896709ac2594c9d85fe34f2649c26b120130c622c8b3389621332584c4591c212af6274850894e312c46844a23845a0a9250cc41f1c1127a62cf85b293b3010c048499b86e614124bacc93193e0ea455e4877895e17223d2c89110ee33043d2491f892210fa45ac48309ad00d645a80351bc60bbc70e83e7004e009400a83471bf124762d584f10b2d245e02180cf0121245625a84af1409175e2eb83fc920305fc19048e187fa175c1e14885816e221246ec421087e25a419d804b06fd233627681cd0a0d231e64e85b4918313b40e78506916b16e401a48b3869a2d6a44cc5ab03d20b2a446c04307f922160538dfe8c03115c21f44d381de18020d7c049088900d601a84d3006a22340d7888513d20bb448089f3006a22d40e08ce70b360a842c2899b09fd22164428035111b38741f3834706920a642d48596910b00d42698e2d110a06bc72089ea910b38b4442488985320b9a442c1af13d6278c2cd8ded0b6921fe20f89dc90db107429dc41b13f506be01a81af05da14ea0d7c03510da06bc1e582ef110a373443f486d835e00d417684d30a760f2c1778e251106373443e48678aa2216e2d085c4907707a4584474f838232ea306c0fb0afd06be01a84d3027e06bc01a82ed1076183470e83e7004e009400a81dd022616b407e83cb0a7638f43a781c116651d3e46388cd19722302306c0fd07961d3c50f841d1baa28a430684308e9f03f41e5874f1bd636bc4638dcd11991d3e6f5874e90770f2c48b841d1bea12623a7ca191b9a288a0d7c1af01fa0f2c2b985490dbb36c42a0453b9c3a14ea35fc0cd012114ee1f382710a76136a34dc48b1c1d14ee00a8a70835f0f2c7128035079606bc269cdd7061338741f341af922a107424c84b5121506ae23385b481ff0a242bd40359c3e386c6a1807f01fe06bc35f803505de21640d5887109a6390443341ab8d360f641ed807f0dba14ec2b9857b091608fc2b283fd09d2169c1bb802903560c2429046bf835e03fc1e582ef10da389443446318a9215e22ffc4e70aa237020d7c1af01fe01fc6a18e1f1c3600d41ed872b0a76) (ReplayFast.packedGroup 6 0x190e0258ce90219178628f851d0bab13bc1cd449383a6369223cc03d00e1107628288cd1a490df6025837c88070a3c1fdc0f505450f5620e830981ee10c215ec259170d0ad62748c4a85630a7414d85ab1ae213a41cb8d251bda25e2139cb45153604845b44251816a02dc2b0408785f20bec00182ef1a1e15cc2a4825104e60dcc04342738e2237f400086f50b363712128c48b0ae634bc70783f4810f000c0438b250af60a2424784d709be062c667408780060ddc46682ef1a1e021c1b984d90a1a14142c885930b16111408080d70052016c05780b1062a0aca06bc07b00fe0fea043c0031a1e0ddc2498087002e016402d80a1015e04440cf872b1bfa00045008478810f000c1778d0f06ee2334043850d0a0a16442c9858b09d6035c10b80291c363894263817119fe0aca10bc07f0949035e001808705de343c1fa85051bc229cc05c8a42810f000c1778d0f06ee23341b18c3304e616442748503010e386c25283d9098e02d439840878442162c2c9859118660e7c18484c11332035c24983e9027e085c6308c7918d62e542038337092e058c0434217842e0ac4260899909260fe401d83b51956266424989311911085e260899909260fa42b380ed01de094471382af00e2081413d8315016e159410b8c371822093c1ea42179332085c4fd425189260b2c0f381f303ee13044cc83f90af20ed40a8856519120ffc4988bf1186e2de45608bcb00ee0944324427385de09cc00188cd06ee343c1b18c33085212941ec8e1b0e76141c2638cff016a046c2b28c8a84e7141c0dd82ef0806000c1b1873b05de2334110800306ee343c1b18c33092613041cf827301d603a41848597056a0af415f8b9518f6307463c8c6118ae31ac5fe82df092e14544ad427380060d8c1cf82ef119a141c1bb8d0f186600744bc82730b1a0acc2ea81f903da3a7a2eace0d01c202dc236c5650ae90ace69d82c484e71304283849304e6389c5b3859705760acc5fe8c7b16d231e46308a9b0a2a11341d789a284e7141c24988cd0442130429d8a730bc207f40f78567191611b42ea80b5033e09ca2f0cb95183a2da463c8c6118ae31ac24b894c88db14ec26084930ace07bc0fe8c8b0aca190c139c3b50bc224c418c8272880711b4474863b0805322e2bc853b83f214ea619c029186601ec04f80a91d452c360f882c68ab309ec2ac857887ab30dc6518cb5196630446548515066e0f521bbc377198d000e17d8002926b13a439dc5ab03d2341a26cc4eb06ca141210bc57f102d04ee286850709d60df204ac0bf0275000e2bd80951b4a07b4697800306ca13a42d58d06812b0bbc12a809509da07340f2829b0371025614482ef050e09ec52180950006085c1bc836504aa24d4080843d087606c4598815309b21294254873b1b5200a239dcb0d0e761e443a5877b1b661e5239dc73b10ce1ce423f86828e771a1423f873a961b17f438786f1161a30160dd863a961b1b343a5877b0f2a0f44586493585de0a1c13d8a43042e0a2404a800306f20d9460284571916007400b829d1d6624d40c88158926b0a24143827b04ca02dc18a8ccf09b605d449a81ed03f20b0c2cc85fd064226444c784e71b0124d6132850709c217f449a83211b03260c4c088e3125e107c1478588991706c43984c05888216342c8859509be141c0c581ed03f20c541614a438a1a14140f681f91b01085e177825504f6000c398837906ca02b40598979042e02cc1b28379015a12444ef47318aca15ca29dc2c103da141c244c5930b160b1210bc4ed039a07940dc41a388d611fc39840038af6000c282858b0b261434177828704f607b40fc8eaa8007000c2bd401b8b3624d2001c01b00060bbc24484570345006e006801b06f9068e13d8289050e137c0c583150a76141c2c9858b0346003c10b453b831633a40f681f91c3d12263138489094a38f42504489850e0bbc13285fd0a76350460242a7891e137a001c57b054e0bbc144809504aa000a153cda509d207a474181d9054d000e64581d90a0607ec0f681f906fa290c19c84891332000a747c1730629000e63d8c61183a2bfc54d8c6b17fa10041d78515017e093c0014c8b84f60a1c28385930b16068c025857319161592741c5ab0a4136062c9858b1d55322e32181589867012c0884c13842608ba5f7cbe5160608ac6104bcf9c122342370c6e114da36045244b5d86e60ff2596c3650846111258ac227038d2c365868bef045630ca575cc1315d62f3a239c07f08e529ce6eb8a4f9c060f9a12ac255043d24de12a821a8ccb17542ba453b8a76252a0d6c1ad044111e608f866488e70cec0144403880624dc2398944880711bc23c411f823e2cb452781251629047e08f8a5f02562d7208fc11f024229ca129c40304a531464958894988f0d1c1ef4185858e061416149fb922a27ec2588a16988716442524c4181463a0a602c96f130625b46208976926b168c747453b8a7624d4217460584a20b7c3024bbd84c615925b7c30306392a9e1ed83f48bc330146218aa7177a17845b74273958230dc628827318210c665e58c8b06323142622ca91188a0ea46234eb388523ac6250887f9c6a129229dc87f0a753abe43f853b13c1267e181893e84830904163496b8b5625e42cb493392be12c44ac43d58a7e0f52498c96b060624ca3f5c99f0fd5)))) (q (q (ReplayFast.packedGroup 6 0x1ec03e86350c6f0a04122463580fa1b34454821317a1169e18b8789015602a403f807b001e007c18a80e105d61ac417686cd1152077460a807f00f6020c573875507a2312c3ad45558f2a02b4055800f00fa007c39482e9050e0bcc38786cd0426112445481dd13321e442b2855117b111261788728880f07c457543d38f12149c3cc83939d1a15ca157c07f00fa30ac28a8bf482c7058c1c983d3055e003c00f8511080e149c6bb879908920a1c16882f304160bc40ee44498e1e1ca41818d1487a7058c05580a900fa222417582e901c20bb41c983d3080f35dc3c443d3801e007c0ee80a9013e01ec2958d770d6222a439f8a65147a30cc0a1819d14d50e4e6bb8790872329ec29f8a8486ff07a405680ab1b09058e1bf8a6702c60abc6bb807f0ef61e543b6844d156e0f44592874a86ff01fc252858d0b2238aa0b1c50f055e02b4054807f00f60084007816306fe28ec52d8a67092a3034263839114ae30cc1c04391866e10041d383eb0c6a0e421bfca77015a02a403f84c90572310c741416382c602a400e811c82c7143c157807f00f600840078a531476298452d8497080e058c19b837f07a618fc32086371a620e4c1c8855508920e941d38a4714be295c21e838086ff298403f8a5b14a6125c1bf8cd30ef50dfe2d3807f14b601ec51d8021001e0fa41f58a5706fe342c1c14a8180fa2a2253bc0ad015602a404f85ab03d214842c98a3f9a660b2a451ca3f14ee08b454342af955a2a0454a88a3055e085c533c0ad01521322157c58d0b22165429082af14ce01f45458aa305ce318a451ca6700fe228a631c2df0e1d30561fc874a955b30546bb807f155a1e24295873f0f2a0f0c03f807b07f20084007874b07060f44625cc0d0ef530ce010800f164a0f1c53983c29147128c451877a982b1e4416a8a949823162c2834b4b86e62d2c3084c0f884e1292604c3791b6d2fc627681cf0c2103ce14980f305452f2e5e5890481a303445b34bcb86ae23d25e2c58505412e0623b87be96f31f340e0882c96d721c407d884c857b0af42b94b5f88ee20325a6c5ab05950d1e1a3849f07cd2c5e16182c702de3a7c08e4adf8382351a04cc04301310d8e274850506c6376c39d4ad783a6141a560c373087d0af620b82bc956314bc6e04a73870612041bf41838056060a511c0511445294614882a29447014c02b8a589163012c21f48ab944622ac4584a4381ce1282511c14711612806507883308be27ba033c0bf00cd2666168895b83d2080a4a6cdbf12fd144e2898c090a22303a289c5150a26326a458cadf02822b5a455c145170122a63c486cd03821bc2453c6d70d8207043a9413184c61582093c127026204945b448a58046042a10dc0e5021506de0db821a91472ac424b8aac8c130b445a141878c12061a2dfc4830b7d228604187b8913b0044012837e90a700f4672440d807a04421a0c40d06820e8a3d6c7ad030205fc3ce47ad8fbe05ec42947ab8692129425085090f2f0cec71a478f897a135a3bccd770d7722b42fe88a31aee1aec456475f809a077235ec48315491aee23587aa84f709ec16788ac84f70a5c166827b11521d7c3d5427b859a0a5c35d86bd0b5607a416182c705fe05bc15a88a70a6614dc455889d072e09ec73880eb1146165c1a48e05114909ee17882eb040609ec18a475f8a5214c4453889d03ae0aac283850d01de0db4450834919c222921a4c591094212941a48e348e171c2c3d8846f0f591d7645c88d108e21ee2385c47d08ee22c22f5c52d1a21145e65e843e88a70c3c198444b865a065a193c3350072174a0c1c0510bd504e606d815b027104860ee8204816303bc3274063889618b44ad818308a6018c05980af098e02c433b805b1aee1d7c385832702420b445b5412180b204841688a9c864f1de402e805b0a2e0c9c3ae82ca8ef3016c5288779165e049458b4779824204ac5af470b8cee02bc050805b033e1c945288181165e04845af44538896005c006811101de115c05980af098e02c46bb86ed0e1601742dc829908a61de23aec2990e171864385451780ba016c64e82c08897112c2fe8797089719dc225895b08ca018a225c44b016602bc263895b0cee017c02d84b11aee361c5bc8b4d02421a22225c017001a044433b8d7708961dac3c785fc8897145c3ae85a9016602bc2638d871aee19dc050805b08961a242328b79024a30545e5444b80be016c5b58c790896318a2d4cdc30ced145e05980af098e16e2058cd7701621e5c058876b0cee119434440b18a2e02c42ec85a9016602bc2638d77129a19dc02f8999178a060434449998162366a28bc0b10bb216a405980af098e35dc4a686770142017428b8689033e06045d345178bb216a46bb851692b735dc3b545a98bb219dc2d4875e929b35dc392493196d635f454e47978f2e19da058c677126202c23b0c3ad0ec124c62ec879788c61e3e23e866e830735dc3764065818a060c69a80648a2f16642e285170b561e3a3aec677096212bc3ae40b19aee0b4433b80b3016202bc4988797098e1d7c2d5878f0ac6153c640493180ba0164143820891d30db4282475f89621daa33bc6770ebd1e062d582cd1ae51cc62c9858b058d19de6bb87810cee11ac2cf8d770b6a1e02395c36d1a5d094e25482528deb038c64a43cd80f20f32324ca230641) (q (ReplayFast.packedGroup 6 0x58a224c48108810ace1438003001e007c1e982f303ba0aca001cd0f0152027c0cb8b2507a606740ba802b0b5a02b4001857b0c3e0994697834d06da0c84331871b0e2e0eae23b83aa87a702a404f82f1066f0be40cb431f80561c04299870683ef00ac36585330d8d06760ce80a9013e065c03f84a50b2a163400e811d03ed0ace05680ab0af226642b2421188d611dc3a641f7864a0cac162419d981a00ac05680ab015201fc03d8021003a003c66984a5023a16342c8859500a2064c26a82ef062a0fe416582c5056607a40fb85070746187c1c183b5078a26bc39c402b805635dc0ce80510ef5083e606801d001e36820cecd77033a1ac417c8d7700560674108870f0d621e0c346807b0de20c7c0ac82fb01de0bd43668729030233ec324820e863f05d46bb802b199a1e0a108c2ef0d6106766bb87951aee1a34015878302f602a404f813f033201f40ce8b7d04220bac387821305ee1b32108c13f0d1a007400786f1021603d458c419d8d1a1e0c0bd80a9013e04fc0cc819d092a02b400e800f092e04d438782eb0de2042c07a84c3165d067609f807f00f600740078b83026a180c38782eb0215058e14081dc822701fc03d836907ed014605680a900fe396a015c02b015a0084028839b0b760e8a028c0510ae61524592874b0f2a1db42d181130d4e1dea089c07f0946019e25485c480a3019c36682f300a1019e02882e90e1e1e5417a86b10f3202b4055807b003a003c03e82130a9a15845c58af3026a05143bd8b39181a0432028c799015a02ac054809f00f61ca43ca805105fe158418a80e10a9a0bb435886cd051609ac57c8b8f02860c7a028c72900fa222438787950f320c0c55a85a30ed900ae02882cf00561124028402b80a20bdc03382eb059e1c3c3c886cd00561e5410983d280c307b42bd402b82c601440338317059e08443c182eb0e1e0b3417b86cd00c202a404f807d09ea075c3ca820b05f2084c13281130d620674118856702fe00ac1d78baa842301441758163059e1c3c16682f70d9a018410881d70f2a082c17c821304ca1ac41188b2501061d2a108c0670f22058c03087890a5630cc39f420f80f601f456982df15b5019e028806702430b5c668406780a2058c03082eb0e1e0b340f482f70412081c36682650376304c3ca405182c6018405680ab1aee01443948067041e07a40908d2b0a3d083e6bb80670d9a014439482e90e1e1e4410786450f2a152427380be841f35dc3c880670d9a014439482e90e1e1e643ca80df89ce152c05fc2130a85019e6bb805105e61ca2028cd770de201ec03e805100ce0bb414086350e1d019e18b8d770de202a404f801d001e007c03385ab03d217c445481dd0c761a3438782ef0d62042c0cb851280cf058c6bb86cd00a2159c03e879101be13d405f879504ca019c3878213046200ac1d78c2c81bf35dc007801f0f1222a40ee87951aee1b3403e80670e1e084c5e985111cc9019e03e875a805700ac29e80670c52178a05fc57b00a30c5c0b18d7700a2018405680ab013e01fc03d807d0f3218fc366828b04d604843c887950abe152c6268c4918322e3c57c85a708020cdc109820f042202fc01580df0e1e2d8c15c88888243003c00f85ab03d217c4090463f9aee1e6418b86410f12149c3c881e90b56155405680ab0152027c31f82ff147d18fe6bb82ed0c7e1c3a320c1d3079e3694089463f8de201ec03e831b0c7609940dd82448c6b3014122432f875e0cba2bac179164e2b740a28b7e8a2705e407a8b22880f100466141639aee058a1c8c6fd04261dd2157c2130dfa0f4437b416382c60abc1e787950d9a144c3948407072219043c88795055e02b403e8889177a15442ba85a704d61e62203c5130e52058c15783cf0d9a19043c88795015a02ac03d807d080e157c3cc854b04d6306457c8a93045607c45ee440782c60abc1e786cd0f2a19042ba870f0426101c31a81ef1501101e03d807d03ee101a2bac0ad00fa22245de85748a27058c15783cf0d9a1e5403e82e905a21c3c1098a8902c60abc1e786cd0f2a0ba438782130c821e4405680ab00f601f428981f10af6157c3cc854b18322bcc1168bd88a27058c15783cf0d9a1e5417483918e1e084c2bd86410f221e5405680ab00fa157c3cc854b072230ba157c641015a02ac03e82af05a60ba4143827d0f2a1e44387855f0f321b34109854b151e30bc0fa83918a2a2fda157c2af02c635dc320811305021b343c88795015a01fc03e81ed03f618fc109870f11122ef428985510722145455942af82c635dc320811305021b343ca87910a0e164410b877b164a1d2c1e882af04261c3c17582ef0ef90abe03f807d151a07d4157477d80fa0bf43adc88905fe2e42089cd770f221e5405680ab013e0074007855f05161e6417b8ad705da074c297854b0de21c3c286873f05f60da41b683490d62044c3ad877b01fa04d459046419092058a31fca8b0a2a29ea31ac07b00fa228c31a8a3d044e290231ac229045629e21e7c07b00fa0f3a2d3cbf90a2a31222aac58f14b9058e6bb816286ff1e343be878b0ee62e243a241638f12058c3cc85270f2216ac1bf416382c602b4055807d0f2a15542d388890e1e0c0c31a82cd05ee1b34109863f03d21e442b28551184d18fe054801d1c3d18d603e88890e1e18d40fd857a8c6b) (ReplayFast.packedGroup 6 0x1a120fbc00300f605e40fb82cd115507de001820f03ed084600182eb041e303437c865f01ee05e40fbc2cd1651054e0a9801e837b000c00f820f158e054e606869d005636e434f40f185e21a5456382eb0de60bdc10882130e41007e592801f01e2054c17b82eb04220bc4390871b0e2a1c745ef86f282a7000c592801f01e20bac03f82f704ce06f413d86c90d8a196c0a986b4837b07dc15781bc83ef01f43a086f70cd207dc09a817916f90abe03d808305660abc342870502f204d456942b380f601f433a839102f22b6a157c08300fe01ec5ef83d10cbe05e457142678d421a4c35286990d562f7c34741bd80fe1dc4380867f0f0a054e09a817907a22e0a089c21302a503c659280070006007400780f0803f2c940038003003a003c00f80f1821603c200fc01f164a000c17582f7022606f434986990d561a3c10983d104ce1a8c2a385831a59099e03e807f05ee1a3c35582eb0d26084c04f800f032601c434b8a8d07660fb20dec2eb000601fc0de827b0d92196c35a83d1026a2e0c0bc821185e21ada0dec2eb000601fc03d81bd03ee020c108865f0e0a0f44571817905e21bca108c00300f604d41098ad30d0a05e4178872083ef1bdc1098746837b0bac03e81530dee19a409a8b7d02f20bc438a415380fe01ec03e808315de2b541e881350e09044e175807b00fa19d435087410d8a020c1c88adb02f20bc438d401f964a001c001801d001e043407882eb05ee007c35086c507222b1a00fc003000e2c94007801d021a03c4175807f00fa007c34986990d561a3c1e88213059a306a00fc2eb000601ec563801f0226054c3ab87470e0a1b2407b8083026a2b120a9c2eb055e0f4413d40f18db61a4436a86e507a2007a003c29f000600ac03f801d001e03c46068007027e042c00f8153022603e46b0867f0a6e199a0a9c00701ea00ac078800f003a0a7c09f810b0006007c4638c0d000600ac592811308fa054c3b7877f07a21d0a0a9c45709bd044e33a866907a21a1200fc07f00f6180c0898b83028e2b62003c003005601ec003801f02b203bc17781530c32197a0a9c02b0006001c00f82ef00f60564077845708fa137c30c86fe803f195c235869e800f000c015807b003e001c0ac8cbb1af606ec6d286a8803f007c001807b02a6001c0ac41638902137a003c0ef000d054e015807b00fa1a943a78cbb0d1e06ec31b40f1853e003c00e811102c6000c03d815917da00ac078815305460a3c21986f9054a0bb4453416381e200ac001829f001e0074088807b02b22fb40de81630cae11dc34e41bd994e1d5a0b1c113158e02b4055807b0a7e2b3c15281bb1b4a1592078c02b000603c2089c07f00f6180c58f401f800600ac089801f01e30a7c007801d022201ec0ac8bed118d007e015801f0a7214b4089816301e2303414f801d001e042c0de88c703ee03d434286670d06376c1e786730cd219ec66441f78d2e1aac3548ddb079e1a6435183d119721a7a0dec6a10cea067607a88c683270db45378c3482c7044c015801f0a66000c33f88c700f603bc07a81590d49044e01585ad0226084433641538cfe11dc3a941138056007c29c8533053e007400780f10216044c33f846b0ec5044e22b86330346199a07cc37301ad03c6015801f0a5a000c03d815901de0bbc151828f054a1c0c71b831e803f00ac343853d0006001c03d80ef02b2144a003c8c70055000e001800700561a1c6608766800f0f4c0018007003e0674015807f00f614cc29c852d01e219fc39a80f90ea60d9c1fb40f99c5e00aa078c1130cce1ce439984e90a0a0d341b983ab0e59007e01586eb0a6614e429686df0da6376c371400780060f4c0ce8175005601fc03d801d001e007c00386eb0db61b5429985390a5a1b7c36986e309d21b9456b83d10d6603c40c9810b0d220f3c0418bed159503c6368826b0985001e00f8003033a05d401580a9013e058c0cb800701de0bbc17d80f10a6614e407c85dd0cc61c7438980fb079e1c5a07cc0ef0cb607dc35c80fb079e1b02078c07f00f601f432a87230d0e1ddc3a487070d960c8407c80f10c76099c134831d044e08b40de8301079a2bba003c00302c602a404f8197000e0a8c14782ef063d001e015800302c606740ba800702a60acc38a87490a5a1d142748ad70bba1de2159c02b07a21c843c9852d0f160c84274826b15ae1b220a9c02b0e361ddc296877309d22b5c2ee86c4800f0acc0b1802b000601fc03e81530f26001c29681e90f15054e015800302a6231c29ec46b0ecd054e01580030152027c0cb8175015601fc296853d06421c7c2748ad70516054c59e453d8ad21b72159c00302c606740ba86630d0e19d4334868507a20a8c19085850ad215020b1c01f0326058c159800f003a0f4c085800300562fb41e785130a72199c07a86968a271a1c07a86ac879f120431942b3801e00741e9801f0326042c0ce82d1065a01ec564807f168201f459a8b3b079e08a436486c507a21de20b1c00f003a0f4c00f81930216000c0b186870d5a03d43044163803e064c0ce8175005614cc33f86a50ee203d40a482e90e01007e054809f14e9000e1e9819d02ea02a404f8b2500060acc0cb857b04ca007c17d82ef09860c840b1871489870c84368416380fe01f4190871b0e3a1adc379872103822f5200fc00f003e))) (q (ReplayFast.packedGroup 6 0x439e80a188ae35ea02fc11100be0282031c2d70cc1017e004811500c60b5c33b805d00be044428f854915061daa08ac111001a115c24384810ed61d6420d87810eb21a245e386ec822318b400640178bda1d92006c01702220004006865482230004595800d0e6d005e00b810785aa002200bc01700b2017c00083c70e7902ce1a68d8a814335dc6fe4017802e00346af4017801a16740008cbf0e5d003602f8059078d002636e805f00b20024006866b002e12041e2811500121a2436e800d0cd60db433e83ad0d02017402d85f713a1005e33b8009022a1a2402d805d05820bfc711866e801b002408a86891b7219ba004c11500be016c02c8017001a02cc050842b022204bc370800909aa041c376876b01f62c4c59f844d168d041e02d8059001a005c2158111025e115c3068cc10db1028605986dd022a16a402d805901421d6405781270e21028605986dd00b6016408380a104ce02be2408062814302bc050805b0dba067c240805d000a274421f85f706da166c2da846b0ec21d92083c05b00b2005c00681110c5a04ba059c10700b2016c38c811501661d640838d7f01de2fa43b54107815e028419b40b38dba02bc050805b00b202cc0cf81970902041c09740b38dba04542d480b3015e016c02c826716ca120433b818116b217643b5844d098e24c22ecc05b00b2099c22b85d91ae51b7636e81151bfa357c02d80590e3318b4133471180ba016c2ef82c08dbb016c02e82c105fe05d418e85a88cc3121c03145a98b521b74392859b0e321c4423586608e231b742da87248b5335dc39285a90e311b763888059090e1b7239fcabf1b3a328239cc66919191cd64b3853512791cce0418acc893f127c2078c468e5b02a417583148e471204223444f997a1112139c44f04e51c862cb84278852109c014471f89be05b426b46d19072259c368899287a727d41e9892c8e3b124446e471b957e15a454847178ea2347c161471588ba3a4a361c07b048a1b0a389c53d0f4e03f43e5470b884210a40864707995e15a4627435b86b62a9a382c7eb135611943f947038af60fe406780468e031fac40a89a708f628122c9c58f0b261472023c3f9008e0fd237fc0a7016e065a37ec4a50b72103c1f146f99a860bec176885105e6215c43d88930606168c55a88908a4b18dc29246f7884a042a364c4250d911bce56085910c211bae0f2820688e311c41ea46e581360912371c54d0ad51b7e4608e508dbb017c1e387108db707240e880288987130c3fe80fd0f811b5e36b8b6b01ee03d448246d7900e1ea407e87cc8dab144c41c46d3851e3922368c17916dd1b3e513886714511b2e1a4850a8d93023408546c784460912362c5511b211b060a08b6e8d7305fc5b746b786060b8a228c41f096a114235ac18116dd1ace1ed8c0e8d5b12047484139828204e230ac1510c291aae6748ea88d530a7474f465d9baa37e222dc65d08b51a9614d891c86870ce41a146a38c460fe2350c10b021e012c52545ef818617ba002c58d00091a7e2ab83991c711a762c585930b991a6608281010ab91a5e1b483f48d2b15246e64693890a2a92348c54f0ad5176e1e485db078d185e0b686168ceb19d46c6468f826a126a33ac675121d1a1627486108d0707a4700467f86063812184c41b0611181e07b86068cf703dc6ab467599821f22336cc23160a08a461f46698cd228dc2a88a388cd315342a78a348cc7020c11a465d8cba119c74a465d8cba11ac23b89968cbb1f9c22e87e8857b0af42bd4659978a13f232bc3cb0be507de02b81f68697041421e834a8cab37f46af85fd08d61cba322c593053a0a6c72846418abe13cc67a80130215112e06a844a8c7f0da4286463780d20e6a31ac01300460432164c0a50591054e0a9863501ee03f43e34635900603d447f4629819a025a203c079080d185606686038086024a2e6c069073d032e06586590b9a14dc2988a2c8b9b196451984f50cb23a220fbc1f7081217322f1c4230e75107620e88cd0bf23494663437186ea111213fc4e906e1081613f82048b77316461082df1731160e2cb8b4d01d604722afc025002a042a29ec53d01ee03ec425453d90de03d448144c38986219407a88f8898703dc07d8842889f113c261847708fa274a1c8c39115ee2ba41138af08a27224c07a892c8987113c502844f08e2277222cc9f709622852139c4c3104e201c22c8814825f09cc2898b13025e2952289c12902462922261c4c31cde1ffa261c46f1ab510ce2c685950589099e093826687a703f421a43cf86ce111a1d9c9fb0b890eae2c9858b05850e461c88c1704562f6a1c8c22d04522f5a065c0cb16c217d44de434788c611bc4b8434386861112199c2ed0ab60b9a18fc415074503a60748e588603103c1a342b388ee11f44f142af91562c7213dcdbd1319099e5d98a6d02522d62108c70b0eb907de1998afa837b185451741538f4621ac07d884681e305e45df404185e20bd4087402b81a6007e0208070801f07a4104400786da2af2001c01f05f2000c03d801f02b2083c003801d001e1b6c17d81110d660bbc36786e5042600ac36f80f90daa0f446628b9b0a923734371402b8dca00ac03f853717be1b4c6b086d4803f007c07880070cba00ac6068df10dad03c6001801f041e03c40de8153042207dc17b865b0426) (q (ReplayFast.packedGroup 6 0x1a6445d440b85de1a3c4a782ad8a9237120f1c47d0ce220442d6827308ae16ac28782ad03361eb43ce8cf906420c0c18383050fa20a6417685ed0f5e130432e880904d212dc0f18ba6855b11f422b85ad05de1cf43e8865d060621da0bbc5fd0b5a09cc2d784570a8e00342d5846308d620840bb82ff055a102c2f6c42114d20d242cb440b9012340a0bbc5ab03d2143c2f6879f02ee1f4c14c82ed0f620704173820d04661fd46b08a691cc615ca0bbc303063a0c0c33c817702fa35046c785c7049a102c0f18c028bdb0e5c00182ef0e7a1f4c4048d8e8a8f16b40f485ab0bfa115c139854705860b1c0b7811d01c603ac2204547872e000c16b806d06de0f22227c02305360b0c39782c6815f05bc2ac8314801b00342948533015e28346608830833b113c05d40af8b56003429987010b3614dc0f4819d015e269448888130a8e37bc4ed40af801a14cc29b8741198202ba2a3c297059a0b0c163816f023a038c0758448815f06742f681e90b561c0400685330f960a5c16682f705d60b0c16387b70fb205bc08e805901c603ac27082ab106a06ec10982330fee112438a8805083610bc0578546833b17b40068533033a1c4433b8957051e0fec409419d8bda0a7c09f85ab0e02003429985370cee26944bf881301ea05e40ce847713b61d1c4fc814912ae1a6417688c2833b14cc0ce88128cef003429985370e82003429987010bda0a7c09f85ab0b3617f422b871508d61d1c40e86770fb20a6425a841f03d2352c2e4854905fe379c5a68387022e115233bc41f0bda19dc38047438e760ce474145ed801a14cc3a185ed05ea21e23a1c00d0a6614dc2f68879134a204c2fe847713b61a3c2a4859b05de14cc4a685c68bdb003429985ed19821e9a2f6c00d0a6614dc2f6874199821fc22f6c53300060e5c2f684570e2a11ac39e868f103a15246a5473786820f0a38cc59505ae17ee1b785fa8e03003429986070bf91a3e0f485ab0006379c28e85910aba11041dc84448c0f181c501846b1049181e23e8463102515fe66089da801b003439b412d820600a2006c52d001a1d0a074c19505a20a14198400d825a003407488750e222544178870081d3003429c812d0e8216b4388857f10ba03a43f6840305e223aa2bfc2d103d215fc30387110bfa11ac40c85f90fa9181e2d5887d096a1c646c885490b2515fe2d582f10e221d1c6ac868f0afe1f1430388fc8aff15fc3a4c46b08ba20022bfc7110afe18644a3468f90d221143d086d3109d17e620f84b50d1d0036096800d10ea25f4406817916de25442ee82ed1179003600685390bf11c6625a8d290585003609687410e321d243a6885511be00343f1474d825a1c642f6846b0f42206420f84b50cfe1f54736829905da0b9c3d9820d04d60c8424d814304611d260f485ab052e0b3417582c3058e389c0b78197062a02e43a2c4c909b51c662d5812d0e821c646dc87450e8f120453489690d420d2407247459982200238cc1e90b560a5c16682eb058e1c64713816f032e351418a800f04c6379c1de84de825b04b439b852d0e87281c2968cc1105104b639b8741025a18b467b412d8e821d0c3a2812d198225f2096c7410e861d1417782f90bfa11ac485895106060a3c18e812d05451d1629c800310021fb440687e309020e5c39e88190cfe0bbc3ea473d88421cf43528105066d1d0e6f88db910191d0639286ec8e7b1084352844506de0d9c1ae8eb300511cde4158cc114111cbe187811c8e4b391c2fe4721877e111238cc1e9058216ac1618ea500060e5c16b811d00da02d4051800f040e1744145420580de0812388c30b05a220ea382c4b11b211c06485828f07f62032376c9fd1982208236fc26b1a8101760a8805c86670a640b8833305951b760bf8d568db7108473b46d98c7624f234cc649029d1a260e080f5054913ee1a684fa8d0326f43f8867d9982269233bce850d1d19be09a8bac86e303b41b880288cd7165c731843707e9198657e8c6907d6316a32ac8dd177512ae25584d08c8b26c43f6846b1341034e10380d3040500ae103802b0405034e069807081d303a449e45e38b22178a292c5910b2a149231bcb1b137518364d885f98fda33044d045f781ee1e6a1e3c285078d113e0ca84de8003000422745d980021c82213c001084d174600086da8b53000436f455d80021a6215ec0010579145e0008d52869700041a5448780021912239c0010ab910ae000896a883b00042fc43c7800235521e2c0010a2d0eb6000841c8713000423943378002277a16bc00112f10b560008e7084df00045c342578002095a133c001071106460008190842b000413741a58002333a05dc001017500a6000802882a3000465e41279b721fa207bc0fd01ee1eea08ac1790641044614b8636820f070432c40e9927214cc49d40af869a02861e583f4810b0d5c27d4063933a3a044d8405f8e0a1c0202ec361087d016e30a81510216043c0738d0c806700cc11581a5010a174410a405981d2047200bc3a9180d00262738ab08003002400083230002017402d8e00801b11ac0ce400980ba016410482d100030024000805f001a115c00b4009801a0284000c001001a00240578009020e1a24031875901f60b3437640638002003400480630eb20034680876a815f0b34057400180be000439b800d1aee) (ReplayFast.packedGroup 6 0x178c088c62d087d03760f180dd001a02bc2cd81930c0e16d206ec11103c60374298867c81bb078c08880dd19822832088c0dd015e078c006800302220db441a88311026154438288250263120461a8509024f108c21281cc822303740f188310a621fc206ec0af03c6003427483990bc6166c39d83650bd210fa057c111015e078c00680dd0a5a14e40938131056a33044eb413191fe0e6447241279be2044206ec0af03c6003406e890303ae0ad4608840a81bb078c088800d08ee0374166829705e2075c175861d05f2141c6088591098a0d34025810d01c6122416381e71d1e12846ef842e81bb00340f180af0222049c2cd8927122214c4477841b08ee2a5c20d89270cea154423b813101b9049e2d584e903d20e642f8873b023f0ce4282411183c6044408f88050a5a200a08fc111001a02bc22e852d0f8e19c440782cd03ae187420d8df281bb19d427386e70dd223cc21885890a8610bc5c8803705ba06a406e834f0529044605781e3001a16ac0f48dcd073217c420a8111023e240c29c88e4823f00340f18399024e078c0068dcd0b5607a42f8841502221f2c057c57f0a5a02bc08f419f842635a42a241318a0a1a5c2708d5c823f19c42fe40af8bce0a7c0f1800d0b5a16ac27481e91b9a0e642f88b0704a21cec247845b082a016400a8de5026201c4700811f033e02bc26b45e78bce15fc29688030a72078c00683990fcd179e2bf81270b36179c296880e824f078c0068127073307a400182b10731049e29c81268aff1a6c0f1857f08b91a6e717845d83c620140f185fd08ba204a2c1c427094d102e0af890313e227b4166829705ee0bac45b87171292084c61141cd83b20734014439989d216ac2f8851d0732102a284c5090b2210fa287c4eb09da04b2165c58b0595102e2d582510262160a1bcc4e906f2102a221c61f082e22120f1c00d03c6110c2bd85730006121c245850f0b36187c20b8e328a1f0a241d685ab1b4a1a7c0f481f90a1e02ea221c4430b5a003404381e30af615cc68782890d361b1605b84171bfd1a6e30f84d91269164e25f84da8a1f046c16344438b5a166c22d85b483c7003400181e3119a0eb4008850f06da054422181010889110e28781e3001a000c1d68011119a05441b6869b098a164c31684428d37143c0f1800d0006121c1b6862d0a1a0f240fe85050a1a0f242c58b0c8d3311bc4e0431f863e15ca347c94108c625121a3c34712f611744b9437d919a000c166829703ae131428382ab09d604b41be4677886e165a2c9c0e3021601242c945e19c6a00d22c9c0030a1a141c1bc841c8a532a6c5a2812b176513be1b98a6f158106ae67a80e4807f15cc2f08702801b00fc27785290cee00342c981ab16a612a40b1868f02ea166c2da82ef16de254423587d48d1f2624362898a835700fc29481aa801b14a42c98677001a13bc01f868f035716b40d585310c1906ae4d681ab140d14a6006803f0a521a6417c859b1a861a6c2da846b121a22fc0e0863b05de254a34dc7c70f6a070431d82ef0fad1a6629b85290cee164c277803f001a166c34789a3197e1fba347c00302c6120438f86ff0a2e058c2bc82c90ac919de33b859b0b6a19e63a48b5f13a919c633889d708d6200a33bc529007e166c33b89d7197e200a33bc59b0a5216d4338c47708ba203a32ec5730d361c0a320cd6f000117b61a088e08bc315246ae45d584ca15ea2c9c5930dda164c39245af904211bc40045938a5200fc2a38529007e17f42aec47d08c6203a2acc35d066d151e41185fd08d627fa287c5ad04e617f2277cd0f0019137666089a2896f16e42078bba889f1bd4160421b8c82086a216c0a31c89104e210859688170544215431186220c4c05d42ad8b2213bc220812d821204b212bc51f0a3a104c2ea41df916211020bbc4d7057a137a057c1e9095236442a4851f0826077a01fc0af001a00fc0bb85ad0bfa115c156845703d2000c22d85e3088210fc2ae874283bf07a42d585e0815f003401f81770b5607a400180af0ab2113c0ef85fd08ae102c12b824184821ef423588f6848311745c041df801a07a4227803f02ee156405785ab0b5a000c0ef85fd08ae1f74205825683bf003401f81771a8607a42278559015e16ac00185fd08ae102c12b88af03be090421687fb13aa1a24431442d85fe000c00685af08d61d240e0863b0f9e0c4c05d8c551235090622e842c83bf003401f81771a8617f42d580af03d2113c001855908ae102c12b88af0482077c21687fb10c6112e07a81790d3110b623b8811085a20320efc45708ba11ac0ef42ad8af6137c38f844a83bf00342d5803f02ee02bc0f4844f0006156420582570b360ab45a684df03be15ea156c2990b260ab43e7440b8322137a12bcb5302c61d1c3154241801a07a4227803f02ee15641cb85ab0006102c120800f04ae145c0b984da848301b403782d70481113e2ab83990a3d102e006803f02ee0e5c2d581e900060b0c75282c105ae0474036816902e2081c26e81bb08ae32ea01fc1e90b560b4414382831332003c01f82f1089e07720bbc177001a1f0c057c1e90b560a5c16682eb058e02bc161417782ee102c3ef8dcf12f5102e0bb8dc319821f820bbc17703c71fac2fe41778b5a07a400183970bfa16bc139817703c6202c205887301ea05e45b7894f05da))))) (q (q (q (ReplayFast.packedGroup 6 0x18041a6876f0a020e262d686c30c890dfe2fe82f1059a080422b82970c3a0bac0848103071209542ae80a9015a068c22c83bd023a132421984d7087e34341be84fb06fd157616685fd08ae080430e810902060e2417887610ede1fac069863903ce082c1458c4109ad0e262108a4b094a0cec1c483e103ca0d9c06945478aba151a22cc76708d61a1a19fc103021200a419f876084030ab410041a1852e0b0c178861d05d635140d0425583ca080c051c0a304aa35141d581b8840317f42d6867908b20c9c2ce860a83430b1c0d082008baf175c3ad436186c213cc01485970876035a23bcc410e3d0d861b08d6d07e911be347847708dd1dfe0c08179110d1d1e3a387770302221a3beca31139228bc6d98a1a8ef3105c26b4385937615444db41e1870a07842f947778fca1d1c42b47759c3a27ca3b9c9bb132a0f444d4456d932215b444d46e583fe1b923b8c82d13d6282c66f888a8edf0d7409647078e0e20b23b5c8370a9a20e2382c7050f511d9603783bf0e3d1d8e43f8a428e3f1c7c0cb84de8ec304241e24639887a18e426f475b8eb6082a3a2c0b505921d123aec9610426234a3adc91707f906c63cb85b880d301a40d88e5c8ccf27cc333894a8eb306ec27e40a5814a029c2b147578a021d4a3a7c54d13e91ce6065873886a31d3c1a889ea86ab2d6c1aa475392c228cc4c68ea1145d0d564f989cd1c2e28421a8c35106aa27223a7c35306aa26fa1f1c439094a0f741f1474d907236ac41947498f6a36ac3db4309942627d418488928e8f05ec0bc898689a705442694705904e05fc3f24333866628947088a0a8a73289c2588a0e8a6f1c1429c85371055028e05a80a305151d0e41b881f0fb620b43fc8bdf0f7110c643684308e83149c46a467b91b219ec41c44718f6e20f445b88cf08e223221d9c01b07651cfe3348c808e7b27d441c889307aa288233dc9cf13ea19ec4494713864e1c4a396c48d0e5a000238dc4c10e351cbe16985e8889f113c198472d877e0822392ce1909411c6e4fd8c788e2b185c2dc4713943a2e944f74125953e2edc0928b6c87b7224c4fa8a21107211c4515414387b61292019c14300651c1e4458a1b07aa27aa1cec39d03d51bce10a85768dd332a465a853f186d11ee37486f287532dc41d4847a8e0b20e429a882c88f7298c52c405f88f6017a380c9b5137111ee3f5847a8df72c045f1822b183d1bce6308d951535005e00b8a7c846f009400a810c8333029405a8198843b08dc10e4017802e302a0f5c1eb0e7d0ea61d48b728ddb1c6c56141e383c631d223dc6ed08f6118440a46ed904e11a450246e99b2e2a62339c7071959199e10988b88cbf319c6008515190517a633485e882630db409844678df611ac32f41a3834619cc23386668dcf2d2c07c8373165a0ff4022800117e2024405383e719dd0f065a983c10e3e344a361c47f08ce20322dbc3670b6d1b0621083e10676129234fc6b305ad11ce587847308551a6e35b86c10c3119f60068d1083b72d2c1b98bf103b60002093c1270881183e3078dc68cef1074283467186e6193a315c59f091111be23787d28c0f0dcc52545f799aa00d22f8c105020210722f7c1ab021914f6389853d100917a60af8c7c8bcf03dc2fb88408b87075c31f45b7986a0fd41808b528a630dcc286450f8c2203e42878b4a866714c470588e713090c4e18983328b5f01f436144518b4611422bfc0251d6510e62118e7a869710e41a5440780ae101a193c671140101e603c832680131694004453190aa1e840c088828a5b11fc233881087c32eec25b83e087070cfc02583828a4b116c2478c7a82ef2c940bb45098b2a109421182d50555134e2698c3489e312040b1845d09ae1bfc31544dd80e617ba23cc25504050ef6055872c855b0ab400682f105d60a5c2d582cd03d20b0c163816f1a8a389c18a80b904c60ef429282a90b6e16b422b844108b50ef6166861d08f20802156c00d0b5a0ab414b85ab059a07a416182c702de0bc417582f91c4e0c546a2819704c6003c6f383bd18f6115c26f827289b309cc2468c7a89a70dbc1ae812d02a21122156c00d0b6e115c2d5829703d20b3416182c702de2c5c278811d003a0ab2244c00d0b6511f60e9827d0415118e2a68a8288bb12045258a690f1e2eec1ae83e084ff076413f44598e2a276c23b88128817116420588fa88b311bc2e1440b88de248a1bec37d08fa39fa1bec80d08c620821bcc36d1ae90d3e1b6850c86730d9c1fe432f821600a41ae800085bb11642578dc8856b0d9c2f68d6085670acc2d742959882136a0f5c32f15522aba0f1ca99075e317a0d4c0f50fcd064e274800309b2141468381eb015d049e281867682230eac02c40dd89d217c419c8d06815f0d941bc400d801a078c057812702220db426283990b360374296890d197e1f1a088c127015e078c00681a90326178c49a8365022106a616681d70c3a13141be843d0de5064e0c9852d11d9064e4778531124d049e057800d03260db431680030a12049c21f41938326037429c852d015e00340d48365126a13720d4c19301ba14e429684dd001a02bc2f18b0b09a611120c9c0dd0a5a02bc0f1800d03260e64407852d06da20bc2a68a83104612046a58a4b1035064e06e85390a5a02bc006819306ca24d43f7419381ba14e429687ef015e) (q (ReplayFast.packedGroup 6 0x25620dec4a51c42165a089c4c50a0e0d7c2c88eb080c30144051858d1d6208dc08981bb0b16018c02880a30b1a1294758833b1caa005401383410796085c2cc802105ee03bc17884d31496046c0cd83c908ae0ab43bf806106662ee42e385c90a72144455c4113814601442c68eb1022608da0d1ce350941044e02880a30b1a12941e5859900420bdc04c80ef00c60bc4089845d07c2066c1e48027055a08843bf806102362e8c5d48ae10b9208ac29c8e3111ad046e67f85b880c309ec16e83031d2e3482028c06301460bc41668297004218740dd81cb03ae075408d852d0886018402883490bb10186166861d05e200840dd81d70146018c08d852d00c2110c2c681a3058212840b887248347028c17f85990b1a39ac250413b8036172208dc0210c3a0bc42108c0d040211142248457077e0d740cd82d502361b843f287a9102a384c413411b82361c9205ec1d50bdd018e6bb8021017a116c247813b06f6018c0d180ef046e0e7c648843513ba27bc1c5899c834702f416682f7004204ec031837b091e116c30e81bb035a0d542928c28827702f4166829703ae0aac3218318817b028c17882cd05ee0a5c01081e1017a02640818bbb0226195438e843d08620f842cc802707ba088409d81bb034606f40f381f103da15942bc81eb019618da0dec42106fe02d470f84a105fe39aa0d1c9c91116234c5058a2f0a4a26c4041838b15d904ee0518bbb059a04241f083dd0226008417880d303ce15940d180cb0cd232c2089c0a303ae0f841b286ca817b028c21086fc814735dc05182a90379028e01080a305e202f43be8113088627ec2ae801b10ce0b742e4411385e2008417b81bd01de028c2a780bd859a028c01082f7022606f407782f1052e04ec1d684c501c6304416281a11c4e079c18a80b70aca15cc1ed80bd0eca082a09dc0a3037a04ec26243198a16162c27d40a380420bdc08981bd013203bc17881090146072c0eb874306a2134c18c43518042028c0eb81bb06a2138a051c1bd0212040c01082f70226026407782f1014619dc3a18443063327ec260819b055a1dfc2788ae508ee020c00d83190b910d463be801b06a20d4c4e589cd138614ac2ff435180360e142b64319933e25ba0d1c1a30b3a15ca16ec99106062592051c2cd037a042401082f7022603bc14b82f10146142416e825509a50b763be80ef01321424334815f0196034c19f8bf31622156c21e8c39192e08ac27b88d7115a309446540a385e20424081802105ee044c0778297075a1074285843d05ba0cfc0f281b913f613040cd805f055a028c68f8318837b35dc166861d03ae06ec178802109e616b422189fb09c606f4367801b0b8a219c74b89911b762842031c35100c516b6166861d00420bdc08981d703aa072c0dd8001069a138e271877c8b3b1b142b244f3859a18740eb81bb05e20084279852d8a5a1d4a279c2f100420b3417b861d03ae0e24334815f022607540e581bb0002167426989fb0982066c279877f179916761a680cb0ead153e3a982c708de1c4c750854f0a4e392c44b456d934e33b44d4455d941e27bc4e58e67144d151e50589eb15a22892296c4e3037a323c51c89cf0eaa27d2292c75d146110c61f08d6d17750f6e139843107b514263a183890efe13c423b814f0106273c4e5893f01be2732089c7950d621c3c366874b02261dea27dc6ab0989117e505882d0e0e117c4f5446f88de20e2042c7f9106602144034431886227844f989bf1c9e27ba271c4ff16b6138c51a44f38ff2205440f88271bea20da278c77f10f6221c2de888088ef231446588d108e338246ec43c987921f92163c2c7132511be44981790cf510ee447852711150f263dc87f90f521b7441343918c2a137a1c4c993131a15b44c7434791ae352446942ad855a226a163c98d131e25bc0428976855b215c4b787771aad0a2e1b7864e80430bdc1568020814f0ff4021809107ea029c6f0402180420a2c00685ad059a075c28785c30a490a2e010828b098904ee025813a851700840eb82cd0c3a012c14b82f901320bac00685ad05e20d1c11b86430c6a043411080e701c61d8c60882c5058e389c0f38315016e159430f828b04160e443b283bf042219cc23843478042075c166861d05f20bc41b2843d06da0f8400684fb067f11dc26b42dd86ca04b2010c2ad05d60082159ce2705850a2628b857a80bb042402e812c8403142422040218402008417c865c83470a2433240b3819e1992010c5fd0566115c17882f9016613c40d18389001a00840e581d502a20b72010c5fd0566115c17882f9016613c41c4800d0042163416ec43f069a362c6a4852d136502ce2fe800d06fa151c2718759056617f422b854706fa0034010858d016610fa010c2b3059a187408185fd052e1c5c0c2845703ca0b3417c800d052e187404c833f0042068c279859708760f240fa83910cb611ac2d742b385f2003410082f10aba110c2cd85b105660d1c2378d8f05ba205c2718c990d31110e22185728abb166c10085ad0aba09cc2da455d8ae6187c25e84110945140600684d889f71fac69f4467877e11020d0c29705f20b1c6a881a086ff0dfc70f82c108b305c42dc437f9d1e1282100c2ad0bfa003416682f1040201f41758467077a16ea100c37f03aa072c0dd85fd0402115c00681510882) (ReplayFast.packedGroup 6 0xb44179830b061a0c5c15c8751005e00ec0fa81f1024a03fc1a5412581962c0c5db8c21070630f45b68be5048e014c0ae864a805f0b4415c84cb07120c5c14381ed01962edc54f8b6d024a2f94062802f02ba061a1c4c30b05a20bcc3a882b903ca0bfc1c4866506950e26065820b024a3214671874884ab0c94088c37d05a604441c485ab04aa136a1c4c2d106620a1c06582d118e90e0e1ff83a10ac631942048c8282230df4168818d070616ac0f481110d050e0e16882d307120a1c1c1438985a20b4c1c2c57b0707032c63a437f82b62e521bec2d305a2124402f8c7086f713043708809153a2ed45cb8653168d0dc613d8e0486bf0df469f41cf839e0d7c61a436b86da05bc28241cf89da073c285435f8b2230240a84355944a282c44581091059085610a8ea703490d2e37984da8563217c447836b112503a6098827f05ea025e1b882d305d219a404b8a13107224b455d89f4812f006c36b810f06aa171c17f80e9012e2b34158834b06be2aec462808310f50d7e1af87b885630ac44f743718d2e0da42f6419f9aee006c1b886690b8a12a42b5837b141e258c51a84b5033e28721bdc52f127a037c4dd4371913e23541b5c52f0d210d866bb811f06e60214334801b0b8a12a46b589d907f90d7e3fc810f0dae025c39987a886ab23d44df87f91576270a193c92111a2209c51482e912be084c515854d140a168c2e28abb0a8a12a44fd865713cd0ac6333877484ff16ac15881e909d22c5a05ec35f04e6123405e85ab04fe0ac41cc84e9058a176419340bd85d219a41aa8a83017a23121afc2e90e5619a400d8a830b8a0ecc4628a1112b212a40cf40dd8b5603746974045808a1afa06ec1e901b90d5651b88d914720ba433484e7017e259a08fc4e91b9a07a47418415023e09e42b0411f83d213a42d586a91d06256c08f81cc835f07743af81ae80bb16ac02e429b8b2a0a6c14e81df08820b0c0854351907e03d43dc43418682232a1a5c7cd109a337c48943498e8223621a0c83f112e17e446242cd8abe10e20ccc287059a0cc40cc8cdd08d90cce390844082f723443dc817b107d04ee4fd813a840317ec1008202852b065414a4327898227ec659428b820a0a2a18cc5910b2a2c5a184c45903410be60b182bd16a506160f485ab002201b41b78185040e16540d742dd925a149c49442d59242101448241c992d2193c248836f06ba0efc3758028809301240ee405d80ba096a069c1e50392080a015c02b040e034c01e8444859f063422942cd83d216ac19886831d4a325205bc0b5016e1592163cb1b0ce90b16011829b03ca0612161c55907890ace68686f7079d0ab61b38d0d079e1b241fe42ab8e6e0fd2154c08b06d508fe11f8c7a852f0d9c5a98481186a1c8c26f83011a2e0fda096c4810259098e0248d63021509760e0822e84ab0b440f486831d4a18ba120cd591b6a14f211fc8af0cf22b7c1204237882619aa0c9c72b032508a621c8370844304041a54201804235920fbc3a703ed016e021805a83c304fc261404f888a013c32041d787a219d204ccd190c52026404b864f052904b652583c0800f001c09641d5981a108452586a5015d06f66a182fc836300d417e41a188421c920b7c5910be211120a1cbbb0362292a096c5ab03d2037455e4121821a193a089c18908a504362af83e08213119453840b9927e0f444ae404b80962f3a051c81f07a21fe2031c06316a5021633886e680cf231404189c2809739e43d8846b11750086175804b0242008202ec0e30309008602582cd00ba00840f4829704b616ac161816f023a10a4392402180ba0b34025802105e213044fd82970b5607a412d82c3030a05bc1de8d450046004401282f901c603ac18a825d0172098c30d8067040209cc37480a280cf1cb4248405d810a0174178804b0b560a5c16681e90586096c0b782ff00420bdc58b8185196e164400882f90942389c6a284a90122065c2bd810900ce2642084c5cb0ed6153474c8308810b0bc402585ab052e0b340f482c304b605bc17c831501721d12033c8d7147220dc448826b0ae90176178804b0b560a5c16681e90586096c0b78b17030a32dc2c880110c3a11246a28085001d012e16782eb05f2012a028c4270285012e025805105ee1972025c05d03aa01440108109003619a402580668213017408481d501de008433482f705e20e240d087130226392c75088968213017401082cd00a2170c22d848f0bd1019e08680671485017602e81bb00a2075c01082f705e206f202ec05103aa0a5c16682f705e201743598c0d04aa04b202ec1d5004219a4028805d0b6e0eca081c01b0b89017602881d70212040c010866902be0a5c16682f70196034c5d081e50ea20d842eb8c39057610f439c8c6300b9075e0eb850e83ab0bc417b82cd004218740dd81d7037b19a41c481bd00363712025c04b1119072e11f857a837b258c4b08c8f12cd068674c873c8227117c21d852713de287419383d5106502f6507895901be2842051c891143e27cc1ea8836810b07c4159807080a30be402840639d36176a030c229113d01461758d7700a2028c14b80610862018c0eb80bc80c7008405182cd052e0144030843100c60bdc17881a103ca044c1c181bd01de1c2c01e80850886395a042c01b058e19a423787710b8e02141818ead17d2))) (q (ReplayFast.packedGroup 6 0xb433e834f0066343c17a82f3012d00ce0f482d305a209cc2468033050617a2019cd0f006500b60fa81e900760bcc2ad82d105e60ba4169867d1a1e057c334866d033e2362007c005001e00b402082d108fa04c4022cd0f0cfa00ce16982d1017a0c9a016c00f000a0b4c168802d091e116c0878cf7010e140416881e90e5d00b633e82f505a200141be82f305d21d44169800f03d200b414381ed122e0d84086815f0cd2308c5f38b0504560d02016c005001e0794168820b03b205442bd82d106fa0bcc174855f0ea20b4c0f4836101323ac40af8048801f07a400282d1001e11f4016867d05a200cc01ecd0f01d100ce16982d104e6123468785e8805b0014007867d06da193c09881e905a60b440168287007900b60f282d104160764000400f800a0b4c168800f091e116c5a2802d05a200ca016c2d308b6123c0f482d10dae021c2f4400f8cfa0bd41688005001e0bcc174875103d22cb41cf81e505a6011401682b70576082c0ec8151024e0002022c28703da2aac04c815f0cd22a846418be718ce2c1461183af0456227a016c2d1000a0bcc174875103d22cb41cf82d3066200b410580450af6078c36a815f113e1894336402d85a20bcc174875103d22cb41cf82d314922cfc59a8b3b04162d2402283af00c22b32007c2d305a2124402f896900b500160028041001d004633e86d6801f0b441798011001e003411f401188ae17f4007c2f505a61b5c304400585a2003c00282d3090233dc14d8011005a00bc02e81df1a1e042c07182c1061a0c3c0ce8779006231da016c2d1000a003c2408cf700220b4c0f381e91a1e00b403681f505660b3c174839105e619f40ce87510ef212dc024c6690cda0d02016c00f000a07a4240806280231124391858d084a0dbc162832e801f0b4c168800f002209cc246802d081a043c07380e300aa0b04187804880b700cc38d405585a207d4089804998f60034392871a8067003463d402d85a20b4c008848d04e62d1463d800d05ea1b5a008c005001e01b4168802d072e07a416b805d002100b6002800f05a2004401681f500660c8c160403385ea214a016cd0f05a2001400782d300de00440198101005a080c227830f196e1cc418680bb00da012406985d105860e5411083dd00a90126019802d05a2001400782d3005e0044227830f040216640d0848900d100ce01682d1000a003c1698011089e0c3c65b873105fe01b408580e503421664244813a805b0b44002800f002200b417f830f05a60b440d08c75001a04ea018c67d0cd100b617a82d106621bd403681e502a2157c30b8cdd09420bcc17482d103ce0b4c3a8819905d20e8c168856300610046036801103ca00bc199401182a2119c000400f800a0b4c1d282d1002216ac0f4800f058a09f41438207009207740c2802c8023001416983a505a2004413e82870066016c020802d84e6123454d82e9062e2d14016806b06522ecc294837f00ca04fc12086d680d72ff41608c57172a184c3298c1d176624dc0b48cf280b70b44019801104fa00bc02d82f504c6081a02dc323050e09f416982d105820c2402d816900d5016e08e844500461d7c103403380220a1c13e82d305a207b402d80ef006609cc2468c7b17c200342a3834903820b72019c2e900b600440f6827d0ea20bd4142827d05a60b444ec8033061e031a019c28504fa2764169828700ee00cc33e842105a203141aa83491cee0b72062cbb717de05ea019c2d100d2003462c8bb7153e30845f28b031732031401940c7878e12dc33e84c113f61bec1a040778abe0a1c1688cdd0c2e1bd438a8ccb074600c6034800d07ce00c202dc01103da09e413e82d305a20c5c02d8273091a31ec5f08b45001a1b5c09f80710a5204bc1948189057e047462b8b9501d6181417481b7183901c65bc87b880b70bd400881ed050e0b4c168805b00d60c240e48421053a03b2035c2d1098201a40068bb7153e31fc5a4812b101101a6168803c80b70a1c16982d10e2a015633e803c80230b440088208805f163418c401185a60b440088273091a31c2008c01105760adc0f28005005e016c0828101058601a402a405b85a200bc00882bb03ca157c10580490356174202ac43d078500be008802f1a1e0ae415d82b705fe0b4c16886e1062e0dec20984e1041606ec3a6800d09fa0d7a01ec15f098227ec39f402f864a0046168820905a20cc400282d3074a079c008802f04e6123462b8c3b15362da4063824b02ca00f4087818f172a044c05d805b00ea0ffc0c18afe807b2da454d812f168a148c06c8b9e8063319463f8b6d0b7629342268954805f0bcc1688011086607940d7820a80230b441988169023a00440f2820b05e60772002c2d102220c3c01781e9007a001414280710022005408e87310e75001601e811105a200bc1be803103d20c3c169805504b6001415382d105ea3a2c14e806b052a0b5c08583e280ab0b4417985ab058a047400881dd133100f6017811106460b440074031805e07a4088837d05a206541948e8a805f0444185830f06fa0b4c168825505e600bc01d8055050e0a140fd80cb00e22edc5818013002200f466b811d16922fbc0188b6c80ab0b441c2402f805e0c2c18782d104120a1c1e380cb07fe2ffc1038a9f176e01545ba80c5184201dc31e824f1a7234dc0ad8b98805f) (q (ReplayFast.packedGroup 6 0x26742f9842109522c2c433806e80db04942828d7700da04c4286406d853e021c28681bb054a03bc074806c826313a40af87010b1635dc095829903a604c409d8c83187e00340f6806f0d3a197a09dc1f903de314c006806f0b9a169a098c15f0e02017409d82d10cfa04c209dcc8305d20034098c96d04d6227a095cd77025601860068060825704ac49e813110be017431d81bb1b4a01bc75082f512d904c630c80f50fe504ae6bb80871a860a7c68782fc824f03f46cf8cf103760d3428641259aee1832090c36b010d047e484862b1aee248207fc1c1096503b637f839c815f02bc00689e9129d02be6bb895e8093108460680ed0d7a049436880ff023e1204024852f0a6a01bc13d86a509d2266c0578120823f10840ef811f00920acc0a1411f8a5e14d403781d504f503fe076811f0d7a0c7407f411f8d7a03b4092811f0c321f6a092c61910a1047e076817901ff186449740ed808e03b435e884d02f2238a076c6bd11b62dbc471406780ce21ea058c28f0d8202c415140e18376070431f8a1a81670fec44040918c92374203ec0f5110d00f603e8d430c5a121441b84850c5a008401e8071105a120440a882709ca024473480b2812312143168021007a20b4048807d1ac20b341e5807b001e12b2059c04701662ddc32740b3903e028c65c403d80fa0d3c395836d00790246242862d102a1204413807d01220a043188a828123121431680210d1a0dac02380710c760bbc3ed407d8c5a1214240882710722054231883680f700d42fb404781da00344f487be8077011c01d857b09be03846d284e91a5e0ee403d858d03da148203dc04700fa15ec26d84bd0b26085c28b403b9a1e01f401d80b300f6024414c8b0b01c301f402384db097a187a03dc07b1aee021a03dc07b00fa00ec2bf83ac80f701f4023807b041e0562059c4210c4d02b64dd87731c61028e051883680fb01f402384da814b207c4f084751351028601088f0812300840de407d8ae615ec07f841704b215946d281ed03f201f4054821480fb01f405684c880fb31040d2404d8aa219d201dcd77009a021c01d80a5007a18fa026c04d1b4a01f4059807706ee024203ec04d008e136c6d283f9081e187a026c04709b62c940e583f907fa0cec180840f0a060134215861e808f049c2bd80d5014213546bb8021050e350c121807d008e00ec1fe407d8ae601f42088b3080fb02840ec88cd024a049c26a85830af6028410e8d43050e008409280d501c20bf403e857b050e1bfa070c1250142049c2bd81f903da0a1c10e85730916115c6bb82ef031606440708087082a155c1d58487162e16642da8bfb023e01bc28a8c5e824b15ec09280a0824f028426b82bd0af6049600181f918e9047e2dd8c6d01722592050cd770141044e4b68b6f1279011e0d88046822313ac28540a1814215ca055cafd172605146cc40a18af614341a685491a1e03546d28175016e187c0558197082e104417780870076135c25182f90cfa115c03780a10b4204445b785c5085e250a088c99113062604353896e815702ac0568564821b217c234887a820b1fe445087a8819f225c181889a80fb0c444444035819e01f417583d9020a00d403f858f05ce05cc144410585d600d41ec807f06260a2203ec0cf07b201f4082810d097e0a22086c2ed019e041412f83d90c3e06d4176855b098e05cc0b88b4c820b0bac01a40cf87f20bb41778047019e15ea07bc99b06e603e40b740ed9aee1f3201ec57b03f6141472f8345007903ae43d838b10bd03a62c885030889039e013801503b903966bb89e7001a16cc2cf89d281c7196416340d980f6018a069c4a50981031e37a84de818b102c16a40bd821e042c073843e81770b4408f40a59bb6021a012c025113a193c1ef409987ae22146b340778042124c6a181d31ba635dc17d8531021e1434247845b00ee02645aa4077869a003403786f900ee14bc1e94033860600ca050c419094a3aba04cc53d0dae17ac0a9407785da1be4478899d1bba24f2037c06f12c60bb403b898f11aa026413585d5146d026603b898f0132223c19081791065026603782ef12c5025e1e8857c80df01bc31d8077131e0c0c0e38099044e025c46a409980ee35044c7409785f6223c03b869b131d006e00d85c6812b36c42a1407780421e44002406f804224a2036c06d108203dc472406d8bce06a442c406b886e0e02034c0131149019624a84c080c7008400240618b66167c02d405d9aee1a0202dcd770cfa269a02ac6d911e101264b68303127901166eb83e50af601542838dd700fe011402440559bae16440d14049894210a40e64045893e1eac02281710a750116207807f0a2d0106177821e807b0c7c1e1403b86d2021a019c54d0afa172c24b86b6805f02842a0402d83822d6a007c7b904261f6a002c005001e00b4179867d05a200f2016c02d1a1e0b4416984d9001a1234139827f0bd100b61b68d75008900ae0d68478801f19f468782d1000a003c017803305a600ec016811f00562d9c052866918ed00ee247845b19ee043c36b8b4480670b4c248805f1a1e0b4c168811f0bd100b61688005001e0b4c1be82f30412081c143828503b2047c17a809106c20ac4016855f073e04340af866907ca2a846008c83160a319c6378515012900b619682ae801f00140f4800f03e2) (ReplayFast.packedGroup 6 0x2b64b081c111b5021e04382a4815719f403740a38cfa35dc4bb402386ca0442007c023004224140dd800e804706ec010890505de008a04fc4f500d901ce03981f6813b01cc2e7407180e6174a030c0730139002e039800a809313bc64f8373007635d407b82b50921011e30c804581ea0022017ca171202260a006c919001a35dc0108919005e167c483402f804235dc2d98918802f224c2a68890801f1b5c152400980121f94010868d0009002600782fb0012207c00787a905da20542fc8152801f002400b87f90146003c08283ee801f0bbc0048017014620dc010804702a6003c022863b173620b40dd8da500dd005e41b87b90042011c00b82ef02a60a3c1818b8c802f0084023802f1072012441687a9024e201c0a28aab01de005a024c837005e20e4272804505de00fa022c7b90042011c6438152805f20dc0108047008a20b4024802f0f7201c413580ff182602e43d44049808a20b42b388370012028c3b58d20805f20dc022882d09ca159c004881f0042011c03080ef05da054c17d87a90dae04d404f82e5009220546a4841f069a127429f802e80c300841768016808b008402280610156005c176804481570bec07780f90dad018602288370012028c69380ac808b20dc00487b904d601140a9800f182601840518e1d0a8a1a5403740458f7209ac010804701561fe403082a50bba08d40a3804480c320dc0dd8da50c7e01bc030854b0a5e392a055c7b9106e002440f83d11a4e01bc05581bb157a0d341f640ab84d6198c022c2ef0f5100260108047015605440228839001220b406187a901fe02ca061c0ab01730bbc0a840098156054417780ab02a20bb400440ad892601ba004c0ab02a2011441c87b904d60c6c17f8009020a08c4054c20d111100260558151008a20e401080470f520a640048127100d0026210815b16162054030806f001220da022c0ab02a2008418b8035015a00ec6a182ef0f52041402780a9029e0bfc36b8421008a1292056c0ab02a202b4059c2ed0f7102b60558151006a20b4010804703821fe441b8755100e108473a40ab81561ee41818021008e0a3c5c688368157008402382fb0d361ea2054c7e5009e0c7204fc03d079d026e47a884d01062252039c67d00e50266721812480eb05e402340739aee0264393809b0d5e01d4039814b02f21a2a04dcd7701360bbc386409b9aee2f0c04d409985a6008437782e90131026e01086ee81332f0c386402b8ab600aa049c17b023d01b603688f0811b21844b7817f138d0226059881e80ab19f4027c7470e09012629b8060804f264c5158dd11125008e31d894a80330d4444a4017808e18640a9401594160dc450d4013802a0bec179819b002613542dc401385e60bec0cd80150906004c240801705e6066c37f80d1048602641cd82ed08ae06ec17b81d303a229cc0f585fd00a9005e17d82f70abe108c1a18017161e07a42aa401785e60bec0cd80150026090c24084830dfe0bdc2af8b2d013208f40dd82c90aca15dc065867d00de038c0ac401580260bec179819b002a110421184250e3e027c2e840158026005407781bb02ea19f417682f7154a1be415289190292236a00ac01304860bec17982c90dfe066c0ba845d12d2034437a867d05ee0bec4b48a4b05da050c077845d0d460bcc11e801503de15ec1da80490ac2018402e851f0c4a19cc376812916f500562e086a305da0bcc046811280270bec17982c90dfe066c17682f7002630342dc84bf04de1354133824512d2088c01186a080270bec17682f30dfe066c17b808901360264138867d015a120424186f90126004c11c8017002a0e6c06a819702d605a40f580e903ea0b0200bc0d5032e02a40cd84810dfe336c00b80010abe0e6c0f540178046009c085839b009e07cc05540138336135424086ff05922ec41128175048a06cc11180130046009c66d810b192a0e6c00b8c45088a0ea451189750186092412981670032177c68d40ad8136022417d82f30592066c17682f70e3e02f406a80130d8d026e04482ed05f60bcc0cd809b09021c7c06a82450366081204dc2f305f6022437f819b04e202640ba809b09060cfa04dc67d05da0bdc37c8093015a026c48c8403103d02b64ac896501721f6c46d846901ea329421e8b4e813704d40a48b9d014603d40eb88f48127018447884031279023623d8483087a02ac37c4089819a0bec17982c90dfe099c0b6808905e60bec45a819a81130bec179819702d605a4054819b011219f430182750126026c3918445002a00640f4806f01da02b2044c2f305f6066c19f82fb0dfe0b2417b82cd09aa16e404c83e70112023411d826707ea09dc16b816b087a10dc11481e5059606e20c1c021027505ee30c80ae82e7008408f41719b960ad20b7c82d01ea222a0b2c53300dd057e5e284fe82bb03ec678415b807a181a0a0c2e3028218620acc9c9143636cc51840c38432030c52241539aee05463ed862b0fa10516166837300f60fd205ec0bd088d01866bb80610fe501ee03d85e080d70cf4035413f86da073a07cc0f903b504ee70a892c80a3009c02841318da2224a095c5ab032503a60fe86e4810f08b46e8406d824a04ac6bb806d01d20d3404383730cfa217c714899c81d30bbc095408785de0d3433e82ed0532227c42f8995137627941e587731c52)))) (q (q (ReplayFast.packedGroup 6 0x49e33e89c2824b19f44b7411b8cfa273a089c67d138d044633e8860821719f444341058cfa224a080c67d107d03fe33e88e281f319f446d40f78cfa2412076c67d132103a633e88b881cf19f446c40e38cfa2342070c67d1135035e33e88d681ab19f436640cd8cfa28aa065c67d12c9032633e893e818719f444b40bd8cfa259a05cc67d129502de33e870e816b19f438440b38cfa215a053c67d10a1023e33e88c4811719f444a40898cfa213203ec67d10f501ee33e8870808f0bd433e889105d2259401080470ce901be295805a80d319f446c854d11ad0186044813a80a3108400640438532165a020c64f001900be253800c805716e40064015802a00bc4c640158056010c445801511a6112c416401580820054006404385de010400683170085013e266805a80830104445804f02f220b2027c02b009e01044458051029e192417688d280a301040b7404f92c201044458021124a100c41640419416029c2d18041131a0c0c2e484bb097201044c683030b4600844928787063a0c6c2e380c9049a018469882e30042249424a81390c31010e1b88a0a80830c5c17a898c806b2c5431d402f8f12018a00ac317092a00541768960802b0b6c00a402b80422492014c67d13e9009e33e8a38801335dc33e8980800319f40004005922603d443d400186ce035c0108005004200040178693005227ec260800906ce013c0cd8027088e2cbc22b84cf00f9009e0108001005e1a4c014804f06ce0ff40138009008602f422b89fb0042133c05940298042000401786930012009c1b380d70c9e0014034804f033600a42d582b506ce193c210811b14d2115c0158a43034212a405a80b7044605c43348b8517822ebc37c82df1a1202ba015c0211bf6010c19c402980420004017836701ae193c01380291aea0ce401080050612010c2dc869f043633fc44c40298042000401783670c9e0ce44ec842d0b7100061b380d70d5a018c00082a9004e00ac327842106120d6c0808719005216e40d0847303ca33fc05b82ab17d60b02015c69306ce035c35680630002023c1b580211ac2009c26089fb19ce0f0c01a802b183e31fc62e852509f22f8c0fd80e7149d00d64fd81ff17d6380c2a483e7072e216c03740018d261ab4004802706ce035c01080010c9e108414582fb01de040402883ad0052068405c86a5016a094406186690082314416e8c3880031ab4349836701ae27ec19c808b006a1c6403d8447088a00042c6859103ca08dc28e806f0cd2216a03dc157067100d60ab8438804f0bb414b8693006a0034010836701ae001417782cd07fa0204013807b1ac1009e0278009019603342ee8513004d033646884711189032e4c085bd130d00d6349802106ce035c0028a69006a1204177804f0196225408f813b11c6324c42640cb8d2629a424083670c9e03bc22b8421019a032c4c98649004d0336468889b0c1e20fa065c6931cee17744c68da70c7d030e077861912ce02bc4978e2d112d02e649288d3146628944c68c9311161864053c2ef12c102966a0822705c102262a68674808b14bc02d400d9aee19f400682fb0089021e0e0815e80ef0d341a9812d00b5011600688cb008a257450f802112320a3c5c6830305ea260a022c2ef001b003433e8d77001100be14b84810559003633e8d77011222044c1817916de257417680771436011401089191102003402d802f11960a5c72189e080ef011401089191102003402d802f00ee232c14b80e11b3e278203bc00d008a374c02d4045804224640448983110203d40bc8b6f12ba01dc053400d811235dc0228087130605e405282ed001902965b7895c801b35dc022800d1436021c05280f51b5e232a03bcd571389003604380a501ea369c0448d77008a021c4c18179014a03d40068077138a18644ae814f0106029e17688ca80ef0dcc5a5861100ee029a052c0211aee011448c400d9aee00840068087004207846bb83a50cfa029468289e0810f35dc44080458b3611fc2da402f9aee0224017867d130500be017867d142d00be010867d1102022401780b912ba246417688cb008a021a05cc02101721ae442140b98cfa1a6c44040b19bc6016a044c2d30cfa008448c80b112ba0a3c04440b185da02c46878a208163232c2b3877b004224640588a1b143e02ec03780df05d22572058c1c1191e18ec037871112b9028633e89dc813f19f44c940998a4e0592042c63b015d01b633e800880bb259c2a6896480b735dc33e80a100b6217c02e82ef1279017602d885f053e0bec44f863b038201b202dc047127a016c176889e80b7016c4b6809f00ba03fc061405b85e223c417a885f05e6227c02d899d013213d4066405b85e6227c17888f1017224f406582f111e202e449e82f510be26ec0428995016226a4337805a81630bc447880b9016224f2042cdf7010902e605c80cd85e201b205cc2f111e2027c02e82f3113e041c38885f4813f027c174802111e202e401d812501aa227c0e080cd10be011415240d585da027a05cc96d1356033442f80b9135212bc068c17f09a10336177809f813e350c44f409f804224f404f88f10197321c09240b9814202e41778d43113e032c09281c10db102e605c80cb89ea030e14f806c8173217c6a1889f024a390c36d899c816702bc443807d0292285a03ec07d023d) (q (ReplayFast.packedGroup 6 0x8407c400f80420684042800f023e029417780d701f1029608f808902fe0312007c1a1010a03940b7800f051e18ec08e80a501d1047631d828f023a33ac0528210823b029404740e5810a039417780b9035602ba072c1a1010a003c0ca80e500f602840bf85a3096204742e241959c52080c085416f801e0654176808502de0bec0d740858342008404280f703a603a417680b905f6085a0e9c085004203dc01d8015001e021a042c1a1001e008404281d3039703e4181803b039603ec03641d385de074a0d2ccdf00d9068601080ff014602160ca800f8042003c07f80a304120022007c34d00420684177808501ee0bec07480b903ea003c28640858342021401082ef01f20c0c2ea831a81f70c0c5b786b50b9205d453f811e810b068417d81a1034a0bbc10c821b01f600ec04240fb802a01b407d8dae84370bbc31d80c2843306841a681bb0a1a005417781c1019e15cc2a48d23011d06960d28c31011d0696177834d043206ec0e081a4843318ec0d5cc31028d06866a1821903560d3410d81a1036e2c2404741a18042086c03a81a1040506ae10c803b002a0d5c6a1802100da00440d5803b002a3414152845702ee06c20d5c1ab0111086e010811f0216038c7218d9f002a06ec28642199a860084074807b037a03da10bc69b00f508565688146840f081c05741a181fa0682107c6d300d9082e664802684132aec036420782fe029a102c4a9005507562c881d50b52189a006c1d91c6a0032101cc3100f9080601081cc806b00d418e41ff8382038a0fdc2a30b0202541068e9d1111076e25481da82db2d6c013404d804e022c0b6804d1cc905c6010817083eb321c00a40df81be02aa0e5c1cd011616040fa8026834f029c07e80b8832b0574036418d801205245ab808e818b047c0a180c51c2105c673b813a82cb01fc0ec412f8382072a08ece3b0641043e01080fe81b300840a140bb8d4e009a030ce05011d0076028802b03b210fc0eb8dea800b008400e800500c50166030808a800b00140b282e90c3202da00fc0e901161b4c061401d85ea16fc16c8021000a043c5a14005800a0bd40108d7700210016687800509b616fc002806d004203bc16882f5003a111402881fb18e500760ca8005034e007c0c685bf00da03bc16882f5004200740fd802a803b16fc0368d79023a0074031400581de069c16882f50b7e01b40028195031a34742238441003e16342c88059025d00162df806d05a20bd401080050b46036425480bb05e601b40b880f5002e17120b8c09b15f902ee07785bf05a2069c17a80d909be07fc222834d004205c432680bb002a077406082f3003107fe21b88ab06020fdc330811083f712d400241a783f603bc22480510b2216342df8723090233dc0108163031a01640368171025e0eec26b84a9034e360c20b81fd8a3602aa0fdc4810656137a0fcc5a3096a17140fbc54d004d07ce0f983ed036107d600a84e509fe2e3405641f382be04a40458af5011107c607781ef80a21102037c0ab00de00520f6c129020e1aea0d4c4b103be371a0c5c1290076005403b818a8177073404582e900c3018405d402f80a200ba03ac08900ea06a40f6813a835306a403a808883db07342ee808a83d707340458089023e05fc0f585dd027507ae044817f0351016e1db805a83cf0e9c02d41e58762016a0f1c46900b507861c5805a83bf118402d41dd8a6a016a006c4a10019076e251800c83b3129400641d7897a00320eac4290019003e6bb800e809335dc02441219aee04820e9c08900da337c0a141d181ee047c6188142839f1194599412b825602aa021c4e90b56010a0e6c2f301fe0bec044806d02f22dbc17680f8839738140a140bb832e009c05d81ca836739941178e7d002a06ec6d280aa817703e401381cd01fe065c0b280bb036507366e283030b022e320e5c0611cfa02aa0e4cc9f0155040e01d80dd033205ac08140918252044c0888125011a02420dec44b00d906e60108088836f04040bf80e080e3336403841b586a6016a0d9ce650029035600a80d5016e321c0b241b18252070435d41af81ca028c67c807a833b352401340ed811a044c09384b109a1035e6dd81428197100c0364027804e00840ce4047895212d4015403582f201b2013c0d7008e03b401a802704d606bc6a080ca835f06bc17787a4835f035c02380ed006a009c03681790bb906b60838014806b00d43d2804701da01b40d5c17903531754190419f83820a94739815e833b011c0cf80ed0f4a19d434d819c834b143400a419f85f600d606b819f008e03b4181831b004200d433a41a386c600520d0c17f0121067e17780ca833b0bb406540158cfa005202ec67d00b9001633e8004801f19f400740ad8cfa02b204dc67d0135066633e8932803319f400c40178cfa005a046c67d0119019e33e8066821b19f408640cf8cfa033a075c67d01d5065e33e8c50832719f474341918cfa0d420c7c67d1b59062e33e8bca831319f41a341878cfa1d3a098c67d0261061633e873482f719f437c41718cfa1b520b7c67d1d5905b633e892a82d719f474b41698cfa24520b3c67d0e95059633e86f082b719f43b641598cfa1da20a9c67d0f31054633e8728829319f450941478cfa25620a2c67d1409050e33e8912827319f4497412d8cfa261a094c67d11e9) (ReplayFast.packedGroup 6 0x4012806d0066022c047801903c60a8c6c98451040900ce002806d005a005401980b30d1203fa019c015004e1394036802d00160004012803f00fa022408681c108a200ca01fc03f010500b602b802d0401015e01382ef005a0054010819707260162016c06b00ae002c000802705f60054177829f004a002c0168147018602b405781df08a20144459891e805b0c0c0168c8700c100b6181800b00a2247c1a6802d011e00446c4406b80d60bec02b830303ea023c2d18d4104ca009c2bd8ab501cd01ae00582fb05de030c03d806b07ea0ff40aa815709b60c04222407b85de015c0058001002a02f40c2805d1c9501ae00582ef002a0bec14f80c3015a05dc1ba800100d639d202bc2fb05de001409c828f002a39840704047801204b43238b32805706d40ce402580560bec012402b802a0094177802b008e070402b807b0cb2079c0af407b8016051c0e0838700e602bc73b8a830cb216342c885490a2207f2039c00b0902067a02bc04703ea00aa023c005004a0bbc00580cf011e01062d180470b9100ae010802500da050c2d182ef01f2001407d80fe804b01046a1804105da01ec0398021039a02d406580bd028e168c012805d0b8d009600a809701e6002c17f8305060e015c0f4806d01ea042415182a514a2024c14681c3080e2d3450c802b00a2075c3178d4f089200940ec40c782820c7205ac2ed00fa041405380a98b460c0c0344073800a0bb4059813901960802020c07b002a001400580d3008201cc04e80090166027c092802101fe041c0e080330cc615a46a6409d80420bfc00a8099020a0224181826b014e02a412e409980da020e0bc85dd089604ea039c0050082034c17f801500160384067808f01ce040418283070532025c010808b01e6015c0f48b4d00da006408b817902120a94528813301c6070c2038457018e28640f7405780ae02ac04c838f071a0272020c0d300f6001400a804101c20c141838021000a040435d80e10ace022c0398083016a1aec02b83f303e6100426e4083800a002c03b80798022038c0db84d080e70014005808f02be00cc03b80e3036e12aa020c0d300f60054005804100fa04440108089038200cc1508087143212d4353829305220fac6f4813716a1010603d8015008201cc010807880e701ec0698005024a0c1c1828015001601cc0ba808d02c600840f381ec80e70054002800b024e04941908269004207b409481b100e635340194041802a00140058af500ee0d3404180d301ae052c0a7816101de01046668135025a05140578305064209a46a682eb00e6041c0f540d7800a0152069c07b018b028c0028015001602fc00480b3024a168c7028d3d0106172409684a900ee00bc1e583f0817f0054005803500fa381401080511cee0222051c00501c200d408040a18016028c0a48e050141028e002800b16ae002470280511cee043a050c05102e101ee051807b014102e6002802101fe0c0c07c40b5822a01b2051c0a300f6005405a80e7020e060a05ac0a30dc6009a052c19d0029028e03d800b000200540ee81e7014200840c1819302bd028600a85730e0615241e58d21004d01ee0058001002a0014176807b03ba350c098409d8cb206fc0e1809701e6027203dc2ed00f6009c6a186e3017902560058e6b005501ee0028021039a01ec03fc0cb016501ee181817b070e01ec055800b00fe01b400980f080ff0014176826103d20c5428f8d4304a101ee176800b00020784075814701b2001434d800880c712440f74005800a018a033c04f00ce0fca032c149009e0332031c00b00ca014403180d3005d018e03f806280cb0b440b4806500c6000c63f4079825206c40af403380a239d200dc0510019004607184b1011d002e0058021000a074400882e900150046008801b015e02e401981a704290046019829f00221862034cab5004d00e605580450d2100ce17a800a805304ec00fc1930c75006e002800a801f02ac0188d148017003c0058183003e006c007800b031e186417680bc803f003c00d800b020a060c07381bd013d002e014801f001e006c01480690016006c01080748017009c019854d01fa0a9403d8303060a02d46d18e2901e6294404a85850072150419a8079001634c43108b370b02053409e85c4812f09b40be832080f7171c2c08da28067009c0538017060600cc052857c80d3003c00d82ed00d2040400b8e5280d30084014802703ee006c03a80fd03f500a6013800f030e00a417680a10b46028c074826b0b8e06cc17f80a8805302e401080a3003601ec34d80f6803f006c05981a50011006e010802700d2006c00f82fb0d75007e04b8029002a01a4177835700da05740e6801e812f01a417d80e8805300a405f806905de006c04b81290192059c35d803303aa00346eb81d8812f153406283030afa025c052c0a50b95031617782fb018502fe17780a30272008410780fe80d30bbc034801b024a00a409c80270a9a084c66285450aa602961e581da80d30bbc014800f04d60c6c18180a480370bec01380c50052006c03480bf09ca068a05fc0c50052153405f406981be009a00dc02705de003c067806900360314074802101160a3c1b1808f002a106c2d184e50b1103161778139001e00a417d80c3014b09ac02e856e8053003c0c1800f00520bbc10780bc810b))) (q (q (ReplayFast.packedGroup 6 0x56008800b193e007400a800b011e004400080ab03c213bc22b8450803b004400cc04900150056009801505de026408240158022002c00b801503761a140558e4d004d005e0058001002201140e4401584d60044005823501022d72009c0110016004c0a385a3096a171402e816b0e56040a009c0050022002c181867f02b6050c0c680c7024201f2008c011003a12d420f85a30042001400c801305de005c01280151c0a19fc24c849b060e033c07c80ad054a114422a80db003d0076010801900260bbc0088017002a01ec0478147028604bc31d4013803a006400884b5002600a410586ba8053004400e8d4d0a9215cc016401f80a607046d7815f0542048c01b8335052201c408c401d802e0074182830700320054008801300160564093808f00fa00840a181c101e6021c33182a106b201dc1348587052205a41e68498803b006400880171c0a02fc047401984020bb417d801100323814023814680330bb400b801100f602ec0174011803e350c0058019002e004c036801d0052012c071801119f90076240801c8053002c0288019005201b41778017002a39dc01581750302058c01080348057005c5b780848053007c0058051002e00640098015005211240b180ef02ea0c84132802b1cee00cc0a781b88067008404d402b8032002c5a984a9011e168c31885c48053001403c80150016014473b80210016014400c80170026005404480350286026c0848dd1007a07c200fc01f005200cc016800500f100a600f801700da00ac014803f01c636ec047403f803e01b40158029007e1b7c00b403f802e1ad40664029803e002c028801900da00ac17785fb002a120461a802106ba035419b80290016014400b83031b561a94055402b85de006400a80c30056008403980f88057051c0e780ae803f00ac00f8017060600cc0a280cd0b4601a2019c00b0032014461a835d0026006a015c01f05da002c0288019002602bc61a835d0035007e176801f028e0174541401f802e0c0c0368cfb002d006601f8013003e006469e81268033006402b401f80820bbc00c801505f600840268013003e032200cc02b002a07740098019023600846a181b08033005400c803300b6008417d81ff023d016e01982ef002a00ac27c803f05f6008402783f3028e023c0a1822b038d00ce00a802b03ba006402080331a860192020c03f002a006400b800b021605142d18e0500421724028811f0d3606641768034807f005400c8041007e0bbc02d803300ae038c0e0817280b7001401f82ef0032004c0938113011a018202bc015009b06d40b6404185da00fe00b807b00320c0c02780ae805f005c0098303019100ae00a819d00560bb40178013002e00540da81270cfe0322015c0210026005401581ec806b00fc08f4033802a06d40098066805f002c0288019123e0d34052401f8026005409481b10c75006600c8d43003e00bc05c8015000a033c0098017060600cc064402f803e008400a800b006a050c0e68e05004e065c0268e65015615242d581e90a3e095c311802e806b00d400980150082049c0da8015010e0bec04740418082002a01ac01f0042006400b8057008e00d40534057802e004c0c581ca808f005c009869b02f6031200fc02105de005c00f8074806706d4043401f802a007c00581ad00de178c73b401f85da0bbc00980150d76028c0da82ff03120a6400582ed003201bc2f186a504be0b9a00cc01905da0bbc010802d0116064400f402d802e005404e80a0803f004c00a80e70d7607740da86508033008400c801f002e0054045813b03ba15c200fc019002e004c016801f0d761b7c08d401f802a007c00a81b5002e01b401281dd0ae2023c0f1805a805b004c00a80c3019206140da80c08033073417d8017016a005c00980150d3603240c2802a802f001400b82ed0272008407f807f05f6005e00a800501c2005c17781390042321c07f40178042001407080ff002a070400580050166004c0928233041a39dc002800b001216540288e051c7e015a009c025000a002c00080130032005c004864708a1005e00b802d008e01f40198100808f005c0058013003205a40008047006606a40714033804200cc0058013003205a40008025002a0704083815f054207946c9404781a2051200bc02d05da005c023807b00d60c0c053407b8606051a035c2ed008e005c005801300020c0c0d480ae808f002c009801902d2000401280050012191c0e2401785da00b401080330032004c02b831d002e081c33f807c80330084005801905da00cc02880130002005401f804700c239dc047406183be3842023c015001600b40098051000a00641768033007e39dc0db403f801639dc0714033802600b40058001000a047c04480ff0352050a00cc005005a004c0058001003202bc0cc8139028e081c0584019800a002c009800100320c0c0234019800a00b400980950b46002403e8cf90289005e18e80c7040d004e00c8017002500661008018802f00cc016801905da00fc1768057016a07e434d8146802700640058021039a004c019802d05da005401780270796348402e80cb002d015e0028009016617e409c403f800a04c2009c01309be12a400c82ed004a115c0368021039a05ec07a86190546364c0a340138032004c00540339a860066010802d0016) (ReplayFast.packedGroup 4 0x2a40a940078022002c000837900020014248805f05f601540cd8bc880070bec000c0210022001400580030012001c0928001001a027c00b8027193e02ac2d281e10a96139c28c400d80220014001800700320492003c0050006002c004815100220fa4003803b024204b400f800d009d001e0138003000a027c00580090b46390435382048007000c00880130076001c080802b0209000e00880130076002c00180510bca005404580e70196030c0218038802b0044009803b0131004e0018015001a004c0a1804f023d004e0018015001a002c03180150006004400580ef054a06ec011801b00150036005801111d213ac00d4007804e000c006800b002201440ec83cb000e004a006c2ef0016000c0288011001a2cb40778165024206ec1528058801b002c0018051001a0056008800b0006014401381d90796327c009ce310155000e008800b002a004c001801d0242007e008803b000a03b400f8024803b005400e8029005707dc7294029829202ec08d4013802a007400f80ab0b42004c0148149096a00c42e240298062392a009c013002200ec0b482ef00520514068807c8053004c008803b05de005400e801f000a002c0128113012202340888e0701de018422b8632804b02ac6d98026803f0044005872b01b9007604780bb0d75)) (q (ReplayFast.packedGroup 1 0x440008009027e0bb401d800d017a01742b58045025500360008007039a004401d8303180a36940074009800200141768011000e00ec0a8815b016e) (ReplayFast.packedGroup 0 0x1aee008400081cd000a0bb40038139000601fa003c0070016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23371 : (runProg 6 (evenMask 217) (s23371,get4 s23371 0) p23371).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3962 := (m.poolC true [55] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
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
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h40 h46 h54 h58 h61 h63 h64 h76 h77 h84 h91 h94 h104 h107 h110 h116 h117 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u27 := (R u91 Z1341 91)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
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
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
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
  have good : Claims4 f s23371 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4862 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z1017 84),(R (R Z5798 u107 107) u117 117),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u7 Z1990 7),(R Z7596 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3445⟩,⟨⟨Z247,Z5034,Z247,Z247⟩,⟨(R u84 Z1221 84),(R (R Z6813 u40 40) u104 104),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2279,(R Z7767 u28 28),Z2279,Z2279⟩,(R Z4030 u76 76)⟩,⟨⟨Z473,(R Z5378 u117 117),Z473,Z473⟩,⟨Z1556,(R Z6998 u28 28),Z1556,Z1556⟩,(R (R (R Z2586 u54 54) u58 58) u178 178),Z4400⟩,⟨⟨Z777,(R Z5623 u107 107),Z777,Z777⟩,⟨Z1762,(R (R Z7297 u28 28) u77 77),Z1762,Z1762⟩,(R u57 Z2941 57),Z4666⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4883 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1074 u117 117),Z5835,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u121 Z2115 121),(R (R Z7650 u28 28) u116 116),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3524⟩,⟨⟨(R u71 Z319 71),Z5258,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z6847 u28 28),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R Z2344 u77 77) u110 110) u125 125),(R (R (R Z7825 u40 40) u104 104) u116 116),(R (R (R Z2344 u77 77) u110 110) u125 125),(R (R (R Z2344 u77 77) u110 110) u125 125)⟩,Z4092⟩,⟨⟨Z548,Z5401,Z548,Z548⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z7067 u77 77),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,(R Z2663 u116 116),(R Z4456 u117 117)⟩,⟨⟨(R Z810 u76 76),(R Z5674 u107 107),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z1816 u107 107),(R (R Z7397 u77 77) u116 116),(R Z1816 u107 107),(R Z1816 u107 107)⟩,(R u63 (R u57 Z3029 57) 63),(R Z4745 u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4940,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u94 Z1116 94),Z6720,(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨(R (R Z2185 u110 110) u122 122),Z7699,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3666⟩,⟨⟨(R u7 Z336 7),(R (R Z5281 u107 107) u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u91 Z1388 91),Z6878,(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R (R Z2448 u107 107) u127 127),Z4216⟩,⟨⟨Z653,(R Z5542 u107 107),Z653,Z653⟩,⟨(R u65 Z1698 65),(R Z7131 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R (R Z2740 u54 54) u61 61) u181 181),Z4524⟩,⟨⟨Z882,(R Z5718 u107 107),Z882,Z882⟩,⟨(R (R Z1865 u104 104) u116 116),Z7460,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,(R (R (R Z3123 u116 116) u122 122) u128 128),(R Z4791 u76 76)⟩⟩,⟨⟨⟨Z141,Z5010,Z141,Z141⟩,⟨(R u71 Z1172 71),Z6761,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2247,(R Z7750 u28 28),Z2247,Z2247⟩,(R Z3998 u76 76)⟩,⟨⟨(R u1 Z405 1),(R Z5348 u117 117),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z6937,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,Z2507,Z4294⟩,⟨⟨(R u7 Z719 7),Z5575,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1743,Z7232,Z1743,Z1743⟩,(R (R Z2875 u117 117) u127 127),(R Z4598 u107 107)⟩,⟨⟨(R Z940 u20 20),Z5766,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1920 u117 117),(R Z7527 u28 28),(R Z1920 u117 117),(R Z1920 u117 117)⟩,Z3357,(R Z4831 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4868 u76 76) u107 107),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5804 u107 107),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u7 Z1996 7),Z7612,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3471⟩,⟨⟨Z289,(R Z5043 u117 117),Z289,Z289⟩,⟨(R u84 Z1227 84),(R Z6819 u28 28),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R Z2289 u107 107),(R (R Z7787 u40 40) u104 104),(R Z2289 u107 107),(R Z2289 u107 107)⟩,(R Z4042 u76 76)⟩,⟨⟨Z486,(R Z5383 u107 107),Z486,Z486⟩,⟨(R Z1574 u27 27),(R (R Z7017 u40 40) u104 104),(R Z1574 u27 27),(R Z1574 u27 27)⟩,(R (R Z2610 u116 116) u122 122),Z4413⟩,⟨⟨Z787,Z5638,Z787,Z787⟩,⟨Z1771,(R Z7337 u77 77),Z1771,Z1771⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z4688⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4889 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1079,(R Z5848 u117 117),Z1079,Z1079⟩,⟨(R u121 Z2128 121),Z7663,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3559⟩,⟨⟨(R u71 Z324 71),Z5263,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u94 Z1331 94),(R (R Z6858 u40 40) u104 104),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2401,Z7837,Z2401,Z2401⟩,Z4104⟩,⟨⟨Z555,Z5410,Z555,Z555⟩,⟨Z1640,(R Z7072 u28 28),Z1640,Z1640⟩,Z2668,Z4464⟩,⟨⟨(R u1 Z828 1),Z5685,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1822,Z7425,Z1822,Z1822⟩,(R u121 (R u91 Z3048 91) 121),(R Z4749 u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4948 u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1135 7),(R Z6738 u28 28),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2194,Z7717,Z2194,Z2194⟩,Z3800⟩,⟨⟨(R u7 Z342 7),Z5289,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u91 Z1392 91),(R Z6891 u28 28),(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R (R Z2453 u107 107) u127 127),(R Z4240 u117 117)⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5548,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u65 Z1704 65),(R (R Z7135 u28 28) u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2825,Z4544⟩,⟨⟨(R u84 Z891 84),Z5741,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R Z1870 u104 104) u116 116),(R (R Z7479 u40 40) u104 104),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R (R Z4795 u76 76) u117 117)⟩⟩,⟨⟨⟨(R Z166 u20 20),Z5015,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1196,(R Z6773 u77 77),Z1196,Z1196⟩,⟨Z2251,(R (R (R Z7754 u28 28) u40 40) u104 104),Z2251,Z2251⟩,(R Z4008 u76 76)⟩,⟨⟨(R u65 Z427 65),Z5356,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u126 (R u94 Z1530 94) 126),(R Z6957 u116 116),(R u126 (R u94 Z1530 94) 126),(R u126 (R u94 Z1530 94) 126)⟩,(R u121 Z2535 121),Z4303⟩,⟨⟨(R u71 Z736 71),(R Z5589 u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1750,(R Z7253 u28 28),Z1750,Z1750⟩,Z2885,(R Z4613 u107 107)⟩,⟨⟨(R u91 (R u84 Z952 84) 91),(R Z5775 u117 117),(R u91 (R u84 Z952 84) 91),(R u91 (R u84 Z952 84) 91)⟩,⟨Z1924,Z7533,Z1924,Z1924⟩,Z3378,(R (R Z4840 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4872 u76 76) u107 107) u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1030,(R (R Z5812 u107 107) u117 117),Z1030,Z1030⟩,⟨(R u71 Z2019 71),Z7627,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3500⟩,⟨⟨Z294,(R Z5052 u117 117),Z294,Z294⟩,⟨(R u57 Z1244 57),(R (R Z6834 u40 40) u104 104),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2293 u76 76) u107 107),Z7799,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,Z4060⟩,⟨⟨(R Z490 u76 76),(R Z5387 u107 107),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u91 Z1590 91),(R Z7036 u116 116),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2619,Z4422⟩,⟨⟨Z799,(R Z5648 u117 117),Z799,Z799⟩,⟨Z1788,(R (R Z7356 u28 28) u77 77),Z1788,Z1788⟩,(R u121 Z2961 121),Z4704⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4895 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z5858 u117 117),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R Z7673 u40 40) u104 104),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3613⟩,⟨⟨(R u71 Z328 71),Z5270,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u91 Z1373 91),Z6866,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u63 Z2407 63),(R (R (R Z7848 u40 40) u104 104) u116 116),(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z4116⟩,⟨⟨Z564,Z5522,Z564,Z564⟩,⟨(R Z1657 u128 128),Z7081,(R Z1657 u128 128),(R Z1657 u128 128)⟩,Z2674,(R Z4480 u107 107)⟩,⟨⟨(R u65 Z847 65),Z5696,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1832,(R Z7446 u28 28),Z1832,Z1832⟩,(R (R (R Z3092 u58 58) u64 64) u188 188),(R Z4777 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4977,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1143 7),Z6745,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2210 u171 171),Z7727,(R Z2210 u171 171),(R Z2210 u171 171)⟩,Z3866⟩,⟨⟨(R u71 Z365 71),Z5296,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u91 (R u84 Z1425 84) 91),Z6911,(R u91 (R u84 Z1425 84) 91),(R u91 (R u84 Z1425 84) 91)⟩,(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),Z4264⟩,⟨⟨Z689,(R Z5553 u107 107),Z689,Z689⟩,⟨Z1723,(R (R (R Z7165 u40 40) u104 104) u116 116),Z1723,Z1723⟩,(R u63 Z2836 63),Z4567⟩,⟨⟨(R u84 Z902 84),(R Z5753 u107 107),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1879,Z7503,Z1879,Z1879⟩,Z3322,(R (R Z4817 u76 76) u107 107)⟩⟩,⟨⟨⟨(R Z189 u76 76),Z5019,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1205 u20 20),(R (R Z6788 u40 40) u104 104),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2255,(R (R (R Z7759 u28 28) u40 40) u104 104),Z2255,Z2255⟩,(R (R Z4015 u76 76) u107 107)⟩,⟨⟨Z443,Z5361,Z443,Z443⟩,⟨(R u126 (R u94 Z1539 94) 126),(R Z6980 u116 116),(R u126 (R u94 Z1539 94) 126),(R u126 (R u94 Z1539 94) 126)⟩,(R u121 Z2548 121),Z4308⟩,⟨⟨(R u71 Z749 71),(R Z5608 u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1754,(R (R Z7267 u40 40) u104 104),Z1754,Z1754⟩,(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),Z4628⟩,⟨⟨(R u84 Z999 84),(R Z5783 u117 117),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z7561,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,Z3386,(R Z4846 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4877 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1049,(R Z5824 u117 117),Z1049,Z1049⟩,⟨Z2083,Z7642,Z2083,Z2083⟩,Z3517⟩,⟨⟨Z298,Z5237,Z298,Z298⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R (R Z6843 u28 28) u40 40) u104 104),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R Z7818 u40 40) u104 104),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z4080⟩,⟨⟨(R Z514 u27 27),Z5395,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1614,(R Z7053 u77 77),Z1614,Z1614⟩,(R Z2634 u179 179),(R Z4434 u107 107)⟩,⟨⟨(R Z806 u76 76),Z5665,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1797,(R (R (R Z7360 u28 28) u77 77) u116 116),Z1797,Z1797⟩,Z3018,Z4724⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4901 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u94 Z1104 94),(R Z5869 u117 117),(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨Z2166,(R Z7687 u116 116),Z2166,Z2166⟩,Z3649⟩,⟨⟨(R u71 Z332 71),Z5275,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u91 Z1384 91),Z6873,(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u63 Z2418 63),Z4208⟩,⟨⟨Z621,Z5526,Z621,Z621⟩,⟨(R u65 Z1689 65),Z7117,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2683,Z4496⟩,⟨⟨Z859,(R Z5702 u117 117),Z859,Z859⟩,⟨Z1846,Z7454,Z1846,Z1846⟩,Z3107,(R Z4782 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4992,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1165 71),Z6757,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2243,(R (R Z7739 u28 28) u116 116),Z2243,Z2243⟩,(R Z3982 u76 76)⟩,⟨⟨(R u1 Z389 1),Z5310,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1438 84),(R Z6926 u77 77),(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R (R Z2503 u110 110) u128 128),(R Z4278 u107 107)⟩,⟨⟨(R (R Z700 u77 77) u110 110),(R Z5557 u107 107),(R (R Z700 u77 77) u110 110),(R (R Z700 u77 77) u110 110)⟩,⟨Z1731,(R Z7192 u28 28),Z1731,Z1731⟩,Z2858,Z4582⟩,⟨⟨(R u84 Z906 84),(R (R Z5757 u107 107) u117 117),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1899,Z7511,Z1899,Z1899⟩,Z3328,(R Z4823 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5026 u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1213 84),Z6795,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2259,(R Z7763 u28 28),Z2259,Z2259⟩,(R Z4023 u76 76)⟩,⟨⟨Z454,Z5374,Z454,Z454⟩,⟨(R u126 (R u94 Z1545 94) 126),Z6991,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,Z2576,Z4384⟩,⟨⟨Z770,(R Z5617 u107 107),Z770,Z770⟩,⟨Z1758,Z7287,Z1758,Z1758⟩,(R (R (R Z2929 u104 104) u116 116) u128 128),Z4642⟩,⟨⟨(R u84 Z1007 84),(R Z5793 u107 107),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R (R Z1974 u104 104) u110 110) u118 118),Z7587,(R (R (R Z1974 u104 104) u110 110) u118 118),(R (R (R Z1974 u104 104) u110 110) u118 118)⟩,Z3425,(R Z4857 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4863 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5799 u107 107),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u7 Z1992 7),(R (R Z7600 u40 40) u104 104),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3446⟩,⟨⟨Z267,Z5036,Z267,Z267⟩,⟨Z1223,(R Z6816 u116 116),Z1223,Z1223⟩,⟨Z2280,(R (R Z7768 u28 28) u116 116),Z2280,Z2280⟩,(R Z4032 u76 76)⟩,⟨⟨Z476,Z5379,Z476,Z476⟩,⟨(R u63 Z1557 63),(R (R Z6999 u28 28) u116 116),(R u63 Z1557 63),(R u63 Z1557 63)⟩,Z2596,Z4404⟩,⟨⟨Z779,Z5630,Z779,Z779⟩,⟨Z1763,(R Z7301 u77 77),Z1763,Z1763⟩,(R u57 Z2945 57),Z4668⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4884 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1075 u117 117),(R Z5839 u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u121 Z2117 121),(R Z7651 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3545⟩,⟨⟨(R u71 Z320 71),(R Z5259 u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z6849,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R Z2345 u77 77) u110 110) u125 125),Z7827,(R (R (R Z2345 u77 77) u110 110) u125 125),(R (R (R Z2345 u77 77) u110 110) u125 125)⟩,Z4096⟩,⟨⟨Z550,Z5403,Z550,Z550⟩,⟨(R u94 Z1634 94),Z7068,(R u94 Z1634 94),(R u94 Z1634 94)⟩,(R Z2664 u116 116),Z4460⟩,⟨⟨(R u1 Z814 1),(R Z5675 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1817 u107 107),Z7402,(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u63 (R u57 Z3030 57) 63),(R Z4746 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4944,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u94 Z1119 94),Z6725,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R Z2186 u122 122),Z7701,(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3668⟩,⟨⟨(R u7 Z337 7),(R Z5282 u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u91 Z1389 91),(R Z6883 u116 116),(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R Z2449 u107 107),(R Z4220 u107 107)⟩,⟨⟨Z654,Z5543,Z654,Z654⟩,⟨(R u65 Z1700 65),(R (R (R Z7132 u28 28) u40 40) u104 104),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R (R Z2741 u54 54) u61 61) u181 181),Z4528⟩,⟨⟨Z884,(R Z5723 u107 107),Z884,Z884⟩,⟨(R (R Z1867 u104 104) u116 116),(R (R Z7469 u40 40) u104 104),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,(R u63 Z3231 63),(R Z4792 u76 76)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z5012 u107 107),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u71 Z1175 71),(R Z6762 u116 116),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2248,(R Z7751 u28 28),Z2248,Z2248⟩,(R Z4000 u76 76)⟩,⟨⟨(R u65 Z415 65),Z5350,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z6940,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,(R u57 Z2509 57),Z4296⟩,⟨⟨(R u7 Z720 7),Z5579,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1744,Z7247,Z1744,Z1744⟩,(R Z2876 u127 127),(R Z4600 u107 107)⟩,⟨⟨(R (R Z942 u20 20) u27 27),Z5768,(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨(R Z1921 u117 117),(R Z7528 u28 28),(R Z1921 u117 117),(R Z1921 u117 117)⟩,Z3359,(R Z4832 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4869 u76 76) u107 107),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5805 u107 107),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u7 Z1997 7),(R (R Z7613 u40 40) u104 104),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3472⟩,⟨⟨Z291,Z5045,Z291,Z291⟩,⟨Z1232,Z6822,Z1232,Z1232⟩,⟨(R (R Z2290 u76 76) u107 107),Z7791,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,(R Z4043 u76 76)⟩,⟨⟨(R Z487 u76 76),(R Z5384 u107 107),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u91 Z1580 91),(R (R Z7022 u40 40) u104 104),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R (R Z2611 u118 118) u122 122),Z4414⟩,⟨⟨Z788,(R Z5639 u117 117),Z788,Z788⟩,⟨Z1773,(R Z7342 u77 77),Z1773,Z1773⟩,(R u121 Z2955 121),(R Z4696 u117 117)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4891 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1082,Z5850,Z1082,Z1082⟩,⟨Z2136,Z7667,Z2136,Z2136⟩,Z3609⟩,⟨⟨(R u71 Z325 71),Z5265,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1338 u122 122),(R Z6861 u116 116),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2402,(R (R Z7843 u40 40) u104 104),Z2402,Z2402⟩,(R Z4108 u117 117)⟩,⟨⟨Z557,(R Z5413 u117 117),Z557,Z557⟩,⟨(R u94 Z1644 94),Z7076,(R u94 Z1644 94),(R u94 Z1644 94)⟩,Z2669,Z4474⟩,⟨⟨(R u65 Z840 65),Z5691,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1826,Z7427,Z1826,Z1826⟩,(R u121 (R u91 Z3059 91) 121),(R Z4773 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4949,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1137 7),Z6742,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2198,(R (R Z7718 u40 40) u104 104),Z2198,Z2198⟩,Z3823⟩,⟨⟨(R u71 Z361 71),Z5290,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u91 Z1393 91),Z6895,(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2454,Z4244⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5549,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1706,(R (R Z7153 u40 40) u104 104),Z1706,Z1706⟩,Z2826,Z4548⟩,⟨⟨(R u84 Z892 84),Z5745,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1871,Z7483,Z1871,Z1871⟩,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R Z4796 u76 76)⟩⟩,⟨⟨⟨(R u84 Z179 84),Z5016,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1197,Z6779,Z1197,Z1197⟩,⟨Z2252,(R Z7755 u28 28),Z2252,Z2252⟩,(R Z4010 u76 76)⟩,⟨⟨(R u65 Z428 65),Z5357,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u126 (R u94 Z1533 94) 126),(R Z6972 u28 28),(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,(R u121 Z2541 121),Z4304⟩,⟨⟨(R u71 Z739 71),Z5591,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1751,(R Z7254 u28 28),Z1751,Z1751⟩,(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R Z4614 u107 107)⟩,⟨⟨(R u91 Z958 91),Z5777,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1931,(R (R Z7547 u40 40) u104 104),Z1931,Z1931⟩,Z3382,(R Z4842 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4873 u76 76) u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1032,(R Z5814 u107 107),Z1032,Z1032⟩,⟨(R u71 Z2021 71),(R Z7633 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3501⟩,⟨⟨Z295,Z5054,Z295,Z295⟩,⟨(R u57 Z1245 57),Z6838,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2294 u76 76),(R (R Z7809 u40 40) u104 104),(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z4068⟩,⟨⟨Z491,(R Z5388 u107 107),Z491,Z491⟩,⟨(R u91 Z1591 91),(R Z7043 u28 28),(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2620,Z4424⟩,⟨⟨Z800,Z5650,Z800,Z800⟩,⟨Z1791,(R (R (R (R Z7357 u28 28) u40 40) u77 77) u104 104),Z1791,Z1791⟩,(R u121 Z2962 121),(R Z4712 u117 117)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4896 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5860,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z7674,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3642⟩,⟨⟨(R u71 Z329 71),Z5271,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u91 Z1374 91),Z6868,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u63 Z2409 63),(R Z7849 u116 116),(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z4192⟩,⟨⟨(R (R Z569 u28 28) u140 140),(R Z5523 u107 107),(R (R Z569 u28 28) u140 140),(R (R Z569 u28 28) u140 140)⟩,⟨(R u1 Z1663 1),(R (R Z7090 u40 40) u104 104),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2677,Z4484⟩,⟨⟨(R u65 Z849 65),(R Z5698 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1834,(R Z7449 u28 28),Z1834,Z1834⟩,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R Z4778 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4982 u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1146 7),(R Z6748 u77 77),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2212 u171 171),(R Z7732 u116 116),(R Z2212 u171 171),(R Z2212 u171 171)⟩,Z3868⟩,⟨⟨(R u71 Z366 71),Z5301,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u91 Z1427 91),(R Z6917 u77 77),(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),Z4268⟩,⟨⟨(R u94 Z690 94),(R Z5554 u107 107),(R u94 Z690 94),(R u94 Z690 94)⟩,⟨Z1724,Z7167,Z1724,Z1724⟩,(R u63 Z2839 63),Z4568⟩,⟨⟨(R u84 Z903 84),(R Z5754 u107 107),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1893,Z7505,Z1893,Z1893⟩,Z3323,(R Z4819 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5022 u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1207 u20 20),Z6789,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2256,(R (R (R Z7760 u28 28) u40 40) u104 104),Z2256,Z2256⟩,(R (R Z4016 u76 76) u107 107)⟩,⟨⟨Z446,Z5370,Z446,Z446⟩,⟨(R u126 (R u94 Z1541 94) 126),Z6981,(R u126 (R u94 Z1541 94) 126),(R u126 (R u94 Z1541 94) 126)⟩,(R Z2556 u117 117),Z4372⟩,⟨⟨(R u71 Z751 71),Z5610,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1755,(R (R Z7273 u40 40) u104 104),Z1755,Z1755⟩,(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128),Z4632⟩,⟨⟨(R u84 Z1001 84),(R Z5784 u117 117),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R Z7566 u116 116),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166)⟩,Z3390,(R Z4847 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4878 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1070,Z5826,Z1070,Z1070⟩,⟨(R u57 Z2086 57),(R Z7646 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3519⟩,⟨⟨(R u7 Z305 7),Z5245,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z6844 u28 28),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z7822,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z4082⟩,⟨⟨(R u91 Z531 91),Z5397,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z7056 u77 77),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,(R Z2660 u116 116),Z4440⟩,⟨⟨(R Z807 u76 76),(R Z5668 u117 117),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R Z1813 u107 107),(R (R (R Z7378 u40 40) u77 77) u104 104),(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R u63 (R u57 Z3019 57) 63),(R Z4739 u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4933 u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u94 Z1110 94),Z6714,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z2171,(R Z7693 u28 28),Z2171,Z2171⟩,Z3651⟩,⟨⟨(R u71 Z333 71),(R Z5278 u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u91 Z1385 91),(R (R Z6874 u40 40) u104 104),(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R u63 Z2420 63),Z4210⟩,⟨⟨Z623,Z5529,Z623,Z623⟩,⟨(R u65 Z1692 65),(R Z7118 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R Z2689 u20 20),(R Z4500 u117 117)⟩,⟨⟨Z864,(R Z5703 u117 117),Z864,Z864⟩,⟨Z1848,Z7455,Z1848,Z1848⟩,(R (R (R Z3118 u116 116) u122 122) u128 128),(R Z4787 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4995,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1167 71),Z6758,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2244,(R (R (R Z7743 u28 28) u40 40) u104 104),Z2244,Z2244⟩,(R Z3984 u76 76)⟩,⟨⟨(R u1 Z392 1),Z5338,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1447,Z6934,Z1447,Z1447⟩,(R (R (R Z2504 u104 104) u110 110) u128 128),Z4284⟩,⟨⟨(R u7 Z707 7),Z5561,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1739,Z7196,Z1739,Z1739⟩,(R (R Z2872 u117 117) u127 127),Z4584⟩,⟨⟨Z909,(R Z5758 u107 107),Z909,Z909⟩,⟨Z1902,(R Z7520 u116 116),Z1902,Z1902⟩,Z3351,(R Z4824 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5027 u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1215 84),Z6806,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2260,(R (R Z7764 u28 28) u116 116),Z2260,Z2260⟩,(R Z4024 u76 76)⟩,⟨⟨Z456,Z5375,Z456,Z456⟩,⟨(R u126 (R u94 Z1546 94) 126),(R Z6995 u28 28),(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z4388 u107 107)⟩,⟨⟨Z771,(R Z5618 u107 107),Z771,Z771⟩,⟨Z1759,(R Z7292 u116 116),Z1759,Z1759⟩,(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128),Z4644⟩,⟨⟨(R u84 Z1008 84),(R Z5794 u107 107),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R Z1975 u110 110) u118 118),(R (R (R Z7592 u28 28) u40 40) u104 104),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,Z3427,(R (R Z4859 u76 76) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4865 u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5800 u107 107),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u7 Z1993 7),Z7601,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3447⟩,⟨⟨Z268,(R Z5038 u117 117),Z268,Z268⟩,⟨(R u84 Z1225 84),Z6817,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2282,(R (R Z7777 u40 40) u104 104),Z2282,Z2282⟩,(R (R Z4036 u76 76) u117 117)⟩,⟨⟨Z484,Z5380,Z484,Z484⟩,⟨(R u63 Z1562 63),(R Z7000 u28 28),(R u63 Z1562 63),(R u63 Z1562 63)⟩,(R (R (R Z2607 u116 116) u118 118) u122 122),(R Z4408 u117 117)⟩,⟨⟨Z780,Z5632,Z780,Z780⟩,⟨Z1764,(R Z7306 u77 77),Z1764,Z1764⟩,(R u57 Z2946 57),(R Z4680 u117 117)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4886 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1076,Z5841,Z1076,Z1076⟩,⟨(R u121 Z2119 121),Z7654,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3546⟩,⟨⟨(R u71 Z321 71),Z5260,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z6850,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R Z2346 u77 77) u110 110) u125 125),(R (R Z7833 u40 40) u104 104),(R (R (R Z2346 u77 77) u110 110) u125 125),(R (R (R Z2346 u77 77) u110 110) u125 125)⟩,Z4100⟩,⟨⟨Z551,Z5406,Z551,Z551⟩,⟨(R u94 Z1635 94),Z7070,(R u94 Z1635 94),(R u94 Z1635 94)⟩,Z2665,Z4462⟩,⟨⟨(R u1 Z817 1),(R Z5677 u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1818,Z7405,Z1818,Z1818⟩,(R u57 Z3032 57),(R (R Z4747 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4946,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1125 u118 118),(R (R Z6726 u40 40) u104 104),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R (R Z2187 u110 110) u122 122),(R (R Z7707 u40 40) u104 104),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3756⟩,⟨⟨(R u7 Z339 7),(R Z5283 u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u91 Z1390 91),(R Z6885 u77 77),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R (R Z2450 u107 107) u127 127),Z4224⟩,⟨⟨Z657,Z5544,Z657,Z657⟩,⟨(R u65 Z1701 65),(R Z7133 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R (R Z2743 u54 54) u61 61) u181 181),Z4536⟩,⟨⟨(R Z885 u20 20),Z5730,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1868 u116 116),Z7471,(R Z1868 u116 116),(R Z1868 u116 116)⟩,(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R Z4793 u76 76)⟩⟩,⟨⟨⟨Z163,Z5013,Z163,Z163⟩,⟨Z1182,(R Z6765 u77 77),Z1182,Z1182⟩,⟨Z2249,(R (R Z7752 u28 28) u116 116),Z2249,Z2249⟩,(R Z4002 u76 76)⟩,⟨⟨(R u65 Z421 65),Z5353,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z6943,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,(R u57 Z2512 57),(R Z4300 u117 117)⟩,⟨⟨(R u7 Z722 7),(R Z5582 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1746,(R Z7250 u28 28),Z1746,Z1746⟩,(R (R Z2877 u117 117) u127 127),(R Z4602 u107 107)⟩,⟨⟨(R u91 (R u84 Z945 84) 91),(R Z5770 u117 117),(R u91 (R u84 Z945 84) 91),(R u91 (R u84 Z945 84) 91)⟩,⟨(R Z1922 u117 117),(R (R Z7529 u28 28) u116 116),(R Z1922 u117 117),(R Z1922 u117 117)⟩,Z3372,(R Z4836 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4870 u76 76) u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1023,(R Z5808 u107 107),Z1023,Z1023⟩,⟨(R u71 Z2016 71),(R (R Z7618 u40 40) u104 104),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3491⟩,⟨⟨Z292,(R Z5047 u117 117),Z292,Z292⟩,⟨Z1235,Z6823,Z1235,Z1235⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z7796 u116 116),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,(R Z4044 u76 76)⟩,⟨⟨(R Z488 u76 76),(R Z5385 u107 107),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u91 Z1584 91),Z7023,(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R (R (R Z2612 u116 116) u118 118) u122 122),Z4415⟩,⟨⟨Z794,Z5641,Z794,Z794⟩,⟨Z1779,(R Z7347 u77 77),Z1779,Z1779⟩,(R u121 Z2956 121),Z4700⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4892 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1088,Z5854,Z1088,Z1088⟩,⟨Z2151,(R (R Z7668 u40 40) u104 104),Z2151,Z2151⟩,Z3610⟩,⟨⟨(R u71 Z326 71),Z5266,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u91 Z1368 91),Z6863,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2403,(R (R (R Z7844 u40 40) u104 104) u116 116),Z2403,Z2403⟩,Z4112⟩,⟨⟨Z559,Z5415,Z559,Z559⟩,⟨(R u94 Z1646 94),Z7078,(R u94 Z1646 94),(R u94 Z1646 94)⟩,Z2671,Z4476⟩,⟨⟨(R u65 Z843 65),Z5693,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1827,Z7428,Z1827,Z1827⟩,Z3071,(R Z4774 u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4950,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1139 7),(R (R Z6743 u40 40) u104 104),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2207,Z7722,Z2207,Z2207⟩,Z3824⟩,⟨⟨(R u71 Z362 71),(R Z5294 u117 117),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u91 (R u84 Z1422 84) 91),(R (R Z6896 u40 40) u104 104),(R u91 (R u84 Z1422 84) 91),(R u91 (R u84 Z1422 84) 91)⟩,(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),Z4248⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z5551 u107 107),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1712,Z7155,Z1712,Z1712⟩,(R u63 Z2827 63),(R Z4556 u107 107)⟩,⟨⟨(R u84 Z894 84),(R Z5748 u117 117),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1873,Z7487,Z1873,Z1873⟩,Z3318,(R Z4797 u76 76)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z5017 u117 117),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1202,(R Z6783 u28 28),Z1202,Z1202⟩,⟨Z2253,(R (R Z7757 u28 28) u116 116),Z2253,Z2253⟩,(R Z4012 u76 76)⟩,⟨⟨(R Z436 u77 77),Z5358,(R Z436 u77 77),(R Z436 u77 77)⟩,⟨(R u126 (R u94 Z1535 94) 126),Z6975,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,(R u121 Z2542 121),Z4306⟩,⟨⟨(R u71 Z740 71),Z5596,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1752,(R (R Z7255 u28 28) u116 116),Z1752,Z1752⟩,(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z4616 u107 107)⟩,⟨⟨(R u84 Z997 84),Z5780,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R Z7552 u40 40) u104 104),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166)⟩,Z3384,(R Z4843 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4874 u76 76) u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1044,Z5818,Z1044,Z1044⟩,⟨(R u71 Z2022 71),Z7637,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3503⟩,⟨⟨Z296,Z5206,Z296,Z296⟩,⟨(R Z1256 u27 27),(R Z6841 u28 28),(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨Z2295,(R (R (R Z7810 u40 40) u104 104) u116 116),Z2295,Z2295⟩,Z4072⟩,⟨⟨(R Z492 u76 76),Z5391,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R Z1603 u127 127),Z7049,(R Z1603 u127 127),(R Z1603 u127 127)⟩,Z2623,Z4428⟩,⟨⟨Z804,Z5661,Z804,Z804⟩,⟨Z1792,(R (R Z7358 u28 28) u77 77),Z1792,Z1792⟩,(R u121 Z2963 121),(R Z4716 u117 117)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4898 u76 76) u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z5864 u117 117),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z7676 u116 116),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3644⟩,⟨⟨(R u71 Z330 71),(R Z5273 u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u91 Z1377 91),(R (R Z6869 u40 40) u104 104),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u63 Z2413 63),Z7850,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z4200⟩,⟨⟨Z609,Z5524,Z609,Z609⟩,⟨(R u1 Z1666 1),(R Z7108 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2678,Z4492⟩,⟨⟨(R u65 Z854 65),Z5699,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1838,(R Z7450 u28 28),Z1838,Z1838⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z4779 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4985,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1158 71),(R Z6754 u28 28),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2215 u171 171),(R Z7735 u28 28),(R Z2215 u171 171),(R Z2215 u171 171)⟩,Z3962⟩,⟨⟨(R u71 Z368 71),Z5305,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u91 (R u84 Z1429 84) 91),(R Z6920 u77 77),(R u91 (R u84 Z1429 84) 91),(R u91 (R u84 Z1429 84) 91)⟩,Z2487,Z4272⟩,⟨⟨(R u94 Z692 94),(R (R Z5555 u107 107) u117 117),(R u94 Z692 94),(R u94 Z692 94)⟩,⟨Z1726,(R Z7168 u116 116),Z1726,Z1726⟩,Z2848,Z4570⟩,⟨⟨(R u84 Z904 84),(R Z5755 u107 107),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1894,Z7506,Z1894,Z1894⟩,Z3325,(R Z4820 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5023 u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1209 84),Z6790,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2257,(R (R (R (R Z7761 u28 28) u40 40) u104 104) u116 116),Z2257,Z2257⟩,(R Z4020 u76 76)⟩,⟨⟨Z452,Z5371,Z452,Z452⟩,⟨(R u126 (R u94 Z1542 94) 126),(R (R Z6987 u40 40) u104 104),(R u126 (R u94 Z1542 94) 126),(R u126 (R u94 Z1542 94) 126)⟩,Z2560,Z4374⟩,⟨⟨Z758,Z5611,Z758,Z758⟩,⟨Z1756,(R (R Z7278 u40 40) u104 104),Z1756,Z1756⟩,(R (R (R Z2926 u116 116) u118 118) u128 128),(R Z4636 u117 117)⟩,⟨⟨(R u84 Z1002 84),Z5786,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R (R Z1971 u104 104) u110 110) u118 118),Z7572,(R (R (R Z1971 u104 104) u110 110) u118 118),(R (R (R Z1971 u104 104) u110 110) u118 118)⟩,Z3413,(R Z4852 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4880 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1072 u117 117),Z5830,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u57 Z2089 57),(R Z7648 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3521⟩,⟨⟨(R u7 Z317 7),Z5247,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z6845 u28 28),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R Z7823 u40 40) u104 104),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z4084⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z5398,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R Z7058 u28 28) u77 77),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,(R Z2661 u116 116),Z4448⟩,⟨⟨Z808,Z5670,Z808,Z808⟩,⟨Z1814,(R (R (R Z7383 u40 40) u77 77) u104 104),Z1814,Z1814⟩,(R u57 Z3020 57),(R (R Z4742 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4934,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u94 Z1113 94),Z6717,(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨Z2177,(R (R Z7695 u28 28) u116 116),Z2177,Z2177⟩,Z3663⟩,⟨⟨Z334,(R Z5279 u107 107),Z334,Z334⟩,⟨(R u91 Z1386 91),(R (R Z6875 u40 40) u104 104),(R u91 Z1386 91),(R u91 Z1386 91)⟩,Z2429,Z4212⟩,⟨⟨Z625,Z5530,Z625,Z625⟩,⟨(R u65 Z1694 65),Z7122,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R Z2692 u20 20),Z4506⟩,⟨⟨Z869,Z5705,Z869,Z869⟩,⟨Z1853,Z7457,Z1853,Z1853⟩,(R (R (R Z3119 u116 116) u122 122) u128 128),(R Z4789 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4996,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1169 71),(R (R Z6759 u40 40) u104 104),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2245,(R Z7745 u28 28),Z2245,Z2245⟩,(R Z3988 u76 76)⟩,⟨⟨(R u1 Z395 1),Z5342,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1458,Z6935,Z1458,Z1458⟩,(R (R Z2505 u104 104) u128 128),Z4286⟩,⟨⟨(R u7 Z710 7),Z5564,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1740,Z7198,Z1740,Z1740⟩,(R (R Z2873 u117 117) u127 127),(R Z4590 u107 107)⟩,⟨⟨Z915,(R Z5759 u107 107),Z915,Z915⟩,⟨Z1908,Z7521,Z1908,Z1908⟩,Z3352,(R Z4828 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5030,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1219 84),Z6810,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2261,(R Z7765 u28 28),Z2261,Z2261⟩,(R Z4026 u76 76)⟩,⟨⟨Z459,Z5376,Z459,Z459⟩,⟨(R u94 Z1547 94),(R (R (R Z6996 u28 28) u40 40) u104 104),(R u94 Z1547 94),(R u94 Z1547 94)⟩,(R (R (R Z2582 u54 54) u58 58) u178 178),Z4392⟩,⟨⟨Z772,(R Z5619 u107 107),Z772,Z772⟩,⟨Z1760,(R Z7295 u77 77),Z1760,Z1760⟩,(R u57 Z2939 57),Z4656⟩,⟨⟨(R u84 Z1010 84),(R Z5796 u107 107),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R (R Z1976 u104 104) u110 110) u118 118),(R Z7593 u28 28),(R (R (R Z1976 u104 104) u110 110) u118 118),(R (R (R Z1976 u104 104) u110 110) u118 118)⟩,Z3428,(R Z4860 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4866 u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5802 u107 107),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u7 Z1995 7),(R (R Z7607 u40 40) u104 104),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3470⟩,⟨⟨Z271,Z5040,Z271,Z271⟩,⟨(R u84 Z1226 84),Z6818,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2285,(R (R Z7782 u40 40) u104 104),Z2285,Z2285⟩,(R Z4040 u76 76)⟩,⟨⟨Z485,(R Z5382 u107 107),Z485,Z485⟩,⟨(R u63 Z1563 63),Z7003,(R u63 Z1563 63),(R u63 Z1563 63)⟩,(R (R (R Z2608 u116 116) u118 118) u122 122),Z4412⟩,⟨⟨Z783,Z5636,Z783,Z783⟩,⟨Z1765,(R Z7314 u77 77),Z1765,Z1765⟩,(R u57 Z2947 57),Z4685⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4887 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1077,Z5845,Z1077,Z1077⟩,⟨(R u121 Z2126 121),Z7659,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3550⟩,⟨⟨(R u71 Z322 71),Z5262,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1328,Z6852,Z1328,Z1328⟩,⟨(R (R Z2347 u77 77) u125 125),(R (R Z7834 u40 40) u104 104),(R (R Z2347 u77 77) u125 125),(R (R Z2347 u77 77) u125 125)⟩,Z4102⟩,⟨⟨Z553,Z5409,Z553,Z553⟩,⟨Z1638,Z7071,Z1638,Z1638⟩,Z2667,Z4463⟩,⟨⟨(R u1 Z823 1),(R Z5678 u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1821,Z7420,Z1821,Z1821⟩,(R u121 Z3046 121),(R Z4748 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4947,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1132 7),Z6731,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2188 u110 110) u122 122),(R (R Z7713 u40 40) u104 104),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,Z3795⟩,⟨⟨(R u7 Z340 7),(R Z5288 u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u91 Z1391 91),Z6889,(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R (R Z2452 u107 107) u127 127),Z4232⟩,⟨⟨Z663,Z5545,Z663,Z663⟩,⟨(R u65 Z1703 65),(R Z7134 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z4540 u117 117)⟩,⟨⟨(R Z887 u20 20),Z5736,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R Z1869 u104 104) u116 116),(R (R Z7474 u40 40) u104 104),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R Z4794 u76 76)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z5014,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1184,(R Z6772 u77 77),Z1184,Z1184⟩,⟨Z2250,(R Z7753 u28 28),Z2250,Z2250⟩,(R Z4004 u76 76)⟩,⟨⟨(R u65 Z422 65),(R Z5354 u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1499 u77 77) u125 125),Z6953,(R (R Z1499 u77 77) u125 125),(R (R Z1499 u77 77) u125 125)⟩,(R u57 Z2518 57),Z4301⟩,⟨⟨(R u7 Z723 7),Z5584,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1749,(R Z7251 u28 28),Z1749,Z1749⟩,Z2878,(R Z4612 u107 107)⟩,⟨⟨(R u91 (R u84 Z948 84) 91),Z5772,(R u91 (R u84 Z948 84) 91),(R u91 (R u84 Z948 84) 91)⟩,⟨(R Z1923 u117 117),(R Z7530 u28 28),(R Z1923 u117 117),(R Z1923 u117 117)⟩,Z3375,(R Z4839 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4871 u76 76) u107 107),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1027,(R Z5809 u107 107),Z1027,Z1027⟩,⟨(R u71 Z2018 71),Z7622,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3498⟩,⟨⟨Z293,Z5049,Z293,Z293⟩,⟨(R u57 Z1242 57),Z6828,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2292 u76 76) u107 107),(R (R Z7798 u40 40) u104 104),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,Z4056⟩,⟨⟨(R Z489 u76 76),(R (R Z5386 u107 107) u117 117),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u91 Z1585 91),(R Z7025 u116 116),(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2613,Z4416⟩,⟨⟨Z798,Z5645,Z798,Z798⟩,⟨Z1782,(R Z7352 u77 77),Z1782,Z1782⟩,(R u121 Z2957 121),Z4702⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4894 u76 76) u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5855,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z7672,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3611⟩,⟨⟨(R u71 Z327 71),(R Z5268 u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u91 Z1372 91),(R (R Z6864 u40 40) u104 104),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u63 Z2404 63),(R (R Z7845 u40 40) u104 104),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z4115⟩,⟨⟨Z561,Z5519,Z561,Z561⟩,⟨Z1649,Z7079,Z1649,Z1649⟩,Z2672,(R Z4478 u107 107)⟩,⟨⟨(R u65 Z845 65),Z5695,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1828,Z7433,Z1828,Z1828⟩,Z3079,(R (R Z4775 u76 76) u107 107)⟩⟩,⟨⟨⟨Z87,Z4973,Z87,Z87⟩,⟨(R u7 Z1141 7),Z6744,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2209,(R (R Z7723 u40 40) u104 104),Z2209,Z2209⟩,Z3854⟩,⟨⟨(R u71 Z363 71),Z5295,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u91 Z1424 91),Z6900,(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R (R (R Z2477 u46 46) u64 64) u176 176),Z4260⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z5552 u107 107),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1717,(R (R Z7158 u40 40) u104 104),Z1717,Z1717⟩,(R u63 Z2830 63),Z4565⟩,⟨⟨Z897,Z5750,Z897,Z897⟩,⟨Z1876,(R Z7502 u28 28),Z1876,Z1876⟩,Z3319,(R Z4816 u76 76)⟩⟩,⟨⟨⟨(R u84 Z186 84),Z5018,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R Z1203 u20 20),Z6787,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2254,(R Z7758 u28 28),Z2254,Z2254⟩,(R (R Z4014 u76 76) u107 107)⟩,⟨⟨Z440,Z5360,Z440,Z440⟩,⟨(R u126 (R u94 Z1536 94) 126),Z6976,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,(R u121 Z2547 121),Z4307⟩,⟨⟨(R u71 Z748 71),Z5606,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1753,Z7261,Z1753,Z1753⟩,(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),Z4624⟩,⟨⟨(R u84 Z998 84),Z5781,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),Z7553,(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166)⟩,Z3385,(R Z4844 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4876 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1046,Z5821,Z1046,Z1046⟩,⟨(R u71 Z2023 71),(R Z7641 u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3505⟩,⟨⟨Z297,Z5233,Z297,Z297⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z6842 u28 28),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2310,(R Z7817 u116 116),Z2310,Z2310⟩,Z4076⟩,⟨⟨Z493,(R Z5393 u117 117),Z493,Z493⟩,⟨Z1606,Z7050,Z1606,Z1606⟩,Z2632,Z4432⟩,⟨⟨(R Z805 u76 76),(R Z5663 u107 107),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1794,(R (R Z7359 u28 28) u77 77),Z1794,Z1794⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),Z4722⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4899 u76 76) u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1103,Z5866,Z1103,Z1103⟩,⟨Z2164,Z7682,Z2164,Z2164⟩,Z3645⟩,⟨⟨(R u71 Z331 71),Z5274,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u91 Z1378 91),Z6871,(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R u63 Z2415 63),Z4204⟩,⟨⟨Z620,Z5525,Z620,Z620⟩,⟨(R u1 Z1672 1),Z7112,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2680,Z4494⟩,⟨⟨(R u65 Z856 65),Z5700,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1839 u40 40) u164 164),(R (R Z7451 u28 28) u116 116),(R (R Z1839 u40 40) u164 164),(R (R Z1839 u40 40) u164 164)⟩,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R Z4781 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4989,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1163 71),Z6756,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2242,(R Z7737 u28 28),Z2242,Z2242⟩,(R Z3976 u76 76)⟩,⟨⟨Z387,(R Z5308 u117 117),Z387,Z387⟩,⟨(R u84 Z1435 84),(R (R Z6922 u28 28) u77 77),(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R (R (R Z2501 u104 104) u110 110) u128 128),Z4276⟩,⟨⟨(R u94 Z695 94),(R Z5556 u107 107),(R u94 Z695 94),(R u94 Z695 94)⟩,⟨Z1729,(R Z7182 u77 77),Z1729,Z1729⟩,Z2857,(R Z4576 u117 117)⟩,⟨⟨(R u84 Z905 84),(R Z5756 u107 107),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1898,(R Z7510 u116 116),Z1898,Z1898⟩,Z3326,(R Z4821 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5025 u107 107) u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1210,Z6794,Z1210,Z1210⟩,⟨Z2258,(R (R (R Z7762 u28 28) u40 40) u104 104),Z2258,Z2258⟩,(R Z4022 u76 76)⟩,⟨⟨Z453,(R Z5373 u107 107),Z453,Z453⟩,⟨(R u126 (R u94 Z1544 94) 126),(R Z6990 u116 116),(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,Z2570,Z4380⟩,⟨⟨Z761,Z5615,Z761,Z761⟩,⟨Z1757,(R (R (R Z7285 u40 40) u104 104) u116 116),Z1757,Z1757⟩,(R (R (R Z2928 u104 104) u118 118) u128 128),Z4640⟩,⟨⟨(R u84 Z1004 84),(R Z5791 u107 107),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R Z1972 u104 104) u110 110),Z7577,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,Z3422,(R Z4856 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4881 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1073 u117 117),(R Z5833 u117 117),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u57 Z2095 57),(R Z7649 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3522⟩,⟨⟨(R u71 Z318 71),Z5256,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1288,(R (R Z6846 u28 28) u116 116),Z1288,Z1288⟩,⟨Z2332,(R (R Z7824 u40 40) u104 104),Z2332,Z2332⟩,(R Z4088 u107 107)⟩,⟨⟨Z547,(R Z5399 u117 117),Z547,Z547⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),(R Z7062 u77 77),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,(R Z2662 u116 116),Z4452⟩,⟨⟨(R Z809 u76 76),(R Z5673 u107 107),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R Z1815 u107 107),(R (R Z7386 u77 77) u116 116),(R Z1815 u107 107),(R Z1815 u107 107)⟩,(R u57 Z3021 57),(R Z4744 u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4935,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1114,Z6719,Z1114,Z1114⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z7696 u28 28),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,Z3665⟩,⟨⟨(R u7 Z335 7),(R Z5280 u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u91 Z1387 91),(R (R (R Z6876 u40 40) u104 104) u116 116),(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2431,Z4215⟩,⟨⟨Z652,Z5540,Z652,Z652⟩,⟨(R u65 Z1695 65),(R Z7130 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2735,Z4508⟩,⟨⟨Z873,Z5715,Z873,Z873⟩,⟨Z1859,(R Z7459 u116 116),Z1859,Z1859⟩,(R (R Z3120 u122 122) u128 128),(R (R Z4790 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5000,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1171 71),Z6760,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2246,(R (R (R Z7749 u28 28) u40 40) u104 104),Z2246,Z2246⟩,(R Z3996 u76 76)⟩,⟨⟨(R u1 Z398 1),Z5346,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1461,(R Z6936 u28 28),Z1461,Z1461⟩,(R (R (R Z2506 u104 104) u110 110) u128 128),Z4292⟩,⟨⟨(R u7 Z716 7),Z5570,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1741,Z7199,Z1741,Z1741⟩,(R Z2874 u117 117),(R Z4594 u107 107)⟩,⟨⟨(R (R Z938 u20 20) u27 27),Z5761,(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨Z1919,(R Z7525 u28 28),Z1919,Z1919⟩,Z3353,(R (R Z4829 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5032 u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1220 84),Z6811,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2262,(R (R Z7766 u28 28) u116 116),Z2262,Z2262⟩,(R Z4028 u76 76)⟩,⟨⟨Z462,Z5377,Z462,Z462⟩,⟨Z1553,(R Z6997 u28 28),Z1553,Z1553⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),Z4396⟩,⟨⟨Z774,(R Z5622 u107 107),Z774,Z774⟩,⟨Z1761,(R Z7296 u77 77),Z1761,Z1761⟩,(R u57 Z2940 57),(R Z4660 u117 117)⟩,⟨⟨(R u84 Z1013 84),(R Z5797 u107 107),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1977,(R (R Z7595 u28 28) u116 116),Z1977,Z1977⟩,Z3443,(R Z4861 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23371 ok23371)
