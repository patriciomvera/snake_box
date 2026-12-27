import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s12504 : Store4 := (node (node (node (node (node (lf 1138821) (lf 8634058124478159274122) (lf 900818891721736244) (lf 2007176)) (node (lf 120407060603027) (lf 1117015867454455960) (lf 9150422824656682041388) (lf 120407060603027)) (node (lf 16040468655) (lf 1974473) (lf 918834385313693750) (lf 16040468655)) (node (lf 106115691372703) (lf 7986667575) (lf 9150566957436944203852) (lf 106115691372703))) (node (node (lf 13221798021) (lf 7584096333) (lf 1080976070956417100) (lf 122058139828318)) (node (lf 12819095703) (lf 123160269275294) (lf 119858310889516) (lf 12819095703)) (node (lf 12148170915) (lf 16175177957) (lf 128655075131446) (lf 12148170915)) (node (lf 15235326147) (lf 2056411) (lf 1117009263874195540) (lf 15235326147))) (node (node (lf 918828891447050372) (lf 48384216547348) (lf 1035953268822163556) (lf 12349472788)) (node (lf 15369347237) (lf 15772442819) (lf 109963242962996) (lf 15369347237)) (node (lf 105015777091735) (lf 1080995317645164718) (lf 15302393956) (lf 105015777091735)) (node (lf 125908377215173) (lf 3211631) (lf 15033172054) (lf 125908377215173))) (node (node (lf 46732801122323) (lf 66526426865737) (lf 112160655638556) (lf 46732801122323)) (node (lf 1515697) (lf 9076870067985174806694) (lf 1116991671688151092) (lf 1515697)) (node (lf 12416622745) (lf 2056419) (lf 9150566955237920948296) (lf 12416622745)) (node (lf 5973286981) (lf 1008905281637974068) (lf 9150612004428334268512) (lf 5973286981)))) (node (node (node (lf 1335431) (lf 129756131049668) (lf 102264782635066) (lf 16845832328)) (node (lf 6862900449933387776138) (lf 50033282596890) (lf 918828887755554860) (lf 6862900449933387776138)) (node (lf 132503030849709) (lf 60480320978986) (lf 954863182332723254) (lf 132503030849709)) (node (lf 864796144030826654) (lf 136356019617974) (lf 123158993305676) (lf 864796144030826654))) (node (node (lf 1630343) (lf 6107603027) (lf 1117009266021957716) (lf 972886380290703430)) (node (lf 12013838499) (lf 15101313240) (lf 125355869110316) (lf 12013838499)) (node (lf 12282388627) (lf 15906676909) (lf 109964048384072) (lf 12282388627)) (node (lf 14161633475) (lf 140754267570412) (lf 123159530176596) (lf 14161633475))) (node (node (lf 1695883) (lf 134154915848402) (lf 15436284006) (lf 14497022040)) (node (lf 125906229436549) (lf 6778798148) (lf 8412634130898297126964) (lf 125906229436549)) (node (lf 9076653869361651925158) (lf 1153054011731837104) (lf 918844280918343752) (lf 9076653869361651925158)) (node (lf 125907840311429) (lf 94568201674796) (lf 15435874390) (lf 125907840311429))) (node (node (lf 819742003734659206) (lf 123709622493337) (lf 1116978477548617756) (lf 819742003734659206)) (node (lf 58827831877675) (lf 1892581) (lf 119858847760436) (lf 58827831877675)) (node (lf 16711688377) (lf 1728691) (lf 9150611991234194735176) (lf 16711688377)) (node (lf 14564270217) (lf 12483387450) (lf 9150666047623862812768) (lf 14564270217)))) (node (node (node (lf 1597587) (lf 13893198023) (lf 109961364029512) (lf 1130525566756962392)) (node (lf 1946370068) (lf 1126021967331803290) (lf 8265096202707324796972) (lf 1946370068)) (node (lf 16174686381) (lf 1126030764565946594) (lf 981884780365398070) (lf 16174686381)) (node (lf 106115624272048) (lf 8121139288) (lf 9150621000632472748108) (lf 106115624272048))) (node (node (lf 1269899) (lf 14295916691) (lf 126454038577238) (lf 101165405667354)) (node (lf 55528894341157) (lf 6913040483) (lf 7822239241346715402292) (lf 55528894341157)) (node (lf 1482805) (lf 201218144985190) (lf 1117004870659801164) (lf 1482805)) (node (lf 55530505183301) (lf 17248952545) (lf 9150621005030519259220) (lf 55530505183301))) (node (node (lf 1695903) (lf 53332287348821) (lf 16644243576) (lf 118759605272664)) (node (lf 8486322024707295297670) (lf 15369789637) (lf 954862082821095476) (lf 8486322024707295297670)) (node (lf 12416639157) (lf 811091) (lf 954873077937373256) (lf 12416639157)) (node (lf 8412670172896167501956) (lf 116558434197588) (lf 8634085152666482901082) (lf 8412670172896167501956))) (node (node (lf 972878684850667656) (lf 136904298930377) (lf 8634112140179386712092) (lf 972878684850667656)) (node (lf 97318390243469) (lf 2040039) (lf 123157382692916) (lf 97318390243469)) (node (lf 105015911276699) (lf 2007253) (lf 128656283091016) (lf 105015911276699)) (node (lf 120410282221763) (lf 1138774) (lf 128658162139236) (lf 120410282221763)))) (node (node (node (lf 11074084997) (lf 16040714439) (lf 1080973871933161544) (lf 1507464)) (node (lf 1286284) (lf 123710025195679) (lf 1053936877918928940) (lf 1286284)) (node (lf 3691421747) (lf 16175177963) (lf 123157516910646) (lf 3691421747)) (node (lf 140750441873584) (lf 17249018041) (lf 9150666036628746534988) (lf 140750441873584))) (node (node (lf 112711552835717) (lf 1744981) (lf 14630977626) (lf 118759604977752)) (node (lf 125905692565667) (lf 15369789635) (lf 1116998272784728116) (lf 125905692565667)) (node (lf 1098979476296319140) (lf 131407411994799) (lf 123158187999318) (lf 1098979476296319140)) (node (lf 117111747289283) (lf 3195163) (lf 136353669906516) (lf 117111747289283))) (node (node (lf 12013723795) (lf 66526963769431) (lf 8633886960198017777692) (lf 1071975470918910040)) (node (lf 11879620745) (lf 9003074083391570215076) (lf 8855392017465150701620) (lf 11879620745)) (node (lf 136901614297241) (lf 2007219) (lf 1008916274136924232) (lf 136901614297241)) (node (lf 1035941177416278150) (lf 1245319) (lf 128657491050586) (lf 1035941177416278150))) (node (node (lf 1270046982634954770) (lf 1117015867454554312) (lf 136349911810076) (lf 1270046982634954770)) (node (lf 129754184655012) (lf 2040037) (lf 128654940913716) (lf 129754184655012)) (node (lf 1126004372998078618) (lf 8121147479) (lf 8486457149184428113996) (lf 1126004372998078618)) (node (lf 129207314768067) (lf 10470227996) (lf 136354877866086) (lf 129207314768067))))) (node (node (node (node (lf 1204357) (lf 5167988804) (lf 98966247751732) (lf 2056328)) (node (lf 120409073885339) (lf 1794139) (lf 1116998272247857196) (lf 120409073885339)) (node (lf 12819226791) (lf 2040009) (lf 8486421108292781178934) (lf 12819226791)) (node (lf 105015911309487) (lf 16712130791) (lf 119860458373196) (lf 105015911309487))) (node (node (lf 1122439) (lf 7584096329) (lf 116558433796180) (lf 130854232850542)) (node (lf 14966841503) (lf 1843297) (lf 8634085127377715462188) (lf 14966841503)) (node (lf 12148170899) (lf 16175177933) (lf 136351656640566) (lf 12148170899)) (node (lf 13624729795) (lf 2056379) (lf 14227783764) (lf 13624729795))) (node (node (lf 918828892453707914) (lf 46734747664404) (lf 1080989265095950436) (lf 107764488110100)) (node (lf 12148056197) (lf 15772442787) (lf 7822338320538517733428) (lf 12148056197)) (node (lf 105015642841239) (lf 1076488969238724782) (lf 15436611686) (lf 105015642841239)) (node (lf 117111478853765) (lf 3309935) (lf 1053967664244621398) (lf 117111478853765))) (node (node (lf 46732801187861) (lf 66526963769417) (lf 9150539909450900865052) (lf 46732801187861)) (node (lf 1450121) (lf 16175128805) (lf 12080300084) (lf 1450121)) (node (lf 16711622837) (lf 2056371) (lf 119860189937736) (lf 16711622837)) (node (lf 13490512069) (lf 954863185889493046) (lf 125359358771296) (lf 13490512069)))) (node (node (node (lf 1597575) (lf 112713499443340) (lf 1573016) (lf 16846274670)) (node (lf 8043492070650799079562) (lf 122610245001371) (lf 8633995055385167888428) (lf 8043492070650799079562)) (node (lf 12953460911) (lf 58830449360938) (lf 8265096208204882935862) (lf 12953460911)) (node (lf 860289795624386718) (lf 2039929) (lf 8486529206778466173004) (lf 860289795624386718))) (node (node (lf 13490135177) (lf 6107619411) (lf 14228324436) (lf 999907978054975558)) (node (lf 15235063971) (lf 140752589668568) (lf 126455380754476) (lf 15235063971)) (node (lf 12550824099) (lf 15906480301) (lf 1008916280579457096) (lf 12550824099)) (node (lf 8338874188302428700867) (lf 17249018097) (lf 8634103163766457532500) (lf 8338874188302428700867))) (node (node (lf 1302663) (lf 134154714497220) (lf 15704719466) (lf 118760409858116)) (node (lf 8412526040113556504708) (lf 6778798116) (lf 8633995059783214399540) (lf 8412526040113556504708)) (node (lf 9076626847213796245654) (lf 974947) (lf 8486421118188385828936) (lf 9076626847213796245654)) (node (lf 8412670172896167502018) (lf 98966248153140) (lf 15704342614) (lf 8412670172896167502018))) (node (node (lf 101165338640520) (lf 136903762026697) (lf 119857237147676) (lf 101165338640520)) (node (lf 1342104577746755618) (lf 16712081639) (lf 8412724202890844700724) (lf 1342104577746755618)) (node (lf 16711622809) (lf 9224480056518695862450) (lf 125357748158536) (lf 16711622809)) (node (lf 1663051) (lf 116561118552148) (lf 131956428636256) (lf 1663051)))) (node (node (node (lf 1597603) (lf 14966972619) (lf 1008916277895102536) (lf 1147016)) (node (lf 237588) (lf 1126020317460381850) (lf 8634031084182186917932) (lf 237588)) (node (lf 132504104607917) (lf 1126030764565946570) (lf 1008906378532274230) (lf 132504104607917)) (node (lf 1153027620231119024) (lf 991320) (lf 126457528238156) (lf 1153027620231119024))) (node (node (lf 1663115) (lf 14698569923) (lf 136349643374678) (lf 1146922)) (node (lf 11611185315) (lf 7181475939) (lf 8264961099116549947444) (lf 11611185315)) (node (lf 3557179428) (lf 132507192090831) (lf 1026937276158738516) (lf 3557179428)) (node (lf 55531042054213) (lf 17248952513) (lf 126458065109076) (lf 55531042054213))) (node (node (lf 1695919) (lf 48934106603593) (lf 8633850931400998748188) (lf 891820490707484740)) (node (lf 1368229) (lf 15906676933) (lf 8265096207105371308084) (lf 1368229)) (node (lf 12953526455) (lf 811059) (lf 8265096218100487585864) (lf 12953526455)) (node (lf 56630687899719) (lf 125354527252580) (lf 123159932829786) (lf 56630687899719))) (node (node (lf 118759605084296) (lf 123709622395033) (lf 9150638988642703196188) (lf 118759605084296)) (node (lf 130304007577741) (lf 1892553) (lf 8634103146174271488052) (lf 130304007577741)) (node (lf 137451705688242) (lf 2007221) (lf 9150666034429723279432) (lf 137451705688242)) (node (lf 129206375243971) (lf 1117018060974129252) (lf 131956697071716) (lf 129206375243971)))) (node (node (node (lf 13221568645) (lf 16040845519) (lf 1117002668952191048) (lf 107764488667204)) (node (lf 10671579287) (lf 123160269373646) (lf 1116987273641639980) (lf 10671579287)) (node (lf 3959857203) (lf 15906726117) (lf 9150611981338590085174) (lf 3959857203)) (node (lf 13356277955) (lf 16711884985) (lf 131955086458956) (lf 13356277955))) (node (node (lf 112711552966797) (lf 48933972369477) (lf 1080987066072694880) (lf 122058139861086)) (node (lf 125906229436579) (lf 15369789603) (lf 12886376500) (lf 125906229436579)) (node (lf 134152768102578) (lf 1080995317913796814) (lf 1572950) (lf 134152768102578)) (node (lf 125907840311491) (lf 3293467) (lf 1053962166686400598) (lf 125907840311491))) (node (node (lf 14161207443) (lf 66526426882121) (lf 98966515908636) (lf 14161207443)) (node (lf 1450149) (lf 531485236082262086) (lf 116560312827956) (lf 1450149)) (node (lf 12953526453) (lf 2023651) (lf 1053952271081717832) (lf 12953526453)) (node (lf 1646665) (lf 819740903416971292) (lf 131956025983066) (lf 1646665))) (node (node (lf 102815008792731) (lf 1008925627771322520) (lf 8264961094718503436332) (lf 102815008792731)) (node (lf 129754184654988) (lf 1876169) (lf 136351522422836) (lf 129754184654988)) (node (lf 106115691405495) (lf 8121147447) (lf 9150539935839179931724) (lf 106115691405495)) (node (lf 8043708269824413548682) (lf 954857689203769388) (lf 131957099724906) (lf 8043708269824413548682))))) (node (node (node (node (lf 1335429) (lf 112713566560397) (lf 12080840756) (lf 16845766792)) (node (lf 120409073901723) (lf 51683154083914) (lf 900814489246040108) (lf 120409073901723)) (node (lf 16040583343) (lf 1117024664420122824) (lf 9150503894947532996662) (lf 16040583343)) (node (lf 105015911309471) (lf 16712130743) (lf 8634085144969901506636) (lf 105015911309471))) (node (node (lf 1237127) (lf 1728595) (lf 1008922874964869204) (lf 891820487486259268)) (node (lf 2885984291) (lf 6510338137) (lf 123156845821996) (lf 2885984291)) (node (lf 12550856883) (lf 16175177901) (lf 131953878499386) (lf 12550856883)) (node (lf 14161600707) (lf 2056429) (lf 119860995244116) (lf 14161600707))) (node (node (lf 1302667) (lf 48384216432660) (lf 1117018062114979940) (lf 108863999754260)) (node (lf 15369412773) (lf 8634112179769926238370) (lf 918833285802065972) (lf 15369412773)) (node (lf 135802505322647) (lf 1974385) (lf 15705047146) (lf 135802505322647)) (node (lf 125908377247941) (lf 3219847) (lf 1117018059967332438) (lf 125908377247941))) (node (node (lf 711652314142883974) (lf 123709622493385) (lf 1008892084881113116) (lf 711652314142883974)) (node (lf 1515657) (lf 16711999717) (lf 8265123228703135580212) (lf 1515657)) (node (lf 136901614280857) (lf 1859795) (lf 9150593976835685220424) (lf 136901614280857)) (node (lf 14564270277) (lf 100064886964278) (lf 126458870415456) (lf 14564270277)))) (node (node (node (lf 1335435) (lf 129756131049612) (lf 918844285347528776) (lf 16443179184)) (node (lf 8043618172539877081226) (lf 1126021967331868874) (lf 112161729380396) (lf 8043618172539877081226)) (node (lf 132504104607919) (lf 131407546245347) (lf 8634031089679745056822) (lf 132504104607919)) (node (lf 141300197744825) (lf 8121139288) (lf 9150611993433217990732) (lf 141300197744825))) (node (node (lf 900803497552822404) (lf 14698586323) (lf 123155503644758) (lf 999917873659625560)) (node (lf 1017911383462019235) (lf 17181712606) (lf 128654404042796) (lf 1017911383462019235)) (node (lf 12550824083) (lf 8855504637150434525356) (lf 13423345736) (lf 12550824083)) (node (lf 1613893) (lf 17249018081) (lf 125358553464916) (lf 1613893))) (node (node (lf 1433735) (lf 134154915848388) (lf 1117024659184746608) (lf 122058944790596)) (node (lf 12282290339) (lf 55531914428452) (lf 9150503893848021368884) (lf 12282290339)) (node (lf 9076653869361651826838) (lf 974931) (lf 9150503904843137646664) (lf 9076653869361651826838)) (node (lf 8412634141899923931268) (lf 98966248185908) (lf 16107044950) (lf 8412634141899923931268))) (node (node (lf 118757524684936) (lf 119311307448473) (lf 8634103132980131954716) (lf 118757524684936)) (node (lf 1417261) (lf 16175128777) (lf 8634085131775761973300) (lf 1417261)) (node (lf 1531963) (lf 2040053) (lf 126457259802696) (lf 1531963)) (node (lf 58829979623499) (lf 1008922873824018516) (lf 136354475212896) (lf 58829979623499)))) (node (node (node (lf 7158066364012550996100) (lf 16040714443) (lf 1026930676404617288) (lf 12349145108)) (node (lf 1286298) (lf 53332690034775) (lf 116559775957036) (lf 1286298)) (node (lf 16174817457) (lf 1126029664987136202) (lf 12214517814) (lf 16174817457)) (node (lf 140750441922744) (lf 16712130745) (lf 8855491109851092566092) (lf 140750441922744))) (node (node (lf 95118293049477) (lf 14698569875) (lf 1245270) (lf 1507468)) (node (lf 12148056227) (lf 7181492323) (lf 9150404814656219037748) (lf 12148056227)) (node (lf 3557179412) (lf 132507192090799) (lf 1053958873923010644) (lf 3557179412)) (node (lf 55531042086981) (lf 17248821441) (lf 128657088397396) (lf 55531042086981))) (node (node (lf 927837191354269830) (lf 66526426882133) (lf 94568469331996) (lf 999906881764573252)) (node (lf 1450151) (lf 15906676901) (lf 8486457135990288580660) (lf 1450151)) (node (lf 136902151184567) (lf 64877763379250) (lf 8486457146985404858440) (lf 136902151184567)) (node (lf 927851487757353094) (lf 128653062135914) (lf 125358956118106) (lf 927851487757353094))) (node (node (lf 1269787) (lf 136904298930329) (lf 128653330300956) (lf 1269787)) (node (lf 130303739076749) (lf 16175112393) (lf 125356405981236) (lf 130303739076749)) (node (lf 137451705688218) (lf 2023543) (lf 131954818023496) (lf 137451705688218)) (node (lf 129207314784459) (lf 16644137080) (lf 136354743648356) (lf 129207314784459)))) (node (node (node (lf 11074117765) (lf 6510190665) (lf 13423018056) (lf 108864000294982)) (node (lf 12819095707) (lf 123160269373598) (lf 11543429164) (lf 12819095707)) (node (lf 12282405043) (lf 15906726093) (lf 125356540198966) (lf 12282405043)) (node (lf 13624713411) (lf 9445854497302812229816) (lf 136353133035596) (lf 13624713411))) (node (node (lf 774704907278172292) (lf 48933972254741) (lf 1117015863091724384) (lf 14496235540)) (node (lf 12148121765) (lf 15772475619) (lf 900818887292551220) (lf 12148121765)) (node (lf 134152566751396) (lf 1080995317913796782) (lf 15033958496) (lf 134152566751396)) (node (lf 117111747322053) (lf 3195179) (lf 1117012562409111638) (lf 117111747322053))) (node (node (lf 12013756563) (lf 53332287332425) (lf 7822338307344378200092) (lf 12013756563)) (node (lf 1515685) (lf 16040911047) (lf 981883680853770292) (lf 1515685)) (node (lf 106115288703129) (lf 2023635) (lf 1117002666804428872) (lf 106115288703129)) (node (lf 4899528773) (lf 1008892087498440732) (lf 136354072559706) (lf 4899528773))) (node (node (lf 120407194837147) (lf 1117015867454554264) (lf 9150404810258172526636) (lf 120407194837147)) (node (lf 129753983254668) (lf 16712081609) (lf 900819986804178998) (lf 129753983254668)) (node (lf 106115691405487) (lf 7986798679) (lf 116561923440716) (lf 106115691405487)) (node (lf 8634058124478226456714) (lf 94568201240620) (lf 136355146301546) (lf 8634058124478226456714))))) (node (node (node (node (lf 1597573) (lf 130305886822541) (lf 954865385785163834) (lf 16443179144)) (node (lf 120409073868947) (lf 51683154083866) (lf 109962706092076) (lf 120409073868947)) (node (lf 106114751783085) (lf 60480320979018) (lf 112162400469046) (lf 106114751783085)) (node (lf 864796144299262110) (lf 16577781943) (lf 9150593979034708475980) (lf 864796144299262110))) (node (node (lf 1368199) (lf 5839167571) (lf 1035944472729141332) (lf 972885280779075652)) (node (lf 11208532131) (lf 140752589668568) (lf 8634103141776224976940) (lf 11208532131)) (node (lf 12282388643) (lf 15906676941) (lf 136351925076026) (lf 12282388643)) (node (lf 15235342531) (lf 2105581) (lf 9150593983432754987092) (lf 15235342531))) (node (node (lf 1433739) (lf 1098997070630109380) (lf 15302066276) (lf 13289062470)) (node (lf 15369281669) (lf 1876069) (lf 8265060178308352278580) (lf 15369281669)) (node (lf 7010591510958326464662) (lf 925806) (lf 16644571256) (lf 7010591510958326464662)) (node (lf 117111747289221) (lf 85772108619804) (lf 15301640278) (lf 117111747289221))) (node (node (lf 819742003801809030) (lf 136904298930389) (lf 1053928081825906716) (lf 819742003801809030)) (node (lf 828759099600830600) (lf 15504023753) (lf 9150566944242804670516) (lf 828759099600830600)) (node (lf 12953526425) (lf 1859763) (lf 123158724870216) (lf 12953526425)) (node (lf 13490495625) (lf 981884783653765174) (lf 128657893703776) (lf 13490495625)))) (node (node (node (lf 1335443) (lf 129756131000460) (lf 954873082366558280) (lf 16845832368)) (node (lf 1286173) (lf 1126021967331868826) (lf 954857684774584364) (lf 1286173)) (node (lf 12953460909) (lf 9224444023324234498250) (lf 116560447045686) (lf 12953460909)) (node (lf 141300197744817) (lf 991350) (lf 125358016593996) (lf 141300197744817))) (node (node (lf 1155211) (lf 14295916739) (lf 125354526933078) (lf 738675010679635994)) (node (lf 1351717) (lf 17181712600) (lf 136350985551916) (lf 1351717)) (node (lf 6863008549520194945170) (lf 62129856929895) (lf 954875284074168396) (lf 6863008549520194945170)) (node (lf 46734412161093) (lf 17249018049) (lf 8634112170965712289876) (lf 46734412161093))) (node (node (lf 1695879) (lf 1777753) (lf 16107372656) (lf 1071965570347876394)) (node (lf 15503646887) (lf 6778552356) (lf 112162266251316) (lf 15503646887)) (node (lf 106115288719541) (lf 974899) (lf 112163608428616) (lf 106115288719541)) (node (lf 8412670170696942895236) (lf 102264783069242) (lf 16643981398) (lf 8412670170696942895236))) (node (node (lf 118759605084310) (lf 136903762026649) (lf 125354795368476) (lf 118759605084310)) (node (lf 368676) (lf 1974503) (lf 9150593965840568942644) (lf 368676)) (node (lf 34638576050203) (lf 2007269) (lf 8855491107652069310536) (lf 34638576050203)) (node (lf 120410416455883) (lf 1053958870097805396) (lf 126459138850916) (lf 120410416455883)))) (node (node (node (lf 9463472261) (lf 14966972615) (lf 1035937875659374664) (lf 1441928)) (node (lf 10537353356) (lf 123710025195727) (lf 981879282807259180) (lf 10537353356)) (node (lf 1466419) (lf 1126030764498763978) (lf 119858981978166) (lf 1466419)) (node (lf 140750441922736) (lf 17249018073) (lf 128656551526476) (lf 140750441922736))) (node (node (lf 112710479093893) (lf 981901281160872082) (lf 1117012564556841050) (lf 12751831102)) (node (lf 15369281699) (lf 15772459235) (lf 100067638165556) (lf 15369281699)) (node (lf 3557064724) (lf 131407411994831) (lf 14228652116) (lf 3557064724)) (node (lf 117111478853827) (lf 1157561459784024256) (lf 131955623329876) (lf 117111478853827))) (node (node (lf 10403111059) (lf 53332287348809) (lf 7527082315773431414812) (lf 999917876880851032)) (node (lf 1368201) (lf 15369543845) (lf 8634031088580233429044) (lf 1368201)) (node (lf 16711622839) (lf 2007267) (lf 116561655005256) (lf 16711622839)) (node (lf 1035937878814244998) (lf 136349643530360) (lf 126458467762266) (lf 1035937878814244998))) (node (node (lf 50031738724379) (lf 136903761928345) (lf 131951865233436) (lf 50031738724379)) (node (lf 96768634421388) (lf 1974501) (lf 126455917625396) (lf 96768634421388)) (node (lf 137451504287898) (lf 8121147495) (lf 136352864600136) (lf 137451504287898)) (node (lf 129206509461699) (lf 900805697582202908) (lf 128658296356966) (lf 129206509461699)))) (node (node (node (lf 13221601413) (lf 7583932489) (lf 1008918476918358092) (lf 118759604944984)) (node (lf 14966579355) (lf 1008928926708908190) (lf 8265123224305089069100) (lf 14966579355)) (node (lf 12550840499) (lf 15906726061) (lf 126456051843126) (lf 12550840499)) (node (lf 14161584323) (lf 2056427) (lf 1008922871206690900) (lf 14161584323))) (node (node (lf 918820095354028164) (lf 48384216547396) (lf 15033630816) (lf 14898937876)) (node (lf 11611185285) (lf 15504007331) (lf 9150485879449511854132) (lf 11611185285)) (node (lf 134152768102564) (lf 1080995317913600174) (lf 1117018064799334500) (lf 134152768102564)) (node (lf 125907840344261) (lf 3318163) (lf 14630469718) (lf 125907840344261))) (node (node (lf 14161240211) (lf 66526963769429) (lf 8633995046589074866204) (lf 14161240211)) (node (lf 1351817) (lf 16577781927) (lf 1053941275965440052) (lf 1351817)) (node (lf 136902151184565) (lf 2023603) (lf 13422477384) (lf 136902151184565)) (node (lf 5973286983) (lf 819754097556504628) (lf 8634103170363527299168) (lf 5973286983))) (node (node (lf 102814874558611) (lf 1117012018828214424) (lf 100067101294636) (lf 102814874558611)) (node (lf 12819243183) (lf 2040049) (lf 109963377180726) (lf 12819243183)) (node (lf 106115691372719) (lf 7986798647) (lf 13690912844) (lf 106115691372719)) (node (lf 8634058123378647646346) (lf 11543969836) (lf 136355548954736) (lf 8634058123378647646346))))))
set_option maxRecDepth 524288 in
private def p12504 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x954233472384be0e4a1a7c34f071d1c8629585cc8dd3179c29585ca88eb11d42da86e90b950fe603183f88e3f04441a4455184b2098c2a846b989d214ac27145358a6a176411486b883a30db40e8471d842a1a02033c06700e11b461b686d08e370cbc2d9471986f20e4216dc1d305b51c5e1c6837909c51c560d986688dd3018c36d46b98d72018c23a46b98b961ae42fe464b8bea178c374851c8c7b044c34043c781820b62012c025004601b41e3863c8abb097412f82510ab90fb621483e184b2108a1eec3e107ba02441f6463f849e0a94325823d0c7d1c4e32f84b68e23097c27d428b83620f4a04fc09f05151c3e0ad86bc81970074065470d81061c2e147836902ed0f7e05883de8e1306d410142bf81060afa383c12502911c16133821080cf01cc0334703836a1b922d8c56d0362164a2c8c5b1036a164215fc22d051d067e1b5819f057e0052340c3b306910a2e109828a861f0c7416081f3061d0cf61d8868086770cec029833c8e03007c01e46ff8036079c01646fd82320d5237dc3ad0751185e37d80230c2d1bee07080230c311be612783928def037409e46f187620ab2357c0b1026d1a0619283a8869f0d3c09a463787660fd2319c26307250a2e145829e8c6308a411f462f81620b3a1e4c1190791182e012806a8097013c02582a0802f005c01643d180b601a21e5c15303290f1e1e383d100c60f2a1fac3a307510fa6126822f03990f9e0d983e585660b221f1c1b105910f7e16583db86960e3a1ebc39f0c16041419e43d385620b22183c32f056a0c1a05ec32b007603ea03bc0bd027d00061f4807700020fd21e4c37f056a0d52148c03300620a42000c3af0002011c022818b032901de00086eb079e0f6c03b83e307ca05be1bc86ae80ef1bc41f38077005e00c431840f7836a0b22000c16907ae00040b780f702ce0f2207bc10f005e0f4c07b43d584ca091a1e9c0af02b60e3c1bd868107bd0f3e1bd838e879b046409a4001800205be0b383ce8003059c000815b01da00cc017800d006218cc074816f07aa0f3434c80cb07a602c4317416f8c66011c022802f02de062c31b420d806600bc1064633805e18ca37ac1ed060d1bc601980310de11bce05786808de308b414943d782ce0f5a377c2b305951bb61b983a88dd700bc01880968dd3097c32f46e784be08a4120464d803e0102325c64b054a193210cc21903b11b9615982cc8dc7026c02b806881e703cc02046e182f604940b946df81fe062a36ec21b05391b6e113825104811b6615883548daf0ac416546d5821e0662369c15d02751b461d783a886330c641d446cf87420ea20e8c3ab0751072e0e5800703a11b3611682488d9706b410146c9823e05da363c22d04951b1608f813c8d8700ec04c46c182ba04fa35fc1c504951af6062813e8d77071416c46b984aa090235bc083051d1ad61d9811503311ace1d983a8869b0d341c646b1835a0b22084c10900a9024603180908d5f09541c646ad82ce0662355c37907191aa61b883a886170acc18546a784520a2233fc1fd0cfe080234cc31b0d311a9605080648d270b0c34941a7834e06941b546a3823a04e2350c31d0629061e0c3869f83121a7609281768cc7028c3314333866601520a2c14502860daa331c1050cc51a6e10b81d88d330adc18a4697842e075207ac0f507511a56082834087870c7c07c41a1863a0ea20cfc1a1033e0daa1dfc1050311053608c8132828f051c1af814c873b0efc1e141fb806607ea020c02f008104f61b9813c83ff00cc0ff4311873e0c42068c02701a109261b88248851f0e841474315873e0c52148c3a105210a4e1d08292851b0e841464069804a01a2016c023005900fe017803e807b00bc01e4043805e010a032c02500c90b661b782d8849b0dc4126424786e2091a125c37104950c4e1cf8312862f0e7c18b430f873e0c3a09dc373027504fe1b9813e82730dcc09c421186da0e720bcc3a302f105ce1d18172811700c40454089806202220ebc02903ad076601481d881570dcc05541a383460842349c2c10029019e01280668c0b0c7c07d46038c0a038c301411b82360d52348c21705c11a3e13982ae8d1b042c02a41fd806607f2344c2210bb508060198200878b0e8c07f8688850f08ac14a82868557093c15540f1805e03c41e2468b823604d21a1c2ef06851a161d186850d1302740c5468781c2065a342c0ff0c091a0e11483548d03046c099467f833a083a33ec05103150f1600e803c877b0f141de460f83620b3a302c60501ca183a1dcc3c5077119ee15983068cf3093c1c64665818a1992046c031011912ae255867786ee0e3a33ac377071919c61b98670872309641c84673844e0902338c11d027519be1c2836d075e05541ce40a9815200520b2c36d023e059409d4175874605d2086c10d00a90b160078011058919b61b08357075119ae19381c5041119a61298667844e08fa332c37302b604e20bbc3a302ed075601481d48157047c09c40498092013c00a40a9815202ac1b54211805208440ea46638436015214ec10106810a6e1da83a881930a74028829a8177032405d8014850b07b4142466183da0a2202fc05f0129197e1bd83908cbb08bc11880148a730e441a781328a570a5411582848a5314a412c825b0a5514a629482630a71196e10f82230b0d) (ReplayFast.packedGroup 6 0xe9c156803e80c306d4318403f804a0c8c190806105d6024401f802500c20c8c19081eb07d607f4175805100a607ac043808b0452090c37087090a0e0f242c9408783e2178a030c03f004a0c8c1908087007e0094192832106460d14030408585661bf423d406183d60fac0fe805300a207fc008808502da03b4370864b0116023c03080f6811f1c242c4408b8e12160a042c08f010a0fac04580f6804b0bfc012409185fa17c42cb85f7051615c2012c6f1004a024417b85f109f212b42fe82e30bcd021e2ec80870be1024617b803f004a17c407585d9010f17f42f385970452097c100402585fe0bdc01f8087004a04441d882a7049e0bbc04880b90be9090623884828223021c1d8803f054e093c27a84e9045208fc0d9810c804b021c1d8803f02221c7c10a867f00760092088c3b103fa04441a4417d80ea05da048c1eb02fa0e341bb837b0122147a0bec6750bad021e17b8086814b06bc12e863080f3033c0be406184be08a433d867504821a9c030833100f20ee41e04087814a021c01f81eb050a0bd41ce85f5095e02c40a686a70616148a1cec34502da0ef433d834f00c21a9c03c83bb073a19dc19843bd8bc6097c1c6837b0d4e1474185c0750d390bd62e985dd0baa1284171c25f016214e2142c4e909f613ac048c125012103b60fe805300a207ac07682438d4e01d40c3817481ef17d4384859c81db160c38485d4814b00fc07b80a501d7024c01240a583d602942fa83dd0b3902961a2816d014a178c2c485d30452080412a85c0814b07c4076825f061619ec33a833107820ef407580a50a7107c62ea858f04520a1414a85c681ef021c01f845b09ea13a427d84f10452097c10084cf0127044405e408785ee021c04984f900c617c435784ac81270bdc01f808f004a021c2ec85f109f2165c1148063036a090a045c06301160f34357851d0baa1ca4155408b89421b9c252408785ee024c047808b004a021c39586ef07ce02c424382fd095d02e623884ae812714cc043408b807e07f40ff82150022024c0288053011e0212043c531007e07ac04382b30976022a048c72902ed022e27484b704521a9c1bd835500ea045c0bb408789ea0b8c17a84f703e21302042c08b017205d201fc085007e0c8419280870122124c2d580ef816203ba048c087010a00fc19085ad08e20c9424a408789b6021601f832306420c940f5870d010a021c236845908a6119c22f408786460c841928091010e018c357806307dd024627980630b861b6c37885de810b07ac07b8709007e0c84386846f0122021207bc03f0e1a03dc191846081ef021407b803f06460c8403184c681ef00fc1f980f706460c9424643f386420c942544301870a05540a4408583d600fc191832107d500fe17b803f010a136c23985b4810b0bdc042413584aa09842ac4085826a0e8c3938135010a00fc180870d08b611c422a4301874607442fa4135810a0c041d8813486031c341c9825504be11920cbc0830129043618084c0812704543404085807e024c26580630a6a021408686af00c60f3423f410d810a018c1e6851c810b018c04286e10d5e0bfc241408580c607bc1d180330b0e14fc155817b03a202141f9810d032d14fe17f853e8b0f0ec41d585e10db6171229ac4cb0a67018c1a744cb899613e2275c4f104be1c4a265c4cb09d512ee37084ba89d713d4275853185fe13ea275c4eb05da0f9c26044eb89d613c4153824f009d13ae12f804e89970ecc25d44a7816204ca049c0930b6a0bdc049803f09b611ce24a85ad08e302c43774467816206d42338473059a0ac4175847088cf0b341a88467047d024e17b870d012607ac230870908dd1266058814c891702c43578393047a1b921f7c48b094e06d412182270931024e1f780630125131e357858e8123024438543ef85ee07ac1f5c4f50e12133a155c12502f605e20bec3870e0d021e2798709099500fe17f817d0e1a021c01f8536826b0aac1c940878de205f4386803f026a021a01fc11301f203ec00e803e826b0444060408782fa1c340f583eb010e17843848586810f04d40438392826b0fbc0318135022e05dc048c07501210fbe2758709098d0fae0be81eb0e4614fc384853081ef0acc07b43dd8e06044405780f8878f02bc099435987620fd21a4c21506910d0e1138201836a08fa0f8c2610ce905f6386802585ee0092060c0c101f104260ce83c68173022c34f40258de20092043c25508c900961d181d1004a021c0f580b90a6a03d608880f9015e1bbc2a040b98d7213c2043c3a30766044c07c80fb0e3a03d41008359002205dc0b98039813a022a012c03303e207bc3858087010a009430b8109007202e407c40258e16021404381ef03e205f4012803306860fac019810901f202bc377853286870fbc1a140258e161bc403a85d10c7a08141ee863f004918f608880fa804b0e8c0e88025060209e22e8c03303de1c2c042808703e20d0a01cc109002a00e407d4343821203e407d8039016600520bec1ef07461acc1ac817302fa0d0c31e45bb8ba209642dd451586f6145239ac1ad04951cce2f185c70a561752398c08b00a20802397c1c704951cb612c865e8dd317640f586e88e570bfc2fa404f8cea13da005c00b009d1bee1b686fa8e5301d4353472783a217f2392c1ad07c9013e027820088cf)) (q (ReplayFast.packedGroup 6 0x29615983548127020c0f586b6809f020c0bb404d82660d4c1654027837a0902005c197001500960278292803b1bdc09d400b85f60be4005811f0cca0be4012801d009a16a402682f9004d013600e814705f201342c185dd0ac606bc1318092809b0be40a680a5009a16720a6c04d0aed051e2be821d0aad04d6258872d09a104ae1d3819880170bec005411182ce01ca049c34d047d017e0f68202804f009c2f6400b8016017c00e85b9012a01d404985810ac206bc33485bc81271a9c2ce81ed0bf9017e00e812d0725013639180278ace174c01382610c61009e2c481af0acd002e193800b003a1c34041814d0542009c0f78293037e08940d6812d072608fc2dc402783de0822005c6eb004a002c0e481bb0126009c0c6804d06be05ca026c01d009a0b92013c00b026a0dbc19380250c6e00740df8279028e009a026c00f046e0702014c12b02e5009e00e82d705a21bac0e481bb012a017c03f82a7004e0d7c16f80ad053d009e1b781c1022201240138029009a0cfc17042a78712070414fc3d9054d051e04a86e300dd04d63708024825b04b42ae85510b7104b609681350bd904b62cf85a704b6154a012c09305ee0eda005c2fb01920074012812d05560a7c0648025025a002c04983b7064e0ae416c80dd01a60ba41558011028e025403a82bb05d70e3415fc37b06ee147a005c2ab01920094096801d00160a7e2ae83ec80170c9c107802f006e0324012800b054e04ac0bb8075003a0a7c0e08375025a0aac1c682bb886e0a1c21942ab819200940968093076e0c9c15d801105720b6406e80d3028e0afc2f64147855605ec03d8065028d0aee193820f005e00dc00582bb054d002e005820885770aec05b82d8853f0da414f8236825b007413c8327025a0ae416c80dd01be01ca096c093076e0074193805f04120c9c10786e1006e00bc00582a703820ba41c4405f80be08da012c01d064e0094104401d803a071409642e58c2e0a9a16ac2d504c6095c27042d5897e096425e413d89ce096426e40bb856a0cbc184401d83fa0072027c2130541007617c801c80730964201401d809e092c1b28369003a0934127803905aa04f41c984fa803b0b6404c801d0081013e17b8093076e0b941938039049a092c14086eb049e0d94117823105ce1aec104800b0176013c27d42e5864e092c04a83650d76037c37086e301ba01aa171c03102e90b3612c826308210afe1448284854f04ac00a829f80fe05da144c41304b610b2096c64d013104ae095812d00290a161c681ff86f20dec2894039807207f611682bf010607ae1498213029a0a820e0c36f074604ac15d836a807307fc0e083a3007207f42c185dd03d61a220fec28503fa0a242bf81ed0b9e173418382e50b910a261438075012907f60fe85fa850b0e8c0f5859d0bfa07b429585ce807300e4335425d85f217720e0c0ed03820e4c121c25904c6157a120c26d04990806127824c83ff179c2e98039074606a42f681eb0bd619ac2c481ed060e08020f5c32103a106a604785c0813f089412340398072084c04f829f029b028c0ba4039826200e2049c36f064e0fd201cc241057e024c01c81eb04ba00e4049824103fe0afc0f5814d0a5617743968516829b0afc01c81eb0b9a0c1c0d48327038a090c16c80af029a0ba428f41ff857e07ac0ff825d85ca097418385d70a56172212ec7210bb507fe37081fe848300e404982410dc207ac12e82e50bd60c1c2f2425d8bda0f3c28c424386ca1afa120c2bf05f207fa100c2e50bc907fe1b783a3076e0ea419381a883e309bc126419f847a0e4a049c5e7033e024c23a419f8e1a1ba20bec0b10dad04461d180150256067a049c6e9045a024c12581ad0be218bc256409380721ba411681eb0222024c0be81c103e207f6110859683e3165410e856e82fb1b1c3744111845a1afa086c2590b9503b637c824c811f0de41c740398de200e437486f105fe00e401285e70d9a112c136808e812703b42c2408f8bfa18cc2b8403985fe1bc404781ff03fa00e4277808f09ce07ac29584e0807300e4049802503fa023c0868369044a07ac0be82890bb9043617b85f5056612bc05cc0b1022100e601281fd011e07c405c8039021a092a0fec08f03fa07fe01281a983fe06740d4824a83fb07f4012808f05660804358824a840307ac112836902ee01d4144816d871e0de42df403986d208c40b6803902ed07f601281f106460dc41ac41f1811e07ac17b873282f30ddc1bc85c882db0da411782310e6205e2086c323040a18f207bc36702e5023e012837103d608b40478637064603dc08680ed0999043607b8025011e04341b88637064a12ba086c025011e03dc238810c82231cd4166410d845a0dc431b8323064207ac2c68445021a09b43658246821b1634366856904d208742f040f781ee023c012822d06e218dc191832103d6044419184cf05660f8c086411181da132207bc08f004a08b41b8863706460c8419281eb022205b437082b301ee11c41f182ed090d05b61b88637064a11c4255411181da163a07bc3cf0a0d03d61bb8592811f0bdc04780f5097209042fa80f5804a08b437c824881db1cd410140eb815e1bba048c26d0aed023e19280f48117093c124403f8042092a012c2ff004a16e4012803e810f08ac2d0403f85de19dc2d94025804a) (ReplayFast.packedGroup 6 0x2420ffc1670da60da402783c904da09a433883d906f20dec0ff84fd043a14021ecc67907910f460ae867106150f2636983c186d209221dec05303150eee1bc8514846b19741254233846a08cc00a4171813a05c402e43a98a9615e40d9858a874f0a542af436189c6095426d435b858207e418b4357841e106a056c2c301590566004836502b107ee10a81fa817f02cc05f801480b301641a24335849e0b96355851507190b6e1c0852280170e9c005429986ae0a620d2c39f0669044e1cf82e48047044c16d40198046006209ac26901d503fe09a80fe8337066c0d24205803e067410281cc831f063c1d4433f86b6077c19f435b8c520784312429986b60d9c1b0829887730e341a583e280170ca4005406980ca02a403443b187a20922194c32b07e90306194810f01810cbe2fc85ff065e17f2081c3b50dd90346073810301a104e609c835f04210e9e18e83f485b30c6c16c439d89360c0c242405f875e017a0d3c1a703a903a60ae8138817703a405d439182c209241b4822f0462021a19ac31f0da10a660d381d680fb0a6403e4333863e03f218cc39f0631097e19a833284a30e9c0c9416582ca10f42148251086508de092823682cb097c0b2842484bf097c1f04389876a0652180c2bd056e0c12104c3af04120c021bac0a305410d6618f831483eb07d4350434d86760d0410a831485b30adc16c4349800e00b20d2c1a504950d16050806884070164101433f83ba189a044c08908550cc60bb809d02e502261fc840480bb01740444323856a1bd2190c26504910c2e1858000806300c434e430b80621b22097c013002204ba0e8c32503a10c261ed82c8841303540c941a981c60662014c1a9087d00360a4814b014208240324009838a091a002c013001a00240028028820b086c082430782a21a8a082c105067d0bf61bd837909f90bb600182ec85eb0044001831d06360732176c01103990b9618f86fa85bf0c0c00b409b875a0aba02bc05701350b6e19280f885ab0e7c18e86d085a30314166428d83f20a320a7c14f0ce10b360a786a2804300840cb42bb857a0a4a15cc1e505010aae0b38070854f0d9c1ad814a853f03dc149c31f06210a261da82ac82b30c9c35d40a9870a0eb40ac8288803300640544107820e0152144c2750421061e1348248808b00c40228047030e0b8a142c5cf0aee094c2dc40ad819a02b2131c2550abd08de094808c832f00cc11b40818102065a080c1010621026e04d806484b3047c09d4237833a0052053c24b049a0d741b482310cba09a4053822982961a940a441fd83fa12ba03ec07d051d08960f5813a841f0b3414442098296080e02d836a83fb17f4074852683d7048409180148383049c0948014837f01f404a41a988720a5421a4197846a0a3a084c179071d012e15b831f0622012c08480830e1605d408280a3030d012e15b831f06220c54019836f031a012c084c109063e00ec07e82d7041d042615b831f062a0c4410a810903f5012e041870b02ea012c331418d863e0e7c14d4189885610741298434829b023c2d1413d8e4a093209ac135027a0984211413d882204d612a825b0aad043604783cf0a1103fe214841b04a610ca075c3b5055d02e60cd81d68127056c35a408b81fe0622043c1c9027100e60da8038810b0cbc16d405f82be065201cc1b30a99009e1148086803b0cbc1a3400b803a002c2f180eb003a002c38c85c6803b007408b811f004e00e427684a7094500e600e83690072022c0758027003a049414240398072017c0758027003a049404980b9092211ec24f837b0452021205cc197031900e607582b3004e0074092811f022e12cc269837b01261a0c2724027803a0da4013808b0071009e013801d024a047c075803904be135c2868499092500e600e812501d6009c32f8520804f043404980eb056600740928369007207ac05c81bf049e096413180268073043404980eb003a049408f814d027a00e4389410d821a03ac00e812508e2080c0df410d81d60074092811f029a08240e081348127024c00ec10d003a06a2086c14d003a17b204fc1ad013d013e0dc824a803b0074075810d00bd0076075805f04c60964127801d03fa013c11b8027890a0ff401380950492122403a82250cc108de12780b103de1b9202fc39301d50076075801d046e096426f80eb046e07f400e814d052600e612c803905aa080401381ad00be1312149c0eb046e00740a68208846f03ac00e87168413096438884d08407096412f848e83fb013c0fe80eb0e3216fa0f5c1eb04060e4424b4203872611c42dd413d827a0e4a0f7c1ad049907ae1bc837b0a21072605a80c3002906fe32f847e809f03ac0278723037d0706389865f091611fa0dfc5a502ee01d414385a281d7053400580eb0be906ee0b386b481d7053407584ae81270da404940eb829a17f40a680eb08e213ea0d7c11f02b604ea075c14d0bfa03ac362419781621b9411e813682cb0954216414d82ca053400585e282cb05340d786e1032e05940d7c14d0a79065e2528519093213c20c6c4990a15059608f815f027505360a6800b032e025403a85c7050e17520a6c14d012a01d40cb818d02ca06bc274828709c506be0d7828708e2172a0d7c4710bb1053604a8075032e05320c6c49d050e12820a6c439050e10d20a3c26f0491))) (q (q (ReplayFast.packedGroup 6 0x10f202fc2d7027d014e029815b049a0ed40964053849a016407f815b0c3d00060ad8000807b10642068221082500061b9800100be04fc01e8001010e02ec03380c500a60c2c1fd406786020e7c00c8281020604fc17a80b501b6008403340df81be10ec10f841e810f04fc05d803d018a014c1858087048e00f400c83bb050103a60d182188003000409f40d387061142068c0cf023900061dd800080a70c14069811c800304fc049800101e2014a000c39101d203442bb8391000101de03b835681d300f400c80f10501037e10e8223084103461d781c880ef083c1fe400180020fa201ec15b027e037c01e4033806607cc118406782560c5201ec06706e600f402fc3b3063100f60ad803d027d014e0628304807b031401e83d103260c1201ec15b027e00f41788067029e0ba4061805f00a60bf420d405f857a072c0e7819d0d41014e01e82f104fe019c19f81a3057a034201ec15b057e0b340748121007a0ecc0ae403d857e0b34074812102b600f40a483af05e201da01ec06708220afc07483670246048402f82d1059a00f419c830500a60cfc0d180d185ba0c5a029c2bf02b602ac01e82cd04f2014c1e0405f85b2065c34c4053876a0f5201ec2bf021e104401e815b015603a409082cd061607ac091836706d2019c17882f9086e017c02980d105a206ac0fb869485a3072c0cb86a081a30c3c18b835b039607dc1ba820901a218ea10cc219062d0afe06d814901b6064a14ec34d06210a36105829d069a0b04024420b86220c4c01983da8327057c017415d822a0bbc03b405982ba01640ca40678126019a096c12d0c3d014e02981d880cf019c042c15b027d019e0988067018a05042124067810a0e2c03380ff02820e4416882ea80cf019c0ae80850716064c351839101c60afc1f9828c8327037c033414982ba09b413c807280cf02140ae81490d46064c033824f05b5064e0ae86a3071604b41724149818a02140a0c38b07220c1208ec11d070e052408e8387028103462b183a70acd01ae2ab856b0a9e01842b1405982760164035407781a2064a017c3af0331000604280f102b60f241da81a907920ed430486ed00ee000410481a3005e082c387832c805f00bc043824a80030b4c12c8671065a00040dc4209877a18720dcc1b904110f2600c83c907fb10f412b843287f7021c12443c982b6006414080190c3e0c9e00b863883130c9c35440f182be02ee1d783c9033102160788189010a106c0ad808504fe0c8417480bb085102161788085085a007420b4085810a10b205dc3e7088d021617882f900ee06bc1fd808501750fee0d783fa817710c41fe80bb081102161f3808487f7101c1788077084e02ec1fd442d883216dc17c83e7088503c6216815d01e209b221bc15d04da0ed4054827502720364033442d885a10dc2bb82e90b720f9c2fa443f843a166221bc15d04f204b4190442d82ba10b21dec1dd0c35014e029867c8147028c1de8374885b0ebc0788198884b13e41f4c3e9060617f2190c32f064103c609f80f10c690fa62a285fd0bf615c41f482230bcd0d460d9823f847e0d44164435f82be0ebc108835f02750fa60a7815f075e06640ca80db01560f5636f80a305590216221808508810d562d682550b8d027e15982c9013e0d520c3c099006a1b0c0c3826907d10826104813a86430cec32c42db87220baa104c369064106de1bc82da82871bac0db405982860162027c22f009d05560aa8208810b0df4042401982b61af400c43bb81b609b21c8c2e90721070e0e183d484c710b41314391872204741c38151019e05040a4439185e60bf421283bb072200641c6842d84b609842d1439187760e3412d82610a520fc41c885a2884b0bcc17e839304b610d2211c0c3027d0fae103809886431cbc0f5423182c20892043c15b06d208c411780868387070c1f5832085570eec1c7406782c20f0403380a10555104606186c088070ed434743f9821e0fca04ec09d077d06de0ff813b038606dc0f541c18356070200ac231002902de087826c802b031c05b8014874300a432b4003800601020a0c14102950dae1b883a1045a0daa0a0c11d028204ea0e3c24907d6071c12643f582f6065214bc297051101e60bd815300f10fce0b3826c812f00ec04b407782b601da19cc2fd0aed098e1318556866f0cdc19c8054872309a41c84201835a080217ec2fd071d041e03d8106834f073400fc01f013104be09781a687df005c04c42358c2e08d205fc617017d0e4630b839084bf185c12f40218c2e00821f6c6170d19041e30b8106844b185c11241978c2e065a053c617014d07ae30b81ea8383185c0e040558c2e015200ac61700290fae30b865c87c70f6c14943e18ae61534110856487bb018c33940fd865600ec07e419f833e0d3a146c12d071903de07b83588467185c119828d00290f6e30b8692810f185c04342b58372091a101c20300c9021615a808487b303cc04c43d182b60f2606d813e878305741c4438382f20e321bdc3c1027509b61da819883ff092c1b4813a83930e0c108409182ee05d41b3812501460efc149401982ce0dc436986c107a20da41b1835f024602440e480190c1502463698369009e0f24137826d04d207fc04885e10b1a08742b44091879209bc36086d306d2013c05780910c1e1672048c3c904de) (ReplayFast.packedGroup 6 0xe14046818100a619bc13d8025014e038c01440c38dfe092a014c0c900521882059c0d5014f054c017408d82a602ca040c24f01d6059202cc385010100561da83f507120be40688058800703ac00a800304fd0166046832f07ae0622027c2f905d21b8402781d700b20cbc19d85770b9e17e40fe81d30c9d01660e282d9018e029a001c0590005005606f80d10209002606d8159002a002205fc385001e032c04c40b3875e0652043c101051902061d6870480d30494192817302ee0614034808680df04940b981770306030c034c2c100fe0f6c05f80350665000e083800280b30ed436a839f05aa01ba01cc66f04ce093c18182f1002200e402c83510ce601a42ad84710979016604086af092900e6337824f0606016405683510ce600e4122406986a219cc1ce40598cde099c127830305e20db4008805900d2125405880cc815b0db402cc3b500b1020627c84d9003a1352034c2cf05960ac4059405784060b140324053824a05ec0aa4025804a014a00fc00f012a035402b814b046e020400f86c6806f049c0564003876a1b841c282f106da09b41c48103021e03541f68099000600dc1448213042e180c14d80d9040e01a415381c1029501a61b68069058a0512083c3b5020d00961b282a700ae0092024c04f0e5e0122082c3b50d6a09b4075838902060fd4087826501320fb40468289020a085c18283b5070e033c17083650cda081c125406f876a09b408183f50216035400180d900dd041e1368103052e0fb206fc2670cdd034606883b507ea037c046410383020652040c081037e0a8410d86c706b60732046c26d0712042c0c0808d000503c621a841d0e2a10aa06cc38506da00361b28369001902ce16383a9036a03c2042c0850bd210fc2b940ad816602b2066c4db06a21302007c00f024e0334114408181020362062c0c50c0903d613f80ea811b08b40374003812a000c04640f38146171a076c0a301da023c2e340ed81e60044076830901ea040c1a780630af9040e261816f098903d622b819f08b903b618481ad01da0c240da814c81e70c24100839281e306c42aa40e985e6042206fc37100b1036e11782b481b30a44119406f8dd60a5c03740d186e20632062c0f702ea0a7c10a810681870c7c1498331066e0a7205dc1b50362155a05ac43504b61072055c265055d028e17481088143090c050856680a708b4029836a8007000c04c40a184b6170202ec31b073e0dbc14d405380ba0092008c0530ce20042049c6c705721b3201ec0df0079021e12f831080fb096c2df40718b9609542da405382a2014a037c07d00a9017e14c80e880a700440b08163005b0aac228401b803600b2015c2c30055011e339842e807306d42a4402b8056082a019c2ab0a4500ae19d83db061a011c05d40198b6e1c6c2da401180220bfc02f401180220aac00c82f90a8d006600c8053007200cc037801100e2017c13a802b060602bc2a086ef059e0b2c2b881b3056216ba038c2f100bd00e635e80390022150201cc0390032014c0378071060604fc05782cf05961b5c1a583530b220e34086823b036a021c36c8591079e140a043c0f50b220dfc28240718072021c0298071005602bc04940878032014c139827500e300e4182406f84d20dea01cc2f300e20dec1788339027e02bc037808704c200e416740878a1e0f3c2dc40718032014c13a8273067209a4127813f015e01be0388087059d014e02f82ff00be0c0c17c80530ad6017c17c80530be6088c2f1405380a601bc02f801106060bc409f80af0a5a1b5c2d983e70bed014e00c80a10066014a050c30300bd024e16786d70b61014e037805f05f20044296854105e2014a019c13f018600cc18e86a1058208341124087836206cc2bd40858cb60f82038c3b906a215f2037c011003204ec1b4806f028e151a037c33506f501860f3824680bf0044155854680b30e7c0d040538a860ac4164828b036614ba015c3ad0271006620580118002056c02f802b002209cc1e0826d00e2042c05080db00b100460a7800100be00ac088805f0126000413b8011049e0b942ff8053065e0d1a008c1af02b619c4000805f0056056c039805f0032000418582fb02b60c0c20882310022004c12783d100de0c7412880a304660182037c24f00be0064000830b05f61044118806f006601bc0fc830300c30b94030405f82b6017c1da819901b6017c0ad830701560ed41c483d504d9017e000815b06060bcc02f814302ca034a02fc15b0276021c0b88259029e0004042830b018602d4051830306d20a3c062824900bd031613e81e50469021e0ad80870109017e0b2805e80c317742ce85f500c216e2033c0c900cd02ee160820b00920d02043c0db032101be1608314804b009414740678cae17b42ee82950b9d017e06483a080a70bcc000c0530002038c0c9400182b6014c000826d01b204fa000c05f02b6014c000814f027e04ec06c8123032202641a2806f002d016616680ab0315014e000805300ce021c1d7805902be02ec13d83bb02be04fa05dc6eb037207fa043c00100ce0ebc0af813b06c61bb421183d90325019e029800106e6056c02f86eb076a09b41c4805904fe07fc3388099012a108c1e2829b037203ca02fc27900320a02029c35f00a6056c02f815b01260c14068833901d604440a0844d0446)) (q (ReplayFast.packedGroup 6 0x7a00ec023003a00e600f80a0806f01641f1401d863e0e8c01d800b003a02f41db8073016500ce01982f70096020436182e9016a02a2019c0290129007e05182210125007602f83ab0045006e01480968033100c0064017807219ca006c00d002e054c0198011001a0064035401784da0044006806b001a043c00b8007079a001c345813705d2015400f86af00f2023a00cc0070799005e00b800d022a006c00e805d0031007607080e30c45006e36e8288802f00340878011015201ac02a817d00dd003618182f102d2001c00b8643003a19140068614802f05a4003830300361852003c003016e001c02380110111001e00380030022005a01ac0610ccd005e03580630119001e05b809080070ed415683b50006001c343838880070ed402786eb0c06000a003c3b5009e0254342803701560ed402780530132016c1818035002e01043268006816f04d401580aa816b006419180a080d301a4124401d83ba0072041c1df0039015e12b801c8053020c01440318062015a059c2e3018902b6008806a8047029c01186b480ab01542fa40ab80aa1142038c05500e1007e02a801e815301542fc402780aa009a053c0550a8d028e02a85fe814301542ce409f80aa149a04ec0550b9d024e02a85ec812301542dc408f80aa1202046c05508f1021e02a8468810b0154231408180aa17f203ec223003901be02a84ae80d7015427d4069845a00a202bc06900dd00d602d801d074a011c03583ef0069014e1da805305560fe405b816908a100e6129801c806b0eb415681db00ae00d2003c271003a001c34b8034804b00e4012407780720cf2005c039001501ce01c818e806f00e414d402d860606f401b8241005900de01b8303037a0904228406b80720fac14d406584120072030c1b30039017e01c832880470374011403980720394300403980721832021c1e1003900e607080e30c0d000e0088002803b017c2b680390ae2010c17f801d0ae900e6296804300b6093c1d78039073e01841b680650d9e1aa4035406585aa010a030c0110982018403280ef090d01961958043074a074403285750a9e08842b3406580860194054841c80cb0cac2a7804300ca09d420e406580ca0acc27f807301760b22039c1190abe0e0404f4065863e15c202fc2f10085013e02786ac80ab0aac01bc393006e03a41314037802203a41c7837909c6015424e80a307e20e4c032824f016a02840c380ed006e071a02ac38f06f20f7c079403587360822015c26700b500a60b685dd00520c0c2b14029806a177402a80350bba10e4014802b0b4a06b40f84035806a0e4a02ac2f90ba900d601a85d500fa097201ac439006a01f42ee80a90ba6095c2df4035806a093c17880290bae16940f783d2806b0aac2ee402b80560c242ee402b85e20f4c2eb4029805217740b785be80530bfc008802b0bba08e4274802907be128418481b50d86160a015c30300560044274402b8bb6158c0d982cf0162128411185d302260f9c2ec40298b4a11ac2748063069e1772009c0350076015403d807f0786017c009802b010d0086014820500420cca014c31f01ee00a404e83128027004c18f82c3062207ec18a4071836e173a02dc169075e0c0c17f805b04220d74075824900cf16a42ab82230b6d016e11c830305f2016c1d781a900e5019604780a300ca093c2e5813d0b8d0196047801100ca01c41b083550b460f9411e834e80cb098c1c782e702f100ae15e802a80c315ac01cc2f90071010e0218576807315dc1748038803f11f400f851a80bf0cdc15d405b81e2111a02cc03501f5015e178869a80ab020c048870c80a7054c36a404f82ce038c30c404985060322023c27501d5010e1c783790abd00e61c783770ad900a60bb836706b1007e058801e804b04bc0ea401f802212d200ac2630509003e0f180b8801b0d240eb40098336075a001c00305f6000c0518003001a0be400480f4801b0be40a9828100ee0ba417b808500ce0c8415b81f48013054c001800901820bdc027815305d20bdc00a80430c69002617c828100120bdc0424003801a000c181808105e6034a006c00d00060ed4055400d801e038c001800d060605940a9827d0ca100360a98003001e0dc400f800d03d2018200fc0d7001d00361ae800c801f000c1818153001e059413e861e80330424197400f80060c0c0a980930051000e012815300320e1c00783b5019e060401c83ed00060a9c156821b0d21000e00780250302000c01c806500b6007c12480ff0726114200fc025030201940a9805b000609fc1b8824b031e007c1764019801e000c00c403982a609b200cc153003209b2012c00f076a0f2a00cc1150609003e00180770502054c193800300ee0a040a9861e8007054c1d786d502a6003c00180590032038c04486408033054c0078003004a006200fc2070c6900660a982ff05e20cec02c866f049e188c00c8089003e011a012c153004a0b7c31a401f82a6016417f838b003d00960078153000602b4178805f00b2072c10481a502a6016417f838b07ee100420a840f00c600e200fc0890071003e0a9838505e20ebc337836d04f602340bf81810166036401286a900aa030c00f80570daa054c1c2814b02520bfc337827b001e0124196401f830219bc13d8153070a0b5418f80bf003e039a012c1530166) (ReplayFast.packedGroup 5 0xa8019089200340008009002e00642234001803600340108249045e093400b8001004a000c002800b034d000e001800580420012001c0190042000c12680130002009401e805f0e02184a000c00f001a00840348003000e000402b8295054601243088023002200bc03683b100a20072003c007003d000e0728002804b00b400140238056000a010c02900050076012803080330084001400f8032000e00b800d001e000c2e3824f086a008c00e85a28007000c006801f001e009c011801300fa113a013c003001a009c0098066804f00d4001800d0066007c36d8063002601f4113837d001e093c2f984770562046c1a18525004e002c2cd4035801a003c127801109ea101401180cc8067003400a800f049e17bc22480230b6600d42e44003801e000c017400f801a00540078649002a010c041865303b21a6c1548032801f003c01b40338106194c10b8655054a007a018c0330062000201bc6490106191a019c62b010618b2018c295003d0006000853a805f0004205400384ea000a016c399000500ae1ca800280530e6c0014027872e000a011c26f000500860b58002803f000429e401b800214da00cc1570005002603083d28003000c18180030002000c1d7804e80030004004805a801b0c0c0014009801a09ea000c00302d2000c1d786d50006000402d826f07fd000600c800300b609bc1358009035a000420281c50c5e111a00cc00300b609bc135802b05fe00f200bc2f900050026001805b0012038c1cd802e8013000c178805b073609ac0048064802b0bc4001401385fe000a003c00304ce001604d8003814e000c05b801300060014016809300fa028a002c0130071000e0568003011a0274048800500c61b6c0494005800a04c405380910156100c00a40058006029c0038085010e006400b40038006001404f86f30006029c08780ab02ce04ac07c4003814e000c00d802100fa024a00dc2fb0036007a010c0a30026029a00fc04d00a9006e00d8054803b018411f4015813a01ac00a83dc803702c40374013837602aa002c01b00a6025403d807f000a004c0408031063e011404583bf006d004e04a8029013a08ac03a86610d860282002c0950052007400d8053003e025403f8045074601dc019805502e600141b48117024a070c03880a50102004c010803f0469007e0b980950052009c08f806b012a045c0148075003e02040998661015e03f4050401f8036047c0358117012a014c1d18077078e004e18f804500260cca00ec22b0139006e00f801b0126007404080a103da14ac04e401b812e01d400d8093050e027200fc029003e025c050401f8046))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12504 : (runProg 5 (evenMask 217) (s12504,get4 s12504 0) p12504).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  intro h8 h12 h28 h30 h40 h46 h54 h58 h61 h63 h64 h74 h80 h84 h85 h94 h104 h107 h110 h116 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u5 := (R u8 (R u7 Z302 7) 8)
  have u15 := (R u8 (R u7 Z304 7) 8)
  have u23 := (R u8 (R u7 Z305 7) 8)
  have u39 := (R u8 (R u7 Z306 7) 8)
  have u72 := (R u8 Z334 8)
  have u6 := (R u40 (R u8 (R u7 Z338 7) 8) 40)
  have u4 := (R u40 (R u8 (R u7 Z341 7) 8) 40)
  have u16 := (R u40 (R u8 (R u7 Z343 7) 8) 40)
  have u24 := (R u40 (R u8 (R u7 Z344 7) 8) 40)
  have u52 := (R u116 Z2666 116)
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
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have u32 := (R (R (R (R (R (R Z1632 u16 16) u24 24) u28 28) u30 30) u64 64) u160 160)
  have good : Claims4 f s12504 := ⟨⟨⟨⟨⟨(R u65 Z20 65),Z1923,(R Z4787 u12 12),(R (R (R Z5970 u4 4) u16 16) u80 80)⟩,⟨Z632,(R Z2293 u107 107),Z5233,Z632⟩,⟨(R u71 Z1165 71),(R u116 (R u84 Z2711 84) 116),(R Z5455 u107 107),(R u71 Z1165 71)⟩,⟨Z1585,(R u57 Z3034 57),Z5730,Z1585⟩⟩,⟨⟨(R u65 Z71 65),(R u40 Z2044 40),(R Z4856 u12 12),(R (R Z6845 u4 4) u28 28)⟩,⟨(R u71 Z748 71),(R (R Z2452 u107 107) u127 127),(R (R Z5291 u63 63) u127 127),(R u71 Z748 71)⟩,⟨(R u121 Z1270 121),(R u126 Z2809 126),(R (R Z5505 u63 63) u127 127),(R u121 Z1270 121)⟩,⟨(R u65 Z1695 65),(R u126 (R u121 Z3156 121) 126),(R Z5759 u107 107),(R u65 Z1695 65)⟩⟩,⟨⟨(R Z296 u72 72),(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z4889 u12 12),(R (R (R Z7118 u24 24) u28 28) u74 74)⟩,⟨(R u84 Z903 84),(R u121 Z2550 121),(R (R Z5362 u63 63) u127 127),(R u84 Z903 84)⟩,⟨Z1373,(R Z2876 u127 127),(R (R (R Z5642 u32 32) u63 63) u127 127),Z1373⟩,⟨Z1752,Z3820,(R (R (R Z5801 u63 63) u107 107) u127 127),Z1752⟩⟩,⟨⟨Z450,Z2256,(R (R Z5011 u63 63) u127 127),Z450⟩,⟨(R u116 (R u84 Z1014 84) 116),Z2665,(R Z5388 u107 107),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u84 Z1434 84),(R u121 Z2958 121),Z5685,(R u84 Z1434 84)⟩,⟨(R u40 Z1829 40),Z4286,Z5841,(R u40 Z1829 40)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1971 u104 104) u110 110),(R (R Z4817 u12 12) u107 107),(R (R Z5992 u4 4) u28 28)⟩,⟨Z646,(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z5259 u107 107),Z646⟩,⟨Z1212,(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z5464 u107 107),Z1212⟩,⟨(R Z1604 u127 127),(R (R Z3069 u107 107) u127 127),(R (R Z5737 u63 63) u127 127),(R Z1604 u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u57 Z2089 57),(R Z4866 u12 12),(R Z6865 u4 4)⟩,⟨(R u65 Z845 65),(R (R (R Z2502 u80 80) u104 104) u110 110),(R (R Z5302 u63 63) u127 127),(R u65 Z845 65)⟩,⟨(R u121 Z1277 121),(R u126 Z2816 126),(R (R Z5589 u32 32) u107 107),(R u121 Z1277 121)⟩,⟨(R u65 Z1703 65),(R u126 (R (R Z3210 u94 94) u110 110) 126),(R (R Z5773 u63 63) u127 127),(R u65 Z1703 65)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z2185 u74 74) u110 110),(R (R (R Z4897 u12 12) u63 63) u127 127),(R (R (R Z7449 u16 16) u28 28) u80 80)⟩,⟨Z910,(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),Z5367,Z910⟩,⟨Z1389,(R Z2928 u104 104),(R Z5654 u107 107),Z1389⟩,⟨Z1757,(R Z3984 u12 12),(R (R (R Z5810 u63 63) u107 107) u127 127),Z1757⟩⟩,⟨⟨(R Z545 u107 107),Z2281,(R Z5027 u107 107),(R Z545 u107 107)⟩,⟨Z1032,(R u116 (R u84 Z2696 84) 116),(R (R Z5396 u63 63) u127 127),Z1032⟩,⟨(R u84 Z1438 84),(R u121 Z2963 121),Z5696,(R u84 Z1438 84)⟩,⟨(R u116 Z1864 116),(R (R Z4420 u63 63) u127 127),Z5850,(R u116 Z1864 116)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u71 Z2016 71),(R (R Z4840 u12 12) u107 107),Z6692⟩,⟨(R (R (R (R Z677 u6 6) u30 30) u46 46) u142 142),(R Z2345 u110 110),Z5270,(R (R (R (R Z677 u6 6) u30 30) u46 46) u142 142)⟩,⟨(R u84 Z1221 84),(R Z2767 u85 85),(R Z5473 u107 107),(R u84 Z1221 84)⟩,⟨(R (R Z1653 u80 80) u94 94),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z5745,(R (R Z1653 u80 80) u94 94)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R u121 Z2119 121),(R (R Z4871 u12 12) u107 107),(R (R Z6922 u6 6) u28 28)⟩,⟨Z882,(R u57 Z2509 57),Z5317,Z882⟩,⟨Z1288,(R (R (R Z2850 u23 23) u39 39) u63 63),(R Z5606 u32 32),Z1288⟩,⟨Z1724,(R u126 Z3304 126),Z5781,Z1724⟩⟩,⟨⟨(R u71 Z331 71),Z2243,(R (R (R Z4903 u12 12) u63 63) u127 127),(R (R Z7693 u24 24) u28 28)⟩,⟨Z969,(R u116 Z2589 116),(R Z5373 u107 107),Z969⟩,⟨(R u84 Z1422 84),(R u57 Z2945 57),(R Z5663 u107 107),(R u84 Z1422 84)⟩,⟨Z1764,(R Z4010 u12 12),Z5819,Z1764⟩⟩,⟨⟨(R Z597 u80 80),Z2285,Z5047,(R Z597 u80 80)⟩,⟨Z1114,(R u116 (R u84 Z2701 84) 116),(R (R Z5402 u63 63) u127 127),Z1114⟩,⟨Z1485,(R u126 (R u121 Z2997 121) 126),(R (R Z5704 u63 63) u127 127),Z1485⟩,⟨Z1902,(R (R (R Z4620 u63 63) u107 107) u127 127),(R (R Z5859 u63 63) u127 127),Z1902⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u71 Z2022 71),(R Z4846 u12 12),(R (R (R (R Z6783 u4 4) u16 16) u28 28) u80 80)⟩,⟨(R (R (R (R Z704 u74 74) u80 80) u94 94) u110 110),Z2431,(R Z5281 u107 107),(R (R (R (R Z704 u74 74) u80 80) u94 94) u110 110)⟩,⟨(R u57 Z1239 57),(R u126 Z2800 126),(R (R Z5493 u63 63) u127 127),(R u57 Z1239 57)⟩,⟨(R (R Z1658 u80 80) u94 94),(R u116 Z3115 116),Z5750,(R (R Z1658 u80 80) u94 94)⟩⟩,⟨⟨Z292,Z2136,(R (R (R Z4882 u12 12) u63 63) u127 127),(R (R Z6997 u6 6) u28 28)⟩,⟨Z897,(R u121 Z2541 121),(R Z5350 u32 32),Z897⟩,⟨(R Z1336 u94 94),Z2864,(R (R Z5618 u32 32) u107 107),(R Z1336 u94 94)⟩,⟨Z1743,Z3443,(R (R Z5788 u63 63) u127 127),Z1743⟩⟩,⟨⟨(R u65 Z427 65),Z2248,Z4948,(R Z7765 u28 28)⟩,⟨(R u84 Z1008 84),Z2611,Z5379,(R u84 Z1008 84)⟩,⟨Z1430,(R u121 Z2953 121),(R Z5673 u107 107),Z1430⟩,⟨(R Z1816 u107 107),(R (R (R Z4046 u12 12) u63 63) u127 127),(R (R Z5834 u63 63) u127 127),(R Z1816 u107 107)⟩⟩,⟨⟨(R (R Z620 u5 5) u15 15),(R Z2289 u107 107),(R (R Z5056 u63 63) u127 127),(R (R Z620 u5 5) u15 15)⟩,⟨(R (R Z1124 u85 85) u94 94),(R u116 (R u84 Z2707 84) 116),(R (R Z5414 u63 63) u127 127),(R (R Z1124 u85 85) u94 94)⟩,⟨(R Z1499 u85 85),(R u57 Z3021 57),Z5712,(R Z1499 u85 85)⟩,⟨Z1914,(R (R (R Z4750 u12 12) u63 63) u127 127),(R (R Z5868 u63 63) u127 127),Z1914⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R (R Z1949 u6 6) u46 46) u54 54) u166 166),(R (R Z4790 u12 12) u107 107),(R (R (R Z5972 u4 4) u16 16) u80 80)⟩,⟨Z635,Z2295,(R Z5245 u32 32),Z635⟩,⟨(R u71 Z1172 71),(R u116 (R u84 Z2712 84) 116),Z5459,(R u71 Z1172 71)⟩,⟨Z1590,(R u121 Z3046 121),(R (R Z5731 u63 63) u127 127),Z1590⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u40 Z2047 40),(R (R Z4859 u12 12) u107 107),(R (R Z6847 u4 4) u28 28)⟩,⟨(R u71 Z751 71),Z2454,Z5294,(R u71 Z751 71)⟩,⟨(R u121 Z1271 121),(R u126 Z2812 126),(R (R Z5508 u63 63) u127 127),(R u121 Z1271 121)⟩,⟨(R u65 Z1698 65),(R u126 (R u121 Z3157 121) 126),(R (R (R Z5760 u63 63) u107 107) u127 127),(R u65 Z1698 65)⟩⟩,⟨⟨(R Z297 u72 72),(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z4891 u12 12),(R (R Z7129 u28 28) u74 74)⟩,⟨(R u84 Z904 84),(R u121 Z2551 121),Z5363,(R u84 Z904 84)⟩,⟨Z1379,(R Z2877 u127 127),(R (R (R Z5646 u32 32) u63 63) u127 127),Z1379⟩,⟨Z1753,Z3824,(R Z5803 u107 107),Z1753⟩⟩,⟨⟨Z459,Z2259,Z5019,Z459⟩,⟨(R u116 (R u84 Z1015 84) 116),(R u116 Z2693 116),(R (R (R Z5389 u63 63) u107 107) u127 127),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u84 Z1435 84),(R u121 Z2960 121),(R (R Z5686 u63 63) u127 127),(R u84 Z1435 84)⟩,⟨(R u116 Z1847 116),Z4332,(R (R Z5842 u63 63) u127 127),(R u116 Z1847 116)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z1972 u104 104) u110 110),(R (R (R (R Z4837 u12 12) u32 32) u63 63) u127 127),(R (R Z6348 u16 16) u80 80)⟩,⟨Z647,Z2336,Z5264,Z647⟩,⟨(R u84 Z1213 84),(R (R (R Z2744 u54 54) u61 61) u181 181),Z5466,(R u84 Z1213 84)⟩,⟨(R Z1605 u127 127),Z3071,Z5738,(R Z1605 u127 127)⟩⟩,⟨⟨(R u84 Z187 84),(R u57 Z2095 57),(R (R (R Z4867 u12 12) u63 63) u127 127),(R Z6866 u4 4)⟩,⟨(R u65 Z847 65),(R (R Z2503 u80 80) u110 110),(R (R Z5306 u63 63) u127 127),(R u65 Z847 65)⟩,⟨(R u121 Z1279 121),(R u126 Z2818 126),(R Z5591 u32 32),(R u121 Z1279 121)⟩,⟨Z1706,(R u126 Z3301 126),Z5775,Z1706⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z2187 u74 74) u110 110),(R (R (R Z4900 u12 12) u63 63) u127 127),(R (R Z7464 u16 16) u80 80)⟩,⟨Z915,(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),Z5369,Z915⟩,⟨Z1391,(R u57 Z2939 57),Z5658,Z1391⟩,⟨Z1759,(R Z3986 u12 12),(R (R (R Z5813 u63 63) u107 107) u127 127),Z1759⟩⟩,⟨⟨(R (R Z593 u74 74) u80 80),Z2282,(R (R Z5035 u63 63) u127 127),(R (R Z593 u74 74) u80 80)⟩,⟨(R (R Z1044 u5 5) u23 23),(R u116 Z2697 116),Z5397,(R (R Z1044 u5 5) u23 23)⟩,⟨(R u84 Z1440 84),(R u121 Z2964 121),(R (R Z5697 u63 63) u127 127),(R u84 Z1440 84)⟩,⟨Z1871,(R Z4430 u32 32),(R (R Z5851 u63 63) u127 127),Z1871⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u71 Z2018 71),(R Z4842 u12 12),(R (R (R (R Z6716 u4 4) u6 6) u16 16) u80 80)⟩,⟨(R (R (R (R (R Z678 u6 6) u16 16) u30 30) u46 46) u142 142),(R Z2346 u110 110),Z5273,(R (R (R (R (R Z678 u6 6) u16 16) u30 30) u46 46) u142 142)⟩,⟨Z1223,(R Z2769 u85 85),(R Z5474 u107 107),Z1223⟩,⟨(R Z1654 u94 94),(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R Z5746 u63 63) u127 127),(R Z1654 u94 94)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R u121 Z2126 121),(R (R Z4874 u12 12) u107 107),(R (R (R (R Z6934 u6 6) u16 16) u80 80) u85 85)⟩,⟨(R u84 Z891 84),(R u57 Z2512 57),Z5320,(R u84 Z891 84)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2854,(R Z5611 u32 32),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z1726,(R u126 Z3305 126),(R (R Z5782 u63 63) u127 127),Z1726⟩⟩,⟨⟨(R u71 Z332 71),Z2244,Z4933,(R Z7741 u28 28)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R u116 Z2598 116),Z5375,(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u84 Z1425 84),(R u57 Z2946 57),Z5665,(R u84 Z1425 84)⟩,⟨Z1773,(R Z4028 u12 12),(R (R Z5822 u63 63) u127 127),Z1773⟩⟩,⟨⟨(R (R Z598 u74 74) u80 80),Z2286,Z5052,(R (R Z598 u74 74) u80 80)⟩,⟨Z1118,(R u116 (R u84 Z2702 84) 116),Z5404,Z1118⟩,⟨(R (R Z1495 u85 85) u94 94),(R u126 (R u121 Z2998 121) 126),Z5705,(R (R Z1495 u85 85) u94 94)⟩,⟨Z1903,Z4686,(R (R Z5861 u63 63) u127 127),Z1903⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u71 Z2023 71),(R Z4847 u12 12),(R (R Z6840 u4 4) u28 28)⟩,⟨(R u71 Z742 71),(R (R Z2448 u107 107) u127 127),(R Z5283 u107 107),(R u71 Z742 71)⟩,⟨(R u57 Z1242 57),(R u126 Z2803 126),Z5497,(R u57 Z1242 57)⟩,⟨(R u65 Z1689 65),(R u116 Z3117 116),(R (R Z5751 u63 63) u127 127),(R u65 Z1689 65)⟩⟩,⟨⟨Z293,Z2138,(R Z4886 u12 12),(R (R Z6998 u6 6) u28 28)⟩,⟨Z899,(R u121 Z2542 121),(R (R (R Z5351 u32 32) u63 63) u127 127),Z899⟩,⟨(R (R Z1337 u74 74) u94 94),(R Z2872 u127 127),(R (R (R (R Z5624 u32 32) u63 63) u107 107) u127 127),(R (R Z1337 u74 74) u94 94)⟩,⟨Z1744,Z3447,(R Z5792 u107 107),Z1744⟩⟩,⟨⟨(R u65 Z428 65),Z2250,(R (R Z4951 u63 63) u127 127),(R u65 Z428 65)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R Z2634 u52 52) u179 179),(R (R Z5381 u63 63) u127 127),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u84 Z1431 84),(R u121 Z2955 121),(R Z5676 u107 107),(R u84 Z1431 84)⟩,⟨Z1818,Z4064,(R (R Z5836 u63 63) u127 127),Z1818⟩⟩,⟨⟨Z628,(R Z2290 u107 107),Z5215,Z628⟩,⟨(R (R Z1126 u85 85) u94 94),(R u116 (R u84 Z2708 84) 116),(R (R Z5417 u63 63) u127 127),(R (R Z1126 u85 85) u94 94)⟩,⟨Z1580,(R u57 Z3022 57),Z5715,Z1580⟩,⟨Z1919,(R Z4774 u12 12),(R (R Z5870 u63 63) u127 127),Z1919⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1957,(R (R (R Z4798 u12 12) u63 63) u127 127),(R (R Z5988 u4 4) u24 24)⟩,⟨Z641,(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z5249 u107 107),Z641⟩,⟨(R u71 Z1175 71),(R u116 Z2713 116),Z5462,(R u71 Z1175 71)⟩,⟨Z1591,(R u121 Z3048 121),Z5734,Z1591⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z2083,(R Z4861 u12 12),(R Z6856 u4 4)⟩,⟨(R u1 Z817 1),(R u40 Z2459 40),(R (R Z5297 u63 63) u127 127),(R u1 Z817 1)⟩,⟨(R u121 Z1274 121),(R u126 Z2813 126),(R (R Z5585 u63 63) u127 127),(R u121 Z1274 121)⟩,⟨(R u65 Z1700 65),(R u126 Z3197 126),(R (R Z5767 u63 63) u127 127),(R u65 Z1700 65)⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z4892 u12 12),(R (R Z7130 u28 28) u74 74)⟩,⟨(R u84 Z905 84),Z2556,(R Z5364 u107 107),(R u84 Z905 84)⟩,⟨Z1386,Z2878,(R (R (R Z5649 u32 32) u63 63) u127 127),Z1386⟩,⟨Z1755,Z3868,(R Z5805 u107 107),Z1755⟩⟩,⟨⟨(R Z541 u107 107),Z2279,(R Z5022 u107 107),(R Z541 u107 107)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R u116 Z2694 116),Z5390,(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1436,(R u121 Z2961 121),Z5691,Z1436⟩,⟨(R u116 Z1858 116),(R Z4336 u107 107),(R (R Z5846 u63 63) u127 127),(R u116 Z1858 116)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z1974 u104 104) u110 110),(R Z4838 u12 12),(R (R Z6494 u24 24) u28 28)⟩,⟨Z651,(R Z2342 u110 110),(R (R Z5267 u63 63) u127 127),Z651⟩,⟨Z1217,Z2746,Z5469,Z1217⟩,⟨Z1639,(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),Z5741,Z1639⟩⟩,⟨⟨(R Z189 u72 72),(R u121 Z2115 121),(R (R Z4869 u12 12) u107 107),(R Z6878 u4 4)⟩,⟨(R Z859 u85 85),(R (R (R Z2504 u80 80) u104 104) u110 110),(R (R Z5309 u63 63) u127 127),(R Z859 u85 85)⟩,⟨(R u121 Z1280 121),Z2821,(R (R (R Z5597 u32 32) u63 63) u127 127),(R u121 Z1280 121)⟩,⟨Z1712,(R u126 Z3302 126),(R (R Z5778 u63 63) u127 127),Z1712⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z2188 u74 74) u110 110),(R Z4901 u12 12),(R (R Z7465 u16 16) u80 80)⟩,⟨(R u84 Z945 84),(R (R (R Z2585 u54 54) u58 58) u178 178),Z5371,(R u84 Z945 84)⟩,⟨Z1392,(R u57 Z2940 57),Z5661,Z1392⟩,⟨Z1761,(R Z3988 u12 12),(R (R (R Z5815 u63 63) u107 107) u127 127),Z1761⟩⟩,⟨⟨(R (R Z594 u74 74) u80 80),Z2283,Z5043,(R (R Z594 u74 74) u80 80)⟩,⟨Z1076,(R u116 Z2698 116),Z5399,Z1076⟩,⟨Z1447,(R u126 (R u121 Z2992 121) 126),(R (R Z5701 u63 63) u127 127),Z1447⟩,⟨Z1879,Z4562,(R (R Z5852 u63 63) u127 127),Z1879⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u71 Z2019 71),(R Z4843 u12 12),(R (R (R Z6738 u4 4) u28 28) u74 74)⟩,⟨(R (R (R (R Z701 u74 74) u80 80) u94 94) u110 110),Z2402,(R (R Z5276 u63 63) u127 127),(R (R (R (R Z701 u74 74) u80 80) u94 94) u110 110)⟩,⟨(R u84 Z1226 84),(R Z2770 u85 85),(R (R (R Z5480 u63 63) u107 107) u127 127),(R u84 Z1226 84)⟩,⟨(R (R Z1655 u80 80) u94 94),(R u116 Z3106 116),Z5747,(R (R Z1655 u80 80) u94 94)⟩⟩,⟨⟨Z290,(R u121 Z2128 121),(R (R (R (R Z4875 u12 12) u63 63) u107 107) u127 127),(R (R (R (R Z6936 u6 6) u16 16) u28 28) u80 80)⟩,⟨(R u84 Z892 84),(R u57 Z2518 57),Z5325,(R u84 Z892 84)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2855,(R Z5613 u32 32),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z1729,(R u126 Z3306 126),(R (R Z5785 u63 63) u127 127),Z1729⟩⟩,⟨⟨(R (R u71 Z333 71) u72 72),Z2245,(R (R Z4936 u63 63) u127 127),(R Z7745 u28 28)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R u116 Z2599 116),Z5377,(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1427,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z5667,Z1427⟩,⟨(R Z1813 u107 107),(R Z4036 u12 12),(R (R Z5827 u63 63) u127 127),(R Z1813 u107 107)⟩⟩,⟨⟨Z599,Z2287,(R (R Z5053 u63 63) u127 127),Z599⟩,⟨Z1121,(R u116 Z2704 116),(R (R Z5407 u63 63) u127 127),Z1121⟩,⟨(R (R Z1497 u85 85) u94 94),Z3018,(R (R Z5706 u63 63) u127 127),(R (R Z1497 u85 85) u94 94)⟩,⟨Z1905,(R (R Z4732 u63 63) u127 127),(R (R Z5862 u63 63) u127 127),Z1905⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u40 Z2041 40),(R (R (R Z4848 u12 12) u63 63) u127 127),(R (R Z6841 u4 4) u28 28)⟩,⟨(R u71 Z745 71),(R (R Z2450 u107 107) u127 127),(R (R (R Z5284 u63 63) u107 107) u127 127),(R u71 Z745 71)⟩,⟨(R u121 Z1265 121),(R u126 Z2806 126),(R (R Z5498 u63 63) u127 127),(R u121 Z1265 121)⟩,⟨(R u65 Z1692 65),Z3120,(R (R Z5752 u63 63) u127 127),(R u65 Z1692 65)⟩⟩,⟨⟨(R Z294 u72 72),Z2151,(R Z4887 u12 12),(R (R (R Z7078 u16 16) u74 74) u80 80)⟩,⟨(R u84 Z901 84),(R u121 Z2544 121),(R Z5354 u107 107),(R u84 Z901 84)⟩,⟨(R (R Z1339 u74 74) u94 94),(R Z2873 u127 127),(R (R (R Z5637 u32 32) u63 63) u127 127),(R (R Z1339 u74 74) u94 94)⟩,⟨Z1749,Z3519,(R Z5794 u107 107),Z1749⟩⟩,⟨⟨(R u65 Z430 65),Z2253,Z5002,(R u65 Z430 65)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R u116 Z2645 116),(R Z5382 u107 107),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1432,(R u121 Z2956 121),(R Z5678 u107 107),Z1432⟩,⟨(R u40 Z1819 40),Z4094,(R (R Z5837 u63 63) u127 127),(R u40 Z1819 40)⟩⟩,⟨⟨Z629,(R Z2291 u107 107),Z5220,Z629⟩,⟨(R (R Z1127 u85 85) u94 94),(R u116 Z2709 116),(R Z5445 u107 107),(R (R Z1127 u85 85) u94 94)⟩,⟨Z1581,(R u57 Z3032 57),(R (R Z5716 u63 63) u127 127),Z1581⟩,⟨Z1921,(R (R Z4775 u12 12) u107 107),(R (R Z5871 u63 63) u127 127),Z1921⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1969,(R Z4816 u12 12),(R (R Z5990 u4 4) u28 28)⟩,⟨Z644,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R Z5257 u63 63) u127 127),Z644⟩,⟨Z1210,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R Z5463 u63 63) u127 127),Z1210⟩,⟨(R Z1603 u127 127),(R u121 Z3059 121),Z5736,(R Z1603 u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u57 Z2086 57),(R Z4863 u12 12),(R Z6859 u4 4)⟩,⟨(R u65 Z840 65),(R (R Z2501 u104 104) u110 110),Z5299,(R u65 Z840 65)⟩,⟨(R u121 Z1276 121),(R u126 Z2815 126),(R (R Z5586 u63 63) u127 127),(R u121 Z1276 121)⟩,⟨(R u65 Z1701 65),(R u126 Z3201 126),Z5772,(R u65 Z1701 65)⟩⟩,⟨⟨(R u71 Z325 71),(R Z2183 u110 110),(R (R (R Z4893 u12 12) u63 63) u127 127),(R (R (R Z7446 u16 16) u28 28) u80 80)⟩,⟨(R u84 Z906 84),Z2560,Z5366,(R u84 Z906 84)⟩,⟨Z1388,(R (R (R (R (R Z2900 u24 24) u52 52) u54 54) u64 64) u184 184),(R (R (R Z5652 u32 32) u63 63) u127 127),Z1388⟩,⟨Z1756,(R Z3974 u12 12),(R (R (R Z5806 u63 63) u107 107) u127 127),Z1756⟩⟩,⟨⟨(R Z544 u107 107),Z2280,(R Z5025 u107 107),(R Z544 u107 107)⟩,⟨(R u84 Z1017 84),(R u116 Z2695 116),Z5395,(R u84 Z1017 84)⟩,⟨(R u84 Z1437 84),(R u121 Z2962 121),(R (R Z5692 u63 63) u127 127),(R u84 Z1437 84)⟩,⟨(R u116 Z1860 116),Z4340,(R (R Z5849 u63 63) u127 127),(R u116 Z1860 116)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1976 u104 104) u110 110),(R Z4839 u12 12),(R (R Z6496 u24 24) u28 28)⟩,⟨Z652,(R Z2344 u110 110),(R Z5268 u107 107),Z652⟩,⟨(R u84 Z1219 84),Z2766,(R (R Z5472 u63 63) u127 127),(R u84 Z1219 84)⟩,⟨Z1641,(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R Z5742 u63 63) u127 127),Z1641⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R u121 Z2117 121),(R (R Z4870 u12 12) u107 107),(R Z6918 u6 6)⟩,⟨Z864,(R (R (R Z2506 u80 80) u104 104) u110 110),(R (R Z5312 u63 63) u127 127),Z864⟩,⟨Z1282,Z2826,(R Z5598 u32 32),Z1282⟩,⟨Z1723,(R u126 Z3303 126),Z5779,Z1723⟩⟩,⟨⟨(R u71 Z329 71),Z2242,(R (R (R Z4902 u12 12) u63 63) u127 127),(R Z7672 u85 85)⟩,⟨(R u84 Z952 84),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R Z5372 u63 63) u127 127),(R u84 Z952 84)⟩,⟨Z1421,(R u57 Z2941 57),(R (R Z5662 u63 63) u127 127),Z1421⟩,⟨Z1762,(R Z3996 u12 12),(R (R (R Z5816 u63 63) u107 107) u127 127),Z1762⟩⟩,⟨⟨(R (R Z595 u74 74) u80 80),Z2284,(R (R Z5046 u63 63) u127 127),(R (R Z595 u74 74) u80 80)⟩,⟨(R (R (R (R (R Z1102 u6 6) u24 24) u30 30) u54 54) u150 150),(R u116 (R u84 Z2699 84) 116),Z5401,(R (R (R (R (R Z1102 u6 6) u24 24) u30 30) u54 54) u150 150)⟩,⟨Z1461,(R u126 (R u121 Z2996 121) 126),Z5702,Z1461⟩,⟨Z1899,Z4574,(R (R Z5856 u63 63) u127 127),Z1899⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u71 Z2021 71),(R Z4844 u12 12),(R (R (R (R Z6782 u4 4) u16 16) u24 24) u80 80)⟩,⟨(R (R (R Z702 u80 80) u94 94) u110 110),Z2429,(R Z5277 u107 107),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨Z1235,(R Z2771 u85 85),(R (R Z5487 u63 63) u127 127),Z1235⟩,⟨(R (R Z1656 u80 80) u94 94),(R u116 Z3114 116),(R (R Z5749 u63 63) u127 127),(R (R Z1656 u80 80) u94 94)⟩⟩,⟨⟨Z291,(R Z2131 u107 107),(R Z4881 u12 12),(R (R (R Z6937 u6 6) u16 16) u80 80)⟩,⟨(R u84 Z894 84),(R u121 Z2538 121),(R (R Z5326 u63 63) u127 127),(R u84 Z894 84)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2863,(R (R (R Z5616 u32 32) u63 63) u127 127),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z1740,(R Z3315 u127 127),(R (R Z5787 u63 63) u127 127),Z1740⟩⟩,⟨⟨(R u65 Z424 65),Z2247,Z4941,(R Z7763 u28 28)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R u116 Z2602 116),Z5378,(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u84 Z1429 84),(R u121 Z2951 121),(R (R Z5671 u63 63) u127 127),(R u84 Z1429 84)⟩,⟨(R Z1815 u107 107),(R Z4044 u12 12),(R (R Z5831 u63 63) u127 127),(R Z1815 u107 107)⟩⟩,⟨⟨Z609,Z2288,(R (R Z5055 u63 63) u127 127),Z609⟩,⟨(R (R Z1123 u85 85) u94 94),(R u116 (R u84 Z2705 84) 116),(R (R Z5411 u63 63) u127 127),(R (R Z1123 u85 85) u94 94)⟩,⟨(R (R Z1498 u85 85) u94 94),(R u57 Z3020 57),(R (R Z5707 u63 63) u127 127),(R (R Z1498 u85 85) u94 94)⟩,⟨Z1909,(R Z4739 u12 12),(R (R Z5865 u63 63) u127 127),Z1909⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u40 Z2042 40),(R Z4852 u12 12),(R (R Z6844 u4 4) u28 28)⟩,⟨(R u71 Z746 71),(R Z2451 u127 127),Z5285,(R u71 Z746 71)⟩,⟨(R u121 Z1268 121),(R u126 Z2807 126),(R (R Z5502 u63 63) u127 127),(R u121 Z1268 121)⟩,⟨(R u65 Z1694 65),(R u126 (R u121 Z3155 121) 126),(R Z5754 u107 107),(R u65 Z1694 65)⟩⟩,⟨⟨(R Z295 u72 72),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z4888 u12 12) u63 63) u127 127),(R (R (R Z7079 u16 16) u74 74) u80 80)⟩,⟨(R u84 Z902 84),(R u121 Z2548 121),Z5361,(R u84 Z902 84)⟩,⟨(R (R Z1340 u74 74) u94 94),(R Z2875 u127 127),(R Z5641 u32 32),(R (R Z1340 u74 74) u94 94)⟩,⟨Z1750,Z3756,(R (R (R Z5795 u63 63) u107 107) u127 127),Z1750⟩⟩,⟨⟨(R u65 Z431 65),Z2254,Z5008,(R u65 Z431 65)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R u116 Z2648 116),(R Z5386 u107 107),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1433,(R u121 Z2957 121),(R (R (R Z5679 u63 63) u107 107) u127 127),Z1433⟩,⟨(R u40 Z1823 40),Z4256,Z5839,(R u40 Z1823 40)⟩⟩,⟨⟨Z631,(R Z2292 u107 107),(R (R Z5221 u63 63) u127 127),Z631⟩,⟨(R u71 Z1163 71),(R u116 (R u84 Z2710 84) 116),(R (R Z5453 u63 63) u127 127),(R u71 Z1163 71)⟩,⟨Z1584,(R u57 Z3033 57),(R (R (R Z5724 u63 63) u107 107) u127 127),Z1584⟩,⟨Z1922,(R (R (R Z4783 u12 12) u63 63) u127 127),(R (R Z5872 u63 63) u127 127),Z1922⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p12504 ok12504)
