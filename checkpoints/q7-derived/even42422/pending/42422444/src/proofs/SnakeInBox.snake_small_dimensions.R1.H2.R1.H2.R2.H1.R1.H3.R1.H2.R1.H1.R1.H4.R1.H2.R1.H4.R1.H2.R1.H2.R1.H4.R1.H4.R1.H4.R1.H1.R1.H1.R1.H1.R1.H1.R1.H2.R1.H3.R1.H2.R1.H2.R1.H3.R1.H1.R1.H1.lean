import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s33579 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 105562176487435) (lf 90117) (lf 90117)) (node (lf 15100813469) (lf 15301689444) (lf 15100813469) (lf 15100813469)) (node (lf 15369543875) (lf 7114276950) (lf 15369543875) (lf 15369543875)) (node (lf 892977) (lf 7969714092754625363980) (lf 892977) (lf 892977))) (node (node (lf 13490004101) (lf 102261695397899) (lf 13490004101) (lf 13490004101)) (node (lf 1417261) (lf 864791188308672564) (lf 1417261) (lf 1417261)) (node (lf 113263389532298) (lf 1130494775867523092) (lf 113263389532298) (lf 113263389532298)) (node (lf 2105533) (lf 7010483406417541988374) (lf 2105533) (lf 2105533))) (node (node (lf 11879456905) (lf 819740897712701468) (lf 11879456905) (lf 11879456905)) (node (lf 3557187603) (lf 8412580088802280210486) (lf 3557187603) (lf 3557187603)) (node (lf 1843417) (lf 1130500274902138922) (lf 1843417) (lf 1843417)) (node (lf 3195173) (lf 1071950180540301344) (lf 3195173) (lf 3195173))) (node (node (lf 50031738707987) (lf 704564) (lf 50031738707987) (lf 50031738707987)) (node (lf 4362592311) (lf 9150485886046581620800) (lf 4362592311) (lf 4362592311)) (node (lf 1062975421309026468) (lf 7969732104954111623176) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3424599) (lf 122058140155952) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1597573) (lf 12214951990) (lf 1597573) (lf 1597573)) (node (lf 15235080355) (lf 819749696221659180) (lf 15235080355) (lf 15235080355)) (node (lf 98531217821735768226848774) (lf 1117019159478976602) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 2023603) (lf 855785093665898508) (lf 2023603) (lf 2023603))) (node (node (lf 95118293082253) (lf 1008918473160097803) (lf 95118293082253) (lf 95118293082253)) (node (lf 130303739125901) (lf 1008911876090232884) (lf 130303739125901) (lf 130303739125901)) (node (lf 1062962225558880396) (lf 1130512368188047382) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 3252619) (lf 855785094336987158) (lf 3252619) (lf 3252619))) (node (node (lf 1220629) (lf 7084387479601361141788) (lf 1220629) (lf 1220629)) (node (lf 65424633159703) (lf 918834386655871030) (lf 65424633159703) (lf 65424633159703)) (node (lf 6241869901) (lf 138002266783818) (lf 6241869901) (lf 6241869901)) (node (lf 3211569) (lf 8560181050895361425440) (lf 3211569) (lf 3211569))) (node (node (lf 51129237069845) (lf 12214681654) (lf 51129237069845) (lf 51129237069845)) (node (lf 860289795624386718) (lf 1116998268757950528) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 9076843046387410583718) (lf 130854232850440) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3514795) (lf 130854635896894) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630585349) (lf 15301959780) (lf 4630585349) (lf 4630585349)) (node (lf 125355399856260) (lf 900814489246040108) (lf 125355399856260) (lf 125355399856260)) (node (lf 4899528713) (lf 1130493675550572552) (lf 4899528713) (lf 4899528713)) (node (lf 974951) (lf 130856783020044) (lf 974951) (lf 974951))) (node (node (lf 647215) (lf 7114276875) (lf 647215) (lf 647215)) (node (lf 3288719399) (lf 1026932871938015284) (lf 3288719399) (lf 3288719399)) (node (lf 794701) (lf 138003608715290) (lf 794701) (lf 794701)) (node (lf 3178765) (lf 130856783101974) (lf 3178765) (lf 3178765))) (node (node (lf 84023517546408279781031942) (lf 918820091930968092) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9076653869361651925142) (lf 8486529194683838267446) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123710025179297) (lf 1130531063107223622) (lf 123710025179297) (lf 123710025179297)) (node (lf 3244351) (lf 999895885305741348) (lf 3244351) (lf 3244351))) (node (node (lf 846763051944411276) (lf 12885770304) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 141300197695665) (lf 1117002666804428872) (lf 141300197695665) (lf 141300197695665)) (node (lf 1117020816129425608) (lf 130856782987272) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3408241) (lf 15973728440) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1105927) (lf 105562444922932) (lf 1105927) (lf 1105927)) (node (lf 58827831877675) (lf 94565114232876) (lf 58827831877675) (lf 58827831877675)) (node (lf 119310502109321) (lf 1130488178260787212) (lf 119310502109321) (lf 119310502109321)) (node (lf 141303956185305) (lf 1071950179734994964) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 7600842271574581133446) (lf 10469408796) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1450033) (lf 1117018059967332404) (lf 1450033) (lf 1450033)) (node (lf 14497120404) (lf 1130500274499485732) (lf 14497120404) (lf 14497120404)) (node (lf 3162391) (lf 122058139975706) (lf 3162391) (lf 3162391))) (node (node (lf 14563844233) (lf 102266124582956) (lf 14563844233) (lf 14563844233)) (node (lf 9224227824150620029098) (lf 918836584605384762) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1876069) (lf 828743704423596040) (lf 1876069) (lf 1876069)) (node (lf 3227975) (lf 882806693175001126) (lf 3227975) (lf 3227975))) (node (node (lf 12819095703) (lf 136353133035596) (lf 12819095703) (lf 12819095703)) (node (lf 13624729795) (lf 1008918473160212556) (lf 13624729795) (lf 13624729795)) (node (lf 893029) (lf 1071938084570038284) (lf 893029) (lf 893029)) (node (lf 3219847) (lf 999910181238816838) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 155655) (lf 85767678558219) (lf 155655) (lf 155655)) (node (lf 15101075617) (lf 16643981418) (lf 15101075617) (lf 15101075617)) (node (lf 13490495621) (lf 1117015860944044118) (lf 13490495621) (lf 13490495621)) (node (lf 958563) (lf 7010501415318493364236) (lf 958563) (lf 958563))) (node (node (lf 221195) (lf 105559156588555) (lf 221195) (lf 221195)) (node (lf 26941055082509) (lf 1008906378532012084) (lf 26941055082509) (lf 26941055082509)) (node (lf 5167996997) (lf 1130512368053829652) (lf 5167996997) (lf 5167996997)) (node (lf 25636552766) (lf 7010501420816051503126) (lf 25636552766) (lf 25636552766))) (node (node (lf 1812111379) (lf 85767947190300) (lf 1812111379) (lf 1812111379)) (node (lf 12282388627) (lf 7527172402059630149686) (lf 12282388627) (lf 12282388627)) (node (lf 136904298930377) (lf 1130514568553513002) (lf 136904298930377) (lf 136904298930377)) (node (lf 3227943) (lf 891813892027105312) (lf 3227943) (lf 3227943))) (node (node (lf 85232590957989897410068490) (lf 15435874356) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4228341815) (lf 8412634137495366893632) (lf 4228341815) (lf 4228341815)) (node (lf 65427854647335) (lf 7969741112153366380552) (lf 65427854647335) (lf 65427854647335)) (node (lf 3277145) (lf 7305793455477668479024) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1597575) (lf 12886007872) (lf 1597575) (lf 1597575)) (node (lf 1351717) (lf 9150404810258172526636) (lf 1351717) (lf 1351717)) (node (lf 127007486189767) (lf 1035951066711900256) (lf 127007486189767) (lf 127007486189767)) (node (lf 1859795) (lf 972878683977744396) (lf 1859795) (lf 1859795))) (node (node (lf 112710479093893) (lf 1117004867103031372) (lf 112710479093893) (lf 112710479093893)) (node (lf 103915728511117) (lf 1116998268757737524) (lf 103915728511117) (lf 103915728511117)) (node (lf 647239) (lf 1130491477735243802) (lf 647239) (lf 647239)) (node (lf 3350935) (lf 130854232965142) (lf 3350935) (lf 3350935))) (node (node (lf 1243022085866012676) (lf 9150422815860589019164) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 101717107957911) (lf 1026920777310191670) (lf 101717107957911) (lf 101717107957911)) (node (lf 6241755165) (lf 16846274744) (lf 6241755165) (lf 6241755165)) (node (lf 3375413) (lf 1071975469308117024) (lf 3375413) (lf 3375413))) (node (node (lf 51129237020685) (lf 12482986042) (lf 51129237020685) (lf 51129237020685)) (node (lf 175926223028256) (lf 9150593972437638709312) (lf 175926223028256) (lf 175926223028256)) (node (lf 7047274597) (lf 1071961174046130184) (lf 7047274597) (lf 7047274597)) (node (lf 3457381) (lf 1044942878038360132) (lf 3457381) (lf 3457381)))) (node (node (node (lf 2483200005) (lf 16644104312) (lf 2483200005) (lf 2483200005)) (node (lf 10847144907794593103878) (lf 900814490588217388) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 4899512329) (lf 138001058430984) (lf 4899512329) (lf 4899512329)) (node (lf 7986798647) (lf 6051225691885624573972) (lf 7986798647) (lf 7986798647))) (node (node (lf 1302673) (lf 1026943867054456843) (lf 1302673) (lf 1302673)) (node (lf 4228243495) (lf 123151745466420) (lf 4228243495) (lf 4228243495)) (node (lf 6107619411) (lf 1130494776672829472) (lf 6107619411) (lf 6107619411)) (node (lf 3326221) (lf 7305631313796454940698) (lf 3326221) (lf 3326221))) (node (node (lf 10805764245) (lf 918820093004709916) (lf 10805764245) (lf 10805764245)) (node (lf 12953526455) (lf 7379562422871689527354) (lf 12953526455) (lf 12953526455)) (node (lf 140752589668512) (lf 138003609223256) (lf 140752589668512) (lf 140752589668512)) (node (lf 3408193) (lf 122058140057636) (lf 3408193) (lf 3408193))) (node (node (lf 2214846487) (lf 13422510152) (lf 2214846487) (lf 2214846487)) (node (lf 9445602264933595545760) (lf 1117002666804461640) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 136355080077512) (lf 6051198665889813790732) (lf 136355080077512) (lf 136355080077512)) (node (lf 3359091) (lf 7969885257028256448574) (lf 3359091) (lf 3359091)))) (node (node (node (lf 581639) (lf 125353386082356) (lf 581639) (lf 581639)) (node (lf 90067113590792198824411146) (lf 1035922479141044268) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 972888033719779464) (lf 1130496974353940492) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1153058410315186392) (lf 999903580813508628) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 3288473613) (lf 112160655638556) (lf 3288473613) (lf 3288473613)) (node (lf 11215908654132681342992) (lf 837769592020877366) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12618104419557713788950) (lf 138003608797220) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3326231) (lf 7453376403172240179226) (lf 3326231) (lf 3326231))) (node (node (lf 14564139145) (lf 11543429164) (lf 14564139145) (lf 14564139145)) (node (lf 9224227823600260169882) (lf 102260621885498) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 107598678076773038304280644) (lf 7010438362724686807048) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3195211) (lf 122058140074022) (lf 3195211) (lf 3195211))) (node (node (lf 1318945) (lf 15435874390) (lf 1318945) (lf 1318945)) (node (lf 15235375299) (lf 1117004865827717196) (lf 15235375299) (lf 15235375299)) (node (lf 7315693613) (lf 7453160222693544607756) (lf 7315693613) (lf 7315693613)) (node (lf 3441021) (lf 1071975471858253894) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 286739) (lf 1116978477548142603) (lf 286739) (lf 286739)) (node (lf 2885984291) (lf 1008900880973856812) (lf 2885984291) (lf 2885984291)) (node (lf 15369543813) (lf 136347495776342) (lf 15369543813) (lf 15369543813)) (node (lf 974899) (lf 828755799320117260) (lf 974899) (lf 974899))) (node (node (lf 1269899) (lf 1116998270033264704) (lf 1269899) (lf 1269899)) (node (lf 11068532857727317475340) (lf 1116992771199516724) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5167947789) (lf 1130488178931875862) (lf 5167947789) (lf 5167947789)) (node (lf 17249018049) (lf 6494019608349008805910) (lf 17249018049) (lf 17249018049))) (node (node (lf 10403094675) (lf 6863008536317934354460) (lf 10403094675) (lf 10403094675)) (node (lf 1387172460461703188) (lf 8412616117599299239990) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 51133398212635) (lf 1130507971886301232) (lf 51133398212635) (lf 51133398212635)) (node (lf 3195179) (lf 1044936279357980704) (lf 3195179) (lf 3195179))) (node (node (lf 711654513434574986) (lf 105565330604086) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 106115691372703) (lf 105559156768832) (lf 106115691372703) (lf 106115691372703)) (node (lf 131407277777063) (lf 7305703361494888349704) (lf 131407277777063) (lf 131407277777063)) (node (lf 3440987) (lf 999917876343930928) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1335443) (lf 13422911560) (lf 1335443) (lf 1335443)) (node (lf 55528894275589) (lf 9150422824656682041388) (lf 55528894275589) (lf 55528894275589)) (node (lf 1035941177416278150) (lf 1117019159479009382) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 991349) (lf 999903580276637708) (lf 991349) (lf 991349))) (node (node (lf 7526974222789667537028) (lf 136348502523990) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 6936768500368374268044) (lf 1008916274136809524) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16040714443) (lf 1130496975293464602) (lf 16040714443) (lf 16040714443)) (node (lf 3547567) (lf 1071961174985654294) (lf 3547567) (lf 3547567))) (node (node (lf 10537312389) (lf 864776896402423836) (lf 10537312389) (lf 10537312389)) (node (lf 135802102669479) (lf 1026920777310224438) (lf 135802102669479) (lf 135802102669479)) (node (lf 123160269275294) (lf 1130522266477199422) (lf 123160269275294) (lf 123160269275294)) (node (lf 3522869) (lf 7305676355290286866468) (lf 3522869) (lf 3522869))) (node (node (lf 88521223397525) (lf 136351925076026) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115691389105) (lf 1116998268758081600) (lf 106115691389105) (lf 106115691389105)) (node (lf 8121032805) (lf 7453376393276635529224) (lf 8121032805) (lf 8121032805)) (node (lf 3359083) (lf 1044943977549987910) (lf 3359083) (lf 3359083)))) (node (node (node (lf 11074084997) (lf 864785690750451723) (lf 11074084997) (lf 11074084997)) (node (lf 127005875298467) (lf 8265060173910305767468) (lf 127005875298467) (lf 127005875298467)) (node (lf 57730333745161) (lf 1130512367248523272) (lf 57730333745161) (lf 57730333745161)) (node (lf 16577781943) (lf 6051252713483388846100) (lf 16577781943) (lf 16577781943))) (node (node (lf 1433739) (lf 1117015861950873696) (lf 1433739) (lf 1433739)) (node (lf 16040468655) (lf 123151745499188) (lf 16040468655) (lf 16040468655)) (node (lf 1728659) (lf 1130507970812559392) (lf 1728659) (lf 1728659)) (node (lf 3260687) (lf 7010501423015074758682) (lf 3260687) (lf 3260687))) (node (node (lf 12416458903) (lf 85769021243420) (lf 12416458903) (lf 12416458903)) (node (lf 136352328261814) (lf 8265006138411358617658) (lf 136352328261814) (lf 136352328261814)) (node (lf 7181475939) (lf 138004683096168) (lf 7181475939) (lf 7181475939)) (node (lf 3547567) (lf 999903581887250468) (lf 3547567) (lf 3547567))) (node (node (lf 4228112407) (lf 13422641224) (lf 4228112407) (lf 4228112407)) (node (lf 1597507) (lf 1026930673317609544) (lf 1597507) (lf 1597507)) (node (lf 1630362445917470762) (lf 828743704692031500) (lf 1630362445917470762) (lf 1630362445917470762)) (node (lf 3375481) (lf 1071975471321382974) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1630343) (lf 837769595577647158) (lf 1630343) (lf 1630343)) (node (lf 102816082665643) (lf 8486511174787770613804) (lf 102816082665643) (lf 102816082665643)) (node (lf 1663051) (lf 1130511268005314572) (lf 1663051) (lf 1663051)) (node (lf 1153058409375531192) (lf 999907978860085268) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 139273) (lf 126454307012636) (lf 139273) (lf 139273)) (node (lf 97318457409680) (lf 8486340043499488362550) (lf 97318457409680) (lf 97318457409680)) (node (lf 66526963769431) (lf 101166210785318) (lf 66526963769431) (lf 66526963769431)) (node (lf 3375389) (lf 6493992592248802672672) (lf 3375389) (lf 3375389))) (node (node (lf 972878684649324680) (lf 126455380754476) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 12953559213) (lf 1026922976736215098) (lf 12953559213) (lf 12953559213)) (node (lf 107598678076773038304034852) (lf 7010456377123196321800) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3490125) (lf 7969885243834116915238) (lf 3490125) (lf 3490125))) (node (node (lf 10625612834976808796176) (lf 15301640282) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 55530505183301) (lf 9150593979034708475980) (lf 55530505183301) (lf 55530505183301)) (node (lf 15906480301) (lf 7010456379322219577356) (lf 15906480301) (lf 15906480301)) (node (lf 3359103) (lf 1071984269159366744) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1106053) (lf 11543863340) (lf 1106053) (lf 1106053)) (node (lf 12013838499) (lf 6863008545114027376684) (lf 12013838499) (lf 12013838499)) (node (lf 47834058006599) (lf 1035953265466703962) (lf 47834058006599) (lf 47834058006599)) (node (lf 13651122103079349665842) (lf 1071950179198124044) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 42334217805837) (lf 1117002667811340360) (lf 42334217805837) (lf 42334217805837)) (node (lf 103915460059301) (lf 900825483422728244) (lf 103915460059301) (lf 103915460059301)) (node (lf 130305886822541) (lf 1130496975025029142) (lf 130305886822541) (lf 130305886822541)) (node (lf 3187075) (lf 7231916392896497319958) (lf 3187075) (lf 3187075))) (node (node (lf 12013723795) (lf 819740900128636956) (lf 12013723795) (lf 12013723795)) (node (lf 34638307680279) (lf 918834385582129206) (lf 34638307680279) (lf 34638307680279)) (node (lf 1558296054712582170) (lf 138003608895536) (lf 1558296054712582170) (lf 1558296054712582170)) (node (lf 3440941) (lf 7969876233336327274528) (lf 3440941) (lf 3440941))) (node (node (lf 1286173) (lf 12214550582) (lf 1286173) (lf 1286173)) (node (lf 864796144299327662) (lf 1008911876090445888) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 131407143297191) (lf 855785093397463048) (lf 131407143297191) (lf 131407143297191)) (node (lf 3318163) (lf 891817192172601406) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1089541) (lf 1138778) (lf 1089541) (lf 1089541)) (node (lf 125905692565637) (lf 8412580083304722071596) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933166964805) (lf 1130484879457419272) (lf 48933166964805) (lf 48933166964805)) (node (lf 991351) (lf 7969885229540465754124) (lf 991351) (lf 991351))) (node (node (lf 253969) (lf 125353386082394) (lf 253969) (lf 253969)) (node (lf 8707709974640019669132) (lf 1117002666804314164) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1071978770998051014) (lf 1130511268944838682) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 3227913) (lf 8560181045397803286550) (lf 3227913) (lf 3227913))) (node (node (lf 1237015) (lf 9150449837458353291292) (lf 1237015) (lf 1237015)) (node (lf 100617327796375) (lf 8412724203990356328502) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510321753) (lf 138003609059396) (lf 6510321753) (lf 6510321753)) (node (lf 3359035) (lf 7231916400593078714404) (lf 3359035) (lf 3359035))) (node (node (lf 103914654638221) (lf 12885639232) (lf 103914654638221) (lf 103914654638221)) (node (lf 141300197744817) (lf 9150503904843137646664) (lf 141300197744817) (lf 141300197744817)) (node (lf 136904835916005) (lf 1071965572092706824) (lf 136904835916005) (lf 136904835916005)) (node (lf 3506539) (lf 122060287705176) (lf 3506539) (lf 3506539)))) (node (node (node (lf 13221601413) (lf 1035922481624170540) (lf 13221601413) (lf 13221601413)) (node (lf 1035927981061849222) (lf 9150503889449974857772) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128107668906183) (lf 1130531058946473992) (lf 128107668906183) (lf 128107668906183)) (node (lf 1693419988264583256) (lf 1071944682176774164) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1695879) (lf 1117019160485757030) (lf 1695879) (lf 1695879)) (node (lf 12819226791) (lf 1026943867054456884) (lf 12819226791) (lf 12819226791)) (node (lf 14497235140) (lf 138004682506272) (lf 14497235140) (lf 14497235140)) (node (lf 3195157) (lf 7305658335394219212826) (lf 3195157) (lf 3195157))) (node (node (lf 14564139159) (lf 9150593952646429409308) (lf 14564139159) (lf 14564139159)) (node (lf 1414164371814629402) (lf 9150449853951027707962) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15369789635) (lf 6493884492663606050824) (lf 15369789635) (lf 15369789635)) (node (lf 3260741) (lf 999917875538624548) (lf 3260741) (lf 3260741))) (node (node (lf 14966595743) (lf 123158993305676) (lf 14966595743) (lf 14966595743)) (node (lf 13356277955) (lf 1008918473160179788) (lf 13356277955) (lf 13356277955)) (node (lf 893035) (lf 7453151215494289850380) (lf 893035) (lf 893035)) (node (lf 3473785) (lf 7969885260326791331908) (lf 3473785) (lf 3473785)))) (node (node (node (lf 9740205138888510980100) (lf 1116992772206690358) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 783720904639398026) (lf 1026915280154820652) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 99739700883462732043010058) (lf 1130485979774369812) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2105595) (lf 7010456384819777716246) (lf 2105595) (lf 2105595))) (node (node (lf 9731940489) (lf 6715389547731715719196) (lf 9731940489) (lf 9731940489)) (node (lf 1466419) (lf 7527136373262611120182) (lf 1466419) (lf 1466419)) (node (lf 1549304248486510664) (lf 1130512369261789222) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3178785) (lf 999889287967440928) (lf 3178785) (lf 3178785))) (node (node (lf 50029725442067) (lf 12482723892) (lf 50029725442067) (lf 50029725442067)) (node (lf 35738356244535) (lf 900825484630753344) (lf 35738356244535) (lf 35738356244535)) (node (lf 130307497435301) (lf 7969714090555602108424) (lf 130307497435301) (lf 130307497435301)) (node (lf 3260753) (lf 1071965574374408234) (lf 3260753) (lf 3260753))) (node (node (lf 123705863954589) (lf 125359358771296) (lf 123705863954589) (lf 123705863954589)) (node (lf 13490495683) (lf 1035940071595622476) (lf 13490495683) (lf 13490495683)) (node (lf 16040706222) (lf 1071941383104970764) (lf 16040706222) (lf 16040706222)) (lf 3473791))))) (node (node (node (node (node (lf 155653) (lf 136348502523915) (lf 155653) (lf 155653)) (node (lf 123705863938193) (lf 136354743648356) (lf 123705863938193) (lf 123705863938193)) (node (lf 13758963909) (lf 1026943867054456918) (lf 13758963909) (lf 13758963909)) (node (lf 860209) (lf 999887087601975308) (lf 860209) (lf 860209))) (node (node (lf 13490069641) (lf 102263910383674) (lf 13490069641) (lf 13490069641)) (node (lf 26941055131685) (lf 918834384642424884) (lf 26941055131685) (lf 26941055131685)) (node (lf 112163810721930) (lf 1130496974890811412) (lf 112163810721930) (lf 112163810721930)) (node (lf 1941693) (lf 7305631311597431685142) (lf 1941693) (lf 1941693))) (node (node (lf 11879587985) (lf 837755296490618908) (lf 11879587985) (lf 11879587985)) (node (lf 3959873587) (lf 8486367065097252634678) (lf 3959873587) (lf 3959873587)) (node (lf 16711885001) (lf 138001058709546) (lf 16711885001) (lf 16711885001)) (node (lf 3227941) (lf 7305703374689027883040) (lf 3227941) (lf 3227941))) (node (node (lf 85231410240267290920763402) (lf 737332) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4362592303) (lf 918839882871832640) (lf 4362592303) (lf 4362592303)) (node (lf 1062977070777794724) (lf 1071946880394756104) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3490135) (lf 1044936280431722544) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1138823) (lf 12483354682) (lf 1138823) (lf 1138823)) (node (lf 12013887651) (lf 8264961094718503436332) (lf 12013887651) (lf 12013887651)) (node (lf 98531217821735768159698950) (lf 136347495776346) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2056419) (lf 882806691430170636) (lf 2056419) (lf 2056419))) (node (node (lf 112710479126669) (lf 1026932874287022156) (lf 112710479126669) (lf 112710479126669)) (node (lf 103915728511141) (lf 1026926274868150324) (lf 103915728511141) (lf 103915728511141)) (node (lf 129756131000460) (lf 1130514567211335702) (lf 129756131000460) (lf 129756131000460)) (node (lf 3260675) (lf 891813891356016662) (lf 3260675) (lf 3260675))) (node (node (lf 29139004465171) (lf 7527109337371195686940) (lf 29139004465171) (lf 29139004465171)) (node (lf 11437512784544503578662) (lf 9150503894947532996662) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6241869853) (lf 118759604789336) (lf 6241869853) (lf 6241869853)) (node (lf 3244337) (lf 1071965573703319584) (lf 3244337) (lf 3244337))) (node (node (lf 18143888187405) (lf 136351656640566) (lf 18143888187405) (lf 18143888187405)) (node (lf 1581121) (lf 8412724209487914467392) (lf 1581121) (lf 1581121)) (node (lf 9076870068535266164902) (lf 7305766411889671651336) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3375461) (lf 891820490707484740) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1409392645) (lf 15436144742) (lf 1409392645) (lf 1409392645)) (node (lf 125355869642884) (lf 900814489514475564) (lf 125355869642884) (lf 125355869642884)) (node (lf 48933166964745) (lf 1130494775062216712) (lf 48933166964745) (lf 48933166964745)) (node (lf 974935) (lf 6493929535256949604372) (lf 974935) (lf 974935))) (node (node (lf 81605370723245044590002182) (lf 136348502523994) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4228259887) (lf 1035940071326974004) (lf 4228259887) (lf 4228259887)) (node (lf 794697) (lf 1130531060154433562) (lf 794697) (lf 794697)) (node (lf 3195149) (lf 6051252716781923729434) (lf 3195149) (lf 3195149))) (node (node (lf 12282159251) (lf 8265060165114212745244) (lf 12282159251) (lf 12282159251)) (node (lf 9076626847213796245654) (lf 1026920777712959542) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 141302345490593) (lf 138004682817606) (lf 141302345490593) (lf 141302345490593)) (node (lf 3277119) (lf 8560081973902582349860) (lf 3277119) (lf 3277119))) (node (node (lf 846764701413179532) (lf 136352327729216) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 141300197630113) (lf 1008916274136957000) (lf 141300197630113) (lf 141300197630113)) (node (lf 136355080093924) (lf 5534689831825006821388) (lf 136355080093924) (lf 136355080093924)) (node (lf 3441009) (lf 130857454469224) (lf 3441009) (lf 3441009)))) (node (node (node (lf 73735) (lf 109960223064116) (lf 73735) (lf 73735)) (node (lf 32438747488291) (lf 1116987273641639980) (lf 32438747488291) (lf 32438747488291)) (node (lf 128106595131529) (lf 1130491476795719692) (lf 128106595131529) (lf 128106595131529)) (node (lf 141303956185273) (lf 1071953478269927444) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1187857) (lf 100066027552796) (lf 1187857) (lf 1187857)) (node (lf 35737416622125) (lf 136347495776308) (lf 35737416622125) (lf 35737416622125)) (node (lf 48934106587159) (lf 1130507971080994852) (lf 48934106587159) (lf 48934106587159)) (node (lf 3227927) (lf 1044936278955327514) (lf 3227927) (lf 3227927))) (node (node (lf 12416458889) (lf 105564659515436) (lf 12416458889) (lf 12416458889)) (node (lf 9224227824150620029082) (lf 8412634134196832010298) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 57731139264549) (lf 7305577260705321746440) (lf 57731139264549) (lf 57731139264549)) (node (lf 3260743) (lf 891813892429758502) (lf 3260743) (lf 3260743))) (node (node (lf 14966579351) (lf 737366) (lf 14966579351) (lf 14966579351)) (node (lf 14161600707) (lf 1026932871938129996) (lf 14161600707) (lf 14161600707)) (node (lf 893005) (lf 6124994649384040972300) (lf 893005) (lf 893005)) (node (lf 3375485) (lf 1071967775276744774) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 155659) (lf 85767946993675) (lf 155659) (lf 155659)) (node (lf 8265006124671624773776) (lf 819749693805723692) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 15369609413) (lf 125351439925334) (lf 15369609413) (lf 15369609413)) (node (lf 958547) (lf 999889286625263628) (lf 958547) (lf 958547))) (node (node (lf 352267) (lf 1008911876090232843) (lf 352267) (lf 352267)) (node (lf 59926672416805) (lf 1026920777309929524) (lf 59926672416805) (lf 59926672416805)) (node (lf 6241755211) (lf 1130514567077117972) (lf 6241755211) (lf 6241755211)) (node (lf 25636552766) (lf 7305649325995941199894) (lf 25636552766) (lf 25636552766))) (node (node (lf 3422724115) (lf 1008892084880834588) (lf 3422724115) (lf 3422724115)) (node (lf 12550824099) (lf 900819986804178998) (lf 12550824099) (lf 12550824099)) (node (lf 15101272265) (lf 138003608846378) (lf 15101272265) (lf 15101272265)) (node (lf 3260711) (lf 909828290536620064) (lf 3260711) (lf 3260711))) (node (node (lf 102815008792731) (lf 868404) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228309023) (lf 8486421113790339317824) (lf 4228309023) (lf 4228309023)) (node (lf 13208400238713586335814) (lf 6494019600652427411464) (lf 13208400238713586335814) (lf 13208400238713586335814)) (node (lf 3342681) (lf 7969885249331675054128) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1204363) (lf 12885426187) (lf 1204363) (lf 1204363)) (node (lf 55528894275619) (lf 7084387488397454164012) (lf 55528894275619) (lf 55528894275619)) (node (lf 927851487757353094) (lf 9150621011627589025888) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1859763) (lf 122058139861004) (lf 1859763) (lf 1859763))) (node (node (lf 112711552835717) (lf 123151745466379) (lf 112711552835717) (lf 112711552835717)) (node (lf 130304007577741) (lf 918844280247222324) (lf 130304007577741) (lf 130304007577741)) (node (lf 5302214727) (lf 1130493676758532122) (lf 5302214727) (lf 5302214727)) (node (lf 3416479) (lf 7231979443291280621590) (lf 3416479) (lf 3416479))) (node (node (lf 10537312403) (lf 7379562406379015110684) (lf 10537312403) (lf 10537312403)) (node (lf 105015777091751) (lf 100062672371766) (lf 105015777091751) (lf 105015777091751)) (node (lf 15034212558) (lf 1130511271360757822) (lf 15034212558) (lf 15034212558)) (node (lf 3391797) (lf 1071984265401270304) (lf 3391797) (lf 3391797))) (node (node (lf 10478164982626875817996) (lf 123157785346106) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1441187619047604256) (lf 8486529200181396406336) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 66527500755045) (lf 7305793433487435923464) (lf 66527500755045) (lf 66527500755045)) (node (lf 3539301) (lf 130855038550084) (lf 3539301) (lf 3539301)))) (node (node (node (lf 4630683653) (lf 16643981323) (lf 4630683653) (lf 4630683653)) (node (lf 10847144912192639614982) (lf 9150485875051465343020) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 7047159881) (lf 1130507969201946632) (lf 7047159881) (lf 7047159881)) (node (lf 7986667575) (lf 7010456383720266088468) (lf 7986667575) (lf 7986667575))) (node (node (lf 1433745) (lf 123154362876000) (lf 1433745) (lf 1433745)) (node (lf 11879702699) (lf 125351037157428) (lf 11879702699) (lf 11879702699)) (node (lf 6107586627) (lf 1130496975696117792) (lf 6107586627) (lf 6107586627)) (node (lf 3162383) (lf 7969714100451206758426) (lf 3162383) (lf 3162383))) (node (node (lf 10134659209) (lf 1026906483659030556) (lf 10134659209) (lf 10134659209)) (node (lf 136902151184567) (lf 7527136375461634375738) (lf 136902151184567) (lf 136902151184567)) (node (lf 140752589619360) (lf 138004682965080) (lf 140752589619360) (lf 140752589619360)) (node (lf 3440961) (lf 1044936279626416164) (lf 3440961) (lf 3440961))) (node (node (lf 4228128799) (lf 123158724870216) (lf 4228128799) (lf 4228128799)) (node (lf 9445602264933595480224) (lf 8412724213885960978504) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 59930564976683) (lf 6124985642184786214924) (lf 59930564976683) (lf 59930564976683)) (node (lf 3391859) (lf 999907981678657598) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1122439) (lf 126452897726516) (lf 1122439) (lf 1122439)) (node (lf 90068884532267570048622602) (lf 94565114265644) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 8560262138234951729288) (lf 1130500272888872972) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1153058410315186360) (lf 7969876226739257507860) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 139277) (lf 10469720092) (lf 139277) (lf 139277)) (node (lf 106114751766673) (lf 837769592289312822) (lf 106114751766673) (lf 106114751766673)) (node (lf 12618104419007622332438) (lf 138004682539044) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3162395) (lf 7969885237237047148570) (lf 3162395) (lf 3162395))) (node (node (lf 828750302433935496) (lf 11543461932) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 12953559227) (lf 1116994970223034426) (lf 12953559227) (lf 12953559227)) (node (lf 107598678076773038304280612) (lf 7305586267904576503816) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3244363) (lf 1044936279760633894) (lf 3244363) (lf 3244363))) (node (node (lf 53330676293663) (lf 868438) (lf 53330676293663) (lf 53330676293663)) (node (lf 8338874188302428700867) (lf 8412724216084984234060) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7315497005) (lf 1071939184081682444) (lf 7315497005) (lf 7315497005)) (node (lf 3473789) (lf 130856783495238) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 548883) (lf 11543085063) (lf 548883) (lf 548883)) (node (lf 2886000675) (lf 1026915279751774252) (lf 2886000675) (lf 2886000675)) (node (lf 8412634141899923931268) (lf 1026943867054456922) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 811091) (lf 7010528436916257636364) (lf 811091) (lf 811091))) (node (node (lf 1400971) (lf 918844280247222279) (lf 1400971) (lf 1400971)) (node (lf 11068532859376786243596) (lf 864793387331960884) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 100344827939107644646129676) (lf 1130491477466808342) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 17248821441) (lf 1071950179869212694) (lf 17248821441) (lf 17248821441))) (node (node (lf 12013707411) (lf 7084369465202851627036) (lf 12013707411) (lf 12013707411)) (node (lf 11363716796102272647188) (lf 900819988146356278) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 50033349713947) (lf 1130512369932877872) (lf 50033349713947) (lf 50033349713947)) (node (lf 3244331) (lf 130854233047072) (lf 3244331) (lf 3244331))) (node (node (lf 837756402579759242) (lf 109963377180726) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 105015911309487) (lf 1008911876090413120) (lf 105015911309487) (lf 105015911309487)) (node (lf 128108608413863) (lf 7969786148149640167432) (lf 128108608413863) (lf 128108608413863)) (node (lf 3473755) (lf 1071975470381858864) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1597587) (lf 13691314252) (lf 1597587) (lf 1597587)) (node (lf 10773132750418740527108) (lf 864785692227010604) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1035941177349128326) (lf 138001460928574) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 958565) (lf 1071961174314565644) (lf 958565) (lf 958565))) (node (node (lf 7527046280383705464964) (lf 136347495612427) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8707709976289488486564) (lf 1026930672914726964) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14966972615) (lf 1130500273828397082) (lf 14966972615) (lf 14966972615)) (node (lf 3383707) (lf 7453367393773962166294) (lf 3383707) (lf 3383707))) (node (node (lf 1286293) (lf 8265006121918684200988) (lf 1286293) (lf 1286293)) (node (lf 135802102669463) (lf 1035927976699183158) (lf 135802102669463) (lf 135802102669463)) (node (lf 123160269275294) (lf 138003609010238) (lf 123160269275294) (lf 123160269275294)) (node (lf 3359031) (lf 1071950180808736804) (lf 3359031) (lf 3359031))) (node (node (lf 88521223397517) (lf 109964048269376) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115691389089) (lf 918844281186779208) (lf 106115691389089) (lf 106115691389089)) (node (lf 7047258185) (lf 7969885227341442498568) (lf 7047258185) (lf 7047258185)) (node (lf 3391851) (lf 130855172767814) (lf 3391851) (lf 3391851)))) (node (node (node (lf 13221568645) (lf 94563771711499) (lf 13221568645) (lf 13221568645)) (node (lf 127005875364007) (lf 8412634126500250615852) (lf 127005875364007) (lf 127005875364007)) (node (lf 119310502125765) (lf 1130514566271811592) (lf 119310502125765) (lf 119310502125765)) (node (lf 2039929) (lf 7010483405318030360596) (lf 2039929) (lf 2039929))) (node (node (lf 1695883) (lf 1117015860944044043) (lf 1695883) (lf 1695883)) (node (lf 11745452199) (lf 125351037190196) (lf 11745452199) (lf 11745452199)) (node (lf 14564352197) (lf 1130512368859136032) (lf 14564352197) (lf 14564352197)) (node (lf 3293455) (lf 7305649328194964455450) (lf 3293455) (lf 3293455))) (node (node (lf 14563942551) (lf 1116978477548650524) (lf 14563942551) (lf 14563942551)) (node (lf 1531963) (lf 8412580091001303466042) (lf 1531963) (lf 1531963)) (node (lf 6778806339) (lf 5460866824533992112136) (lf 6778806339) (lf 6778806339)) (node (lf 3178821) (lf 7969885242734605287460) (lf 3178821) (lf 3178821))) (node (node (lf 10805829787) (lf 136352864600136) (lf 10805829787) (lf 10805829787)) (node (lf 4765294659) (lf 9150611991234194735176) (lf 4765294659) (lf 4765294659)) (node (lf 1630362445917274154) (lf 7010429357724455305228) (lf 1630362445917274154) (lf 1630362445917274154)) (node (lf 3408249) (lf 1044957172092174398) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1122313) (lf 900819990092513334) (lf 1122313) (lf 1122313)) (node (lf 102815948431523) (lf 1008900881645305900) (lf 102815948431523) (lf 102815948431523)) (node (lf 58829979623499) (lf 1130512367516958732) (lf 58829979623499) (lf 58829979623499)) (node (lf 2056379) (lf 1071965572898013204) (lf 2056379) (lf 2056379))) (node (node (lf 3288604689) (lf 10469851164) (lf 3288604689) (lf 3288604689)) (node (lf 864788446912544912) (lf 837769593363054646) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 66526426882121) (lf 138001058676774) (lf 66526426882121) (lf 66526426882121)) (node (lf 3391773) (lf 7231862355198526914592) (lf 3391773) (lf 3391773))) (node (node (lf 972878685320429704) (lf 11543593004) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 12953559197) (lf 9150611983537613340730) (lf 12953559197) (lf 12953559197)) (node (lf 128108474425509) (lf 7305604282303086018568) (lf 128108474425509) (lf 128108474425509)) (node (lf 3178833) (lf 130856783233062) (lf 3178833) (lf 3178833))) (node (node (lf 10625756950164884652048) (lf 15435874394) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 11953832472922519257092) (lf 8486529206778466173004) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 130307430383788) (lf 7305604284502109274124) (lf 130307430383788) (lf 130307430383788)) (node (lf 3383707) (lf 130857454780520) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1138821) (lf 1105972) (lf 1138821) (lf 1138821)) (node (lf 15235063971) (lf 7084369473998944649260) (lf 15235063971) (lf 15235063971)) (node (lf 56630687899719) (lf 125351439925338) (lf 56630687899719) (lf 56630687899719)) (node (lf 2056439) (lf 828759097855049740) (lf 2056439) (lf 2056439))) (node (node (lf 80999653353768227677749252) (lf 112159246434380) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 95119232770189) (lf 918839882200645684) (lf 95119232770189) (lf 95119232770189)) (node (lf 129756131049668) (lf 1130500273559961622) (lf 129756131049668) (lf 129756131049668)) (node (lf 3195139) (lf 7305703369191469744150) (lf 3195139) (lf 3195139))) (node (node (lf 14161207443) (lf 8264961085922410414108) (lf 14161207443) (lf 14161207443)) (node (lf 30239992635415) (lf 8265060179407863906358) (lf 30239992635415) (lf 30239992635415)) (node (lf 12765561280206010400794) (lf 138004682637360) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3457325) (lf 999906880153747488) (lf 3457325) (lf 3457325))) (node (node (lf 18143888236565) (lf 123157516910646) (lf 18143888236565) (lf 18143888236565)) (node (lf 864796144299327646) (lf 1026926274868363328) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 9076870068535266394310) (lf 882806691161735176) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3408225) (lf 972881985465417790) (lf 3408225) (lf 3408225)))) (node (node (node (lf 872488965) (lf 15033491552) (lf 872488965) (lf 872488965)) (node (lf 94569074278532) (lf 864785693569187884) (lf 94569074278532) (lf 94569074278532)) (node (lf 40136939708425) (lf 1130485978969063432) (lf 40136939708425) (lf 40136939708425)) (node (lf 8121147495) (lf 1071965572361142284) (lf 8121147495) (lf 8121147495))) (node (node (lf 647185) (lf 125351037190155) (lf 647185) (lf 647185)) (node (lf 8707709976289488437388) (lf 112155958018100) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 647241) (lf 1130512368456482842) (lf 647241) (lf 647241)) (node (lf 3260681) (lf 1071965573032230934) (lf 3260681) (lf 3260681))) (node (node (lf 10256632915856606773254) (lf 7527172387765978988572) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105015642742935) (lf 8486511180285328752694) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510321697) (lf 138004682801220) (lf 6510321697) (lf 6510321697)) (node (lf 3391803) (lf 7305703376888051138596) (lf 3391803) (lf 3391803))) (node (node (lf 720662262378037388) (lf 123158187999296) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 141300197744801) (lf 109957203279944) (lf 141300197744801) (lf 141300197744801)) (node (lf 128108608659657) (lf 999917873659576328) (lf 128108608659657) (lf 128108608659657)) (node (lf 3539307) (lf 1044953873154637912) (lf 3539307) (lf 3539307)))) (node (node (node (lf 11074183301) (lf 94567328989228) (lf 11074183301) (lf 11074183301)) (node (lf 1035927981531652230) (lf 94564040491052) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 119310502125705) (lf 138004682309640) (lf 119310502125705) (lf 119310502125705)) (node (lf 1693419988130267224) (lf 6493992585651732906004) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1433759) (lf 136348502524010) (lf 1433759) (lf 1433759)) (node (lf 16040452263) (lf 123152416636980) (lf 16040452263) (lf 16040452263)) (node (lf 14497235092) (lf 1130494776941264932) (lf 14497235092) (lf 14497235092)) (node (lf 3227925) (lf 1071950180137648154) (lf 3227925) (lf 3227925))) (node (node (lf 10805747849) (lf 1026906484061798428) (lf 10805747849) (lf 10805747849)) (node (lf 1414164371814563866) (lf 7527172404258653405242) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15369789603) (lf 7305541231908302716936) (lf 15369789603) (lf 15369789603)) (node (lf 3342661) (lf 828755801064947750) (lf 3342661) (lf 3342661))) (node (node (lf 10671579287) (lf 125358016593996) (lf 10671579287) (lf 10671579287)) (node (lf 13624713411) (lf 1026932871938097228) (lf 13624713411) (lf 13624713411)) (node (lf 7315742821) (lf 7969660049559096819724) (lf 7315742821) (lf 7315742821)) (node (lf 3506553) (lf 1071965576119238724) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1188989884648439812) (lf 918836587893719098) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 837765199746654346) (lf 9150611975841031946284) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 113813212455107) (lf 1130488178797658132) (lf 113813212455107) (lf 113813212455107)) (node (lf 2056429) (lf 7305604289999667413014) (lf 2056429) (lf 2056429))) (node (node (lf 10805715085) (lf 7379472334386467536924) (lf 10805715085) (lf 10805715085)) (node (lf 3691421747) (lf 864791189785149494) (lf 3691421747) (lf 3691421747)) (node (lf 1549304248956297288) (lf 1130514568285077542) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 3211553) (lf 828753601639006240) (lf 3211553) (lf 3211553))) (node (node (lf 50031738724379) (lf 12885426228) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738356244527) (lf 8265042170506912530496) (lf 35738356244527) (lf 35738356244527)) (node (lf 1062977070778040516) (lf 6272631650169745866760) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3342673) (lf 1071975469979205674) (lf 3342673) (lf 3342673))) (node (node (lf 15100813471) (lf 126458870415456) (lf 15100813471) (lf 15100813471)) (node (lf 125907571876035) (lf 1117004865827848268) (lf 125907571876035) (lf 125907571876035)) (node (lf 131407076245678) (lf 6051252709085342334988) (lf 131407076245678) (lf 131407076245678)) (lf 3506559))))) (node (node (node (node (node (lf 286725) (lf 10470121500) (lf 286725) (lf 286725)) (node (lf 123708011454621) (lf 15435907174) (lf 123708011454621) (lf 123708011454621)) (node (lf 125907840344261) (lf 1035951066443415638) (lf 125907840344261) (lf 125907840344261)) (node (lf 202317388120112) (lf 1071944681639903244) (lf 202317388120112) (lf 202317388120112))) (node (node (lf 900799099506311300) (lf 1116994971229945914) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 26941055131661) (lf 100061329932340) (lf 26941055131661) (lf 26941055131661)) (node (lf 113263322349706) (lf 1130500273425743892) (lf 113263322349706) (lf 113263322349706)) (node (lf 140754267504828) (lf 1071944682310991894) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 1204243) (lf 864776894657495068) (lf 1204243) (lf 1204243)) (node (lf 12550856883) (lf 864791191127326774) (lf 12550856883) (lf 12550856883)) (node (lf 1777865) (lf 1130507971483648042) (lf 1777865) (lf 1777865)) (node (lf 3162407) (lf 1071953479075233824) (lf 3162407) (lf 3162407))) (node (node (lf 85232590831888008332066826) (lf 15033172020) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4362592287) (lf 918839883140268096) (lf 4362592287) (lf 4362592287)) (node (lf 1892455) (lf 828753600028393480) (lf 1892455) (lf 1892455)) (node (lf 3178841) (lf 130854233178160) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1204359) (lf 12482723851) (lf 1204359) (lf 1204359)) (node (lf 15235113123) (lf 8412535047308448284716) (lf 15235113123) (lf 15235113123)) (node (lf 113812943986883) (lf 1026943867457142880) (lf 113812943986883) (lf 113812943986883)) (node (lf 2056403) (lf 891813890684928012) (lf 2056403) (lf 2056403))) (node (node (lf 112711552868493) (lf 112157300195339) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318390243469) (lf 1035933474257109044) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695823) (lf 138003608682518) (lf 1695823) (lf 1695823)) (node (lf 3285391) (lf 122058139942934) (lf 3285391) (lf 3285391))) (node (node (lf 10182836931262867980292) (lf 837755298638151708) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 11437512784544503578646) (lf 100061598629942) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6510321741) (lf 14899675253) (lf 6510321741) (lf 6510321741)) (node (lf 3260721) (lf 999910178688679968) (lf 3260721) (lf 3260721))) (node (node (lf 51129505521685) (lf 105565599039546) (lf 51129505521685) (lf 51129505521685)) (node (lf 35738356162593) (lf 8486511185782886891584) (lf 35738356162593) (lf 35738356162593)) (node (lf 9076870067985174806694) (lf 7969849198544423469064) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3391845) (lf 909834889216999492) (lf 3391845) (lf 3391845)))) (node (node (node (lf 2483134469) (lf 15436177510) (lf 2483134469) (lf 2483134469)) (node (lf 1368103) (lf 8265042159511796252716) (lf 1368103) (lf 1368103)) (node (lf 5973286981) (lf 1130496974085505032) (lf 5973286981) (lf 5973286981)) (node (lf 974903) (lf 7010438369321756573716) (lf 974903) (lf 974903))) (node (node (lf 1187979) (lf 136347495645195) (lf 1187979) (lf 1187979)) (node (lf 3154468903) (lf 1117004865827602484) (lf 3154468903) (lf 3154468903)) (node (lf 12396644405983100600336) (lf 138004682457114) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 3244301) (lf 828750302701420570) (lf 3244301) (lf 3244301))) (node (node (lf 12282224791) (lf 8412634117704157593628) (lf 12282224791) (lf 12282224791)) (node (lf 9076653869361651826838) (lf 9150611981338590085174) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 140752589668568) (lf 138003609108554) (lf 140752589668568) (lf 140752589668568)) (node (lf 3350935) (lf 1071953479343669284) (lf 3350935) (lf 3350935))) (node (node (lf 1302559) (lf 112163608428616) (lf 1302559) (lf 1302559)) (node (lf 7121298999747529801888) (lf 1026930672914874440) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 128108541542600) (lf 5682263784414951669772) (lf 128108541542600) (lf 128108541542600)) (node (lf 3457393) (lf 7305793463174249873470) (lf 3457393) (lf 3457393)))) (node (node (node (lf 188423) (lf 9060401204) (lf 188423) (lf 188423)) (node (lf 58827831894059) (lf 1008900880974168108) (lf 58827831894059) (lf 58827831894059)) (node (lf 128107668906121) (lf 1130493675819008012) (lf 128107668906121) (lf 128107668906121)) (node (lf 141303956054201) (lf 882806691967041556) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1140957193) (lf 105563585773596) (lf 1140957193) (lf 1140957193)) (node (lf 4362477613) (lf 7379535399074901999670) (lf 4362477613) (lf 4362477613)) (node (lf 48934106488855) (lf 1130512369127571492) (lf 48934106488855) (lf 48934106488855)) (node (lf 3277079) (lf 999903581216161818) (lf 3277079) (lf 3277079))) (node (node (lf 14563942537) (lf 109962706092076) (lf 14563942537) (lf 14563942537)) (node (lf 9224227824150619963546) (lf 918836585679126586) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 59930162520101) (lf 7969660047360073564168) (lf 59930162520101) (lf 59930162520101)) (node (lf 3293511) (lf 909828290939273254) (lf 3293511) (lf 3293511))) (node (node (lf 14966841503) (lf 15033172054) (lf 14966841503) (lf 14966841503)) (node (lf 15235342531) (lf 1035940071327088716) (lf 15235342531) (lf 15235342531)) (node (lf 892973) (lf 6272568601973985820684) (lf 892973) (lf 892973)) (node (lf 3391869) (lf 999917877820325958) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 286731) (lf 1026906486007955484) (lf 286731) (lf 286731)) (node (lf 1335331) (lf 94563771777068) (lf 1335331) (lf 1335331)) (node (lf 13758931077) (lf 1117018059967332438) (lf 13758931077) (lf 13758931077)) (node (lf 974947) (lf 1071946880663191564) (lf 974947) (lf 974947))) (node (node (lf 614411) (lf 105560230330379) (lf 614411) (lf 614411)) (node (lf 11068532859376786292772) (lf 1035927976698888244) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 5167996941) (lf 138003608666132) (lf 5167996941) (lf 5167996941)) (node (lf 3129406) (lf 828753600967917590) (lf 3129406) (lf 3129406))) (node (node (lf 1812127763) (lf 1026906483658752028) (lf 1812127763) (lf 1812127763)) (node (lf 12550824083) (lf 900819987072614454) (lf 12550824083) (lf 12550824083)) (node (lf 16711950553) (lf 1130531061228175402) (lf 16711950553) (lf 16711950553)) (node (lf 3309863) (lf 972878685319921696) (lf 3309863) (lf 3309863))) (node (node (lf 102814874558611) (lf 16643981364) (lf 102814874558611) (lf 102814874558611)) (node (lf 96111964126363120197550110) (lf 918839884214009920) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 128108608643239) (lf 7010555456314998652936) (lf 128108608643239) (lf 128108608643239)) (node (lf 3359067) (lf 999907980739133488) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1335435) (lf 12886040640) (lf 1335435) (lf 1335435)) (node (lf 29140078338053) (lf 7527109346167288709164) (lf 29140078338053) (lf 29140078338053)) (node (lf 8486430125394151096454) (lf 1117015860944126048) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1728691) (lf 1044936278015803404) (lf 1728691) (lf 1728691))) (node (node (lf 112711552966797) (lf 125353386082390) (lf 112711552966797) (lf 112711552966797)) (node (lf 103915460010125) (lf 109956934729780) (lf 103915460010125) (lf 103915460010125)) (node (lf 13893198023) (lf 1130494776270176282) (lf 13893198023) (lf 13893198023)) (node (lf 3449251) (lf 7305766419586253045782) (lf 3449251) (lf 3449251))) (node (node (lf 1220755) (lf 7527136358968959959068) (lf 1220755) (lf 1220755)) (node (lf 105015777091735) (lf 1116992771199778870) (lf 105015777091735) (lf 105015777091735)) (node (lf 123160269275294) (lf 1130512370872401982) (lf 123160269275294) (lf 123160269275294)) (node (lf 3424565) (lf 828753601907441700) (lf 3424565) (lf 3424565))) (node (node (lf 10478164980977407000588) (lf 125356808634426) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 175926222913568) (lf 1026926275271098432) (lf 175926222913568) (lf 175926222913568)) (node (lf 8121032807) (lf 7969876220142187741192) (lf 8121032807) (lf 8121032807)) (node (lf 3424615) (lf 972886383511928902) (lf 3424615) (lf 3424615)))) (node (node (node (lf 9463472261) (lf 16644137080) (lf 9463472261) (lf 9463472261)) (node (lf 10847144912193109417990) (lf 918828887755554860) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 5973286921) (lf 1130511267736879112) (lf 5973286921) (lf 5973286921)) (node (lf 16712130791) (lf 7305604288900155785236) (lf 16712130791) (lf 16712130791))) (node (node (lf 1695889) (lf 123152416636939) (lf 1695889) (lf 1695889)) (node (lf 11879702695) (lf 7114244148) (lf 11879702695) (lf 11879702695)) (node (lf 6107586579) (lf 1130500274231050272) (lf 6107586579) (lf 6107586579)) (node (lf 3211535) (lf 1071944682579427354) (lf 3211535) (lf 3211535))) (node (node (lf 12416376981) (lf 85769021210652) (lf 12416376981) (lf 12416376981)) (node (lf 16711622839) (lf 864793388808405050) (lf 16711622839) (lf 16711622839)) (node (lf 1859683) (lf 15973728373) (lf 1859683) (lf 1859683)) (node (lf 3473729) (lf 130854233079844) (lf 3473729) (lf 3473729))) (node (node (lf 2080595991) (lf 125357748158536) (lf 2080595991) (lf 2080595991)) (node (lf 9445602264933327044768) (lf 1008916274808094792) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 58830516477995) (lf 6272559594774731063308) (lf 58830516477995) (lf 58830516477995)) (node (lf 3424627) (lf 1071965575716585534) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1237127) (lf 136348502523956) (lf 1237127) (lf 1237127)) (node (lf 90068884532267569981440010) (lf 1116987273641672748) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1044953874296258696) (lf 138001058463756) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1153058410315055288) (lf 1071964473386369044) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 2214731785) (lf 123155772080156) (lf 2214731785) (lf 2214731785)) (node (lf 864788446912544912) (lf 8264979114614571089974) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1777753) (lf 1130496976098770982) (lf 1777753) (lf 1777753)) (node (lf 3195163) (lf 1071965573300666394) (lf 3195163) (lf 3195163))) (node (node (lf 972865490509791368) (lf 123156845821996) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 12685107373) (lf 102261695660090) (lf 12685107373) (lf 12685107373)) (node (lf 107598678058756990325784612) (lf 7969669054559328321544) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3342667) (lf 130854233096230) (lf 3342667) (lf 3342667))) (node (node (lf 35736342732817) (lf 16643981398) (lf 35736342732817) (lf 35736342732817)) (node (lf 1613893) (lf 8486511192379956658252) (lf 1613893) (lf 1613893)) (node (lf 15906676941) (lf 6051225687487578062860) (lf 15906676941) (lf 15906676941)) (node (lf 3506557) (lf 999917878088761418) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 548899) (lf 11543830572) (lf 548899) (lf 548899)) (node (lf 11208532131) (lf 94565113954348) (lf 11208532131) (lf 11208532131)) (node (lf 1630279) (lf 123152416637018) (lf 1630279) (lf 1630279)) (node (lf 811059) (lf 7453250294686092181516) (lf 811059) (lf 811059))) (node (node (lf 1663115) (lf 1026930675263766600) (lf 1663115) (lf 1663115)) (node (lf 97318390292645) (lf 102260621656116) (lf 97318390292645) (lf 97318390292645)) (node (lf 130305886871749) (lf 1130493676490096662) (lf 130305886871749) (lf 130305886871749)) (node (lf 141303889002688) (lf 828759098526138390) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 14161191059) (lf 7379517370382741323804) (lf 14161191059) (lf 14161191059)) (node (lf 1387172460461588500) (lf 9150485880549023481910) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1558296054712647754) (lf 1130514568956166192) (lf 1558296054712647754) (lf 1558296054712647754)) (node (lf 3309867) (lf 7305766425083811184672) (lf 3309867) (lf 3309867))) (node (node (lf 837755303000948874) (lf 112162400469046) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 105015911309471) (lf 1026926274868330560) (lf 105015911309471) (lf 105015911309471)) (node (lf 131407143526599) (lf 999895883426693128) (lf 131407143526599) (lf 131407143526599)) (node (lf 3490139) (lf 130856783314992) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1597603) (lf 1106006) (lf 1597603) (lf 1597603)) (node (lf 10773348923200854310916) (lf 864785692495446060) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1646665) (lf 16846274677) (lf 1646665) (lf 1646665)) (node (lf 958517) (lf 7969876222341210996748) (lf 958517) (lf 958517))) (node (node (lf 7527046286980976582794) (lf 136348770959446) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8707655931444491223180) (lf 1035937872303685684) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16040714439) (lf 138001058578458) (lf 16040714439) (lf 16040714439)) (node (lf 3178761) (lf 1071964473520586774) (lf 3178761) (lf 3178761))) (node (node (lf 1220741) (lf 8412580074508629049372) (lf 1220741) (lf 1220741)) (node (lf 105015642841255) (lf 100062672404534) (lf 105015642841255) (lf 105015642841255)) (node (lf 14966964382) (lf 138004682752062) (lf 14966964382) (lf 14966964382)) (node (lf 3424567) (lf 828759099465662500) (lf 3424567) (lf 3424567))) (node (node (lf 86322065875085) (lf 112163071557696) (lf 86322065875085) (lf 86322065875085)) (node (lf 141300197744825) (lf 8265060189303468556360) (lf 141300197744825) (lf 141300197744825)) (node (lf 66527500738633) (lf 999907978054778888) (lf 66527500738633) (lf 66527500738633)) (node (lf 3441003) (lf 1044946176573243466) (lf 3441003) (lf 3441003)))) (node (node (node (lf 10000375941) (lf 1026915282100977708) (lf 10000375941) (lf 10000375941)) (node (lf 819750800901554310) (lf 8486421102795223040044) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 128106595147973) (lf 1130522262853320712) (lf 128106595147973) (lf 128106595147973)) (node (lf 13872496543863466164312) (lf 7305631310497920057364) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1302663) (lf 125351439925259) (lf 1302663) (lf 1302663)) (node (lf 12819226795) (lf 7114276916) (lf 12819226795) (lf 12819226795)) (node (lf 14161584277) (lf 1130514567882424352) (lf 14161584277) (lf 14161584277)) (node (lf 3326223) (lf 999889287564787738) (lf 3326223) (lf 3326223))) (node (node (lf 12416376969) (lf 8412724189696705167388) (lf 12416376969) (lf 12416376969)) (node (lf 34638576050203) (lf 8486367067296275890234) (lf 34638576050203) (lf 34638576050203)) (node (lf 7181492323) (lf 6051162634893771505672) (lf 7181492323) (lf 7181492323)) (node (lf 3195205) (lf 999907979933827108) (lf 3195205) (lf 3195205))) (node (node (lf 10805829783) (lf 13690912844) (lf 10805829783) (lf 10805829783)) (node (lf 5033730115) (lf 1117002666804592712) (lf 5033730115) (lf 5033730115)) (node (lf 13355929156955920744490) (lf 7231790286609372577804) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3424633) (lf 130856783429694) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1188959098322862084) (lf 100064618528822) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 102816082649251) (lf 9150593961442522431532) (lf 102816082649251) (lf 102816082649251)) (node (lf 58829979639883) (lf 138003608600588) (lf 58829979639883) (lf 58829979639883)) (node (lf 893021) (lf 999917874464882708) (lf 893021) (lf 893021))) (node (node (lf 270353) (lf 136349911810076) (lf 270353) (lf 270353)) (node (lf 105564995960976) (lf 9150422830154240180278) (lf 105564995960976) (lf 105564995960976)) (node (lf 66526963769417) (lf 1130507971215212582) (lf 66526963769417) (lf 66526963769417)) (node (lf 3490077) (lf 7305649331493499338784) (lf 3490077) (lf 3490077))) (node (node (lf 972878685320413320) (lf 136350985551916) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 12684992669) (lf 7527172407557188288576) (lf 12684992669) (lf 12684992669)) (node (lf 130307766132933) (lf 6051252706886319079432) (lf 130307766132933) (lf 130307766132933)) (node (lf 3211601) (lf 7010555475006696325162) (lf 3211601) (lf 3211601))) (node (node (lf 10625756967207516225552) (lf 868442) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 97926681079912863791333380) (lf 1026932872340865100) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040902862) (lf 7453178237092054122508) (lf 16040902862) (lf 16040902862)) (lf 3408255)))) (node (node (node (node (lf 1204357) (lf 1138740) (lf 1204357) (lf 1204357)) (node (lf 11476983971) (lf 7379517379178834346028) (lf 11476983971) (lf 11476983971)) (node (lf 98530627489893313900199942) (lf 1117018059967332442) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2023651) (lf 7010555458514021908492) (lf 2023651) (lf 2023651))) (node (node (lf 81000833945388945089052676) (lf 112156226453515) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 130303739125925) (lf 105558888153140) (lf 130303739125925) (lf 130303739125925)) (node (lf 112713499443340) (lf 138001058545686) (lf 112713499443340) (lf 112713499443340)) (node (lf 3219847) (lf 999895884366217238) (lf 3219847) (lf 3219847))) (node (node (lf 14161240211) (lf 8412535038512355262492) (lf 14161240211) (lf 14161240211)) (node (lf 34638307581975) (lf 8412634131997808754742) (lf 34638307581975) (lf 34638307581975)) (node (lf 1558295504352788506) (lf 138001461477438) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3522861) (lf 1071964474191675424) (lf 3522861) (lf 3522861))) (node (node (lf 18143888236557) (lf 125356540198966) (lf 18143888236557) (lf 18143888236557)) (node (lf 864796144299262110) (lf 1035933474257322048) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 9076870068535266394278) (lf 891813890416492552) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3440993) (lf 122058542874686) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1409359877) (lf 15033171979) (lf 1409359877) (lf 1409359877)) (node (lf 125355869642914) (lf 9150449846254446313516) (lf 125355869642914) (lf 125355869642914)) (node (lf 5973286983) (lf 1130488177992351752) (lf 5973286983) (lf 5973286983)) (node (lf 8121147479) (lf 999910177346502668) (lf 8121147479) (lf 8121147479))) (node (node (lf 253963) (lf 125353654517850) (lf 253963) (lf 253963)) (node (lf 1433647) (lf 112156226453556) (lf 1433647) (lf 1433647)) (node (lf 6510190665) (lf 1130514567479771162) (lf 6510190665) (lf 6510190665)) (node (lf 3293449) (lf 1071967772055519254) (lf 3293449) (lf 3293449))) (node (node (lf 10256777031044682629126) (lf 8265042150715703230492) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 7010591510958326464662) (lf 1008906379203444790) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510288929) (lf 1130514570432561222) (lf 6510288929) (lf 6510288929)) (node (lf 3440955) (lf 7453277329477995986980) (lf 3440955) (lf 3440955))) (node (node (lf 846764701413228692) (lf 125357211287616) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 106115557171377) (lf 1026930672914841672) (lf 106115557171377) (lf 106115557171377)) (node (lf 136904835915977) (lf 8560262102494514708488) (lf 136904835915977) (lf 136904835915977)) (node (lf 3285391) (lf 130856380727384) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221666949) (lf 1116987274648551468) (lf 13221666949) (lf 13221666949)) (node (lf 8486322024707295297670) (lf 1008900880974135340) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128106595147913) (lf 1130484879725854732) (lf 128106595147913) (lf 128106595147913)) (node (lf 141303956299961) (lf 999889287162134548) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1695903) (lf 136347495776267) (lf 1695903) (lf 1695903)) (node (lf 16040583343) (lf 1117015860944044084) (lf 16040583343) (lf 16040583343)) (node (lf 118761350267028) (lf 1130496975964553252) (lf 118761350267028) (lf 118761350267028)) (node (lf 3277077) (lf 7305703371390492999706) (lf 3277077) (lf 3277077))) (node (node (lf 12416458901) (lf 9150611967044938924060) (lf 12416458901) (lf 12416458901)) (node (lf 1414162721943142426) (lf 8265042167208377647162) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15504007363) (lf 7969624018563054534664) (lf 15504007363) (lf 15504007363)) (node (lf 3162439) (lf 828759099599880230) (lf 3162439) (lf 3162439))) (node (node (lf 12819095707) (lf 126457528238156) (lf 12819095707) (lf 12819095707)) (node (lf 14161584323) (lf 112157300277324) (lf 14161584323) (lf 14161584323)) (node (lf 7315742797) (lf 999880490532110348) (lf 7315742797) (lf 7315742797)) (node (lf 3539321) (lf 999917877686108228) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1188989885118226438) (lf 102260621656075) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 837764100167843978) (lf 1035922479409578028) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 927853687049044106) (lf 1130491477332590612) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2056381) (lf 999883789738131478) (lf 2056381) (lf 2056381))) (node (node (lf 11879456909) (lf 8264916049926136627228) (lf 11879456909) (lf 11879456909)) (node (lf 3959857203) (lf 864791190053584950) (lf 3959857203) (lf 3959857203)) (node (lf 15101272265) (lf 138003608813606) (lf 15101272265) (lf 15101272265)) (node (lf 3244321) (lf 7305658338692754096160) (lf 3244321) (lf 3244321))) (node (node (lf 50029859659795) (lf 13422362676) (lf 50029859659795) (lf 50029859659795)) (node (lf 35738356244511) (lf 8412616123096857378880) (lf 35738356244511) (lf 35738356244511)) (node (lf 1062977070778040484) (lf 6493992579054663139336) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3359063) (lf 891813893100847152) (lf 3359063) (lf 3359063))) (node (node (lf 10805813393) (lf 136354475212896) (lf 10805813393) (lf 10805813393)) (node (lf 13758931139) (lf 123151745499222) (lf 13758931139) (lf 13758931139)) (node (lf 131407076245678) (lf 7010483400919983849484) (lf 131407076245678) (lf 131407076245678)) (lf 3539327))))) (node (node (node (node (node (lf 548869) (lf 85770967367708) (lf 548869) (lf 548869)) (node (lf 15100813457) (lf 136354877866086) (lf 15100813457) (lf 15100813457)) (node (lf 15369576645) (lf 123152416637014) (lf 15369576645) (lf 15369576645)) (node (lf 974965) (lf 6493992581253686394892) (lf 974965) (lf 974965))) (node (node (lf 106507) (lf 1116994971498381370) (lf 106507) (lf 106507)) (node (lf 24741897609229) (lf 100061598367796) (lf 24741897609229) (lf 24741897609229)) (node (lf 1679437) (lf 1130507970007253012) (lf 1679437) (lf 1679437)) (node (lf 3129462) (lf 6493992586751244533782) (lf 3129462) (lf 3129462))) (node (node (lf 1543675923) (lf 918820090991247388) (lf 1543675923) (lf 1543675923)) (node (lf 12282388643) (lf 9150449851752004452406) (lf 12282388643) (lf 12282388643)) (node (lf 2040025) (lf 1130512369530224682) (lf 2040025) (lf 2040025)) (node (lf 3211559) (lf 855785095008075808) (lf 3211559) (lf 3211559))) (node (node (lf 85232590957989897477251082) (lf 15301640244) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 34638576148527) (lf 8265060184905422045248) (lf 34638576148527) (lf 34638576148527)) (node (lf 57731273252903) (lf 7305658325498614562824) (lf 57731273252903) (lf 57731273252903)) (node (lf 3227993) (lf 999903582692556848) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1335431) (lf 12483387450) (lf 1335431) (lf 1335431)) (node (lf 8338730055520019054755) (lf 819749697295401004) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127007083520195) (lf 9150612004428334268512) (lf 127007083520195) (lf 127007083520195)) (node (lf 2056371) (lf 909828289194442764) (lf 2056371) (lf 2056371))) (node (node (lf 95118293049477) (lf 112159515033676) (lf 95118293049477) (lf 95118293049477)) (node (lf 130304007577765) (lf 105560230330420) (lf 130304007577765) (lf 130304007577765)) (node (lf 647243) (lf 138004682424342) (lf 647243) (lf 647243)) (node (lf 3318163) (lf 1044936278686892054) (lf 3318163) (lf 3318163))) (node (node (lf 1243008891726479364) (lf 837755299711893532) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 101717107957927) (lf 1008906378532274230) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510321693) (lf 16846143672) (lf 6510321693) (lf 6510321693)) (node (lf 3309873) (lf 999917875270189088) (lf 3309873) (lf 3309873))) (node (node (lf 51129505521677) (lf 109963645616186) (lf 51129505521677) (lf 51129505521677)) (node (lf 175926223028272) (lf 1008911876761583680) (lf 175926223028272) (lf 175926223028272)) (node (lf 1908841) (lf 999903580008202248) (lf 1908841) (lf 1908841)) (node (lf 3424613) (lf 972885284000301124) (lf 3424613) (lf 3424613)))) (node (node (node (lf 4630618117) (lf 1138794) (lf 4630618117) (lf 4630618117)) (node (lf 10846928735012479320070) (lf 8486403088396713525292) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 7047028805) (lf 1130500272620437512) (lf 7047028805) (lf 7047028805)) (node (lf 7986798679) (lf 999881590580625428) (lf 7986798679) (lf 7986798679))) (node (node (lf 1187975) (lf 136348770959450) (lf 1187975) (lf 1187975)) (node (lf 4228243499) (lf 6040502324) (lf 4228243499) (lf 4228243499)) (node (lf 1728595) (lf 1130493677161185312) (lf 1728595) (lf 1728595)) (node (lf 3260685) (lf 7010483408616565243930) (lf 3260685) (lf 3260685))) (node (node (lf 819742003734659206) (lf 8486421093999130017820) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9076653868811560468630) (lf 1116992771199942710) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709958062240) (lf 138004682850378) (lf 123709958062240) (lf 123709958062240)) (node (lf 3375425) (lf 972878685588357156) (lf 3375425) (lf 3375425))) (node (node (lf 2214846491) (lf 13422477384) (lf 2214846491) (lf 2214846491)) (node (lf 9445602264933595545776) (lf 109958277054536) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 136355080093896) (lf 5903624713299868942348) (lf 136355080093896) (lf 136355080093896)) (node (lf 3482023) (lf 7969876249829001691198) (lf 3482023) (lf 3482023)))) (node (node (node (lf 319495) (lf 6040223755) (lf 319495) (lf 319495)) (node (lf 58827831861283) (lf 1026915279752085548) (lf 58827831861283) (lf 58827831861283)) (node (lf 1044953874296258756) (lf 1130494775330652172) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 136904835801273) (lf 1044936278552674324) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 2214731789) (lf 109961632350236) (lf 2214731789) (lf 2214731789)) (node (lf 4362477585) (lf 7527109351664846848054) (lf 4362477585) (lf 4362477585)) (node (lf 12618104419557713788998) (lf 1130514568150859812) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3293463) (lf 7305793443383040573466) (lf 3293463) (lf 3293463))) (node (node (lf 14564139169) (lf 112161729380396) (lf 14564139169) (lf 14564139169)) (node (lf 9224218816401005428890) (lf 9150503897146556252218) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 57731139018789) (lf 999880490263674888) (lf 57731139018789) (lf 57731139018789)) (node (lf 3342663) (lf 972878685722574886) (lf 3342663) (lf 3342663))) (node (node (lf 8191210140627843104918) (lf 15301640278) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14161633475) (lf 112157300310092) (lf 14161633475) (lf 14161633475)) (node (lf 7315693645) (lf 7231799293808627335180) (lf 7315693645) (lf 7315693645)) (node (lf 3416479) (lf 8560262136579375169606) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 548875) (lf 85769020735499) (lf 548875) (lf 548875)) (node (lf 2617548835) (lf 94564040212524) (lf 2617548835) (lf 2617548835)) (node (lf 125907840311429) (lf 126450951569494) (lf 125907840311429) (lf 125907840311429)) (node (lf 974931) (lf 828753600296828940) (lf 974931) (lf 974931))) (node (node (lf 1155211) (lf 1116998269764829248) (lf 1155211) (lf 1155211)) (node (lf 11068532859376786292748) (lf 100062672109620) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 42336231399437) (lf 138004682407956) (lf 42336231399437) (lf 42336231399437)) (node (lf 17249018081) (lf 7305658333195195957270) (lf 17249018081) (lf 17249018081))) (node (node (lf 10134659219) (lf 1116978477548339228) (lf 10134659219) (lf 10134659219)) (node (lf 1387172460461703204) (lf 8265042165009354391606) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 16711885001) (lf 138004682588202) (lf 16711885001) (lf 16711885001)) (node (lf 3162411) (lf 122058140024864) (lf 3162411) (lf 3162411))) (node (node (lf 6862900449933387776138) (lf 102266795671606) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115691405495) (lf 9150503900445091135552) (lf 106115691405495) (lf 106115691405495)) (node (lf 131407277777095) (lf 7231916385199915925512) (lf 131407277777095) (lf 131407277777095)) (node (lf 3391835) (lf 1071965574777061424) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1597579) (lf 13422878792) (lf 1597579) (lf 1597579)) (node (lf 55528894341157) (lf 8412553061706957799468) (lf 55528894341157) (lf 55528894341157)) (node (lf 1035937878814244998) (lf 1117018059967381604) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1126035161941164210) (lf 7453340366678639755276) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 6346382602072256233604) (lf 7114244107) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130303739076749) (lf 109957203165236) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966972619) (lf 765696606900404250) (lf 14966972619) (lf 14966972619)) (node (lf 3482023) (lf 999903580947726358) (lf 3482023) (lf 3482023))) (node (node (lf 10537312403) (lf 864776896133988380) (lf 10537312403) (lf 10537312403)) (node (lf 101717107859607) (lf 1008906378532306998) (lf 101717107859607) (lf 101717107859607)) (node (lf 15034212510) (lf 1130514569895690302) (lf 15034212510) (lf 15034212510)) (node (lf 3473717) (lf 7010528450110397169700) (lf 3473717) (lf 3473717))) (node (node (lf 10478164982626875768844) (lf 12483117114) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 106115691421873) (lf 9150611986836148224064) (lf 106115691421873) (lf 106115691421873)) (node (lf 7047274569) (lf 8560172030501967134728) (lf 7047274569) (lf 7047274569)) (node (lf 3457383) (lf 122059079745606) (lf 3457383) (lf 3457383)))) (node (node (node (lf 10000343173) (lf 837764092583575563) (lf 10000343173) (lf 10000343173)) (node (lf 88859811120685952352403462) (lf 918828888023990316) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7047028745) (lf 891787500862357512) (lf 7047028745) (lf 7047028745)) (node (lf 16712130743) (lf 7969687075554907602964) (lf 16712130743) (lf 16712130743))) (node (node (lf 1302667) (lf 123154631311456) (lf 1302667) (lf 1302667)) (node (lf 12819243183) (lf 136347495612468) (lf 12819243183) (lf 12819243183)) (node (lf 1728707) (lf 138001058627616) (lf 1728707) (lf 1728707)) (node (lf 3244303) (lf 6493992588950267789338) (lf 3244303) (lf 3244303))) (node (node (lf 10805764233) (lf 1116978477548617756) (lf 10805764233) (lf 10805764233)) (node (lf 16711688377) (lf 864793389076840506) (lf 16711688377) (lf 16711688377)) (node (lf 6913040483) (lf 16846274782) (lf 6913040483) (lf 6913040483)) (node (lf 3522881) (lf 7305766427282834440228) (lf 3522881) (lf 3522881))) (node (node (lf 4228112411) (lf 126457259802696) (lf 4228112411) (lf 4228112411)) (node (lf 9445602263833815416992) (lf 9150593976835685220424) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1630362445917470794) (lf 6493920523659648335884) (lf 1630362445917470794) (lf 1630362445917470794)) (node (lf 3252619) (lf 999917877283455038) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1368199) (lf 136348770959412) (lf 1368199) (lf 1368199)) (node (lf 96218878664867) (lf 8412724198492798189612) (lf 96218878664867) (lf 96218878664867)) (node (lf 1044953874296242312) (lf 1130507969470382092) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1121531562716496056) (lf 7969885233938512265236) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 3288473609) (lf 125354795368476) (lf 3288473609) (lf 3288473609)) (node (lf 105564995961004) (lf 8412553067204515938358) (lf 105564995961004) (lf 105564995961004)) (node (lf 53332287348809) (lf 1130500274633703462) (lf 53332287348809) (lf 53332287348809)) (node (lf 3244315) (lf 999917874867535898) (lf 3244315) (lf 3244315))) (node (node (lf 972878685320429716) (lf 125355869110316) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 12685107357) (lf 1116994970223067194) (lf 12685107357) (lf 12685107357)) (node (lf 107598678076771388835266596) (lf 1071939183813246984) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3457357) (lf 1071961176059396134) (lf 3457357) (lf 3457357))) (node (node (lf 53330676293661) (lf 15033172058) (lf 53330676293661) (lf 53330676293661)) (node (lf 55530505150531) (lf 1008918473831350348) (lf 55530505150531) (lf 55530505150531)) (node (lf 15906676909) (lf 828747003226963980) (lf 15906676909) (lf 15906676909)) (node (lf 3539325) (lf 130856783642712) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 77978150488493595035746308) (lf 11543085067) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11476967587) (lf 1116987273641361452) (lf 11476967587) (lf 11476967587)) (node (lf 47833655337027) (lf 1117015860944044122) (lf 47833655337027) (lf 47833655337027)) (node (lf 679987) (lf 999892585160196108) (lf 679987) (lf 679987))) (node (node (lf 1155085) (lf 1035937874518523976) (lf 1155085) (lf 1155085)) (node (lf 97318390292621) (lf 1116994970222805044) (lf 97318390292621) (lf 97318390292621)) (node (lf 112713566560397) (lf 1130494776001740822) (lf 112713566560397) (lf 112713566560397)) (node (lf 3162371) (lf 7010555464011580047382) (lf 3162371) (lf 3162371))) (node (node (lf 10403111059) (lf 7527091322972686172188) (lf 10403111059) (lf 10403111059)) (node (lf 1499191) (lf 918834385313693750) (lf 1499191) (lf 1499191)) (node (lf 1558296054712647706) (lf 122057602801712) (lf 1558296054712647706) (lf 1558296054712647706)) (node (lf 3391789) (lf 999903581618815008) (lf 3391789) (lf 3391789))) (node (node (lf 837756402512576650) (lf 12214517814) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 7084410014100092207262) (lf 1116998268757917760) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 135805726941383) (lf 1071953477464621064) (lf 135805726941383) (lf 135805726941383)) (node (lf 3539291) (lf 882809992917844030) (lf 3539291) (lf 3539291)))) (node (node (node (lf 7158066364012550996100) (lf 704523) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125905692565667) (lf 8265006130714777223212) (lf 125905692565667) (lf 125905692565667)) (node (lf 4899528773) (lf 1130480481410842632) (lf 4899528773) (lf 4899528773)) (node (lf 2023543) (lf 1071964472849498124) (lf 2023543) (lf 2023543))) (node (node (lf 7527046286980775231620) (lf 123151745499147) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8707709976289488486540) (lf 109958276907060) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16040845519) (lf 1130507970409906202) (lf 16040845519) (lf 16040845519)) (node (lf 3211529) (lf 7969885235038023893014) (lf 3211529) (lf 3211529))) (node (node (lf 10537312389) (lf 864776897476165660) (lf 10537312389) (lf 10537312389)) (node (lf 105015642841239) (lf 1116992771199811638) (lf 105015642841239) (lf 105015642841239)) (node (lf 1843297) (lf 1130512371275055172) (lf 1843297) (lf 1843297)) (node (lf 3522871) (lf 7010555471708161441828) (lf 3522871) (lf 3522871))) (node (node (lf 88521223348365) (lf 12885606464) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115691323553) (lf 918844282260521032) (lf 106115691323553) (lf 106115691323553)) (node (lf 8121032777) (lf 8560181037701221892104) (lf 8121032777) (lf 8121032777)) (node (lf 3457387) (lf 130855441203274) (lf 3457387) (lf 3457387)))) (node (node (node (lf 11074117765) (lf 1026915282369413164) (lf 11074117765) (lf 11074117765)) (node (lf 1035923583015338118) (lf 918828889097732140) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 110514274869385) (lf 138003608567816) (lf 110514274869385) (lf 110514274869385)) (node (lf 1693419988264583272) (lf 7969714097152671875092) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1433735) (lf 1117018061242564708) (lf 1433735) (lf 1433735)) (node (lf 16040452267) (lf 136347495645236) (lf 16040452267) (lf 16040452267)) (node (lf 14564237461) (lf 138003608764448) (lf 14564237461) (lf 14564237461)) (node (lf 3178773) (lf 828753601236353050) (lf 3178773) (lf 3178773))) (node (node (lf 14563860617) (lf 1008892085552283676) (lf 14563860617) (lf 14563860617)) (node (lf 1414164371814629418) (lf 864793390150582330) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15504023779) (lf 6272523563778688778248) (lf 15504023779) (lf 15504023779)) (node (lf 3227973) (lf 1071965573971755044) (lf 3227973) (lf 3227973))) (node (node (lf 12819112095) (lf 13690945612) (lf 12819112095) (lf 12819112095)) (node (lf 5033746499) (lf 112156226535500) (lf 5033746499) (lf 5033746499)) (node (lf 1941613) (lf 7305577262904345001996) (lf 1941613) (lf 1941613)) (node (lf 3449251) (lf 1071984267414536254) (lf 3449251) (lf 3449251)))) (node (node (node (lf 9740205138888510980100) (lf 1008906378532012043) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 6862972516324592599178) (lf 8486529189186280128556) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 58829979607107) (lf 138004682342412) (lf 58829979607107) (lf 58829979607107)) (node (lf 208914994790492) (lf 5903651740395191353366) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 401425) (lf 774704901304713244) (lf 401425) (lf 401425)) (node (lf 105564995944592) (lf 7379562420672666271798) (lf 105564995944592) (lf 105564995944592)) (node (lf 1549291054346977352) (lf 1130511269750145062) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 3522845) (lf 7453223284083444187168) (lf 3522845) (lf 3522845))) (node (node (lf 1269787) (lf 12214255668) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 900825484362317888) (lf 1564735) (lf 1564735)) (node (lf 128108474179749) (lf 7305631303900850290696) (lf 128108474179749) (lf 128108474179749)) (node (lf 3244369) (lf 1044936280029069354) (lf 3244369) (lf 3244369))) (node (node (lf 10805829789) (lf 16643981402) (lf 10805829789) (lf 10805829789)) (node (lf 11953940559313576148996) (lf 9150611993433217990732) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040902830) (lf 7969687071156861091852) (lf 16040902830) (lf 16040902830)) (lf 3441023)))) (node (node (node (node (lf 1335429) (lf 12214919222) (lf 1335429) (lf 1335429)) (node (lf 12013854883) (lf 819749695953223724) (lf 12013854883) (lf 12013854883)) (node (lf 98531217785703672605851654) (lf 126450951569498) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2023635) (lf 1071953477733056524) (lf 2023635) (lf 2023635))) (node (node (lf 81000834017446539126980612) (lf 112159514902604) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 103915460059277) (lf 105559156588596) (lf 103915460059277) (lf 103915460059277)) (node (lf 129756131049612) (lf 1130507970141470742) (lf 129756131049612) (lf 129756131049612)) (node (lf 3227907) (lf 1071953478404145174) (lf 3227907) (lf 3227907))) (node (node (lf 7748434236364146507923) (lf 819740901202378780) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65425170161687) (lf 8486421108292781178934) (lf 65425170161687) (lf 65425170161687)) (node (lf 6510321755) (lf 138001998348358) (lf 6510321755) (lf 6510321755)) (node (lf 3178801) (lf 7969885240535582031904) (lf 3178801) (lf 3178801))) (node (node (lf 15944730714125) (lf 126456051843126) (lf 15944730714125) (lf 15944730714125)) (node (lf 864796144030826654) (lf 105560230543424) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 8781695141208057757862) (lf 972878683709308936) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3490145) (lf 1044939579503476798) (lf 3490145) (lf 3490145)))) (node (node (node (lf 2483101701) (lf 15301927012) (lf 2483101701) (lf 2483101701)) (node (lf 1026915284114751620) (lf 7527172396562072010796) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7047028807) (lf 1130491476527284232) (lf 7047028807) (lf 7047028807)) (node (lf 8121147447) (lf 999917873928011788) (lf 8121147447) (lf 8121147447))) (node (node (lf 385055) (lf 9060565082) (lf 385055) (lf 385055)) (node (lf 3288719403) (lf 1008918473160097844) (lf 3288719403) (lf 3288719403)) (node (lf 630857) (lf 1130522264061280282) (lf 630857) (lf 630857)) (node (lf 3326217) (lf 1071975468637028374) (lf 3326217) (lf 3326217))) (node (node (lf 10256777044239291965446) (lf 9150485866255372320796) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 9076653869361651925158) (lf 9150593966940080570422) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1585320401323098144) (lf 138003609075782) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3522875) (lf 7969786163542802956324) (lf 3522875) (lf 3522875))) (node (node (lf 846764701413228684) (lf 126456722931776) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 106115288670369) (lf 109958277021768) (lf 106115288670369) (lf 106115288670369)) (node (lf 136904835899593) (lf 1071975467697504264) (lf 136904835899593) (lf 136904835899593)) (node (lf 3375473) (lf 127558248497256) (lf 3375473) (lf 3375473)))) (node (node (node (lf 13221798021) (lf 100064618266676) (lf 13221798021) (lf 13221798021)) (node (lf 1400875) (lf 1026915279752052780) (lf 1400875) (lf 1400875)) (node (lf 128107668906181) (lf 1130485979237498892) (lf 128107668906181) (lf 128107668906181)) (node (lf 136905775456441) (lf 828753600833699860) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1695919) (lf 94568469331996) (lf 1695919) (lf 1695919)) (node (lf 8781505959783715651750) (lf 125351439925300) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14094467220) (lf 792723702222815268) (lf 14094467220) (lf 14094467220)) (node (lf 3326229) (lf 891813891624452122) (lf 3326229) (lf 3326229))) (node (node (lf 12416360585) (lf 100067101294636) (lf 12416360585) (lf 12416360585)) (node (lf 105015911211163) (lf 9150485882748046737466) (lf 105015911211163) (lf 105015911211163)) (node (lf 15504007331) (lf 5903624711100845686792) (lf 15504007331) (lf 15504007331)) (node (lf 3211591) (lf 855785095410728998) (lf 3211591) (lf 3211591))) (node (node (lf 14966579355) (lf 13691076684) (lf 14966579355) (lf 14966579355)) (node (lf 15235326147) (lf 1117004865827684428) (lf 15235326147) (lf 15235326147)) (node (lf 7315742765) (lf 8559955859918876213260) (lf 7315742765) (lf 7315742765)) (node (lf 3187075) (lf 8560262135479863541828) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9731907717) (lf 102263910252602) (lf 9731907717) (lf 9731907717)) (node (lf 837765199679471754) (lf 1116987273641803820) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 927853687049044106) (lf 1130493676355878932) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2105581) (lf 828750302432985110) (lf 2105581) (lf 2105581))) (node (node (lf 10805715081) (lf 774704904928591900) (lf 10805715081) (lf 10805715081)) (node (lf 3557187619) (lf 8265006136212335362102) (lf 3557187619) (lf 3557187619)) (node (lf 16711950553) (lf 138004682555430) (lf 16711950553) (lf 16711950553)) (node (lf 3277089) (lf 7305676353091263610912) (lf 3277089) (lf 3277089))) (node (node (lf 50031738740763) (lf 13690830900) (lf 50031738740763) (lf 50031738740763)) (node (lf 4362592315) (lf 900825485704495168) (lf 4362592315) (lf 4362592315)) (node (lf 1044961022799544484) (lf 7305649318299359805448) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3408215) (lf 972878686393663536) (lf 3408215) (lf 3408215))) (node (node (lf 12953329821) (lf 126459138850916) (lf 12953329821) (lf 12953329821)) (node (lf 125907840311491) (lf 125351037190230) (lf 125907840311491) (lf 125907840311491)) (node (lf 893033) (lf 7305631306099873546252) (lf 893033) (lf 893033)) (lf 1105931))))))
set_option maxRecDepth 524288 in
private def p33579 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd0c1fd40bd8ce642bc13380bd1a360ec41ce80c905d9099e33981d707660e7205ec2671a1e02f41418ceb050a31dc02b808f057e42bc3398cd92192434c62d90cd033202bc06490ab03260c5c196832b198a329c67f810d0426412a866ca2f057e022c33983a1073a0cac1d190cd19fd434e02b808f0cfa03e411d80af0062057c0de90d183ba4292857c0bd04ce343c045867d0ce6032c06880db057a0b641678cff1a360a0c1428ceb18ee015c0578199215e0e641d183b319b2433462d823b02be00c485281bca19b03cc864806703e21be437e86990d421b2c35c80c3097601f2857c2671a1e02f41678d1b050633ac1428c7705b233fc10982bd01b60c5c1968ca700ae08ec01890a5198a0734086904b80ce04ec12386e50f7a1c2a409c13b00ea1b84390c7df0d691aae3f086d88d3b0ecc694439b876234a2133c67301261a72132c105021a42ba121c09520950536353870c817b28bc0a689730ce6258440c87211a1e0994133839b0d56176c2a88813102e25ac05e86270c360ddc1218399073a0c5c16c82cf19fe0d0c68d82470e121a8436790cd018603cc0778cd9219f058c62d50cd88ea1a342e790cb8fea428e3f387b2848734a41d189730ce6258440c87211a1e09944098817017a0ec485c8d1a829b19cc4b0881912d619f433c81e1217e33140bd824311be06fc0de90a3219605341e750cb859e03f417850c58e1a030c35386d2a14719cc8518398a17f19cc85f47218ce61a7616a827a817b432466c80bd198a073465382438d3a34a211ec23d003e090a34ec673065a0ecc1cc40bda19233640e280bd017219cc0488193036206640d98c8f18ee010c04d86c30d3a1c848648cd9038a02fc05c8673218a0e741d183b705d2346a864c1c50ce6071c0e48cc5194e024485f50c78426091a862c1c52187037c860c5351a9d42fe08b8196a17b0ba4061871f21771f7c36550b981ee0ba438f86990d96030c25384a9213942de0cc819b033a323c63b90b580aa02ba84ecd4320ce351a1fdc67301aa035c1d0439b873630d4311861b06ee0fec16c897514ee169c2ce85ad12e10fee1fd909ca15719cc835c0c901960e826a5c21504a90e6e1cd83fb87f619e430d8d4b069a19aa6a5c3fb1a96199c69447c58c0a1abe35787c487f70fec4ba85a71a9613b41bb8a558c721a2442cd0110ca90fee6a58975216a354433d86230af6186c2d683fb0b36114c83543fb948e216453e8a69080a0fec8558a54a16b16dc6a850b380e20f6421750b1804200d411d50afa14a3312856c6890d671fc435987e38fc619da855c48308e6351a6a5d0a31a9542a631290a7880e1362852c673213f02440cb4d4b9a96329c4b484e51a9e350c0f29013896614d253bc63920251aae1bb86ab213e29ec31c86890fe21acc3e88a77065634a2851c32d1a5129de31c8c350c46186c32b85a70b3a16b453b509fa13e13fc35586790c3642861a6866c8d571aac1cd8a7aa13f14ac6a7439b8ce60e641a78d2887330e6c06d83988d5728941bb86450d121fc4359909d05b21f4461a86230c361aac53b859d0b4e195a84ec673074228be0f28d4e8d570ddc51286450d121fd435587cb0ce628bc1818a6714f230d42aa86190992297a39bc0dd07391ac63588736a103420439c4221843e0884317509b8a0642662de8668a12f028c25150958c721a2a849c7d30e571f9c395509188061362847c64f0d220d2c336508d843600da845c6b30e8d4226322868a8e671fcc399508783fa1cb2842c1e90e5b04cc0de46ad8e5a0ea4356874aa1071fc4840c7f30e5141fe188904f8cee413c39646598c62196283ec4ef08363fa23e6c7cd0c311e363f9878ca0f708142a550798d5a1cd4192477d8fe61df283bc67306c60d941858278a0eb1f5c396427785aa09da839c2d304f141c62f6840b093541be27f868f0cd141b63f887f30f7d1e763ea87d70f3941ae2db89648433086410b905ea0d30d8c82f8093042e0b5413c447d87c211f2833c095095a0f842425065a0b610fc6d950638d1e19c2830c7050fbe1c7a1b3c67306da0d9a82fc67306cd417606480cd0a59416e225843d1b6d4166038842aa0af1ef4372505581a6036401b50538bc218cc2b890518cee1e9c827c7d70fd1086e10c821b0c5d413603884ad0855412e25784849ceb01c4334864d086539c625b80e09c8f39d472384e51ce141260ec852ca08f1a4433850458c9a19ba821c5090ce1410617a903f81b6082a81ec5c90b8a193433686790c5d40ee0358101010940e6035903788c6021281ac103077e0bd2297c2d10bf511f604a84ad08f914ae29780dd0a5540ce33b83a70fca1f9c3a450318be21894817c3750d0940b61b98684a057148423985dd20531454813c6770f1a40963f987e2a0470b5c13d50218bba11cc2e9501f8c62195c2b5901d8fa61e963f387a4851b0a3480dc6770e361f1c3f550198be21a1280bc52108e6146a80ac51f0a2d404e32b868920231f44807c7f30fe14036347834d201714343365009823a0642803c6310c7e1962802c4cf09a200da801c30306f20d5a12ec21d05a60972800c51f1fff132428a4ffd9ffa13c42798b7a9ffb2ddc27a8b929ff73fec58584f5164d3fee27884f3161d3fe65cb8ba909de2e027fbc2e50bca0a3232ac6310ca93fd625f84c317e1) (ReplayFast.packedGroup 6 0x9fa8c8c5370a55463e15282f0a31b0b3412a518b8cae462633b87d30fce1f928c3c40b0b014616220918381860e6e1cd8076a303007402681c3032945f633e867902b6057c1e451618a02136a6a5c0db01ba17e46534c91859a352a3cec79d0a7d27d631c865693431fd43c7c7e70f1d1ce62dc857c876719cc8b089af076627041bf81e9075245f43a443b3a2c21ce44d08cb7076632d24d0d161108e19cc0e981ff03251ce639c81390ce626bc313861b06ee0e244d0834906811f563eb87d48da71b4c06147398e72262a4f5ccb7217e327a39cd1612306054433989af05fa18d439c918306220484187822922c219f433d86251922074c8768c5f09b627ac1df8c9b05760a244b949eb89da19cc4d789f513820dfc8c089ea8e73460c33989af05fa1ca43f9873906b20dfc4e09163069226828b0c673135e19f433c916106ee0dfc1c489c113420d241e45183993a42fc65a51818c861324274868b0f071e0c3d087faa2c319cc4d789eb0c861a2c3fa87e70e7645828bec7e70e7645f28bfc63505fa0c428bec67322c226ba8bdc27f1a0945e61d1867322f645e25abc67316ae45ee1c4837f1609422e1d3908b0e7145e61c08af2a2ef441c8bac5850be945ce321868aa2e30bf4187516d812219cc8b6516f83ba0e828b6c27d04f600c406d90a4a2d704440cb5169a292324285fc1db217d4596048867322c9459e0488673007600f46378c8722cb04440da8194a2c70c0c1c48358a1df03ec877516186b20bf44c547f18fe61fc484a4c7d817a0b7463e915f9a4e457625b85f8a2b70afc1608ceca2b312dc2985157a2a60e828aac67303c20cb41d0514f81f2445a85ac2dd0bf131f68a780bc98f7085411d4c638192033c85a4c6198c631ec62e819b18c131ee0d1819d18f5318e63e8ca9033e318a8a5c169229544be31a912ea29f0b74339914f05ba454e06e85f8a2a312942fc514f87420d241ce512f85fa44ba8a6c1690c4a452e0af84daa29304ec086810718f51c3e3ef870ea28f34248338d068e3f024c16a867304f609fc140820d0e3d451606190f7a1ee431a8a1c7cf0e11450609d8c98a27f03bc0748c36a27b1bf489dc7cf0d7144e6629906718a1449e0339126a26b03cc89a8cc8a1ff06640f846a18d4243fa89bccfb20ce33e20a0c065018643e40a0513581de058c62151338a6a33f2898c0f7018544be187908106b144b63f98738a25703741d0512981e603bc61f5127807a01d2133c6730c4e186c0eb826706860e82892c7e10d85409630c8677204a1f22891c6310d664252890d00f0f45447e02b80aea1ef43dc384511d80ce441a88dc1c7033a030c04e91198d961f7c3605117811e01340575115829606f2354c67d009a013c0e046a78ece030c35486d48d331c1438686990d4e1ad43b290f2a2271b3c06150f3a1e601e2888c0c3083e1b3c887c7cf0ec1443614d827aa217019c0348cf8a213083413f510784260922882c03104fd440e0338673048e431c1068d0105aa09fa666d0ed199942fe04890bea203419c69f50ff8dc604ea87ec075000604ea352c6a5018543ee3e786e2a1f31b8c87bc7cf0d9d1a9635286d08e4f1a9c39350f5839a3292879c007083d43c6044808b196143be04781b72169439e3ef86e0a19303d466650bb80ca00fc07690ab80ea28be061839ba1761ad2132c2d900de0cac12a40bd8cfa19ec33980bd2156023c13282eb05b20e6c159821d04fd1c8633983b106560e621fdc46308ca1362175c26519d633fc1078067017a0a0433e867b0ce60bac05c80bf038a432466c90d91a360acc16a83a1073a0c5c1d1906085d709946758cff041e019c855808f05d602f433987211a360b3c14b8d0f01160b148738a2f07420e7418b83b1048e1c243e783fb0d9e038425280c2a1cf1c8468d90d9218703d466c46a58d4a1b9409d472184ca33ac67f820f2156023c05e82810cfa19ec33982e105660b5413f803121a2331404487210e3e03cc66c82671a511c8633982d52156023c13f802705d6129451780e08e3f0b040338673018642f436783a30d420e643848317048d099651782648d3b1c843824265a156430c66c90ed198a1a7418b90e718b6018c05e82a51a360a6c68782bf0e3e1a643708705218e33fc19d8ca704ca43ae0e6813a8e3f1a7485580bd054a346c8738c5b01de018c8618cd90536343c15f82810ce6189c30d86b50e3e01d487582e9007a0e8c647839d02ba0b641a150ed836642da34ed0c319b219cc34e8398a1d7018c0a490e980ea00f464750e7a18633640b18d28a1c716ec12050c3a186438a830c2e920c2091a872c7df0e09438e0f490ab017a0a9433e86790ce60e841ce8349079d0e6e1678673145e0e6c1ce50ab817a42ac167867321c628bc1ce50e3817a0e6c855c67d0cf619cc15b82bb01260b5486f42eb817a19f433d8673018a0324065839d05d642ac15b90e18576437e10b827ea15702f433980c901960e741758d1b074642ac06680c5050219f433c80a501f603e42408cd9079e316c6a390c90656018c0468cff058242e286ec4af0a691d763ef875ca1b71f8436650d983ae19cc16783b7073902f605e8d28a1af1a6486ac6f903e5434e38287df0df143360f880c321761be285bc673215f02440c9504ba16e06740478c7687f7189c30d806d00de)) (q (ReplayFast.packedGroup 6 0x1c4421d83d3083e161412b825b041a0c5c13491e10719480600f8256a3ff47cc66251fd858e343a8dcc31704a91d0689d8776863f0c7c06e80db237111de1638355002600540c4847704d90c7e06e80db0bf21d0466c81d91a9d0c6618f8319204944268338d448e83037406d85f9017a1d041d28d348e83079c06e80db0bf202f433c867d03d20f2c8fe91c9220247cc33d86731a6a331468791e3056608540f391c923e6476c66281c501b6035403182551a520c5c197838d194e44243a051fd81ba036c2fc8d3505ca19cc4d280dd01b617e48fdd1f303ce47248ed51eb9a8612ac6a351e58d96030a8f1c3a506aa28aa880d1f5058634120f3c0dd01b617e40f34d4b99fe0b2469a41e783ce353a385d1011a89099e862824883cf078c6a581e723d6099c6958d4f0e1646ae8f9872381ba036c391426784ce469a3e5c7e70f9618628d3c0dd01b6478a133c1e70272037406d8267235543f61bf898e8e170c7416481c500c607648e086e50f7a1c2c87e518f84260d548bdc28104d144263e786e3238132061c08ae895fb0e048f246e18ce62bf41c48b4e83cf079c06e80db0d8f17e405e437b8502318a125c06323f5079e12580ed23e60714031837b03ce47e43638cb71a2204348e091a70dc206640ce87df240231bc35a8077223e00fc67146c783ce0dec36347238bf23312363c1c501da44220f3c37b03d204e48f981e7049603b40e280db00c632b467a810d23821b1c8d386e318ce06640cd87cf19021d04631872319da0b1c86fc35507190dee125837b23d534ae06e8cdb81b617e2391c28100c6475414d8cef19b60b0c01f82e900ea44ec39146c7a3e632b4044824b01da071406d80cf0ce606740f886b90dfe0d543de8ced0d8e09ec140803b01351ae6086808922b6060a1bdc1e923e603b40e280dd01b60354031867d0cf20c7465b917b011204341bd8199037e47f40f883cb0dfa1bfc8ea87cf0f7a341434f86b90dc61b44162813d018634ac03b8017086a10641e8842b1a5934ae06480db007e463c671437ba3e60c7465b808922f603b409c81c50192033c031920123fe00e401d803f008231bc6718d2b015e02c488f8281092e437c69782c1094e42f2125c0ed027247cc0e280c9019e018c33983a304960c5c1cc837b063a32dc04491fd240245ec8ff8039007600fc0208c6f19c634ac058911f092e437c69782c1094e01f6517807ca3ff47cc65b810d011207a409c81e701da037406a80cf00c619e403b86b50fbe1a5c00b83d1090a14ac697854b07aa0f5c6958d2d08a610aa8bdc0db019e19cc106821322f547f6339831707320c7407681c5033247fc0f986fd0f9e1ae48fe9201886a037406a8441089234b48ce8d2aa3ff07a48f98673062e0e6409c919103cd47f607691d380c601f28adc6ed0fc21bec8c881f286f70e8c339824b062e0e641c08cf484970e8c07691f3038a018c1bd824b195a02248e086e10dca1f7c3de86b50da2474c061915b19b647ee01f8074a2b703b406480cf00c601d401c803b18ce447c0578cef0536456a8e9ccfd03ca33d41d291d319dd092e8f981c50192036c8fc824b05ea32ca125c1c523f2092c076806323821b843ef86b5236e31ac01d8074a3f303b4160881299ef16142fe4ce19a1e09f4675437b86f619f40f491f3037e092e03181c519ee470437087df0d6a1b943de870b01da071406e80db00c6204c03a82c1058a001401f8ce1049647542c285fd1a1d33de07691f3038a036c40982c1058a32cc8ea8cb086f719f40f491f3037e06640768139038a03740678063195a022408691c10dc21b9437187df0f7a1f3c35a86d10dde060c0c2837b19f6419c240849719f233dc8fbc441008201da1bdc089038a189c30d8cfd03ca0d1c67a917906f611d406151f5858e0afc68851f383be47c606e80db0bf2353a8f7c0dd01b612ac69f8d4f23db16642fe51eb81ba036c2fc8cfea3d30e8c17a51098592204a87ec0db019e19cc86382472212332a409c0630dce1e6438682470022001440946e780c61af437390fca3cf077c69951e58ce60dfc57551e38bf234d28f0c3a323bf0a0417650df9a220c7464d50db802e030c86d869a8e2b1e6438a4ce18ce63384680809321bd476e8ed8cc484fb085c13e51dd859617e28edc3551a1d1d5e3e78756a3b3085c15b47678e8a1d9a8ebc3b105e947560478673052e09ea8e9c4a519fe474616885f8a233446406151cf80ae0a6c8e6c2170475472e36680c2a29319cc8a4813b012204140ca51c98126464a13ec67301260a5413e4265842a09928e3c05b18f547161aa8182990b018c07291c498ff00ec01e8c7f18ba447c64251c5813601dc8e1d13b0d894706086813aa37f0d5413451bd8a3e132428b5199820646628ddc06f1921466685f86270c3643648cc8346a37317e468d51b781b646928dac08b04d127d631889f4a3670b3c1594193812219f433982cd05da032407e81932363429408881c2a35f024433e8673003a016c02b8195032e074c0e151ad86fe0e9a8c9c673232546ae2fc8cd8a3531fd439dc7e70e75469e03180ed039207c409d90fb0df9469606482f4a34719e48cd51a182060bd28cfc77b0e8a1b228cec3d90855466e2a5852aa3330b3417a511f811e03f4152911ea32f08242a551958faa1d2a8c9c21d05a6) (q (ReplayFast.packedGroup 6 0x1f8438886cb0fbe1dcc1aa8179016a469c239826d0a6a084c25b8cfea34f11048c884c4a21b05e488680b521b9464e06f8534a21b05e48a280b5221a404c8f5510d9a1e024c8c983771a96073c04480b500c6030c36587df0d6a33ac8098d4299d7110404980b500c619cc03c803b007e14d463b8ceb01be44328bdc6cb0fbe1ad41258ce090270c7440951798952129c69e515b85860b24677515580c619cc67c8d0701260b5c13f820d0491451605a9109896e14d285dc10d063a050281ac2cb23a905e60bc8d4e9a7303f42514c7198e2121269ac0bd1a6933960318d4323ee34ea669c03b013d319606682f482f305e404a90670962121469f83db1a72010421d808900c603c425485f9057a0b7469981cf230505e66a2808900c603c4253817901be0af416d82dd05ae33f46998d0b0426073c663417982f217e20bec4a700c60f5c0be471f80c605f6220841e82f3351406984b51a7e0f5c2208cd31a6605e4685817d18ca43d234bd0c719ba1a620bec673016a0e842208d4507ae129c0318ce5062e351425380f10112018c3b087630f9e1ef436786e501860b1467e833b238232920bcc0b50ce60e8418b80f10112018c8c9827f19fa083410b8ce9007e01e435a87df0d2e005c0be81790e3d334e25a8d3f08820f5c06984a701e2022403181cf19a6342c1638ce781861b3c3e7876119cb107c66ec5850bed334e0318673232609fc67e82170592079c6744c6b81de03946354cc7a2ea099a64ac28523c531fe001807698e300a40704c65a2aa349a38fc089094e1c7c68582c522891c7e2538471011205dc33e867b0e3e34648ea90d918ea127c0df848d11d130d625885f88d7319cc34fc09305ae09fc01a84b109090e6e2c282668633018c3398d090126464c16b80f106310dee16b85f8863309fc2208cfb042e0b2467381e7818600fc1cd40b581e2079c8f980dd01b602d418c8cbb23da47fa18cc0b523e6079c8e490f1038a037406d806306321a7c0ea81d703b231c41bd80c30d9a1f843768c3523da343c65386b91a6930d66508d071a5a1ae6086835503111a7e0e28c7f03ca078c695869f0d72319234fcd2b016a1a7c64a8d2b01b603740f380b518fe0794638831923e6472487881c50192018c06186cd0fc21bb43888c34992b34ac6324c7f83ce31fc69580db01ba02d405e8c7098ff34ac0f380b506f60c648f991c921e2071403180c3017a1b343f087110dda43c40e28c7f030e343c1aa8d3498ff07140648d0f186b336469a904b06aa0a040c4801104d11b5636a80c286330c640ec91f0863302d40f381c501ba036c8f881e503c60c6463f8c3523da1ae669a8355194e1ae466c4c3583c6079405a91f303ce472487881c519a6456c61a4c7fa392341c8f68d0e98e331c41638d2d23da34d2638d1c91a0a341c8f691fc986b32846838d2d021a471218cc3191a5602d434fc4a721390e363e7869e863347c40f181e503ce47241c68319063f47f469a4319a3e207940f1838d23e6079c8e490f1038a018c06186cb0d9a1b3c3ef87e10f9e1be438886e318ca33640bc852302f606640f181e5016a0c7c8f981e7239243c40e2806303360674638920d23821324295853703ea0c5c61a8d35213a45e42e685cb063131c663c8c5f223e45ea632c1e72392343a1c6c199016a0c7c8f981e7239243c40e280dd01b647b46698ca11a0e34b40ce82c718e6447c85d8ce486f734fc8f79108816b34ac05e91a7095234ac18f91f303ce472487881c501b60354031837723fa030c36687e10dda1c448d5837b03aa319405a91fb0306343c0088109021a09a463c8281071a43bc64a828718bd319687891db0312043465340b5833247cc0f391c921e212a40e280631a5647f406191ab0d9a1f84388831f02f6343c6328c71198e31dc05a828118fd02d606e80c9019e19ec05780b500420164242849a998f447c63b4c71833e323a632c0d501b603240e281e723e64724878831f095234ac8fe8063018646ac1bd81d503b2343c8f086cd0fc21c441bb80dd019e19ec1c68c652412482c63f828118c631c4903849e98ff47cc0f391c921e209a41088cea98cb00ec907438d8c4e186c648903506810dee0f391c91a56343c1bd91f303ce472487884a9038a018c69591fd01861b343f087110dda0c7c06480db06aa060c008826905020bc21bdc37b23e6079c8e490f1095207140318d2b23fa030c36687e10e221bb41c683550312004c008826905021104902438d833247cc0f391c921e212a40e280631a5647f406186cb0fbe1ad418f8ccb08820674634911f19ba00fc03b437b833247cc0f391c921e212a40e280631a5647f406186d10f7a1d0c36687e10e220c7c170817b071a331c9078005007e31fc66e8c6506f609a2907d1f303ce472487884a9038a018c69591fd230945ee64c8c5f192a318c108917aa41b018c09e4cc7833a332c6638211050e09a2905c0c9019e02c463a520983ce472469591fd09520c7c8f990f1038a032406d80d500ba015463491e118e1481e1ed8484871b079c8e491fd038a032406d80d5042a095418b91e9071948168f981e7239243c425481c500c634ac8fe80c30da21ef43a186cf0f9e1d8418f80c901b6035420f85852407096c176831707460e328f0c06301861b443de87430d9e1f3c3b086cd0fc2) (ReplayFast.packedGroup 6 0x1b1c044818919ea0dec16082eb1a090626044806303ce0c6416180c30d9a1f843b486ed0d961f7c35a86c702f217d463f835518da06240098011097e0e6c23c913698ff079c36385f50b0a17e416b808900c6030c36787cf0e12455463f858f089e3432363c08900c6037c25b84b521b233e469682c901861b3c3e7870919ba33e4031910722a90c660c380891a22344c0e784b506f6478c6808cef22b60bae109839b0be9079e17580bd03ce02d439082eb06324724363431985d602240318d4b06321a5c061431988821b2c3ef86b523a50bae0f390b503ce162405a87210882061c044806305d647d403e42eb830e0bac18c915b058233d218cc1e70882022403180c318fe1ae416b8cf7063131fe0448ced22ea34da175c1871a22340435c82d7231d079e175869703ce472417580bd0d8f0c7c3634c6d82f202240318c7e85d7079c06f80b50ce612dc17590d9240243d2175c4b703ce037c05a867305d60e841958d2685d712c406f81870112018c69c84b103ce472406f81870112018c6828d01058631b20f3c1e705d61a5e0e78d3485d7079c175869704be1b1e220808900c6030c36687e10dda1b2c3ef86b502f205dc03c80031a6a476c0c442eb85d6352a34bc67b0cfa061c06f80d30ce6079c687827b04fe085c15d8035082a022403180c30d961f7c35a869719d612e234bc4150906125c67241e781be11040c380b500c619cc25b81e7017e436467e8d19073a0e841d183170d8e1a5c68546c781be034c339827f04f60834140906083cf12dc06f8187011202d4031867303ce0e8418b8cfd1a320b0406190f701be034c3398441016a0e741d186c704f60a0403180c30d9e1f3c38490bd016a037c33983a1062e034c8818cee8d8f340467682c10d8d079e25880df01a611040c3808900c619cc8bd8c9f04fe085c8c78cf51a22338c16081e6a31f061c044806322b631b28bdc4b101be061c04480631a7347d4636cc6d0185327e06f8187011234046828ced05861b1e66e8d36830f02d43638187094a12a4253909d23c634e469e47218a6a43620c3c1870e4231ce05a90c08e4347543634187830e02f40c386c70e4212dc6934187993e061c0e790d9096634b20c3cc731a6a1b1c8e48c73063e022403180c3030e327e36380b522f6073c0e6918f193d45ee6398d350d8e4724639831f0112018c06186d10f7a1d0c36787cf0ec21b343f087110dda0334166806f02f245ec1aa81890026004438f82690b0a0a04901518f9a3a01bc197918d0062051a639c4b7096a43646398d3ea1b3073c6994c73896212dc36391c90112018c63980c31a66347e1638d0a98e71b1c1668c6d99ba0c6636787cf0ec21b343f086ed02fa1c7c18c8d2e8d8f02d436384a5095214d438546c798da31cc16786c698db31b405e8c7298db31cc86c84b7231e12d433982cf016a0e741d88c6d1a3d463e0e38cd698db31cc33982cf016a0e741d88c6d19e5340e16290c698db31cc2588673059e02d41ce83b10112463c1628cdd1a420f5c0be8673059e02d41ce83b102f202243af87e10ed211e42468d03206a31b28c7c0b5059e19cc1d0831700c6030c36787cf0ec21c248c7871f002a093a8c7c2cf19b931ce8c78c73016a47dc29a518fa31e129425484a723a242728c7cc73016a463c29a520781260b2c0704481812a12028c7cc73096e352c8c784412355463e25b8089039e018c06186cd0fc21bb436587df0d6a05e48c78089039e018c8bd80c28e17129c3854c7398e648228c7c35518ff31fc0c44d3780c6030c36587df0d6a01e4002826698e7481c6398d2d096a34d2245c48b204931ce252920702f2022403181cf18e6352c06181878d9a1f8438886ed039e022484e917b08ee1b343f087690dda073c25280cd01a605e4044909d22f611e41aa8487091212340c38d3b18ee066402c80b098e7073c25280df01a6022433984b1096a34f467c82c901861b2c36687df0fc21b0437687110ed234dc23c800708ee341c81a827b18e60a0404f4d37859203340698089090e12242468d3718e640d402c8d07231e02ca903d207241347446a752079a66481c6a7520580c64812903c1cf09520224031920701860b2467e52078962037c25486cd0d9e1f843e786ed0ec20c6466e871e8633073c0bc808900260f5c0c48355063109ae06190f9027905e60bc80b504d614d2902c077000e1072900c33b074147fe07e91f2a3f70254242426b84d605e48fbc4b71a69469e01d848d013a1b0c3f08775234d09ae078826aa3e701bc16680e0a3e3343c81a8c7684d705e405a90dd04d547b622484c49a73025424283db0052120433d82cd1a720382135c179016a09ac2528534a3c70b6c8f6426b84d605e405a91e1a35614d28eac2cd0bf10e6e031839aa177073c04490baa35712cc25b8d4284db033406f82f084d705e4136826b2327351c886c4b70b130b6c2fc426b82f202d48c9826a84db44341638089039e018c06186cf0f9e1c2436687e10e220d548d58cfb042609b413491070bbe15542e785890f671ecc3f391c58fea1a1a135c06f221a0b1c04481cf00c6030c36787cf0ec21b343f087110d961f7c3b9835502f202d4339817d234e16142438473091a4804441826b0a6a0a0406684b7016631da8e0c4b723a146ae88682c70112073c03180c30d9a)))) (q (q (ReplayFast.packedGroup 6 0x1da4647443b89621622215d0dd0d4d01e6350839b22b601e404a80b50ce610ac0cb8033193e1212215d15b0e1601e68338039016a018c25886b923f600cc1ed90a5197232cc65d8cad1962010421d80ef00f21ad43ef870522ed0e6e1cd870b217e338c1cd86c723921c2c3398091016a065c0888105006600c43508c6b217e47f438680630f3234f46518c8b1a1200f4045842b0186129429a8d44885701bc03186cb0d9e1f7c3e786b50dc601dc09d8435062e10aa3ccc39b0d8e47243858673012202d40cb81110d4231ac8fe8063011a1e6406184a5218110ae12a80df08551e6636587df0d6a018c874470d87361a8436391c90e1642fc6358d1b19c61c2c3398091016a065c08891fd082a47ac0318d4f0e1a34246458769811600f48c2470da3fa018c04680c30d961f7c37c80b5216e06648d387690dcf0e940f846c787361c2c3638c9f18f11b1e350839b1a961c2c3398091016a065c0828031217e31ac36385350736353a363c67301be09fc636439b873616241cd8c79073602d429a8cfd0d420e6c3638c73012242fc05a8c6b0ce6065c01285f905ae00cc8ad8c830e1a1b9c219470d90263282373c0630b0a441c3868ca50f320c743734c8390263262639c0b50a6a00e466046c7873616241cd86c7217e31e43508c6b22b617e416b8c7319f6204c6514c79807202d429a86a698d702d407680ef199a31aa639c3d7095602348ad80b500c6030c36586cd0d9e1f7c3f087cf0d6a1a6c3848c73226619cc04880b5032e044408290bf00c6084c00b803d18f20c748634c738ce6024405a81970222320c8938cec8d8f0e6c01c8cbd0b121a8401c8cb3016a14d401c8cad0bf20b5c65882130956023416180ef00c61a9c663439b8d4200e405a80630ce6034c06c80df094a12dc25a80f10d4e1b1c85f819700620414088827f0dc20e6c69e8ca11912023406186cb0d9e1f7c3e786b50dc6449c09d91b919f10e6e350867301be034c05a86c7032e00c413f86e1022200e425b86a701b20e6c12b858519d51b868fa91011a010e6e33980df01a602d435086c7032e00c413f8111020a42fc01c84b70d4e03c4252806322b61b8404580c30d961f7c35a839b19f6449c645439b894a1a848ad8039096e1a9c07880df07351b1e01c84b70d4e03c425a84a501be32cc65e8cbb05860e6a350c6c71a6a1b1c63984a501be036406986c7007202d4031867301e233948d586a719ee47248fe870b217e065c01881050222095c683847120ce451c650808b0186463436783170d41341e8e491fd00721a9c07884a500c612e42c98d0f0116030c36587df0d6a03c40318c8f1aa200f4227807699ef00e467291ab0d4e1b1c6a580f1094a037c06980b500c619cc38590bf032e00c4082827f18da11c4833914719f23284045831d0d4931b6252806318da1b8257ecafd19fd1b8625280df01a6018c3708ced1932023418e80c321f24502672c0df01b2034c36380b50ce61c2c85f81970062044413f91fd193e095c2c28ce5095e338c675c44101e2129406f80d300c60c643708c8b011600f48c14ce58d8e1c2c64f80d90ce6034c05a81970062037c12b858504fe47f422080f1094a00e403186a71a1e022c06186cb0d9e1f7c3e786b50ec243ca64fc67301be034c05a8197006209fc08290bf193e338e0e88ca6993f47f407884a500c6343c636c08b01861b3c3e786e319fe018c6538afd863a04ea3b4ccd921da31da385c03919891b1e01c80b50cfa19cc168876905a217e43858039096e1a9c25a84a501b2034c07882d1016a018c33986c71976022c16390bf032e030c65081050d9e1f3c371813b15fa0c7467c470b896e12c46a2870b239200e425b86a7094a036406980f105a202d43398c6d032e00c412b85851a3e0c62636c70b239200e425b86a7094a03c41688cb1058e0e6a385c4b70962351401c84b70d4e129406982d1016a19cc6368197006209fc38582c718ff0b24676470b81e21c2a636c039096e1a9c25280f105a232b4164839a8ed332dc04890b7032e00940888769096e34ca3b4c76901c12bf601c80b500c619cc65d90bf032e3284018810502760c5c8c6476981fa040c0e147218eba1ad2385c2d107351b1e01c80b50ce632ec3638d068dc300e405a8673197a3424363d105032d1a9e0e88ca5217e33021cdccdd0633018c04686a702f900e6078803885d7142c2a241e78a6a34ca0c4cafd0dc1061e252837a82f3419c2d24039807212a4253870b228a427201cc189017a062417586c7016a1c840c48d350632024c0c48d4b0112018c06186cb0fbe1ad40f381871a8601c4363909d19fe00e403c84350892467469d40398112018c06186cd0fc21da437681790072001c0018005007611e40c2839b18ee121c0cc8281016d0c660c48d4b06311b1e0c486c705d7472418f8d35039e022403180c30d9a1f843b487110dda1b2c3ef86b523920baa363c18903ce350c25990d90312061c6a58d350312037c0698673063209fc13d820d050233fc1cdc08900c6030c36787cf0e1205e485e8247062e2bf218cc08900c6030c36687e10ed21c4437686cb0fbe1ad4175c18903ce05e40bb909d1a1e476c23b8c6d097e11e20c3c1871a3606260f3818905d642d20c4c1e703121624175c4b7096a34fa0c4c1e7016a1b1c39081e70632) (ReplayFast.packedGroup 6 0x33fc1d281cf011214d403380930ce6037c13d828121710b7e0c38d4e84fb024c33e867b0ce6438413d42698282061c8ad81cf01120b7c68d827d0e1a01ac363808f01f20384259910b1a1e0d5444186cd0fc21c44134821319fd09a607c804d011e19ec13482810166126c81c86031aa11b1e0a081870cf219f41e58d1b0cf619cc15b8d0f145a05040c38d1b1a1e084c033915b039e022436387e10d9a1c8a363c35501121c44134828518ed09f60a086790cfa0f2c353876922b61b1c67e4187830e09f416b9152830f19ec33e814104fa024c16b867304f609fc10b82bb030e03ec01380e1096e1da40b18d26830f09f433982d7012609ec140814122b6073c0448af319f6345466a8067074a03cc0c390bc95e7050413e82d722a619ec33e809305ae19cc13d827f042e0aec10680270502456c0e780890072061c62f84b701c203e45798c4698bf456c0e780891a322bcc07c80e1096a442c67e8089039e456c39186cf0f9e1c2466e824895e700e46218c3f2252019c1d290bc84fb34ac13e4a2d99923254633427d84fa44246a2479982aa0d1a353c67d0cf619cc15b8d0b1a32335c64a8c7484fb09f48848cfc84fb050413e86a722121e62441c4a722611e66033915b039e1e6468583550426129c07f80891a3203dc06186cd0fc21bb438882690502445c8778199191a04240c147998cfa19ec15b849f1a160d5463a8673091a28b41428d188d4f050413e915b0d4e4424363c0f900ce073c0448d0b06aa084c39186cd0fc21bb438882690502445c3638199030604346524723894e030c07b90c88d8f03e433e9115222d1a9e33e867b093e06fc8848d0b06aa220a13ed1090ed1050613e87230282317c69a442b82c634720a0cc5f1a8e19cc13e80db019e1a9c13f80350c36317c0a080dd01aa188c312870d08561674216845b08ae1362353c27d0d8e189c30d86a7068e317c0a0870d03b2032406a8799009a0e3457983550c46186c2ce867b0ce633fc6538d51063a2bc434b849b0b5e115c5724c6987920bd262fcd2b04f931060b4919a95e7076406480d5007219e4622804d124314ac04289118a16152a3ccc67d0cf619cc24f81bf12220d5434b8921063a33243cc8c66924319cc649879918bd24466658ced18d23264246819d063a245a441c67318ea335c3ccc19d091a248a34bc67315e62bac2398ae6828309f406e91d11a6a09f406e91d11a8e09f406e91d11a96186c0e286270d4e0d1c36381d90d2e40d430d86230b4a47ac04480390cf619cc62d8cff194e350c66c91db063a043407a8af315d62bc40a084730b0e106c5738d5115ca118c24d4697a3d6442c33d849f0ce633fc6538c770d2e0c74246835515cd1b1e13e80dd24111a9e13e80dd23a2078c6a74697811247c46708cd9091a03ac022911a84fb1a9c66286a71a6a1a9c3cc827c88570404013801f071b1174042427d839e0224353842b04fa351c04982cb0ce609ec140827f2216083412f8089194e47c46708d43021a0e3213ec61b0d4e47ac88586730856024c165827f0062009c13d8281206a09f431386c70d2d1a9e21591dd096e330421591dd096a12dc69980890d4e10ac04982cb0ce609ec140827f206a09f488591c122f21a5c4418d452382442c04490350ce6024c165827f041a09ec140827d194a043469f8ce918ea0e361eb8045091a03ac04f8017071a1b1234bc0390d2e314a441c031004e189c30d86c782aa0cfc0a346978072310c6208c370592011424680eb2232027a215c42b0d4e1a5c66246a78d8e32dc8e086a68d8f470486c442b8d8e10ac3ccc4150f3121fe18e8cfe90e30c7467e4799a3c2353a215c6c71a6a1b1c6a387990d8e3314313861b08560d1c6a788710a6921ee4888381124121c61aa867310e221ec575487186aa1c34438887b99fe0c746534871819a036430d86230b4a19ec3398af315e211cc67f8d4315ce161c24f849b1aa2013481b47999a1e1b1e36391c119811b1e21586c70f3201c425a901305a2189c30d83470cf61da408080e1011e127c699867306aa21c443f888310f63294239831d19f51e66313861b068e1a8487891c10ed234cc8e091d106aa1e643398ca519fa34fc18e8ae909ca05946a44799a21612946528cfd19ae043418e80f50d491da601c8c568d8f4704685442b88563314860842b0e1a053c21590f10d8e1c346a790130d4234d41aa910b094a033467f8cd9042603d406186cd0fc21bb438882690502412c0c181090296323a386c03918b510ae8e884b7085600e40a78c56885710ac8e8470b81ea335a382c0f519a11b7601c80f5187d1b1e68791091a151a8635082c7058a33d2350cc7f1a0910ae21580cd090b0b4417a442b8cf212dc33e83c90072055462b403998fa00e20f3c0e1096e346205ac7bd0db901e60ff83ce807300e405a867300f232dc04881970066079c6978485096234d20f3c07903ce33d41cdcd35221a34ca0f3c08d007201e44f58cb70ce6024405a81970222321c85b81990d4231ac8b391270d6e1f8436181e7039233448768c6f091a02720f3c6a100f2344401c8cb70ce6024405a81970222321c63591270d6a1f7c36582c1011a018c06184a503cd01e63508039016a0e6c03c91c90dc210ec2158471213a025405a86730e16065c63580330222121425280631a1e)) (q (ReplayFast.packedGroup 6 0x79e0a090b70332061c8e486e101860c7c0e88065011a079c07983a52199079e0a0867d216e070c07c8091030e346c03782db03cd0c7e046818723921b840a090bf0b960c7c255842a8b9701a4215cca1145a329a061d0bf0072311c8948c3b187e07441d2842b007242fc61d8065011a42dc0cc81f10dfe1ef436880c3094a14d462b442b83be315a0e2c039038a4534625439b81e60234441853d21ae1b2a0e2c0390c4a07148a58c52838b05040c390bf0c4e186c1a386790cfa0f2c0c48177076611d40e2815f217e0e6c8ad808d063e074423b86cf0f9e1b8c2e581df0b9a06642158107191917360e890bf073621c48a445cba17e0e6c0488673216e065c0cc8105085511de04687228857074436586cf0fbe1f3c37c86e302760c746778cc9226a1b9a18fd0bf1926326c0e580f3074a030c36587df0df207c40cc8ca503be42da0e2c18902ee0ecc23a808d22b642fc1cd8091007219cc6218c47225230ec61f831d03a20e9406186cb0d9e1f7c3e786f90dc6064c61c811121fe06520c9c1070275061e0c3806f028242fc04886270c3619cc0c981d3032e00c48c68341077e46620c9c1870282064c68e8039189601bc08082cd085646340188d35214a03742c44193830e0b348e4806f028242fc33e86270c3619e433d81c507920d040c98c9106370ae407e82f4838b05040c3806f0636463401890a503be03240e280dd0ce602440ca8d4503320b348e490bf23aa0c7c653806505ea0e8c66c84a7011a03d4866431b830e0b3418d810108550c6e0c381410072314c18d8c5a88570d2417a431b807230fc0e5808d059a472403780910ce628b423b870b0b0a17f412b80dd0062065a0c3c141030e42fc313861b068e00e421581d3216e040c8768177076642fc18d81ff0916172c33d849f10fe351a2e5c6730122065c0128177076619ec16880e1093e12dc6a284e38dda0622245c6a719390c8601c8c4886370efc0b18189007219ec6218c5318760c74239849f0d2d061e0a081871a5e00e462580910cfa19cc18d9035059609fc01881950386057c68e431b8072312c491806b0202021421a808d19a205dc4f581c919ea42fc1cd83b30d4234142e585cd0e0a129c06186cb0d9e1f7c3e787730dc6347425381c90072312c619815f02d2321c69881070a7a04ec09e84c506360c84271848a887f1c240c441878282061c08080910cfa19cc21f9035059609fc0188195038645f417a443f8282061c21f8d4b0cfa19e449083c90e22061c08087609247013c4914711820242fc33e867b05ee0ae48b287108ec3024433982f50ec2036c8b54923812219f4339918090ff0624653847310fe1a5a490c18702be42fc388cd47194e074464790c3020e1c423b0c67d05ea0bdc06d82a5038642da388c39b011a329c25380c30d9e1f3c3718afc8e1311cc64e86a70d2d10fe1688141030e040433e8679087e31a2376c4730d2d1a9e18e8cf28d2f1a5c57c443fa29a061a1cdc06500ce325a0c3d0bf012200e46218c53187e30ec16481cb063a316c0468067007219cc16886dd094e030c36787cf0e12061c127820d042609fc622418785a233720a0c141073632f46628a2d197612ac1eb843f030e47248788cb71952072c5168cbb00d232c41638cb301e6030c36787cf0dc61d8436587df0df20e9433c867d07960b6c01c8c3d00de189c30d86ed042a1a9c12a8257068216140fa8157083e108c2778cbe8ddb32cc8e48cb10cfa19ec65582b30506258a353ca2d197601a416d8039187a01bc10a825502be055418b9168887f0e6c65e8141239233145168cbb07ae12ac16d8cb719620b1c01c8c3d21e211dc661843f0d4e32a40b18cb48d4f01a40e580f519cd10ae2158c4a87370e6c0a086a702c634a416d915e8d53116c2cd46a796ae050223bc2cd0b2217da1cdc4770736050223bc14108ee464c6a2423f842a08fa23bc14116ae472423b8d0f06aa1a9c6a786a90d8f032406685348d5319e46a7806f12411a9e33d8673009e0134354805318c21284492892708e6248a23bc141145a0b6c36386790cfa0f2c5ab81cf23921b848788589019a12dc3538d0b15e6346402687230d9a1b3c3f087cf0dda1c443b084770bee28b4579806f0b0a1644620843501093106253841f0c0635025abc769221a1c32363cb570d8e05043868101059a19f433c82f518820f225abc6c702820b348ae470b8072311436e8c5118b20b1c253806907ae10fc88846c79a66353c0a082cd0ed2040417a91c91a3e2d5c5168af30e161b1a5abc2cd22a12bce0348d3e945b12d48f146c7a1b2472487880c30d9a1f84388867d0cf20f2408082cd239243c403782f105020d248c6820d237e342a0c3ccb50072058c61e414182821b1c0c38cc48e87024c81146c7998205060a08d35030e34ca134c06b00a202120c3c4b719b614d20a0c18704d2050234bc37f0d2d09a61348d288a27144c288902485bf12cc2d242698072433a0a0c1871a8e09a406d80cf0cf219f40a083cb030e19cc16f81e30d8e09ec66c82810c4e186c1a3818922b6073c0448d1b074a03cc5ab847519fe019c85e46c78c4e186c1a386790cfa0f2c8ad8d1b19b206240e78089074a03cc5ab8475194e019406186d10f7a1d0c0e78cff1a1e0c7486f4269830e351c0a0818704d2346c16f8cd922b6) (q (ReplayFast.packedGroup 6 0x123c023809e99470b0c6d44ca1883e1c8403b4c9f809a02c264ec1db022e063a64dc5f10941326606680cb0bf1325e2858546992b026c37d81f299270404648c0532071323e0e8831d0275323607580470922027a645c05108ca02122cbc4a91fc116560198113022a0c7c2ca85970c5d0f961f283e30c5d322634e8248990f0c5c1cf4c85841e092c34e8246990701b40f080e0877b0ef43424c7f80761124248807718f3470c04e4c6b873a0e7c1b78c6a98ef147c35142ed85a20bb263ac2d105e131ce2a7856e98df0edc16791a098db0e7c635c30520bd31a616782f498af079462b4c678a7a1312630c3d30839317e08781468df7449437d4c5b896e2bf262cc4b3063d315e16e8e7098ab12cc2184c5387b231462599058830b05040c24c4d85fa0d5a625c491013901d601d80749893067c0934c47861e1cac3a483a6988b14f40f94c43819603241ce42ad855e0ab43424c41a25a1f8a61fc6670b0a171a61ec3d920b130ee18b8350987300d42094c37a1ce1b5a619c75121a92d5e10c823a95fb0b742fd4af383ca14b24f5c3d9063d249e013823a924b06640934923879a00f421f49218c321ca2441c3d3083d21fe3a78676856b12d407042b1856a1a0c15848718bc21c123f9c77309891fbe828856e8fdb07c43f5c7df0df91fa604d83450d891f9e89d91d28fcb15dc11e47e18d8a1f7e36d81268faf19dc3e7c74f07510f7e1ef83dd0c5d1f3616e839e868b44ec03a433d867a18841a2426780ce099a18cc4ab06311a6603486988f9303c48f647c7859242ea3dec08719091ede2d390648f6319cc83447af820641023d6cffd1ff1064e0e48192871b01c41c647a9839247e238fc4a90e3d1e9e0438cd28f43113482d407580c601d203dc06300f501de03180768adb18cc2b6456f8c6615ba123c067048d027e043809e830b02240c2441f80d2107a04dc08701351076034841c884701a4211442180d21082127c067049d09260338248849b019c126413d80ca04f209fc065027d04ee032813a88f3023423c409d810e0272189c63506250c4631a8310862b18d418a430f8c6a0c3a32bc6310cad196e318865a8ae318cc2b845698c6615a22b5c6330ad51e7e3eb87cc8f2b1f5c3d647818fae1e0239ac7d70e691e2e3eb87a68e0b1f9c38247178fce1c5a379c7e70de51e1e3e787868e071f3c38146db8f9e1b6a3a8c7df23c91d3e3a8874e8e7f1d4439f47318ea21cc238ec7510e391bde3a886f68f131e843cf477b8f421e523b8c7a10ee11bd63d086f48edf1f1c3db476d8f8e1eba3b0c7c70edd1d6e3e387a88c331fcc30c47558fe61ec23a2c7450f151c8e3a2877a8e371d143ad47118f7a1e2237fc7bd0dfd1a6e3f0869a8e171f843aa47018fc21c0233bc7ef0ced1c263f686768e0b1f9433b46ed8fd619da351c7e90ced18663e48618802f1a8c00b469b8d36005a375c0671a051b9e086806521d5060e0e381828dcb18d48b846e38c9a426a36cc09320e509de04982768da3017c81c40b7811e02da059c08f01650956037825488ff025423f4483812a120a12cc06f04b1095e037825684b701bc12d427f812609fa13cc09304f109ee049827a86c719cc1b1442d80e210b20a3c06d028d02c604780b0815f023c057408580d602121b4c67306d10d96339836486c319cc1b046cf812240220c8c0910321063e048818e832b02440ca442f80e210ba218c071086100e601c91388d9b0f8482646cb80a240ea12ec06f04b91b0e01c8c548d5300e462846a780723132350c039188d1a5e01c8c448b9b00e462145cb807230fa271c0391875122e01c8c3c88ef00e462544758072316221fc6b70fc21b6409344338bda1a121f5c55907d5060e04481090336060a215c7c70e350f360779126878b17c415943b3819617ea1cdc5f109350c7e038843283cf076429a4197879a1a041e241898e8a1db20c3c321018619cc16783b1234a0e720a0c7df0dd5030e0618d210282030c68e4141828242fc061818903a6189c30d8341030e19cc0488197004a00c412a82db1a51061e0a081770c4e186c85f80c306820ecc33c81870cfa0f1c0c481d321da19ec245849f09c506260a0818701860c840bb86270c3642fc1a083b30cf219f41e381e71a3a10fc0c491c90dc106260a0818701860c840f381770c4e186c85f8341076619e433e83c7031211d421f839b214a036c0ef831f0856333a1cdc92300d642fc311861b0062044412a825902de032c16d808508ca1aa20f3c141124601ac06190bf0cf60e6c064808508ee45940f3816e88ef19ec24f439b8282248c03580c3217e024433e867b0ce642dc0cb8111038605bc07c808503cf118424d41c5810e03a414480450135030e0c381410072030c0b18c53189602340e990b70362066487690bf0072311c61d913f186e30e4161806503a2010c0e2809b0d861f843668882838b00e4140828522da3112061c141007207140618c4b02d234c48f3814102ee27ac66881871a2234bc0e4806523921b8485b81990735030e01c80c318a605a48d18d448187061c0e291c90dc20504061815f02d20c7c0f380db03be47bc66b842b83a2346407983a500ca02340488673085606540cc90cc885701940378031020a095418b84770275079e25381e7085511de37287bd0da211da215d1a319ad) (ReplayFast.packedGroup 6 0x46fe395830ea3731e948d5c22f0bd215c23f0c7e1013932868ce8d9c800b00540028ca0a34f141c41951a5808201dc1fa870b0d6d468e28f90aca33b11042248fa2a337193c1a590f8906b01c40358dbb08823f92419cff3106a01c40358dbb1fca1104038806b106620ea41ac07100d620ec41a84ef106720bc2348403098220ca623c2fb188d361e038806f00d610f42268d86924324841875199a072464e876830ea31f0f4c1f9518d8d6e1c2c1f94ff381b203542994f739ee63fac2c38ff2a30b036406b807100de19342fc85a299ab19cc66a5181874645d28bec381211245ee1d391798e9e1ff2696c3751a5945de3958310a2eb035c06382f4a2e301c4037916d8aae16828b5c019004e09028b4c6bb0ec6110490246998d3209228b3c6290c5a089a8b2c36d06c5252e4a584f112a9457e0108029005e00d480284dc8ed7129c244847907e61d5c3b5515d896a10b28adc59321350ece06683b2a2ab0f6c23f5153815e45461b78684a29b0fa4317424f858a093a8a5c11b028d452607c8084a28f1bb43b785cea28b1dbc3c94d2f86d634ba8a0c06d00d608240b6513f80de095c01680e0a2731f4c89bc7a50ad10fc62f383f0a26b13842678412a267193c2e28668a263140c84851298c2a0c4a893c5510ad10fc61f885b50ad1446e2d8911b0eb615ac30686150cae424c189511b8e5e1f6418986110cad445e0eb8d508f67176488b86130c1e1ecc2e75119817a0b742fb51178bb234cc8884e718aae39c288ac67f09451ed62f085510f6a173a888c51f0a2944262aa85cea20f0dd42f880ad056d44161c083a8a207016405b45fd904e20e406980d1019e17f44104c418c6a31023e1c78b0f8544062d68844a1ff193487cc6910cd543d634890e98a0e19b286fc40708d5322664480769eef3ddc71682851f0517f62fe83a107123e82738c5bb0af5379e24684891bcd33d60168254995f39c429f484188e6400241cd0df069e213441c88411031227e18887310fba1962420c821005a43d44208caf195a43a2420c63f0c6243e42eb85f1100a227c38288410fa633d244fc5290a46227a87cc371011e006c049802d04820ae287ad0f507820dc487bc5ef0d0943d61b890f3811e024c15b82b10bde41e2878c4fd09b143b63ad872ea1d70bec18850e986e2023c04881c0907320e441350d5811e024409981c0a09f39440ce8dc89e6f18c41c48a769c3b16c44204e09850e0a0c70e4c41a09e1b92423ce09050a3cda41cd0d5100a20e4291817b103a0a0442d82fd108e098462050e18aa215aa86fc0d1019e02541d080c2a1b311cc28a50d78242070286ac373011e02440ff81be995f0dcc047809301220ac41df81be9883024c048835d195e31023e2c7c50dd9433e376875b0ad143363b785d0a1830adc06880c505e941e600d802d0481394e66985d0914f17642f188a690b717642f2885a9bfb023c0488df19bfa37c2192c63f064937f68608e53033e37f2725d0790fed37c66f88ec68d631cc47254325864a196435887dca1930bf483f50c7807601dc8e187a6a1871e7c3fb4e4b8fba195a6f8ce4b034637c2860c19b033a374a700c19f1c0142f6169821d04ad42ee166909aa173016405942238446089431750b78d0219e4185909d8c5e089482f479ba00213c43c7879b0a7d1b4e04582bf0da5426e10a82569fdb04341354fdd9fba14f478d4f259fda14f4792507383ba0d7c0c750698c821a22832c1d701c14186081905b83b20382826c4491f4d412e25a8430a0830b2c178503b9c5a010c73350398bc2347a3f8c7f10fa140de2a8901ea06b16c42b89023a03a195a804c5510add3fe624684891ba93f868c490069cfb0b9481949a19342145a3a2c7450d7d39c63c487089b2f012c0934d5181260b540704d4f85b209526a5c69b0d6d09ae032826a9a930a1410991b49a8f15dc1204d4580be00da6a1c55d1a8319443174d3f8b0217b42f780b69a7b037c0668257003e021269dc1db022e051a13bc35f04ed34e62e88d3786ee097c1b04d338ef61fec3c9876f0b9e0bde306868685df0bdc06582ee9a6341d43a54d2f871e0c141b04d2d815a070a694c98d1a4f16c44c34d218a1a418a68fc54f0ad5347634886849a3704440c74d1986ee45ca68ac40309c1344e2f087e29a231364687c6290af5343616a839e9a1712dc2fd4d098d22341e1a7866c8f6b15a43c587b49a0b18d43764d0385f61cc41874d018a3e14fa664c5db199133fe1bf835a99fb102c26f4cfb880e138267cc6ed0ede175267bc73d20ea45fa67ac5b10cad33be1bb83628deb1bd43844ced87da1362675c7d30cb13396672831099d304dc26f4ce78ab6156401b4cc38a4e330a672c6110cb1338e30e858099c3023404585d38bb2174a66ed1950751080e10181f901c1336e276865899b304cc26d4cd785ca0a3a66ac36d0d09334e3b786ec99a3462432a4ccd85fa0d72665c21704f13326046808b197d331e8c486589987022404381ef035533068de87910faa196265fc5510ba932ee16a835f22dd32e600e823a996f1a0c24d4cb587b2114c82c46fb83e21bec04d4cb380b202c2656c05b048132ae65681cd195532b677281d1039e39f2655c1cf1d5d32a6892875e9947328c6cb4ca7808601940738ca503261b0687386c0994b068c04d448f81d2))))) (q (q (q (ReplayFast.packedGroup 6 0xcc85780dd23f607740614ecb83be20d2764c04d22913ae61ed84de9d1f184c28d4e8b896e0b5c0704cb5896632d273dc12109bd380610a82549bff406c1474df7860a0cfa6b3c67f1acb136430f866c9ac3190c3434d498c3e19a2656c7c10c09327e166825a991f0c9c12c4c87842a0962642c62d068531ee0288c7a8d33317c0ba4005800a1a62127c213049d30fe2ec85e30bc22fd2085c10b1c023b2a41dc5b31075249e32885570b3524964e988d18b5a273a3dbc8d10f6d248e08082f48f4323443d08dbc91a311046b04859939a20ee2db8a028e2700ec38947c38bc215c43e18604906b047484f480381f2327a3f4c1df1a351f7e31783df0f53157c01b47278c72216434343a187420e7c1b5905e8e2b163c8ae46d9843a1b62389c0e50fd11c0e25785308bef237c477822f11c117d62fa80df0bed1bee16682568da7016405746bd8c76153c89c865680233fcc00844998d8a1c0c11a4451836602c221fc687202219621e6c707049100a601480d923f50f068da87150da50efe0d1827781ce1bea085c1a3033637da008c011087a042a125c74b0faa27d2085c0d901aa14d441a401980da05c2008c01900e20044085883b0a823eba085c45100da0064035812102e100660088ec900e2042c1e087a9078210d412584511d9200f40388803020e09dc1df8d6705820f3435a86b721ca1aac8b58d65041e09242c280190816171200cc0c70032249405843bf80e2358213bc0711ac203bc01e843500e2359c1e686b50d6e439c892870122d6359413b844d1c7109de1078029003209dc1448487046a1584209427780e2009c04e809f033e35b41408285077e3b4c13b8f308783059c00843bf80e201b47458f4f020e323a125c0111d9201c40b3824a868b0b941d6424b889a11247ec410b877e45d2030c1b90d090046764845100e2004478480611e06042c8f682ab0781042e038806d1d06041c01e8dff01ca042c1a286c501360a044938ef5087e092a1a2c10b00e201b47418107007a1f7a085c0711bfe03940368e8300de3bf401e81991be6042c78a832583a2476a085c02501aa063c1a980d7018e01c41d890731dfe477c03780711dfa084c16280e5236a0d14389406188a201c403680111d06041c0378efd1d92035401283cd05821ad438790e7191e3c540308199021637fc6f99073031e3bfc1a98d4882171144764801100e23c24030819900da3a0c083812100de3bf41e686b521ce323c78a86bd0e4e439416080ef086a031c00c80af05020ba41d1810b089e3c82085c06f00e23bf4035806d02163bd414d8eff02da30fc88e410b81ae03546438c8480c301c40368e83020e01bc4918efc80231144764803d00e201bc0368061093232b405f81c903963a8c7478e9b089a113c26183cd1d6e3ae435a86b70cce439435581270022042c12383250a022342656cec908a203b401e807100de01b426181f30dfa44ec36d8cad079a1fb47474cad80e201b474d87ed820e049a24cd0c5086a11447648061089e113424c810723021fb224cc07100d61aa40368eb709323ae23f6c0ed007a07243f644998cce32b2030c45103323b24224849900c10f06038806b0d520f0224cc0d5004a0642030c19b033203b4038806b0d52031c037806d00c200646f98ed91dbe39ec77380b10392125c24c8ee9078202342538edd079a0b0451751e18a02152a862c451024201b4035816a924f00644934f8b83463e2a849c08b04261a6a7c5c0e701393b2603580711b6e36d2624c043189136de06c80d50a69364e30f84da9b13010c0738ec89af315ec6bbc62909bd35b6144809e9abf155c2bd4cada3c20f068ba83bd87820ef2627c36f032130ee398831494ef18f432c44bb8cae424c18844518976110422842678426099a400d0ed0ae111466af883b1fe612ec228844d00e247d47d644518d261144220807122ea1ea62268f8a88a3110403887a908a2359a3d4c44d1f591146160880301de1a3c349807108a2200461d87a888a3114453b81d1102529de34787f11091200e038806d089a3ada400cfe50a863c7a25dcff31076357c038806d00d6009c8f787b723e2200c6d98d671ad636dc2228dab195a35fc10791f50d261a3c2a191751aee364407a8a770976200253bc06b00e2313c53b8848900747c4038806b0f6e47bc013843d1b7a10dc2548dad195a36048fa806f00d63624107806d1ada035c06a80610d261a3c2a191751af2364c0e480f5058220046d2839f062e091c8a1911314aa200a400c2c10392018418e83a5048e200486247f18fe227d28fac15d0a9547c6038806b1b3a10f46cf51ef80e201ac6dd843d1b6947b606b80c705e13fce280883a9fcf10dc6cd483b898620ea7b8c6110621361e3e9872b21d5359e038806f1b0e3dc26b2c44d1ea53586226844f1fcd357e261883b1abe01c40358d63089a14047374d5f888201ac6b08d671abe059c21e8d649acf01ac03681e902da14040358ff31acd47ae3b1910f20ae444c005813ca3cf15442ed856aa3cb155c2be51e38b92171c2ab8580a3c3035c06385c90bde0bc28eec54f0ad1476e1648812995b15dc65645a38e560c522cfc5a30c3a167a8b5c57722d53b260d187e09be737cc764819f1bfd37ce0d1819b1be5475631c8686a3a317c405684a29fdb07347f651c18fa6) (ReplayFast.packedGroup 6 0x48ce96f923318354b7e293851f12a14a8e09984e09a3318e4316861f0a3e2e7c60092a30cb22cd43e892df201e3462977d173180146e68dc87d28deb18d437a52ed89e213d45df52af845e4aba975c5250a3e2f8a974c34d1bed4b9e1c09172a5cb08bc4b652e3a5c6148428f8bf0a5c7305c2928be8a25341d489452e18266137a96fc36f06c21b641a38df702a204cc0ac81c325bb125c27052dba5b6147c94d8c2aa5b74a6c61052d9983a147c61352d7845e25d296ad2d5182e148c4ac52d58a3e149c4a952d3957e148456852d18db20d8295ac6290c3e4ad2967c0a9259b103425152cb812a33a401b83db094606d426f52c9a0be0d8c16a8278a58f2b4c28f8ad8a23718c488d52c59672147c59852c38c62331a960d2bf170e14845cc52bf8a3e14945c252bd8c2e444295dcbeb0a42304a95cc6171cf54ade28f88ea926724c428f8932a47f19d426c84df09da048432c923f0fa54ad612885a4a2ef196426f87d3024245da959c36f09b2137c2768121036a196482f87d305f245da668c63119a14ac61bb83649ee318c4351907509b2137c27681211ee2495266dc7d519b546560f79194977b18e44fa86590b4e13b427884f508ce2ef2957c6a31cf741d43c583131cf615ba956c3ed20454aae80e8654a2374954351861122354aa630e8637230e196411485a29473176c51c4e7b87da39ea953d10918554a9628284daa5470e0480387d12543403c844495592aa14942938944a53f14a4476495597d614a44aa490ba53e2afc294890aa53f14942938906a53b1e443fb8c8f19df42540bb8cee9a0718d4681529ba212432c83452998ce60c14327862ea3b7476c13c5297869237da94ac6350e094a4e28f9024a523173c86591d4a047176c8119126a4e70b84939528fa212432c9014963845e258a946d051224d476e2ad91daa5171e2c3a552898bbe1c22675c2fb0f9633aa943c0df006a09e2942cb2122fa2e32941c19f09254a060bb8364a4ff03ec0574a398bbe28e293ec2f920bd31b60c88c6d06c949ee1828d2f071e193c1a586d9067d48fe39590a3247e0c42876d0ed062949e631c9254a4ef0c143288342a4eb08bc925d24b200d470611782fb238219628a8c67322a149ce0f483aca4e318e431a87050fa649544fa84ed0b4e119a937c22f24db0bec187514d87ce453261dcc3b0ced49ae117831494a7176c5294d039a0619da934c36b060a0e3c1b15267a4ce17a42f38a56a4cf29e42f58bf494a7177c2ee8a52a4cb015c058526383de1f5a930c3810fad497e8768312a4bb0b8415952118702484292dc5dd0bb62fda92cc2290571495e114830ea4ab18d46634d438ce60c146a15253a38227d23e7c7cf0ff931b60c88c6ca04b0bec2649024a4a3074c0eb8364a49f15442ed924da0a215aa925c2fb2381451e2a885db228d492632685a4a48f03348fd5245a2fe0c4417d8aeea48730542788c00a483168c32c523f8c2a175291ec095200a136426d83db247704bc01b5215a42a307a91cc5a70ca948de32190aca46748cc4ad523581ba0e7a919cbad0f36302a5eac5b10b662f52674c40d19d133b62768ceca46318c43198ae0a45f13d42798c06a45b004444c522ba3c6160a790c63d1e4148a6165827ea44f00c4019827f01be47ea90cc0db01ba4862906cc1b0bc24832912c2d503ba0e72666c177199945ae2f0916aa4470484188522186ee0c8a90fc3770d1548763478684997f176c65f521b83ee03828a2c12102ee0702864c77b0ff61a1a840d08118993a3e31a90c899f333e4304860b0baa451428d4cf98fc633e43c68e8ea43309fc01a91faa42f101473852158b5a295208bc1db022e0642547c381151d484e8e0865aa4231ab4875520f8fa6195a906d16b1835482e3d98ad6a4131c1435187d320ea3dc432b52058c2633e28fcc5b90aae47e26afc5b91abd48062dc9200a40719043435201a33609542cf51fd872a0d028fcc64d0b351ede20d8fea8b47168c3e947a18f6e1e828cac3ad232a195a826d04d1b3d47de2ed8ba2a3eb0c5483a87908f3707bc3cd51f18042090234cc69902e547be2d8901e90ff21fc1d551ed8b621c9a8efc37f16e5476e10b8580a33316942ce85bd20b146262848544a303403c834516b8b623cc28b4c05f0945361e6c39006a2a71cc48755149a2e62b32897c76f0ff21a2266eccdd200d103e207911d8472160288dd075062143d60e980e0a18b08a418a50af8e0a1f4c4fa509386fe44ba839c5e10ced218e008886299a7174c2ec8cd2a0870b2c17a50398fa619527d7c6331f5d40462d98568a0130874169827e9f5f176c7d74ff38c2e0c427d7c55119f13e2e31c8cc69e9f17846174f31a312196a790c4f1198d3c562d491989e0719cc8a94c9581ce325235ec5ab0d79162e320858a9c1303c48b4476b87aa1daa423ce09108d3bfe2f0911a8b2b12d42ca431981e20c62624c109189135b60228d6c9dfb019c8494d338bb234ca625c0eb189532960218ca49deb132428e4c8f8a3e146263fc0eb18fd1ef601d87bc843f087c647470383be1c0a774c1df03213b9e0218f8a9dbf176c8044edd869e43d276cc5d922113b4e2d49038998b0e048444cbd83ca1f320c9c06503250e36080838c8f4f03943d34cb18d1e410a35cc089011a32f40458cb10d7233120cac673032a)) (q (ReplayFast.packedGroup 6 0x301631a86ed0ede19cc23886950d0a17b424183e707b63dc49538d43167d2e962ef836f0ce611c481a8ba505ca301476c838123713b6688d83a6980b0b948338c05181f193c182836f181d3016238837707260e9c61a87490e8e47e4851900f1db245cc602524186de1c643a583a7075a0ddc0f483610386097c04b828e974b4b042f6840b1abe4a3c5d2520d86ca05dc1c08b2f1dea2c9a8dccb2f0a422c6c2f6840b1abe4a3c59d516b8a0e4a8a88dc7490e8e428c86bd00f20fb173c3068688a0a70b941b787190e963fdc149825f012e0d840e1837703d20eaa81ac02908e21a5434285ed25c6120424192c10c72037c06684b1006a00841f383db05ca02cc179923d09be48fc70f84ed02420a1c9204ff38c6a1a8c376907508560c4c148809721ad3c0e28790449a3318fc92a4c318e0a30a63a483ac983f179453f4c0f86c21b649744bd18c5218b41f387b1090617b42c047df8ce600dc18587de977f102c20384c10f87130c5db463b8b6218e495944958a4e14944a4447b88e211ec31d8495177a1f0c9198bbf09822f9a5dfcbbd0c6a40d426484c117b91f0e31a8d19182912565df8403092a0fb423d863b177a11c43e18bd109862f1a5e8c51f0c6a40d4351861309921e2c6058a61045e15ba3e1c3ed0ce630545398c2d184a2f3411785b320a6148c4ab836f1a3a2e9c17287c2977f11ec31d8bd1181e137c26c8bbf0a0e308a5dfc121177a11c460f91310c6a11c428f90350992130c5df4c1f8a3e18d453f8c2f045e1a8c3f190750f1a4af41894c0f977a11c430f84cf23f6037c0668c0f184629ac60d822f1dba0bcc5cf82e5047a3d02607c4c70c6a147c81a4bd188f618ec5de863508e230546038bd11852148c4ab4bd1a5c211ec616861f099e47ec06f80cd09623b745398ba705e61ede1728f948c7718ec205879b87b6120a31dd06708e218ec3cd8481096248cc31a87b7184630048fc8bd08f6f18d43db8c018bc6179452b47b78fc6403c3c690010f6e47e49018c0e8f6f13045fd479b8c761e6c2f686350f6e308c5358d5f0bca2f465e88c1e94fb403c34347b78f3617b48338c0109be136409087b70bca30c23dbca7f1abe140c2fa8a7d14921edc5304c318c6a1f8c3c686a320ea11c47f99110980317b40149067012a11c4263861f0c5218b426785810af647ec06f80cd0962476c2518057015e4014781836f042a08641b085a502ee06d41bb851b09c21dec33087fb20d230c23cdc5ed20ce147c96f8c2306de45446af85f50f36357c60f86290af6300433085bf20fa2f1a31dc63508e230545398c2d0bca18ec68ccbef0a42301c614c4c9205118ee53985e5182a17b431d89570a46357c6148bd18e0a1fd4901463b8bda357c833836f22a217d431d879b89b24bd4330857a8c77357c61486290af6301c2df87b7179911ee31a863b08f62ef43cd83ed07b6120c2018d190a3e4854351878b0c723bfc66891ab09ea2f4277fc5b10b6e2f4268cca6b18362f1c2d884f52372196a3cdc63b08f61e6a5dec5e50bc229e23cdcd190f36136427686351dfe3dc23cdc79b1a320dac833863508e2131c316911b206a4a743ea85e11779446e921920ca06b1c243bd91109a3319d428f8a6b183608bc2d88c010c7a4aca3cdc79b07da346428f83db0906100c97692f69a3329ac81a8c1a8f371e6c61f848324660f9c7b8479b8c6a1e6c26f84d9024213b468c851f22363bfe8b585e514f134665358c1b045e3bfa3cdd06708e2133c8fd80cd0f36175c68c927924e24bb268cc51f25be490c68c479b89464bcc054805509c213b43cd52f38ca64bca97bc63522d629e460585e5255318f492a4c4785ca168e1178c4688f718ec23d85a3255148562618a488b4717b4205836b242a137c26c812109da168c97ac40b09be17b4014862b0ab60fa496491fb022203749658190a42b17b4205836b0052419c04a8471098e187c314862d099e16042bd91fb0f62169c06f80dd096205dc36791db09464b3c0da8361200a13841bb821509da169432d87d3242a1e3c28f851a88f718ec23d92a9890648cc1f383e907b642de26f84d9024213b42d185d72235168e2c085a30af511ee2f6840b08f647ec1f383e909be13642c0857b024213b42d1c2290b4e168a23dc40b0bda128c23d80cd0052025497a84df09b2048402a84ed25523c0c057812f036a42dc01b52f5881617b425180cd0ca618a497a85808c7718ec90952b393ea407c3e98615237d484e5398c25045e16c42f28eff024240d41f69212a06b08bc2d885e5206a46ac3089192a42713842768c07242618f430a901e8c7729cc2f28c150c6a18ec959848109062fbc06f803507ce0f6c29082790d4634bc83a8b3d05f618fc1888cc7024213b426e52b38bda4acc8fd803500420fa411d9186a56717b431c840b01be03348ed84a31a5e2cf484b862909be4acc929c055015d425e17d840b0bda461c2bd82290b4e494a31dca730bca305431d848317de0f9c1ed85211ee118ee20585ed14e6179460a8653094618ec8fd83e707d23dc42c0852325ea425c4ab463b881617b43298a730bca037c06691db25ea461c31485571ee230a4291863b2566255a97ac05725e71a5478152f18ef6179c38445a38b46196a919c5250a3e2f9a3cdd2df24f24b7c91985e9147629ac47f879b14c1) (q (ReplayFast.packedGroup 6 0x4b8c538867f098614e45d985030dc617d47f74a71949e34746af8b850bea29c2891c4c117ad1ec645f854d0052147c31a836f0dda1f8c3b7900f0f1a41c43d8911b8d0e1a3430691118c1e0ddc2e8901504be4a027b8c5b90cdd1ec628f86350fc6403c901878d0cee1cc41b78e41202a05dc26184c1176e2fec5fc87b1180b1a4437147b197f6295c5fc8b8d0aae16e4172857f250a0c143d848bf8a9a00a41b786730ca63dc42eb86850d2a301445f91098bb2300245fc5d70942176445f4c058cea175c6024f718a9a334c7b886390c6a47543fa87f70e0a1f54292865909e22f5a85bc4ed2545425e099850509c13dc628f863506de19dc3f191230e621e341bb851f1ee239043168f952029334e0149070917f02a404785ed117e334c3b09097166930161b78639180a1f4c3e8872b0f1e403c34583771c8240540bb83630c5a18ac85b4e41898e185c7204f9582ee0d8a2a6c54d13dd134e30f84d30cd13ae653282e517fa190c607837722f61a225f6c38f252d1d86314855b0ab248ec26f454d8a9a102c75c85d90c6a0dbc5f6840b1f29153675c8761005241c42ec863506de15345f6c6ed0fc61dbc807878d17da35845ec4bed88e6408483e85cf04be0ddc309836502ee405a2a6c6350a424b8c5ec864309921a1c3fa87f70e563444960927b16360bec3cf854d0aaa2fb42dc92570afd34465ec86430d0e1ff43a78a5105ca0e9c8be8377181e2c6a669c08f24d234bc0da91db09be09d48024a4589c2137c3308d0e8ec3176468883ed0816101c1b785d90c6a442423985211db2334c3768677215e0be43b087310b6e0c3c2498287148944265da85b7218b43144fa4ed988e6148466986ed0fc6097c3b7900f1db20d8286bc4c709b1344601490711a2143163e8900f23a941de9348d2f071e06cc8ed82cb032d344631a8d111f2b14844ec4eb98052305475c8c2d14e6179431a8c070c863e545d3869107d22fbc81ac52114fb29f43f14f95980e190c53985e520e22fbc29087e3201e3314856831316793ae653985e50c6a3ae4205840717de2f3429085b7245e3cc275cca730bca18d48388bef0a42344633b8f8b215e3dc439884ed0b4e18a4270857f184304848624c058cb2195c27685a71a212f4612885318b42167425a905880530dbc04a8029095e1c0c298851d81b6079483b447b8bda485a1f4c5ed22a10c4e1bb8c0e805300a41898bd1090600d4010850724790c4e189851d06de11ec1f48a6d180a13045274c058bb211c42f6840b180a15ec2d389f50fa6428c8848a69098639c452143e988e21eca189c51d20ce0dbc23d863508e2177c1f4831317a2120425891f9174a308429286ed0fc61dbc8079109166630d6322868698434a3c5f24bd186de19cc2f6840b180a1a142bd866109b2138425181b517a12e9628f8c34862711ec28e83e90bbe0dbc31a847118421bb433b876f0d5e1cc461a8cd3174a173c241854d0c2a0f9c1ed84df02420c4c11482830afe169c3024c358fc61e34376876f191e44440bb86130c1e1754856825f2561308601485250a3e2e9424192e3163200d401083e707b618e417d923d09be13b4090889e974b0dbc60285ed081615ec2d38471174a446c9478c21098639c45e44ba5966e2c945abc4f10e4d0fa62ef863508e22e941f48c0f06ee0e4c61a8b570dda1f8c3b790d696af147c83391f90bbe11c494d8b9d14e30b941778f9487d32e9418285df06de18d433986950d0a17b4240848301be00d41f383e904f218bc1b0863706ee40d4856451d86de11ec2388a71174a14745118a6516ae29745f0c4c91a6614525abca650ce6148452885ed2236347453a451d88f629c45d285df0a3a18d43f1878d201e19dc39886ed0ede0dbc2388b5705f62f8475c4e41a446137a5f0c2fb0bda102c60292570b012d5e9068b2e8a3b11ec2ef8a710052419c1b7867308e2147468e85ed0902120c06f84b1006a0084900923d0a062d5c5f084bf17852d5e290928f17d92cee5978521163514764f7851d08f611c459d848109064b8c06684b100420f9c1ed8639016648fc1438e4094ab086c11d451d88f629c45d2851d182e2cbc31c82fb061e1cc43ee89f50cb216dc2768bc3026633ea28ec47b14e22e941b7809508e2148452a8377167612045ec80df099241dc69981770a392cee23d8a710bbe2e941b784710bda2cec6029187212e30242648d330a3a05dc9678b569677102c2f68471167e18e4947929123aa2cec2a687f7242e15ec3ea8ffb247129562908a5525c62c6c31c82fb24e129562f6840b2372155c90b857b0b4e295417d864524e31a248dfd1bf0fe9295659f8ffb14a946e62ef929b25b62cec84b854d25212e966978ba509024a1c241511ba12e301631492f4974b102c2f6802924d234bc0c691db01be09d48fd83e7259529c61b786350ce611c45d28a65146e1764538848314a20f9c1f485210dda1f8c602876f201e1e3494c91b894e317642f6840b0d0a1a546af928f14e12e961b7863508e2177c5d286ed0fc61dbc807878d22362e64906c5d320fa173c12f83770c260d940bb851aa23711c431a85df174a1bb43b787e30f1a403c1b78c05223646e62e9907d04be0ddc9064c058c6a19dc39886730d2a301434282fb0bda3ae6188848302420f9c75c511b88e2303c76cc37720f9) (ReplayFast.packedGroup 6 0x2b7a176c36f0e0a15543fa8c0b198a0bb48b94a4fa4ce2f6c56086430c6a42b41bb8381181e2c72521cbff0c862b4c31a90ad06ee0e046078b308e5b2eb45c4854d1735144e28f87e30f1a1c143fa864322e646f4289837702ee0be41b14313805209d49338a4306261cb23b5c51f06c2417c1bb8177215a183c80a43138a3e18cc1b7876b0e0a1fd466284c117ba2c8418991728e5b00a413a8a4324ce48342929233157a2f5c5278551045e190c17286870fea1e9438b90a31dbe0a4c2e784c30e59290e933836f257e18cc6ff876b251d09d60148bbd04e91dae28f86330e0a1f8c3fa878d0eaa154434691110d0d1cb6023876a85e71c14148c749068909d6148802904ea05dc3968a43151e0bcc52f4a8f9486147c01482f3159618d45478705181e1fd48644a438052299c5ff8ad305ca190c31a8a8f0d0e303c3fa87fd06ee4ac4382472d954618d439642ed86ee303c5a1429184ea05dc176829087570fb42b742ed8c660bb4521851f05e61acc1d54a4394b629ac32185510d0e1fd43d2916b25360fb48088a4285db18cc176851f1fe50bb61728029241a2f1c17686430c8a2b1c8439148978f2b54117813322d64a6c97483ed178e18b42d9929ca41b18cc38287f5198a45266b08b25181e43261bb868ca107025c1f6847109390a461488a3305e628d2148c6332106147c5cf8291153e421e8b587f5045e0fb43d28edea10737fc7f9c7e30f1a405426392e89bff1acc14843ab998a1a341898a1e85e7190c86491bc85db147c1b786870fea1ff4851874f2596097c261853b07560ddc1c08c0f06c22c343169130852335845c8427580522ef413a852b06de00a4148863505e6299c1768a5e978b190c53e42f380520dbc13a852b052218d43968a8f06de18d43968305069a303c82f839304be04cc94d8507210e0bcc0e080971bfe147c5ff8bc505ca13bc7bf4a8f8c6a2a3c53e92bd25892a3e321864516511cb65ca8b9b05db190c28f8a7c85232a8c5098acb258e190c17286870fea1c1468b8d4d210e0bb213ac029254e14ac1b782750e5a0c14327834d181e417c1bb825f026645ac94d850703820fb433780970b4e0a4490a8633224e4a343d1851f201e45cc52d47b7845e3fca396d2ed06de34340fb872c85973314841926c84eb18cc13a864f069a303c1bb916b0a0e45241f6866f0b4e449c3d1900f0d1909d61b7827506ee0d8c1b282f9061609e416582d725e62a3c3db920ca5e74bd43198a9f154e2a0454e8551186a132486142758c660dbc8a492f3241a4bb413a52f58c861914542520d8aa218cc5078a0b141a19149068cc484eb4b2482f8d0d04ea032406e82f30bf21eda979c5510c662a7c5408a9d0c8a4224906c4c90fea428c3e5920d25954bb631692e982664b6e28384daa59f0fb48b5512fa25e4b2e2a885d0a57b0b948be514995aa452428f86b2a13b19cc84e92c8977b17645de52b18e9e14ec1d552a78bb62ef2148c22f23560a4438e87aa9bff0b946ff52a3845e464e8c990e0a19b1bb42a890cc9a6334c4188529d983629ac2b8878b20a54a6e2019096a52f12c48a691fa856b01c415a4f1585f63c52933ca5324cd4a461f2831ea49f18cc927528f89822e32660c63d19814a1e238849aa50b18c47c5528185ca26e293ec4af09011f1617287c4a4f31e3428b527180b2070292bc34d0cdd49061958360a47f05743364d0da0be34341b1523d85ca181291dc96d1a730b944dd47bf8f821efc851900f0d0e1a343068d38a473191453e522f895e11fa911c2fb14e1216e10b885aa42f155c2bf520d84be49f2902c47309260a1c90285149a83155c6a0520b8cee1cc41878611198d480690085dd0bbe2942900cbef0bd629ca28ec0cf0a39476e0478095093d473e048802320fd472e5df8360a373024406780d1073e41fa1dac091005a4b22014c029076a101c20591238e4e13042618aaaa23704cc83bd08721720702556caad09ea13bc5674aad957213c45564cd195ae13c45634be18c7e33421dad16b07692afe26c867f1a1d1c9e5688ac9157e2b6c969847317c10ed609983b5212e138427680290e4e2af483b8ae315ae2b14239920aa0ef442431887050fa6196c798c5b712f91c9e3938add0b6e2ac21f4c6311e610ed61f4869507d217b41b7813303fe138426f81c3037a18a431680a3230e15ec64590771a7605ac8e783b506c141de1a490768e4f1c9c56e4abd8a4a147c55e507f86c60d940498bbe9fdf024404983649a3b0dbc5df8037031a4b22669ca6d237a298a60fc2e52481300629e8f16977f0c2c1868036977707f40e180f902d92e9635591ca94e318d483f4a458a4a147c58c48bf94e62e9c17283a690b70b2c13c47fb8c7a18fc59347618fc61e3480b40298a5600a22aac4731749153623987b2805300a420591090052153431a85550ec21fec29287e3201e358420384c317751fee203840b0a711d8631a851f06de1bb43f1876f201e1e3488d455580522efc2a6453989862eca0dac5551a7241a2014c029117e14e43d881b50bb2179453541b58bae0dbc3398685148a04dc42d8675234e1d842bd85810cc208ec26c830b0432085c2638177036a0d8428b84a106ee1dec60087fb0bba177c8b98a4c8f63176460f45398f6222fc2a6863506de19cc66991230c861a1c3fa87050a4a)))) (q (q (ReplayFast.packedGroup 6 0x191454743ab8a2618b41d584f589da33621d5c4f50a260c1439683ab0e5e147c59a927514d51cbe28984f50e5a0eac18282f900522ef431986770e620c3c1178cee87571cb427a85130c5a09d46888a7f1846147c1d5472d89ea18cc13a8ae3142a17a45058ad48adf13b42aacf2509b514fe09b83f9006d13d639685db0a260c1417c862d09ea14fc2b78555117d15be52d84f119a514fe2a885db0ade147c75c872f159213c459244f589ea1cb413a8983155a47b227ac72d0aa2176c289830505f218b4319853f113e147c2b78abb09da13c427a8ff28adf18cc957453f8e5a144c182827506de14fc2b7851f19a22a7c3db8a868a7f283c50684f10a7d15be3968513060a09d4603856f117d1cb613a872d0aa2176c28983050c661e0c5148a630c964a4c536478384ea1cb42a885db0a260c3418582f90c5a18cc1178e7b0d46147c46388c325c633a401b83fd25c11cb613a8fe115ad144e3c185130e5a40423fdc52117dd1cb639685510a2637fc0148bbd0f061fec697825f0db22fb431b8d030d0d1fee4b6822f0b621fec81b4a8f845e154417d8a8f18691cb63c1851304ea29d41178c17181213246158b3f0c961cb2615c51304ea37fc3c18a75045e00a45de8d2f0db22fb43288c2b0b52347c89092028e5b1544319872c9bff1e0c2898dff202309d4616802924251d8629087609e4b04845384dff8a2625b479286390f0608bc2ed8dfe9f2b18a426785308f5315743d44f258a2609d460b878314ea08bc5d4863318121324321902b17e20b94812868699db132438492370ef633061bb8f950a2d29361f690d68f07144c4c2463b87fa137a274c78309d1144e1b785130c76147c6768cc109e23c9453086390c6617a48084a418b6243122aac5db09ea13c4319836f14824a6c2aa8a4ca02308bc85686a30e120ddc83a877b06c60c3c0bb90078c2e145a792c5db0a26330427a84f109da33b431d851f0c663c947f9c36f1482425c099929b2236136c5268177098e1d82792c5db09da18cc11786a320ea1e2c18a8edf198f04847f9465989921962660ccc119da18ec2898029198d33be68c8a26998f147c6638a61177a4aa2663c6330bd2331a32cccef0cb12aee9548d19143d2ab627884ed155a42dc29581ff25360fe455d848308e63c92677c7d30fa21e3c8078cef0a2d400652191bc9f17136c0d8909c99db144c67684f1141a2b342898ced0c7609d42b7c5510bb613c428f8633155a42dc94d83ed25121a8c55d87710ef61e2c902856e99db18ec2898633198228542f48a0a998318ec45f85129417147c7c5453f8a3e2834505900719821f6c0bb8789210a14fa45fc6390bb6147c45f4cd38c7233b431c8cd299db29ac8e08b3499a72b244b5463b92d6260c11785e90c76144a397c22f0bd218cc39684c70e5d301e6688c068e5f08bc31f82fb061e1cbc398875b0fba15bc6768658913f3ae43198cd314d6288452d855105f613c4568889f098e04842d892ad09bd334e75c822f19a637fe2a891ee99a73ae459a924323811ede80387dd0e9e1dae172853b07590eae319822f0d461e2c83a8315061e048430a83ab09bd144e6ff851f04ea3444319836f0a261a8c3f1878d0ed6097c3db817719a6405411784c70c264ae23dbc6330e0a1fd41b7836306ee48dc3458a630c221eda7f9c3ed09c1144e28f8d110c662b8c50b8acf0aa24a243bd851320013f8613a863315c62b3c264902b158a4a6c2618ab8951f18cc3fa87f7151e1f2a528c5db14a133062788cc09d7318f431f8b249bff09d44fb4d118bd2176c53f4d03a1961742675c6310bbe3f8454592a91651301e2f48633180e331e117920a980f3f845434a119422196a5fec21307830afc1e04ad18c7e33aa564c22f157b16c4528c6551423407487048bf8c66331a2d1d2790e5109d62d18275005227e22d1c2ed04ea168c5398adb174e08bc603864305962cf460783770d161ff43a788be92430c149688df68e5b0bec49045a384ea279413a85a324f6154439686330c86132450886870fee293c4cd4a1184ea2612396c5510bb62b445328bfd165e08bc55e87f718691c9e32184c913421a2a2d1c27506de1cb42d18305181e0ddc50892d30e4e14845288bd9045e190c34587f50f4a4b3c76f47278e5a09d42d18c0f06ee18cc2ed8ac90e4d2e4e94583a6959309d475c4a118bb618cc3f1900f1fe648dc76c8bd88e4f4b045c945a38e5a09d42a885db0c6628442d18a6514a229745118521070248da2d1c2750c66176c2a8872d14221c9c11782e50b462b242908d109593176c3198d03228e11cc58d4a11a5824042396c2750e5a303c1bb89bb142225b411782e5204a1a32508ca1115920b948bd4ac9a2e62b225c9d23717251cb62a886330e5a37fc5088a6514ba288c2648cc5149e1fda6ffc2e51bfe08bc8128cc51ac22c9a812c5510bb61fd43d2871721463b7c14990830b9d37fe8be8a888b472b445978dff0b451cb65cc8b9315422bfc32184c90e5940465cc8b9315422bfc32190249fe745cc5fe4dff87022cba638c9d90a4227ba5ebc09518e12f1e3c58ed2957b0bec3198a4f151f131c73d427585da09d2527c2fb0c961e7a521c17703791cb617d90c318690c4e343912121c10bb676e861f25d109d6014827506264bac933872d1486293c17686350a9a) (ReplayFast.packedGroup 6 0x29be16c825694c30dfc1d44a5f831a047c0a981bc8a3b098428e4a5d8c3e14c2507c651142a18ba3dfc7bf141d296e1bf8ae4934b269487e89908237046c3174a53867e28561838a14844b01bc06b82249453078c0b94a15861200da4d2c38107122692417c011105d284e16d8256941f2d641c48b0693430dfc34591a906b5230e8028037025e136a45fc1c3038207dc84f4899815a127a447c37f19012176100854690ab3e6c7bf83a51e191efe1c0837f15e91cd639a87f68227044c08a862e8cb318e432c472d8b7219342d0468783fa486a2eac1d7073916d61a6833e8a3b1b941bf908087270dfc83443138a4248da112c06d01aa0e7419e4203898613045d9418b814613b442a80a309da00a45de85d50406062c77f86390b6a170442e418b814613b41c98203005217545de8305044a2ec45ea8ae3026613841f68a7f045e062c8294203814614742a880a309da0e4c01485d5177a080c1128a631496190c2d98687088a44dc3fa422580520c14347822484070c4c01480a309da17545de8393060a0dbc1728203111e08bc3df8bc1204a3582101cbbd060a028c27680290d1e080c3278c0f0cd208bc1bb85a7074e4a2c870431381460e4c01484ed0baa2ef439688c317022e5c2d9864306251cb65de8305014613b4014868f0406193c6078669045e0ddc2d3919321c218443d1900f0d110e4e05184ed00520e4c2ea872d0a3a217652484f314c11cb605184ed07262ef401485d50a3a18e477f85c10b6b2adc2798acc8a3b18e427685b102664ab42704393977a028c276863310ba14742a88393147a285c514838105f6191434487f50e561f2c18884c70b690e4e28e84ed00520dbc1c985d5111e1cb458387bf1629217605184ed00520dbc339921d10af0804507480190020c3a051c0290146140442ac0290be71a4c83d40a3814618b44d08cd887e315441f840a390aa028c4d085f3177a04cc27083ed0cb61f4c3d29127235625ca42ac5b1014517ce4d08bbd014616c42f98aa7142a196c3ea8133183d17ce2d885510266138432d83ed22711756201909109c2133c2ea867f0946126c0db82430a8d17562a58545036e090c24e45c1845e4aca274c25f0ba907e61448712814717cc18281f9177a18cc1b780a310ae17cc18280a303f22ef44d0863306de215444c813309c20fb476f875b0f161bb445f852114b2414c5c743b58c3e13620c5c78b2355028e2f9830506de0ed40fc89a1005204cc94d820109b613840de81c310ba131c267840d0316028c68e85470a6a404c25b92b50b8202140b687a1027213a45e04a0f8cfe152a42acad71db22b122f9c9a103f20d442f988550a6a12dc7de45f3805217cc2a34a0b899e218e1fe84d88be70804014439386de18b426c909119d20ff491691b9177d07e697680290d1e26840fc82258a9600a41b78673243a17cc60783950d1e193c336832b072614d425b8f8b0d1e18a41129133202649221c9c5450051080e014868f181e152c014836f0ce648742f98393072a1a3c327866d06560ed47c5868f0c52089489988630406151425b84b324910896347840323121384809815b08d107e6014868f06de19cc90e89a10be607e42a2818b0a6a037c25b84b3073e152c1b081b10db209e426d84e1044a100c26992490b89268628080288a3b2d1c5d883810a39175623885d491b7032c064839e90af308c608885717f5226631989e1045e298c42b8a6c911f2aa450b87bf1571217668888db111e21743df88988a3b29fc5718b47188e2ec20fcc02906de343428e81f90a9125b6100854a919f15442e748cb89622f5a461c963155122fe5d0905314d922f62908d18859f0b3c1cf48b98ca2167244fc381074d1efe2d982e50f7e181242bc52119d921561b7818b0a391ede93c87e289d3190c27486868cb3190c3228b2c8aab45e434444f58c9a1a3c2849098861b190c26489a10d0d09d634785090a9500a60148275061a13d461385550cb24aec60184f30f6d1966014830d04ea13d4613843f8c7210fa2aac65909da0c3401484f5184a29bc2ef88550c5a0be42aa8ad890ab0c3401484f5184a29bc2ef8275184e18c41b78c1319da300a3dbd29b17951966186802909ea309453785df04ea309c56c92a9180513d61868275005213d461787b70cb2147c60d47b789e2302a32cc029061a13d4605802904ea0c3427a8c2f0c7a2b7c5de92548a270fb423544f589ea0c3401486590c5a144c2ef8a5310aa215c67481330c762efa32cc30d0052196428f89f08cb313d4186802906de1edc2ef8a5f14ce18e427886588f6f13d43c1c6310e5f1c143fa91d48a270c1417c862d0a264b1c97592c50a3e33a431f88bd11722ffc5df84f107fa45da289c5130a7e15bc59445139426144c565456f85f615bc68c45b58242136a29fc6311e41144e2788cea89eb00a4186827514f62b8431a85df09ea0c145a292d9247113d61868275005229ec57086350bbe0dbc60e92d919da30321d5cd37074d0c3613a85130c5a0be4185830d060a0eac27a8adb185a29cc59e822f061e1cc43ee863f119e232c925865709da16d426d84d90a7e2f3227ac5130c5a13d43c1872f0aa20eac28983050c661edc5118a6515a2132452e47b78bb608bc31c8abc8f070eac4c2472f84ea0eac2898add0bb629d41828b3f0e5b)) (q (ReplayFast.packedGroup 6 0x17f617e8c7c87430e046f84023804621321cbd04f1c910c466fd8ec3033e3942011c3110742169c011834d0c9e0344067866b073a1a046f9402387420c4432785a7069a008c33543118742034406785a70bfa20b44108839100a0e5c4138311073e0e04047809301220da41b28df10c421a040b38668872f0e8441c8805104220b406880cf06a60c0c1bc8397103208a440e83111bf9207641681e90d5a207240cc0d10742033c1a98397105a20841bc80c505ea206241cc31110712066423881886230484410882d103a0bec1888fd58e5235ee8078cc490732084416808f005e006c04881bb03d2312c32291c3104d17f606780d10742024c04885a7073e008c335862106d2033c069853501a20e7c4168821104e0de47ce402381a603440678023005e006c04886810d1e17e483f8533105a3f5441343a18b4e466c1d0883921fe17f21d0c0cf01a2169c8cd8093012235ec1d0862121f13556047801b012600b41588d55048139362f691da9be70c1457a4d598126024418283669aaf37cc7264d55811e024c2f792428507355c92a8d550506356292ac285050e35f2924c0d301a217e48fc4847811e024c4234fd586fe3f52921c36d056d43e61a790f8a4730e248564d8b833a07ca6bdc09301220dac1b24d579aae35ec1448d8aa4670bd415852318a063452916c5ed0af535de2058d771a3d486e2ee85290e09484e9558d30a41b128c24f83ed08e21ed2499c9330a4e148c5cc520583fe04cc69651ef8ce62db23fdd2330ff6305288ec5ef0822447207ec2b901fa02c28f6c55b046e347a8f5d2df12ae148c60a51d5881647428e7c5d92585470e1bf855514c147061808123062146e629387048f4f470c3d351b182a60d028d5d1f30b391ac631f86b124d946a697289f8a34f185418747218e423cba8cbc75307ed464e1078249858209228c3c75d0ea5460e0e88abaa2f703c46744bdb8bc2178c5ed517981f211b28bbc651068d452617e826106b944f67b58ea7063a3e7a89cc37920060e9c12f925c9c270b84709513787ce47ea089c113006d449e31785a50442449a899c27306cd30e600f8c38a24f0b6419a8254a20b155c86cc5ed081615ea867c5ef0af9422e20584d8990312dc6404d6b80c601940348d6a8b8312a47c74027806a00b4013801f06de472a2a9c6390bd217021f7caa707b6030a1abc05d09b108d61c4830306ad03a626490d8802b0a240748015000e1c1c89287010136347411a85290bc2154c1f790cea0fb17b42c14b559f32161c7af424d85920932581cb5507122c0a359c2150676353a304c0e500ed09fe16b827e8c0f1764303876f0b9e41f430486b28c0f1fe437686070d11395e8018379211539568bc91049c9b39346eb4e4f9bb6393c0ce8e569c9b39540ce8e4ca223444450185a9140d446e50192d7131944462d885ad13fd29560288a548933011414484991a3933d667a80e08e4b1bfc39250fd805e104a09ec10d0279438636380e0a1af0dcc0df41f1839207c2868c21d0b22095a73cc1cb1cf1432e0ca848aa187320c0b950b785921d4284ec4e509ed42661eb84ab083d421e31f863d161542160f1914aa1070c0c1ac43cd858a0f32840d25f235541867b1831d1f31414e38d86c8a06f0144120823b0bde15ea812c68f0a95311607a8c44980330047e747398aae1ce2169c21d05a6095280ec4ad07c20c7a297c2d118ca14ba633c43d18cd3bf61ed922e879b3bf41e6501185b6096a568c63515a14036861868a9fe7475461a8b3e8edb1db43fc4ed3a0d24484769422d845a1b92709c5510eb61dbc709856a9fdb017c55e45098d1e14243344fe18c6643324efc5d90bc6277a725c6451c9642225fdd25b185e179c5fd4f8b84e200a20c7c1d3031d3dd603191829033024c04782b110313cbe25583d708391b0677386c1032520ce20385ef1ce110fe4198f2f09da10fa797d1a710913c968bc8a609e430dbc1b14eff82f646f276fc13325493b6617e835883e303b40f8913d00ed3ae6037806d0c5618741a14e7b8e560bf472086189a97352c03b4e139a6e08a412f82b28e5b155c038806f0e5938262f78d770b0137fe2038e709adb12a47044c9b815a326a467c5db119d34de2ed92ca881f17c42074d318bb6449a68fc5ed230d34760748d6c994b039c6524c078bde301a681c63524612ab63398aac99df193c80646a580ca1a92676c693232d33ae03291ea99d31124020807699a702247f64cd18a421a8a65cc3ed21e13206168906098fb34c45304c6b8bb2178c5fd44a1811e02542504c4b86de024404980cf01a231ac8e74c478ab210042bd4c2d86fe42b2615c62b0c3a0d0213bc043039609da60fc1e50739304632885a0981f1774292853e980f156c11b857c97af074c84f43098612427a25cc52b09712f5606e848101852f3601b818d20fd2f2e0eb8d0c976302140b64add85fa2b725cbc40b09450d6e12f817706b52d1e14183a6964b100426784de960f097c6264af58122024c82f4ae38d02070a423c8471eea384c1448f2e957b025455e4adf87020dfc50c4add86fe0d6256dcc7d01852b5634291b1037d2b360238c4a9597077484f4ac9806232e255ec3db006d2aee083813c956f0b5413f4aad806a00c484f90d101ba2a9e8fd80c288ff0f9c23f4a8f8a021382356c6ad061d) (q (ReplayFast.packedGroup 6 0x44ec8bd8dd507b202ec8ae8de08177001c6a98003086a395203ecddd000601ec6e582c123be001c6a9807d1026374c0028dd700e2129c6f08dd9012a315a03ec02b14a602ec0a34005800601ec6e582c1000e354c8ef8a53066611042548de1000a16140a68dcd01260b5c070806d1b8605f43ff807c82fb074462d8dd2829b01ec6e580071aa6000c16084a923be110400285851bc20ccc0a68afc80fb018c03e414d80f6372c109808b0952001c6a9844100060b048ef806300fa001c6a98441000601ec6e582c123be091c0e88c5c80f70cec00182e100f644046ef407b9ff2294c199913e8007373c03d80710662000c6ef8a53029a05f451680e082fb350c422414d85a2378203dc07b1bae0cc452987151bb205346e68093240e47cc6e5888300da370c0038d5302fa0c6416483bc82fb07240e8832c829b375c19880071aa61c546ec817d0eca053420e88931b960b1412784310632317618b8e7d1b85224e03d80031bbe294c6ed8de08e2b1c5420e488394a645d4903471580f6294c04a91f31b96375c1988de105a203840368dc308620dec6e644318952001c6a9914700c637441d88dd319120c740ac9143049d0ef689b8dd2854f0b4c8dd82b880f70cc46eb80071aa631746f08c75090a12c46ec817d0ece1afc03d803f1b920a9c1de8dd080f7110403d432d865a374a20ec4851bc10cc62c285f51bc1000e0038d530662161400183310046294c2c38de11bae0ad616882b486633744198841d01ae475a20ec0071aa601bc6e5806d228e374c16488128007000c6e543b38442095a198cde10046001c6a98a5305a203842588dd9096a375c0be87670d7e113c8a3800723a6354a196c3b71b8d001e1968ddf06620cb46ef91011bc20cb46ef802300d6294c168800701c10cc60809100865b37841968dd708ba1c544498ddc865b0cb46e790d11ce2370c87f8dc7228e413c135c4a9039210f42728331001e09aa198c43d06610e3622e85931a7a10c2196d0ff1b8e0cb46f090ff1b8e294c1c683291bae0ecc6ec432989620b4419443318392139420e432f895210dc4414003993e374418b832f06560cc41938dc30006374a72ad1df0fcd204e6e181d11025376e16d8591227d2bf657e8dd287bf12bc824402b9bba00ac1ef802514a60ccc8704c5b98b637721efca5301be0f7a6a1c58f1bc133ae6ec8585203933a66eb8a2d896a37821efc5351bb90cce6f08007896e3772001c1d100ca451c00180070d6a44ec3ae90e70276004c6f08a2d1bae12a438f81590b0a3b0a003d14718ba33a46ea83df00ee10d4220844f1bae377c2c9842e800707440038003007e04ec6e486e921761d9c2c2871f066532266e981d11b86072c0a88dc6871b12d452982d10652006c011838d1bbd2b2e0768076883b33ac20e489380420e346e790d121fe371c07983e11bb202341ec8dd507c600cc529849d1caa129c6448ddb0a7a111426288930ee61d4412681c9038e374c6e18dc518aa051c6a18acaa28f03c407a914698c310dc63051df81e603bc8a3cdc721fe354a7fcc5911bc1351e1f184de94a734ac6f0469d83c2051a2ccc2151a8d1296802862e86770b6c6f043338666375a08dc33b028e046408d43338b323782196c01b012a03140118dd91bbe021422e83b31bad0ca6035810101c109360e582c30ea1056604582c7222502ee1268159017605446e8415982b23742126c15500da12a42538dd71bb2378404a83e1203a1b347fc86510b32020452940bb82ea0cbc6e58d53062e02ec2528ddb18ba05d41998329065a374c254844d1bae474c94886b50b0a43941264247848e1a748e94ff9894a02542548dd71bba37841f090590106315a6a2c3df1a890ece8a380f500d2129c046806b1ff2373c86883b32226072c0e38dd31bba37140488de11932315a7fcc06b020237747fc81cb038e374c6e2919b8122315c6f04ff999263fe4080904f01ea01a4253808d0a7a319c3b987790ea21bfc15e91e903e90ece1d981c91ce2370a1d9d0d100d2023425380f50ea21dcc1eb910f083e161464480f5094e376c6338ff908c631f41d98de0a1a30af415f82c11b9a372c8688de0a28f10f4827513787623742880c6031b9d43fe0b18dd0a1f312bc89b50c788ae31f2133c08b04cd413e6ed8c8982d23742006c001001a3222409c8131b8539f673e8dd09d8742f46e64e7d82a2371c0e38d3b1b8939c60aa8dd099ef33dc76c40a186ea02840e14d1b89b6336468d4b53886e11046d64b518a7a3be2581c53d1de12bc68ef8bae95bf2b7c580838916a52b7e1c0837f15dd28ae581838106fe2bc250dcadf14360e245154aff95fe0e245a84e4986da392272ac49109123762728c1c909ca04fa727c0e5218d09ae1358ceb00261072724c36703ba0d8270ec1fb0a8d37f65448a23045e2ce26fdc37f07022bb252dc38114b5258e4bd8963137937ce0808c7d80a602123b0c5dd0ec11476117851c8047008c63e8e1c9be317e44934c7d98fa37cc011801b005a169c11d91011be220c263ec5a70bde37ec2828c7c9bf720c46f9c5b7004537c620392168217042c7274d0f880e343c8784c7d880e034c0178e71063e119a618c4fd19f5211e3188c309073395466248278a42231a410c633228d20762f8902e9033147c91b48058bca39f2335c52724c5) (ReplayFast.packedGroup 6 0x3a0c174c2e9042a451c12b86fb0a6e390e06f80db0a591bee8a386fb042a284c76046fb842a451c12b80d1190e020c64590fd00a21706035814b0b810ba610a914704ae03446438083191643f4028806b1d2a0ba42e0c14322be00da174d14700a2085474a82410ac2095c15e8a1314de42f437d838d21fa10d4742823b0502170475582e91c8a03cc3ac86ff03ea072c75845c1a21a3a6c74b8e431d223a642e080f50396012c04583d30ea2465a755c3a51d613a168a3821514263aa40b18e849c8b39147568eab00960f4c1fb4e95842a451c12b82bd142629bc85e86fb071a056c0a5815f1d4639fc8a58ea1074a3a528a5c4a900d23ac407a81cb03ea1be43a8808b1d25451e0288de6a013402415b514384020f7a741d0fd042a37a602882410aae40da08fc629023d379e10a90e29027379c40984911bd11b2636286c9221e1c8c20f84c51d6e14f4741513f8be2128a89bc4e51f3144be0eb820a924f08544938240a21b01940348e9a9fc712a42538fe2a20309ac7c750ff92ea0b944e150fd80a208542038240a1cb0a0463d4ec780a20902740c54b03b2151273cc057048139de292929e85d30e9417441d19cee07340e481d11d8d39de73b81c7039e3a0273bce791ced0cee19d836898c33184654cca919193a2e0498e8a801b0034042411380d6013c08950e187322efc68647cf8f9e41a2868d0d117ee17ac53d50d18bd2179c52c4d119a2229ec2ef8c2ea15f12c48aa50a18bc61f8a84ac3e50b49424e280908aa11b422c3148d1ea1070dd447a50658a0a345280ac17b1ff121c63198870877b1a0c1de43598e761e3c1ac86172029416e3189208a0a70f6426c484586fe2112827c0ff04d1406e00d90fca00f0d440b749138d02152c0f488388497092c1d4487b8bb2262a2d1c17b0b4645fa422c17b0a462112392c91310f50ba60e580f305d21c940fa491386fe0e24489407581ca01d2672c3a90e921d2c39587d519c9047e08f87a89ff30de48414fe183de29827ecc6031e093dd656c890d03de2a8a164d1f7174d0b1e16482c71eb53c0e11490929d87066c530411982321a723f4c7e9031e151a759c3892111139e26484e69cfb04b409a803681cf071c0734e718bca48f23b6c5a90ed909ae07a826a9cab17642e840e98a4203a20c5c5610315028e2b080a284671a441194431869a10c2630c4a918c10ca604a83289897023c8ff460980761822017c02f1895378634791888ecb06dc3b24ddf8c36188c2fa85a1096a419c85a80c290ff18d443f4bcd86de2f326eec5db225d376e31a920a9bb319348cc4ced8a0233b26ebc5df2545293e31a8a4e9897006c6254d4787b2351a6eac6cd093d36ae07d8cb288a303ec2284d8b80b64232073c0e71b1504f60e6813c990b02ec2a543b980b20f6c24b8412875f0ebc1dc868485af0b5c6654b538c3e321218cc319087a2d4a18cc319088a11346d5431986323f626e9c4ff0d1e15126e8c137025e1ea216cc2d904b533ee2828cfa9b9f4a1c28a4d498a0e35249744a7794ee00a26e6c507214129de2f891508f3b1e7453b4dcb8c9a47e48b691e505b638026e4c5270d45371e23789eb08d937163b3832e9b870d340224db383de20e26a9c55722da44342cd4d4384a2089a69ec20119d5341e1728ce899d713fc8124ce98c860dfc2aa91ac98bf452c62f84da99bb0fe426c4c89826605d2521c50119b11c1e291817b0f6d1c060908a428d37155c68f43018c6242ba119c64d1a0d07162f88cd482470de4841819b19b901162de8f02802b083c0338289008a021c3838015224a1c0434d81c51a3a08cc18085290bc6048c5384c758bb617a451d4c5d813214a480d82928edb153c901876d0b15099e290826698b70b641b04c4f8c9e3b7257ec34106860b641d943cd84260f3257dc5750b891e8e8c087a294a718fc3adc6312315027602383f320a602722b5c6350dda19dc3ad87310ad528b62f4822f0f4a1cac2b5d1a70ad522661bf91728377070c0dd836f1069224e0e481f290030bf440048838b224042422d0950fea1cec3c7900706b1204e6f38eb287cb0f9482c47ff986a448469847f1818a033c105479b822206423b2c0fb0e2b015405846eb911e2bea28cc5b10fe1143e2ed8fe0895b18d481944318a1e193c337441d828a0c148fe43df86ea06f21e4c5f105620aec1b6869f093d0ef6251849f07b647ea19dcc4f06c10cce04a84af20b50cc61b583c886130c14184432d8c3e18b41a0431996a611246d9426788e634cc28c400580de0012127c61f214d091e130823482fb12fc58d414d8be200a205dc67f093501f62f8889880f70b74832402b892e1e6a001c00319323782006c0cb04a9001e2a083de800b08546a24003800a375c516800d000a375c03880031b8607440e68dd31b8a466c6ee4003800a375c038807b1b9600ac5298147062e000c35a90e50dd63734049817c800700146eb80071aa6000c8ef917b23a6375421a8c3c801b01f40028dd7000601ec6e582c1000e354c8ef80bb1baa01042248f75001a023467540bb829a3734049807d000a375c038800300f6372c16080071aa6477c0318a5307b202ec889808d1bb212b40bec0e105ae378205dc0051bae02ec82c800519d1053603e80051bae000c03d8dcb0582001c6a991df00c6022c13391130b0a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x35c19e8b5306ee136484888070752101c44d874f115a14a42f3867681af0044432806b00da20bc2858173003207a40908829242221d2008c01100d601b4417850b02e607a441483e700de0f7442f833d16a608941bb84d924ee092c203886b0b5621a2008c3e70c7a01ac036882f0a1605cc0f48019024200446db848f01ae3ee2247c06d1d49035e41481e901ae01bc038806b09ca36747b180f10649035e038806d19ca44dc7504011905220bc00880d701aa01bc0368377073e0e741d48b5324ee1d2c26c87d5080e444432b43e7905e0044036806b0a0a00640b9812103d222c4008886d10520f742fe8879110a01bc036833d24ee0ddc3e788d887bb20a406b80d5062e0e041cf806d07ba3a842728f9a802301bc036801116a63ae494c82248023004441743dd80e201bc036848e81b319343364011903e20a400885bd01ae03541cf80d90bf60e047d0401187ce035c06a839f105200441ee448fa0c23ab21eec48f00e201bc439889507021cb41ee8b55112d123e8c2801110e6225c2d483dc87cf32c421f43dd80de01b489e43d1826605b21cbc54f0b5215a21c6c05d24e10ce664e8bed1a750cd631e863f10e9006603580188623130c2608b5a86133cd43338f3e85d317b42058d78857f16fc2038503157e19a214ec64f1b990a6607f816518fa138213bc61f0a06429a132c55b042a15f211fd1a91309044e08983968327180c7c9416990060e6c8a7413f812243d2089c3110346066c6f640e381d603dc70d40c19c5a068c78840bf817e16c442c40bf9076274a006c051042a0ba404280cb019a426c006838d187a37a2006c05105d2021400680cd0b11003610a805105d2003404280cb2136161407180cd0192413c7648927017e16640608169027e064c6f581131d69064e254843d04d61394210910f0eee064c18484c4832713b429b852d1c06044c7ee413f85d23b2471d805105d20214065909b042a003449380c102d204fc75d416989da01441748215001a02142cc80c50b8104fe174904f1e4601441748ec9042a003404280cb2136249c2cc8317032639cc0af8fb2818304fc060815f02c23eb2060c13f05d23b240608e3902d23892060c13f05d2413c791813f018201441748ec9042a003404280cb2136249c2cc83171ce6064e50986c0827f01441748215001a0214065909b124e1664060805105d20214065909b042a00342c2904f1d9204fc11f832f0ec6415c0c9815f02c238a20c9c3170006064c702423f827e0ba47648e3502d2388a09fc21505d20144006904f010a038c065909b0b0a02fc0608317010e044c09f816102d208fc3638f1a847f12a40e486a5020e399209fc4a9062e3c640e486a5020e39ac0af8fa682270cbc089875f0ac2449411f82811919030602882e9010a032c84d8215001a249c0608c2b0b0a3b2412085610aee37ac75a81138922011c21b83d3065e461c1fa40c1a1ca030475b81691d45030617486cb209e3b24359814b02aa055c42a8e6f1c723f2478f81a304ed02fe17486cb017e37d402880850196426c0358215001a249c2c68c7b053a0a648e486511d9240240628305094902fe63d80bf00a20ba404280cb2136085400689270b0a0c5c82780c1027e044c7948161048239642bb81071e3a099409d411385d23b240288085042a003414080cb21361614089815f02c23ef2089c317048215dc0898ca7032638dc132cdc50dd1044e0018e6d19520cba060c2e90d96030474f81551f09030602882e9010a032c84d8215001a249c15f91c90502030416186e102261acc0aa8fa082270ce402882e9010a032c84d80c5042a0034493858d0ca21614071904f1d9237ac758843d04ca0cd4893816f02260f9c1e883dd1d7a204c364848f1d691b860ab81691d510ce675f86b31fa10afe140805105d2085400683170d96413c7648339057e1b84615c15502ae3ef215fcc2b057e3dec70c8f0102c2329c7304c2b9f26387c7828161194e398a370c2e90d961b8219cc05105d20214065909b042a00342c286cb027e0ce4370ce93057e3a7a19cc05105d20214065909b0b1a08540068651018a1b2c03586b306721b84252413f818202fc18b84e5027e1ba43b3843d08410ba6028821518560ba415e90e3213537d67c782bf1ef1379e043808d1be90f9e04a862f07ce044a23fc4af08fd284e7ed84911c750c2678e84911c090ba61748c2b00a208548718c8685d33a0c615838d1d0a057c755815b05d2014410a8de7217a095c5378a1301b63a547de831702be394408883090676427a728c0f70272074476d8e5109523eca728c0650d4a444c08690fb1dda39447664edb8116022476d4e959d2a3e4a741cc2b00a2085487190ba98573a140af82e9027243f410a8e83190e29bc6154e2b9e1e38ac0ce8ee09d8305ec3934eab82c23a16174813921fa08547428c8704ae29bc0658eab191605a46154eaba1fa138274dc36d06c1027e253848d098a467c04f48df85ca237a74cc4fd09c13a5e80284de9d2b44047824e9189ca3e32742c21500a2438c7414c619f9613947e746fb89ca3182174d0fd042a0ba437d8de9042a01440358c8704ae050c12080d119ce40da37dc2e921fa085437d8c8714de3a140af8c2a9d0b0ba437d8c87042a29bc87e8c2b02d240dc722c62909b930ae61590368df7) (ReplayFast.packedGroup 6 0x109c85a86e10f310cae1b485570ca2008c2d38ab90bde301c867857b188e102c2988bc1001a120c1954b81996a354a564c5570ca2008c2d3857d242e19ec208840117a2201a55ccbc90b4e0da45c08bcd01be332c06e85790bda1a0c2eb85570ca22b24858853104a2471c11d805709c213b455c88bf250a16dc4364bcda162094a55ccd2f15712f261b485a7242e10041b48b810b4e485c33d85570ca2008c29882511783155c208880684a7155c328853120b2094c6f84bbf8aae1944132806b096a45b25c0c3690b4e47942ab857b00be194411d90b117012ed640f916090cb037425b854510ca15222c1c01d082220842c14b8184ca14c25afc5230a522f92410c5a7188e008c2bd86290c4618744104b5d9c7e3bbc0ce8f2696b7101c84b4b5586920e440a2833c94df008c2d38a6f0286200a5a4c9c709e2272a5a3d265056d29be3158a6e8b07008c2d385830afa10444014a6f8c3a0d0c5378340962b008c2d38c4708160ba42bd855b103d29be1328a6e961b033406e820a95a30dfc91b4abf8bce176c5fc43b3865a0eca4eec52513b905ae0b5816f09be141463e4abd833e3bba55cc02918d9201e2dd880695631024237804f09c11e663cc833e8657030c19583209557296c26d84d907fa207a52dc4cf0b76207c20684e08abb157c2ae48158c52205426d455d8c52157440f84da942719442988c11141f133c82949ad856639e415b435786ae136a410c82109bd211e1008c8886d316c41b4479d8a3e1e72112c1330449168e29185a286d30da45078653091e02fa198c38f066121162918ec086d3279c50989bd11de27c42918845135a0c14555884706ee0da2423c631124e48da1b4c1770c6245941b4896f04be249c172867714b6211a555c5230619296e38e819d051d292e2f18cd09427194c05f8631253627c44ed85e30a421cba507c9f91426194c05f8a0f0a4a4a6c4ed4a158c622852520c4f113cd28568e285ff0e09284e4fc88ef0a4e283e493896d8a7e279a49fc6510b3a304421485f8924f176450048fb925614a45ba48d9922a14a458448c38aa6262a45cc8fb0a5228fa458ca41017e27d458887d1201e30d2456c9f51af61f421acc389211205ec1ac87f491470dd444bc0ad037d20be4518bd3162a2d7c31985e1105e24fc44b8bc8905f228c5e985e1162a20bc5e48b5f0c660e2432291a3179e21263498828905f228c5e488a317022ae45af8bd30bc218cc58a83890c8a04cc5e083130d160b2c5dc87fd045220bc3a78848841308248f048a3817e269c79b899291372d742928b5a912f05ec2918896871b0e340568854912f1f8c8969162912b296c57b8a5b07122d221a3c117068d22162908bb48f3b13c43ce48798b76136a43ac261197d21ce48a8523161921b643685290a4e2ed2436c93d0a4a24ea435c0cb207d21a60cf87bc90cb1404105485589b6134445f4413882612342448e2288273e942488e2687bb21544be438d89b6138426884cf08260e3402c83dc90c718d4813485fa4da43ac1148121109121661f68e4115a121561178964871b0e3420948499a5a49cc05c484395621494555482f905e2ae22c4c3750b110c6e18d82b2907f18a43169094905f08bc52548298a0225b2008c0111d2d208e0088e8a827f004409f411f8022047a410c0111b15207e0088e7c90370044870481580223742199c01106651ea600887a8902700446a2480d80223fb203dc01100f5201e0088a0e9007004467347df8022472a3e7c01119e91d7e0088c808e9700445e6468780221a1a396c01115791ba600888c28dc3004450a46c980222efa360c01120fd1af600887de8d67004488b46a58022481a2fdc0111aa117060088c5681c300440704037802200da2ddc011200916ae0f783448b3311cc410437986f240ca2c6c3790cd516262f880ad0571129635785e11c26181205bc0b72206015426f443f8f8239c21f3c2e512c90f765eb81c2866b00440478037200a218a063c03104e62f5a036c103208501ae12888b8802301ac008834f00d60f9c21f406b887e01ac2d3884900da00441a4882f10360cd440f84a505f6048425d406b90920f74008843f00d645041a4882f0242206c40f863f05f6031c41f85b1097514662f38cd08a2717641f4450989121452252c0110a164502247c693041224421f3c50d00d501b6280806b802201b4035820902e5035e83784ff1b2501c62f7902e80df3f5c7b785871f9900961bc8b4720050046008807100d600941a6882f00de035c1ee8849107e210c2f085c30a261af21eec505105d035e417807100d61414203846880df20bc012865100de16ec8b8406f907e0044012834d10921464012882900de01b41bb9177060a0dfc4114025804a20ba06acc611d5d031e038806b0a0a437a012c02500220d4413a843e804b004406b884307ba00440ae80d5018e082c8b0862d103e07a40b38d1518623a641f6861f004a06441a885090b4e0f9c3a487a5091e47744068869114614a494a448f8bc2178c45143e790520d141d4837706f220548b2882287bb01b40358505026605b4100843e844b14140dd8cd881af0d442de918481730dd405685f10575006605c80768023004441780d5018e01b40358505003205cc099820a802320a41f38631105e01bc036806b0a1605cc0f482010022)) (q (ReplayFast.packedGroup 6 0x944d74a5f8bc2280247dc99d12be154c4bb48e3933623ec4714a5d845204846bb4a5591ca486c4da4a51898e43c2524c2b924520aea097cd771a3e04dc0978e4d100529068e8872d00f923ee29383e8904326f44b191e68bff020431888210e0a23ec2ff855310b128fe53984bd14ad28e61818a92946f2a849378a36944f176c52885512426287e11483ed09d128768788681196e43e41754a13913e245c668891890b324046e48a8888d7176c318885908d61a8a4eac5bb04e6459a4b6c42f07c613624abc6352435211e280884689cf190c27348f981ea23e21cbc5e1072d0ffe2ac83fe866f02246f34119866e046231dc4cf0c75255628f8dce929b18d473d494b8c661a8a493c063215524760318d4a8237078408d49158b72372a126c0f30499243641a8d1a91f312a463347df9fde1f7a474c7a50c62154c2a88d31143e28641f6863d1cf523660408b430aa6289a468c5e10bb22d0a274c58909d2326a45ec2fb1bad216632d87d30e561e942a888591a6120fe48f92e7129920ce30f883e902b1b3424d47358d9e3432383c91d0a462cc2306c9350a462e6a2ffc8f90a4e288a2f9c2851c9d16de291852917cd125624a86930a522fba2d8c6310d461d6c3c5860d0c7a18fc2b48b288b5b336484b88150c3e115c2d0457f82660f7a29fc7350d11026612f8366810315fc04085b100d62672040c57f0c7e16c404c853f01024a6c61f85ad0b6e4bac96145b795b22fac45e8c128b5b15fc29f85b10b6d14fe04c806b0ca613f40408133040214fa2bfc08116b602622b7c67f0d020aca29fc5f3200e317c0f18e1c8687132438340818a7e020404c86530b4e0d0c694453f8a7e169c04080990ade16c41a188f08adf13f42018d1508de119c833815b190914fe04080990b6201ac31885a7068626744938a0111de488c2b788d90fc61c2409084c713b61e343b88e9913e20fb42399283202d0d0e27e8d0f1862101c33f846f02b6152a040c081131617641a189151216261429f89808687349c040c5ad013201ac2d383430bfe24542c1808112190d0e2ff85a70132101c2ab857f045211ec419910911d20264203806b0b4e23441a1899a91a3026467d81210c62376c18a84f120ea275452589e28bff01ac04c85b111a2252c2ff88d91339252e03580990b62234461f896d13f124562f68b1491d311ec47448d191a22552486c4070686267a474c90d11d21484475490d8a52148c4eb43438c6219dc68c82fb0e6213b41a1830e91a32344486852715b1234647d85051a2a04846c388d1129523ee59c85271239236668c84ed11b2488a478c8ef0a52276a46cc1211a2923462938523182522e62dd88b18a0a136c2828cdd103d226e372926d15dd221648b85dd123d21b69258aa08e5f1cbc29385291635210e73b89d90a4e23a2410c821144a176c51348218bbe17a45a1473d98ea28e45d6472f922e149448d4693892a255a2dbca4113f1160e5af88f081330264468457986ea297a129c40b04a50da65a382b28133008c2db80990af217bc2d38c070aae433c623911d0b762ed41148f3106d2284a07dc0fb056d0da65a4924a86bb194c45840998b6e01ac32988b106ba160c04c435d8b6e194c03585a7116244141b48a4881330d742db85a700d6194c4589105210e026439788b911f60b942aa40998b6e01ac01185a70ca622c4882835d210e20843188b13143a2bdc48a88d916121a4c17291cf01321bb41bb8c5d09da10ac1148a5d051e4794208840104be098434187df15c91a4e50e880515ed0d761ae85b700d6194c458858310d90da61b4888517850d762db85a700d6194c45891050d2621b4014889b147e210c17d863f06e601ac09981ff037a070c52a81771a763b241ae816d19b61cf2349c5b7104229243498a3f0c7e21b496184ed20f5292651f863f0b6e2922436cced10d929762ab85a7242e138426c91c721622972397c5b70c622084397486d947e18fc2db85a700d6194c458910510da29264108b49258528fe2db8a1290af215c51f85dd1491215e2ef85eb176d160e2ab80230b4e140442b8a43188e47942c1861f0dd2085429848578a02215a50ac17b2291227e2948523163115561c08555113d284e0358992904317642f28a488af3194c05f446b9542149454d43ff87fe48b2213d0bd1571016e02b805b03850da6292851f0b6e2eca1a1c22917990cae2938a1484a7169c2f682e920fa04bc410424f8a4a2f12040c5d90bc62fe2035c3690b4e0cac03588d11862101c27e90f1179a093c316846f001a052c0af834280d70da419585010aae008c2d382530cfe15e467d840721e204d4040862d0b7611ac03584271a56057480985488af317bc2ab85a71592284c2bc91c709c1094e01185a71bfe311c2c18253177e29be2dd8bb494ab16dc4b289d104c2269a49fd1e50cfe485c2a58b810a91109e328825100d624fc16e833e8657109c19588d106d229540af8cfa94ab109c5e4832b11a20da400684070a0a29bc12790a914aa33ec0a58b52979b15fc31484d8884f0da419588d1080e169c2134bc986d2169c19588d1080e15fc314850509b12f0606f831e94df169c2f7823914de15ea55cc257059a0aca468c5b711a10cae1b4832b080e169c04084278a0a11ba040c5a70aae15fc3288023010200348b6859d0852) (q (ReplayFast.packedGroup 6 0x1cbc5ad8245163612fc58742458a4a130c5844123810200940918245163613c458b42458bba0c02091c081004a028c09183e90cb6177444287db15f22c6c3c481ef1a022c62091cb5b1ff6144a051c0250146291459d40a3804a1e0c2ed85dd1639009612280a30c7e02044c5865705f612ec3e981210e5649b41148d7701460204091863f0cae1f5401282450c620b242db883e8247048c01282450ca60a2e28088208247048c8848954804b0a2c0518123131618fc04086570fa61cac3ee874f0e7600944e0428b8146048c4c5863f0102195c3e9872b24da08a417d84bb02420914014828b1aee1252145c0a3024609144c5863f0102195c17d84bb02421f4c395926d045200a425e89550a3217ac1458d77010248048ca89488a33175c6bb88ad147e215a25ecba71aee2e3467d84bd16fd091631f82450102048c051898b05f61ac425d81210b5614642a9895b0a02138460d83ed0a462ef42d8455385f6020431f84bb0242195c3e986310aa623fc280916109c229ac26383ed0a461f2c2b285b08a331464040863f0cae1f5450080810c62154c0c58a5714d6499c66845ab8146048c122898b0a320bec040863f0976048432b87dd0e9e255c014860112b629e42d58c248c0302042a98a7320ca485228cc63f0102195c3e9872b0e761f743a78024848b028c1228bac89db0e2483442458146048c51d808111850686049808f2181048e28c80a31316048c17d863f010224b427684bb14ba492a091c0a30c1a14644e0863f0102195c3e887330fa61cec4c582fb0976048435882290ca618c483288f30c0214048b084e1098e0fb420687cb048a20bc0d087c30aca302c5b884f30245068629181a11ff22db2122c62d06da2bd412246018c7e02048f589550bc2180461245198d2618fc42f80810cae1f4c39580a3131643ac09086b104520bec30687d10e661cec3ea86310a02458427083ed0a32104441f85b714a6229c2f1824517ce40545b2483f9292292c4a845198c7e020432b87d50c6214642db8c3f0f8702042d845199292256c28c89508d271a4c42f80a30c1a18fc04085e312922fbc300c60123291a4e04080a313161ac4114863f0cae1f4c39590eb02421a4c2f788ad107e1f0c5f7483f90be0204051863f0cae18343e8900f107e14a452948ad8a0a101c72285808d2718340518c3f0c7e020432b87d50d2625245f78bf50a4e252a349c9550a521a4a42fc60d014618fc49b8b8d0bc60204294875a8c1b028c31f8081115a195c3e987dd0e561d3c306885f1315183630682c9125e183645680a312ae17bc31f80810cae1f743a787d1201e1f4c39d87d506ea262c3588229227224d42f186530c6233448f7860c92af028c3fd8c3f12ab02045294935a5ce2f72456c0a3115a2e9c16480a3115a2e9c497c65307e122b605184c1115a2e32495cd77081647b445ec239002122b6051929b09862dfa436c6570fa6428c3d2886c814307f4050486d8aa2408c50f91e681330be404c48218bda24b4164840b06a2208427040a3810222b405148299d92324c15d48219052128a306c5ef0d2a40ba1f8c13307e211aa1aec13306da2bd41ae881e8147183441080a30ca60d4404088bd0a0218fc31886570fa621b4495892f09e626da497ca550bda102c251914f209924ae45e85010c7e195c3e9886d125a24ac2798a9d125e255c5c1492d9c9a47b452d908a925718fc32b87d50fa618c42ec892b125a486c2918b84925b24b46688930925717645f048bd99f6048431f86570fa61cac2ec89550eb521b63958a99125649b44ab8229211a2dd239ed01d08d118661b6835c8c1b2084051860c8ad315442b48a4d0c311836040873d0c7e1404436812109c20fb48118b9516fa183427991ce90db18fc32b87d30e5618c455090eb0bb6241449a87048e7b18fc04086570fa61cac2808631117a0484436873d0e0a25568758905126b148c54f48bd8cae1f4c83284e107da408c551893512ae2e22436c63f0cae1f4c395812110da2a841b68a39135d21b631f86570fa61cac2808121026a2a8481189af07da0bec51c84d910c20d742dd48418bb21c12410c0a301022082414cc6321de453c34c482192662942285c5d90eb50d76185827320be39243cd40a381460d74164c2c909d31a04414435d8102028c099865307e211ac45e84e909e60d72274c63f0266194c1f8846b0caa1f4c3d2882088d708041ba81c3014e34b4521850122690fc6100850b200e34ec0de86810a950b2610081330a0233ec0de84e11a7610445dd8bb0830b061436b40a38c7e02040518ffd1082483a051c0810c7e289c051813305922dec1f88d77045221b21f8c4bf170d0b26040863f0caa1f4c3c781330592102c2f68d7725c208a4263924b12aa2a7a164c4c316ee303c5ba40a3810218fc32a87d321461cac3d28a2701462dec5d182c90aa234c48f383f107da08a45c384e9146d028e040863f144e11ac26180a288d711ac5c48c0f172911ae31f86550faa11aa513d0391083425c1f687a50f1e34c494d8b5b17122e8c5ca88411735028e04086550fa6428c329882f16fa289c0514a338b62331c82d48bd953a28cc45e8b94954343ac5514a518bb2294a122c5bb0c5a2754139824524423a6a51cc2fb147126be32b87d30c62154481187cb07da2942012d26d12e6) (ReplayFast.packedGroup 6 0x3ee07d83688437086c11149438a0229bc2dd840109b124de099840b151d11ae40a846a926b1b3c3cd916090af193c0ba42e985d2156c86c42e987fe207c17448218c6a261a2d2c2ef0b49201e94d84e910ad169605f85c91e850cfe8a786a685eb4a6c97141758d1e402a0a2c29d0a0e193c33785c50aba1a0433c867f1dba4b6c270862d09a2133c410814502ea007c1288c39067e16941ce880718da028417a910682eb134431685bb1026016402982bb057201b40ba492f8c82190c4f4491f931608bc4b943b38c9e0ecc19e491b82f63b6248cd14d0905245e0d982b68f471e8c1cb49118c66178447d46e994161ba4206813709c1161e2f4858686630c141c791b1066123fe1728cac8b0f08bc2c348fb8c8e29f2479d121072d23a68b384d88447088c07e48a7845e18cc45348e39d92128a410c82102e12366139802688cf077c29a439b88ce0e6a050c1330141169606f82dd0b492346927898a91870e3c6fb485789fa425c0998856917f080448848bd8a0a04cc42a40a9815245a2456d29b0309229e35191290b0d227e30d8684911f00d48f84701a2fe1c0476c48858a0a296c45842eb88060bac27e90f11d32152c87c90ef0939028e0518527256d1f76393819b10711f4e3e987dd0e561cec3a7824490cb102427043078bc2178c56042bf8abe0c1a091c51f024509de13b82be8657190c19545ad8a0a16b23f4c64324710e360668864866b0dd41c6405580aa0cd214cc15b0531044608887e890e70bec17e898e90db0204862485f82be138242dc3771e41216616e83ca90af080411681c2813f03ac04f473781be1cda03cc373069201e21d8c0c307620c822d2d0590b49201e3398273100d0c1e1838d428af31b2437485bb006e135c2bc47a798fa021409a84e080eb1e9c03a483f8b6e225420d8a2a892714a4249482f82ea05c40ea8146904331f407f816e868f0d1c8b2480da17a49023f7c94f16d60d6459647db981a307461780e917ed1f662ec8a5e8f3b1e7431747d18126023c06280d124651f0e8ed85ba8f3b089c2dd478982c6152a315c78918e1047e315811e88cf407423347898a3e14944eb478385ca25823adc5e50bc62962059c8bf016641da2acc5e50f8911ae2ac846a8e7b17647a74733978e1a8a397c01f015d1c1e31987ee8dd711cc67c46b1898612fc4a146a78e7a126a059c05901651a4e6fd8afe8cb717a48d1465781b609e431e4653a0da39c231fc361073e18f61b081dd20bd18e626d861f1f29142e2858d5c8c63075462f460d94521a62300c60107120e045a5460195ce0dfc57c40b3917e02cc064909e8bff037c91a45b78dd60e244478b4c8b63369c2208fca81fb03f415945199fea14622d5c68f0cd9161e319924c89030f0c86b43ef8cf6030c1f784808acb27244e289cb0a9a27422a9c1c70392122c85f84e2888f154c22584468ab311242208f888aa7111c222844d1b5d113e26184bf13b1111e2278447089236f228ccbb909822f3a285c44d088238e21f4c3e90a1513ce2798d8481b31a4406c45139eda161c7d9450b9f5a11046cf44f388823d8a227cfdf089e36b225ecd8108823d4a143cf2d1c1e0a1c7ad44818946120214ac29510b512ee16e9156892b00f401d800288d7363c21b8d9087e31a9c21b86a886fb0df465043e9889a10f46ce419383263fc21bed19d1fcd0c0606f912a8593025424e428b85ca259a008c0111aed08b685c80578d8e151a008ce4d081617b459284a300ae00448f680af019a47ec8384185826611aa091c5230a42250a051c8ed0a4627ba03ec0b9220e474403e82170126017c1ed880d0e96489a012c22d030a00940518123123e194c164852905162c82164c185045a194c1458783004a028c2f18b20848b2b74761917e845b00940518123123e020431889f50faa23443518523166906160518025160a048c48f8b3d165607bc3ce8b348247048c16480a3004a048c32983f111b2262a091c0a3004a048c5908b3d2536130c5894123804a028c2608b3c8147048c01280a30592194c2808821048a227c48b85211231048e0c28123004a1c1c01280a3030a0204594863d0cae1f643578b010ca60fc47388a24830b009404088fb0c72020401281230146140432983f1030a17c42a886750cae408c80f87d30fb21f441f6822909c2136431684cf06ba08b450e887306fa13cc1a8830086fb2a144a68ae88603478c7dd422d8be212920c2c12301460094040863113ea1f4c3ea87a51a620fb433a850109c204cc5094123804a0204051850111a21d6c31e8a331509028e12280a3004a0fa40c2824501460204012865b0fa61cac33a8631024608b425d85270a3e2462130ce4d1aee347c0968135100508b609980291aee08a4116851f15121b94576422d950e1b9457541239c9a102c3e9872b0faa47b48ea8123103e04842ac8d1f04520c5442c4185848a028c01283e90602091401280810cb61f4c3e887d50bfe00a41168199030a1252116c6750a3e4b146fe8a10830b1cec39584bd151628945779245229208b41308109189a049c1be8184897b23a45434495960223a45404301848a028c012808106020fa61f484950977246c2918b2e892b147c293891907d34a6c7fd43018cea238c33a863910da4b12122c0810c72142a091c8bd1c11028e01280a30246)))) (q (q (ReplayFast.packedGroup 6 0x128a227d1ed0446424a21fc4730c0d02e66968c21017110c68bf8a5d0dc90fbe0f4870087bb0dfc05683dd0e921cac39d917f228a3b621eeca61235a07a41708897017205dc78143c98c8a0e248d143bd8a3e1c24657877b03d240021c6c6351ca61854538434b93ce35844fc834b11de149c3fa87d9252a261a1a5c9f9069613044ed434b93f24a6c26189cc8677160433d862e866321b43df43238702264a18ed03b1f6a027c716423b86562d5a0cec19d1c59016e02d823a826f04dc2dd427fa5ae280a12ac25500420c8c3398033006a0c7419885f51bbe12ec2c7827f01850cc601083230e190c7612a8021064600cc01a8d4f0186419c13fc72d07e109560108323006a095413f88830e1909fe190867d0cf219cc01980350b9a1c3425d827f1a56326423b80c30d2e4294465889509160b441e5835502a22b9418e84e284ab09546ef870c84ab095416d870c864719cc7648085019a41ac1f742df8bc6093a141c1e50bf5089e3268f7083cf193c348834b0662423a0e9c5570b7219342988e0101be0b6c82c91f8828b271c08dcf251131031e516843e80db191429f83228037236c63440058a0e031c00287cf003607a408d86e30b7a48c433f868109c210c442a84090f5e22e4421814500da085c07d41458a56499c0f386330732269411e8f510fae258a08dc0050a5613440638bd70a0e1f3c00d81e9099e18b431486250c3e046c19a8b0d10d60f942ea8145067605440b181d315be16c437341d3961a1ebc14081e90c66074c11482b105a637641e4844f0fe1074e3d7852b10d617540e9904f044e16c47348da71c6221a47724227912a1c9434985b709de391c55e850a828b0d340a241d39cba3d047058f511daa3d5407b8087039e0b0c624806909522e9208dc0050a56031c3e7823d02360e640f381d307ba22547a841e787320bbc2958adf097a3e1a0e9c11b0676058c3e7823d0a0e0bbc002852b018e07a430f81d30d061a0433484e10b4e0fb416f849f1baa11c4141838d0f6a247a0e9c15102c608f417784d117ae141c0f4862d0c4a187c42a8b0d10d60f9418c82df090e09ec2fc85f303cd046e3e780c7000a141c31686250c3e0d3414e81d30d020a6442a8b0d07ca0fa2063c0050a0e1f3c00d84d10c5a18a4312861f018e0d3414e80450d020a640a28171047a046a0e9c23d05de14ac7c08f4907ba12f208dc9210052046c58682270cad031e00285070036133c268862d0c52031c1de836d12ae074c0c8857101be18fc1398aab0d0e18a430f84290b7a166a343c0050acb113c2b245718d0e37647c58c5a877b031c0028507099e18b43148029161a21ac6ec86d90c7e1a0437184e1077a00143e781e905bf0fb422782de871b0e3425ec94b13790e366ca844d1f210b7e11e82ef24ce14ac37383dd0ae2180c7a040c780361f3c00285070c5a189430f82df018e0e3425e40c7899e18b4371868109c210242dd8d2b0f9a1cd468687df018e00a225ec1e9097a1b9c3f8c7f1138a179c41c8b0f049e2c2a3f8cb7516ee2dec2f3824e8dcf2c4441c8b7c897b18cc31a8ab285bf001416f862d0c4a187c1c6d2971a56326424f814d04150cee28384d1053220ba16fc005089d0a0e25e844d087a35fa0f3c23d0dce0a0c4af400580361f3c5478dd30c3e141c347866d20de09241f6820103f624d42688cef02a2169c27a81e90c5a18a431281e72026037c1c682df12c217fc00282d304aa0ac419d8c39177a121c2f987f11432258c540880116012866530837f0e8e403c3458643132d1fc61588a1915ca1b9c14145f3856220e44b18e0d1e8a3d5c6c18f33088217ca373c44d0882142c7758eb71cde312461b86e68ae318cc1ee85710f561e2c3a787f116ea292c5bc47f187ce0eb23e7c01b0a0e1f0e267861f0c5209dc2dc853109a218b4312866909c219fc0028738803718b4312861f01a6006c13b83e52491006e06980d1019e0314312861f003613d434784ff0cda17e4419834d0f9d006e00d802d0fe243548b586830d021b8c3e1901a849303fc64842458e9e1cc439f8244841f08e411b8036802b083c00a82488b530cbc2d483f494271a0433f82ef236e1a9415c40b389b6138426880b2942300a413d4179a52e05e2399c5e10e6523ce479920294030e6406149d7845e31ca4e0c635187526be09984e90402070a4b9c133151d249627e8d148f4f163c82545ab8f4e169c2d590c513a51e9e2d589d301023c42306c50725d2187c33745ab8c1a13fc2d5460d92e6272a2d5c5ab204a24922d5c5ab135e3c3c30686c70f4d26be4e9806b218924962e389251e2116ae32685aa92e73c4c4b984b71e1d25ce78785371a5614ca3e4c4a709121f224b7cf911d223a724a4c94907c9157e4b482e5136d089e01a855f044e0dec6ec496181be319241fc6730732030c2388477107e00e24adc2d3193e0ac24abcbcb22c9195e32b81912591255632785aa92a317d44a6c52b1f810b7e25b82de92970b944b749498966152249ecfd91e5503f62ad822321e101b603680fc884f09cc15f416b857201b603682ba8143171c60384270bde311c1118037025a050c0ff80a102d5230e281908e8afb1364200881e884f171c60383710bde08e4915857d084e016430e88c314911ac6358893c8ab717bc2ad82370b01088e314911d0b75) (ReplayFast.packedGroup 6 0x9b46c2803d033200cc0fc8f63012a110407880770d6a1adc3ae86ab024e04140098107021200dc38f8e8d1dae301c2c281db028e198442380a10d2909b602c83910066118404240339ed201040198e0f25ba11fc02084da8487419c7b14149a4fa3da2075c391218d00ce0208e5f008606640cf8ed71ed23ba40198242813f010472f80978346010a02fc4b307c247ea021c27d012e017c04f8d8500863d7438982810509010e04f827d05ba0a04021843509e60f6413690588087027c6c2827d0082397c021853f090e123416b8f64813f09f404b805f0082397c14d81071d1a042476b81db00860e443688f6b010a053c21a84611df63d9c29e86031eda3d7419482d11eca027c1784097812e0e4479680eb05020a1c14490411eb903ae07580411cbe010c04d86c5221e0ad47b5827d0292014c14d81091dae02440838e8d00260e44042814f086a118422b8efb1ece3d8c29e8c950952107c0e585131ebe17047b442b5829209f41c88c908293052415a82dd9b0a010472f829b020e3a340848ed704fa025c3de843509e611341ec8f67085e416469d81530ca209b44b0833906ea070a142c285239a3d6a15ac281012e0e440a49041050d0a6e13e829b056a121c16bcefd1ed10ad607580411cbe010c3f0429b81d6010472f80431eca12343f0427d8082397c0218f6118fe2b346c286c50db60a6c2228f6704fa049a14dcf610082027472f427d8082397c08382d6813b2b3436286db01d6365c009809c83f3114c36641499b0a3cb40fc8f5c8273008c1c886031eba0ad47b641158082397c0f181d903be3a3477d8ed70336224a072d17b0e821f22020c47507f601047b180e51d1a039e0a4854703c6404a072c0e50082154c7b140e5827201047b1827d07f611d467980e501ce361426c861f0c5a151c67684b320260f9406d845d12460cec7b540e787f601cc0b940e584fa3d841fd813308ea0e446798f690a860764248815b1b0a039470792530e2a3db4156882311d20152020c27d1ec20fec7b3813308ea14dc21c84d9022a010474684e5213a1e14873813d05363da2020c47504fa0fec7b08f67087204cc29b83910292045c77d8ed70296361402080ed00ee1adc35d870b0dfe463c0738487097509f613e83fb02660e441aa803307b6282c7b28cb31c1e123407282dd1b090d567b183fb1ece10f416e8d8501e20d5426b877686ab03c41fd8f67087a12a423a853706f61314707848707e10b767b183fb1ece10f425484750a6e0d544e384f708c6100c3c28f6b0eba3cbc2108f65215e144a13ec3d904fa361422b847684fb142c707855305ba03961fd8f67089a182435f87230d761bfc35b912501ca04cc23a8537098a129c7b48f6d1eca3ba404a827d1dae3d7407383c11df5142e1fd8f670aaa3614078844d0a160dea2aac05d0722115c042437b82660e4438a83fb1ece11d429b80f1089a0dea2a9ccf30b2a3db21bdc487092e0dec262454988ae314a29fc60901ca31e2285c7e70eed138e25981df0a59135e3f38d8489230e44243849109771c54707448b87b211de6288f6888eb14ac7b443f18c121afc39183f109ca3da474681491df623e4246922f1ec90fc61f88f65245e3da221dc86d17e10fee282843b090e0fea21dc4d71ec210ec0b08d85008245ec35b870b231e0fcc7b183d50d9a3d9221dc44902c236121fdc4d71ec20fec7b181610d9a36147b28405889201041ffd17b09120f548c643fb89ae3d841c8843707a604cc0b087151b0a383c020917b092246321f8c4430e42182204fc281013d0f1e0a98e8c87833db43af8f68813b124404e43918d8e3da21bdc4a71ec90d56272814b1d190cee3018f5c85bb121c246847d1ec90b5e0ab8e8c85373ba476b427d9c9e347414082851e5a0b5c7ad42558c66344a109c0ad2419083e324855483f7070412f8ccc83ab193c2da41cf8b3a168425a837a830f1d243b540a58c9a19a201cd00f1ac100ae311840f23aa17bc01583ff219e15ec2028039223e3b24350860308e900e633e8039010a37cc065827d056d00e656d91fb09621c32015c5ef007200ac2bb829b094500ae33980390cfa189c311861b0c4a17bc19d8405105200ac15d81870d3e1c32015c09300560294061870d0b821da201cc623081e19f48ea85ef00720ae469f83c50056324c0c340398bde15dc25181d5014a475488f85ef0aee128433e82810936095401c8ec902c611ec88c83c7072100e6833910b08e2432c34b86a1007203dc2e6870d0952084c258807b08ee0d540e783c083ab02948ea911f03aa19f42f781fb07960b74107800d07210b7633e91d5223e17bc0ea80a5050207ec1e585770936419c238825522160e4416e86a08723189c30d86731d921e6423d85bf004a17d43df8d3485bb432c34b84770dba00e42e6835509522ff212ac43b001a1c320fdc577093607ec05e420f8aa6172a0fdc2dd119507562f7857701ba075401991fb093507562f78577094208dc311840f23aa19f4107848b223e07540fd83cb072222e412a41fb8aee447c0ea81950d72126c23883e103f614ac312876907f63b220fdc0c901b619cc24385370a96152464581e3183e00e435084771ad60fc42e586dd095209343f941d583ae07640ea81fb0c36189c25d834104aa11ec4a844bb82c61da2245c5770bde)) (q (ReplayFast.packedGroup 6 0x271c47388571396149c4be86350c86043c4b285e514f9043e473897d02de056442b89cb0a4e08a408789a702923102087c8e702de056442b89cb0a4e20c44e38643030608e411b85bb0c9e19cc0f38305253235044d98afd0ae6200c0f7810f0022277c0b2418392fa18d44e685e114f905be4be8229132649b4394900f138e264c0ac81692406273c06c92e7136505a6283815882cb239c0ac8d210b56271c4e58b0d2092190c2938d2514f9056643689d282a7148c4e441498bb2274209ec5b90c9a04f439c85ed138a41bc0a0c4c1139504f62dc81d3216217bc623413983de046a09bc06b13e9049669980e8822b04dc0e041098a9e1fd43fb87a50f2a0e5c21b858a820b04142f4822f05ca0a4c31a8109062a068c0d482f282131cc439586770e92069c1a24105845e17a431a87190e3a10ac83a874d062a0d140d2867680af100c27e82eb222a494c877805681db0f9c4d940eba0260c62072c67306de487401440a58b720292070cee3033a3c42063c305068d00ae151802b21ed02d6518837f147902be50389ed0836274a050c97712be08bc4ce409f8bee025e11f81ef12c5025688d8f4a812317c4109407186d641aa031c4a3015e491c24d405f86ea02b40fd858880831154859403d85ca25ea011cf3b09ca3a1a00cc86d12ea0bbc87f823d2236169479a835100463444020803d003101066948d030cee0a3462089c30e9e1c74398825f136220141a28293062a0c141bb81a306c20dbc47a403d807a201c47a403d8a4627da011ca0312ea270c063898c80330bd496a40138ad62342004c0cb05a246aa003cf6900123bec0038f610026008c22a8f6b03b204e2003c023086a010472f80191b0a00f400383ff1ec9008e0038f6500463d8400c8d8501ca14dc23a40238916004a00cc01301d6006402084e0803300240b28efa80273d8c0118f670026002477d8019029e361422180071eca010472f803d01e201dc35a875d213216144a840199ec6008c7b3801900123bec00980071eca12ac29b843d00be053c6c2405f80123bec0038f650082397c01e80f101ca01dc7b086bf0e461314243848d1b56383a011c0091df6054c00940199ed2002477d82010045004e7b180091df63a34009801909ca05947b340199ec6001c7b283d709563a3400c84231eda16142fa403386be2ada00cc0411cbe0e443b19057027a460c7b48ed71ebe024402f40139d1a3d8c0038f650082397c6c2803d003213cc0098f2e80333a347b184e51ed23d9c0048efb0a820062011c0091df600660ec91591ed9004e3b1876720ae1afc00c8aba8013001c7b284a700263da40118f6d00663d7c0e580131ece3da40038f65011a010472f83910012361401e80ed1596018c35d82c70dfe208c29e811480133db40198f5f00263da40f48041072203d40048071058e025441140438e361b7a004cf69000e3d94032800900d23a347b185491ec21224021409583c605ba038cf691eda12dc0198f5f0396004c7b380071eca02340208e5f07221d4437c809f1c1e023c038819b1dae077c07082d11eba0e9429e81f480e3072c0038f65011a1d4437c8c4480c7018c5178aca8087001c7b283d50082397c02583f30eb202d409381990336045c76b40339ed20e4404f8e0f011e017a011cf67086a111421e8f6118a63d8a009cf690026008c019809f09e63b2470740338082397c7b480331b0a00f407680770d6a050487380071eca004c7b184ab00d2023404f8e0f00e23a3408381c902761d4402181df03ca3b5c7af8387030501c67b4809f1c1e023c0098f630082397c0198d85007a03b403b86b50722078c02181cb1ebe017e2e08f6c8087023c0038f65095601a404683910ea20af407084b71ed900ce0198023072231f2019c52b1ec2001c7b280131ec612ac0208e5f0a6e03d424480e5098a36143ba8779224a1bfc7738e0f02d206640ab88931d19008e29580411cbe008c7b0804b086a001c7b280131ec60f5c255853701ea122407284c51b0a1ddc232910f0eae16a47b54023886a001c7b280131ec60f5c2558069011a010472f839108c2117c6c28f6b01ea00f403b802309ae1ad4377875d21ce107c28985c11ebe072c12681591eb6208c0ef81e31dae3a34084819b030607c472b813a8027001c7b2808d0082397c65a8f6100960f5407a84a70912004c21a845b08b236147b580e522f6469429b86b50ace050479684e30c063b5c7ae82950212071c0c18927123a098c7ad4013896641641f18041196a137a003c0411cbe004c77d8007012e383a003cf69000e017c7b1400780263bec0a484870082397c0038f6119e2010c76b80890212071c0cd807101423da4019809507220af407081e51ebe0b1c1618f5d052e1cbc13c40a18082397c0098efb00863b5c0cd81c7021202247b480330292121c0038f61012a0e4467891d1037a0dbc03882bd01c207947af82c70e863db2038c43709520f4c03480f500961d4488990db18661b5c3a9910f0a7604941fa832f04561cca021c03308ce3da2019c4b11ed9004e1218033078e12a401980071ec2004c6c2917b227603c403183911ed2150438183331dae0af404481cd2225004e0b28032800f00cc0208e5f0026383c02181a31df6001c7b44013806614141c88497217201640588cf307b60ee403880411cbe) (q (ReplayFast.packedGroup 6 0x17445181c10112021c0ae8dee80bb00cc126805d06be441c12e82ce80bb23640c6824d00660dd453b814d23a22904054805d02d508e60a6849e806709340468087048600cc1a68e268067090c0468087049a022c70a8273066e00cc717823911160e0443b42438ce6090a12ec08701160d34708424d815a08e404488a1119a099c45b4243848608e6260823884870224046808b111623342e987bb0ede1cfc3fc8cff198a26ac43b864f060a246211cc08d114a1ecc44e4209a432489c84f413d841204f44254195832a1ae2119c81101120234462852304721dec119851a84732374046808b0f72174a119c4c9116508261048205118a02240468c8f043f23740468d328427140c038420991a608162838070838f071c4c242038ce628020fdd1d9057507e601b86c9226507d646c802883cb1cf463591d50f61014e270805310f1077e10a8e7883bb31442598c590b7a39d20cbc6470c96267a030c2af00c1019e03390b682fb097410f82d91d3503663d090b3088d01c61a78071211e25dc348867102fa16fc03881e50cda18dc4c080d9130e079490187f90d5e1a4433885a70cda187c2f0876d11e6181420a83ed05c211a41e7815b09b903661b5898701b225e20bec03900e2130c676898481b3153c319830309da1fd43e584c9130501c63488671211e01c409e80d90b7e264c261817c81b307d409e807103ca1a44336861d0c42187c338908f207a265c1f686350806266c47982df163901c60fa86910ce2423c06c8c930492077c6488071032d03660ee86910ce216fc01c80d903ea42cc1f441dd83ea04f41f681e503ba0d2c1cb91530f5507d63488d6483cb1a44336861f09b207d40f281dd0d2219c42d380d9211e07ec2df897107da267c0fc89fe83f733b406c89fb0d2219c406c85c515f61a4406c81f503ca0774336861b0c3e423c2618a471326179417d8a710982149c816908b128d07e617d822f210107d634883710cda186c87b83ed0d2219c42d380d9211e267c50287ff13fd079667680d903ca2b0c0f8c4c1130907964c280d90d2219b430f909109862ad20efcc9304920f3a0eec6910cda04846c941cd8c662082031ca0b0022102c2f6813500c5072e2b0820109d2290c09988ad037a062c765885c838f45fc4d541a992ce0b944da417d9dba187c845817c833719dc3838731234d04e637289aa80d7130409c806b03521fd46b0413980d6149c32181390bb2358453e87f50c6618d43c78eff15a504e60cd806b0a4e04e42f081c7183504e63268edd02722eb45cf86330685066e0cd889903961fd20cdc19b0476281c03581cb0fea3acc0e686330bc20d0c5ce8c4f166507365d58c4f1681072e0cd806b0a4e1e3c4388eff183106a611d85270f1e21c477f8c1c8337480c3fa852712221e3c77f806b0b0a14dc2fa8c1b0bb223ec2958d4c80d7066c13b806b033611ec2fa847b0476281c90187f50f1e3bfc29386430a6e06a459b83890a56308c6a685d9215906a623d823b140e480c3fa878f1dfe1ff43a785371fc214ac5d083491f81066e261819a834f04840a9419b8c864714035872b08621e3c77f8aae821f3b640cd917e80d7069c0358527021e06a40e581cd1d661fd44388c0517e5073660288c3163d072e08781a900d60d4c32181cb0d1622643008dc31715072e29387f50ffa21c43a78fe11711043e08781390399043e0cc84c3021d069e0cc81a7039507362618b74834f09dc035c52703320d4c0e381a717d201ac5ab41a9a4061fd43fb878f0faa3bfc0d48be90a4e244490187f50f1e3bfc13b8be28397072c29b8843038e14e20e5c4c31275071e0bd830c834f14dc4218b1916c2250475987f50fee21c43ea81a7040606a413b8be88353190c278832b0ca9069e4a28be3163a0d645b141a38a9e161a084c5b3021241a20cec635095a310433b82e104521cfc58382b28307148426492030fea1e943c78509072d05be876816e82d719fc0b58ae282df17a44eb4159990e256a07ec40701f9054e726892a80b73934174402b832a19ec33e8679155a016c1528ad503ba46bc120802b17a905262ed8568807f00fc49341458c4a20ca0a0c327101903b62f28cd68073271c0a981590a0e3364099883102821f0c4e7864722d6102c4e2897d01da272c4e4851f05da26cc01c89a70c6a0dfc8d181450e4e17ac0f4817707be25920a0c1590a0e054c09989c905da26cc07689cb12fa00e44d389c70c6a273419a89650c860dfc32d40ed8072269c4e381530c8603b40f48205238626ca076c159204a13fc0ac403982a6056469e89cb0072264c07689b31392147c0a440ed82a60bb40ac403982b2079c1a6852b007203b41778f808073272c0a989c7028227144e4851f23aa273401c8254829325f40a481698c6a059638287f51989054e0a9863512f9054e0a989cb11ce271c3218527029229f20a9c97d021e26cc0ac8cef0646264c0a990eb25421ca20a9c15919de264c08789b30646239c4e489c70a461f72087c16902b208cc4e78d090c3a188430f89c7069e411c473897d0c6a043c81e81531396149c47d85d70bc6160420589c482a7056409ec6910411043e0878159027a0d344c9413d91ce25f4114926d0e6218d409e89cd0bc2054c33b413d92fa08a49368729201e0c5c0ac813d2406273a087c15902de) (ReplayFast.packedGroup 6 0x11401c4105a59e23ca052c021042634f40524043808645f2063c5af007102964f880a5007209dc10940a5898627ba010c86d13ee00846778999130602940638169198a031c1c089830fea1ff4395874f21d60ea40d288ea818f087c4dc40a5818e02942f085e514cd029601080c7020a1434677868f043e029402185e5144228d41078a68820b21b42f28a6c818f21b401080c70d1e176461140c7818e175c66a40c7843e26e443680c716de21b40828a0715ae06344a9410590da231c01085e1183a155c2f18be9081e47b44a140c7818e17842ec8c1a818f008428680a5130627cc4d4818d11d5020624c81ae804327bc010821f018e2d3c498806b172100864f780c70042242454a806b158d008606389ef11d6045c0f785270c6a0084082811d010206b208ec23716dd02062f185d906fe1f4c2fe811d0102092c53681a717d102060408c22823b087c60e8137004904160f781050bae17642f18b6d02360bf41bf818d0d5a08a45ff873904c22f92082c63503de149c082411783de149c31a85e1020b06b44d440c793de23ac063821f1b6626e2063c99911d6087c4368105130618d408b8ba1126628d40638377173e18d410f85d9215a190c5c840c7860a087c74d80c7173e097c5cd85d92199045e4368105060a047460b8a650c9e04a48b28117035504a608e898306ee18d405182390fea1a32019c129006504764c1863510da041418285270486093413183771d36097c0638c230bb2210472987f505ed031e1828e9b04e6459408b85ef1ab20db4339864f018e0d040a087391a82357c08e881284c707bc1d4866b0e8e176480792ee849b07bc293824d075a1d244208a6a849b087c021424392d607bc2938635060a27c42f082550fae1d541bb91651d36045c12f8d371846193c0d5c34d0681041610f810515ae261454f80210c662b4c13b825c820b028c10f86350486179438287c1020a06ac1268b99173616fc12ec4c3007109362d38e7084872e840108c16820b087c08289b884770db487b42399082305211bc23b16d108ce96a8a7c843f0814109c86d13ed082625f80388393170c1cd405780ae24920c5c091031507062228038835b0dfc3eb41ab8a0e021a0cac2fd201906361c982450ff9061e366849c82d718d4937907518ed025611e809482c30b4442c415788061272037c0d500de27a20a6c1d7059d04e609c8984827f0db44358b0d027e082c4ab839506c501fe5168187045e01fa09ec4cf07d504a611b842680cf17b45cb40018002019a01fc001007d03b600090da802f000400b40e180021b52061c311135503060628c7c815310342dd409d8e6e030a045c2230afa136a042c5c30426171203fc5e90ad5011e0fa874a80874a044b540218bca07bc021401d9d9238b400e80c9019a040407f8f83011601fc0428161029600847888ea71f7614f4716804703321e6c0704047839232540238c3d1f51021600e807f011603fc78881011d9238b481d8e67010a030465286c50db602743f68ea6813b055c7dd853d1f7e314c3668fa9088a0c72045cfb101163eec049c43d0071022e00e807f01fe3c440808f831d9238b40ab81611d4e399c0e48fbf010a022c65383a3074a0c5c7cf8cbd1f8502167c18e2d00430a041448f77239a3d2a00ecfbf1d92021400e804f0042399c71681990182067c0ec81911dc500860428021013a024c82c8fb0813b12cc7d8809398fa3ea4042804f1cce3b247168437013902360fd8ec681173b240b08e2d20760efc733408985aa024c35990c2810f193c92b405f8ca6358202ec12100bd010e8dc8290800321b4000403384463502000c001027a20aa000c001102e03b401981e903de20f467580a880670b940768c290112021c04586f30e2e06ac33a828e8003010c044808d000222dc01986f10f1a0172019c0430002022445b808d0066017677a88aa8067010c00080ed0112021c45b8523035a04844c286350f261e343b7803311923324466403382a64284450400181521a3c0768089011a022c09487bb0f721cfc3bd814d000200cc291805c806704f4044808d0116222445d8cff1f5e21f429481c51139000607680a90d1e04a43dc877b029a1dc43dd873f0dee1dbc0198195027a0224045816b111233fc000887d113a0db4219416b81da04a43dc877b029a1d54044808d0a46146c30585d90fc504a6046808b0252174c0a6c089011a230477a88ae82530234045878d0252174c46088d50a460952094c7970e7e02a4347813d0112022c2f78ce1111a33fc66a888081db00cc046808b01da1e4c3b785d3101d03b6019880b0112023477a8808808700cc076880f0066010c40540ed8a4e022404680ed19861bc437b878d191e219c31a86770bb22302076c13d11122234021c08d0f65003e3199072801714a485040018bb2003c005800101120234043808b0a52124c6828faf035a12fc1fb8043025102ae05585f1259902a6019823280bb176467c40338066231410f80330112023477a88b2806704f469e8033005200cc415805d01521fd44128899106d02a6043808b0e2e03b202ec0890116214442789a10c86214a019c24d006614ac043808d1c7900ce295824d0066022c0438e16806700cc34f8209049a02240438df880670934019805d047203748fd83db23a10176126803306ea))))) (q (q (q (ReplayFast.packedGroup 6 0xe2179c4a9094e36c2178c98519ee26aa0c6c267045e09b20bcc17902d20632176c0250379010e012803906ea055c2ed804313560a1c277802102660ef2021c0ad06ea0bb413f837f19d2046c44c82e103d21fd439d804285db0dd41ee40458e561cec02242eb930a08dc13386430a4a30b2174c5db049a093c13d42dd8686008205cc86d01710b5e43687ee816b21b405a40af90da02ba16ac86d140d0b264368518858f21b43ad42c390da43fa15fc86d21a10ad64369082856721b441342af90da2fea152c86d0f610a6e436873c852f21b4454429590da21ba149c86d11690a464368890851f21b427c428d90da13ea144c86d16590a1e4368b6a850b21b4604427f90da2b3a13ec86d16b109ee4368ba884f321b4591426d90da2962133c86d1589098e4368bde849b21b45c7424b90da23d2121c86d12b108e64368aa8846f21b454b423390da27f2116c86d1099087e4368a74842721b451e420f90da2cfa0ffc86d16cd07ce4368a3083cb21b444341d190da24e20e5c86d1251072643689b0837b21b44f041af90da298a0d5c86d13d9069e4368a16834b21b44c6418d90da270a0bcc86d134505be436894e82c321b4635415b8f1a403c660908882af21b4504414990da07920a0c35f244904de169825905b2009a046cec90d96023209ac02504b904a62908020823b32e401c411784e602ee8e883fd017504462f883ed092e49642b640f5a0f21f42075c5230041037e100850112e626bc0e5822c817b03dc66940a3814608f46be40a39d92057c0aa8163047a381c72d8e8701463bc203cc59709563faa015c84906e619cc33d8679005602f415981ff00f20f2c1e7830119762bcc0de815f0ed102f61b9802b03fe02f4056862501be3b7c76440df81be1da205ec67b0ce6292455681be80570dcc0ff802b0cf207fc339884906e601e41e5830115e61da40ff867306e619e41e58079079e057c0de916f02c202f2015c2a5005606fa06fd27d076102e605c8baf19da2b8431a873d022d02e657080b912ba037c01040b981720e8c00c40b98332008405c80f501d502e660686430d161fd43fe872b0f1e1d3c1d483a703d20b8405c87da81eb1404841895d11ae044407a85f1004a02b43748d2d066a07ec1398c6f004d03d65fd80f4822304cc4ae40f597ee1f6c290886281d7309c1d1837715e20e045a283051e42008496c81771a0630348de877b03ca1c22073c6350fc5037e2918635185e21043fa8d61181902ee20685788067356418286730065028e0838d88810b00e4347850d1ba64784740829901d5018e4b18991137a25ec78a89be80bb0c64234803880af08bc0b740458dca45fc114805c804b011401285032262187c918868f247e09d2022c025080645ac012850300e244c4267862d2462021420180571ace0114031835d01bd018e1cc852b134a3e7202bc0252462140c201815f08de0094918815f02ba140c038812104ee021420185a70b7a028c353852b0bae17c411e8055130a262c02b924f1eea3be202bc963014236cc2fb40559382488c0504025804a4a6c02a8021010a100c282906509b2048426380570bae17b42f8886d25aa340c38487e30cee1a8c3bd912d0e62018c07380bb062a268c1178563149e298a05dc8a70176268c3258a6281cf26144878a971dfe2b3a05dc6a30f161f8c45389a314fe0bec0a44063985e2b844ae8b73142a29ea02bc86d00aa4a6c0128021010a015c4c2890f152e0d64548405780c64a6c01292d50806419402b849b08e2141426c84c70242008413f91f50a29018e94d806280af100c25088850ab6009494d808510da340c32c873d0465009694d840309fa249409480250ab6015a012c40321e2131c492812100aa13f494d81110a6e00840428435091e015c1cc81c906a216141988f971f36009427d87850f0e1c443ae86fd0d760cbc8bd8f991b321174073815b1f3e07447838d29136203d42d181f280ab4a6c20180bb09fa249402b90f1227e18642688054817721b496a80850cb202ec2f686830bae0084201850520ca04d426c8a0b1a06131c38487e30ef6403c28b8177243e1b0205dc0210806128443692d500c61414832888509b21864263849b08e214543bd8d111a061c22031c50500c502162828403212e018c042823d09b218b431486250c3e419408e812904a20afc0bc81570176494c63186e301961b3c00c926904f504a6505812d103e0154164411d810a1414201909700c6037c33f829d003244442e18095869221b404a40df8a0a100c84b833f094502162828403212e018c26c8a0b20ca17c408e849b0d4e47ec0af814b01be03741969065080614141cd8a0b09b218b41ae80850739047620185050be2128455584d90c5a18a4312861f04a205e424d4117981a4b645e24063925a018a082c51f0043087c01040a586fa00e2010c0211371010e0df835b056d00864c18021020a0e8c02140218426029408283810c8a0bec31a8021022e0474094868f25d204cc2638839201a07a42a88d2d0ff504a6094838105f6066429b8fd524da20e48be8e4b00da03cc44990d32325047610980a5020a0e0432282fb0c6a04740104129a5d240c4315411d8a9e4ba4263900c822f041405285e102d104164cc80a504260d346778213004214ac28389ef13c604147dc89f309de) (ReplayFast.packedGroup 6 0x2ae0558011017218cc1bf89b703a2178416e40ab804a00440138311023a01a405c827d050e072c1c1833900720e142f0800f0ad61d3c398822b046206b48e080ec814b00440138287017218cc2f09236812b0044019c25d04f500ae316863d0d9e417a00cc019002333b4019801100420254052802b04fe0a1414482d70c6a0f2416485e50bc20c640d7402b814a02540108033059618d4055825d041e0e2475988450fea090c39d802b0606458c11a870502ee097c19f88a3220e0f0c40e40ab8066025401082330c6a196428f82e105f2055a052c095002209744d54095804a0084008803302c20254188863502ae0cfc38281b50fea11cc3d98ff2812b055c19f81a50c6a19dc3f181b50e7e1e342398fff048d01b67218332802302bc1b580950622029405581570be2009431a806d023a004434d80b905361bb418084a48023055c012806d023a08a410c8117004a17c48ed840b0022205409e881e815702bc0368095014a055c188811d08e202ac31d812104961a6c11485d91381092e0ab863501720a6c3f18755119d02ae23880af00da025405285f123b6055c188811d06d619cc05591fb0042092c34d80b91f5e097c3ef83af0789092e036811d0452086482a85bb049604b467e424b82ae18d405c829b0aa21a8c95c9028822f02fc92780b8814b058404a8311006618d4036811d0cb229f204ac0a5058e0252052c1350465025603680950c6a045a04ac11d049500ce01980a50bae02542f682df034a18d4125c7050fea35840d54095812a092a16fc315037909e628284cf0b76207c43240a5814a092e0de84c1046507b68158156814b009404a840b102a238c1a480a4812b00942e480bf012a481412581ab046601ac0e441b584c609e43f481fe815f17d40578ced03da009416a80210c8205840da41ed8b8e016c16441e7899e13620dac52b067e353453e40af99da02e468182d5035608cc3b680af05be0bb20d6c2e703da0eb20bcc37f0cee06b4398873f07dd02ee18286770e0a1bb42ac874f01761fd43b785a7068a08a40da81e9068e0b520a1c87502ad027610286790c9a43a433986250b7a199c26c84db02be050c366809d1879050e33386c30b7a024c354407d935a08542b74033828619441c7926903ce01f41828349083a00cc1a0414383ce01f4697838f24d20d2485e8b55067a00ce0a18190804f00cc05c8157053605e41828633004e04743f1850f201e097c8648e9a82f300cc14d817880670c440138635023a0db40ab830302f21c143f1830500661fd43aa81b505a90c0e2ec815682f30c44013811d02f10be62ef8a7c85c3097410f42cb84ba261210cc0310616086410b863d03210ace1848b0311d9027e4b180a1013e20e2129c09303170cb46ce414985660a5a0a0c9c11d9e144479e4117862e261208ac27f136e06bc17284ac822318d4084c26704fe04940ab40bb85ca1d3c38e80ba8133026403640bb87563fda056c5e90c6608bc0c6831304fd026605c802701bd01f6424806d8052009e0ab80bb004201f442481490172009c092806d0499009e04c80210176132401381490172154403e884902820ddc0bb863306de1d840de85f1015a441c129849f05c2128c5c981108177052405c802706ee0084193826300db094c0c54027813200840bb807d109200bc0a480b9004e13242f0815700da0c1474d825f022e0c0c131406d80fa212401080270992055c0a480b9098e26dc26584cd0c2e183c1448381021237740368311079a08c4165402780fa212404c802102ee00bc0a480b906de0c341b0802705f20c1432c80bb02ae18cc2a8879f0f221fdc80b8114861b01f44248099004205dc01781490172097c0ab829b0aa2045c2e887b90ede1dec3fc90171ac2098a08ac24d198a09e204cc07d148618b403e8849005e0dbc1b38273022a029c2dd407d80420c3404c8a7700fa1a5204cc30d029202e419f81570132166421d409982ae052405c85510c66153413184c90c8635843fa90a30f96026472a430d8466052405c830d06a2147c31992f086a30c3428f817706aa055a186c51f02ee0d44186826286ab11cc6478fff05090d4653b92050d2901f60568a77114612041dd807c829300841a8815723aa05241b783110bde06f429084730c6a334438487e320ea1dec3aa85cf2042184c30a825f202e0c3c0bb822906ca46cc18d4351909247545ad82c8848f0a240d78247050d0d3e62f816c833718cc0cd43478ca224fa19fc51f0a4210ea19dc435098901de21a8076851f10d4147428d886a0a3201cc41700710ce620c8038866f10dc01c4335888200e2198c44900710cbe2258038865b113401c432b89de00e2194c1e916a1002606d8008864f148421f414d876e053209ec40102790346235803880130344004432386da255a01fc0ef007d0c4601083110646055a188c87b0622340c38287f51ac209fa191c3110172047429082670123094c04843118622055c133827f063b0084092c47302490c461888295089d0c464c2831100410c668ea80b8862f130413343158a4a08ca188c1570a9a04d413343038a421baa129c0250072094c41d411d81d6092a084c109023a1e8a180c5b300710bee49790ac834727a44b489e70346260217bc3991f0e25bc2db4017a0ae005a17ac23f12c619ac2fb40d981b2)) (q (ReplayFast.packedGroup 6 0xbc09b92e922d6104457d857713aa0392055c15d0021029601a80998d9209cc74d40958a0e003a048c4ff001d021e8b5800e810b42cc4b6406b84f222c2005c98101d6021c035800b001e02440e6840b01090246321898b0bb229f2043c00b059501ae035800b224501ae035800b010217d462a800f012213fc0434091801e0a646754087810e3fa419a8dbe810f0cb40498db88103374c007407182ea003a035c00b224601a6032800f0c9a05d42839025010a36ac0ae800522c1002e007800b04ee0094281802100d224bc18381cd0a4629f2034c00f0b7a021a005c00f00ca09dc012800b136e218454d8aa3150214a40348aa50dc613d4340898500d62a4c03884c70c5a00840ad825480e3003c326850309b613641ab83f9025a1af2034c00f00ca009454d8277154626dc0c180208017002c0128a830a5207c40078277151618cc0128a830bce1c143fa84f524062a32005c00f04ee0094662900f12fe07340054065840a003a02fc25b04b2036c018814680970bbc06a855f1f0d011611e805f008a012a02fc47d00b901160078071047a0bbc2d3804500be3cf46be84051e71017e007926700e212f402f856b1309017e007807103de15ac4bd4045801e08f4177804480973bcc6ba84051ded011615988df11c9010e0b48a2280731874310903c806726244cf89bf13fe2afc0b4402782be036200ccef906523d6200bc00f0cd2193406c4011a04a003e00b83110c6a0044013800f0ac2055c019848723aa054c08e8121108200642ec89c10dea0e347478a710f821fd4302821104fa072c3088689074a0202019c011007200cc021812904c5010e0ab8021024a06f2019c033001e005c11680fd0022009c048801702c20c4431a87050fea01a2019c011002e009c00780331c9a0a4414a829302920a5c0f2863502ae17745684033801e005c01984070ab6088c45840338592005c00791d502a60474090831104c208a418189c0802f004400b82130bca08e431a89b7006604745e240338022005c019824d004a003c2058973012900ce0ab801700220c744db401780420a9401981110066005c13f82670c8640d200bc033008601142d38017009614840de404b801e1f8c0b4900f1ac2098c14482090982055c14280bb0d06343a022c03300860114290805f04c5011601981090066010c31a87c4808706bc0d3826d099218d40f640338022003c01285ed08160b0c17788e301a10066012800f0b4e031c88282d4802f00640198017050e08dc321863514f9005e008837f022a2b4431a8016806700640d781f3034e18d456840198022003c08e8521003206bc13681f3016a069c321812f0d160bf411491be8033047428f8521001e00640ff893713550066290811d001e005c0558229025e341c13140179a0e09fa007c0b9001e010c0108045002e026400c8521031a07fc05582668033006400b80990536010c05c863315a2072200cc045002e026414d80210086003c05c8263003206bc143827f0a4202b462040178356011405c8633053604743f180210f1a003c00b80e104d9005e01080b90c66047414d81ab008613243db87e30efa190c01984eb021a1e347ff80a5070a0e040d280650c6619dc398822f24d6066c187804b07aa0bfc00b813a814b011400780be808b0c4406f829b0042011405c86330022009c06f829b008604743f1878d0042006405280e181d2055a06fc3750022009c1888021001e02e431981570aa2037c2908263014a07fc32184c90329037e14d8043017218cc0738179201e358414340a58086003c1bf81fe812308240ff40438022003c01cc24d136e0c740ab401986fe0a1a007c019001e008200cc3110031003e01c80190022009c05c811d10e21fd42f08043001e045c6b08245050d01160088027023a02e4319870500861fd408b810f246e0a1a021c0b90c6600444db81d1068609f201cc1a501e600e401280b902ae024405c85db013200cc3198043050e26ac195802118ee1e0427340438bb618cc1bf80210a3a06bc40c821e8073026401c80ed0072037c05c40398132004413e80b904f600e410985e9045e04146204039804a00443d6809904fa26dc01980450efe139c01040338022046c01c80250066029404c8019023600e42f880b90c66010a01cc11b017200e40528633027a004400c837502ae0ba415780e105be05e209ec0b904c6179c008811b01c2029400c8375007202e431989b704c60a14292817882370294079c099003203b609982011486450c0c28ecb192d03860528099002209f400c80b90c6603840ff80250be2061402140e1814a026414380b90c66008426481ec81571b94394900f00d30dfc8b981aa807300e418881a6807302e4052828101be029404c8237002208e41bf827f017217a403486330156261417585250a3e046c6749173004a03cc0f582e30fea0ce401c80e12146062423c8142814b004400c8027014a047405c8633055e1f8c80780ed0622045c0e480b90c66091433b410f8cee1cfc3519075021e1f5a08bc011004e05bc44c81ca81db004401382af017218cc4db81d105ba09f205fc2bf0356047405c80ab8c6648da052c019014a009405f40a5823a02ac05280ab0be2047405c8311022e03b40104117823a00440e882b50bc20672076c91b225a0952057c1fb00a5) (q (ReplayFast.packedGroup 6 0x55c340867f043e0da2028c05100be03ac2318241011e19fc34081fb01f2009404380b081873e6c7cc8e211f2e1bec750408f80be118c1da80e080bf056c089801d02c217142f780c304710036006814d05a6062402f8137044e03840ef856e80bf00340a6808f04b20b640c2901100be007c0528fb31f7a05be7d0816f1d510536006814d031308b41188c4a829b062409d80e10d0219fc0738219029a01f20c4c13b01ce08640c5400d831204ec10c80e101ce005433f8681001a062e85e81050039003615c82b7001a0b3485d915b020a094a0c4c2d302b204dc11380e10cfe1a04153807c830f075c0f0817280ff27ec076898913fe01fc4b8408d846202320adc13702b604140708147003901b6012806c82df1394102414d81d60072036c015003a031c037816f01ee12a40c480070582062c82e814d1f6e01b425781870a6609ac0f18ea8831717d47e041898312390c16d8fc08313031c12b80350bea3edc9178fc0830f00546678f0f1e16390c257870315e614cc7628f0703c6084c73f825b09ca1f1c003416f9f0205347c240c7820a056a037cf7d003a180c7d88fb3020a17d200ec0150226061c197801d02de0924063806f0a7a08244ec416f82260054197801d012607047d187a702dd061e0898ec9002a06240c380930226062400a81c11f45062663e80c5818a00b45554113822604fe09f80d88227056c00a81130b1e0cb46d0411384a6005600a8fbc811b04043658ec9046500560c4815b020a163c7d68015035e040408940158312056c2c78fad0b22001c09b80e10d0219fc08285a7044e16147bf81131a463b240468e29002a3d1a0c4c5f51f79061612c825b006a2f020b7cfbd03823eaa0a6ce431a1504fe09f81130082062c7d6413f827e07041968d9a827f3e9c1988d9e8227024c19a8d9e821704cc0f840e58222069410786b3029a08ac48b813e8073044401c40438e0a23fc02140c381fe051c0b080e1049209a467140a393be0bea039c073065a024c6d140739b4a0cd47e4406f9e1a024c784406780ce3f2419b8fc680cf07040498fc4809708bc7d0402d805a008201cc06f1ee60722016c039026600e4066818501f200b4033803104ee0044064852d0322057c715804a8073061407c802d00ce033413b8011019200d482c84db03761b3c01c804b84ba1ac201cc10b0126355a016c0cd030a09dc00880c90a5a00d482c80f9020201cc00f802d1872121c06185d70cfe1a0c2f8803909b6070c30f86cf01c208f40f6815500961b041bb80a30016044c31a824c814708f42fb80190146062447e404b819a032429681a70416012a01cc02d018619fc0c284d501ca057c01c80e081cb030c33f818502be055a061c0cd006a06140168c3901f247ec24f402d830a09dc00880c901f2040401884d909c2187c090815f01c205bc3409115224607ec933802d0186427c17e81bf024629c2016c10101f207ec01680e50056052c10e8b52805b00d400f802d0d9203240658031031a07fc5088190830b03240668035030a10b40ea853304e9075613b8010830b0884128801f006a00b437081d50442094401a80cd005a00c400f87a9030a033485a4221819a00d482c822104ee032402e84d5069d082e10281eb0a9614d45ae832b041504560058114844300b4018801f0f5204dc06680cb006a069455382210bf2061213cc1ad0bee0e840504277806a033482c820701fe0334824827584ea36d40498dba84eb0cb419a8fe4816b08bc05a80d510e61ab405d426d89aa0012133c111041603544f242638966079e18f89eb03cd0196032912e80970194025403380ca00ca04fc065013d0956032831a813b019417b400f813a003a126c06505e9018e032806281eb019407a424b9a7a003a072c0e5001d04fe032813e848f3524007424580ca157a0eec1dd001d090e032923a835301940d4420380ca080a11ccceb001d00f6032803c846f0194167409780ca025a11ac7c3001d08ce0328a12800b003c032800483ab075400741d383a6003a118c06512c108be03289a4845b01948db422b80ca0c8a113c227001d088e032883e843f1834007421992aa003a109c3b3001d084603287d0834301940d0420f80ca17fa105c0650d25081603285b683ff019431f41f380ca18020f8c0651619035e06b800e83df0c2400741ed853a003a0f5c0650e490796032881a83a3245400741cb80ca2b7a0e4c065145506f60328a1a836b019449141af80ca12120d6c06512c506ae032852e834f019462141a580ca236a0cec275001d0656269800e831b0194686418980ca34e20c2cdd9001d05e690e800e82eb3784007416f9ace003a0b4c06523410586831800e82b7411400741578ce2003a0a9c669001d0526331800e828f1a3c00741438cbe003a09ec65d001d04ee327800e826f1934007412f8a06003a096c065132104960328af8823b01944de411b80ca20b208bc065136904560328904822301941cc410f80ca082a086c065073d04262dc800e820b16f400740fd80ca0bba079c065137503b603289be81d716fc00740e98cce003a073c66f001d0386336800e81bf1994007401b80ca006a068c34d001d031e64880cd187902fe13b800e817701944db40b980ca17fc29a40b580162382056c0770e8a0a3a046c08d047900be032800f0b8a) (ReplayFast.packedGroup 6 0x68400c823102d215740044019826e054c340800b0cfe06840098019001a0994045401980020574005813702a61a0433f81a102a200640d980a7023e07dc5dd8013028e16742d081cf096a01ec1b28533003b08bc7c386031fa5006609b81530d02002c33f81a100260adc169855d039d004e068800080230164002400b8002025401e800b09c2057c02e400b80220084000800b003215d4068803d03a2007400980950a560104017826702aa09d2020c0010026261431a80190fca002c130920101a2169c07981230085004600c800b003a1f9413080110412045a008c001003a025400c800b0aea0524068803d03a21e2411186850fca098448982091329002e000801d00320524009809501a2171400880a1035a08fc12585f71faa002c875812122c2152c10386d304d900460008095003a00642e287e500260104121824b00d20044206815d24fe09b48b04041807a007404a80fd1e7e024c79d403d803a0064009809501fa02142c78109047a00f46298081048608fc7a2403d8002006400e8095010a042411e80d10d9a080c2c785930292050c00980fd09b2021c270862d00420514090815d12922ef406e8243130a08fc3678140803b000400c8013012a02fc01281050076007422a802104c6021c270808102ba08fc09180448077000404a846310bd00760008013007a090c07e8095017e08f411f8f3f051a1c4435d8f3b1afa009400c814901a2017407883f91ada01dc01d801d1c0e3b7c05b403d8002009405f8019020a0254068801103d200840318839133a265c4ca8183133d008e000809508ae217a00cc0210002025400c80ab01ad006600080d10026261400c805b240218d44cd80f313b214840b240198a56090c07e823d047e3d02009c135002602fc12e40138026008c07e9267000214dc04a80d1003218d402081210042138428f8c7707da1c1483a8749007a02842fb8097035a16343c183ac807b066c44d4019800208f406881150016240447b803d1216240c2fb8cdf06f1004e011813504ba02fc93380130242010426080188083000429b80d11086015200cc00b120d004e09a825d017e499c0118537012a008427084db0a3e440c009804101ba012c00c80051b8e07342d381a311f601fa00cc00101ba036c0678095047a03440b681db1906078c13c80188097000429b802304ba004c020809509c202fc11e80d101fa058c231852b013e34ac49e832903250106000809509b61344316861f09c2034462f8191021e05b423181530d020632009c001012a136c12e84e1004604d488180210a3e02fc933853701a20324066808318be05b40f480051b8e169c0e6809f0026018c930899c8053009404a80c4804714dc01480010a6e008c04a852b01a206f40888c01009604d40fe8133010e025466c90b9016600143408041048d012e0008095004214dc29580d1004606f40888c0102a2058c0f4851f04ea035405f8025017609145068bdb10fd008e000809519b2008431684c701a203f401182e50a6e14ac2f2851f22fa345c3db899715a220140bb885b131d008e0008537012a3364010852b0bca147c09980d101fa02ec011803d023604b431a816b11f6047411a80ec804702ec7c8832b017e08f40d68f40803b3d040f7908503ba008a000c095000100561b6818c801b1a0433f82d300fa0b348dd82548003056c000801d028e038430f84d902c2051c000813f04924782000c001001a00540b080eb028e038430f806309b61364008812107da07a441c897712be267c02b899c802b003405f800101fa08f403181cd177a009400a8f3522fa028200ac2450486093c0d4400d800204ec10c80e7002a03ac11e800d0bea11540f384b309c2042c037823f1e990036000813b01ce03ac11e821901fa00340258f811e92090c01281ad09820a2a025c13b01c219e410c8e430a662bcc0f18212801b086400080fd001a11c4036400d843217d425c40018002003406385f5000208644a6400d84320072003c07318fa019a000c0070002056c2fa804a800f00040038d3b00be0db47f78363061601aa000c0071a76000410781a5023204440448366800f000402f815b000e0ddc10781a502220db400d8d55030e05cc2fd8171001a01940d881b7025604c415b82b103f217bc447400d828e05840e2820101d61d940e682b1014608a44788ed30b05001e003815b0be9001e7e0804d00963e84000852b06da0c840a380e10c423a6c0bc800d000e0a840718ea9064a3682026c04b000208b4118804d0d4a3a6c31080e1028e14cc7e0404d845a040c34c400180be056c000822d046206ac08082370d4a01340258e9b0c420c2c07080e7046603ac763404d8002056c0d581b505520aac7e08e43028e227c038400180be023c231804f000205d40ce85f103b2437424d4001809e051c29b805f011e118c22e80510502013407182b10a963a042a280ff104603e4000814f0185000607c805f001a001c08983331fc6104c19d80010ee5044e138804a81f3083c141400180020e141c58124809b051c07c804d117e02c2037c53d1e1d013e00a805f011e118c22e80510422056c00684d909c201bc0a5804f13aa04442fa816e811f014402f81570cfe1a0415d80f9009a009410f80b080a3017c012805102ae1a04879805f0106023c10b806a811f)))) (q (q (ReplayFast.packedGroup 5 0x2c0d0802f001e0364000808d1d9202ba013c67f0d02004c00581a1005e00a4007801d0aba00342d0401d805e19fc05f91e5188e074a00cc9fb13ba00ca001c005080e0fe4204800909b61344009800b01ea00dc001825f04e600644f481c913fe28140cb8ddc8033002426d800b081213441fc840701ea00dc0018273004a006400983ed08a236ac8a1822f0f460d2a00cc00909b6002c20484d107f2101c07a8037000609bc009802704e600640128021187e0a0401e83ed045e00fc022400387f20094004802109b6187c005840909a2101c07a8037004e120c140803d00260fb4002801d0cfe054c2d3845500060444015852b040236ac028804313d2011647989e6808730fc01fc1cd1b5238cc18980748057004c088800b008600f4012800500f200ac10a825b193e056415e8451013a08bc65580d51b4e00fc0778ed119a63a22015c4db0c3e004c02181110cfe1a0c00580f50c5a18a431281e90f3a08a415688bd0169000e26d867f0d06002c26880f5006e08341408043007a004c312800506a6011492887df13aa00ac05c80610332000c6e0401d87f20094004802109b6187c0058409080e03d40138043007a004c31686290c4a0fb4002804f009a0074340836d06ea054c0888dab0b4e1154078849500ee1aec38880511fa202b4146919101a9014661f81c9039607cc31991dd0a42414200ec0f502f21a1407280fb0a56011c00e404f993e08c43ce8dc7054600bc342404d87f2009400484db00161024268840701ea004c312804d08a236ac0dc81f9228607dc81781e50a560076017801c809b0fe4012800909b6187c005840909a2101c07a8037004e120c021803d002607ec340836d06ea054c088818f08aa328c179804d00a235bc6df8111009e139407b82051b19013e272804e80a3358c6ad819f1ae5013e088820519a635c2026c2f30222328c0f58fd11ae2368c6b48d8d09ca02f2013c0050be9000e078849500ee1ad435b870f224a1aac04d8003024e041c6f18de5058a46d2000c0270001012e0b38000808b05f4000404382a20002020c15f000100f60b18000805f05240004029827a0002008c0e90001003e06f8000801305740004005800205740008009020a0424002800f1872406c07484db002221e2007c001001203a40ae84e0800b000406880010012003c0748105021205240ae800b0052136c27081c5203203d400280a9055a0a7c8b38593022208bc00340098002059c004401983ae0432004c13702a6002c340867f03420024603808a8013004c09b815300160034000800902ba138426d8639000a00946d54009801604dc0a986810cfe) (ReplayFast.packedGroup 4 0x2442a28263040e00f4003800300b9003e0068111012a0014318800f0006006e042803d00e5003e00284e1021614ac0f380d4801b08e44d581110a560254010800d1dca05ec0bf818122e63f3c78b87f50e5604e40e380490fd63112006c239000205dc69d800d01aa04846a384e109b6065441a845501ba4162006cc0105e100060058001001e003400cc00300121382006c0010cfe1a040d0806b006a007c05f8013001a00740178147001e008c00c801b045a026462f853308da06d4168859f00710066000867f0d020684035801f017e004c006801d004a00bc0a3800f03f645e4058857f010e14ac2368d3b07da16b42fa803903ea0ddc1a587a30031008e000867f0d0206840358035003e0094009800f019a03741078231013207ec486857f01610076000802500261a04017867f001e009c0f380d3019a03741078231084a2ac4005806b004600c40fd8099003a32cc84f80030afd009e340867f004e06840054027801600042148005004a02fc009802f0052003c03580230aba003400f859d004e17e406580db0162317c1e84027803a007c000802500261a0433c80290cfe003c0fd822d18be08940b684d504350076000802f001e11ba000c0130d0200bc014867f001e002c0d08001003a1574013800d141e14c2000c67f0d02)) (q (ReplayFast.packedGroup 3 0x1c00a800a80130034025800909b5003600180010c3e001604a815280070044001803b0082003406084e0800700440078013000e001400580f500d6007c01880350616029413981f91c921a740c88133010e000c0b64005801e171400282390016001c00081c50ac9003e0038673000208ec005400d812a010402984e1005a31f2003c013001a00140038537012a00f400484e10a56000c0428274801b02540038537022208bc2958c00800f08bc088800d001e001c00280910035003e11c8007800e2792006c007017e0094006823918062c9c5ec86330bce191409490ac801b04bc00c4007822200040068005001e) (q (ReplayFast.packedGroup 1 0x136a003c0070006000404a8016800f00340018007000204bc0a984d906ae136c09d83f91b8e034c06e820f008e1e6c001812f0002054c09d80dd0c42) (ReplayFast.packedGroup 0 0x10006001c09b8004800f001c0048238800f003400380950082)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33579 : (runProg 6 (evenMask 217) (s33579,get4 s33579 0) p33579).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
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
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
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
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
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
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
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
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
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
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6557 := (m.poolC false [27, 46] [57] 0 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h40 h47 h55 h56 h63 h64 h76 h84 h90 h106 h107 h109 h110 h117 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u104 := (R u40 Z2030 40)
  have u42 := (R u106 Z2136 106)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s33579 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3923,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u76 Z797 76),(R (R (R Z5179 u20 20) u84 84) u117 117),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u106 Z1746 106),(R (R (R Z5792 u107 107) u109 109) u117 117),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u56 (R u40 Z2894 40) 56),Z6942,(R u56 (R u40 Z2894 40) 56),(R u56 (R u40 Z2894 40) 56)⟩⟩,⟨⟨(R u76 Z182 76),(R Z4407 u117 117),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1076,(R Z5314 u90 90),Z1076,Z1076⟩,⟨(R (R Z1921 u109 109) u117 117),Z6120,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u126 Z3203 126),Z7193,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4937 u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1245 57),Z5437,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u106 (R u76 Z2281 76) 106),Z6452,(R u106 (R u76 Z2281 76) 106),(R u106 (R u76 Z2281 76) 106)⟩,⟨Z3489,(R Z7433 u55 55),Z3489,Z3489⟩⟩,⟨⟨Z618,(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),Z618,Z618⟩,⟨(R u63 Z1560 63),Z5596,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R Z2611 u122 122),Z6802,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3719,(R (R Z7694 u28 28) u47 47),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4132 u20 20) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z853 65),(R Z5214 u109 109),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1790,(R Z5830 u109 109),Z1790,Z1790⟩,⟨(R u121 Z2957 121),(R Z6992 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z287,Z4527,Z287,Z287⟩,⟨Z1112,(R Z5345 u90 90),Z1112,Z1112⟩,⟨(R Z1975 u110 110),Z6208,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3322,(R Z7248 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z440,Z4966,Z440,Z440⟩,⟨Z1361,(R Z5460 u117 117),Z1361,Z1361⟩,⟨(R u62 Z2356 62),(R Z6548 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3546,Z7472,Z3546,Z3546⟩⟩,⟨⟨Z659,(R (R (R Z5098 u20 20) u84 84) u117 117),Z659,Z659⟩,⟨(R Z1605 u127 127),(R Z5630 u109 109),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2663,(R (R Z6847 u28 28) u55 55),Z2663,Z2663⟩,⟨Z3763,(R (R Z7740 u28 28) u55 55),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4168 u20 20) u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5249 u107 107),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u40 Z1825 40),Z5976,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R (R Z7035 u47 47) u55 55),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4635 u109 109) u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1135 7),(R Z5367 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u56 (R u40 Z2044 40) 56),(R Z6284 u47 47),(R u56 (R u40 Z2044 40) 56),(R u56 (R u40 Z2044 40) 56)⟩,⟨Z3372,(R (R Z7291 u47 47) u55 55),Z3372,Z3372⟩⟩,⟨⟨Z519,(R Z5004 u109 109),Z519,Z519⟩,⟨Z1390,Z5494,Z1390,Z1390⟩,⟨Z2487,Z6648,Z2487,Z2487⟩,⟨Z3609,(R Z7519 u47 47),Z3609,Z3609⟩⟩,⟨⟨(R Z703 u110 110),(R (R (R Z5123 u20 20) u84 84) u117 117),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1650,(R Z5678 u107 107),Z1650,Z1650⟩,⟨(R Z2713 u120 120),(R (R Z6882 u47 47) u55 55),(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3827,(R (R (R Z7767 u28 28) u47 47) u55 55),Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z88,(R Z4264 u90 90),Z88,Z88⟩,⟨Z1032,(R (R Z5281 u107 107) u117 117),Z1032,Z1032⟩,⟨Z1859,Z6040,Z1859,Z1859⟩,⟨Z3114,(R Z7117 u55 55),Z3114,Z3114⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4905 u20 20) u84 84) u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1182,(R Z5406 u90 90),Z1182,Z1182⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),Z6360,(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,⟨Z3422,(R (R Z7359 u28 28) u47 47),Z3422,Z3422⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z5059 u20 20) u84 84),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1495,(R Z5534 u109 109),Z1495,Z1495⟩,⟨Z2560,(R Z6738 u28 28),Z2560,Z2560⟩,⟨Z3645,(R Z7589 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5146 u20 20) u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1698 65),(R Z5725 u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z6900 u55 55),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,⟨Z3868,(R Z7820 u47 47),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4087 u107 107),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u76 Z803 76),(R (R (R Z5188 u20 20) u84 84) u117 117),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u106 Z1753 106),(R Z5800 u107 107),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u57 Z2935 57),Z6950,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4439 u109 109),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1088,(R Z5320 u90 90),Z1088,Z1088⟩,⟨(R u40 Z1925 40),Z6144,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),Z7206,(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4944 u90 90) u109 109),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1277 121),Z5443,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2285,Z6472,Z2285,Z2285⟩,⟨Z3501,(R Z7446 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z625,(R (R (R Z5083 u20 20) u84 84) u90 90),Z625,Z625⟩,⟨(R u63 Z1566 63),Z5602,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2633,Z6814,Z2633,Z2633⟩,⟨Z3729,Z7705,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4138 u20 20) u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z864,Z5220,Z864,Z864⟩,⟨Z1797,(R Z5843 u117 117),Z1797,Z1797⟩,⟨(R u121 Z2961 121),(R Z6997 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z291,Z4548,Z291,Z291⟩,⟨Z1116,(R Z5350 u90 90),Z1116,Z1116⟩,⟨(R u40 (R u7 Z1984 7) 40),Z6236,(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨Z3328,(R (R Z7256 u28 28) u55 55),Z3328,Z3328⟩⟩,⟨⟨(R (R Z464 u12 12) u42 42),Z4977,(R (R Z464 u12 12) u42 42),(R (R Z464 u12 12) u42 42)⟩,⟨Z1370,(R Z5475 u107 107),Z1370,Z1370⟩,⟨(R u62 Z2368 62),(R (R Z6568 u28 28) u55 55),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3563,(R Z7485 u55 55),Z3563,Z3563⟩⟩,⟨⟨Z670,(R (R (R Z5107 u20 20) u84 84) u109 109),Z670,Z670⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5636,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u56 Z2667 56),(R Z6855 u55 55),(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3780,(R Z7746 u28 28),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4182 u20 20) u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z940 u20 20),(R Z5254 u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u40 Z1831 40),(R Z5992 u28 28),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u57 Z3033 57),Z7054,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z320 71),Z4651,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1146 7),(R (R Z5383 u90 90) u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2095 57),Z6300,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3380,Z7300,Z3380,Z3380⟩⟩,⟨⟨(R u76 Z573 76),(R Z5008 u117 117),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u76 Z1426 76),Z5509,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R Z2504 u104 104) u110 110),(R Z6692 u47 47),(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,⟨Z3615,(R (R Z7528 u28 28) u47 47),Z3615,Z3615⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5130 u20 20) u84 84) u109 109),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1655,(R Z5685 u109 109),Z1655,Z1655⟩,⟨(R (R Z2718 u84 84) u120 120),Z6887,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3833,Z7778,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4290 u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1044,(R Z5287 u109 109),Z1044,Z1044⟩,⟨(R Z1866 u104 104),Z6056,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R Z3118 u122 122),(R Z7142 u47 47),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4910 u20 20) u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1203 u20 20),(R Z5422 u107 107),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2212 u47 47),(R Z6392 u47 47),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3430,Z7377,Z3430,Z3430⟩⟩,⟨⟨(R u76 Z592 76),(R (R (R Z5064 u20 20) u84 84) u107 107),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1499,(R (R Z5551 u107 107) u109 109),Z1499,Z1499⟩,⟨Z2581,Z6755,Z2581,Z2581⟩,⟨Z3663,(R (R Z7594 u28 28) u47 47),Z3663,Z3663⟩⟩,⟨⟨Z758,(R (R (R Z5160 u20 20) u84 84) u107 107),Z758,Z758⟩,⟨(R u65 Z1704 65),(R Z5730 u109 109),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u62 Z2790 62),Z6911,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3876,(R Z7829 u55 55),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4115,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z817 1),(R Z5201 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u106 Z1758 106),(R (R Z5812 u107 107) u117 117),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u57 Z2941 57),(R Z6972 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4464,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1101 u30 30),(R Z5325 u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u40 Z1937 40),Z6172,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u126 Z3303 126),Z7227,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4952,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5448,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2304,Z6500,Z2304,Z2304⟩,⟨Z3519,(R Z7451 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R Z647 u109 109),(R (R Z5089 u20 20) u84 84),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1585,(R (R Z5617 u107 107) u109 109),Z1585,Z1585⟩,⟨Z2646,Z6832,Z2646,Z2646⟩,⟨Z3737,(R Z7727 u47 47),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4144 u20 20) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z884,Z5233,Z884,Z884⟩,⟨(R Z1816 u107 107),(R Z5864 u117 117),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7006 u47 47),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z295,(R Z4614 u107 107),Z295,Z295⟩,⟨Z1123,(R Z5356 u90 90),Z1123,Z1123⟩,⟨(R u71 Z2019 71),Z6248,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3339,(R Z7264 u55 55),Z3339,Z3339⟩⟩,⟨⟨(R u76 Z477 76),(R Z4983 u109 109),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1376,(R Z5482 u109 109),Z1376,Z1376⟩,⟨(R (R Z2451 u109 109) u127 127),Z6588,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3570,Z7505,Z3570,Z3570⟩⟩,⟨⟨Z679,(R (R Z5113 u20 20) u84 84),Z679,Z679⟩,⟨Z1637,(R Z5648 u117 117),Z1637,Z1637⟩,⟨(R u56 Z2677 56),Z6863,(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3801,(R Z7752 u28 28),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4203,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z958,Z5261,Z958,Z958⟩,⟨Z1838,Z6004,Z1838,Z1838⟩,⟨(R u121 Z3059 121),Z7068,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4666,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1165 71),(R (R Z5390 u90 90) u109 109),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6316,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3386,Z7311,Z3386,Z3386⟩⟩,⟨⟨(R u76 Z578 76),(R (R Z5032 u109 109) u117 117),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5514,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u57 Z2512 57),(R Z6712 u55 55),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3620,(R Z7536 u47 47),Z3620,Z3620⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5134 u20 20) u84 84) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1659,(R Z5694 u117 117),Z1659,Z1659⟩,⟨(R (R Z2741 u55 55) u61 61),(R Z6891 u28 28),(R (R Z2741 u55 55) u61 61),(R (R Z2741 u55 55) u61 61)⟩,⟨Z3858,(R Z7793 u55 55),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4316,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1051,Z5293,Z1051,Z1051⟩,⟨Z1871,Z6072,Z1871,Z1871⟩,⟨(R Z3123 u122 122),(R Z7155 u47 47),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R (R Z4916 u20 20) u84 84),(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5426,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2248,(R Z6409 u28 28),Z2248,Z2248⟩,⟨Z3451,Z7400,Z3451,Z3451⟩⟩,⟨⟨(R u76 Z596 76),(R (R Z5068 u20 20) u84 84),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u126 Z1541 126),(R Z5573 u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2586,Z6770,Z2586,Z2586⟩,⟨Z3677,Z7614,Z3677,Z3677⟩⟩,⟨⟨(R Z779 u12 12),(R (R (R Z5166 u20 20) u84 84) u109 109),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1724,Z5736,Z1724,Z1724⟩,⟨(R u126 Z2818 126),Z6923,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3880,(R Z7851 u55 55),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4124 u20 20) u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z845 65),Z5208,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1770,(R Z5823 u109 109),Z1770,Z1770⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6981 u55 55),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z267,Z4506,Z267,Z267⟩,⟨Z1107,(R Z5340 u90 90),Z1107,Z1107⟩,⟨Z1969,Z6188,Z1969,Z1969⟩,⟨Z3318,Z7240,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z427 65),(R Z4958 u109 109),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1353,(R Z5456 u109 109),Z1353,Z1353⟩,⟨(R (R Z2319 u47 47) u61 61),(R Z6524 u47 47),(R (R Z2319 u47 47) u61 61),(R (R Z2319 u47 47) u61 61)⟩,⟨Z3530,Z7464,Z3530,Z3530⟩⟩,⟨⟨Z652,(R (R (R Z5094 u20 20) u84 84) u109 109),Z652,Z652⟩,⟨(R Z1601 u127 127),(R Z5625 u109 109),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2658,(R Z6839 u28 28),Z2658,Z2658⟩,⟨Z3756,(R Z7734 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z4160 u20 20) u84 84) u109 109),Z35,Z35⟩,⟨Z909,Z5241,Z909,Z909⟩,⟨Z1820,Z5960,Z1820,Z1820⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7018,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4626 u109 109),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1127,(R Z5361 u90 90),Z1127,Z1127⟩,⟨(R Z2024 u104 104),Z6264,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3353,Z7276,Z3353,Z3353⟩⟩,⟨⟨Z493,Z4989,Z493,Z493⟩,⟨Z1381,Z5488,Z1381,Z1381⟩,⟨(R u40 Z2465 40),(R Z6620 u47 47),(R u40 Z2465 40),(R u40 Z2465 40)⟩,⟨Z3589,Z7514,Z3589,Z3589⟩⟩,⟨⟨Z692,(R (R (R Z5119 u20 20) u84 84) u109 109),Z692,Z692⟩,⟨Z1641,Z5661,Z1641,Z1641⟩,⟨Z2694,(R Z6868 u55 55),Z2694,Z2694⟩,⟨Z3808,(R (R Z7763 u28 28) u47 47),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4236,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z967 u84 84),Z5266,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1852,Z6024,Z1852,Z1852⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7081 u55 55),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),Z4702,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1172 71),(R Z5397 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),(R Z6348 u55 55),(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,⟨Z3413,Z7325,Z3413,Z3413⟩⟩,⟨⟨(R u76 Z582 76),Z5040,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5519,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u121 Z2541 121),Z6720,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3637,(R Z7561 u47 47),Z3637,Z3637⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z5141 u20 20) u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1689 65),(R Z5718 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u62 (R u56 Z2774 56) 62),Z6895,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,⟨Z3862,Z7799,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4362,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1072 u117 117),(R Z5299 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1893,Z6104,Z1893,Z1893⟩,⟨(R u126 Z3195 126),Z7179,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z361 71),Z4922,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1235,Z5432,Z1235,Z1235⟩,⟨(R (R Z2266 u12 12) u42 42),Z6424,(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨Z3469,(R Z7408 u47 47),Z3469,Z3469⟩⟩,⟨⟨Z606,(R (R (R Z5074 u20 20) u84 84) u90 90),Z606,Z606⟩,⟨Z1554,(R Z5590 u109 109),Z1554,Z1554⟩,⟨Z2605,Z6789,Z2605,Z2605⟩,⟨Z3692,(R Z7672 u55 55),Z3692,Z3692⟩⟩,⟨⟨Z788,(R (R Z5172 u20 20) u84 84),Z788,Z788⟩,⟨(R u106 Z1740 106),(R Z5743 u117 117),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z6931 u55 55),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3967,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z799,(R (R Z5181 u20 20) u84 84),Z799,Z799⟩,⟨(R u106 Z1749 106),(R Z5796 u107 107),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u56 (R u40 Z2897 40) 56),(R Z6943 u47 47),(R u56 (R u40 Z2897 40) 56),(R u56 (R u40 Z2897 40) 56)⟩⟩,⟨⟨(R u76 Z185 76),(R Z4408 u117 117),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1077,(R Z5316 u90 90),Z1077,Z1077⟩,⟨(R (R Z1922 u109 109) u117 117),Z6124,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u126 Z3208 126),Z7195,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4938 u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 Z1248 57),Z5438,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u106 Z2282 106),(R Z6456 u28 28),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3491,Z7437,Z3491,Z3491⟩⟩,⟨⟨Z620,(R (R (R (R Z5080 u20 20) u84 84) u90 90) u109 109),Z620,Z620⟩,⟨(R u63 Z1562 63),(R Z5599 u107 107),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R Z2612 u122 122),(R Z6805 u55 55),(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3722,(R Z7695 u28 28),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4134 u20 20) u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z854 65),Z5215,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1791,(R (R Z5833 u109 109) u117 117),Z1791,Z1791⟩,⟨(R u121 Z2958 121),(R Z6993 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z288,Z4530,Z288,Z288⟩,⟨Z1113,(R Z5346 u90 90),Z1113,Z1113⟩,⟨(R (R Z1976 u104 104) u110 110),Z6212,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨Z3323,(R Z7250 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z446,Z4968,Z446,Z446⟩,⟨(R Z1363 u28 28),Z5462,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u62 Z2358 62),(R Z6553 u28 28),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3547,(R Z7473 u55 55),Z3547,Z3547⟩⟩,⟨⟨Z663,(R (R Z5100 u20 20) u84 84),Z663,Z663⟩,⟨Z1606,Z5632,Z1606,Z1606⟩,⟨Z2664,Z6849,Z2664,Z2664⟩,⟨Z3775,(R Z7741 u28 28),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4170 u20 20) u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5250 u109 109),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1827,Z5980,Z1827,Z1827⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7042,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4642 u109 109),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1137 7),(R Z5368 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u56 (R u40 Z2047 40) 56),Z6288,(R u56 (R u40 Z2047 40) 56),(R u56 (R u40 Z2047 40) 56)⟩,⟨Z3373,Z7293,Z3373,Z3373⟩⟩,⟨⟨(R u76 Z522 76),Z5005,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1391,(R Z5495 u117 117),Z1391,Z1391⟩,⟨Z2490,(R Z6652 u55 55),Z2490,Z2490⟩,⟨Z3610,Z7520,Z3610,Z3610⟩⟩,⟨⟨(R Z704 u110 110),(R (R Z5125 u20 20) u84 84),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1652,(R Z5680 u109 109),Z1652,Z1652⟩,⟨(R (R Z2714 u84 84) u120 120),Z6884,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3828,(R (R Z7768 u28 28) u55 55),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4266 u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1034,(R Z5283 u107 107),Z1034,Z1034⟩,⟨Z1860,Z6044,Z1860,Z1860⟩,⟨Z3115,(R Z7127 u55 55),Z3115,Z3115⟩⟩,⟨⟨Z334,(R (R Z4906 u20 20) u84 84),Z334,Z334⟩,⟨Z1184,(R (R Z5413 u90 90) u117 117),Z1184,Z1184⟩,⟨Z2193,Z6368,Z2193,Z2193⟩,⟨Z3425,(R Z7360 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u76 Z589 76),(R (R Z5060 u20 20) u84 84),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1496,Z5536,Z1496,Z1496⟩,⟨Z2564,Z6741,Z2564,Z2564⟩,⟨Z3647,(R Z7590 u28 28),Z3647,Z3647⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R (R Z5157 u20 20) u84 84) u107 107) u109 109),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1700 65),(R Z5726 u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6904,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3873,(R Z7822 u55 55),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4091 u109 109),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z808,(R Z5193 u90 90),Z808,Z808⟩,⟨(R u106 Z1755 106),(R (R Z5803 u107 107) u117 117),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u57 Z2936 57),(R Z6956 u47 47),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4443,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1089,(R Z5321 u90 90),Z1089,Z1089⟩,⟨(R u40 Z1926 40),Z6148,(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),Z7208,(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4945 u90 90),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u121 Z1279 121),(R Z5445 u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u76 Z2286 76),(R Z6484 u47 47),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3503,(R Z7447 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z628,(R (R (R (R Z5084 u20 20) u84 84) u90 90) u117 117),Z628,Z628⟩,⟨(R u63 Z1572 63),Z5603,(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R Z2634 u55 55),Z6818,(R Z2634 u55 55),(R Z2634 u55 55)⟩,⟨Z3732,Z7714,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4139 u20 20) u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z873,Z5222,Z873,Z873⟩,⟨(R Z1813 u107 107),Z5845,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u121 Z2962 121),(R (R Z6998 u28 28) u47 47),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z292,(R Z4595 u107 107),Z292,Z292⟩,⟨Z1118,(R Z5352 u90 90),Z1118,Z1118⟩,⟨(R u7 Z1990 7),Z6240,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3331,Z7257,Z3331,Z3331⟩⟩,⟨⟨(R u76 Z467 76),Z4979,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1372,(R (R Z5477 u107 107) u117 117),Z1372,Z1372⟩,⟨(R (R (R Z2448 u107 107) u109 109) u127 127),Z6572,(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R Z2448 u107 107) u109 109) u127 127)⟩,⟨Z3564,(R Z7488 u55 55),Z3564,Z3564⟩⟩,⟨⟨(R Z676 u30 30),(R (R Z5108 u20 20) u84 84),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5638,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2668,Z6856,Z2668,Z2668⟩,⟨Z3783,(R (R Z7747 u28 28) u55 55),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4183 u20 20) u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z941 u20 20),Z5256,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u40 Z1835 40),Z5996,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u57 Z3034 57),Z7059,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4658 u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1158 71),(R (R Z5384 u90 90) u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2100 57),Z6304,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3382,Z7303,Z3382,Z3382⟩⟩,⟨⟨(R u76 Z574 76),(R Z5023 u107 107),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1427,Z5510,Z1427,Z1427⟩,⟨(R (R Z2506 u104 104) u110 110),(R Z6700 u55 55),(R (R Z2506 u104 104) u110 110),(R (R Z2506 u104 104) u110 110)⟩,⟨Z3616,(R Z7529 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5131 u20 20) u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1656,Z5687,Z1656,Z1656⟩,⟨Z2729,Z6888,Z2729,Z2729⟩,⟨Z3835,(R Z7779 u47 47),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4294 u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1047,(R (R Z5288 u109 109) u117 117),Z1047,Z1047⟩,⟨Z1868,Z6060,Z1868,Z1868⟩,⟨(R Z3119 u122 122),Z7148,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R (R (R Z4913 u20 20) u84 84) u109 109),(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨Z1222,(R Z5423 u109 109),Z1222,Z1222⟩,⟨(R Z2215 u47 47),(R Z6400 u55 55),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3441,Z7379,Z3441,Z3441⟩⟩,⟨⟨(R u76 Z593 76),(R (R (R Z5065 u20 20) u84 84) u109 109),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u126 Z1530 126),(R Z5557 u107 107),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2582,Z6757,Z2582,Z2582⟩,⟨Z3665,(R Z7595 u28 28),Z3665,Z3665⟩⟩,⟨⟨Z768,(R (R (R (R Z5161 u20 20) u84 84) u107 107) u117 117),Z768,Z768⟩,⟨Z1706,Z5732,Z1706,Z1706⟩,⟨(R u62 Z2792 62),(R Z6916 u55 55),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3877,(R (R Z7831 u47 47) u55 55),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4121 u20 20) u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z823 1),(R Z5202 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1761,(R Z5817 u109 109),Z1761,Z1761⟩,⟨(R u57 Z2945 57),Z6973,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4469,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1102 u30 30),(R Z5327 u90 90),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1949,Z6176,Z1949,Z1949⟩,⟨(R u126 Z3306 126),(R Z7237 u55 55),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4953,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1312 u28 28),(R Z5450 u117 117),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2313,Z6508,Z2313,Z2313⟩,⟨Z3521,(R (R Z7452 u28 28) u55 55),Z3521,Z3521⟩⟩,⟨⟨(R Z649 u109 109),(R (R Z5090 u20 20) u84 84),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨Z1590,(R Z5618 u107 107),Z1590,Z1590⟩,⟨Z2649,Z6835,Z2649,Z2649⟩,⟨Z3738,(R Z7729 u55 55),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4146 u20 20) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z885 u20 20),(R Z5238 u107 107),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1817 u107 107),Z5918,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7008 u55 55),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z296,(R Z4615 u107 107),Z296,Z296⟩,⟨Z1124,(R Z5357 u90 90),Z1124,Z1124⟩,⟨(R u71 Z2021 71),Z6252,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3341,Z7266,Z3341,Z3341⟩⟩,⟨⟨(R u106 (R u76 Z479 76) 106),Z4984,(R u106 (R u76 Z479 76) 106),(R u106 (R u76 Z479 76) 106)⟩,⟨Z1377,(R Z5483 u109 109),Z1377,Z1377⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z6592 u47 47),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3572,(R Z7511 u55 55),Z3572,Z3572⟩⟩,⟨⟨Z680,(R (R Z5115 u20 20) u84 84),Z680,Z680⟩,⟨Z1638,(R Z5655 u109 109),Z1638,Z1638⟩,⟨(R u56 Z2678 56),Z6865,(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3803,(R (R Z7753 u28 28) u55 55),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4219 u107 107),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z961,Z5262,Z961,Z961⟩,⟨Z1846,Z6008,Z1846,Z1846⟩,⟨Z3071,Z7073,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z326 71),Z4667,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1167 71),(R (R Z5391 u90 90) u109 109),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u106 Z2164 106),Z6324,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3388,Z7313,Z3388,Z3388⟩⟩,⟨⟨(R u76 Z579 76),(R Z5034 u109 109),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1447,Z5515,Z1447,Z1447⟩,⟨(R u57 Z2515 57),Z6713,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3632,Z7548,Z3632,Z3632⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z5136 u20 20) u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1663 1),Z5696,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2743 u55 55) u61 61),Z6892,(R (R Z2743 u55 55) u61 61),(R (R Z2743 u55 55) u61 61)⟩,⟨Z3859,(R Z7794 u47 47),Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z141,Z4322,Z141,Z141⟩,⟨Z1054,(R Z5294 u117 117),Z1054,Z1054⟩,⟨Z1879,Z6076,Z1879,Z1879⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7157 u55 55),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4917 u20 20) u84 84) u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1232 u120 120),(R Z5427 u117 117),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2250,(R Z6412 u28 28),Z2250,Z2250⟩,⟨Z3452,Z7403,Z3452,Z3452⟩⟩,⟨⟨(R u76 Z597 76),(R (R (R Z5069 u20 20) u84 84) u117 117),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u126 Z1542 126),Z5575,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2590,Z6772,Z2590,Z2590⟩,⟨Z3689,(R (R Z7631 u47 47) u55 55),Z3689,Z3689⟩⟩,⟨⟨(R Z780 u12 12),(R (R (R Z5167 u20 20) u84 84) u109 109),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1734 u42 42),Z5738,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R (R Z2821 u117 117) u120 120),Z6925,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨Z3881,(R (R Z7852 u47 47) u55 55),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4126 u20 20) u84 84) u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z847 65),Z5209,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1773,(R (R Z5824 u109 109) u117 117),Z1773,Z1773⟩,⟨(R u121 Z2954 121),(R Z6982 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z268,(R Z4518 u107 107),Z268,Z268⟩,⟨Z1108,(R Z5341 u90 90),Z1108,Z1108⟩,⟨(R (R Z1971 u104 104) u110 110),Z6192,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨Z3319,Z7241,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z428 65),Z4959,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1355,Z5457,Z1355,Z1355⟩,⟨(R Z2320 u61 61),(R Z6532 u55 55),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3531,(R Z7465 u47 47),Z3531,Z3531⟩⟩,⟨⟨Z653,(R (R Z5095 u20 20) u84 84),Z653,Z653⟩,⟨(R Z1602 u127 127),(R Z5626 u109 109),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2660,(R Z6840 u28 28),Z2660,Z2660⟩,⟨Z3759,(R Z7737 u28 28),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4162 u20 20) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5243 u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1822,Z5964,Z1822,Z1822⟩,⟨(R u57 Z3020 57),(R Z7021 u55 55),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4627 u109 109),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1128,(R (R Z5364 u90 90) u107 107),Z1128,Z1128⟩,⟨(R u56 (R u40 Z2036 40) 56),Z6268,(R u56 (R u40 Z2036 40) 56),(R u56 (R u40 Z2036 40) 56)⟩,⟨Z3355,(R Z7277 u55 55),Z3355,Z3355⟩⟩,⟨⟨(R Z514 u12 12),Z4991,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1384,Z5489,Z1384,Z1384⟩,⟨(R u40 Z2469 40),(R Z6628 u55 55),(R u40 Z2469 40),(R u40 Z2469 40)⟩,⟨Z3591,Z7515,Z3591,Z3591⟩⟩,⟨⟨(R Z700 u110 110),(R (R Z5120 u20 20) u84 84),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1642,(R (R Z5672 u107 107) u109 109),Z1642,Z1642⟩,⟨Z2695,(R Z6878 u47 47),Z2695,Z2695⟩,⟨Z3809,(R Z7764 u28 28),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4240 u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z968 u84 84),(R (R Z5277 u107 107) u109 109),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1853,(R Z6028 u55 55),Z1853,Z1853⟩,⟨(R (R Z3097 u28 28) u64 64),Z7084,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4714 u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1174 71),(R (R Z5399 u90 90) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),Z6352,(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨Z3415,(R Z7342 u55 55),Z3415,Z3415⟩⟩,⟨⟨(R u76 Z583 76),(R Z5043 u117 117),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5521,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u121 Z2542 121),Z6724,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3641,(R Z7568 u28 28),Z3641,Z3641⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5142 u20 20) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1692 65),(R Z5719 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u62 Z2777 62),Z6897,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3863,(R Z7802 u55 55),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4380,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R Z1073 u117 117),Z5301,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1898,Z6108,Z1898,Z1898⟩,⟨(R u126 Z3197 126),Z7181,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z362 71),Z4925,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 Z1239 57),(R Z5434 u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2268 u12 12) u42 42),Z6428,(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,⟨Z3470,(R Z7413 u28 28),Z3470,Z3470⟩⟩,⟨⟨Z609,(R (R (R Z5075 u20 20) u84 84) u90 90),Z609,Z609⟩,⟨Z1555,Z5591,Z1555,Z1555⟩,⟨(R Z2607 u122 122),Z6794,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3696,(R Z7684 u55 55),Z3696,Z3696⟩⟩,⟨⟨(R u76 Z791 76),(R (R Z5173 u20 20) u84 84),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1741,(R Z5748 u117 117),Z1741,Z1741⟩,⟨(R (R Z2876 u120 120) u127 127),Z6932,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4052 u20 20) u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z800,(R (R (R Z5183 u20 20) u84 84) u117 117),Z800,Z800⟩,⟨Z1750,(R Z5797 u107 107),Z1750,Z1750⟩,⟨(R (R u56 (R Z2900 u55 55) 56) u64 64),(R Z6945 u55 55),(R (R u56 (R Z2900 u55 55) 56) u64 64),(R (R u56 (R Z2900 u55 55) 56) u64 64)⟩⟩,⟨⟨(R Z190 u84 84),Z4414,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1079,(R (R Z5318 u90 90) u107 107),Z1079,Z1079⟩,⟨(R (R Z1923 u109 109) u117 117),Z6128,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),(R Z7201 u55 55),(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨Z387,(R Z4939 u90 90),Z387,Z387⟩,⟨(R u121 Z1274 121),(R Z5439 u117 117),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u106 (R u76 Z2283 76) 106),Z6460,(R u106 (R u76 Z2283 76) 106),(R u106 (R u76 Z2283 76) 106)⟩,⟨Z3498,(R Z7443 u55 55),Z3498,Z3498⟩⟩,⟨⟨Z621,(R (R (R Z5081 u20 20) u84 84) u90 90),Z621,Z621⟩,⟨(R u63 Z1563 63),(R Z5600 u109 109),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2613,(R Z6808 u28 28),Z2613,Z2613⟩,⟨Z3725,(R (R Z7696 u28 28) u55 55),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4135 u20 20) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z856 65),Z5216,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1792,(R Z5839 u117 117),Z1792,Z1792⟩,⟨(R u121 Z2959 121),(R Z6994 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z289,(R Z4539 u117 117),Z289,Z289⟩,⟨Z1114,(R Z5347 u90 90),Z1114,Z1114⟩,⟨Z1977,(R Z6224 u47 47),Z1977,Z1977⟩,⟨Z3324,(R (R Z7254 u28 28) u47 47),Z3324,Z3324⟩⟩,⟨⟨(R Z461 u12 12),(R Z4971 u109 109),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R Z1364 u28 28),(R (R Z5473 u107 107) u109 109),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u62 Z2362 62),(R (R Z6557 u28 28) u47 47),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3548,(R Z7476 u47 47),Z3548,Z3548⟩⟩,⟨⟨Z665,(R (R Z5102 u20 20) u84 84),Z665,Z665⟩,⟨Z1614,Z5633,Z1614,Z1614⟩,⟨Z2665,Z6852,Z2665,Z2665⟩,⟨Z3776,(R Z7742 u28 28),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4172 u20 20) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z917,Z5251,Z917,Z917⟩,⟨(R u40 Z1829 40),Z5984,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7044,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4643 u109 109),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1141 7),(R Z5371 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u40 Z2052 40),(R Z6292 u55 55),(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨Z3375,(R Z7297 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u76 Z525 76),Z5006,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1392,Z5497,Z1392,Z1392⟩,⟨(R (R Z2501 u104 104) u110 110),(R Z6664 u47 47),(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,⟨Z3613,(R Z7521 u55 55),Z3613,Z3613⟩⟩,⟨⟨Z705,(R (R Z5127 u20 20) u84 84),Z705,Z705⟩,⟨Z1653,(R Z5681 u109 109),Z1653,Z1653⟩,⟨(R (R Z2715 u84 84) u120 120),Z6885,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3829,Z7769,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4278 u90 90) u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1038,(R Z5285 u109 109),Z1038,Z1038⟩,⟨Z1864,Z6048,Z1864,Z1864⟩,⟨Z3116,(R Z7129 u28 28),Z3116,Z3116⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4908 u20 20) u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u56 Z1197 56),Z5419,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2198,Z6376,Z2198,Z2198⟩,⟨Z3427,(R Z7367 u47 47),Z3427,Z3427⟩⟩,⟨⟨(R u76 Z590 76),(R (R Z5061 u20 20) u84 84),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1497,(R Z5538 u117 117),Z1497,Z1497⟩,⟨Z2567,Z6744,Z2567,Z2567⟩,⟨Z3649,(R Z7591 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5158 u20 20) u84 84) u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1701 65),(R Z5727 u109 109),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6905,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3874,(R Z7827 u47 47),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4098,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z811,(R (R Z5199 u90 90) u107 107),Z811,Z811⟩,⟨(R u106 Z1756 106),(R Z5805 u107 107),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u57 Z2939 57),(R Z6958 u55 55),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4455 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1098 u30 30),(R Z5322 u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u40 Z1928 40),(R Z6160 u47 47),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R (R u63 (R (R (R Z3235 u47 47) u55 55) u61 61) 63) u64 64),(R Z7217 u28 28),(R (R u63 (R (R (R Z3235 u47 47) u55 55) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3235 u47 47) u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4946 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1280 121),(R Z5446 u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u76 Z2287 76),Z6488,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3505,(R Z7449 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z631,(R (R (R Z5086 u20 20) u84 84) u90 90),Z631,Z631⟩,⟨Z1574,(R Z5604 u117 117),Z1574,Z1574⟩,⟨Z2643,Z6830,Z2643,Z2643⟩,⟨Z3733,(R Z7715 u47 47),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4140 u20 20) u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z881,Z5224,Z881,Z881⟩,⟨Z1814,(R Z5848 u117 117),Z1814,Z1814⟩,⟨(R u121 Z2963 121),(R Z6999 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z293,(R Z4598 u107 107),Z293,Z293⟩,⟨Z1119,(R (R Z5354 u90 90) u107 107),Z1119,Z1119⟩,⟨(R u71 Z2016 71),Z6244,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3333,Z7258,Z3333,Z3333⟩⟩,⟨⟨(R u106 (R u76 Z470 76) 106),Z4980,(R u106 (R u76 Z470 76) 106),(R u106 (R u76 Z470 76) 106)⟩,⟨Z1373,(R Z5479 u107 107),Z1373,Z1373⟩,⟨(R (R Z2449 u107 107) u109 109),Z6576,(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3566,(R Z7491 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R Z677 u30 30),(R (R Z5109 u20 20) u84 84),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5639 u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u56 Z2671 56),Z6859,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3787,(R Z7750 u28 28),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4184 u20 20) u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z942 u20 20),(R Z5259 u107 107),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u40 Z1836 40),Z6000,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u121 Z3046 121),Z7061,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4659 u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1161 71),(R (R (R Z5386 u90 90) u107 107) u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2102 57),Z6308,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3384,(R Z7306 u55 55),Z3384,Z3384⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z5025 u107 107) u117 117),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u76 Z1430 76),(R Z5512 u107 107),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2507,(R (R Z6705 u47 47) u55 55),Z2507,Z2507⟩,⟨Z3617,(R (R Z7530 u28 28) u55 55),Z3617,Z3617⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5132 u20 20) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1657,(R Z5689 u117 117),Z1657,Z1657⟩,⟨Z2738,Z6889,Z2738,Z2738⟩,⟨Z3837,(R Z7781 u55 55),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4306 u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1049,(R Z5290 u109 109),Z1049,Z1049⟩,⟨(R Z1869 u104 104),(R Z6064 u28 28),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R Z3120 u122 122),(R Z7151 u55 55),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4914 u20 20) u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1229 u84 84),Z5424,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2242,Z6404,Z2242,Z2242⟩,⟨Z3443,(R Z7382 u55 55),Z3443,Z3443⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z5066 u20 20) u84 84),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u126 Z1535 126),(R (R Z5562 u109 109) u117 117),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2584,Z6760,Z2584,Z2584⟩,⟨Z3670,(R (R Z7596 u28 28) u55 55),Z3670,Z3670⟩⟩,⟨⟨Z772,(R (R (R Z5163 u20 20) u84 84) u107 107),Z772,Z772⟩,⟨Z1712,Z5733,Z1712,Z1712⟩,⟨(R u126 Z2815 126),Z6918,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3878,(R Z7837 u47 47),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4122 u20 20) u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z840 65),(R (R Z5204 u90 90) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1765,(R (R Z5819 u109 109) u117 117),Z1765,Z1765⟩,⟨(R u57 Z2946 57),Z6976,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4490,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1103,(R (R Z5332 u90 90) u109 109),Z1103,Z1103⟩,⟨Z1956,Z6180,Z1956,Z1956⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7238 u28 28),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z422 65),Z4954,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5452,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R Z2316 u47 47) u61 61),Z6512,(R (R Z2316 u47 47) u61 61),(R (R Z2316 u47 47) u61 61)⟩,⟨Z3524,Z7454,Z3524,Z3524⟩⟩,⟨⟨(R Z650 u109 109),(R (R Z5091 u20 20) u84 84),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1591,(R Z5619 u107 107),Z1591,Z1591⟩,⟨Z2651,(R Z6836 u47 47),Z2651,Z2651⟩,⟨Z3739,(R (R Z7731 u47 47) u55 55),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4154 u20 20) u84 84) u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z887 u20 20),(R Z5239 u109 109),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1818,(R Z5950 u55 55),Z1818,Z1818⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7012,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z297,(R Z4616 u107 107),Z297,Z297⟩,⟨Z1125,(R Z5358 u90 90),Z1125,Z1125⟩,⟨(R u71 Z2022 71),(R Z6256 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3351,(R Z7271 u55 55),Z3351,Z3351⟩⟩,⟨⟨(R u106 (R u76 Z481 76) 106),Z4985,(R u106 (R u76 Z481 76) 106),(R u106 (R u76 Z481 76) 106)⟩,⟨Z1378,(R (R Z5484 u109 109) u117 117),Z1378,Z1378⟩,⟨(R (R (R Z2453 u107 107) u109 109) u127 127),(R Z6600 u55 55),(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127)⟩,⟨Z3575,(R Z7512 u28 28),Z3575,Z3575⟩⟩,⟨⟨Z683,(R (R Z5116 u20 20) u84 84),Z683,Z683⟩,⟨Z1639,Z5656,Z1639,Z1639⟩,⟨Z2680,(R Z6866 u47 47),Z2680,Z2680⟩,⟨Z3805,(R Z7757 u28 28),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4230,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z964 u84 84),Z5263,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1847,Z6016,Z1847,Z1847⟩,⟨(R Z3092 u64 64),Z7075,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4679 u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1169 71),(R (R (R Z5393 u90 90) u109 109) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u106 Z2171 106),Z6328,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3390,(R Z7317 u47 47),Z3390,Z3390⟩⟩,⟨⟨(R u76 Z580 76),Z5036,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1461,Z5516,Z1461,Z1461⟩,⟨(R u57 Z2518 57),Z6717,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3633,(R Z7549 u47 47),Z3633,Z3633⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5139 u20 20) u84 84) u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1666 1),(R Z5703 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2744 u61 61),Z6893,(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3860,(R (R Z7795 u47 47) u55 55),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4334 u107 107),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1060,Z5296,Z1060,Z1060⟩,⟨Z1885,(R Z6092 u47 47),Z1885,Z1885⟩,⟨(R u62 Z3191 62),(R Z7167 u47 47),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R (R Z4919 u20 20) u84 84),(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5429,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2259,Z6416,Z2259,Z2259⟩,⟨Z3456,Z7404,Z3456,Z3456⟩⟩,⟨⟨(R u76 Z598 76),(R (R Z5071 u20 20) u84 84),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u126 Z1546 126),Z5587,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2598,Z6779,Z2598,Z2598⟩,⟨Z3690,Z7634,Z3690,Z3690⟩⟩,⟨⟨(R Z783 u12 12),(R (R (R (R Z5168 u20 20) u84 84) u109 109) u117 117),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1735,(R Z5739 u117 117),Z1735,Z1735⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6926,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4128 u20 20) u84 84) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z849 65),Z5210,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1787,(R Z5826 u109 109),Z1787,Z1787⟩,⟨(R u121 Z2955 121),Z6983,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z269,(R Z4523 u109 109),Z269,Z269⟩,⟨Z1109,(R (R Z5343 u90 90) u107 107),Z1109,Z1109⟩,⟨(R (R Z1972 u104 104) u110 110),(R Z6196 u28 28),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨Z3320,(R Z7245 u47 47),Z3320,Z3320⟩⟩,⟨⟨(R u65 Z431 65),Z4960,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1358,Z5458,Z1358,Z1358⟩,⟨(R (R Z2321 u47 47) u61 61),(R Z6536 u28 28),(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,⟨Z3534,(R Z7467 u55 55),Z3534,Z3534⟩⟩,⟨⟨Z654,(R (R Z5096 u20 20) u84 84),Z654,Z654⟩,⟨(R Z1603 u127 127),(R Z5627 u109 109),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2661,(R Z6841 u28 28),Z2661,Z2661⟩,⟨Z3760,(R (R Z7738 u28 28) u47 47),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4163 u20 20) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z912 u84 84) u90 90),Z5245,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u40 Z1823 40),Z5968,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u57 Z3021 57),(R Z7024 u47 47),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4628 u109 109),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1129,(R (R Z5365 u90 90) u109 109),Z1129,Z1129⟩,⟨(R u40 Z2041 40),Z6272,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨Z3357,(R Z7282 u55 55),Z3357,Z3357⟩⟩,⟨⟨(R Z515 u12 12),Z4995,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1388,(R Z5490 u117 117),Z1388,Z1388⟩,⟨(R u40 Z2472 40),Z6632,(R u40 Z2472 40),(R u40 Z2472 40)⟩,⟨Z3593,Z7516,Z3593,Z3593⟩⟩,⟨⟨(R Z701 u110 110),(R (R Z5121 u20 20) u84 84),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1643,(R Z5674 u107 107),Z1643,Z1643⟩,⟨Z2700,Z6879,Z2700,Z2700⟩,⟨Z3823,(R (R Z7765 u28 28) u55 55),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4246,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z969,(R Z5278 u107 107),Z969,Z969⟩,⟨Z1854,Z6032,Z1854,Z1854⟩,⟨Z3104,(R Z7092 u47 47),Z3104,Z3104⟩⟩,⟨⟨(R u71 Z331 71),(R Z4715 u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1175 71),(R Z5401 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R u106 Z2186 106) u122 122),Z6356,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨Z3417,Z7346,Z3417,Z3417⟩⟩,⟨⟨(R u76 Z584 76),Z5045,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5525,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u121 Z2547 121),Z6727,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3642,(R Z7578 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5143 u20 20) u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1694 65),(R (R Z5721 u107 107) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u62 Z2780 62),(R Z6898 u47 47),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3864,(R Z7812 u47 47),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R Z4391 u109 109),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R Z1074 u117 117),(R Z5303 u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R Z1919 u109 109),Z6112,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u126 Z3199 126),(R Z7185 u47 47),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4930,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1242 57),(R Z5435 u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u106 Z2279 106),(R Z6440 u47 47),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3471,Z7416,Z3471,Z3471⟩⟩,⟨⟨Z612,(R (R (R Z5076 u20 20) u84 84) u90 90),Z612,Z612⟩,⟨Z1556,Z5592,Z1556,Z1556⟩,⟨(R Z2608 u122 122),Z6795,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3716,(R Z7690 u28 28),Z3716,Z3716⟩⟩,⟨⟨(R u76 Z795 76),(R (R Z5176 u20 20) u84 84),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u106 Z1743 106),(R (R Z5789 u107 107) u109 109),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6937,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4086 u107 107),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u76 Z802 76),(R (R Z5185 u20 20) u84 84),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u106 Z1752 106),(R (R Z5798 u107 107) u117 117),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u57 Z2933 57),Z6948,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4416,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1082,(R (R Z5319 u90 90) u109 109),Z1082,Z1082⟩,⟨Z1924,Z6136,Z1924,Z1924⟩,⟨(R (R u63 (R (R (R Z3232 u47 47) u55 55) u61 61) 63) u64 64),Z7204,(R (R u63 (R (R (R Z3232 u47 47) u55 55) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3232 u47 47) u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4941 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1276 121),Z5441,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u106 (R u76 Z2284 76) 106),Z6468,(R u106 (R u76 Z2284 76) 106),(R u106 (R u76 Z2284 76) 106)⟩,⟨Z3500,(R Z7444 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z623,(R (R (R Z5082 u20 20) u84 84) u90 90),Z623,Z623⟩,⟨Z1564,Z5601,Z1564,Z1564⟩,⟨Z2623,Z6811,Z2623,Z2623⟩,⟨Z3727,(R Z7702 u47 47),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4136 u20 20) u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z859,(R Z5218 u117 117),Z859,Z859⟩,⟨Z1794,Z5841,Z1794,Z1794⟩,⟨(R u121 Z2960 121),(R Z6995 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z290,(R Z4540 u117 117),Z290,Z290⟩,⟨Z1115,(R (R Z5348 u90 90) u117 117),Z1115,Z1115⟩,⟨(R u40 (R u7 Z1981 7) 40),(R Z6232 u55 55),(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨Z3326,(R Z7255 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R (R Z462 u12 12) u42 42),(R Z4975 u117 117),(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨Z1369,(R Z5474 u107 107),Z1369,Z1369⟩,⟨(R u62 Z2364 62),(R (R Z6560 u28 28) u47 47),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3550,(R Z7483 u47 47),Z3550,Z3550⟩⟩,⟨⟨Z667,(R (R Z5103 u20 20) u84 84),Z667,Z667⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5634 u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2666,(R Z6853 u47 47),Z2666,Z2666⟩,⟨Z3778,(R Z7744 u28 28),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4176 u20 20) u84 84) u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z938 u20 20),Z5253,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u40 Z1830 40),Z5988,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u57 Z3032 57),(R Z7050 u47 47),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4644 u109 109),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1143 7),(R (R (R Z5382 u90 90) u107 107) u109 109),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2083,Z6296,Z2083,Z2083⟩,⟨Z3376,Z7298,Z3376,Z3376⟩⟩,⟨⟨(R Z545 u107 107),Z5007,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1393,(R Z5504 u117 117),Z1393,Z1393⟩,⟨(R (R Z2502 u104 104) u110 110),(R Z6672 u55 55),(R (R Z2502 u104 104) u110 110),(R (R Z2502 u104 104) u110 110)⟩,⟨Z3614,(R Z7527 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5129 u20 20) u84 84) u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1654,(R (R Z5683 u109 109) u117 117),Z1654,Z1654⟩,⟨(R (R Z2717 u84 84) u120 120),Z6886,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3830,Z7772,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4283 u90 90) u109 109),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1041,(R Z5286 u109 109),Z1041,Z1041⟩,⟨(R Z1865 u104 104),Z6052,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z3117,(R Z7135 u28 28),Z3117,Z3117⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4909 u20 20) u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u56 Z1202 56),Z5420,(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R Z2210 u47 47),Z6380,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3428,Z7370,Z3428,Z3428⟩⟩,⟨⟨(R u76 Z591 76),(R (R Z5062 u20 20) u84 84),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1498,Z5540,Z1498,Z1498⟩,⟨Z2576,(R Z6745 u47 47),Z2576,Z2576⟩,⟨Z3651,(R Z7593 u28 28),Z3651,Z3651⟩⟩,⟨⟨Z754,(R (R (R Z5159 u20 20) u84 84) u107 107),Z754,Z754⟩,⟨(R u65 Z1703 65),(R (R Z5728 u109 109) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u62 Z2789 62),Z6909,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3875,Z7828,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4107 u117 117),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u1 Z814 1),(R (R Z5200 u90 90) u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1757,(R (R Z5807 u107 107) u117 117),Z1757,Z1757⟩,⟨(R u57 Z2940 57),(R Z6961 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4462,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1100 u30 30),(R (R Z5323 u90 90) u117 117),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1931,(R Z6168 u55 55),Z1931,Z1931⟩,⟨(R u126 Z3302 126),Z7220,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4950 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5447,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u76 Z2288 76),(R Z6492 u55 55),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3517,(R (R Z7450 u28 28) u47 47),Z3517,Z3517⟩⟩,⟨⟨Z646,(R (R Z5088 u20 20) u84 84),Z646,Z646⟩,⟨Z1580,Z5606,Z1580,Z1580⟩,⟨Z2645,Z6831,Z2645,Z2645⟩,⟨Z3735,(R Z7717 u55 55),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4142 u20 20) u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z882,Z5229,Z882,Z882⟩,⟨(R Z1815 u107 107),(R Z5858 u117 117),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R (R u121 Z2964 121) u122 122),Z7003,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z294,(R (R Z4607 u107 107) u117 117),Z294,Z294⟩,⟨Z1121,(R (R Z5355 u90 90) u109 109),Z1121,Z1121⟩,⟨(R u71 Z2018 71),Z6245,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3335,(R Z7262 u47 47),Z3335,Z3335⟩⟩,⟨⟨(R u106 Z473 106),(R Z4982 u107 107),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1375,(R Z5481 u109 109),Z1375,Z1375⟩,⟨(R (R (R Z2450 u107 107) u109 109) u127 127),Z6580,(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127)⟩,⟨Z3568,Z7503,Z3568,Z3568⟩⟩,⟨⟨(R Z678 u30 30),(R (R (R Z5111 u20 20) u84 84) u117 117),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1634,Z5641,Z1634,Z1634⟩,⟨(R u56 Z2672 56),Z6861,(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3789,(R (R Z7751 u28 28) u47 47),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4199,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z943,(R Z5260 u109 109),Z943,Z943⟩,⟨(R u40 Z1837 40),Z6001,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u121 Z3048 121),Z7064,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4660 u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1163 71),(R (R Z5388 u90 90) u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6312 u28 28),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3385,Z7309,Z3385,Z3385⟩⟩,⟨⟨(R u76 Z577 76),(R Z5027 u107 107),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u76 Z1439 76),(R Z5513 u109 109),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u57 Z2509 57),(R (R Z6708 u47 47) u55 55),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3619,Z7532,Z3619,Z3619⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5133 u20 20) u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1658,Z5691,Z1658,Z1658⟩,⟨(R (R Z2740 u55 55) u61 61),Z6890,(R (R Z2740 u55 55) u61 61),(R (R Z2740 u55 55) u61 61)⟩,⟨Z3854,(R Z7791 u47 47),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4308 u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1050,Z5292,Z1050,Z1050⟩,⟨(R Z1870 u104 104),Z6068,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R Z3121 u122 122),Z7154,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4915 u20 20) u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1230 u84 84) u120 120),Z5425,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2247,Z6408,Z2247,Z2247⟩,⟨Z3445,(R Z7392 u47 47),Z3445,Z3445⟩⟩,⟨⟨(R u76 Z595 76),(R (R Z5067 u20 20) u84 84),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u126 Z1536 126),(R Z5564 u109 109),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2585,(R Z6763 u55 55),Z2585,Z2585⟩,⟨Z3675,(R Z7604 u55 55),Z3675,Z3675⟩⟩,⟨⟨Z774,(R (R (R Z5165 u20 20) u84 84) u109 109),Z774,Z774⟩,⟨Z1718,(R Z5734 u117 117),Z1718,Z1718⟩,⟨(R u126 Z2816 126),(R Z6922 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3879,(R (R Z7850 u47 47) u55 55),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4123 u20 20) u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z843 65),(R Z5206 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1767,(R Z5821 u109 109),Z1767,Z1767⟩,⟨(R u57 Z2947 57),(R Z6979 u47 47),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z247,Z4494,Z247,Z247⟩,⟨Z1105,(R Z5338 u90 90),Z1105,Z1105⟩,⟨Z1957,Z6184,Z1957,Z1957⟩,⟨Z3317,Z7239,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z424 65),Z4955,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1341,(R Z5455 u107 107),Z1341,Z1341⟩,⟨(R (R Z2318 u47 47) u61 61),(R Z6521 u47 47),(R (R Z2318 u47 47) u61 61),(R (R Z2318 u47 47) u61 61)⟩,⟨Z3528,(R Z7458 u47 47),Z3528,Z3528⟩⟩,⟨⟨(R Z651 u109 109),(R (R (R Z5093 u20 20) u84 84) u107 107),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1600,(R Z5623 u107 107),Z1600,Z1600⟩,⟨Z2656,(R Z6838 u55 55),Z2656,Z2656⟩,⟨Z3741,(R Z7733 u28 28),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4155 u20 20) u84 84) u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z897,Z5240,Z897,Z897⟩,⟨(R u40 Z1819 40),Z5956,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z3018,(R Z7015 u55 55),Z3018,Z3018⟩⟩,⟨⟨Z298,(R Z4623 u109 109),Z298,Z298⟩,⟨Z1126,(R (R Z5359 u90 90) u117 117),Z1126,Z1126⟩,⟨(R u71 Z2023 71),Z6260,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3352,Z7274,Z3352,Z3352⟩⟩,⟨⟨(R u106 Z484 106),(R Z4987 u117 117),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1379,(R Z5486 u109 109),Z1379,Z1379⟩,⟨Z2454,Z6604,Z2454,Z2454⟩,⟨Z3579,Z7513,Z3579,Z3579⟩⟩,⟨⟨Z689,(R (R (R Z5118 u20 20) u84 84) u107 107),Z689,Z689⟩,⟨Z1640,(R Z5659 u117 117),Z1640,Z1640⟩,⟨(R u56 Z2683 56),Z6867,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3806,(R (R Z7758 u28 28) u55 55),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4232,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z966 u84 84),(R Z5264 u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1848,(R Z6020 u47 47),Z1848,Z1848⟩,⟨(R (R Z3093 u28 28) u64 64),Z7078,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),Z4688,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1171 71),(R (R Z5395 u90 90) u109 109),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u106 Z2177 106),(R Z6340 u47 47),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3412,(R Z7322 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u76 Z581 76),(R Z5038 u117 117),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5517 u117 117),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u121 Z2535 121),Z6719,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3635,(R Z7551 u55 55),Z3635,Z3635⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5140 u20 20) u84 84) u109 109),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1672 1),(R (R Z5717 u107 107) u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2772,Z6894,Z2772,Z2772⟩,⟨Z3861,(R Z7796 u55 55),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4343,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1070,Z5298,Z1070,Z1070⟩,⟨Z1888,(R Z6100 u55 55),Z1888,Z1888⟩,⟨(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),Z7173,(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R Z4921 u90 90),(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨(R (R Z1234 u84 84) u120 120),Z5431,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R (R Z2264 u12 12) u42 42),Z6420,(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨Z3458,Z7405,Z3458,Z3458⟩⟩,⟨⟨Z599,(R (R (R Z5073 u20 20) u84 84) u90 90),Z599,Z599⟩,⟨Z1553,(R Z5589 u107 107),Z1553,Z1553⟩,⟨Z2602,Z6786,Z2602,Z2602⟩,⟨Z3691,(R Z7650 u28 28),Z3691,Z3691⟩⟩,⟨⟨(R u76 Z785 76),(R (R (R Z5170 u20 20) u84 84) u109 109),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R Z1736 u42 42),Z5741,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6928,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4130 u20 20) u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z851 65),(R Z5213 u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1788,(R (R Z5828 u109 109) u117 117),Z1788,Z1788⟩,⟨(R u121 Z2956 121),(R Z6991 u55 55),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z270,(R Z4524 u109 109),Z270,Z270⟩,⟨Z1110,(R (R Z5344 u90 90) u109 109),Z1110,Z1110⟩,⟨(R (R Z1974 u104 104) u110 110),Z6200,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨Z3321,(R Z7247 u55 55),Z3321,Z3321⟩⟩,⟨⟨Z436,(R Z4962 u117 117),Z436,Z436⟩,⟨Z1360,Z5459,Z1360,Z1360⟩,⟨(R u62 Z2351 62),(R Z6544 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3545,Z7470,Z3545,Z3545⟩⟩,⟨⟨Z657,(R (R Z5097 u20 20) u84 84),Z657,Z657⟩,⟨(R Z1604 u127 127),(R (R Z5628 u109 109) u117 117),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2662,(R Z6844 u28 28),Z2662,Z2662⟩,⟨Z3762,(R Z7739 u28 28),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4166 u20 20) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z913 u84 84),Z5247,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u40 Z1824 40),Z5972,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u57 Z3022 57),(R Z7031 u47 47),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4634 u109 109) u117 117),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1132 7),(R Z5366 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u56 (R u40 Z2042 40) 56),Z6280,(R u56 (R u40 Z2042 40) 56),(R u56 (R u40 Z2042 40) 56)⟩,⟨Z3359,(R Z7289 u55 55),Z3359,Z3359⟩⟩,⟨⟨(R Z518 u12 12),Z5000,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1389,Z5492,Z1389,Z1389⟩,⟨(R (R Z2477 u47 47) u64 64),(R Z6644 u47 47),(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨Z3596,Z7518,Z3596,Z3596⟩⟩,⟨⟨(R Z702 u110 110),(R (R Z5122 u20 20) u84 84),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1649,(R (R Z5676 u107 107) u117 117),Z1649,Z1649⟩,⟨Z2706,(R Z6880 u55 55),Z2706,Z2706⟩,⟨Z3826,(R (R Z7766 u28 28) u47 47),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4254 u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1023,(R Z5279 u107 107),Z1023,Z1023⟩,⟨Z1858,Z6036,Z1858,Z1858⟩,⟨Z3106,(R Z7097 u28 28),Z3106,Z3106⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4904 u20 20) u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1177,(R (R Z5404 u90 90) u117 117),Z1177,Z1177⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z6357,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3420,(R Z7355 u28 28),Z3420,Z3420⟩⟩,⟨⟨(R u76 Z586 76),(R (R Z5058 u20 20) u84 84),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1487,Z5530,Z1487,Z1487⟩,⟨(R u121 Z2548 121),Z6733,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3644,(R Z7588 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5144 u20 20) u84 84) u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1695 65),(R Z5723 u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u62 Z2781 62),Z6899,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3866,Z7813,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z4392 u109 109),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R Z1075 u117 117),(R Z5308 u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R Z1920 u117 117),Z6116,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u126 Z3201 126),(R Z7192 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4933 u117 117),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u57 Z1244 57),Z5436,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u106 Z2280 106),(R Z6448 u55 55),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3472,Z7427,Z3472,Z3472⟩⟩,⟨⟨Z615,(R (R (R Z5077 u20 20) u84 84) u90 90),Z615,Z615⟩,⟨(R u63 Z1557 63),(R Z5594 u117 117),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R Z2610 u122 122),Z6799,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3718,(R Z7693 u28 28),Z3718,Z3718⟩⟩,⟨⟨(R u76 Z796 76),(R (R Z5178 u20 20) u84 84),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1744,(R (R Z5790 u107 107) u109 109),Z1744,Z1744⟩,⟨(R u56 (R u40 Z2890 40) 56),Z6939,(R u56 (R u40 Z2890 40) 56),(R u56 (R u40 Z2890 40) 56)⟩,(R (R Z3903 u20 20) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33579 ok33579)
