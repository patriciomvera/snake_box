import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s27648 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 1035933476472012864) (lf 155659) (lf 155659)) (node (lf 90067113590792198824411146) (lf 13422805044) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1062962225558880396) (lf 8486529214475047567450) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 136905775456473) (lf 855785095410728998) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1695883) (lf 109961632120860) (lf 1695883) (lf 1695883)) (node (lf 169328347742228) (lf 1026920777310175286) (lf 169328347742228) (lf 169328347742228)) (node (lf 6510288981) (lf 134705745477726) (lf 6510288981) (lf 6510288981)) (lf 3195179)) (node (node (lf 1261056276323024916) (lf 1035913683047989276) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 96114251522628260181950494) (lf 1035937878343729216) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 141302345490593) (lf 1044923084412551188) (lf 141302345490593) (lf 141302345490593)) (lf 3424615)) (node (node (lf 6509830173) (lf 1008918473160097836) (lf 6509830173) (lf 6509830173)) (node (lf 918844288368394372) (lf 1117019164847833190) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16040960227) (lf 127555698081814) (lf 16040960227) (lf 16040960227)) (lf 112159246352428))) (node (node (node (lf 1335435) (lf 136352864723064) (lf 1335435) (lf 1335435)) (node (lf 1351106279510409228) (lf 119852807929908) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 16040730831) (lf 1103478675124649996) (lf 16040730831) (lf 16040730831)) (node (lf 1941693) (lf 7969786166841337839658) (lf 1941693) (lf 1941693))) (node (node (lf 1543675923) (lf 1008892084880834588) (lf 1543675923) (lf 1543675923)) (node (lf 105015642841255) (lf 1026920779055136822) (lf 105015642841255) (lf 105015642841255)) (node (lf 120410684874907) (lf 1044916486805815308) (lf 120410684874907) (lf 120410684874907)) (lf 3424567)) (node (node (lf 8043618172539944263818) (lf 105557411659820) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 175926223028272) (lf 1026926274868330560) (lf 175926223028272) (lf 175926223028272)) (node (lf 1892579) (lf 1044931880505704468) (lf 1892579) (lf 1892579)) (lf 3424633)) (node (node (lf 1008911880453062800) (lf 1008926169741606956) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1035941177349128326) (lf 981896877409255500) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8523735143) (lf 7969732118148251156512) (lf 8523735143) (lf 8523735143)) (lf 102263909990452))) (node (node (node (lf 1138699) (lf 136347495596043) (lf 1138699) (lf 1138699)) (node (lf 11745452199) (lf 1117018059967332404) (lf 11745452199) (lf 11745452199)) (node (lf 123709085524113) (lf 1103478675795738646) (lf 123709085524113) (lf 123709085524113)) (node (lf 3482023) (lf 1071984266475061296) (lf 3482023) (lf 3482023))) (node (node (lf 5704491029) (lf 8043618171436002656284) (lf 5704491029) (lf 5704491029)) (node (lf 136352328261814) (lf 1117002671233892410) (lf 136352328261814) (lf 136352328261814)) (node (lf 1826911) (lf 6272631652368769122316) (lf 1826911) (lf 1826911)) (lf 3547567)) (node (node (lf 88521223348365) (lf 981884780365135916) (lf 88521223348365) (lf 88521223348365)) (node (lf 141300197695665) (lf 1116998269160849472) (lf 141300197695665) (lf 141300197695665)) (node (lf 9003056068993060733092) (lf 1044953870738587668) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 85770967023644)) (node (node (lf 55528894275619) (lf 100061195714612) (lf 55528894275619) (lf 55528894275619)) (node (lf 12175202411205714526218) (lf 1026940568519524436) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 2023669) (lf 828753601907441700) (lf 2023669) (lf 2023669)) (lf 8456142859))) (node (node (node (lf 112710479126669) (lf 1035951068658057312) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879694480) (lf 9150449851752004452406) (lf 11879694480) (lf 11879694480)) (node (lf 5973385237) (lf 1103478676869480486) (lf 5973385237) (lf 5973385237)) (node (lf 3227927) (lf 1071984267951456326) (lf 3227927) (lf 3227927))) (node (node (lf 100615985488019) (lf 1117002669220626460) (lf 100615985488019) (lf 100615985488019)) (node (lf 855787295844155546) (lf 8412697184591615311930) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 123160269275294) (lf 5903633724897170210836) (lf 123160269275294) (lf 123160269275294)) (lf 3342673)) (node (node (lf 6375596059) (lf 105558888153132) (lf 6375596059) (lf 6375596059)) (node (lf 13624729795) (lf 119860189937750) (lf 13624729795) (lf 13624729795)) (node (lf 131407143297191) (lf 6494001593950499291158) (lf 131407143297191) (lf 131407143297191)) (lf 85770967367708)) (node (node (lf 10847144912193109418018) (lf 109964048203828) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 5436448837) (lf 1117012562409111638) (lf 5436448837) (lf 5436448837)) (node (lf 8121147479) (lf 909828290805055524) (lf 8121147479) (lf 8121147479)) (lf 102263641784378)))) (node (node (node (node (lf 548899) (lf 105562176995392) (lf 548899) (lf 548899)) (node (lf 12550791339) (lf 1008918473160097844) (lf 12550791339) (lf 12550791339)) (node (lf 5436465223) (lf 1035947769519194202) (lf 5436465223) (lf 5436465223)) (node (lf 141303956185273) (lf 936849888703545382) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1433759) (lf 1008892084880769052) (lf 1433759) (lf 1433759)) (node (lf 11437512784544503578662) (lf 1026920777310191670) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 136354476007624) (lf 6051198665889813790732) (lf 136354476007624) (lf 136354476007624)) (lf 3391789)) (node (node (lf 85232590957989897477251082) (lf 9150566931048665137180) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 106115691372719) (lf 918839882871832640) (lf 106115691372719) (lf 106115691372719)) (node (lf 1013431976446263456) (lf 828752501322055700) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3342703)) (node (node (lf 106113677910173) (lf 5772050476) (lf 106113677910173) (lf 106113677910173)) (node (lf 1026932878649892996) (lf 1008918473160163404) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 16040878251) (lf 8191291199919214952470) (lf 16040878251) (lf 16040878251)) (lf 123154362794028))) (node (node (node (lf 1597603) (lf 1026932871938015243) (lf 1597603) (lf 1597603)) (node (lf 4228259887) (lf 136347495612468) (lf 4228259887) (lf 4228259887)) (node (lf 14966972615) (lf 1103478675661520916) (lf 14966972615) (lf 14966972615)) (node (lf 1720444884563640382) (lf 882806693846089776) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10134659219) (lf 85770363109404) (lf 10134659219) (lf 10134659219)) (node (lf 135802505322663) (lf 7527136375461634375738) (lf 135802505322663) (lf 135802505322663)) (node (lf 120410617757850) (lf 6493929530858903093260) (lf 120410617757850) (lf 120410617757850)) (lf 3440955)) (node (node (lf 1946378261) (lf 5771788332) (lf 1946378261) (lf 1946378261)) (node (lf 106115691421873) (lf 8265123235300205346880) (lf 106115691421873) (lf 106115691421873)) (node (lf 1859747) (lf 909828289731313684) (lf 1859747) (lf 1859747)) (lf 3539321)) (node (node (lf 11208532131) (lf 119855223881772) (lf 11208532131) (lf 11208532131)) (node (lf 119311039013063) (lf 1008918475173527628) (lf 119311039013063) (lf 119311039013063)) (node (lf 16040911055) (lf 7969741125347505913888) (lf 16040911055) (lf 16040911055)) (lf 112155286732811))) (node (node (node (lf 614411) (lf 123154362794070) (lf 614411) (lf 614411)) (node (lf 16040452263) (lf 136347898544180) (lf 16040452263) (lf 16040452263)) (node (lf 1008921229322158224) (lf 1103478676466827296) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3178765) (lf 127556101013566) (lf 3178765) (lf 3178765))) (node (node (lf 85771907383428) (lf 900825489059872796) (lf 85771907383428) (lf 85771907383428)) (node (lf 1531963) (lf 8265060181606887161914) (lf 1531963) (lf 1531963)) (node (lf 53332690001951) (lf 6272640659568023879692) (lf 53332690001951) (lf 53332690001951)) (lf 3211591)) (node (node (lf 720662262378037388) (lf 864793387331960876) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 9445602264933595545776) (lf 1008918480139583564) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 61029808136231) (lf 6493974572352735019030) (lf 61029808136231) (lf 61029808136231)) (lf 85771235524636)) (node (node (lf 55528894341157) (lf 1026920777309929524) (lf 55528894341157) (lf 55528894341157)) (node (lf 120410282221763) (lf 1026943867054456916) (lf 120410282221763) (lf 120410282221763)) (node (lf 2023651) (lf 828755800930730020) (lf 2023651) (lf 2023651)) (lf 100064886947894))) (node (node (node (lf 918813498284261508) (lf 1035953265466703883) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1466419) (lf 981894682144096310) (lf 1466419) (lf 1466419)) (node (lf 52232775720983) (lf 134702523875376) (lf 52232775720983) (lf 52232775720983)) (node (lf 3195163) (lf 1071984269562069086) (lf 3195163) (lf 3195163))) (node (node (lf 100066162565254) (lf 8265060165114212745244) (lf 100066162565254) (lf 100066162565254)) (node (lf 12685107357) (lf 8486511182484352008250) (lf 12685107357) (lf 12685107357)) (node (lf 6510338081) (lf 6493929535256949604372) (lf 6510338081) (lf 6510338081)) (lf 3359063)) (node (node (lf 10805829787) (lf 1035933474257109036) (lf 10805829787) (lf 10805829787)) (node (lf 15235375299) (lf 136352864600150) (lf 15235375299) (lf 15235375299)) (node (lf 9076843046387410583718) (lf 1044926383081701398) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 1035913683047514123)) (node (node (lf 819750800901554310) (lf 1026926274868150324) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 114912724082885) (lf 1117015860944044118) (lf 114912724082885) (lf 114912724082885)) (node (lf 8523800631) (lf 1044942876695887908) (lf 8523800631) (lf 8523800631)) (lf 1035930175722176523)))) (node (node (node (node (lf 1204357) (lf 13422460939) (lf 1204357) (lf 1204357)) (node (lf 26941055131661) (lf 112158642372660) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989323) (lf 9150621011627589025888) (lf 6375989323) (lf 6375989323)) (node (lf 9445854497302812229816) (lf 1071957877524906022) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10805715085) (lf 819740897712701468) (lf 10805715085) (lf 10805715085)) (node (lf 105015777091763) (lf 8265123229802647207990) (lf 105015777091763) (lf 105015777091763)) (node (lf 136354476007624) (lf 828743704692031500) (lf 136354476007624) (lf 136354476007624)) (lf 3375413)) (node (node (lf 120407194837147) (lf 9150593952646429409308) (lf 120407194837147) (lf 120407194837147)) (node (lf 7084410014100092207262) (lf 105558888316992) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1859683) (lf 6494001592850987663380) (lf 1859683) (lf 1859683)) (lf 3457393)) (node (node (lf 123705863938193) (lf 126450682986540) (lf 123705863938193) (lf 123705863938193)) (node (lf 1468229559387799623) (lf 112158642438220) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 130857723248810) (lf 1044957169407737878) (lf 130857723248810) (lf 130857723248810)) (lf 126450682658827))) (node (node (node (lf 13221601413) (lf 9328836692) (lf 13221601413) (lf 13221601413)) (node (lf 7449468971) (lf 1035947767908483124) (lf 7449468971) (lf 7449468971)) (node (lf 6510223437) (lf 1103496267847827476) (lf 6510223437) (lf 6510223437)) (node (lf 17249018049) (lf 999900284157935664) (lf 17249018049) (lf 17249018049))) (node (node (lf 10403111059) (lf 819740899860201500) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361651925158) (lf 9150449853951027707962) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 745549) (lf 6493947545257412608012) (lf 745549) (lf 745549)) (lf 3277119)) (node (node (lf 2214830093) (lf 126450682724396) (lf 2214830093) (lf 2214830093)) (node (lf 141300197744825) (lf 8412724209487914467392) (lf 141300197744825) (lf 141300197744825)) (node (lf 195719848542244) (lf 127555698065428) (lf 195719848542244) (lf 195719848542244)) (lf 3359103)) (node (node (lf 11476983971) (lf 123153758814252) (lf 11476983971) (lf 11476983971)) (node (lf 128107668906181) (lf 9150621000632472748108) (lf 128107668906181) (lf 128107668906181)) (node (lf 24696963152) (lf 7969786161343779700768) (lf 24696963152) (lf 24696963152)) (lf 9060401204))) (node (node (node (lf 1663115) (lf 136348502523990) (lf 1663115) (lf 1663115)) (node (lf 3288719405) (lf 8264979114614571089974) (lf 3288719405) (lf 3288719405)) (node (lf 6107603027) (lf 1103473179177041956) (lf 6107603027) (lf 6107603027)) (node (lf 3293453) (lf 999913478834339920) (lf 3293453) (lf 3293453))) (node (node (lf 10470203524) (lf 8043645193033766928412) (lf 10470203524) (lf 10470203524)) (node (lf 1414164371814563866) (lf 981886979388637242) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 69825364418639) (lf 828759097855049740) (lf 69825364418639) (lf 69825364418639)) (lf 3162443)) (node (node (lf 846764701413179532) (lf 1008908577555300396) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 9445602263833815416992) (lf 112163608838220) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 131407277777123) (lf 8191075027137100775446) (lf 131407277777123) (lf 131407277777123)) (lf 837755301926486044)) (node (node (lf 125355399856260) (lf 918836583665713204) (lf 125355399856260) (lf 125355399856260)) (node (lf 14698537163) (lf 1035953265466703956) (lf 14698537163) (lf 14698537163)) (node (lf 1859763) (lf 7231916400593078714404) (lf 1859763) (lf 1859763)) (lf 1035927976698888203))) (node (node (node (lf 1216014783430770698) (lf 126452897923174) (lf 1216014783430770698) (lf 1216014783430770698)) (node (lf 12550856883) (lf 109963377623094) (lf 12550856883) (lf 12550856883)) (node (lf 1777753) (lf 1103496269726875696) (lf 1777753) (lf 1777753)) (lf 3211559)) (node (node (lf 5972877333) (lf 918820094346887196) (lf 5972877333) (lf 5972877333)) (node (lf 35738356244535) (lf 1026922978078392378) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510288977) (lf 8191029990041315360788) (lf 6510288977) (lf 6510288977)) (lf 3342687)) (node (node (lf 10671579287) (lf 13422460972) (lf 10671579287) (lf 10671579287)) (node (lf 112713432342723) (lf 1035947774485250138) (lf 112713432342723) (lf 112713432342723)) (node (lf 128108608659657) (lf 7305703369191469744150) (lf 128108608659657) (lf 128108608659657)) (lf 3490021387)) (node (node (lf 8486322024707295297670) (lf 112163608428596) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 112713566560397) (lf 125352782102614) (lf 112713566560397) (lf 112713566560397)) (node (lf 16712130791) (lf 1044957170347261988) (lf 16712130791) (lf 16712130791)) (lf 109964048818240)))) (node (node (node (node (lf 1204359) (lf 125357748445284) (lf 1204359) (lf 1204359)) (node (lf 1351106279510458404) (lf 125351037141044) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 7449862223) (lf 1035953267077333092) (lf 7449862223) (lf 7449862223)) (node (lf 2105581) (lf 1044953871946547238) (lf 2105581) (lf 2105581))) (node (node (lf 14027071633) (lf 918820090991247388) (lf 14027071633) (lf 14027071633)) (node (lf 135802505339063) (lf 8412724203990356328502) (lf 135802505339063) (lf 135802505339063)) (node (lf 52232909840411) (lf 7453151215494289850380) (lf 52232909840411) (lf 52232909840411)) (lf 3506485)) (node (node (lf 120409073901723) (lf 9150620974244193681436) (lf 120409073901723) (lf 120409073901723)) (node (lf 864796144030826654) (lf 1035933474257272896) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15504023779) (lf 6494019607249497178132) (lf 15504023779) (lf 15504023779)) (lf 3391859)) (node (node (lf 1008894837821505680) (lf 125351037157420) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 927851487757353094) (lf 112158642454604) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1941733) (lf 127555698114586) (lf 1941733) (lf 1941733)) (lf 8456077323))) (node (node (node (lf 882795696851353733) (lf 125351037141003) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 11879702699) (lf 1035951066443415604) (lf 11879702699) (lf 11879702699)) (node (lf 123709085573321) (lf 1103512760522489876) (lf 123709085573321) (lf 123709085573321)) (node (lf 3219847) (lf 8781541988576371720240) (lf 3219847) (lf 3219847))) (node (node (lf 14161240211) (lf 819740902544556060) (lf 14161240211) (lf 14161240211)) (node (lf 9076653868811560468630) (lf 981894682412531770) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 794653) (lf 8191048000041778364428) (lf 794653) (lf 794653)) (lf 3408193)) (node (node (lf 103914654638235) (lf 864791188308672556) (lf 103914654638235) (lf 103914654638235)) (node (lf 106115557171377) (lf 8486529200181396406336) (lf 106115557171377) (lf 106115557171377)) (node (lf 130307766132901) (lf 8191246162823429537812) (lf 130307766132901) (lf 130307766132901)) (lf 3473791)) (node (node (lf 15235113123) (lf 1117019159478976556) (lf 15235113123) (lf 15235113123)) (node (lf 1044953874296258756) (lf 126450683002964) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 974947) (lf 127555698163744) (lf 974947) (lf 974947)) (lf 126450682724363))) (node (node (node (lf 1207006483456303114) (lf 1117012562409111563) (lf 1207006483456303114) (lf 1207006483456303114)) (node (lf 4362477613) (lf 864791189650931766) (lf 4362477613) (lf 4362477613)) (node (lf 14698569923) (lf 1103496268921569316) (lf 14698569923) (lf 14698569923)) (node (lf 3244303) (lf 127558248497246) (lf 3244303) (lf 3244303))) (node (node (lf 5838725143) (lf 109961632464924) (lf 5838725143) (lf 5838725143)) (node (lf 105015911211163) (lf 1116994970223018042) (lf 105015911211163) (lf 105015911211163)) (node (lf 123710025195679) (lf 7453367388276404027404) (lf 123710025195679) (lf 123710025195679)) (lf 3342667)) (node (node (lf 4228128799) (lf 102263037575212) (lf 4228128799) (lf 4228128799)) (node (lf 13356277955) (lf 125357748158548) (lf 13356277955) (lf 13356277955)) (node (lf 131407277777095) (lf 6493992586751244533782) (lf 131407277777095) (lf 131407277777095)) (lf 918820090991050763)) (node (node (lf 3691307043) (lf 1008908577555300404) (lf 3691307043) (lf 3691307043)) (node (lf 44535388921925) (lf 126452293746772) (lf 44535388921925) (lf 44535388921925)) (node (lf 2007269) (lf 8191147092427720228900) (lf 2007269) (lf 2007269)) (lf 918836587893719098))) (node (node (node (lf 1433745) (lf 85765396987932) (lf 1433745) (lf 1433745)) (node (lf 12550824083) (lf 9150503894947532996662) (lf 12550824083) (lf 12550824083)) (node (lf 66526963769431) (lf 134704671424600) (lf 66526963769431) (lf 66526963769431)) (lf 3408169)) (node (node (lf 270357) (lf 1035913683047972892) (lf 270357) (lf 270357)) (node (lf 69823216705591) (lf 109964048367680) (lf 69823216705591) (lf 69823216705591)) (node (lf 141302345490649) (lf 6125039689778361270292) (lf 141302345490649) (lf 141302345490649)) (lf 3424613)) (node (node (lf 14966579351) (lf 136352864600108) (lf 14966579351) (lf 14966579351)) (node (lf 112713432342661) (lf 1117015866312949856) (lf 112713432342661) (lf 112713432342661)) (node (lf 136355080093924) (lf 8781442895090918227990) (lf 136355080093924) (lf 136355080093924)) (lf 105557411594251)) (node (node (lf 401445) (lf 123158724870196) (lf 401445) (lf 401445)) (node (lf 130305886822541) (lf 8412724223781565628506) (lf 130305886822541) (lf 130305886822541)) (node (lf 206716307161176) (lf 7305703377987562766374) (lf 206716307161176) (lf 206716307161176)) (lf 105562176667712))))) (node (node (node (node (node (lf 286731) (lf 1035933474257109003) (lf 286731) (lf 286731)) (node (lf 10994466657705893576714) (lf 112155823800372) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1062963875027648652) (lf 9150612001129799385178) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 136905775456441) (lf 882806693175001126) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1302663) (lf 918820090991181852) (lf 1302663) (lf 1302663)) (node (lf 1499191) (lf 1035927976699134006) (lf 1499191) (lf 1499191)) (node (lf 8120901717) (lf 5534689831825006821388) (lf 8120901717) (lf 8120901717)) (lf 3260715)) (node (node (lf 1269787) (lf 8265123215508996046876) (lf 1269787) (lf 1269787)) (node (lf 106115691405495) (lf 1117002671636545600) (lf 106115691405495) (lf 106115691405495)) (node (lf 123709622460577) (lf 6125057704176870785044) (lf 123709622460577) (lf 123709622460577)) (lf 3457383)) (node (node (lf 53330676293661) (lf 1026932871938015276) (lf 53330676293661) (lf 53330676293661)) (node (lf 8412634141899923931268) (lf 126457259999334) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040960171) (lf 7305766419586253045782) (lf 16040960171) (lf 16040960171)) (lf 112155286667275))) (node (node (node (lf 1597579) (lf 13422878846) (lf 1597579) (lf 1597579)) (node (lf 1433647) (lf 123151745466420) (lf 1433647) (lf 1433647)) (node (lf 13893198023) (lf 1103464382010146836) (lf 13893198023) (lf 13893198023)) (node (lf 140753864851644) (lf 1044931881982099498) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 1812111379) (lf 1026906483658752028) (lf 1812111379) (lf 1812111379)) (node (lf 105015642841239) (lf 9150620988537844842550) (lf 105015642841239) (lf 105015642841239)) (node (lf 122060489244874) (lf 8781316788803793485836) (lf 122060489244874) (lf 122060489244874)) (lf 3522871)) (node (node (lf 8043618172539877081226) (lf 13422198828) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 175926223028256) (lf 1035933474257289280) (lf 175926223028256) (lf 175926223028256)) (node (lf 15504007363) (lf 855785094202769428) (lf 15504007363) (lf 15504007363)) (lf 3449251)) (node (node (lf 2617548835) (lf 1026940568519524396) (lf 2617548835) (lf 2617548835)) (node (lf 114912455614661) (lf 8412724216084984234060) (lf 114912455614661) (lf 114912455614661)) (node (lf 8523735119) (lf 1044925284241145888) (lf 8523735119) (lf 8523735119)) (lf 105562176487476))) (node (node (node (lf 106507) (lf 9060728916) (lf 106507) (lf 106507)) (node (lf 12819226795) (lf 125352782102580) (lf 12819226795) (lf 12819226795)) (node (lf 1008921229322191048) (lf 134702523662358) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3514795) (lf 891817192172601406) (lf 3514795) (lf 3514795))) (node (node (lf 5704687637) (lf 8264979100320919928860) (lf 5704687637) (lf 5704687637)) (node (lf 16644513974) (lf 109963646058554) (lf 16644513974) (lf 16644513974)) (node (lf 53332690034775) (lf 6493992581253686394892) (lf 53332690034775) (lf 53332690034775)) (lf 3178821)) (node (node (lf 103914654638229) (lf 1008906378532012076) (lf 103914654638229) (lf 103914654638229)) (node (lf 141300197695649) (lf 112163608494156) (lf 141300197695649) (lf 141300197695649)) (node (lf 9003074083391570215076) (lf 1044957169273520148) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 85764859985931)) (node (node (lf 3557138469) (lf 100061329932340) (lf 3557138469) (lf 3557138469)) (node (lf 12175256455500821782538) (lf 1035947767908483156) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 2007267) (lf 7305658340891777351716) (lf 2007267) (lf 2007267)) (lf 864791193073483830))) (node (node (node (lf 112710479093893) (lf 1035951066443415563) (lf 112710479093893) (lf 112710479093893)) (node (lf 105564995960976) (lf 918844287360794678) (lf 105564995960976) (lf 105564995960976)) (node (lf 5704818709) (lf 134702523793446) (lf 5704818709) (lf 5704818709)) (node (lf 3277079) (lf 8191327260602071187536) (lf 3277079) (lf 3277079))) (node (node (lf 819742003734659206) (lf 109961632792604) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 846779546229620890) (lf 9150566947541339553850) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 122610177917086) (lf 6051207677487115059220) (lf 122610177917086) (lf 122610177917086)) (lf 3391829)) (node (node (lf 4228112407) (lf 981890277923356716) (lf 4228112407) (lf 4228112407)) (node (lf 14161600707) (lf 123158724870230) (lf 14161600707) (lf 14161600707)) (node (lf 9076870068535266394310) (lf 828753600967917590) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 85771235803164)) (node (node (lf 100617059360931) (lf 105558753935412) (lf 100617059360931) (lf 100617059360931)) (node (lf 44535388872717) (lf 119855223881814) (lf 44535388872717) (lf 44535388872717)) (node (lf 8121147447) (lf 972878685588357156) (lf 8121147447) (lf 8121147447)) (lf 981886979388424203)))) (node (node (node (node (lf 1161964990027153418) (lf 105561572507659) (lf 1161964990027153418) (lf 1161964990027153418)) (node (lf 12550758563) (lf 1026932871938015284) (lf 12550758563) (lf 12550758563)) (node (lf 6376005711) (lf 1117012562812010586) (lf 6376005711) (lf 6376005711)) (node (lf 136904835801273) (lf 972878685722574886) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1695903) (lf 1026906483658686492) (lf 1695903) (lf 1695903)) (node (lf 11437512784544503578646) (lf 1035927976699150390) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15034163400) (lf 6124985642184786214924) (lf 15034163400) (lf 15034163400)) (lf 3440941)) (node (node (lf 85232590957989897410068490) (lf 981870489130188828) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115691372703) (lf 8043699256020504772672) (lf 106115691372703) (lf 106115691372703)) (node (lf 1153045214564909216) (lf 7305649324896429572116) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3375473)) (node (node (lf 123705863954589) (lf 119852807913516) (lf 123705863954589) (lf 123705863954589)) (node (lf 56630687883331) (lf 1026932871938080844) (lf 56630687883331) (lf 56630687883331)) (node (lf 16040681643) (lf 8191327228716233981974) (lf 16040681643) (lf 16040681643)) (lf 125353386082348))) (node (node (node (lf 7158066364012550996100) (lf 1035940071326973963) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7449485359) (lf 8456421428) (lf 7449485359) (lf 7449485359)) (node (lf 16040714439) (lf 134702523645972) (lf 16040714439) (lf 16040714439)) (node (lf 1720444884563509310) (lf 891813893100847152) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 10403094675) (lf 900819991501651996) (lf 10403094675) (lf 10403094675)) (node (lf 135802505322647) (lf 864793388674187322) (lf 135802505322647) (lf 135802505322647)) (node (lf 999919527894007962) (lf 7453160222693544607756) (lf 999919527894007962) (lf 999919527894007962)) (lf 3473723)) (node (node (lf 1946378253) (lf 119852807651372) (lf 1946378253) (lf 1946378253)) (node (lf 106115691421857) (lf 8412697187890150195264) (lf 106115691421857) (lf 106115691421857)) (node (lf 1876069) (lf 936849887495585812) (lf 1876069) (lf 1876069)) (lf 3187075)) (node (node (lf 11476967587) (lf 1026943867054456876) (lf 11476967587) (lf 11476967587)) (node (lf 128107132035271) (lf 8486529206778466173004) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040911023) (lf 8191102054232423186464) (lf 16040911023) (lf 16040911023)) (lf 9060384820))) (node (node (node (lf 1155211) (lf 125353386082390) (lf 1155211) (lf 1155211)) (node (lf 16040583343) (lf 900822192269770806) (lf 16040583343) (lf 16040583343)) (node (lf 1008921229187940496) (lf 134702523744288) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3195149) (lf 1071961177267748926) (lf 3195149) (lf 3195149))) (node (node (lf 10470203538) (lf 7527136358968959959068) (lf 10470203538) (lf 10470203538)) (node (lf 34638576050203) (lf 8412634134196832010298) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232909938767) (lf 828753600296828940) (lf 52232909938767) (lf 52232909938767)) (lf 3227975)) (node (node (lf 846764701413228692) (lf 109963645501484) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 9445602264933595545760) (lf 1026932878649098316) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 13208400242012121219142) (lf 828750302432985110) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 819740903148535836)) (node (node (lf 11074289796) (lf 1116992771199516724) (lf 11074289796) (lf 11074289796)) (node (lf 13758980291) (lf 1035951066443415636) (lf 13758980291) (lf 13758980291)) (node (lf 2023635) (lf 7969759141945038684196) (lf 2023635) (lf 2023635)) (lf 100064618528822))) (node (node (node (lf 918820095555379338) (lf 1117018060974129252) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 3691421747) (lf 1026930678417883190) (lf 3691421747) (lf 3691421747)) (node (lf 48934106488855) (lf 1103486374122078256) (lf 48934106488855) (lf 48934106488855)) (lf 3277083)) (node (node (lf 819742003734659206) (lf 8412634117704157593628) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953559197) (lf 9150593969139103825978) (lf 12953559197) (lf 12953559197)) (node (lf 53332690018385) (lf 828744804740546580) (lf 53332690018385) (lf 53332690018385)) (lf 3244383)) (node (node (lf 10805829783) (lf 1116998268757737516) (lf 10805829783) (lf 10805829783)) (node (lf 1613893) (lf 13422805078) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266164902) (lf 6494019608349008805910) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 1116978477548142603)) (node (node (lf 1035923583015338118) (lf 1035933474257109044) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 130306155323595) (lf 123153758814294) (lf 130306155323595) (lf 130306155323595)) (node (lf 7986798679) (lf 1044943976207532068) (lf 7986798679) (lf 7986798679)) (lf 1116994970222805003)))) (node (node (node (node (lf 1335429) (lf 13422878806) (lf 1335429) (lf 1335429)) (node (lf 24741897609229) (lf 5772050484) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731147) (lf 1035951068054077536) (lf 7449731147) (lf 7449731147)) (node (lf 9187586568371679461560) (lf 7969885243834116915238) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 11879456909) (lf 837755296490618908) (lf 11879456909) (lf 11879456909)) (node (lf 101717107957927) (lf 8412697182392592056374) (lf 101717107957927) (lf 101717107957927)) (node (lf 136354476007624) (lf 7010429357724455305228) (lf 136354476007624) (lf 136354476007624)) (lf 3391797)) (node (node (lf 102814874558611) (lf 1008892086894460956) (lf 102814874558611) (lf 102814874558611)) (node (lf 864796144299327662) (lf 981890277923520576) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 6913040483) (lf 828753600833699860) (lf 6913040483) (lf 6913040483)) (lf 3482023)) (node (node (lf 123708011454621) (lf 136347495596076) (lf 123708011454621) (lf 123708011454621)) (node (lf 12027736550504854511682) (lf 1008918473160179788) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 130857723052202) (lf 1071984264730230806) (lf 130857723052202) (lf 130857723052202)) (lf 136348502523948))) (node (node (node (lf 11074183301) (lf 119852807913483) (lf 11074183301) (lf 11074183301)) (node (lf 4228243495) (lf 1117012562409111604) (lf 4228243495) (lf 4228243495)) (node (lf 1513262256791076940) (lf 1103500665894404116) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 17248821441) (lf 127555698294832) (lf 17248821441) (lf 17248821441))) (node (node (lf 12013723795) (lf 8043600157037493141532) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925142) (lf 918844287629230138) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 745501) (lf 7010456379322219577356) (lf 745501) (lf 745501)) (lf 3309887)) (node (node (lf 1946329101) (lf 136347495333932) (lf 1946329101) (lf 1946329101)) (node (lf 106115691323553) (lf 8486511185782886891584) (lf 106115691323553) (lf 106115691323553)) (node (lf 195719848296484) (lf 1071957876316946452) (lf 195719848296484) (lf 195719848296484)) (lf 3383707)) (node (node (lf 12013854883) (lf 1035953265466703916) (lf 12013854883) (lf 12013854883)) (node (lf 128107668971721) (lf 1117004866230616140) (lf 128107668971721) (lf 128107668971721)) (node (lf 24696963120) (lf 891813892027105312) (lf 24696963120) (lf 24696963120)) (lf 123154362794036))) (node (node (node (lf 1155085) (lf 9060728918) (lf 1155085) (lf 1155085)) (node (lf 401455) (lf 8412553067204515938358) (lf 401455) (lf 401455)) (node (lf 5704933443) (lf 1103475378200330276) (lf 5704933443) (lf 5704933443)) (node (lf 3326221) (lf 127557308973136) (lf 3326221) (lf 3326221))) (node (node (lf 1237015) (lf 8265006121918684200988) (lf 1237015) (lf 1237015)) (node (lf 1414162721943142426) (lf 1008908577555513402) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 69825364418591) (lf 7969786150348663422988) (lf 69825364418591) (lf 69825364418591)) (lf 3195211)) (node (node (lf 1302559) (lf 1026922976333217836) (lf 1302559) (lf 1302559)) (node (lf 4765294659) (lf 13422477396) (lf 4765294659) (lf 4765294659)) (node (lf 128108608643271) (lf 1044923084546768918) (lf 128108608643271) (lf 128108608643271)) (lf 864776894657298443)) (node (node (lf 125355399856260) (lf 102260219002932) (lf 125355399856260) (lf 125355399856260)) (node (lf 14698504387) (lf 1117018059967332436) (lf 14698504387) (lf 14698504387)) (node (lf 1728691) (lf 7305703376888051138596) (lf 1728691) (lf 1728691)) (lf 1116992772475125814))) (node (node (node (lf 1187979) (lf 126452293746699) (lf 1187979) (lf 1187979)) (node (lf 12282388643) (lf 918834385179476022) (lf 12282388643) (lf 12282388643)) (node (lf 53332287348821) (lf 1103500667773452336) (lf 53332287348821) (lf 53332287348821)) (lf 3227943)) (node (node (lf 270359) (lf 981870486714220572) (lf 270359) (lf 270359)) (node (lf 69823350956091) (lf 9150620990736868098106) (lf 69823350956091) (lf 69823350956091)) (node (lf 6510288929) (lf 1044917586854330388) (lf 6510288929) (lf 6510288929)) (lf 3514795)) (node (node (lf 12819095707) (lf 13422477356) (lf 12819095707) (lf 12819095707)) (node (lf 125907571876035) (lf 1117012567778066522) (lf 125907571876035) (lf 125907571876035)) (node (lf 136904835915977) (lf 7969786155846221561878) (lf 136904835915977) (lf 136904835915977)) (lf 100059182366731)) (node (node (lf 3288653861) (lf 13422460980) (lf 3288653861) (lf 3288653861)) (node (lf 130305886871693) (lf 1117019159478976598) (lf 130305886871693) (lf 130305886871693)) (node (lf 16712130743) (lf 1071984265669754916) (lf 16712130743) (lf 16712130743)) (lf 918839882200645643)))) (node (node (node (node (lf 1335431) (lf 125357748478052) (lf 1335431) (lf 1335431)) (node (lf 11068262641749675245580) (lf 126450682986548) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14027448523) (lf 1117018060370149476) (lf 14027448523) (lf 14027448523)) (node (lf 2105533) (lf 8781623047872106397734) (lf 2105533) (lf 2105533))) (node (node (lf 14027202705) (lf 85767544537116) (lf 14027202705) (lf 14027202705)) (node (lf 101717107859607) (lf 9150593966940080570422) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610245066955) (lf 7674512144379207122956) (lf 122610245066955) (lf 122610245066955)) (lf 3522869)) (node (node (lf 120409073868947) (lf 1116978477951549468) (lf 120409073868947) (lf 120409073868947)) (node (lf 860289795624386718) (lf 1116998268757901376) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1876195) (lf 828755799856988180) (lf 1876195) (lf 1876195)) (lf 3252619)) (node (node (lf 1008911880453079196) (lf 126450683002924) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 8486430125394151096454) (lf 8265123241897275113548) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1941709) (lf 6125057710773940551712) (lf 1941709) (lf 1941709)) (lf 100064618266676))) (node (node (node (lf 1237127) (lf 126452897726548) (lf 1237127) (lf 1237127)) (node (lf 11879702695) (lf 1117015860944044084) (lf 11879702695) (lf 11879702695)) (node (lf 123709085556937) (lf 1103469879702585366) (lf 123709085556937) (lf 123709085556937)) (node (lf 3318163) (lf 1044953872617635888) (lf 3318163) (lf 3318163))) (node (node (lf 7748434236364146507923) (lf 900822190524940316) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136902151184567) (lf 1008916280176803898) (lf 136902151184567) (lf 136902151184567)) (node (lf 696397) (lf 1044919785340747788) (lf 696397) (lf 696397)) (lf 3440961)) (node (node (lf 86322065875085) (lf 109963377033260) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115557171361) (lf 9150611986836148224064) (lf 106115557171361) (lf 106115557171361)) (node (lf 128108474179749) (lf 1044943975133790228) (lf 128108474179749) (lf 128108474179749)) (lf 3539327)) (node (node (lf 8338730055520019054755) (lf 136347898544172) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1044953874766045382) (lf 136347495612500) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 974899) (lf 7969849211738563002400) (lf 974899) (lf 974899)) (lf 136348502523956))) (node (node (node (lf 1207006484530044938) (lf 1117012563684425818) (lf 1207006484530044938) (lf 1207006484530044938)) (node (lf 532529) (lf 8043645207327418089526) (lf 532529) (lf 532529)) (node (lf 14698569875) (lf 1103500666968145956) (lf 14698569875) (lf 14698569875)) (node (lf 3260687) (lf 1044953873557159998) (lf 3260687) (lf 3260687))) (node (node (lf 5838921751) (lf 981894680399265820) (lf 5838921751) (lf 5838921751)) (node (lf 102816351084699) (lf 102263037788218) (lf 102816351084699) (lf 102816351084699)) (node (lf 123160269373646) (lf 7674755338759085572108) (lf 123160269373646) (lf 123160269373646)) (lf 3178833)) (node (node (lf 6375612447) (lf 109964048203820) (lf 6375612447) (lf 6375612447)) (node (lf 13624713411) (lf 126457259802708) (lf 13624713411) (lf 13624713411)) (node (lf 131407277777063) (lf 828752501456273430) (lf 131407277777063) (lf 131407277777063)) (lf 85770967351324)) (node (node (lf 6912532515) (lf 1026922976333217844) (lf 6912532515) (lf 6912532515)) (node (lf 5436448843) (lf 136347898544212) (lf 5436448843) (lf 5436448843)) (node (lf 2023543) (lf 1044931881579446308) (lf 2023543) (lf 2023543)) (lf 102263641767994))) (node (node (node (lf 1695889) (lf 819740897712635932) (lf 1695889) (lf 1695889)) (node (lf 837769598262853778) (lf 100061330178102) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 6510288983) (lf 16443572408) (lf 6510288983) (lf 6510288983)) (lf 3424553)) (node (node (lf 5972959253) (lf 1116978477548601372) (lf 5972959253) (lf 5972959253)) (node (lf 69823216705567) (lf 109964048384064) (lf 69823216705567) (lf 69823216705567)) (node (lf 123710025179297) (lf 828750302298767380) (lf 123710025179297) (lf 123710025179297)) (lf 3457381)) (node (node (lf 14966841503) (lf 13422805036) (lf 14966841503) (lf 14966841503)) (node (lf 125907571875973) (lf 123158725116000) (lf 125907571875973) (lf 125907571875973)) (node (lf 128108541542600) (lf 891813891356016662) (lf 128108541542600) (lf 128108541542600)) (lf 105562444922924)) (node (node (lf 162730942447652) (lf 125357748158516) (lf 162730942447652) (lf 162730942447652)) (node (lf 1062963875027697860) (lf 8486511200076538052698) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 25233924214) (lf 7969786164642314584102) (lf 25233924214) (lf 25233924214)) (lf 105558888153099))))) (node (node (node (node (node (lf 548875) (lf 1116998269764829248) (lf 548875) (lf 548875)) (node (lf 10994520702000933650442) (lf 112155958018100) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1695823) (lf 1026940570264436826) (lf 1695823) (lf 1695823)) (node (lf 136905775325369) (lf 891813892429758502) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1433735) (lf 85767544471580) (lf 1433735) (lf 1433735)) (node (lf 34638307581975) (lf 1116992771199762486) (lf 34638307581975) (lf 34638307581975)) (node (lf 8120967257) (lf 5682263784414951669772) (lf 8120967257) (lf 8120967257)) (lf 3309867)) (node (node (lf 85231410240267290920763402) (lf 8412697168098940895260) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115691405487) (lf 109964048711744) (lf 106115691405487) (lf 106115691405487)) (node (lf 141302345441441) (lf 6272631656766815633428) (lf 141302345441441) (lf 141302345441441)) (lf 3285391)) (node (node (lf 6510092321) (lf 1117004865827602476) (lf 6510092321) (lf 6510092321)) (node (lf 1026930679425286276) (lf 136352864649336) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906660523) (lf 7969849206241004863510) (lf 15906660523) (lf 15906660523)) (lf 5637505035))) (node (node (node (lf 1335443) (lf 13422805003) (lf 1335443) (lf 1335443)) (node (lf 3288719403) (lf 125351037157428) (lf 3288719403) (lf 3288719403)) (node (lf 14966972619) (lf 1103469879568367636) (lf 14966972619) (lf 14966972619)) (node (lf 69826438225983) (lf 127555698245674) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1812127763) (lf 1035913683047710748) (lf 1812127763) (lf 1812127763)) (node (lf 100617327796375) (lf 1116992771602710582) (lf 100617327796375) (lf 100617327796375)) (node (lf 122060489244826) (lf 6051207673089068548108) (lf 122060489244826) (lf 122060489244826)) (lf 3359035)) (node (node (lf 1286173) (lf 112155286732844) (lf 1286173) (lf 1286173)) (node (lf 175926222913568) (lf 1116998268757917760) (lf 175926222913568) (lf 175926222913568)) (node (lf 15504007331) (lf 882806691967041556) (lf 15504007331) (lf 15504007331)) (lf 3473785)) (node (node (lf 2885984291) (lf 1035947767908483116) (lf 2885984291) (lf 2885984291)) (node (lf 119310502125765) (lf 8486511192379956658252) (lf 119310502125765) (lf 119310502125765)) (node (lf 8523735087) (lf 6494001599448057430048) (lf 8523735087) (lf 8523735087)) (lf 105557411659787))) (node (node (node (lf 221195) (lf 8456405003) (lf 221195) (lf 221195)) (node (lf 16040452267) (lf 1117019159478976564) (lf 16040452267) (lf 16040452267)) (node (lf 941365585509941392) (lf 134705744887830) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3547567) (lf 936853188446388286) (lf 3547567) (lf 3547567))) (node (node (lf 46732801187861) (lf 9150422815860589019164) (lf 46732801187861) (lf 46732801187861)) (node (lf 136352328261814) (lf 918836584202731578) (lf 136352328261814) (lf 136352328261814)) (node (lf 69825498701915) (lf 7969732107153134878732) (lf 69825498701915) (lf 69825498701915)) (lf 3227973)) (node (node (lf 103914654638221) (lf 1026920777309929516) (lf 103914654638221) (lf 103914654638221)) (node (lf 141300197630113) (lf 112163608510540) (lf 141300197630113) (lf 141300197630113)) (node (lf 9003074085041038983332) (lf 6051252714582900473878) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 85770967089180)) (node (node (lf 6778363941) (lf 981884780365135924) (lf 6778363941) (lf 6778363941)) (node (lf 12175256455500754599946) (lf 1117012562409111636) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2007251) (lf 7969741127546529169444) (lf 2007251) (lf 2007251)) (lf 109963377696822))) (node (node (node (lf 702640716170477700) (lf 1117015861950873696) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 105564995960976) (lf 109963377279030) (lf 105564995960976) (lf 105564995960976)) (node (lf 12544182333624451366932) (lf 134705745018918) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3326231) (lf 1044957173836922968) (lf 3326231) (lf 3326231))) (node (node (lf 86871553228934) (lf 918820091528314908) (lf 86871553228934) (lf 86871553228934)) (node (lf 855786745484361882) (lf 981886981804605498) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1843297) (lf 6124994653782087483412) (lf 1843297) (lf 1843297)) (lf 3490133)) (node (node (lf 6375596055) (lf 1008911876090232876) (lf 6375596055) (lf 6375596055)) (node (lf 15235342531) (lf 125357748158550) (lf 15235342531) (lf 15235342531)) (node (lf 9076870068535266394278) (lf 7969741119849947774998) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 981870490002604060)) (node (node (lf 127005875298467) (lf 105558888153140) (lf 127005875298467) (lf 127005875298467)) (node (lf 5436448781) (lf 1026943867054456918) (lf 5436448781) (lf 5436448781)) (node (lf 8523800679) (lf 127555698196516) (lf 8523800679) (lf 8523800679)) (lf 1008908580172857402)))) (node (node (node (node (lf 1106053) (lf 112163608428555) (lf 1106053) (lf 1106053)) (node (lf 837765199679471754) (lf 1035940071326974004) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 7449747535) (lf 9150612004428334268512) (lf 7449747535) (lf 7449747535)) (node (lf 9445854497302812360920) (lf 999900283486847014) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1695919) (lf 1116978477548273692) (lf 1695919) (lf 1695919)) (node (lf 11437512780695877238806) (lf 1116992771199778870) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 16644833497) (lf 6272559594774731063308) (lf 16644833497) (lf 16644833497)) (lf 3457325)) (node (node (lf 87421711769747) (lf 8412724189696705167388) (lf 87421711769747) (lf 87421711769747)) (node (lf 105015911309487) (lf 8265060184905422045248) (lf 105015911309487) (lf 105015911309487)) (node (lf 1153045214564843680) (lf 7969732111551181389844) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3408241)) (node (node (lf 123708011454623) (lf 123151745450028) (lf 123708011454623) (lf 123708011454623)) (node (lf 1468220762757849154) (lf 1035940071327039564) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 15235375275) (lf 1044953870872805398) (lf 15235375275) (lf 15235375275)) (lf 125351036813323))) (node (node (node (lf 10000375941) (lf 1117004865827602443) (lf 10000375941) (lf 10000375941)) (node (lf 3154468903) (lf 1008926169741606964) (lf 3154468903) (lf 3154468903)) (node (lf 16040845519) (lf 1103486372243030036) (lf 16040845519) (lf 16040845519)) (node (lf 1720444884026638398) (lf 936849889374634032) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 12013707411) (lf 7527091322972686172188) (lf 12013707411) (lf 12013707411)) (node (lf 135801968320663) (lf 8265006138411358617658) (lf 135801968320663) (lf 135801968320663)) (node (lf 794715) (lf 6125012663782550487052) (lf 794715) (lf 794715)) (lf 3522875)) (node (node (lf 18143888187405) (lf 123151745187884) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691389105) (lf 8486484164185122619456) (lf 106115691389105) (lf 106115691389105)) (node (lf 55531981545509) (lf 972878684514615316) (lf 55531981545509) (lf 55531981545509)) (lf 3219847)) (node (node (lf 12013838499) (lf 1035951066443415596) (lf 12013838499) (lf 12013838499)) (node (lf 128107668906183) (lf 9150611993433217990732) (lf 128107668906183) (lf 128107668906183)) (node (lf 131407076245678) (lf 828759099197227040) (lf 131407076245678) (lf 131407076245678)) (lf 5637570571))) (node (node (node (lf 1269899) (lf 126452897726550) (lf 1269899) (lf 1269899)) (node (lf 1450033) (lf 837769591886659638) (lf 1450033) (lf 1450033)) (node (lf 1728595) (lf 1103500666699710496) (lf 1728595) (lf 1728595)) (node (lf 3244301) (lf 999907981276201030) (lf 3244301) (lf 3244301))) (node (node (lf 10000416900) (lf 864776895999770652) (lf 10000416900) (lf 10000416900)) (node (lf 1414164371814629418) (lf 9150503897146556252218) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 69825364451415) (lf 7969759128750899150860) (lf 69825364451415) (lf 69825364451415)) (lf 3293511)) (node (node (lf 846764701413228684) (lf 102260219002924) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 9445602264933595480224) (lf 1035940077903855692) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 13208400242012121219110) (lf 7010483406417541988374) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 819740903416971292)) (node (node (lf 15302172834) (lf 100064014286900) (lf 15302172834) (lf 15302172834)) (node (lf 14698520779) (lf 1117015860944044116) (lf 14698520779) (lf 14698520779)) (node (lf 2023603) (lf 1044928583044513828) (lf 2023603) (lf 2023603)) (lf 1008906381149601846))) (node (node (node (lf 918820095354028164) (lf 1117018059967332363) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 3959857203) (lf 1035937877672640566) (lf 3959857203) (lf 3959857203)) (node (lf 52232641372183) (lf 1103489672657010736) (lf 52232641372183) (lf 52232641372183)) (lf 3326235)) (node (node (lf 2214780949) (lf 8486421093999130017820) (lf 2214780949) (lf 2214780949)) (node (lf 105565801365660) (lf 1008908579568877626) (lf 105565801365660) (lf 105565801365660)) (node (lf 53332690018337) (lf 7010438369321756573716) (lf 53332690018337) (lf 53332690018337)) (lf 3277151)) (node (node (lf 12819112095) (lf 105561572507692) (lf 12819112095) (lf 12819112095)) (node (lf 55531042086981) (lf 1008926176720978010) (lf 55531042086981) (lf 55531042086981)) (node (lf 9076870067985174806694) (lf 828759098526138390) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 85770967695388)) (node (node (lf 1035927981061849222) (lf 1116998268757737524) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 114912724082829) (lf 1035953265466703958) (lf 114912724082829) (lf 114912724082829)) (node (lf 7986798647) (lf 1044949473765752868) (lf 7986798647) (lf 7986798647)) (lf 102263642112058)))) (node (node (node (node (lf 1597573) (lf 13422477323) (lf 1597573) (lf 1597573)) (node (lf 26941055082509) (lf 119852807913524) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989319) (lf 1117015861346893920) (lf 6375989319) (lf 6375989319)) (node (lf 9445854496202495295672) (lf 1044949473899970598) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 14026940557) (lf 864776894657495068) (lf 14026940557) (lf 14026940557)) (node (lf 105015777091751) (lf 8486484158687564480566) (lf 105015777091751) (lf 105015777091751)) (node (lf 1794139) (lf 7231790286609372577804) (lf 1794139) (lf 1794139)) (lf 3424565)) (node (node (lf 120407060603027) (lf 9150611967044938924060) (lf 120407060603027) (lf 120407060603027)) (node (lf 864796144299327646) (lf 1008911876090396736) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 6778806339) (lf 7969741118750436147220) (lf 6778806339) (lf 6778806339)) (lf 3539313)) (node (node (lf 123708011454609) (lf 8456405036) (lf 123708011454609) (lf 123708011454609)) (node (lf 127007083520195) (lf 1026932871938097228) (lf 127007083520195) (lf 127007083520195)) (node (lf 129757540335786) (lf 828753601236353050) (lf 129757540335786) (lf 129757540335786)) (lf 136347495268363))) (node (node (node (lf 13221666949) (lf 123154362794068) (lf 13221666949) (lf 13221666949)) (node (lf 7449468967) (lf 119855223881780) (lf 7449468967) (lf 7449468967)) (node (lf 114912858317001) (lf 1103503964429336596) (lf 114912858317001) (lf 114912858317001)) (node (lf 141303889002688) (lf 1071957878195994672) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 14161207443) (lf 8264961085922410414108) (lf 14161207443) (lf 14161207443)) (node (lf 9076626847213796245654) (lf 109963645714490) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 794709) (lf 7305604284502109274124) (lf 794709) (lf 794709)) (lf 3350935)) (node (node (lf 88521223397525) (lf 8456142892) (lf 88521223397525) (lf 88521223397525)) (node (lf 141300197744817) (lf 9150593972437638709312) (lf 141300197744817) (lf 141300197744817)) (node (lf 128108474425541) (lf 7969849205141493235732) (lf 128108474425541) (lf 128108474425541)) (lf 3408255)) (node (node (lf 15235080355) (lf 1117018059967332396) (lf 15235080355) (lf 15235080355)) (node (lf 972891882211819716) (lf 123151745466452) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 202317522141232) (lf 972878685319921696) (lf 202317522141232) (lf 202317522141232)) (lf 125353386082356))) (node (node (node (lf 42334217805837) (lf 8456421387) (lf 42334217805837) (lf 42334217805837)) (node (lf 4362477613) (lf 9150422830154240180278) (lf 4362477613) (lf 4362477613)) (node (lf 6107619411) (lf 1103478676735262756) (lf 6107619411) (lf 6107619411)) (node (lf 3162383) (lf 999917876880851032) (lf 3162383) (lf 3162383))) (node (node (lf 5838659603) (lf 918844285615964188) (lf 5838659603) (lf 5838659603)) (node (lf 103916399648939) (lf 1026922976333430842) (lf 103916399648939) (lf 103916399648939)) (node (lf 105784551419033653416149022) (lf 1044931879968833548) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3244363)) (node (node (lf 2214846491) (lf 1035930175722176556) (lf 2214846491) (lf 2214846491)) (node (lf 5033730115) (lf 119860189937748) (lf 5033730115) (lf 5033730115)) (node (lf 128108608643239) (lf 6125057705276382412822) (lf 128108608643239) (lf 128108608643239)) (lf 109961632866332)) (node (node (lf 15302172804) (lf 102260353220660) (lf 15302172804) (lf 15302172804)) (node (lf 8043708269824413548682) (lf 125352782102612) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1108019663920054450) (lf 7453277329477995986980) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 100064618856502))) (node (node (node (lf 1187975) (lf 136348502573176) (lf 1187975) (lf 1187975)) (node (lf 12282388627) (lf 8265060179407863906358) (lf 12282388627) (lf 12282388627)) (node (lf 66526426882133) (lf 134705745100848) (lf 66526426882133) (lf 66526426882133)) (lf 3260711)) (node (node (lf 5972959255) (lf 1008892084881096732) (lf 5972959255) (lf 5972959255)) (node (lf 35738356211759) (lf 1116994970625966138) (lf 35738356211759) (lf 35738356211759)) (node (lf 6510223393) (lf 828747003763834900) (lf 6510223393) (lf 6510223393)) (lf 3375461)) (node (node (lf 14966579355) (lf 119860189937708) (lf 14966579355) (lf 14966579355)) (node (lf 125907840311491) (lf 119860190232666) (lf 125907840311491) (lf 125907840311491)) (node (lf 136904835899593) (lf 8191147084731138834454) (lf 136904835899593) (lf 136904835899593)) (lf 102263641554988)) (node (node (lf 319525) (lf 13422477364) (lf 319525) (lf 319525)) (node (lf 130306155323589) (lf 126452293746774) (lf 130306155323589) (lf 130306155323589)) (node (lf 16577781943) (lf 828755801064947750) (lf 16577781943) (lf 16577781943)) (lf 105562176651328)))) (node (node (node (node (lf 1597575) (lf 126457260073062) (lf 1597575) (lf 1597575)) (node (lf 1351106279510458380) (lf 136347495596084) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14027448519) (lf 1117019159881777254) (lf 14027448519) (lf 14027448519)) (node (lf 2007277) (lf 1044957170481479718) (lf 2007277) (lf 2007277))) (node (node (lf 936845490254913676) (lf 85767678754844) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 135802102669479) (lf 1008906380545622070) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610245066907) (lf 7969660049559096819724) (lf 122610245066907) (lf 122610245066907)) (lf 3359031)) (node (node (lf 6862900449933387776138) (lf 100059182432300) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1581121) (lf 105561572671552) (lf 1581121) (lf 1581121)) (node (lf 15369789635) (lf 828759098391920660) (lf 15369789635) (lf 15369789635)) (lf 3375481)) (node (node (lf 8265006124671624773776) (lf 136347495612460) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1035937878814244998) (lf 8412697194487219961932) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15906676941) (lf 6493992592248802672672) (lf 15906676941) (lf 15906676941)) (lf 102263641554996))) (node (node (node (lf 1368199) (lf 126450682986507) (lf 1368199) (lf 1368199)) (node (lf 12819243183) (lf 123153758814260) (lf 12819243183) (lf 12819243183)) (node (lf 114912724066449) (lf 1103472078725873686) (lf 114912724066449) (lf 114912724066449)) (node (lf 3350935) (lf 8781623053369664536624) (lf 3350935) (lf 3350935))) (node (node (lf 1220629) (lf 7527109337371195686940) (lf 1220629) (lf 1220629)) (node (lf 12886417590) (lf 1026930678686318650) (lf 12886417590) (lf 12886417590)) (node (lf 696349) (lf 8781343810401557757964) (lf 696349) (lf 696349)) (lf 3473729)) (node (node (lf 103914386186389) (lf 100061195714604) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115557105825) (lf 1026926276613275712) (lf 106115557105825) (lf 106115557105825)) (node (lf 9003074085041039229124) (lf 7969903248337021779988) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 100064618266635)) (node (node (lf 1351717) (lf 109963377033268) (lf 1351717) (lf 1351717)) (node (lf 1044953874766045380) (lf 8456421460) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 811059) (lf 8191327234213792120864) (lf 811059) (lf 811059)) (lf 136347495333899))) (node (node (node (lf 86321394720901) (lf 119855828156506) (lf 86321394720901) (lf 86321394720901)) (node (lf 105564995960976) (lf 8265006136212335362102) (lf 105564995960976) (lf 105564995960976)) (node (lf 119860928987282) (lf 134705745002532) (lf 119860928987282) (lf 119860928987282)) (node (lf 3293455) (lf 8191291226307494019142) (lf 3293455) (lf 3293455))) (node (node (lf 47832446984211) (lf 1026930676673052700) (lf 47832446984211) (lf 47832446984211)) (node (lf 855787295844221098) (lf 1035930175722405946) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 123160269373598) (lf 7969903243938975268876) (lf 123160269373598) (lf 123160269373598)) (lf 3211601)) (node (node (lf 2080595991) (lf 918839882200645676) (lf 2080595991) (lf 2080595991)) (node (lf 14161584323) (lf 136352864600148) (lf 14161584323) (lf 14161584323)) (node (lf 135805324288199) (lf 7969732112650693017622) (lf 135805324288199) (lf 135805324288199)) (lf 85767544340491)) (node (node (lf 6912598055) (lf 1116994970222805044) (lf 6912598055) (lf 6912598055)) (node (lf 44535388921869) (lf 1026940568519524438) (lf 44535388921869) (lf 44535388921869)) (node (lf 8523817079) (lf 855785095276511268) (lf 8523817079) (lf 8523817079)) (lf 102260219002891))) (node (node (node (lf 1302667) (lf 837755296490553372) (lf 1302667) (lf 1302667)) (node (lf 169328347856932) (lf 981884780365381686) (lf 169328347856932) (lf 169328347856932)) (node (lf 8120901719) (lf 134705745215550) (lf 8120901719) (lf 8120901719)) (lf 3457321)) (node (node (lf 729109) (lf 85770363371548) (lf 729109) (lf 729109)) (node (lf 69823216672815) (lf 981894682815184960) (lf 69823216672815) (lf 69823216672815)) (node (lf 141302345490641) (lf 7010483405318030360596) (lf 141302345490641) (lf 141302345490641)) (lf 3539301)) (node (node (lf 1318945) (lf 112155823800364) (lf 1318945) (lf 1318945)) (node (lf 125907840311429) (lf 1117018065336205412) (lf 125907840311429) (lf 125907840311429)) (node (lf 136355080093896) (lf 972878684648833046) (lf 136355080093896) (lf 136355080093896)) (lf 13422878764)) (node (node (lf 1400875) (lf 126457259802676) (lf 1400875) (lf 1400875)) (node (lf 936861435992506508) (lf 9150593986731289870426) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 206716307161176) (lf 1044931881713664038) (lf 206716307161176) (lf 206716307161176)) (lf 1008911878707740736))))) (node (node (node (node (node (lf 286739) (lf 1116998268757737483) (lf 286739) (lf 286739)) (node (lf 11745452195) (lf 981896874993221684) (lf 11745452195) (lf 11745452195)) (node (lf 5436465227) (lf 9150621008329054142554) (lf 5436465227) (lf 5436465227)) (node (lf 141303956185305) (lf 909828290939273254) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1695879) (lf 981870486713892892) (lf 1695879) (lf 1695879)) (node (lf 11437260579116744491030) (lf 100064014532662) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 136904298930377) (lf 5903624713299868942348) (lf 136904298930377) (lf 136904298930377)) (lf 3375405)) (node (node (lf 85232590831888008332066826) (lf 8486484144393913319452) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115691405471) (lf 918839882737614912) (lf 106115691405471) (lf 106115691405471)) (node (lf 1153045214564909264) (lf 6493992585651732906004) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3309935)) (node (node (lf 10625756967207516225564) (lf 112158642372652) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1026932878448541828) (lf 981896874993287244) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15906463915) (lf 8781541974282720559126) (lf 15906463915) (lf 15906463915)) (lf 119852807585803))) (node (node (node (lf 1597587) (lf 112155823800331) (lf 1597587) (lf 1597587)) (node (lf 3288719399) (lf 126450683002932) (lf 3288719399) (lf 3288719399)) (node (lf 16040714443) (lf 1103472078591655956) (lf 16040714443) (lf 16040714443)) (node (lf 1720444884563640414) (lf 855785096081817648) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 3422773267) (lf 1116978477548339228) (lf 3422773267) (lf 3422773267)) (node (lf 105015642742935) (lf 900825491073138746) (lf 105015642742935) (lf 105015642742935)) (node (lf 122060489179290) (lf 6272568601973985820684) (lf 122060489179290) (lf 122060489179290)) (lf 3391803)) (node (node (lf 18143888236557) (lf 5637570604) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691421881) (lf 105561572687936) (lf 106115691421881) (lf 106115691421881)) (node (lf 1859779) (lf 891813891221798932) (lf 1859779) (lf 1859779)) (lf 3506553)) (node (node (lf 2886000675) (lf 1117012562409111596) (lf 2886000675) (lf 2886000675)) (node (lf 128106595147973) (lf 9150593979034708475980) (lf 128106595147973) (lf 128106595147973)) (node (lf 13503584176538181550126) (lf 828753601639006240) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 13422878772))) (node (node (node (lf 352267) (lf 119855827861590) (lf 352267) (lf 352267)) (node (lf 12819226791) (lf 126452293746740) (lf 12819226791) (lf 12819226791)) (node (lf 1008921229322190992) (lf 1103472079396962336) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3383707) (lf 972881985465417790) (lf 3383707) (lf 3383707))) (node (node (lf 85771907383428) (lf 837755301054070812) (lf 85771907383428) (lf 85771907383428)) (node (lf 16644571321) (lf 8043699252721969889338) (lf 16644571321) (lf 16644571321)) (node (lf 69825498701911) (lf 1044925282898968588) (lf 69825498701911) (lf 69825498701911)) (lf 3162439)) (node (node (lf 103914386137229) (lf 100064014286892) (lf 103914386137229) (lf 103914386137229)) (node (lf 7121298999747529801888) (lf 981896882375311436) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1892455) (lf 6125039690877872898070) (lf 1892455) (lf 1892455)) (lf 85765396856843)) (node (node (lf 6778429477) (lf 1008906378532012084) (lf 6778429477) (lf 6778429477)) (node (lf 13893214411) (lf 119855223881812) (lf 13893214411) (lf 13893214411)) (node (lf 2007219) (lf 1044926384021225508) (lf 2007219) (lf 2007219)) (lf 100064618512438))) (node (node (node (lf 7526974222789667537028) (lf 123154363039840) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12886352016) (lf 109963377295414) (lf 12886352016) (lf 12886352016)) (node (lf 52232775721031) (lf 1103478677137915946) (lf 52232775721031) (lf 52232775721031)) (node (lf 3490073) (lf 1071984269159415896) (lf 3490073) (lf 3490073))) (node (node (lf 100065692762246) (lf 8043699236229295472668) (lf 100065692762246) (lf 100065692762246)) (node (lf 12953559227) (lf 8412724206189379584058) (lf 12953559227) (lf 12953559227)) (node (lf 6510338129) (lf 6272568606372032331796) (lf 6510338129) (lf 6510338129)) (lf 3539285)) (node (node (lf 6375858207) (lf 1026926274868150316) (lf 6375858207) (lf 6375858207)) (node (lf 14161633475) (lf 126457259802710) (lf 14161633475) (lf 14161633475)) (node (lf 8781695141208057757862) (lf 8191102048734865047574) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 1026906483658555403)) (node (node (lf 127005875364007) (lf 981890277923356724) (lf 127005875364007) (lf 127005875364007)) (node (lf 5167947789) (lf 1035951066443415638) (lf 5167947789) (lf 5167947789)) (node (lf 8523800663) (lf 1071957877390688292) (lf 8523800663) (lf 8523800663)) (lf 1026922976333217803)))) (node (node (node (node (lf 1138821) (lf 13422878804) (lf 1138821) (lf 1138821)) (node (lf 26941055131685) (lf 1117004865827602484) (lf 26941055131685) (lf 26941055131685)) (node (lf 5302214727) (lf 1026943868799320160) (lf 5302214727) (lf 5302214727)) (node (lf 9445854497302812360888) (lf 127555698212902) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 7600842271574581133446) (lf 85770363043868) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11437512784544503480342) (lf 100064014549046) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 16644776136) (lf 6493920523659648335884) (lf 16644776136) (lf 16644776136)) (lf 3522861)) (node (node (lf 102815008792731) (lf 8486511165991677591580) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015911309471) (lf 9150503900445091135552) (lf 105015911309471) (lf 105015911309471)) (node (lf 1153045214162190496) (lf 1044925283435839508) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 3441009)) (node (node (lf 106113677893777) (lf 125351037141036) (lf 106113677893777) (lf 106113677893777)) (node (lf 1468229558850871362) (lf 1117004865827668044) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 130857723248842) (lf 8781623039076013375510) (lf 130857723248842) (lf 130857723248842)) (lf 126452897726508))) (node (node (node (lf 11074117765) (lf 9060401236) (lf 11074117765) (lf 11074117765)) (node (lf 4228243499) (lf 1026940568519524404) (lf 4228243499) (lf 4228243499)) (node (lf 1712209) (lf 1103492969312894996) (lf 1712209) (lf 1712209)) (node (lf 17249018081) (lf 972878686393663536) (lf 17249018081) (lf 17249018081))) (node (node (lf 14161191059) (lf 819740899725983772) (lf 14161191059) (lf 14161191059)) (node (lf 7010591510958326464662) (lf 8412580091001303466042) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 745557) (lf 6272586616372495335436) (lf 745557) (lf 745557)) (lf 3211583)) (node (node (lf 2214830101) (lf 125351036878892) (lf 2214830101) (lf 2214830101)) (node (lf 106115691389089) (lf 9150566950839874437184) (lf 106115691389089) (lf 106115691389089)) (node (lf 195719848542276) (lf 999900282278887444) (lf 195719848542276) (lf 195719848542276)) (lf 3416479)) (node (node (lf 15235063971) (lf 1117015860944044076) (lf 15235063971) (lf 15235063971)) (node (lf 128107132035269) (lf 1026932873683042380) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449747505) (lf 7305703374689027883040) (lf 7449747505) (lf 7449747505)) (lf 9328820276))) (node (node (node (lf 1400971) (lf 126450683002891) (lf 1400971) (lf 1400971)) (node (lf 3288719405) (lf 837769592020877366) (lf 3288719405) (lf 3288719405)) (node (lf 5839167571) (lf 134705744969760) (lf 5839167571) (lf 5839167571)) (node (lf 3260685) (lf 1071965575314260038) (lf 3260685) (lf 3260685))) (node (node (lf 85771907383428) (lf 864776896133988380) (lf 85771907383428) (lf 85771907383428)) (node (lf 1414164371814629402) (lf 102260353433658) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 69825364451359) (lf 1044928581433901068) (lf 69825364451359) (lf 69825364451359)) (lf 3342663)) (node (node (lf 846763051944411276) (lf 102260353220652) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 9445602264933327044768) (lf 1117004871196672076) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 13208400242012120989734) (lf 7969714098252183502870) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 837755296490422283)) (node (node (lf 125355399856260) (lf 109963645501492) (lf 125355399856260) (lf 125355399856260)) (node (lf 13893198019) (lf 123153758814292) (lf 13893198019) (lf 13893198019)) (node (lf 1859795) (lf 828759099465662500) (lf 1859795) (lf 1859795)) (lf 1035927978913873974))) (node (node (node (lf 647215) (lf 1117019159478976523) (lf 647215) (lf 647215)) (node (lf 3959873587) (lf 1117002670965456950) (lf 3959873587) (lf 3959873587)) (node (lf 103367511432038939215151126) (lf 1103490772168654896) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3178785)) (node (node (lf 188437) (lf 9150503880653881835548) (lf 188437) (lf 188437)) (node (lf 1564735) (lf 8486529196882861523002) (lf 1564735) (lf 1564735)) (node (lf 53332689952801) (lf 7969669061156398088212) (lf 53332689952801) (lf 53332689952801)) (lf 3318163)) (node (node (lf 14966595743) (lf 112163608428588) (lf 14966595743) (lf 14966595743)) (node (lf 1459221259950268482) (lf 1026940575230492762) (lf 1459221259950268482) (lf 1459221259950268482)) (node (lf 136904835916005) (lf 7010555464011580047382) (lf 136904835916005) (lf 136904835916005)) (lf 9060122668)) (node (node (lf 1035927981531652230) (lf 105561572507700) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 130305886871749) (lf 1117018059967332438) (lf 130305886871749) (lf 130305886871749)) (node (lf 7986667575) (lf 8191327236412815376420) (lf 7986667575) (lf 7986667575)) (lf 109964048785472)))) (node (node (node (node (lf 1138823) (lf 123158725189728) (lf 1138823) (lf 1138823)) (node (lf 11068262641749675245580) (lf 123151745450036) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 7449731143) (lf 9150621013826612281444) (lf 7449731143) (lf 7449731143)) (node (lf 2105589) (lf 8191327237512327004198) (lf 2105589) (lf 2105589))) (node (node (lf 11879587985) (lf 109961632186396) (lf 11879587985) (lf 11879587985)) (node (lf 105015777091735) (lf 9150566945342316298294) (lf 105015777091735) (lf 105015777091735)) (node (lf 6376087579) (lf 7305577262904345001996) (lf 6376087579) (lf 6376087579)) (lf 3473717)) (node (node (lf 120409073885339) (lf 1026906485403975708) (lf 120409073885339) (lf 120409073885339)) (node (lf 864796144299262110) (lf 1026926274868314176) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 6778806307) (lf 1044926382947483668) (lf 6778806307) (lf 6778806307)) (lf 3359091)) (node (node (lf 864779649745649808) (lf 119852807929900) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 127007486189767) (lf 1035940071327055948) (lf 127007486189767) (lf 127007486189767)) (node (lf 130857051963562) (lf 828759098794573850) (lf 130857051963562) (lf 130857051963562)) (lf 9060728876))) (node (node (node (lf 13221798021) (lf 125353386082388) (lf 13221798021) (lf 13221798021)) (node (lf 7449600047) (lf 1026943867054456884) (lf 7449600047) (lf 7449600047)) (node (lf 123709085573325) (lf 134705744871444) (lf 123709085573325) (lf 123709085573325)) (node (lf 3195139) (lf 7305766433879904206896) (lf 3195139) (lf 3195139))) (node (node (lf 12013756563) (lf 9150404801462079504412) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651826838) (lf 109963645730874) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 794701) (lf 7453178237092054122508) (lf 794701) (lf 794701)) (lf 3375425)) (node (node (lf 88521223397517) (lf 837769590141796396) (lf 88521223397517) (lf 88521223397517)) (node (lf 141300197744801) (lf 1008911878103760960) (lf 141300197744801) (lf 141300197744801)) (node (lf 125909316706469) (lf 7969885233938512265236) (lf 125909316706469) (lf 125909316706469)) (lf 3441023)) (node (node (lf 12013887651) (lf 125352782102572) (lf 12013887651) (lf 12013887651)) (node (lf 1044949476249747652) (lf 125351037157460) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 24696717360) (lf 999900283084193824) (lf 24696717360) (lf 24696717360)) (lf 125351036878859))) (node (node (node (lf 1206988891270258698) (lf 1035947767908483083) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 401453) (lf 900825490804703286) (lf 401453) (lf 401453)) (node (lf 5839151123) (lf 134702523777060) (lf 5839151123) (lf 5839151123)) (node (lf 3211535) (lf 127557845844056) (lf 3211535) (lf 3211535))) (node (node (lf 3691241495) (lf 109961632448540) (lf 3691241495) (lf 3691241495)) (node (lf 105015911276699) (lf 1035930175722389562) (lf 105015911276699) (lf 105015911276699)) (node (lf 123710025195727) (lf 1071957875780075532) (lf 123710025195727) (lf 123710025195727)) (lf 3293515)) (node (node (lf 2214846487) (lf 1116994970222805036) (lf 2214846487) (lf 2214846487)) (node (lf 5033746499) (lf 123158724870228) (lf 5033746499) (lf 5033746499)) (node (lf 135805726957799) (lf 6272631657866327261206) (lf 135805726957799) (lf 135805726957799)) (lf 109961632899100)) (node (node (lf 1368103) (lf 981886979388424244) (lf 1368103) (lf 1368103)) (node (lf 1679437) (lf 1117019159478976596) (lf 1679437) (lf 1679437)) (node (lf 2040053) (lf 7969786163542802956324) (lf 2040053) (lf 2040053)) (lf 918836583665713163))) (node (node (node (lf 1302673) (lf 136347898544139) (lf 1302673) (lf 1302673)) (node (lf 12550824099) (lf 8412634131997808754742) (lf 12550824099) (lf 12550824099)) (node (lf 5973401685) (lf 1103512762401538096) (lf 5973401685) (lf 5973401685)) (lf 3309863)) (node (node (lf 729111) (lf 1026906483659014172) (lf 729111) (lf 729111)) (node (lf 69823350956087) (lf 918844288031883328) (lf 69823350956087) (lf 69823350956087)) (node (lf 123710025179345) (lf 6051252713483388846100) (lf 123710025179345) (lf 123710025179345)) (lf 3391845)) (node (node (lf 12819095703) (lf 125357748158508) (lf 12819095703) (lf 12819095703)) (node (lf 125907840344261) (lf 1026943873765376096) (lf 125907840344261) (lf 125907840344261)) (node (lf 1117020816129425608) (lf 1044931880639922198) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 102258474057739)) (node (node (lf 401447) (lf 119860189937716) (lf 401447) (lf 401447)) (node (lf 130306155323533) (lf 136347898544214) (lf 130306155323533) (lf 130306155323533)) (node (lf 2039929) (lf 828759099599880230) (lf 2039929) (lf 2039929)) (lf 105558753935371)))) (node (node (node (node (lf 1204363) (lf 126457259802635) (lf 1204363) (lf 1204363)) (node (lf 1351104630041640972) (lf 8456405044) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14966989007) (lf 1103463281961631756) (lf 14966989007) (lf 14966989007)) (node (lf 2007229) (lf 1071984265803972646) (lf 2007229) (lf 2007229))) (node (node (lf 1204243) (lf 981870486713958428) (lf 1204243) (lf 1204243)) (node (lf 135802102669463) (lf 8486529194683838267446) (lf 135802102669463) (lf 135802102669463)) (node (lf 122610245001371) (lf 8191020978444014092300) (lf 122610245001371) (lf 122610245001371)) (lf 3408183)) (node (node (lf 8043492070650799079562) (lf 102258474123308) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 35738356162593) (lf 1008911876090413120) (lf 35738356162593) (lf 35738356162593)) (node (lf 15369789603) (lf 7969786154746709934100) (lf 15369789603) (lf 15369789603)) (lf 3408249)) (node (node (lf 1008911880453079184) (lf 8456421420) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1035941177416278150) (lf 9150566957436944203852) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1957999) (lf 828752502127362080) (lf 1957999) (lf 1957999)) (lf 102258474123275))) (node (node (node (lf 1630343) (lf 136348502523988) (lf 1630343) (lf 1630343)) (node (lf 16040468655) (lf 1035953265466703924) (lf 16040468655) (lf 16040468655)) (node (lf 123709085556881) (lf 1103473178237517846) (lf 123709085556881) (lf 123709085556881)) (node (lf 3449251) (lf 1044957171152568368) (lf 3449251) (lf 3449251))) (node (node (lf 3557007381) (lf 837755298235498524) (lf 3557007381) (lf 3557007381)) (node (lf 136352328261814) (lf 1035937877941076026) (lf 136352328261814) (lf 136352328261814)) (node (lf 630813) (lf 7453205258689818394636) (lf 630813) (lf 630813)) (lf 3522881)) (node (node (lf 103914386186381) (lf 100061329932332) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115288670369) (lf 9150620994035402981440) (lf 106115288670369) (lf 106115288670369)) (node (lf 9003074085041039229092) (lf 8191327227616722354196) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 123154362793995)) (node (node (lf 6778298403) (lf 918834384642424884) (lf 6778298403) (lf 6778298403)) (node (lf 99739700883462732043010058) (lf 1008926169741606996) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1666396739890462770) (lf 1044957170078826528) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 9060728884))) (node (node (node (lf 112709673787525) (lf 1026943869403299936) (lf 112709673787525) (lf 112709673787525)) (node (lf 12886352046) (lf 8412580088802280210486) (lf 12886352046) (lf 12886352046)) (node (lf 5973385285) (lf 1103512761596231716) (lf 5973385285) (lf 5973385285)) (node (lf 3326223) (lf 8781623065464292442182) (lf 3326223) (lf 3326223))) (node (node (lf 10256777044239291965458) (lf 1035937875927810076) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 855787295844221082) (lf 8265123232001670463546) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1008928926708908190) (lf 5682272796012252938260) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3244369)) (node (node (lf 4228112411) (lf 105558753935404) (lf 4228112411) (lf 4228112411)) (node (lf 15235326147) (lf 13422805076) (lf 15235326147) (lf 15235326147)) (node (lf 128108608413863) (lf 1044925283570057238) (lf 128108608413863) (lf 128108608413863)) (lf 85771235786780)) (node (node (lf 6912663591) (lf 102263037575220) (lf 6912663591) (lf 6912663591)) (node (lf 42336231399437) (lf 1035947767908483158) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121147495) (lf 882806693040783396) (lf 8121147495) (lf 8121147495)) (lf 102263910203450))) (node (node (node (lf 1433739) (lf 864776894657429532) (lf 1433739) (lf 1433739)) (node (lf 169328347856916) (lf 1008906378532257846) (lf 169328347856916) (lf 169328347856916)) (node (lf 66526963769429) (lf 134705745428568) (lf 66526963769429) (lf 66526963769429)) (lf 3522857)) (node (node (lf 729121) (lf 1026906483659030556) (lf 729121) (lf 729121)) (node (lf 96111964126363120197550110) (lf 1026930679088971840) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 123710025113761) (lf 7969714097152671875092) (lf 123710025113761) (lf 123710025113761)) (lf 3359079)) (node (node (lf 4362346525) (lf 981896874993221676) (lf 4362346525) (lf 4362346525)) (node (lf 1026932878649893058) (lf 125357748371556) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 136355080077512) (lf 999900282413105174) (lf 136355080077512) (lf 136355080077512)) (lf 13422911532)) (node (node (lf 32438747504683) (lf 136352864600116) (lf 32438747504683) (lf 32438747504683)) (node (lf 1062963875027697804) (lf 1008926171754922074) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 25233924184) (lf 8781442903887011250214) (lf 25233924184) (lf 25233924184)) (lf 1026926277217255488))))))
set_option maxRecDepth 524288 in
private def p27648 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf40f641eb807a07aa0f7c03d03dd0836027820c9d23013c748460d8bae18321cdc03f073503ae01d80ea80cf012c033406580960192035c04b00d5039601d80e48a7b176429e45458bb215122a0c5d90a81150e2ec85428c1f175c30746138bae184a308c5d70c2139e60268e78823f013408f411d809a04721cec03f07390e7e01f839e9d5b0d847564e6f807a39ba7d1c59d0c4519d601d86749f43149c015468d8e261a32358c16b01d1132e26684cb0d620c027cfc16f09f606627cec4fb03350e8601f83a09d6305bc27146b389f605bc27046839d621382335c6830cd50d3e37786b2868f0d3c30d83468db31ad436c4f9b88420ffa071c03d02d60a6c0714f9982d6023a7cbc029070d3e5603b807b09c5196e214856c80e3196c0384f938136107c0474f919e12016a7c7c08f003e03927c6c23f04c93e2e02386608c7b012431e8f709f131c5436086bf06493e1e01e83ab0abe0e7a7c2c35707893e0e04d8f7e9f031b24369c72d0da53dfe0278239011d3df601e823b011d3dce0af80451ee53dee03d8f79811a09827bbc41f09c53dd621684e29ee7029414286609ee3101c1ab838e9edf140c224465f8cbe01c27b6c0770e33022413046558caa01c2358c6b100e116fe39787190b7d3dae01980c68d63196c38286b09ed302241324657801601c432b86368d0b1bbc3424f6781523d92073c03b01cd3d9601d817901c93d7e06080bf13a51c6e01d80a91ebd1b1638d86c49ec70d341634f6180763d7e0b580e48d9f1ad43674f5d81520332064c14101913b8e7948ee31e453c2678480709eb700bc7acc1ab03953bee16580711df6041274ec0711d3a10ca7abc33f058d3a7674e86549eab3ccc1924f53865a0ae27a8c29506993c060d48f0084030b2c1004f4f8986303a7a0c0891e813d3679481fb0cfa1c92349c72f0d253d2e12a83249e93025c19f8f349e8f0bcc1904f458d7e17fc36087289e871cd4353c72f0d4d1a0e38286829e8301dc1324f3f84da3b9279ec26d04fe1a6c36087291e513cee30582c68ca71b8435a8652873300fc20e835907313ce601980cc8ca31a1437786509e6f025c79ac23b04c93cce39086ba9e631c7c7944f2f847607a2796c6970cfb1c4c33e4f2b807602a40734f298bba17ea793c3ab08893c9612d83208e431c8c390465d8cba01c2371c72f0dc51ade136827e8d4b0c8435b86a49e4709b413e4f2182e60c6a77ac26f05f20b3a773c0911de91cc639987311dcd191e13686469e3f10840474f1d885a137a78cc26d1e311a0610180710cae1a0278dc1a70a920782339c71b0ce503a601d80e88cc301c433080de9e3309f476982ce9e2f1ccc3524f158132140c0cf4f1384fa3c4677185fa8d271a4c13e464b8e5a192a33bc5310b7e19dc37a4f0f8ce23c3639686809e17064c1a84f098caa1cac324463d8d9e01c431e865e8cb319640384f0780e20e3c32c86cb8e361b2a782c0511e07106c04746618cc21c6c32c4ef58096050477a4f01848e00f414a81e89dff1c1433546698e5a19a277ec42509c51b1e39586c69df719a432bc72d0cad18e608386690c723be632b80709def0ccc18b4121809a048238bc31b047a0d4233ac0a901c5198e33187050ce919de39987168c7718ec33b41d58cee01c431d865c839b073400981d49deb00b40324ef380ee01e418d4711807a091c0d481e88c8319043884ef18bba3b7c3144e7f807e0d641ce46a3802a00a40e54123809a048a18ac5dd1cfd0c4e18a80890625191632286a28c8f0b3c35286470e3a17ea769ced30d493bbe0d981b50ba93b161758ec49ddb077c6b24eeb9dae3b7e76f87309dd301842014ee78bba18aa766cecd0d493b9613f8ee38e3e3b8639786929dbf191c38e85fc9dbb17cc2eb86310576184276dc1af00551ade32386b69db306ac01781ce9daf17a4315469d86460a2c35b86958e661a7231fc695064618fc35d4ed58e623b4e39986909da326ac25a898e8ccf036c14546438c86199a767c033039d3b36399871c9d97064c28746e98e661ba2764c7230d293b1e030819102993b160c7806102993b0e2e18e929d83090c1064ebf8b363af61e683fa8897189c2d887310e661c2a221c44300f6112a75dc5e905ee0a2275cc011004e0e0275bc1ad03560b8a75ac1ab04193a661b08e988c2b18bc30a4eb3818e00940e84eb180f6022c0cc455d807e0e622a9c5530aba1752757c081010e00aa0d7c1ad035e1752756c03f08460e62755c03f0c1a17c41d04ea98c16124a753c42d011d34e6057845c99e334fc678846b1a71068601380ce819302a4064419d80ea020c0ce419b834201dc0cd4ea5890e1852751c5d70c293a8627f841f0891098e04b82629d3f025c19f82649d3b1cac36d4e9b847e16b274cc05108460f5227ec4fd0c453a5e319862289bb01441ad8e9689b7137404584da9d2f0fa420d83d49d2b1714749c2eb0c453a460d8820c9d1f17ec2988e8d8e3e1bde39786f69d17174c2e5817102e60aca744c0630c36186421f819108063a1e01a81509d0b02bc05c814a9d0710e4220808e9d0317742b6859f1cff17ec314871d1cfb1ccc3984e7b8bc211f42fe4e798172047a73bc5cf0b9615a42b1824903d139d62f185fc9ce709642db4e7184de0bc41664e6f836209040f84e6d84b20862735c1df03f5) (q (ReplayFast.packedGroup 6 0x5323a6c74d05d61d7e025801f001e0134066814e8e9b1d243b1874d097a1f223a4c749018202fc3d747498e92030c3af476380a2013441884bd095e1d443a4876504de09fc25484a70d2211343b184c10dd217bc06d847708dd20c600f800f018e4274027804d0fbe1ebc137827f0d221a5441885ef01b60a2c67382cb19bd427e2f786668dcf1a6c373509d80fa007c075509b8aa2175284cc44907fd1e8606287a0a12f01fc0398260a12b09040d881eaa12708ec8455091806201a2847c1b703721752846c047044a1972845c1a903d542262a48390a10f01242088654a10b08cc0b38658a10700b413350818bca18a283fc09702da023a83ec33f04bd41ee04b907982de023a83bc42b073d41d611c8260a0e71074222507184723ad2398c7310e393a362998e8d0bf541be1ee83d9192941b62d9906b8c821c92834cc9d01ee320a833c5970b360f52147c0990122326a143c2870b760a3a828c3dd00b1411e24c83bea087013c121808ea077166c2c85039848e07a2050c0a1014a321281bc0370a7607427f4c0370055148e2918eeb8bea1752439c225034a083c101486f82e202c4075438988460e22133c09300d1097e133807904bd21a676486ba90c70c0c13882dc90af0be4775484f847a0c6a40fc81f06a120ae2d085b2903f3fa428747e98a2614c23dcc54d0deb1bc437a46778a2619da3b4c6310c45032e068801101950b4e81b876910de0b4c2eb87b9103e188a3dcc59b10550b4e022804705d21ee43f4826d05a61aac3469042907b091475a481f8c5e411a1c4c36107350dfe1bf80150711200e04a80688fa300c41f8879186b60e023b4c7690e3e41423b4d047105620f42cd84af10ae0f343b4836b103d1da63c8886910e6177402284af10ae213c23a85f90e3a39f435386f7008e14bc25e85110b7a1da42c782d30b3e1fa43e886288f23414438f86890d4e40ec43185990bb21e443118803206f1da425e883c900740dc81c47918c66200c832879085a30bcc16850658086011c82050638c66141a830c4c10c4d207e40f905f88763afa828d051107a11d4427505d8d523b2435b505b8a36163a3e8c2ef10e60ba408b82df0b8e09c431187d10c660bdc4015037808a011c81b505983260d2a82bc3cd0945415608b84a4a0a7147c015505190e6413e2ee85fca09b090c18b504b8bb23e8a824c51f0a3a00aa823d03b10c5411612b821ca07f17842fe8f339e660c8a0c5c1910316023a415d03f1055410e021804705d6200c3c8904184b2087281fc4bb107940f61778322a07712d441e503985d21fa281bc7b9206b09b41695033838a087a818c24305b23c82817c04908261952816c04b0122023a815c011039540a61ac83a50ab90c061658300a04f17640e850258a42163a811c229063e19741a782fea04305c4058811ca03f127473c501d847a098280dc53b070d3f662cc8fd88243047409080b909454066130808d0889405e01680cca02b05ac199819ea0270ccc0b6819ea02301dc130500f81360982806c12700b13e862948fa09ed3107c27043659ed2065a1b1c36506c6175277dc047045e3bea805c35f07010cf61a2833d0c45402620e839aa00f026c132500588161952801c03b02ee023a800c3390c453ffe2cd85949ffb146c29e4ff1862e0c641748ff09ff708fc1304f9980763e627fcc089032d3fde199823d04c53fd611886589d53140c7544ff38596057c0824ff184e20b8a7f7c32d1fdb08f41324feb860e023a7f4c23d02f63e4a753c17b1d4d3f9e2d68fe58a4216527f1c35307193f8607280270ab93f7e1af83849fbb10b47dd4fdb88520e82753c24b1d4d3f6628d85949faf10a42ae4fd5804a03327e9c26d05993f461f180589f9f0e142ce83fe9f9b10742ae4fcb84fa3b847e4c6b906413f1e2ac83a09f8b14ec305857e9f8712a427143318662188a7e0c3590ab93efe305848e9f7b11b406f4fbb849616b275bceb703953ee61ac83a09f6f006c0e54f738ce63dca7dac353071d3ece20e83a09f630fdc0344faf8ce61b7a7d6c6db08653eae0a280649f53166c31140cf804a033a7d3c53b03993e4635f832286bf0d7c1ae85d49f0b00bc1fc80689ee7058420586589d67058432a4eab84960c62752c6950d211cce05480e48e5f0eb41cf472d8c4614e40e6472b8c1615f215bc02d1eb90abe15785cd056d1c8e0248638834300540d0471380863e42323c5e30c8d18f6207863c8403011c100470980923e12383c2331ee51c162eb8eaa8e0700cc759470188120e3a37cc5d71d490416022810480b7010c02d4203808e080a083c045020d042e022810a80af010c02b43c180920f02084c04502110efe02483be878701241e1405980860162102c04704090f1602483c48de71c8c38046a18e461a8233dc7230cf51b4639186f88d131cbc34446558e561952360c72b0da11afe36086be8d5b1b04356469b8d821a6a347c6c10d1d19fe360867e8dcb1bcc37246ff8e261c0a37dc7130df51bc639986fe8d6b1ad438446ef8d6a1bc2370c6b50dc11bb637787068c6f1c14376400b8e5a18dc0054fa58596057c11782fe9f0f10747c34f2f807a3cba760c04f1d8118562eb86149d6b013c75a4ea181323a821eac05107a901b6025806c80d3012c034453f8bb214fa0f4c03d03d107c601e81f083db) (ReplayFast.packedGroup 6 0x1a4c38f484d9e7e17fa425c1c90a65195e0418075033e077206cc84b0cae182c06c808300ea0064006883b833e20de06681dc8caf195c07780f30106036403a819f003200340668d008caf020c06c8075033e00ec6a9803b0032003407c80cd19e5122e174911483bb00ec6df40d983ba00ec42580d90c16180401e82b504d2021c041848b09c215d42b986570032003406688350f66030c69746578cae1cf625a87aa8caf12d441b912d1075077606c81dd1096122c2b98d43096a35420eec84b01b2182c01e803b003200346b180ef019a344a06cc84b109a00f401d8d751b7a18140ee80d91ad107766ba884b109a36f43028019001a033401d81f701b235dc679833f01f2354a06cc019001a033401f81dd01b203bc69d41dd807a03bc68b40d980320034066801b01b243ec0e880ef03ea343a06cc40921ea036c06c80d50e7a1f3c0ee81db0716195a6ded0f31cb135d62f982bb2161212e426842f007e00ec4258d751dba36f41dd87c521e6204c06d8d8a9b7b35d476e884b007a00ec6f687c51b7a440470a8d649bdb15d46decd75109600f4006801b1bda07446de8e5d1ca237126dec1f503ee447c19f8dd69aeb020c03a819f10962134217803f1aea0eec88890f31b7935d60418075033e0214006801b1cba07d40fb911f03a215d488882651b61359e01e803b01ee03fc6a3484b90962134217803f1aea359c1dd86031bd935d676e86310c1a359c6ba8e1690972134217808300ea00fc006801b033e359c89a83bb109615d40e891331bdd44d63d9847b0f61212e217803f077615d442f883708e6212a899c1c700ea0214132803b03ee03dc6ac4fcb84d63f2a898cee10d7244be12d83249aab11ac6aa4dc39b8607e46fc512d838e44a2880c56f0aea4402895c25b0f8544a63f491279e2209f288fc03b200f35740798da09ccb07dc07e8d069bdf003400d81d11cba36246f7847b0f66071c42f4e5d807a00ec72acd6501e636a2728c33f1c9b07e46fd4e31807a00ec07b80fd19c9362601e803b1b11385e6b385751bde003400d81d1007a00ec23d87cd0f66217c06d81c71aa937be006801b03a200f401d87b11096071c6c4c0f71aa935d62b98e5121e9359e409847b102d350e41d81df0f8d21368798d43007a003400d884d1c2e07d47328def03a215d4726484d807603dc6c4884d007600f46b3808503ee401c6ba484d807a00ec07b8d671a8621347188631057639442f8860d0ae63932728c47b1aa31f340ef8860909b350c7188e51007e00f46a882bb0f96077c409884d0be215cc88f4d5190921fe472a808300ea00ec0c2819f1aa139566a187f91092020c03a819f030a03dc6de4e51807600f470b80f71acd38c66a190f31c61393601d803f010e01d42248e631b12397423588129c6300ec01f803d1caa39447268d7f1c1a11ac71885f10be643d642681df0f9538c672a803f1c9a00ec6bf846b010a184431887f9200e096c71850f3810e020c2704ded810e020c01d8ded01ee13846bf4ded810e020c2708e549a87021c04184e11a8536fe6df80f301f233aa6dfccfb01de352a06fc1e10cc6037a6c8c019001a03326a1cd43010601d487a860b0c0a36440cf82bb21e637b26c8d0f50c1636fc6c850f59a8643d26dbc0f31b6d44960418075033e0bac0cc4dbf81e636fa6c8c03b1b21350e041808709c2449401d8d910106021c270912501de006400680cd1a85449630583b31ca1448e4339121896a210a88fc5210ad144762d08626a2370bdc76b91198642445e35f873aa22b045c0a551139dc209fa888c817030a1fba70ac0db102537b6006801b1bda074487d803d0f8a20740ef8e14a21f021403a8264a21b0b9c1a6510b83ea345a884c1c3038e1e2a883c7fd096a1fd23cec7db01861e726f6c03d1c2a07d46f64db3807e00ec6bd80f31b65441601e8df703f23702881c1f703ea373a880c7c503be207287fc84921fb12d441750fb807e00f487cc5190ad143de01f81f71c5543d672890f3810e01d4224469d82ba057c34e50f182e203921cdceaf073543be215839aa1db157c84550eb8b5214842b150e986b60f5224ec49d0245439e77781e8a1cb0ba431150e38932042a870c1650cb9437e048813700c943761b485d4a1b701d4039835b006a00aa86cc49f1d31435e11681e0a1ab00d41c350d3832a10fc28650d181ca0ae2431c2e710c5342e68580bf018623da685c8a3018228623adcd0b0e8a030c3ad4d0b818202fc3d547b5838a070c3da4ce39a1634342358ce29f1f00ec7c750cf807a07ac010808ea19b0b9c3114fb387723ecc1de50cb8b7617ea864c16d2085431e38685b6a18b1884861c14d029600b4034483d8a363f6441e858ea1830f3420050ad8a3242b23c8c53f0a7a00dc3c850bf8c320f1c1ff50bd86e60dec01550bb838a42e612a8220a16f0bdc19150b5806201b27f2c051009e3f92859c6d10e1d42c6318860ea15f35b46fb82851c4d3f3e028804b0046003c7e783fca15b15c429e50ab838a14ca854c051009a129a853c43b0a1d428e028804f1fb2012c011800f0b36428a852c5ad0b2d428e20083ff08760e12850c27f213b1a6c39485fc9e2714c4788c6fb0d2d339e135827e8ec70bac025804d0ec5337e0e1883184d63c4a3e4c2f906291ebe7888f228ecb1c842fd47638326))) (q (q (ReplayFast.packedGroup 6 0x18a2928c2572459481e12b9206a49f095c10c514f8bd2453a926c26b0bc60a22925c4b524952ca625a84af16514266025805100e6020484c4017809a005c91e524b895e2ff2924c113019947c691c82dca31747c48c58485106a2eea8f8cb5723e22de2923c4ad1789491604c8ee8a48703941575241884a1382510ca21146a130c5154a21898e1314510523f807e01d40438447076d48f616f82e1009e48e291dc04d009e0b8291cc27704f200aa91bcf7b069948d612c83208c2715bc3095233831e0d32225c5a1089548c688c8628a1a30c0c13890d0a45f070c13e522da0da3ca2915c5a10b6148a62b48565085615728ddc59d2375489e2ec859d21c92efe5df84b1171146b68d6868aa44b39b434686bd0641488e0e191e6a43f07242ee921ea44309640e48fcaa43f3ca4349ce8f0e3e16f434951278b76449a90ec02d00c92f762628bdca36b02fc0bf91b4a437486c25884ad174d486e5fe84b7173d486626684c517d1485e90b8bfd0966244290bc4ad097224225f1c5dd0bc22f8a90ac5df0bc22fd2909c08b023d484605e8ce69e273c4c140520f978e12c45c8520d8bae09c42f985d4a41729f42568a7ea413262c256898ca40f070c10c5205a40a12b425988f4a40b2efc25c88f2a4070bdc7e5445588aa2eea900c44f17c1240e25e8902973b12bc25d8b9ca3ff12bc25d8a06a3fb030c8ea4903895e12d44814ba1895e12ec5d051fb8da21aea5f2c4cd17c947e625784b514592e6e25784bb096a2e6a5ffc4af096a2ffa8fbc09100c947d62f982bb056122d625a88b48de31bc438e503d82fa40f28f9c5130bbe3a3a829c5450a7e0df48294f119e220a028f8c47516c547be25085d49a7734ec73a51e385d2045c8f151ed90d20a028f5c5df0bf547a60e491e784d609f28bfc2e922fd43761b390dca3cb0b9c3b451e3894a171431148e985ce09c418182de91cb23a48f188e5096e23d28f1c4b9097e2e22474c4bb096a12f447451e191f612fc5c751df960e12fc46651b585ee46d28eec45b023612928edc1c70fd13e467c8873aa3b317742f28c169a7709ac69d51d78be215b28ead1ab0bf92f762638bdca3a7009c00a80cca3a312b458a51cf887a023a8e6c0c304fd472e177862aa393175c31786229eab3d542fe51c7858e315a8e2c5e905ee18a28e1c10f0299470621785b09da73b4c7e951bfa23a30d661a8736a37b3b5431451bb86ee42b28dcc5a11de146de0b880b1023d46d631f8ce6a36715bc28c8562a27715bc89d511d8bca44728d8c7e90b6646be0f9854c8ac717c42b151ad9d920a027a2cf45064946ae2b5871ea35313345f351a785de44028d2c01503a1468e2e08622a34305a41a647698bae1da28cfd0351da63c8a398c7310bf9467621d84870a0d466e2b98564a3330ddc2a15197806e100a61cc43d06f2100a514c5dd0bce28a261ac7211e5130b661a8c2d0c4a30e2840c5a1210146561be8402a32708e413251919a5633ec2778d2e8dcf1b9c140518f875646362b68578a31711fc2398b68a3133d0c31451878b421f228c2c5dd0bc6273242bc5e910ad406e01b901a9df7057c77d454b8bca152a180c22f0601405604b9014907b188441e50e382c2438a844c417211141ce04d9072a0ff08f483f4201845e08028b2c40f0e113c6e1188f1a836706cc8b250ef880e43ba777c1751ddd451e0ba9146a1e302c4878518385ee3b5a7d8c0951f611be631786f8a0b7166482d449d82ea12728a6c5552299407e0ba901e9d2309047485181822e129a8bfc117094a174c171517d808a011c81a517b885a45e6122808ea2ef10a481451758392087a8b9c1930a1945c60d481e8a2df09c4158516d838e14c23d4c7a904ae1dc23d4c5990b3645b43b887b722de1ea28b6c043008e45b28b7c68b0da242ac1b687aca2db16643b887b7038a086a8b5c1c50fd145a611d81eea2cf009400881d09f5702447d55165852607b28b1c1a903d945861ea8fd8a2bf146c2cc853ea0cf419c2c8515d8b6e41ac2ff515b8ba60ad28acc09500d5435e0d390d691cf12bc25e84bb11cd455e2f585e10bce30728aac5f50a32158a8a9d0b30b65127605c849ca2a306ac0e74edf8bba3b7a877c35507b20efa6e9c55921dd370e6e181f71ba53bbe212849f09bd228e2cd85270796163a156c2ad10f2071c44542ad8386071445142a580a200ec15682a51dde17541b4802aa29f168431487370d421bcc14485bd0a991ee628987e90b421ee28a6c5c90b86173c777823b03d5452e0188064906b11dc23d847d179911e68a5883508f220ba8a5c47f08ea212276fcedf0c4d452680082c6a28f127c08f514588ba17528a1c5cb0ba60ae28a0c2850f950fa61f48444a27f05143114dd383ea374a096c12d00b144f602381a700153ede0068fb6a277146429e5139991644de0fb8c8ea26744cc01e913583ee07e46815133807a344668881f51a0d40061a090008a9716842a5511f85d2047a772cee50bf5445670581f71c5d44462368848a20b3c4429951018e623ca287dc019001a031a858c11704e20b7a84ed09d0d6d3cfe0e387b29ca3146429f4e178afe15f428c85429c2b021403a82608ad73b8414045678ad617242b34def810601d40cf4deda20644126dec5dd0c4d35de1e6858e9ad30d5c1df486b8f261eec0e4886a9a77) (ReplayFast.packedGroup 6 0x217c2ee8f290e3a39f434a8521109215b42fa87cd1ade48b42d185a50e7e021403a803b0c56134c1308df903b207d47478ef90b7a145414580dd001535be12b87888ffb021403a87fd04ca096c6b88867007a00fc2b388170ae62194794871d1cfa35bc29087cd0bea15b26b8c7fd00ea021413288611b5e35e443285df0bf61c943208d709af3096c01f803b01b2219c2d08e39222235e26d7c8610ffa096c03a808504ca00f46ff85a110cd35c612d803f007638dc6b88def01e636ba71bc5490b6535be14187fd010a020c01f803b1092219c18c82f7230638dc2368d6ea6c711e441f847310c948162b093228f7317943dc430182be0c028b9c63322e5240e4819204a183166c8605073875641ca34ec1550d39408e0ac90229ccb07d473253619d724c3a9afc0c50d6d4d7604c8f1ea6b708fc83d5297a52e4cca9accd2d01de35f29abc5911d2215b29aace2f1bc607cc7055353a67a09829a8c2f324614d160258051080135a620884991ad13fc614c85d48177172c2e680ba802f0ba4026804f00fa01fc7f8801696174d1458584bb16254d3e17989cea4af0bac0c981509693495c25a84bb169115a62fa8568a69b05a4091534b82a205340558f38a69309d409152ef8056044c91e5157a2ae4bba8dec2f3237a3c8a5c4c48517114d1e57c847515f547fe8ff8a150962280a9a2c4af09622c1a9a0c26d268148060e19200a66f013402782e29c430bcc9004dcb8c3605425d4c2f32469217642e8ba899a7014499b4ccd82f60b7a662ccc51c42334c1098dd6998b331410782151999331666282111b954d0e17b82f3126d4d0617982ce92cb257c25a8964a5eb045497a533f89c2129a99ec239047e164299dc23904194c9e28d853f264e4ce601b853ca51b17440d6928ca0570094815533786b600aa90cd21919fe03cc677521981de03e46a7436786ce0f525f0d21917c2131c5fe463f8c7e09f299ac24703d538ee71d81f71c310436086814b02d602ea999c2f30645480691a88691e450f261e483fa88a311449008bc4a66304442525315a62a34d2997c5cb24514c862fa93250ba94c2e9859320a6230bcc5255103a622440c6e0532d838607ea938c1c31e452ffe9388bfea6570ad4994c0b50ba94c9e28d85951eb214fa992c27326494bde01e808525ed3b3676685fea62307e4988532584ea00aa6fccdf908da3582991c24903d54c8655882f914c14b8e70581f51bc5217625a84b717211f96433885d0986214a3edc7db0fca11cc3f04843908611cc42952dfa5c64b7a98fcfeb1c654c762608c34a62f2e1498b8b5ea6372b6c7918a1ea633174c158531788fe2dea984d1c5261218a298ac0ef1b094c4e17982cca51712049455311a20637da987c03501994c3655582f914b14c2e17b930985e62952983c11109514c1617982cd1e8618b2981c6a10e6d4bee2f992fa815b02b405785d4a6030af430752c58bba4b1297fc07b0116067a97ec56f0be215a297dc27505614be63f284c70fc13b5676a91c4a237096c88d52f78076020c18b82aea5eb116c25252f393ce13344f2456b8ad61c32978c2c7248548562fd8f2924294bbe2ef8bf4a5db0bc47e54a7994f212ec5424feb83ee383a182c3051fd54bae9758b5ea41f4bb457c4ba19742483a96fd2df16354b8e24192e2a5db11dc57d52eb88ee2daa974c2591ce60c94217817d0a1d4b9e0e48f12a5cb10a41dd52e388fa2c42970cb5d08ee2da296fc47716494b7625789a8a5b7120c23e8988a5b325c423a8972a5af264c23b899ca20b441413e52d5822e12a2969c07900ee0c62968c9b903922912967c1c513094b362578a34a59717d42b252c985ee0c82963c1c51cd937a63058de8a58b179c2f48a8ca5871b4c36e52c18be218bc24392bf8ae618325cfc62f090e429a22ac455095e12c45c74455978a12ec5cf445188a2115295ec43f086e023a893d1270a611cc62ee8730a577130425352b984b239cc27a8324a56f1a2435c52b5981a12d45e952b38ca610ca958c6c10c912a462578a909cd707f410c467f8dfa19fc73552af895e2fe231bc0710c6e13525ffcbff179d268625789a0a55b018c0a851cd84d64732955c1c925494aa6081814aa54f12d450f52a5838e24d2951c4ad096a262a950d1831dab3b548f351ad839246b410f529f8392212c10f868f0df94a7625a84ad17813e267c485b6a53709647399299a50e0c8294bc86904fd4a560ef854ca39f10d48e75293838e09ac894529186c60e82947c14b202e0532946c53d006e072a945c47b16a54a2623b8b62a50f190435e528584b64572941c0b501cd4a0612d895aa4ff1684928527d84ae16ca93dc25722b949e693c84b5095a285293cca17095e28b27eac0131fa949de92d92758062053a939d0bd0a7949c625684b5178d49be14a82dca4834904254526d8bca2d9a935c6890386087a934c25b0b65499e12c85b2a4cb0094014845c97532f3c25d8ba8a4c706a42b4525f896a497a930c07b09c1497e25b8a029413285c25d8a08974f497c5d34c35986a36f292fc4b5096e2e3a5d3cbcd09762e9a92ec24903d12efe30c8544972711d45c94b9b97362efa92dc14b029e02440345259802600a41c04bbf977e12dc2568b869dd7176428c8eeaa4af2d0c25b8b56a4ab0dd42a151958b3a018c8ca52538bd2)) (q (ReplayFast.packedGroup 6 0x1b1e0c9850a8d871b1c361438787e20e1a890c64b00b1446647d80c3114d444e0618a44a22314842c851078416073a87fc1c71dc539262f692949b03383c6c082851c913cb6796932ca1fb0ac415a81772656039287dc1c90d2543ce123829521cd42ce0e38692a14310b49ad508f879a46026fec42d084a4092666c1751999371e6e381f703ea376a6e3cdc703f237f271cc409081a38e20c3c4ef030d41ae310814ca0ab00a4010801b00260ba48f84fbd805e200a7cbc953038e247a71fc5791c7d3d5617c826f05993cfe8f782e29e07178c2fd45458b3a151277bc04f048a4d72776cbf308ee2f5a72dc5cb2631391e0ac865e9c6f10741cf4e139ce20bc43524dff9bca38cc0f98e0e8fbf445c85b47a18f421f7a520c1c3038a290239fc73f0b6d37e66fc89c9038625126fcc1c7038a24726bec0ff01e635f26b9c0ff01e635ca06ec0ff01b937be175814c9bd7423c1064dd9884a127c874412182e60b640904db7883611121ccc3a307310b3e13782ce9b5f3dfc43182c29b5705e407440ed81da32426c5ce05050a390a6c3c62f0a1d35e628c856f0a7d35c60d8824103d135be211836107413546840825b22310b062cc82c09a9f10642d34cfd879a12a267cc24903dd33c606191128d271a4c2dc91268d271a4c2fd41d3806e3e5c0e9487183ca072a430c981096a25f242fc1fd0b25214e21283d4908f264c24089ae90871214241898c90774b6c96b48178b361da23fec5b1216614ba3f2c5f50a421592038c4d100e11f8618583468dff1bfc39c47db87a6128a3e6c03719a51f2e31784870c191efe17482df0b8e1e5e2cd90e48f1305a402680991e051db60b4811c8c0705b477b44ed83660e849488029053a07b223dc40f06ae0e320dcc20d0372163a23cc0b1228d0cae19b832b0c4511ce0b28fbc87df03e40798ce88583146c2c8419d90be1ae206ec0f31ab903660669218803b007406c85f70919036606e90fd01ba036442387ba81b30fbc06e886101b1061614182c2803b007406e803b1b2206140ce82c108f64d62160c8510c2218c432b419d807612149ac41859b22021c04184e101ba00fc01d9123030a43fc2638d8b01de33c20c2c47901ba448c0c2819d098e11cc06c883e833b061406e8481105d06168918d91007606143d88851105e030c6779219010601d401e819f01860cbc15d8d35228234520c2c0dd098e036440b4183822e174c16f401d830a03643f285cb21e60674252810320aa03742f98789030613b400e85f70582210c3ed8ef50d4e1ae4999419d830a0214041801d0be60c6406c818301ba13b40ce90fb10861d6c23d87cb19f906160c1847903064d8c4284183830a03640c187fc830b00740c182c101ba0214041818510a217cc18c878910a60bdc3b68e470c06396a3b6c01d010601d400c800d0c0a20ea0c2c18503061f3406e4185803a060c16085f301ba131c3ea808300ea00ec0cf818501b6352c3028d4e8583037440280d91012131c3fc4183803a441c16087e505821efc2e584c1094a040c43880dd0306037426085db0bfa1c7c3538ee10fc2131c3cb876c8fc3172c67c873d0fc133e62e5885305e61f863b090550fc121c62ed87ed8bfa1ca435f912e8f7f0b0406e87bf0f611e5e2e590550fda49c43cb47cb8ff20bdc3e542c1803a01d4041819f0bee021c01d84e110e20b0443acdb71afd21c64388083003a17dc01e80190e620bbc9784871803a01d4041819f01ba176c043803d101213840c28dab10cf07dc7aa4865822e060617482de803b007423c818090bf1a9c39e4181810e020c2708181003a17dc01d8019001a03342468d8b01de34fa424c0c519cd1cf613682ce83031cf406e801d0bb6217c429818125f209b424288492141060642f87e509821cf400e85db0b9641543b080dd010601d401e8019001a031c0cc8485017e06048ea81f519f12186263912090bf037426391229093030c417473d8e7a037200ec0dd003a1eec3d8884781b21efe26387be902f12d441f401d803a1ff641f84b501b90fbe06e87cd010e020c270885126c620fc00c800d019a12340618d3e803b172c06e801d0032003406c90f3102e180430287e50ffa03340ee912509461da442383ef0b320e1a423c03f076e0fac91f47fd8ffa03723f2c0dd0fca131c2628846902f17cc3c485f1007a00640068817105e43d406684810186345240bc03d0076131c40b88431dda21c240bc03f007a131c236846910e2077c70947fd9026131c41147cd90ea131c42847b381060064866862305d604723c4c7cb098e1f5239fd06b0bf5159e8e293031d75145601e803b0ba2172415a428b8b42361a0ecc03b19e50376145886501ba167c0ec88668517205c3d9828b007e00ec006801b01b214542b9885f03a2071c6af91111bd5145628c803f007a4bf2145c0dd010e02142d640dd8ffa037443280d910ce205c14588610b4200fc01d851510be15d46c991111cc114564338817051621842f285a109a6420417785151aa23cfc3dc4515807a00ec15d82ae89a7144c39a87370e721bdc379864123610a2e01f803d0ae6159a06ec0dd10c2219c2d081d9a4a21e2206ec817010e02140418075007e00f4006801b0ace15c442f886709c235bc91680dd0c4a09840e78789038a376206ec867102e00f401f85670ae2) (ReplayFast.packedGroup 6 0x321c196858926560aac0768c82a6f708d46518427193210ac64b8357085a327c1168c8d0466324c037809f05920b64642849921c619b436c83c49f0708d465180a108423e0a89ec029074235bc1ce84050852326464f8ca1075a0e9c64e8c9520de13ac1aa937b0865424e1d58fcca0fb323c1248ca10ab6422c6e94fc58ab6422a2a8cc9302c6320c0af9390854f028407242a58a920e3a01cc051084a15446518fc5190e325c64a842f0142307c1db82a70a8e1524645909304763df48a68039212a45a40f5802500524e8c9d882a519050a9e1a98409071e03cc3678c9119060a9c6d590f119160a5c6428235192601147234fc5885e028404b83b509f64e1c0cf4551992e3254217823f076e15449c48c868aa3307c7e280f3190600ec7b28dab0022009c05a855126413f161a984090b163f746468c93008e05641178ef901e6320c9d48f651916027c89e4f498ab235ba78fc23f1e3d1cbe07f8c871e92322c39791369e930d4c20b8547071e1b2c2388f49191e07e464490691e020a6c6498d711a964e646464f4981fe3d24643472fa0fa3242395c0e904ea02d49cb8eeb22ce3222383c23b04c102860508ca087531b8421940a18142325c1d48ca30ab2324439783ad0e5514261d68ca081434eac64d80a11916054c045808908121c1c641817702e205e46498c85193e08cc02286590d964e4c2848467193a0ea4651939b071e0d4c65083b1192914260508c8b0e0e320c0bb8c930466054c0b88c85008a4eac64d84090cb21b2c2848fc50a924ee46514fc5871e07d41a98c89192232847e28c94a773022c044939aa72702846458707190605dc649823302a605c464280452756326c20486590d96022c04493928a134eac64d8707190605ac6438179193e13bc64e850908ce2d8a9c9c3912112151c9c94707a7424eac64d84090142322c0b4816f02da321464f8c9308da1c1a9dbc1f719154eae0508c8b011207dc8078c8ea70703cc6415205a136324a74fc55f03d502860508c8301120ea46518c911d3e0a6c8b840a181124e0c14183a901e6328c6438e9f02d205bc0d4908b0142327c9028547192e11cc23684150cca1b3c1c85383811207a40d483a91d3e328a7b7c41719453a7e64481f9276e323a1d4c3a90e5f327483480ff02d6321a1d4c3a91d3e321a1d4c08901e6320c64883a91ede322a1d4c08b075232840798c831922182c9d58c9702a605dc649823702e2321402286590d961cbc24783b127060e3a9d5c3ad091d1cbe2a385490e5e325a74fcca11d3e32421d4c4190752327c0bc90689edf0a6c9d543a9882e10342098c97193632641d48eac9d3f022c03b80891d3e323c2d78c9b07663dba9dbc0771ff54ed614181e8a767326c04d81f9191d4ec624d9066a75f4e8c64753ad82ee03aa153c409047643c464280452752151c2ad838f19461b2c9d582a7192608dc0af8658a75707a401280e6a75308ec84981ef272e32227ccc0971f3142362038355078103d62a3800719360904646823b191e09246518223211a1bb42d380df811a02243128c9f09c213fc27b8c8701ea3272003c23b191e09249c2400382c60a1400086590cc219cc00381e08003000400180dea74f320c1538c92a74b156c650532981664ca29d1c097274303cc643539f993235bc64b539d81e64e2a7e1c17b0b163f0a9cdc5470b594e66023822f0cb13e0e113822d191e3e0c646539783ea324414d8c8a9fd30d7c7f45395816203929c9c5ad19454e468788c849b6b05940b08db519054e3e2d78c8ea71b0cb4648538b81d6320a9c4c263270f0cfc64853858b5e328a9c1c35319294e062d78c9aa6870a6c648509b852a32426e9c1f9191136d64378c849a97054c0744ce1a0ba1cf22abc55721352bc61d38dd2955f48d4434922e94bf2a8459e82f115e125664ac8a5f05f22aba4acc2f705e6294a49cc9591272252417c896c92b34d0c4a382f112b132a66da80f71a95329607b80fd01fe3382423c8470426083c6544847994a08446ac48439086211a9bfd37f110a030c43c537f817e03044934c79891a31e29bec01300cd471e2eb91c6870f00c42ec8386a6f71b7436983c0870f0d6c1c353799bca07d4707537791f2030c45253758186030445453738a42475a690c4df267e023a68bcd2103ee345a9b8c0b702394c4617b9310a6df2a1c56d82f116394db64b884bd110149b62f3926c8f231e441bf4f5d806a3d729b5c4bd097e2e321d1c3a30a794da6028804f009a0b949b3c5d309511f7e3ef9182a67f020403e8051009a4cfa9b2c2130422341a9b1c2e7266d3f9e7f38592a52f09b494b4cf782fe02fc67b50998b3a42641bb9344a6bb09c499b50a5810201fc028804f21494d6e027804d05ce0b82829c59d20a546ae0e391ab1e5109ee014802704f54cce2ce853c91874ccc46184b5117d4cce25c84bd15a54c6658a84b91199244647d84b512214c0e25c84b511ed4bf697e84b3095e22fa97ec8c1097a2b4291ec02b023648f297cc04f00a23f6296bd095229a16420cec2f3033a4cca94ac5d903994a4612585909f77109c7dd523f878e163a8f7c425085a163a418c5e3106128de51b81c5125926ae0e381c3135546c62de827ca24f070c2ec9126a28317642eb857ea24f071c4c75125838a249a891c11711d136de1f680951b6d)))) (q (q (q (ReplayFast.packedGroup 6 0x322c18b8c9701da320c03780bb1946152400181048177002405b8c8b01da320c037809f049609146498c8d02c60a147c54009862e325c0768c8308d6327405b8c8b0002327c00c801f0012055c0b18c87192613ec05d81f7191e41ec19992fe817702343594009816e322c6488009192607dc6478039865a097a004c317192e03b464180b7191601bc1428039194602ec77c8009071602dc645809f03b6002a004c06f0cb219cc36580b719160c5c0048c96807303d405b8c8b062e325c03785490072000464f8007190a006400f80a100923264212849f1f2a023a07ac0f5191e042e05b93b681eb02dc6458317192e01bc11f8239194632342a4804703aa435a05bc001193e02dc1208c8d008e01bc0768c83048e324c0b1865f0db203d404680a109c503d60038c85062e325c24a849f22ca326205bc007190a02e401380110032007c0128c1f03d207ac9908555194100060128001191603d412393b50002322c07a824701da320c0b28317192e11b40038c85017202dc037809f004a307c23986650d9e19840238049000a323464c83930a8e07c42c682a90ba903d66498317192e027c0768c8301ea0594236806f0cc202ec651862510a903d60008c8b050603b46418165004a07b407a81e8800303b46418001050a05746494001862e325c0858ca30a9203b4641816508da01bc04f80010cc105760fb8c8f062e325c0858ca30a9205740508283078a32420aec317192e03b4641809f047208f46468c93050a0a7c23941558006324c648832d04c5042e0fb8c8f01da320c0b28317192e11b40038c8500de027c050823f0176198406f8283050a321c6498333012e0c44089819681bf03b49c140bb808e0124646858b1931001e00380bb194603b46418019003e028411f82970176328c0768c8302ba011418b8c9700de1014213842d0cbe326464f86cf06ae11b41c64007991e001c9db40bb800e322c0768c830176037c14281058786324a05dc007191644dc0768c83000e322c06f8c91050a324c05d80a10789037e18b8c97082e03b4641815d00de011432f86cf0cba18ec0038c8b0a92002205dc317192e105c0038c8b0a9203b4641815d008a01bc14180398cba197c31d86cf00130784004838e800f001c01c802501760904123823b191a324c647815501bd02ee00382aa80730c5c64b8019003e028420b84150812328c64f8c9b04923e4c83e4007804a001c123909b03d1001e2a38c93194215542ad810b062e325c651841701da040c05d8c8302ba0114037809f0032007c01280a10cba197c330834f0d9e11b42358c9f193a001c0828c8f1f263cbc64d82750566182c7b8848f19320ec401c410581da320c6498ca10ab6328c2aa810b062e325c20b815d00de011432e834f000e009406f8c8d020a0b241064105862e325c0768c83008a057404f806f0cc211ac64e846d193e19741a78ef90cd2408c17f8105190e0c740928f9c81bf0c5c64b80ed190601140ae809f00de19842358c9d08da327c32e834f1df219a47f982cb1f4a0494811831d1f3a321a003c241000e323464d80df0601042e18b8c971946105c0768c8302ba0114037809f004e009414181e91ae23be40468c8d0cd20b2c085849520cd0c5e0768c83072e0c5c6458c91050a324c14180a1078607dc64783c5865a0c621e1c23d226d0c5e18b855f19410c5e0768027062e0e721cbc0ed190601bc04f8027078610142148423193e32640b280490cc211a464e83970a120e721cbc3c30852327c0768c83080a059404f806f08463264024866108d232741cb8c911f7e32821e1c0270aba03b418bc50920d10a7e33190d6852f4e8c0474155850607b2076c0ed02aa328c0d1c249191608fc89b415582aa02c46428045016a02cc0378c1f03460a5c650829f0aa6325a14fc4171df10a5e0d180b1190a0554022806f078a3be20d1c0b1190a03b40d18c8f047a324c11c8c8d059608ec64581a700de3c3410241a383ee322c648829b062d0556076808d0162321400c801f02aa057c6438c9320fe091c89c40ed803e0064050829f011e068c64980ed191607dc6478c91052e0cb4969429f80f6068c64980ed191607dc647938d04c9068e0588c85008a01bc0af81a3053e1014215842d084e197c64b8c9f19321b6424c8708853f068c05a80b3183e0a7c2ab8ca0874f1254271429f8b5a068e65183c301623214022806f02be03b464583c50cbe1b6432e86ed004e068c64f829f0a92325c6508d6f073a424c64c83a7193612648778c94853f18940378d4e83470f140138fdb192e32446d580ed191615240588c85008a01bc0af865d0c7602d40598011183e0a0c14f90d703c2175464681a303ee3224647851b220e41c21e2c41708264e7a1e1c0a10e5503b69a180ec862f028407442ab804a07aa076c02503d101be0378223004a07a403780ed194608dc90240ed80de088c01293a503d501be645822d191a08cc64982ab05b203b411a8ca3014201bc64f8fc308b6138a037cc8b045a323411a8ca30b1632641198c9305560b6464282c9044e323c00f80ed003241fc6438f83193601bc04f849921c619b436c83c507860d5c8378c97205203fc64e42ab991608cc649822d191a009476040ed991608b46468227191e08cc64982351946088c0508c1f26f60c6c301831704ea) (ReplayFast.packedGroup 6 0x7e40fa8da48aa336740fb8d9a8a1316848a9916a88e7387c0fa8df2882728bc495916b1461103e94c85b287eb190493443eba23e0b721f4c4bd11b50e6e41a839b090612145da43c580a2109483c40df81be3354663820f199d0d2630c862106910e6e41a839b17d10f0e21d8402873720d42408bba872f2f7c2638bfa872705d4091438b84e24d221c4d35901ee03f46754317a6461642188c63305d64162154c5f3054f43c4159429f8a261ff214ecd7d19510a5e2cf82c08527166410590bd1ff9041e7aa8ef5040619ac083428f85ee48d2118ca75097629fa102c3cd1ffd07a603280951d7d076e48884bd09722f320eac075248a02643e683fe8347492c9238bcc82bb18641fd840102b3025403241578816059c32a415585d60d32085c3dd0932041c77f864f00b1037e06f8e230426376a06fc2150422373205dc5ad084e1652050c0390001002602582e9001100e604990748013018c9774007878e000e2cd9024800300040018c8b044e08cc6478c9300723242001c0010176324c1148003191d00060008009192e001c03d80a11916037c2068407194632641b08fc71941037e0038c9b013644da050c007014232249d98009192e102c2068c9f194615840d140098812105c20a8c9b1946002464f40a18352001c03c81eb194243b42ad8f6f192d000600080a1191602ee84d80bb1906001c3888c8903f24eba000c0bb1906001c00093ae8007001c05d93a31905000600081f903ee000c64481a91915000e003807903ee07a464540019926028464580bb1906001c9d78001008e323405d8c83000e000c65081592129000605d8c8302c6001c03c86590d96042c06f8001191e32540fc8ca1191243b48458c970a8e07c2085c0bb1906000c0034001800e01d40398001183e037c6478c9105260a746e981a91fd1037e0ae8006814302ec641800701e6321c04b9136800f037c9db80df000e09246519381000e092465180df014207e46448ca119220eac1d983af192e327464a872f0215028665080a11f0e325a050c0a101be05548b18dd282ab028406f8155190e07e46448c911d52042a082c503092502860038249194609046468047048e324c111808d020a32640ab8c9506a60282082cca3191a011c1ab80a18a8e105c00080a1071e1b2c072865902c6320a003c03d01be02840828c9b1e0a326402481d5192e103c1ab81f9000e32246488ca321163c048b8829b0456151c6498c8302c63c1a0eac105193600f4050841d011e008c650855f07564022082cca101be04140acc55b2709041606f824d01424e3c0f581db219d037e6478ca101be041464d8159191608ec2af81d482b3041464d8c8f01be00fc0508159040a10342038ca3193208fc028808e840b08c40ac828f191a08b40238c91191e037c01f829f0142196433990d705060814651823f1f1a023c3a6832d26b50816647829f051e32341168231008e196433990d70cba1a1432f86b5034e098411e85a7040a0be464942319922323c7f7855082b33de46474105991e028465080df083a0564645810504bd056611d855f219d041665080df083a001c65180a1007e3dfc646823120e60f5c14f81a704c208f41538c9307d60fd464c8c9508260d541e086d50dae19cc34286ed21ae081417c85a681bf0a7c6508c971ef204140038ca304be037c222815907ae105c15383eb19320f047c0838e82b30d5c1a98c9902ae325206fc3b301bd055e1d783e8820b3de464b829f0142326c0ac8c99020a32340278f7f1efa322c18b803b1906055c31e82330551055e0ab8163052d041664b829f1936056464c8f710d9a18ec1c48105191608b486b83110c7a0a0c6a58c82820b07f40ac8f79194202848a681050b2d0e260ac8c99192e326c1c48f3519150e2614f822d0c7a3fb42a84159992e326c2048f79000202840288f7d1916056418b8c8d04ca3e3411e8ca3192615449cc86731e360a0c142938a862f02848878f7e82b33de405080511efa322c64b829f02b2328c11f808f0076320c188858b19190c462048c91065a324c2a8828527320aae33990d682b3102400080a119220cfc1968c871926056483a8c8d273219cc78d828327390aa69c68c92854f307c8008c90852f0a5c649429f84be1c1c645854719423fec1308ca30472152464b829f0af60e247ec429f99420eb406fcc9d01fe037a14bc333190d0a3e83a8c8e83e310247da41db9946109c64c842d193e012420281a903623224646822503b61974342887283b736d40b28167274d0756650913d1d3d068e050842903aa08ec0d190ce83ab10a464783a100524c8c9c241a3a2d2057604b8c8702ab324414d938282174edc8b1829b20d103b628d8542800f03b400341058492156c86740f586b22bc2076c23f201d037e9c38c868177000415340b782b6421a037c09b1e3d002603780091c2a323a037c06f0142001c11f8f9280df0004010800f0046014464c8ca1081e325c2ac83ab0735002601e93b6800f323c0fb907d19150006050801f0032009c18b8c97000e32140008405082e105420784091946327c64c8c9b093e0f5477781a32579000e14793a08003000c65180b71916000464f8019003e037c64390a1226d000e0768c832742000c0858c8f001203b464180b7191601bc18b8c970a920552001c009016e)) (q (ReplayFast.packedGroup 6 0x2004145808500ea00f401d826523d6440c38f871d037a3b8473e87a30f860abc177908110111e8e8f387a28fff1ffc145808500ea00f4132931e8fff021403a800d003615c413281d1051637b23fcc03d00763602145c28b10111fd630185cf20ad0a2e00e828b058e1fbc0438085007e00ec9608487100216b42f285a10ff2397c6c7846d0ffe399a145c7ef010e021401f803b0ff21fd440292c119ea20042d6846708d20a2a3fac7f908ea1fd267ac7f90fde021c04292c1100216b42d085e7007e00ec3ff8e6108d6364a3ffc57509a61ffa65bc20b05c52efe01a927485b7175416d8dea946f373c3058dd6945b3ab482d4a2386ee4cca2a0c575177e15d430685c90a81147e752828c8353147c0d4853e94430f7402d49ab935628da36fca21144628b2361c3850702167472846af89762d3a334c3e306a607c4361836e816f127c05b44258086012465b438b893610941b340b7871602dc0914417882e0e42329c5e11b9918e620383dd0866194c02d442b86a6105c783430182be0c0416586af0cd20422213c5d507d7116c22c802a85cb012481142a58aea3bba0b7c50f02de141a119c51b044f277c64542039fb60ed20d3c1a7045a080a0a9c0f71b5102de1f582e4813f013c8bd401f816e34bc695809f003d02860228eb2813f027c1d68d30813f07dc68e840b1a5a13ac21986db013e025c01f8d311f8634cc11a902f07121954694816b008e108c7bf8d1a813f054c0b2816119d64e5467a401f9a56349c113801f03ee347200fc40b012e007c21984e5013e0a9436580a1210a404c69140a1808e010c0508d1a813f139404b846d0992130c6758f6102d6405404f80b10332348c67a81250466011431c401f8dbe1b7436d86cb0da60a942368ceb1ec2007c0588cf5008a058432a8223046a3e6469984271ad234a2152cfe31a4a0ec46984227881634b423384eb08661b7c0fb86cb1a3a422423d8d331a520e2411f8051084e3e6205bcd2f1a56102c8c884330dba1b4c32580b7045a08d468d8d33044e349c2c58d2906ae0f02113c2351a6608cc69182271a3a08b468d842b054a33d416c907103ea3422152c22d1a36013c1198d23044e34741118cfb054a400c049900d00010a9667d80f319d502de69591911a5e102c67d84330db61b7c365815b016e195469480051f5a34cc1528d271a620eb407f8d2c9f5b011c2c58d1a816f101c05b8fac9f873f147e18d1c9f8b15642158e9a9f873f0c0fb8d129f8709240fc8d311f8a34227dfc07701161122511ca3d099a288a5f2cbe5181d3ee626284c316d53ed617382dc9f4b3d9415c4f9d838a4a927c8c4bf0976235a477d1e1097a12ec4774f8d945611d450f4f8ba6ca00027c3d3251fe10f261b883c89f07011c11286589f033e448404f798b9a17442b24f7187fe452c1fd4f6f895e242279ac37703d13c7e0e387cc8c5713042f3862a9e370f340014f138aba15b2788d15f06ee15f2780c5e31dc93bbe1bb8d769dbf4c445614edb8ae23942754c37701d93a7e21383d499db03dc6764e4ba6ea23f405f8a1e93bf16ac81243a387560e8a463c9df118e031456d4e45a232030405f8a1c9c470bc41674bcf91fa12e45e748a1896a22826a9c8d305e6230a680cd0101de354a70ace451c4e16bc72548d3a63212f425a88d284eb174413a92729713120c5c44a5f85e63542117c233045e37d24acc95914bd374e05993ac9b9b178c2ee8a8e9b6b2f846054da585d648ca00bc5cf002d36761ec908c8d8f18cc3634d9b88123f8a011c16b1e29003e011800e991317dc6444d7d8c5e4672033c14100cd199609a86649aef16647fe4d6ba31e15fa6abc2e925dd353e13a932a802f1164997400f801e005a644c5dd22ad30e664492e096db18cc869405f80be30e25b0cb6116ea131c5b64d4b8b1e1654215917899ab00cc76d4ccf80620d6c1f88382866b05cc821432986520cd43114cc78b96456a654c24703dd329e09f83fe99330bc464c42898d420a22651c5f1236643e4728824922e132861de8fb907751a0e0b78682993f425416e4c9da2d647ec7a541bb83ca06ea64dc2bb0621134e2d084d322393266137909e992f179c1798f47222e18aa64ac5110a5d207e31982eb103e0c42649d06d0bf5324605e92a8991f17742fd87290d7e4b22646c56f1ae9142612b85088dff120c5de454b8a26447437f854a991716542c782450b590a7e2d0829e991311f42418b5296af4a2c9448b568d03011c3404847806a0e12388c711108e329a643c097033d09ee13d8362990b3c443f44c83838e3c4a60fcda701e6358a5f4c4b9110903b62cc80ec979b0724578c6f71dc246c42984a75840a173c67e491189c6045c18d483588060f523fec0bf018623323e6c26d220907a62ce80ed218200bc0f4472f8ab633e2395cd1f03ee3452388c053108e355c10a8d6a8abb0d8c2ae40cf8026033a384c0791ff11c1e012802924b2414c1c246ed93e20db44f946d9a6ee030405f8a1a80d7024403546d78c664332366ce990d9a0ed2367c2f105f22c12366c41b07a91ad620890468ce70534016814a8cdb00cc017814e8cd702ac08f4665815605a408f4067812200b403346638ada167c76f4661a6162a92327cbe1182918ee26c93308c07166c6bb45a78052083412288a28aab14a410245518aa2) (ReplayFast.packedGroup 6 0x12ec46a43ef8b1a0b8a036c06d216a00bc076418385d2060c96a438d871a0b6467e438d8b360f3410285930a423f72090d057211e173c090438996d611d45af42d5885a1382145c00d0b32439497c851b1f520a2c0f442978e1a499a090c3cd040a0484253428b840a0df410582d5084d0a1600683eb0fb600aa12ed18123c6161c8bf42018baa07760068fa083b327d423a89f283a33d2c9439266830b07f414b411d879a166c82b84a71d2a116c08e405785d2252a01ed34d02a100ee0b48135032d007e10981a500ae1944100401d812e464a00dc1e52595006699480e4801b00f40ec81d1003e006c15d801d00320034066803b1c62061423b825d0ae6203a0c2c01d0036204c96090f48077003400f8019019a076400e8fb7007648640c281930eb644ca01ec1d9003e006c0e882bb003a18c400c800d0c1a17c4066825d007a1ec487a80c3051500f60ec8fb7007a00640068477019a06146e341d983a2007c00d82bb0032003437c860b101e1e9c40987c5019a030c06d81d883a30744375801c83a3006c37c81dc830b007c01d8389067e4862080c4c1234d035e31982eb1e15006e00d88210036035a06cc0c32139035e4078483003e123c25e875501ae064c00e40d78076006400680d8810b1304363407585860d1a01fc1df229d006e00e803f0202061400d87bb018620fa00dc1850eb602f401e801b001a072c042807504c2007c31982eb032605540a5855101ae0bbc181810301f61e74766873c830b006c00681cb010a01d4130801f00320a140c980cd01ae00f400f81930aa20bac3198075001a495c0c2814b03a201a4884859d0f650a1600d800d039600643a080c70e8a070c0c241d1807a00ec1f780f303ee30fa01fc03f02021d2c00f819305861452080c08500ea00f41308fb722063edc080812503a2021403a826100760064006879310d60a120e8c08500ea09840e887b500760064006828584ae356406380ef030907463b790b30f15040601e808500ea09847db8101001a0494032801f0c66006c2ec8edb0c46433419d820d0aa207443c9876f0f1e1dd42ef826d017e3b92080c08500ea09840928019001a006c0e580c702021d6c0c241018202070c884859d097e1e020c2c03d1a0607dc68340d7810a01d4130803d0076003400d81cb01ae0fbc2a84101824a1d6c092808500ea098401e8019001a006c0e580d7018e344206bc2570edd020e126873e807f06140428075007a00ec37580d7007e020c42840d78032003427d8836807f11c473a808500ea00f401d803f0107036c6b181f704c235b201fc7270c861c7c37184e5007e00ec417877d071a035c0418d7b050a1e6a06bc0d71afe056c080438d803e00ec05e80c11b7e064c3b0408389ca007c01d8019001a0e34697808310e91e6e00f8db30f860ccc87b477d807e00f401d8d631c0a383406b80ef071b10541c646eb803e003401d83890032020c14e43f5890e3b720eec80f1026007c03a803f0076006400680cd0f4e00740ee83890186064c7cf879a84bb350c417825d0f8d0a2e01e8e311a29097600f803d0076006400680db1aca38c46b380838326031a00fc01f0dd63cec04141d1807603cc3884083810607440fb910f0ff107460e88085007a39746e282631c990746042828b0106098c3fc81f703f23622041c01b010600340e886eb04ba007a145c0830dd6007c00d877d05160fd23bed10f007a03fc2a8428b9d9e09762ba82c681070074145808500ea00ec12e877d04aa35cc0418d4901ee36c2041c0830f9d1fe601e87f901ee375c0fa8dfa8ff300f401d87ef9ab207d46b047cf85161df412a8075010a097401d800d0036073c40c81c51ab203dc6eb4083810601d40cb877d010a097401d800d00363edc3e782e91f5608343eaccc501ee1c423e7c01f058e1eae2cc91c88dd7006c006803d00ea021412e81cb1b8d195e17490b088a70bbc432438d895e135437586cb1fc60e34229846487eb00ec65243238bee0b1a043c26b1e01007e1fa80870516020c01f803b0032003419180cd071236fc32b8f1509f6007c3dd885101861e6e6758d2708da34ba00fc03b001a006406683891b7e13ec01e87ab0f36030c68984bb003d1e6e01d800d003203346df817d007a1e6a3d5c03b001a006406683891b7e05f4238803d0bc639d438f8ee1239a1ec406d88671ac50c8e145803d0076006400687cf0f5603341c48dbf08e205f44178e7b0e521afc19182ef055e1f1c69d80db03ea358a3cdc79b0f620abc73d82ef1e651f3e043883e87eb0fd428acd9103b90fd601d803d0a2a0abc177817d0516021c410881307ea40fa28ac17d010e208414587c507ea1e9c73a87290d7e34ec19281bd049a37b21fac81308ea203a043c03d0076021c6638515241a4bda043c7cf010e0a2c3ea87ef238a0fd439c47ef807e00f42cf85a126e620723e1c03f007a00ec3e147d5810e208a3e7c0870f891e8e2f886108df3121c00e4087810a01d4132828b010600f401d83190faa1be42b98085010e16b403a82650f461f3c2d0912b1c691e8e145808501060c6403a826505ee1e8a3eac7d504b642ba3d1c25b1c4d1be637c808501060c643d147c39b16360a3d1c7f90f890a2e3f7828b010a01d401e800d00361e8c40286f90aea09940e891028df31be400e47a38ffe))) (q (q (ReplayFast.packedGroup 6 0x4a745e448cf962212f44674d1b927a12f443d4be58326495c0558dee972701dc68d4b3789762e4a51cca39096a286a487cb37096a12f44874b37979612e447c48ed966e4dac476489997ca226c25d889897cb12f425f8a0297bb17842f18a8882e705cc7554baf8ba617348738f7897472f745f24b9d822600aa5c8c1191722129c2e98ccc972304642544b31973a2e2c2588bc095972b5425d8aca91d72cc425a8b16898b23ac5c84397872e13148d442b5856a34845d14b919a4623da59bd36b11f111fe5ec847f1825282692f8a0894e72ebc25d8bd4846308c425b84b514e529fe59b84b5163923c653f88fd097623c253fc4bd097e2e42465d1df097a12ec46548b5916a29fc25c88ae91d712f425d88ea8f1f498c3c74d7b802a0192663c2e7198d22b64568a73097e22ba456c4bd097622b2080d30302022f221ded1590779020e2fb80829ae73e542864d6985860c426b3c4bd112d359608180531bdd244e25e84b5122522d625e88b49aaf12ec258898a9a9702ac83549a1a54626849044d4986ea4cca0d7d02b0d46072c22e81ae9a8b02d41594d43805e00cc0a84a17811200621acc51921f20d6491448a19142226c25c8a16974b18cc7494b8d971a2e9425d8bca9a6702ec1604d31815e4c3a223c23b201d0cc603c808d088d0c9e19383309a5f0cf42864b9388fe2e4a18bd095062d327e30d8c9e9a5b1744946853e9a5711f42418bb6877b42d41de4d29890611f45dc48ed897623b2693c4ad096a2f0a5c6c4b5096e2e3266accd50cad349601491a49a4712fc5c54be597ca2fe2690c4bb1791346e0c482eb0222345633980691bdd340e0c4834a837306e42c94cfb85d60542187c07724c10c36186830f011d2b7e25784b515bd33d6241847d14251bfe23e86fe99d710742ae48a1897a228266ad03d09150dc61b883fa99a712f4257890490d33c8c4348f469577135c486c3d1094522ee87882b88efb07942b442b5896e12d45c5418381520ad2083c30b011d040698184bd1219020e3be8abb1176041c0418101097a4db490f89f28203225c90f88808107334c04183cd211e04040c140839692123c0414cd39686487c4b884af12e92d0e4f984af13ed14560988220810b14547c88b428107064c31985dd010a143c177842f0106191a663c3050ffd2aee5358cc70e3e3b844fd922312ed22ee45d8abb0c863ca438f8ee119a623244f0884915f1334e79487290d7e1c7434a82f70642334c41881f324992d5612c897695772aec3be88bb16aa3ca439486bf2166334e147892296ab278490f895a95771df445d810715fe2d6417b84bb095e2d2c5b78b6508ea1cc4260908e8efb1df45bf4a69915612f453248bb94d629c449d921f1379215e5b084c5099a2d8a06cc48301b11df68598a008d5b2aec25b8ab28c8f18cc0c98154820f041c5608a6f170a0be42f48b5d059a2dcc42b86ad0ef90b362578b5c820f29a408382cd16be299446b89f305f2191c0948f3c83830314772410794d204941668b5f16b229944f982f91e52191c349921f1e7a1f24880871f02c2125c0e080a30b4a1a9c08342cd94d22d5466982cd117609bc66a84750bba118477289f499ab413c25d871f0d4e3bd47aa810303fa43fc53a89f0859b29a445d8cd304de177416684af08c23b944fb4cd396aa29a445d90ff13792d5653488bb13f6030c79e48bb94e228042f1826f117529a655a8a4b139e2b0c2f4826b1177030c77248578e7618a484084bb0b3e2e0478d8b4e8efb3bd47aa810303fa12ec53a8b4e8ca31df45ac464396be12f447142cf956a12f445d42cd94d2194416682f919a62d7a166c5e30bf21c7c35382cf059a2d7c5aa849710ad0b3613785e30bf21c7c35382cd03fa334c3e4859f0c8612bc8c38b710a4240ea669c4af16e930fe3718b58903f064c3b1881f0d8d0216042910087d30fa461f88d6998f17ec79485e314e129a653284af14d130fe25e84b316a92d1e2d485ab011d1b3e5a38a57168e1b3c55344238b5243ac2119024968f3b7c178931114e127e66c280f31b751dd63ba90248cff19fc8b548d580f6022c0cb487581ba368407b8d4490d7070c0e289fa90cf40741a5414f8a26320a01ec03d029d2146401850e907f27e425b89f0813f173c2e98f12801b003404f4427801a109a1f5c00d07d520de0068cd4905f00347c34823801a352a13ac00d04e90cd60068334903f003440f4293801a0a4a1e2c00d07891c1e0068706801300340044821801a3c1240ec00d1fd101be006806e903300349904813801a48f2407c00d209120260068d20900b00346d74801801a3bda3ffc00d23e11e2600687888ff3003485047db801a355a3e7c00d19a50c1600683048f8f003495e47c5801a4c923e1c00d239d1eee00692388f6b003485e47b3801a43223d8c00d20851e9e006902c831700340c5479d801a3a9a3cdc00d1f25023e006808e8f270034741402b801a00aa3c7c00d1ced1e2e0e491ed1e951e0687d88968efb12f446e47759d5a15b228ac4bd0a291dbe25e88d88ec312f4470475b891e1b1a3aac69f213d1d2e29093568e8b0bac40b474183fa1642393cee104b23f221f4c4af07d11be60188faa8dd71a3437d8e6d0a6207f428885908dc712bc5b74651956a12bc55c46438c862d1c2578b428c8712c425d8b548a2b) (ReplayFast.packedGroup 6 0xd1c04e8ec1168e0b021aec5f504e20c0c474916f0baa156c250858e85b703b475c8861261e496428d85990bb239342fa88ad05d649dc311834302a24244018807907021f3c1ae82da915b23943a5c5f70e9603b48af88ad0ae230e2456c6330bee15f44bf84c10dfe46fc694474b9d4a16642ec863301da457c3a583b11caa0cf47f9474b8b3217645d288ad05ce3a94319851b22be21842fb857d0bea3e1c3a5855b220639d469784c10cc623c2752c63301da457c43085f7115a0b9c19c833b1d4a39561d88e549d4b457c2be85f51d493ee628d85990afa49647e185a90b5643a41068594915b16642ec8e9691070dec1b987da90c3218411888830bee22b27d0c4bb14213ace0c28f54930307f4160497f875e0ec4283489b93023e82430c5f7110622b444d85e30bf61c7c770922310c2178c2fd871f1dc2488c25b84bb131925f64bf897c915b16642ec8ba51159226e44d8fc6915b3acc8af489b8b32220c2ec8ba5141107062f181c0910722b444c85e304d617ec38f8ee11106226c25f922f12f9226e44185e30bf61c7c770889a9107178c2fd871f1dc222641358849097648bc4414e619cc212f47dc4ff39bc607e47174ff1a6e2304a726ce4d22bd37766ee8e0103e6389a44dc89b110a488c4574fef910224ec42489229f8f457c2fb8eb3857e3acc7e34fed879a180c64588fb08423dc27f4c3b109113f7636383b322e53a962cc915f091e3a945bd855b0e953f2684a926e9a67146c8af85990762097c5bd9095062e078c6994fc784be440a7e2c4bf117d3f0e160905b041a02348744f0f8f86100a0d3cf0f034d01ae03591590a1d1dd629087749f73221425d88829f23096c7c84fb7878e023a7d6d1990af9086e12b821a8a8b0dd42a24fab8cda496a7d0c98d096e25f27cfd16902a93e4e01782669f23095c4b54f879d4a15fa7bfc5711d493de62e7858e9e233c440764da38b3207b475981a89abf368c0798d5e9293096c12b8948907b0f3441e4f6f84ae324a71ec7c707fd2fde21e884682bb18640ae934517ed32869728ca09c37386c0fb8e3c9a0b3e2c6824f4f86be4512766cecd05bd3cee289854c979f10b464549138b42499a485c913179d23f647e84bd12152fee5fd84bd0966262a738ce231e5e39c2799c1fd14e9363e1d983b11d7d349e6c78a8097f72214257888695cf12d45734aad955a12d45554ad389762b4a5e5cd2717f612bc5e54f2f83fa3c560818a7492ff12bc4bf4f138b4223b2785c4c11e0f167c3fa4eed806a00b47764d4d81fe03dc6a6463b8c76023a782c52120763a442b2490b895e242a780c63503160532388c0ef0e2139561d7850e8b0314a42c04bf7a1ba00aa4efc52113be3ad42ca458183ba16040278e7a961b045c22c83d30951169e29385a71b6923ee03c807b0b5916060ee85890b0201fc72a42898bd218a41448736872f0e5c5fb484f909e2f1425988fa919b2c344664efda6de4c3417982f714993bde2cd8fff048a163a776c43b0b36100a772c62f0c213b7e2ad85909d973d3c6024eaf8116322a734c20d1d4d39562938e7b1d5e16b26dac3cb1ffd304e92084a4872f0e5c60484c317e92fde1cb8c1297c339a4327cbe10c9e36d42618bf69a83166c75344938afe124c765441f8a1e142c04d841f0889348e6918d409a03401c0fa8e5499e7340407c80f319e52de60308448969f2d3c2188b789d9b43c41574ecba316395a759cd710e5e0b023d1c6310f453aae70580f71ac51f3e07687cf1fb13a9e05d85909d4b3ab42ac905a9d07025c9a94245848a083273dc5910b2601440ee4dfb8a42475c75685969b8b3cbc81c834c96f72dec0fa81f71bad2dee6fd81f91b892d8603c808903311c6638c819890af215c5b08fb916f539de20f850a8f1f173c2e5878e9ceb026c80c484f897a3dba11ec3510696213c11e90108de31bc42fd48fd91fa12cc5e34e61910a12fc4be4e5f831619ca718c8a9096628d2669ccd3113e12bc44d4cd3897a12cc50a4bb7915212f450f48cd919a12cc58948f799a62f0425988f68a2b3d2c12a81c30a292c565db84bd11fd22e654384bd1171250e49e84b512852c3625e8e30838309ac0e04b07961a2c1c25b8b14961b12d425d8b0c97932f2494e92ae9cbb12f44524e4d8bee15f24c0c4b509762602496c927096a24b2723c4b71589260e25d898293b3274c25a89d89c6312bc4684d7b9af60ff270bc49f02ea3bf22a2c59d1c2e1512584cb0909762c4266fc5e319bd37b638f8deb9dc2488a6e9c25b1e8d37360e391e69b7710bc9424a5d94ba12d452c43a996be391c25d83a89b67095c4b04db1876615fa6d7c0e71b7d27464e984bb13a136a60e381c51241368606080c3112d364638487a69b1f12ec53b410d81ce03a4059810c8e0f04bc7a544d38bca134a010c0210e0d35263198eca8037149400d451d8a3a3522212c045084936361518dd285530aec15441d580c207526c5c62f2601328e2b78ca28527013c149470780261c1a6c4c15b2009042e0b0810a90274da44094d859a523bb20c3c15b030d360e2cc93268fff48ec3ff4d818b3a14fa567c48308fa2b3a04fc5cb013d35fe0c5814a9a4703bc6c64c0f97aa12d46074d219a4212f425788b29a4329f425988ae95332a0425a8a9895a32b442568ad29523482c25a8a909793)) (q (ReplayFast.packedGroup 6 0xf342cd806119f643045fb83fe847b1d340908893010e0bac2fb82c3137e229411e8347040a3db401c833496630bac2e893370a52149c00487db1d0e163629485270ba2166c7da80090b1a1002565c3cd25a92aee2cd903b0b1e08247db44df8b36137c78e923e85ab0f34301908f17220b52550c5cf0b360f3482b8cfd026e3da41ff4a0b810e063c0c48121112622942cd83cd0c06081477b8b47001a20040098c8b023a129c86f90be937f224c2cd8121010e26fc45ec8bd1d8526fe18d88a5079a081481884a6917b04842908087112622a42e783cd19fa4c1c08a833500c60772452c8bd13b22ffc4528a90928f0f3408884a6915322a445ed0fb134122a65ff91f916622a4219acdcb1bde02ac98790c10245048644980870a5604842388d490876020a090c3350bfe1c7c5e680870c66224c17585f70a56166c7d48e95117a22a42608121128d22a631982eb1f5245cc21d857f058631ea19ad1850bf21c9432080870c66224c17585f70b363ea419a8e95098222f44a382ef1151251e2e382eb199a191c4328f7b09c522f631982eb03260b0c11e412185de048488092dd132922a68808121259a287a18dc17b0636090c125903a866b021c31988930b363b0c0c982eb22e62db4217843b086e1cfc2d8824d0b3e191c81d858f066a36dc0a648938a5604ba43fc6b719221cf243dc9bf14791cc64a387da838321bc0758279030104be0e6886082533bc47858730810f04a445e887b112643ec0e088bd025221ec44985e3025217ec87d87290d7e1c7c770808710fe212409790b712bd21fe87d85e30bf61ca435f871d0d2a282c43f48938bc617ec39486bf11522aec4f789350bf61c94320871f0dee166c93388931ce6167c1e6842f0c062a841fd4abb8bc617ec39486bf0e3a39f425e84b313c6460c96491c5098209642cf87f5125522a644a88a92592096443c487b957621ea550c36b1929282e505888e930747147859182928f082c3ff4893a1f638c243dc891097a2702094d0b302522eda0e0c947132a0704447412982523ca438f8ee1116a37344504129917a04a4290898310f612f456588a513a643ec4a6487b917a21ec45288929307166c36b85c51306180c82b859f2639224e43e921f11252296794871f0d4e1f247aa859f03fa40ea094cf290e3e22f43538ee11542229425e8acb1662339c87d81291dea2532598ca1b230e274a565c9c1157743ec68d4aa18b361b5c2e18fed1307260c66948a590f614ac45290fb154122964529187112521ee43d921f11212a8643d8879055a20c2539c1fd258d28462908818941720c413592c9140707cc75d49bfa1f626c24c1d0fb17f508ce2cc8232837714940dd497d8a4e36d21c6c6331a5d0a2e2ec828a850b42a41424121871a0482119c08d046509d6139827491770b0c6ff48ad8af222b2262c4c5113118ee3b18abb0c75131603690b309892186430897d12fe43ec45d497f9f42287a430c86112fa25fc90f898292ff28244bf82831e521c7c37b81c522d642ac27286891726280c22f825724a2493c93d8f4d0b4610cc7d790d692fb01b44be8a72930f16ec3868ee1245d25f6430806d12fa1314794871f1dc22cc48918acb24e2282c25d8a189177261c25d899490c301b443088bb00da2a847ce8c89137e42ac53b836d21f62842644c947130e26542f1836d1d192a865218aa119be26da53bd0fb143d26fe37d87250bf643ec8c248f186da2d7a45dc06d1e521c7434a871f0dee177431985f711e20bac0c98a771176487c0e290ab1d1e16f4644836d137e0b0c1a582ef213e2812644c19305d63ca438e86950c6617dc4e082c306960bbc84f8a129727071434483e716c3095c11048bb9e521c7c77088bb0976349c9118a1894ef25f44c1d0b312ff249c25d892492fb260c4c748f1898a22f685988989177282c9118a76915b32a49bc4861856a42cc504481398ba07d463247e1a55628023e7cab508ea2ada1aecac5097a22f2036c35d00da17dc2cc80ed1db64d8412f82c70f9e4b649a3825901fa34723e7c06d0bee0d742cc82c71db6097c2478ff28e97355c4be46ff84e222ec16f437b9cee143a1aec35d0bee01b464492df0dfe361496d82590b42324a1aec0ed00da21846998e4c8653079415c42db83260bac68a41e382d60aba0ddc273037501b62fb874b0736078c8af806d0b323dec0768edb076217648008e9b25ae4b8a0f1c74b173622b4076806d06e60dec8af85991db60ec43a5851b25f221845c982db03c60dec3da83eb022a304a16dc2e70606218c105881283c72dec748809d83c63a9a036c2db01da3ae492c851b22be166443085d90bee01b42be85f5013a4cf47418f7b04c20ca47dc90e9060645bc2ad905a8653024c1ae8cfb2676436c2ca409d90c2457c2fb857d0bea03b475c851b0bb202747dc82711e9d02768af85f701da1d2c7f485d90b3201b4430915f0a360b6c2fb857d06ba2e4c0768eb924b24be4987809d031e2d1c1608e9126a9027617580ed02a20d1c0188ec10f9d01b616d80ed24b21d2c28d915f0b3221842ec85f700da39342fa84430fc20d7404e933d04c20ca499d80770582156c72d8ff105611f8675c851b0bb23ee413888e90baa3a2c08f409d81da457c7f485d90b32457c28d835d013a2d8410682c10ab6445204ed2f90fc2) (ReplayFast.packedGroup 6 0x83e17e8b670b420bf45b3820f05de3542107c9871daa299c1078ab704e225cc12c926703a21c343448e6d044207f409882dd05d223625a2c2711f921bfa4c3c1c312e5083e17e926d04da0bcc4c391bd0c521cd439d86a70d7e4c4c7a3820f12e5261e17e85a116cd20565b582fd16ce14244b946c399ce1a5a17ec97313ea0bf45b28b530b3e2f34386927c852f2f3414b42fd8d8615bc5b482fd0e1e1c844c342fd96a6167c17e86c30ade2da44fa8b45062e156c2fa82830a32151c40a85b30b62093412d825316d63a0461a81670816197432c834f0d960bfc1c88f23037a370a5a2c69b0e52261e7948b6a90e33dbc4c3927c8d870bf45a285b58bea146428e933306fa48a443886c285fb2d4c2cf881514ce25cc12b89f50386488c34b86910d1a190473e822116d617a431486270b6a0bf40b3840b07ca139c74e4b5396a62da44fa89731b0243ec5b24d8193ea25cc2cc82c103fa36042fa877503ae070c12b924f265a19ec3454d8193ea25cc5338ded16a62da47818a6696a725cc4fa8a2d16ca1b440fe8b528da3071c927868b1d921b4491785bd22d92d4e290903b168b2d1425d8b529aaf096c9014d559b0201b23b7c76f16a528b651691b299d7096c67543298ba6172c1944ceb84ae259a5d1c14305d92e465008f2315852b2e351902b24260f52552d34f13c12a6e15e85f3058d271e4e384b513812a3630c840294f333c43aa4a619b5227a40e1896682ab18c40aa48b7931e070c50c47d387fe0fec03183848097012c02883fe8c5b301c0ef8a968b1b33ac5d18bf0844f19b48a8411d823a355454b411d9c6222dc74184fd079a166c3e9862d14c22e9408e85c309b2135c113858c94ab13f416a49cb8b363fb2330c25b10d118b618e8661154a29544e58a790c5a13046e58a9b098e2a32316cd57139609b4982862d03fa1cd43538f15268113f6174859b079a2b2c8478b910b8a173c27e858c9d072a6c25a8a849b97372c08e8a609cef3f641198eb49cc70ddc28d91bb0b3a322c193905a87cf1bdc34490ab07ce0882726c59d233138c625e8a849bff0bac6e6c6332095047631989470239372e52a8d571b9a1cd46e54dcd84da1a9c9a08f2f2625372e96293089aaf167c2d08f1b154535562578a849a9b101c96190ee862f156483b409da12a027418b4407880e0f642194ceb97463b2a235c46b1b8607e40fb8d5499cb03f473280f719c9329665292188fdf096c12b895e88d7370c23587ee93f335344fc476d89f61db4252455d8aba33ac6ab4db384b636ca691c255244933b698a80fd19d9345e68b80fd1a4536e62d081d09b6f17cc7724183a24219c2063c1a1018e1f140c145ad884216b255dc5cb1575196e216865a9b6b381420a8e0c9acb392c2d086d88c1f15bc3074d57885214326a2c24b0581306e238881f0735112e2258c1a981b425499a82dc8d5f12ec5eb44518d5e2d72226c44d14161142225c44b18192fbe6a285d4889747645d68bef182e10c4263844a9a670f346c14d2f9ade38dc73f83fa9a53167428d8fec9a4f12f45e94d1b8b322e9268cd22b09ce447251ec51b1d4d04a60948a3d040a0bbc7488e5a9a2b167c681c51b0c05339e320927c992b137c12c89a0854f09c415382de869714847488ede83c718c40f1834a922f245c64a8a4299bf0dd41be87c4992b03145ea4c9197c212bc60a4c89838e07144914c15838e44925fbca7f0a122cce58c84b5166526c60e38930911326c44c684bd11112fa60e281c712592f860e381c512552f3e2cf8f1a966b00047c582151a31078e0f18b3497271a5c348868d1e2e08846b2873c855309c418182a911d12d3e30c862106a1124626d864f08862d3c8c584911cc52de61e383fa966b4bec9214b31982a12d45ed4b29a1e2304a21bc59b00f60f1c21b8f70961b0de403190c0908f169c175859b079a004c0318ef721820ffc2e788471d42415a185c2eb0616340a55dc5cf0ba643f251dca3b096a2872550cb1b096a2cd20dcd0c103722de475f4a7789b62f8251ed0570c06081467e830f02ea0032505c59b20ae0f3429349bf90f212f44934159879a3afc8608ef700260562113c2270f8d26c625a8be8917b26c425a899489bf2ca426f48ada54e28f2454cb47207522961d784009127311c0798c3c90ff0c0c8b7437187960dc243dc1dd0c05211e1c2884725591f0e77086a710fd1d7e03191968e2f2d1c003458d8b360ffc2c78fff00c200322b6c11305c514a658685a68a4f2f3c2c744dfa3a22c4a16ac2e91596173c16a443d887a3ba2249c56d075a15920dcc59b011a0f1c0dc83278b360f1c21083fa847b1c5c1a5412190f612d453b899480bf0484043889305d617dc295859b047a017c161875f09260c9c2e185270a520cac3ed83790b190c9e2fb82c3031e06240e6859b1d062aec3a68cf90af237fa02fc23d0a560734449859b010e17dc02f85c30a422cc419388ac80bf224c2cd805f1fca42921a3c8a32076082c015405f847a17dc09088930b36021c175852b0586124c1a384df0af21d340308ec500be49240a8474d968e2aea26fc1cd1bca137c4d543479eda0c1c1a344df9b720bac16a859b09be39642778e53087a1f0c55d933d04924c7a11ec1211126021c3a6823d0312282c5508521115108f63a688930b36021c45e823c866b))))) (q (q (q (ReplayFast.packedGroup 6 0x112c24286af176211ac0e784fd15e5073e60e8a450922073c59f8259137112460e78b3f05e60c8435c86a71fa61cf408181fd0a9629d4235c491180d105691181c30d2e1a345b041cf8896291424286331372152c6ff8c1708d61a5c34681cf0b36495c761805322ea10540fe85951f7640ea235cdff182e11ac8f48aa28a972f5c25d8bb089c3176468d44a384da070c9178257172512162428c1088d729145eb846b096a3042235c46b01362bcc35b86990dca2f5c2488c0717e6361422784bb08ca2ec41b5905f170112462578bd6890b12d45eb446ba2262f5a225c919097a2f5a0e7c2eb0c66412c60b8fa903264b445c0843b1dda45cc7b380cd004a073c4494415948a191c12681930c660bac0a880531372412c5eb8c1725a208843458ec922260a021efcfe5168d0e5e2ad824921150d8e2358b7a86ab127c42942af86aa0f7c35a92b100b10a9e2438d7d087632820aec711166a341208fc0471fe9046e6f38e35042a335a08cc18f011d026e08c82e710c6082c138809b181a046c2ec851b0b3205742e5811f141621840e58033054e149c25142a7a2460b9c43182710606162c76686d7055240041cd848d1c363594395411f8236166428d809b0552047c1538fad22bd0a9e08f88630416026c08d82e70b3217643118271181a082447482a91eb6072c0198037054e10046bb8a8d236e15f41d987891949047e431820b0136046408d851b05ce16642ec862304e23034474886120560a9c08f8acb1d5d0a9e18182e704e20d7c1a18ecc82bb0b9c1388c0d06061dbc43f411b82320b9c04d8303055215e40e688610b36046c62e8de50dae2d142e585c90bb6282c2fd84db0e3e37c437b83970fd2163208dc119039a21842cd82a9013615e41738863041609c4606830302361b5c0ae82af200226ac2bc8485091a38ea0aed0f111d1046e1738863041609c404d8c0d1025046604d82a9023217642bc81cd06ce317208cc2e710c6082c138809b181a4d8c18182a902321dbc2e4811b0c461b5c800834302ba448c26d864f054e0d7c8af8543110615f21afcd4303950b96533880e854f15e40e68e3f1c3a07cc6f8415d891a0e6c72280cb0e55046e181809b05ce218c1058271181a04643b785cb11d243c41049363055218642cc85830b0e166c55b815d054e046c2518683246e1382153c1cd0af22adc15384a309ae023c0ca83671abd0a9e0e685790cd60d9c6f98d651a1d057618182a92246105408dc1cd0af2112c26d864f14ee38746f892d11f3a15242a5411986060b9c1388ecc8137218c104827126c623a418182e70552046c17281190c3a185c2ec9025156e07342d48b4710c2026c1a68da51001026e01c809b07fd04662fa852105ca046c08c8863041609c49b188e906060b9c2ea80b906c60734430859b00063ea436b86ff21e20a9c2ad83430922047c03b8f711f7e05741bc8401243a33ca0aec02b06be0572248c0030b3602e40878491168e00ac03091d302a1124695680631a6210021b1c5f506060b9c82d8d830ab61bfa172c2a90232046c29085f504e223a417286190c2e18cc2ea83631a62032c09d840124350d8e17286330552046490b88e904e214842fa86170baa02e408d8619204a18cc08c886304164d8c17382a9021e2d1c0c7815100c2017404a802b06c60d7c24683b509210b96173830311d22adc08d81190a4217d413882a905ca46dc3358e790572175430e8e45204a156c61b42e586060464431820905ca1056323819304c2026c6b942e585ce0c0c4748ab702361484138936305ca166c001874d1b4a018403783fe85cb04645cd411b8232218c104827126c623a418182e70552161c2c582e504c210543118ab7069a17640478665078a073438b88610236191c5cd441591d209c429085f50c2e175405c90dd023211721b3c9b51482071c49942e590c6161c08c85210bea082c13888e906060b9c03b807b05ca185c2ea90dd06ce39e4004818f1a720542172c86311d20c0c20a8f9505c9105603d82e7022636940c78039013605448e9930f10690b9603d8077023e009c1ea8b6d1205046e2ec81cd1c8a0b9208cc5210bea218c13888e906060aa4891811b02320f342c5914709423bac2ea81cd098a391406582e5984e30b47ce89b4823317d4474811b02321e6c8689123203e171418182e705520b2414180cb054e2bec30c863306820d0c812848d0736167c2b082e51c8a392c928937e85cb34fc69e8cff1a6a347c69b841505c92bee3118fa90b32073426288ee8f3723a408c85f504e21484891886304124d8c18182e70552128c77585d50c3a185c0e690251bfa2d1c0658801069a00e43cd83ff098a39146138c2f186200044da83dd259d2006065861d012e20043d383ff098a391461381f918512ade7b691a0936b29044da45458bee151403647b182f61ec2533c37d01d9203e2ce880f24aa1f6a4fac59f0629261e76986b692e70b8416f858726cd184e3088613193d2056263820e8c1f17c4307451f84d6077c28f9222841f083c4fa47ab8d8649c23b7c2e716890bf612b81df1e5a488a107c20f15f61dbc17e87ab0e8a2d223d5c20f15f60bac40a87ab16c90bf63b78b6b16d20bf45b38f290e3a39f439286410b420c54177926d041e2bec6498d19049a191c5b1420f841e2daa46cc64124cd) (q (ReplayFast.packedGroup 6 0x4040948231036e1abc434885c836f0ba413881170cae0b8c17781fd1a4504a6088811d160e09545cd810124464bb47e586970d5e0bbc34682e9022e39ac17041218bda0bdc2d09230823b048408e812900be08c415a84f300d904a60908111023a17dc04d84b70d5e1c7c770927114110486094811d036e06e4088812108ff2f3c9284129823a06e40db810102220b542fb91bb025222b498b85ff0e3e3b8493881c30aa90f7e1a1814a825304a41ef81b8889b167c93e43df82020b54142c3cd1ced04a608082eb0372412c0db8519237616742ec82850bea4cfc16a811d0bee150c1be8cdf084e12248c581e502520d045bd4285837206dc08e85f71e36167c329844d2376462c2fc871f1dc20a141ef8710850b04449118284889b06e40db8f1b0b3e047402f8a99089a303a142c10105aa22b414289d8889b04040dc82d50c0e066a0dbc44d020206e408882d5023a11fc928933f0b3e1c5c0db887a88ff113408e8c0f022242cc0e291f3147104860908c0e889b06e468a811d022249f4387872107be17fc8f5847e87bf04749288110823b047451d811d0e76282219ac257038a19fa08ec1b902020bac08e83df066a04045d382d50b590f7e0dc811d02220f7c5d38d030b3e1eaa1efc10105d60cd62cc8768823b047495a81010e8a0ad208ec10103720bac39e8769174e0b542948335036e04040dc82eb0ed22e9c38b933f03ba180c08e8204836f2c34423411d8b3e04040dc82eb0ed22e9c38b83cd05aa16b41368e910b1209140db83df260e251c2e5817b1f4a2cc4303811c87bf2e9c08881c907be073c598844d0bca19da19ac18f06691d3656b84b515d11cf639e859b174d1cf630c81110372040417587450e7a026c08b897304ba08c417784c110ba3b5c6f587348e7b04043a2811103921abc1368bcd225219e43868b8d04ae49f42f8852103f6167c0eb919b1691155698d84b515d913d652684b514a106e65cd810103721d140d141b9a4f204440e18bff1dc620c4341809b1521066e5738ad4822313d444d81b9020226842aa82d5033604444a1805f1da222f4142cd030b3e181a088c9a10202226c16a819b09ea15540dc82eb0e7a210c49685ff21662134392871d1da202f406186411cfa17642ce898d132a3e8c68c8343050a33ec0a58d0300c204441ef473d925a040427a88bd0aaa3ca438e8e7d0e4a19042ee89a111360b540cd884301b2263468c82850a4204a239dc745020113d6080889b0e8a06e2279c1bd1062282225bcba70bf617fc2f08b89166e12dc5da44f189e613d42788f4489e745742798f888b5b2b6425a8aea837306e42aa81011342226c16a819b12ca22f417985ad09823c1c18a45ad8372155408089a111360b540cd896505e644022aac993096a26ba0dcc965134224b4080889b05aa066c0dc81bd17d23b442ce8d79050a297c45e41b98202226c16a819b0cc222f2010c55503560b5474881b90042440c3058b5716f515a62eb86030b360f342f990c107fe0e642d685691af215cc7ef4717822a116c67e4711950e12d454e46af8d5e2b4c56446af896a391a341cadf15a10a164d684b51321076e031837d0801066e4a684b512a10406080859f1216239448185a11e36243a080c19b050a040404381db1216240c45a88e50b36181c461888923ca234c8e2873b0d7e242c0cd828f1169181e2f482f90d5d0a160cd88b5121617a448188e50bb21674303828503b618c486688c305f21a0c357c6290e6a1a9c7aa8f2f1de91a0e4728d1512050a1647289031a2a2394485819b116a1abc17c88c30d06240c6de84c123ba07a428d820504160df414246af833622d448585e911ca240c3418ed71e1618a2341c19b116a1cdc3908f028c0f242c0cd88b511ca240c46982f70c0e076c4fa8d028c0f181c469466b84b2480a303c19b116a228448582f711ca16746ab8d51037a35e4487419b833619ac35781008337066c0ed86830c0e0402341c19b03b623942ce890b0d06095c44446af91ca34a4481468391ca240c916859f079a4092335c19b03b6181e85988a08337066c6ba860711a6096c08088a1038e184e0e6825f1bb5066e2eb819b11ca184c3048fa88c27181c080861305521a0c45046139112095c3038101038a097c0e68dce8c0f240c0cd88e50b3a1da446990990c0e005c48788a10d5e222200bc59d0be6175c89d91bb0a320df466f85d5084e06a400b46078bae066c472859d0c46242c3b488d30be615bc3038609121e35441778d5304e2184c8b7419b914222240cd890f0d5e19aa35ac1c30e211abe0e186b502021abc388c70d0e2a1bfe77086bf0dcb0a0407c8f4a8d6b142448546af91ca240c68a92668cd7066c46982e70cd6230c1368889121e2394481922f0d2e1bec8b58d290201066e0cd88d305ce19ac48588c311121a0c0808c8d03b61a660e18ee28d07230c44488e51206072479186970df642ac298836b051714440ac419b91120a2c0e6819b1142070c12a831d0196030c12f8d06833722841458101033623d4176cbcd0d721c3495c428b863a0bb430d828a833722840e1831d039a032c0cd8cf6851717d4472828b120519ae17588a08ccb17c430645db9b42235c05f89f28b1b37cc0fc8e408a97442c6874491897a2d6a242c475041d11ae1e38f9b20b5112e25e8b5c839f) (ReplayFast.packedGroup 6 0x8a40c384210cdd02860488c1e8033076c00285d10b9a01ec03b8c6300321acc7554005800a382c03b8eab01fa04a2002c00500f602843598da682cb366c0f8836f0b5e17ac79d86f50fd102860be809f83fe369a002c0991c1201ec6318e0d000a13ac70580a11c0a383c1d68317073e027c2a940a181323824706843102ca381c03b807900f6026470484ef1b4e1e9c66580971bee060c10880a0830701dc03c807b013238242778da70f4e332c04b8df709d6382c205805b0c9a1b2c7f5910304a61c4c2648d9b0722380c2a3853b076215ea0b2c0991c1213bc6d380971bee01dc03c807b0f4e332c205835707ba095c510864d0c921b2c360847b09860efa002c0991c1238340028ccb01eb05946d380971bee03d470382d5049e18e207ac0971bee03d404c8e090816060c21986dd0c960a3c02d4183812e37dc02180991c12102c03b83d707c6162c7018df5044a060c78686851df243840b08d63272a36520c1c35b10e6370480d8fea82cb05f4119412da61e380a07ace11025a02642d78e08800b03d47028e0d013238240498df7000a05942d78e1082cb381c04c8e091c1a060c0b28e028307101c36e86d31b39059670380911b4e056c0498df7013238240c18df5044a059431e41838062024c88191510a76360a050c5af030500160488da702b6024c6fb80991c12102c05084330b5e0f5c7078e110b1637d41128f83000a1b2c0d140058122369c0498df7000a0d4c77c80ff1c063c34705803107620a920d1c0991c12024c6fb85af1c221c040b2c54711f5028604880991c12102c36d80a10126068a07ace0d01ea05920d1cdf7045608940c1c26f1c2103d607a8e07034604b66fb809703b503d604c8e09081601dc17886dd0da6192c07a8df70126025c6658da707ba04b40c140f58456093498f8e110132382407a8d9d1c050bc604c8e0908660f741ec8ccb1c06024c6fb822b0705059604c8e091c1a05946658093012237dc17885af034638447078e0701ea101c70142f18132382420586db0143028420c8c1e8347026470485af1c223d24707416581323824706840b00f6010c0d18d6302ca195432f86db0dde10cc1eb83e307ba380c7038e99092a135423490291c15068e04c8e091c1a102c03d807900e6068c6d38f991bee0bc4210c0a1083343c46ca43839c2203d470742f18132382436d84330b5e3fac1f18e1101ea380a16acdf700860264704840b00f20f7431c843304221b6c8818df50142055c75a8d9505b238020d1c04301323824706840b1b120264704807b0db610cc1f18e032052068a152c35b0b160e0c6fa853b10e63702147c21104df162c6fa423380ee06a20ffcc1f01f23d9c68940998132076e03b8da70353307c07c8128834703fc7054183983e04a63998d12823b369c60f80f90cea344a088c1a924b9040661b8622804304a42cd8021023a0444080818305aa137c5ff82f70bd2068c5e48c9502420c849188bcb0d72167c290868914e616420d1c021020204a40c182d517fe17a408e84df05ee489c31a8c9502420a949188bcb0b3e28b20c1c12900420474088818303fe068c0ed8a7f181e39c468186ab0b3e23620d1c1a303ff060c010811d0222137c5ff868317920bc42f482551c2606149184183823a0084088818309be2ffc34182f10bd209bc1198f551c46011c0ff869d24f247a40e4863f0d224a8476a84e90d2a106424b8c990c6d08ce08e84df0042044435386b9051d076e1e6859b05f2181c2cf87f50b2613040fe8ed71e863d520c1c18303470084094811d02222ab4244828f222e260a0c1c02102520474088818314fe096417886a51ce1060e01081290c0e167c2d087f51e36060c260911a804300844e38021020204a40888a9105aa13d40d1920105e61c420d1c021023a29720cdc3cd0b36180c5058527191617142538421194e3ea20c1c11d1665008609483d7023a044408081250042137c5ff819b0306068a0cdc111023a097c0cd868309be095409481010bae1e5c93c81c303b607346e786090c25076e08892790386040409485d70f2e0ba49ae811d09be095428d82a503b6182428e8d771b06457c3e8803720564d2c1a3873102fa167c17784b50c7d076e28d920d022249e40e1811d09be09546e786a3205611720dcc2550d6a16ca0cdc11d09be0444179920124f1008608e8129079a166c0888021033629fc45681c31e461ad434b92670d1a167c42f8e6c83370084080812902220b542d3811d033606e447581c517ee3c6c290859f040a49f40fe870d0d12493a0dcc717079a166c5d482f30d7a4a6c320842f24ce3af43e9859f06f23c6c2c0860283370404094811105aa169c99f859b079a076c3e28fd91d2207f4681859f0466146c142811d04ae49442d9870d0e2a1a2435f821d1752014c2b48aa0804304a41e6810102220b5408e825f091206e40cd8d030a36398c2cf8ef724a200842d641b982220474080812905aa2ab428481b91e36167c14b89d8896f0a148af44b58b7648c2244caed096a2b6a0c1c18324f10ad60e18e20846315bc00b413f9f524304029813f1e6645d20dcc10102522f2c16a874c8307070c12a81b70bf647ac2dd922f0d2e19f4346932d043208840c190d6836f070c38f86ff0e5104a6088812903862822094ca090222047458382551736))) (q (q (ReplayFast.packedGroup 6 0x1c42f0873f192610342fd871f04be0b1c719857907620eb42a38e291c5614b41a9838f0d92071c0e281bf0ee2002c06a84571ada16fc87880a71b2d026612f857f0131028e163847d1c5d027e0e2892880e3097c6758071013e0b1c6d680f701fa35b438d8d1c813f03fc038cceb04be01c42bc8099858e38ca038cceb012217fc39486bf00e22984192825f0a8e0b1c7198e2f0afe0ec41d683b31c5238ac716866919a203e40798d1d056e35b2038cceb039a01c2048cf91039a0d9c038c25f006b0b1c6e740319032439a011c6210c32219c5a7401f806e074c1c0853b077500761d28eac8033107479340058032369c038801d1c12008c00c8da7000a00747048503003e3efc0cc401f8032369c00e8e090a06007c6658005024a00c42248443080a107420d83d71c0a381c02c83570c921b041e04031803a3824011c3b31c1d007e00e8e09006a0fb470383f7006200646d3801f026e36540a08d130146049463180ef01fa358c7058023014a027c195833d1c1a38046fb8411093208a439140358062007470484430032369c00f81411a2603f4705801d1c120ecc01a8f9326f100d600e8e090032369c00f81411a2603f470583b3263d00c600c8da7003e0504689801d1c12140c07e8e0a803f007470480191b4e001400f81990a06382c75580fd0122344a00fc0191b4e05ac0188d62803b001400f80191b4e00d400e8196806b006401a8da6803b026400f801d0032369c0c68ee723ee344c00880ef01ca358a04cc0191b4e001400f8199006b05ac6b1801d006303bc01a401f803e3814204801d0032369c0028c63024a050409b81451a26365405180ef01fa358c705816b0132067c018809f1c1a02c407481e3091902c604f816b028a10bc80a833701ca4bd442b83b70e5a440a04fc16b013d029600c8da702d60584706809f9eca02d459484da8063318c018832b067a380477d8df5263e440c29d8ed8806300c4002809e8133007400c8da70282344c07e8e0b028a001463185050c4602647018031013f3e141fc82672205026600e80191b4e04dc6ca81411a2603f470584fb1c1a141427280991c0e12646a640998032369c00e8c63028a188c0a08d13026e36540518125003e381420483f30b0e3eac6fa91031df63fdc7004091805a032200fc01d0032369c00f80359dce344a00fc01f1c0600646d380ef01fa358c705816b006a0eb47074035a1e2365463180e915763ab47f0820f1c0e10a470684ab09322dd42638d4c803f007400c8da718c63b9c68980ef01fa358c705816b01660e940748abb1cfe154c707401d8032369c01a81691b2a02646b180ef1a2602940b68e01012201f400f80cb024a062477d801d1be900d604c80351d5501363658416806b024404c8d63199600646d3800518c603bc6898ff71c0200d40cb8c87007604940a184fb0a0a36543118e0d014a02c201ac0191b4e013470180910132358c0778d131fee00d404f831101a1027e04880191b4e0d1404c8d6318c600140268e0301de344c7fb8e0102c6332c0cc8125026a3a4c6ca80a5013e3834058c40b02163bec70385871be9027e021800522ee38142048efb1bea08e400683c51c22381c11b8f0920a102660268e030032369c631871b1a2603f404c8e0b1c1e123c0b580e5004e004407486011a9e14d41c240998032369c38d8d13009a380c07e8e0b0762383a048d103009a380c6fb8fa71fd501c67058eab01fa1c6c689404d99960f8c1b5842f0032369c038809100fe3fdc0268262812300646d38ff71c02007c0218005012204947e886490d8209847b68223047219540ab816302be38346ce8d631b2a381c05880b710dd024600c8da71fee380400f83e30086001404886dd0db61b4c13082230caa055c0b1815f1c1a36746b18d9508f2381a048c43309ca1c62026ce01009a013c028935b1b2a37d41fe82cb0fb101c66658df701221b146fb8ccb00e202461f1864d0daa016c2d782111c2237d42c5908d1c0d01c66fb83e30032369c3658feb220607e40388d130122381438d8eab075a16bc18b8e1081230d4c0b240718032369c63180fd01de382c6b180711c0a0eb40598f61004e02d42a9839c80e30d4c1b7852b22ce3d8200fc40d081638443fc8e0c803300640be80ff1c16027c07c8d13183e007c03880cb02ee04940458d951c1a02a40be930f1c06039c72d82b1266217cc8e99017091a123c665906b07860abc1ea8e0680e305f40d4401f82fa43c460f401982fa03fc705809f1c1a03e46898c1f0152318c2e985cd0ba201c4665809905060a8c13882731c024c3c701801f1c0a36d450b84191c1a056c0938e011c1a02441068df5045e006200fc0a918c60394878807d1b2a049c1578e0706c235bc7568837092637042c5801f1be902660be80f91a263cac60f4091825a380402180051fc61b2c32c822904c237da038c17d01f2344c15b8c1e80330b2c02284cb0596011408483011dfe01c2002c07300ee00142e681291b4e00646658091024a03e408e8d13005a031a048c0190122332a00cc0191c1a04a46d380991c1213bc07a41298252344c00280ef0166358a094c0050252060c0d681ca8307025c8814129812e00cc88140b381663d82050c3e325663f42048c0991c120064706840b000a024c0488df71b4e02846c68e01063e) (ReplayFast.packedGroup 6 0x5242ba81830c1905260e68edd01d205240e081af062d070676e80e902920cac79586b103810cae76e80e9062e052673781ed22c645a401280e70faa266c0a4892881d3083c09a86311dba0cac07481ed03de004c03c8064865715d430685c914460ef2074c1cd026a03a418bc1350132032c157cca5067e0aba074cedd01ce03a4008807700c90c0e73781b319523ed2064c0c9115e030c44841c183821542153c91d123e0be449a41c196f603ec153415583262e7a09ac1350c6205540e082a3144d070609a86311dba070430685f11516266c12b92230d2e19042db842f1a9200820e0c155026a3b742ba857317da0704545899b24461a5c37d87450a662e5c1b68bb885972e5c25d8bb8841b070404f8a248383071c16541558e8a0bac3188edd0042064c3638d4906f6031e8e4841f018e11140aa8079016d05765d28020826b04d4107413799523e7a09ac3031dba04d42ba814905fa2a242848a8e826b0c0c3188edd0c1a173409a815d133e24fc01f82ef05f2253c0c0810f038204dc09d8cf282bb014c0e182fd04ae2a3c11085a10d1e1c5493e4149927e4a4c4cc41359dba0264318860d0b92172c2a38149066e083419f8189032604d46e38c1319f239bc0f681ef0052023483341499dba02642a38149067e1ac468b8cf91cde458c2c6815d0b42267a0a4c31702910836318860d0b92151c76e8f2b066e0d14195820d06790cae2a38f7b1d363b748b4833506550d166e38ca902a90cf68e98fb321aa4c3c6a5853e866f40ac79c43358b42364c07b8e6686572a3c5de8beb03be120470c431790de3292181c303145618c430685cd1dba270c0ef85470b4200fc17782f913aa3ed40c088651cde043c70f8f750d8e1b7c70e4303841e15d45128edd13860cd44944099813218c47518edd06060c5c4e4857501323b744de431781320c0c76e89cd062e142448e42f1a2ce3ce204ccedd06060bc404c8a9d103e22e2178c3030c623a8c76e82f10a5615d4095431f8ad649f2178c3031dba0c5c18f85a105e20cac14086970c8249f44a2432b9dba0c0c6fc431f86060c5c1788edd1bf23212181c303062f008440f86310c2217243d1831f103e18c430885c90b961e8c18b431f91da12f425789cb120d0c5e47c84b31786282c47643019cba286a178c3010f460bc436c430186020c0e3188ea30f463b740ef80050e5e39bc65481ed22d2004c01283491cf50c0618080c305e20c0476e80bf115d0c0676e89c1097a3b7444882f1903e008216ac5f50ee90b2e0e18998856f2ef425d8b98855f33945bd42a7a26a3442152c2572501054e0a98d4683bb14746924173822625f40ee859b0ffe05cc2c8416982d204dc46a42a38be24afa147c25b22a509be28d84b70ade05aa133d0b301b1093e7648721219609f2122c2f924a508ce2ba820c83071724511416982d2060a07ad36301e908be2cc846a8447178c7b7420da5820a9a088c72f022107fe292877c800f16a400341e3904a0ea20edd3451e1d074e290858083970bac3b441bf9e521c9432085a1062a46fc0cd922b0972072a095ca7102560364534893b038616740df8a570cc2292c17481d314de472401041d38bba06b20dfc93b038616742ec874514de3b8c01086d7149504ae53184bb14c903660e98aff03b629ac06c8b7d05522af4010812b12ed03665bf85dd16b227ec0df80d9157906fe0ed81bf14d5076e0ed8b5913f609ac53c820e83b72d640ed84c10506020c5be81d315fe2dfc40d82ef0c4a12f446e81e316ee0c4432386c722e6111c7b681cd0c1601bc23941e3902a2dfa0edc65101322ddc0e98aff032627ec5bf8b5903b60be455e8977082a12bc0298b6f022e37ba0edcb5901322ddc0e98aff03260bac4fd8b7f1dae1cd477087c3157a484424586e283a727ec0e98a6b04d62dfc17b8aaf12ed074e0ed865103a6008431785d716b20ba425d8fa91695076e0e981bf16f9074e55e8b7f12ee21ac33089fa837f2dfc2ee85fb0e521afc1388651037e0bbc1818aff16aa0c820e5c167081608a474e41bf90ca30fa095c9fb16fe04ac34c8b7c82572dfc09582ef05f229ac64d8650825727ec938825710d61a5c78c868d044204ac46e8193094506be7b680e88147182c2f885990846028a0d6c5fb0e3e1c943448641035739b40c2926683530dcc85641a3811a0f52098c1a303920964110813102660a02098cee10d7204c47a541a383921a2c3468ec90d7a1c1c140419f8a3608140d58d33206e3d6c860419b8b4248b20ccc6e708c9065e72280871a15061e3b08b5c830704dc6c8417b8ffa22520bbc2451f8505ae0cd89ca82cb15bc3324161890e00820afd2c10041056e04d805e82af05f489741458a32394409381ae825b3d4c16141298f421d42093d3390a7d047e2f29230823b1a8c7ac9160821b0c1c886410b92ae26ec179896a82133e744db81c3148503d61828fb481ab14843a040d19e564a0c08640c9818202fc4e040c7829a19cc7d840b782f62442059c40d023d02c62fb8f1100d9029e754806c814b10fc77440a38a3214f48148ca28123177c378854c80e30bdc918403581b6147a005c25f039a002c0388257006901c600580710122073412f86931242096c01a400b94c2096c005409989ca0082005c00b00e2071c04f400b8122097c05180990122)) (q (ReplayFast.packedGroup 6 0x4010403b84b20482014c5d505be437405c845c800304d4000400d80ce2142000c0450086011c074848702a600340148d870322000401d8ee7195e161c2124001890e361c0c8862f02de141c31092c10082000492d80150405000602181690002012486c83b4809301240218cdd19b6336423083e1104d010631084870092010c93b90911bb2000466e80f1272a32aa014c00d01d2054c01487a902fa052425d84ff0c42011409b87f7108a06743ee40298882121c960862f0a164314020813b0272127c1aa836900520e2c0558043008e0e4c2cc85871d9e483466081ed03ea332209cc0490086337407f8cbe8083121c22090c50c42054440180110c5e142c0ba80e5194900360a980e92582121c31791c9001a01042858139027a05d49ca8ca4827318bc243850b05d24b0409c8147100600447b28ca482730b4c0228043008e32bc2128e910b1632b465e8549196a0eac65d4041887201048e4862f0bae0114021804709fe44fc09c818b197232bc21282430472162c6598cb1197a18943cc8259101500368e482e905a618bc2eb80450086011c6c3850702de064489f8139195e10940068e91197a32b42a48d6f1969054e2cd81530c5e03a424390a7032210ec0b78d7d25820b4c2eb80450086011c8e490e5227e04e45d18caf000200340618cbd0b422112074c0e902a71e943d4877123920ba40a940e981d218bc2eb81551f5220320aac4bb102103a617480e905d20552074c0e90f4a1dc40a9c79f008a010c02390410d0e3c5c16887c081d318bc06184af01d21f8c3bb8153097609bc3eb4155808a011c3c287dd0386467a0a9c043008e030c8d680e90fcd052602180470fe61e0c82092b71e9504de8e4862f0b36209c258825d106504d60108633026a175c09b81490f0a1dc406180e90eee12ec3cb87828293008409a8149026e12f43a14149804204d43c281378086011c09b87ad02921d7405f91ad01d220e43ee82e71b9a12fc4134149826e1eb417581932392166c41384b1106605242708838829301140218047039246b48cf80bd09161f7209bc5d7097a04dc3d48ba50e8d04de25e8043008e030c8d680c301d212ec09b874f0ece1d641738dcc826f0bac8e484e10b3620a209ac841026a12f43b541358f2a0084270886d008e1b443de410790b212bc42040e9a0ba45f2073c55b2645037629580cf8bee002a064c62524cd031e295800a81330c24083406b8132121c06b91730e8a39d2032c04f00a201fc0408fe680ab164474f8594806b00dc1da402d9ea20d42013cc2b0c4500660108019004e18c40c9837b1dba0bac6a486c700ca031a013c065010a006603581cd00d6006431880350a16143c02a8edd03064b0401680c906c6009c04c832d06723db47bb80cb029a045c067887500aa026476e8df9021203744fc8d0103be0be423b8ad6819f21d40fa8152819318c476e80c9004d00b631880350a1e110496080651dba00b409b937d03d900b604c80190c6200d428780551dba060c2eb836320023ec40168ca4819304dc06781ec80d718c401a8edd030601ac8158f39194901ae0328631006a143c220857500d64b047d990910c1a172476e8183194a0cf4065406b806a474c013c6311dba060c65240198c6200d4287844106f63b7404c92c100ca175c073806b0032009c00a80cd019234946e390011d363ec423992571aca152a064c631006a143c1cc80e70d46150201ac631013200d419d85750c1a16648d14035819200d2073d2c10c62039a064c19301320cfc76e863100aa060c96081a1019e1c0c0f683631b8e06bc8499062806b026476e863103064b042eb803500d60324073c1af074210e483140c981323494157406b83de023427640358326026419f8edd0c6201540c192c100ca01ac0e680e704f6338c9bf80c90db217bc01a40e7839a039c67180c901b603f46ae40e79bf2036c1198001026a33a423b8215124d01960aa8edd0c6202640108183194a0cec82581550132070476e863100aa00840c18ca5065e33b40ca833f01ce0abc6b8814901d24b0418181ed054e004c03287d481d30c5c07489bc82ab055406540e981b603a46ac41559dba18c4010818301ce07041758155032621d46e6831790d6248a119d37f038a342a0e0c631013200842eb81c1173e0cec7d441c184661d140e0802101ce3b7431880550306032c13d85db19c509ee0e382ad097a22da119c745004218c4756823320c6143c2148fd7032a3f046bd42339dba18c42eb8e371f9a17c413d82e71f51070676e8631004207040c1c6b10305070604c802101ce1674318823300aa05946978edd0bae40046d1836281cf175c0e6902b0b3a2e9404c8f6b1dba039c6e6833b194906be2148fdb0ae61c120c1cdab0a15052676e82eb01a2064c6524135839a33bc68680db1bf103a612b892280ab015431885f10c1a15cc10740dd81d2037202ac13501960152074c1f901d22dec19f8d0081d303dc07f8d47067e358202ac13501d205240c1889d140a01540608a1280ab227400080551251060e76e813501d205240c181af038223fc5ca80bf000201544cc41c183824a4c45841c18a2602fc64141af9202289c5cb80bf000201544cd4183841e15d48af8edd013240ac0739163026a083c065857503060cfc65241838196345a0a4c20f0c62) (ReplayFast.packedGroup 6 0x70c442415983862532094c2030e3e3b8405f86b6821b4be425e84af021a167428c8049037a150c66f802906fa006c2a285d904061c7c353881911b617d4213845b03ca06ec0fe8fd3206a0f3417781031f4a129a086c049005212f40e1887c809300a4101871f1dc23c8c13e828104d2012497e81290b3a14642a1837d003616d43e785d90bea109c2ea81e51efe0f3446386631d02130417784a720420ca2024c01b0b6a146429d81590052080c38f8ee11e464bf200dc01b0a3201242b891bb005217d408682711dd61a8c815845d03b217646c182931e7d07660148519009246ec2b8801b021a026c17488ca821b080c38f8ee1037a3c8c0ec8acf021907667918aab09762aa2086c2030e3e3b840de902b04fa3ce42dd91fd037a3c8c1408f5f004222fc17581931f5603268788cf28037006c18e83228053008428c85f504061c9432085f700520bbc064857103b201b429c8f7f03ba0a5408641d980520bbc064857103b2167428c85f504061c943208f7f03bb0b54740859f24fa24d20ecc029052a167406485710bee0436063834a819300a428c85f50bee355406481d9021a07749148295091e395a086c029019214642ec85f50b3235dc09383590542402a064c02905de14642fa91bb00360a542b2859f062a25fa014c02912fe00a403685f70a3247fc44c86570b3239dc27080c91aee1e44163801a819300a410191ff113213842cc86570a3217d439286410ae20d2c7bf89d105aa3a04179859f24fa2482014c029019209c44328bb708fe26fa064c59d0bb2080c39486bf019224d4493891f097a21e45d28dd31241032601482030e4a19045e7927c805346ec0ec859d0a3217642fa82030e521afc392864119a616d408684e11efe032461a86630b3e0d2c82d827105d200a2064d2f3042224ac0649234842313342578a12821b043450f42038bf617847948a2b1e5217ec2f082030bfe3ca41c485fb0bbe17845fa91bb056d080e8598bf0821b12bc0864031869e00c20dfc1bd02c321c4127859f0d160582000c001037d079e000842a835f000432f41ad80023be20a2c0010cb100c6000865c803706b4000801b0ae214642ec85f50a8e0a0c1ca8561000a166497c915f0746049c40c8f591ca605146c18e250936128411690d71cb23dcc6cc401b8ae214642fa856522aa006c0f383950a3215c42b291bb0bb2166497c905b024e00c41f58e98835b15c428c81ff237617642fa859925f2108c09381a904ea109c1ea8d82833b095c12d896c818f15fc06389ff12f217d404d825f054a070c6e7819d0ade2c0c0d6859f1302070c7368d230d160bbc33d916f03ae4cb20d6c40f1c6a0bbc1cb916e818f026c13880c701b23bac0d781ad03df225c0e0c4bd13e506be06380d90136067412f82a5035e25ec58288710386373c12784f10a761a2c35d870f1c5242e428a8e73081a02820d7c09b1e521c7c39287290d1219f435f81af05de3c9418a895b0b3e05860b082c0835f14642ec82710bea45bc5f781d70ab607ec99681bd0efe01b4076837d068d06b6174935d140227844918f290bba0964394922d0d7e167c1928321058206b40be82ef041606f474282e500d9031e2fb809b018d06864918b911dc6252a0cec25f054a38ca0c1d111039d05a60b48bc082df230425f8ac682d312f4482415582aa24220b0c1fd240d055625e8bc482a72f84349414997c2184a09ecc0125822fe209dc161003104e612b825b12c5041e09a8c0b16ea2f1c0838c050aea3bbc5d0410d821a04d460585f316ea04de2ba87cb004104d651a8135038626a209acbe30bf61c7c7708067178d04360868c0482430ba48e4410d978e041e0838c0b216628d2083ca3516ea071c083802108c64b046428c08820f175c78f8ae5004223f45d0862f0f2d03c60788213042a319a078cc5304223152074d28f019502ae21d802080933934036404785d60c1c087810d029605343df9082808b1484102404188da083a000c00100821c7c02240438b360f1c193858e808302ac02080f1037a010c074810680871a2402440418d1201040218047024242ec3c24121808e1a2402080432176041e3c18771095e1e1c353917d097a1ddc52a874281e31a9c000806d01d2041a023c6890082010c0238120815702ac0784121a0821e32078c4bb07ae1a24000883900da06f4024c0490f0902ae3448043008e12ec81987848083000402080458bf600042ee85e110a9010602280410002017c38f86a701e21e343b980ab00da041e3b8878522fa12f425787770e8629543c340ab8e3e3b840de91e70ee1010638f86890086011c822871f008a0104353800102b61ddc8be877080831c7c3448043008e0104822877080831c7c055809b008103c638f80e98d12010c023904480831664353917d008217640ae40ab8d4e1edc8be809b0fcd01260218047043501163d287790086011c022926b0e3d011600085fb0bc21fea000c0450092000425e878480930004021804704b2410434686bd02fe0c92000c0010086011c3a1875d0e8e01240e182170d163b24033c0c30501012600081350ea609543a14045800204d43a984bd0fed01063a784bd0fb90006000810700921a1c78b81350002201c0108045008e21dc16887eb09fa0104416404980021e5409a9065100d010625d88408003)))) (q (q (q (ReplayFast.packedGroup 6 0xa44de89cf02b6278415d818721020bbc010831103dd061e673873882b709649a840d180d600a48f289e10b4201ac01481d1004247240bf82e9112d020e07c8c9c808317940ef85a124fa1c3c38586a10de639f4724854f223a16f4020828c80d7166c04180d100d6056c0c3859b15ed061e0c3815b0b3625ba0c3c259039214ac0358029179a073412f86130d7244bc07f8a3682b7322429581cd00d6097c1528af10e1a16dc1f283db07c2330c6ea8ccf1ba1035e2d0829680d701ac068c59901b101ae2cd806b12de12ec4b8406b81ae01ac0688bcd0d3e056c538826b213e083a0adc1c704ae2f3433c81fb03ae1c3436881fd0052142493e85b70b3e37ec5368b4d07ca1052068c2ef01ae14ac0e681c700d600a400c8621010a00840c9831101a2182c6af40d7805200643108923102e166443580d9039a0dfc3768de91bbd020e4f884bb13e501ae01482a90c42205c2cc80d900d628045618b510fc223c43e6406b8b3203640148621102e0aec30c8085061601ac764815b0326035c01181cd01262f94041415b8052188440b859901b20aa4356883f19123c8a035c0290c42205c0428737004200a415d8c9b041e0bbc315806a810700a415d819301ca32246ad80f31b3d00a60c3819b0106080c392864101b200a40ad857f2166280404889fd0bea248c097927d0b3e3c12014c18704061ca435f8029034228044f08aa5246a248a0d0c1870336099a014c19b01b2061c014936d034243ec0e041a18f022202014c19b030e020c06c802913e643ec4b8402984e2036425d84af034229544328029090a2d4417791b9169906865a190fb12e9066e0c3819b04061c94320871f0d1205840d081bd030b49f40c2924e8343146c03689f300422d0c25e8603112e167c270926713c105860e181608337061c0cd81a1037a006c05841a1830e066c49182030e521afc38f8ee10502068404d895b01f244ba0cdc2230336061c010824509ca09642f185fb19261cfc394840d0d7e3d2c91a92c905ea078a0cdc187044609142f185fb0e52248c0cd897a848b14ac0954223830e14ac0958f030446256c38f8ee112e23fbc11cc4e1004108b675982448447088c781859f0e3e0b0482d86891dc207f4911924f13c206f443083cd1685061e4ff8451089623840c38ac114aa08b20c3cb85030e2c0c179920112f108b61668b72830f061c010812513fe13941168ac109c203645c28f1f038e3c8c34b868d0c8225e412b80a1a4fa08842db85a3014108b64bc8b5d013629bc0c982eb13fe105402984af029a045c5b9421b84be373a10bcec11d22450a027c04f00a23ffa10ac277196d084e770927084232fec66990fb11ed06560ca818d0f8e38f41e2906283cb459c43041d98bfa1c7c77081d91bf20ab40eec849116d07667918d3b14a506fe9878dae825704ac4de41a7834e435a0cdc2f704d61afc34d86450642280c8f34129944e04a4591899b03362fb487d81cf037e18bc1768be6837f066c5f6899b039204a4591825917ea21a456e8131120243ec0e785d70f2e0b2a0cdc99b0336266c0108a2702522c8c0e18bf50cd62a2c2f9820f037715d43e5419b8336073a094c12900320084243820e8253073c51381291335066e51381299772070c101871f1dc23c8c25784bb097a2b745ef8b9714aa2402086c1290063043458b895f00622c6412b81c50c2615cc57c4129821a04a458b410d80622c64086819b00362c6a018c0310b422c72018c1bb162e00c458d819b8042066c2ba8af8833704342f987cb15f100c658e810d0506080c18a87250c8206fc16491bf02ce066c9158229081600c417f41bf95562c740dd8b1713c63b8c0de8547016102462d085130122066c0f991f283772c74284895e836f0ba4398410d821a2be20acc56f0be2362a086c159163604343178020821b056458d810d0aea2c7452c8b110bde06dc01092c10f962c642e685c9007e288c1778efd03761ce431384cd1626219446541bb8c8249f44af41b782b22c6c58e85a1036e0a8c58c41b782b22c6c0868b1d0b422c64051c0a30c1d056608680a7037a296441889e2821b2c5c08681299636278c87d895e821b04340af8b18821b2c5c52c929313c5031e77092fd17f649c466940298bee006c04d800a803700a4024801b037e01b2024c10d0037006c2da8049013617dc16380c6821b00a4024809b04061ca435f871f1dc201b40de810d050202f47308cd50e9504364ae84bb12bd031e2fb80c68093006c01482030e3e3b8402487cf021a3c8a024c02904061c7c77081591e46070c1018049025205640108dff0e521afc0db84af0fde257c7a38994836f0124094801b004237fc0db8fcf1b761dea0dbc049025200846ff81290b3a146401482030e3e3b840ac8f23037a150c66f86a700360df42da85d90bea1ca435f81b71ba6258c21381e5037607f481a8f7f079a040c95d8662836f04a42ce8203003616d42fa87250c820d2c3ba859f033a16ca0acc01b129605640e1802882b300a40248129040606dc0ac894c836f080c38f8ee100cd056601081b71bfe2aaa094c1290052080c38f8ee100da06f47918067158904a601482030e3e3b8403681bd1e46006c25d8ab4809300a4101871f1dc2012403681bd1e460d7425d8fc4821b070c96c40498052012408681590252) (ReplayFast.packedGroup 6 0x151c01381f918d607d46348c610ab631dc07f8c49046e009c0f3816301fa310461480a901c5025e01381f918e5022e94a80770bb2175c1d5857e810b07e463a4077804e01ae0188c748053009c014804198ea4a54018c1f918b900a62ec85d70af1009e01480270bae30e42478c7e80534504013d0970bb217042e3861f0c2e175c30e8029012e0104065805700ee0cfc1998031004e0ac41598e4504763df4072802503ca001c0f54057812e0d92020c0290082175c1639295238e07d479b80048083175c19f808a80534a540208029188e02140e0402980ae00a42eb85d900d60d9a037cbad09762f4a035c5d7252a010416182030e3a1ba41638861065a17642e085c70c2e18742e2806b19ea04242ee80a1038a027c60a844f004239547ee80a5098211bc25780d300de24aa050c5dd04061c7437485d90b82171c30b861d0b8a289450c844f004239547ee80a5098211bc25780d3145e01be15c823b0c7501ae2ec81c70386449c08480c3095e3cf44d191230141010603580d880530104065861f0c2e175c30e8029184a009c07982c30536308a014c5d90bae065c07780f90052312a020c0cb0bae01bc020848d0736313407c8c3280df17042e385d71b7e04b4163404180ae185c065806f0a1e0eb42868e550bb2175c30e81791eca03640128011204e0b1c070823f085a3e3c04983c310c2391402040e18bb2170c2e085d7231901be02b85d90b86170430b85d70766142c652817900de35aa035cc4b0c3e185c30e806b01f205c401380a901d10366625861f0c2e187403580f90e66009a02bc5d700ae3d5c63d408b8326306c63c405798f6015c627808b0bae0b0c2ec829b01ca31948b381f518b9015e02b824d0c3e185c30e8f4100ee31ec196820318fa1c9432080d90196040472580e102f2320431285b281c303bc62240d9989e187c06c928f02e2022a06cc5d70586313c070808b81e6311203bc08b011217042e380d880af17042e380570112022c7a0807701b30cfc1998f9903120acc0184085988e175c161861f01f20364613817101c203a203bc0570bae187c30b861d189e31ec07982c3188a05c4070928f0196391408040578bae01dc30b8085011e09940cd819900ae32040c3850d0c9d066e19f8c7a80ef175c2ec807900ee025c049819b252a06841b38c470383036407c8733184d068630e886103b6187c30b861d189e03e407981011eba31120cdc5d7058e31ea02bc08b00f602342e1861d00de015a0ccc5c30c3a47ba0c3c5c5121904fe0ed886081b3176407c80f318460bc461e406b80d6310a018c5d90c3e185c2eb861d019600c2050c5d912a6070c4ed40858b86187499e406b81e6312a02bc8210b1d01061b38c268063065c0134029853630ea00bc029004201ac2eb8017174a010401881cb16b500c600b8029034200c42ed86b7030e083c13686910d2a02145348c8d00ae0362042c5e705f2199a02bc1a10062176c1648f1f19060dac042828b07d100c60108029002e01ac2eb86d7059e008401480170c5e01ac2eb8e92802f008403580290062005c02b88c902422a9a02bc20f002e00c40e08187034200a405080c308ee015c3ab80831156078c12d808507d208c40cd81cd04be28da02bc477089e06840618017038200a4010862f00d6175c09081e30502066434b84bb095e0dac3468ab3157244ec8e480d9027e015a050c02100d600a446b81211569005e0e08017030e06840f18660802f00c446487f10342070401480210c5e175c0f781e31e461a5c34680a1041e2be490780c3095e113c25d819915fa2bdc1b5801701b204fc4ad40a1838206840f18f230d2e19043468031030e00a401084e50ade03643e6895b054a02820f7c1a104da0b243678a57041e29e457c403183de00a425e803083df06840e080bf02fe078c898828083c701ac01481bd038e35e406c41c1830e010458081c105e62afc0208b5b005201ac0108121039712f446f41c180822d6c0d0802100d600a406181c111be048455f8ce1130e040c0fe8041095e12ec5b88a75169907060208490810709ac13f8ee10105061e0208b83041e06840e080d9038e083c01480210c5e175c9758b5f0186113c25d8281033212f40c38b510d2e0dac47181070d1a04fc4bd41c1805200840d0862f00d635e489d8165037a0dac2388b5f0186113c0cc41a1940227cc0d089e10052008403585d7097a2e9444b41a184b627cc6b38029004227cc10785e7063a01ac09089cf154a325c91884cd0b3e27dc02089fd09763c6c4f8419b81b23224152861281070bdc3aa40418082020c014863100d6175c7498642830f12bc5af408380822c14020897b140201ac0e186b524fa167c04186970d1a1bac0d580d881071ad40e18281010603640d5868d0d7a1b92020c1870082248a0c3c041030e256c9b6806b039600a20c3c5a10bca096c2d9870d0e1e1c5477086f30d7e44bc06880f904fe16f40fa854c81a303e414040418b4203440dc8040825703e40e8404180d600a409591e501a216840208a5704e20a9493e81c30e1a1c2c18f86891cfa481c110908103fa04cc17782dd05d22322095c0d10082061c2d080290a1249f412b81c302561c34387870b1dc219ec73e927104fa4cb48408aa704d2075c17791f4830f03442d081b881a303442d080410bca)) (q (ReplayFast.packedGroup 6 0x4e412f8dd708be212a03bc04b020e035c5e1407180922a4a025c021132e041c025894105ee09ac84f869f19e2262a025c04b13460024083831d0be601b44d280170f962f840e6813904be32143dc8a37017a3992036c00900d74b0400b404b8a56012408389411316030c0418996809300242f980210096268c01080490012018e2f9804b8376005a024c2590012139408385f3063a097c00b8487027a1f2c0e685a1018e070c6eb80fb063d002600480490096018c52d8f030e3e3b8402589e72446258a031c009026a002403180491e521c7c39286890c8201ac4a081ab03862712035c25b191e0022031c04b0015012600482030e521afc38f8ee10096002c0318963125644bc035806d037a0124788406d81a224aa035c00904061ca435f804b12c644bc38f8ee100da06f406840638096002c00482030e4a190438f868900d6018c03681bd0355018e004804b00c601ae025800b001205844f340638016080c39286410e3e1a240d581bd0109012e0138009009614ac000812f0b36057202ac6a30a36166402a8eb5034639da02dc05502ee081c75a404b800208e4025404d8c9606b2025c04b15c2026c54989a30012041c2ee85fb0e3e3b849118a2e809728bc00481070d32268a018cf290e3e1a9c3e4805b1ea900260048454802b146c2cc8fd900aa0d6c1e78015023a03b2004c0010012300c4d3859d020e216c28d80171c9a46ec1bb81bd039e10f401882570b4216cc386870f1dc219ec0fd862d006e2b8c7918a32806f0ba4138830d05ba0604104810f011d00c621a8b788013012c013800915c61cd438681070002269c51981c900623c8c34b859b0df6013429885b124ce16e4597862709ce2e945fe4031934e07f43688a3280131c3442d800105d200c430c8037001201ac029806307e2269c038897d1ffe1eec2b681d280e30dac0fe929f146501ae004806b0062186400082e910b60ffc03890bf012e0824047810f00ee3c0204bc10700621864000800900d642fc1ff8071134e0f2c295885b009a499c2d98b2f049a01dc07a8cc701be023c2e883790aee16ac2c84071934e0f2c0188619020e216c00080710416013493e407185d201c431a8e89173a3b1a038c2e91d8a063c08990db02a101ae1b58107085e13742d8829f0b3e000c0e74009820e269c035820b00e2167c2d088a3039e001c004842f04ae16da03bc2e90312470a004c0310c32216c0008a8d1dd2002418682ef060a2a5c5979221146501c6018861910b600042d89267085e2cbc5468ee907f6018c1e583c7060a06da035c0310c32041c42d800112fa01342d89267085e2cbc5468ee907f6018c1e38cc6809b167c2d08182806f00c430c800105d21c34083804d002600443af8d4300c619b401b842f03aa043c20085b11042167c2d0820903050136018861900020ba4386852b10b6269c8a8897d0f760b8c089844d1cf5012e0438a328063009c3cb8001806201c4035804d00962f8c00b8001120a23cc24191d5037a029a000c3d7009a012c0838017097a025c8dd8001178501c604f804b17c6227c50a817f09061fb2026ccd30096041c90f88870096041c05f91aa8097027c025852b00e205fc00b802102aa4b040268be102720c9435c86f71dc214c48d88412809701dc083807102fe055400b802109ca031c3e585f3009501de038817f002e00840aa92c1020e46d417b8076818f15d409e8db9134501c60aa8887020e005c01092c1120e179402688d1113e168412c829700e2241445980a18aea17cc3e5409f809a233204bc4bd178101de7c08a30809b00846698077109e041c0268097098a06f4771809b02dd025e01380970b3a1b5c03b884f0406031c38f4097809a026c6698077109e080c38f8ee1012e268c9388ae0812f334c03b8153109d022e04d85f50c66166c7f28f050b3e30d42608b6d168e0634247850a810f071c578408580363c4203bc021009a0fd400b406b817e030c479404d808201340aa405b8b3e0352026c027009a041c2ee80211a4200c42ce87650dae1aa439b822d25f901360438168809712f453e40418276005a018c8e7170e12fc479402d9ae24442014c6e1035d009e2ec81cd010a009c2ec85d7005215e40204029805a00a42ec81cd0096156c018404b8bb2073402581f918b1012e2d781f918bd00b601380290a8e31d42af8c6f0ab631dc638802d18424a5462a8e390bb2170c30e810918d2012c63683870b1d012e01385d703e21b2c1618295053616946358c4102c60512016c02718ea4a5462a80170bb2187c30b85d70c3a014c005836710c20f5c0258403076231cc02680f1048235c401081950059013602d864d08fa0132014c06b00520ecc94a8076805300a40358439004100a694a8029012e316a014d295005202160138085013e3152042c02703f207d46304029a52a01ac0148077048e0ebc04580ff004e17642eb861d03f231240b687a706ce04fc005406ba52a009c2ec85d70afe01aa014c029004e028406983b30109034e014914118f6009c30f86170bae3d8c2eb8104814300a494a85d90bae36c462e4029a52a00a40458c5a813f07dc628408b804e31542eb81f718a203dc62b82c3053630f2014c08b004e00a40fc8c6e8053005c0138029075e0212014c0290116005c04b80270772027c0fc8c6c813f) (ReplayFast.packedGroup 6 0x2407c405b8012485439286410e3e3b843448075016206f40c2805a80eb009c521891702120a0202dc88f126a0a0406289948077002490a871f0d1217dc00587250c8202c40de81851cc234a45fd4031811241346a24025811a01da00dc25704b625a2004c0310042009c004801b17ba016c2cd85f7004a256406c81cd0586065c0658d2b1a1207640848df90076276a012c01b002e10ec02d80070b3614842fb80250b2201d416180b51c2a0c4c77987b30c66143205ac0d704bd01d602d85210b3600942c88e911e36006c00385f70636138c0448f6d1d6a0b0c6ee40258012009c00d80170876016c2cd85210b3e01d41e682051d7e0ffc4ef8ef71d2200e401280b5098213640758dc7186a15641d8836317e102d62908075040a006c00b859b08760f341ff803900b63a444ef85ab0bee129c05a8f21058a377203ac009004e006c00b843b00b617dc03a80b50626097c67582c51c4d02d6290804f0c662db4286818d168d01d6004801b00b6001c29085f71d620c6c7ba8f6d00ea002a048c02724a2263a02dc0090bee016c005408b8a42013c03c8089041222a202dc59b018e008200dc0090052002400d827104e600842cd85210bee3bdc00583cd01b20842018c0090051006e004801b005317dc097800a803700c42cd85210bea020c101871d1cfa1c943208009004e17dc010809100b6167c00d80291b79016e290903b1e36499422e80b50172016c10b402980421394004802704061c94320801b062a059c1eb82030e4a19040139251133216cc2d884d1045200a202dc8e9001500c601082030e4a19042fa8009004e17dc005857f01363c14045859f003749f44db40098036005c0048599020a46ec2b881a9215a008401881070bee40ac02d811109c20b0c72b83a50f1e1db40df41078b32031c0884031804216642b880090bee00c406381068063166408e8f8d024204b423a8031138504b601889c08243274c23a89d4823b166408281bd023a194c2fd871f1dc2048423a91e7149d04868f38a4c823b16640828653037a1eba088c5f7020f097c15f931e820b3b6c00b40fb83860a04099822081f33984789925081e7114c00040e9822e0376174866d1d6d023e04780e8805300a421940a387d6028a048c43b06e1017e17580d4804f0374101871f0dee009c299836b0a621444295812f0e4a190402f80010c063afc2cf91c080bf14ac06e812f0b36009c07c802101b21a4c2598878804f14ac06e805f025e03e4101871d1cfa1c943208f9d0122026c2cd89b1004e3a4488880450b3e00042d88dbd0966008421784c122e60ab2013c0f901ba017c7ce8091136214ac097859b01e607342fb80fb0afe305424184af0002363c0138b7a8203036401040fb84061c9432087e50b3e07e42d940f381f203cc7ce8091136203ec00280f901ba3e7404889b10a5604bc10187250c8207cc2d9859f1e36324207dc0dd00be03cc04d8e910a5604bc2cd8f9d01f2080c38e8e7d0e4a1904888834b008a167c71280010b6216cc6de81a5099e0894205868081e714ac06e805f025e0734101871f0dee17dc2988de50a2215e404d80f3000a3a442ad903a81e7037402f852b0bee07346f285790bea15fc101871f0dee14c428b85110a661fa407c87250c820a0c0eb81a701e6372433886d301f6167c2c585b11b3a378207dc1cd0bee124c41d8de281e7080c38f86f70fd21c94320867d0506078412980f30b6503e607c859f01ba080c38f86890dee14ac09781c50a62144481d81fd249d03e61018ce70e4903de3b1809905850066243801880df03dc03780f9167501be95a863305d6035403740f9863a002a07bcd27122903ce115823503f503c61da801680db005c4f2806d004203cc96080f080db233c0798b090b3203dc0908a5500da2c7a07bc0f31612146c2cc810d004212bc8e4862f000220f46bc816a81e7005c5938961164a2c240798b21237649fc09440f381e63cc207ac657000103ce04389e481e32c84086812901df144c0618c82804f009c8a440ed804e1572074c027142103960138e9281c7009c74b40e1804e080206fc027175d03660138ba481af009c1c640d5804e3ea2069c027105d03460138796818f009c36b40ad804e2072051c0271031027e01390f2812f009c056408f804e148a042c0270c45020e01385d480ef082407a4071858608f2036c4ad0001016e2cc851b00b5012e01389cb008a180c10583eb0aad00ee8c38031147d00b6319802080131664088802c8003005c004813b0002002401d85751dde2c2a01dc02100760024243801900024b0459681070a12258a01dc001001204ec5954001802e0084000803b138a041c17b8009258235445184001802e00ec0008a2f001217cc09b40018042009c01d825b0012041c02592690e2a1afc7a389d7000218bc3cb8a070076012c934870d04b624ac5f083e6809700ec00481070b4228c40258573002d012e12d831d0a560522024c08704b6431a01dc009004218bc03680490076012c03b8070809700ec010806d0092012c08382f701061c9c8e64083801218bc5e080778146059201dc06d0092012c0838077178600ec53e407780da012c0e180c30092012c08382810d2e19043358913152901b6025831d001214ac0e4802100da01dc0618281002e1a5c24386fb039a))) (q (q (ReplayFast.packedGroup 6 0x4cdc16f82e30486161c000810701ae012c0c5928e80470ba405182150046174c13c810700a200ac022c6730326002a01cc37b074d00be01780b50072166c0074039895e0232017c02f00161664258800e805f008406c859b016a009e25d808c803f096417182df03fa0bbc912400780b60234007800701d2168493e870b1cfa447426680c6800f003c046805b0042036408684b10172095c03282e90132002c08b92030d6a14640488e7324ce17d4217859f232a011404580070226025c6bf400f8146007c028807300fa01fc040800f00020364404401f85d2021400f80d9005e085401180270ba6012c16f82e30056090c72f402785d200e40118215004e041c27c8501020a05340a5867300d21f6c01592d30152034c14e40398b9e17441f78106805f035c0718000803f0ba4042802f003e038c0008107085a3de2017c2e904120b8c17085d12521007e01182e9042a00bc33987db0f7600ac171801f061e1ec2017c63503120462011c04f01ba041a000c0a30001006607480050022053c00280e90062142401d40118022005a009d16d0dda14ba008c019019e02f4008863303260bac92b850d012a1b1c06c802307ee01a47de8013005e006415d860b1cea37146e3402f8326004405e82eb02961d6c7ee80c8802302f40c982eb0296495c319801100f201ec0498da506a200bc15d80b6805f0bac0c98633017a495c008809306a20b0c05e819305d6052c31992570022024c6d2835100ba01ec0ba876301360a64148849d01c20e9c0374011817a064c175814b24ae00e401790f11b7e05d4319807101ae0b0c04d810b0022017c0344071817a064c175814b007200bc87880f71b7d00be175819324ae18cc0118019022a064c3b1879d24ae18cc19682bb0c16181406c802f1b8e32a404f824701be173c0768562805f0734017859d00d100e605e811503260bac0a5831121e200e43058cf28073064c31982eb069a098405e814b02ea3dec11f823b24ae00e418890f1100a0e9c05380710b92165a038c0bd05d6052c0ba834d1ef60e9c053803900e20ae42e88596822f02640e1808c822b064c175814b21e23292088c07b074d008e1a880850126008a087c03b0b3e16840748003820a000a085c495024500062538000820f12a40004105879a0002071c3d1000103761e9800081af135c00040a7893e0002051c1170001013e22c80008097116c00040478312011a012c079004901160278346806f02c425d8098806b07f47ff402981ba035c01a80050b3a041428c92f903d20df41ba819f1ca200a43dd804a8053037406b8035000a041402281fd020e00a425e808d24fa1c343449207013100a606b8035000a041c053803724fa1c341098028806b14ac06b859b004200d4071800a806b005c30d80d7004210dc29580dd079a166c851803508760f2475f83ff1ee20de437c8079012639542868fe709823b642698dc701d235c40d88521014500d602d84bd0069041e68a80dc820b037479a80dd0afa07a48af85371395040605881c9016903e603a84bb00b501be08a8000800b001403740eb800a042a074c005039d0396002836681bb001442740d7800a23ba067c0051c89031e0028bba818b001455840b9800a2e3a05ac005130902c60028a0e8157001458740a7800a2232052c00513d9027600289dc8133001450e4091800a2a12046c00513250226002896a810700144dd4077800a2d0203ac005176501860028af480b700145ed4055800a2b32021c00512ad00f60028ad8807700145244037800a231201ac005123500ce002899c806300144994029800a229a013c4a50001007e97a8000802b09c40414005804e17dc002800b005200262cd8100800b009c11c85f7003e002490a87250c821c7c7708689016206f46d18015057e00140c2803b1262077c48e401f803e00a42cd801f004e17dc080800a803f0054013800925f2166428d80b1013a39dc00f8285078e40ac01882eb00be3ce401e80611eb602646a0808902460f7c92140318012007c013851b0b3217dc0188127232a02ac2be4031801202c4815801f0b32146c04e85f71eb20b046a0824b01124bc200fc015001202c402a8015001202c473b803107a635bc01385990bee06f410187250c821c7c3448f59058228f42cf801f0b6606144a4819d04b63b8c490401f89c20cc4246801f01e100c600480b10b32146c04e8015004e004c0088033005e39a4044803119f60c240728343248500c62cc85f70012005428d80131cd200c40448011013a4bc200ac027002e016c05380210b320ba4042851b25f203a4351902b01ba043c01b8015041608247ac835f0f6a1e4c0c88505006a1b34411403781ba138428d859925f20ba41bb8043014a10ec1e18037232a3d6c0b9405b804e00242fb805b0af201d403b825f039a009c43080d106824de203bc009004e016c03a85f70af2073445d40759ae207b4654905480b7026c067403ba3ce3c8c49b40278012009c02d803b00ea24bc93f8a3e80eb00ec03a80090a36272c669403b80b600ec00492150e3e3b840138077011a070c156809103ba2512048c0270012070c4d985a10136254c9af8090811b00240138ee31062023493f89450136254a046ca9f01362bba03bc009242a1c94320871f1dc21a2405881bd030a4dfc140407580b6) (ReplayFast.packedGroup 6 0x39f48304005805e002c00c8007002e00e449a8a47000a0082003c031006e14ac0e6802f04b6002c00e8019002215ec01084af097600cc0e285091bae28342308d07000e0c02019c52b001615ec498892509a6130402c4031805e002c00e8019124e00840028a1b00f2005a017c017004e01140178017001e010c2848040801f00d4005c021001601d400740238366003a00ec051001d0066019800e802300ec010804b0017018400b400781aa051c2cd8105114a008a001c00f003212f40054001801e032c03a80070002008401b8259003a000c008401d80fa005a008c1cd055a341a001c4bd00050006010800f0196001c02380110032070c14086970df6005c02e8001006e0734683801b22d601ca003c007003a3594095401d84ae0074018823300e200ee01c8016806300ec8af401d801e1d2403a8019039a40ac2cc803b00b6360c69680ad03fe007403f8052801f003c0104007800e0304023400f801e015400b400f802e013c0108057006a07341d5806f006e00c4007808900f6440c045804d1952119c041404f8062005c040802100ae00d4027808a80f7073401b820d00f6373a027c04f0982141a045c1cd006e003c04580731b9e37e488d8064811700dc00784d30036373c0e289b08063012c03f8030801f003c02b8020801f005c01a81cd0212003a044d11522c63fca026d0950e5e039c124804d036a02ec30c8030810b013c28540839c9e1894721408180de008203fc04f0041001e003817a80030284000401b800e006a03ec1bb000101ee0038db280f30a8c0004077800e067203ac007153501ce0038cea80e3001c309406f9b6e0002036ca37000101ae003870880d3001c49c4065800e2982031cd87000101863e5800080bf2e7c000405da582000202dd13b000101666be800080af18540004055890e0002029c60d000101463048000809f18bc000404d8be60002025c5f10001011e003810c808b001c4f54043800e27a2020c00713dd00f60038b38807715bc00040398ae6000201bc00704bd00d62ba80008067182c00040318c220002017c007124100b600389668057001c4ae4029800e2cf2013c15f000100960038056803f001c024810c8033001c15e401584e2004e0c084af0145004600384bd1129003e003819d0435002600381cd0212067412f8dd68007002c0018a1f0002001c543800917aa05645ec82fd13290026000826b225a01ac5ec40038016003c4e0800f001200440038001021a0bdc0bf80db0fbe42dc26686b90d761bdc350909f050e16f40ef8a1b2582000c00940118002001c08682f7001e002c50c8159007e286a007c00f000e46d4086400f8002001c005810d001e2a040ac8a830b4206e449e400f800e002c08681311279002e003800b143e04340bf88990966000e003810d04b644bc35e864124d220ac2cf80031435002e0058007021a05fc12d912f0d721a24770808701f6263a005c00100c60082004c001004200240318001000e2ef40868a7b05ee00fc0ac812880132c54003810d142605fc05f878b1311001e0208000800b00048b586f70e1a1bf435f862f25d1000601480010132001c1758021097618cc06a80b0800300a40008007000a00440104005800e0024003802d000e0bac0058021001e02140c984e105b61adc8358673000a1a44049801f01f2320c73e8647098216e48e5400b800e040c11c8007000a039407c8021001e0064670919f010e151c17782f905f619e43868647049a16cc0fd85b7055602ca003c029000e03e400580270016001c05a400b8016043400380148017001c0058001056a003e01e84bb00a9002e01b8007801e001c0528099007600c4257810f1452056a003c00f000e09b4005802b004a023404480eb095e04147ec905b006607f42cf85e723124c4a012c02b0016003c1eb812503863c8c34b86911dc21a3473e8f170d7200945d484af020a3f6482d806d03fa167c2f3821f04323f4c313805904a20bec268804c8057002c007826d00ee016c0418259095e041482d859f0b6633c43864025801e016c0868ba90119003e003803d000e010c04e8061018a0094029800f01d2168414b80050a360964489870d095e1a2408280350439003e0128053000e03140218259013a070c110868f0e2a003a012c007018a010c12c809d004a1ad4007c4af001e16ca012c59b00c203a42d08297000a146c1178c8b095e0412003c59b000d008e08283fe802b12ec055400f8b3e000a006c1df051100060008599000f003c25780068003008400580150b36000417486190326011c04d80190056148400685cd04ee371401191730cb60e9a011c19305d213dc6b482d70ce6007a006c0150b36008c04d80190a421864000804703260034012802f22e6403c1618b4e805f0e9c70b842d1ef6165c16c8646805700e42854023802a166c03a84b10001005606c800a801b003406c8001002a0012006c001000a00340118015003f064c6f7880322e50056174802f002a12c400f80aa80470ba4022401589620402006c2e905c60b7c12193370002333401184fb031613fc214800d177e03c2006c2e905be0b8c12180010c32333401181930632098c27d822724b6003400a80af019900562c2858305d24cdc017808f002a03a414c85a10235008e08890c280030ba4051800f0046)) (q (ReplayFast.packedGroup 4 0x1b2003c003000a071c29986fd0d36019c02340038002004401e4001801a0004007800d000e000c445400d801a001c009800f136d004e0068077006e002c00380050386003c0e68bd50052030c017400d801e00ac002801d001a16842f28007002a37e44a291bd04aa294c08f82ef005a09f41348012805b16843614015805600340038005005a0bbc17980730186002c01b81cd000a00bc0e180151f2d00be140806d1dc21ae407f8324805b16842f2811f0c521cd439b8ee10de6030c13f82810b7a46ba015c00f001a16840038005005a0194061831e803b1684003800504d6077c2b3801d05fa00b200ec00505fa01fc002803f0b4209ac0ef8567050600340349227097600aa006c5a1000a011c00e826b05ee003200ec031008e00bc019894d0016006400e403380fe0342018ca5f008d00be0038005005e00c402385a1000a070c49e825b023e0bbc17984b101ea2532018c0470b4217948de800f131e2a0456a825504e200c408f402f9716003e0078016800f001c023802f0b42001414791da806312c4079402f800a001c289852b132a0084973801701fa0154004400781de00160028007002e003c0138a3e800f002c0038035002d001e0058019005e00840028a43000e24ba00ec021000f09542f285a110560744385817d010a) (ReplayFast.packedGroup 3 0x5c01380010042000c00b800f00aa011c5e88005003e021c21786b902ae018a001c0010252005c007802100aa000423b80050006030c004800700be018c21784bb00922eaa003c017001e00840038003000a0154000817d252e002c1788fd50286050401b8b7b212a008c6068cc512a9002e01b80170042015412d8d1e8013005c00280c308ee008402a80cb001200940358d1f0e5607e48458d0c8013005c010800100be23b2003c001001e001c00580190011001e0078c19001e001400180870d7203fc89740038016000c0238001000a071c0038017007200dc0e6801b08be))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27648 : (runProg 6 (evenMask 217) (s27648,get4 s27648 0) p27648).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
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
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h4 h12 h20 h28 h30 h46 h52 h56 h64 h68 h76 h84 h86 h90 h106 h107 h117 h120 h127
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u20 (R u12 (R u4 Z155 4) 12) 20)
  have u8 := (R u20 (R u12 (R u4 Z158 4) 12) 20)
  have u36 := (R u20 (R u12 (R u4 Z161 4) 12) 20)
  have u7 := Z300
  have u71 := Z301
  have u110 := (R u46 Z2348 46)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s27648 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z4450,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1044,(R (R (R Z5362 u36 36) u90 90) u127 127),Z1044,Z1044⟩,⟨(R Z1975 u110 110),Z5823,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3105,(R Z7588 u28 28),Z3105,Z3105⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4925 u36 36) u86 86),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5467 u106 106),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u12 Z2255 12),(R Z6702 u52 52),(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3519⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R Z5024 u107 107),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨Z1579,(R Z5593 u36 36),Z1579,Z1579⟩,⟨Z2490,(R Z7080 u52 52),Z2490,Z2490⟩,Z3787⟩,⟨⟨(R u12 Z771 12),(R Z5261 u86 86),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R Z1760 u106 106),(R Z5700 u36 36),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u117 Z2746 117),(R (R Z7255 u28 28) u52 52),(R u117 Z2746 117),(R u117 Z2746 117)⟩,(R Z4210 u86 86)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4506 u36 36),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5382 u90 90) u107 107),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u71 Z2013 71),Z6058,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z3208 126),Z7639,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4945 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1378,(R Z5498 u127 127),Z1378,Z1378⟩,⟨Z2339,(R Z6899 u52 52),Z2339,Z2339⟩,Z3575⟩,⟨⟨Z649,(R (R Z5195 u86 86) u90 90),Z649,Z649⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5619 u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7126 u52 52),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3860⟩,⟨⟨(R Z810 u76 76),(R Z5285 u86 86),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z1817 u107 107),(R Z5731 u127 127),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u56 Z2830 56),Z7407,(R u56 Z2830 56),(R u56 Z2830 56)⟩,(R Z4260 u90 90)⟩⟩,⟨⟨⟨Z194,(R Z4583 u106 106),Z194,Z194⟩,⟨(R u71 Z1167 71),(R Z5406 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2074,Z6190,Z2074,Z2074⟩,⟨Z3335,(R Z7732 u52 52),Z3335,Z3335⟩⟩,⟨⟨(R u12 Z453 12),Z4971,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5530 u36 36),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2401,Z6947,Z2401,Z2401⟩,Z3620⟩,⟨⟨Z689,(R Z5214 u86 86),Z689,Z689⟩,⟨Z1650,(R Z5652 u127 127),Z1650,Z1650⟩,⟨Z2610,(R Z7168 u52 52),Z2610,Z2610⟩,(R Z4054 u86 86)⟩,⟨⟨Z873,(R (R Z5317 u90 90) u106 106),Z873,Z873⟩,⟨(R Z1894 u53 53),(R Z5762 u106 106),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u121 Z2949 121),(R Z7491 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4311 u90 90) u127 127)⟩⟩,⟨⟨⟨Z288,Z4654,Z288,Z288⟩,⟨(R (R (R Z1231 u84 84) u86 86) u120 120),Z5441,(R (R (R Z1231 u84 84) u86 86) u120 120),(R (R (R Z1231 u84 84) u86 86) u120 120)⟩,⟨(R u46 Z2149 46),Z6406,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨Z3425,(R Z7832 u52 52),Z3425,Z3425⟩⟩,⟨⟨Z531,(R Z5000 u36 36),Z531,Z531⟩,⟨(R Z1497 u125 125),Z5560,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R Z2452 u107 107) u127 127),Z7038,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3696⟩,⟨⟨(R u7 Z720 7),(R (R Z5238 u86 86) u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1698 65),(R (R Z5672 u36 36) u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2658,Z7216,Z2658,Z2658⟩,(R Z4086 u107 107)⟩,⟨⟨(R Z943 u3 3),(R (R Z5340 u36 36) u90 90),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R u46 Z1935 46),(R Z5794 u107 107),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u57 Z3021 57),(R Z7525 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4386 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4466 u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u117 Z1064 117),(R Z5366 u90 90),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u7 Z1984 7),(R Z5831 u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3115,(R Z7592 u28 28),Z3115,Z3115⟩⟩,⟨⟨(R u71 Z330 71),(R Z4930 u86 86),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1363 u28 28),(R Z5475 u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2289 u106 106) u107 107),Z6887,(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,Z3528⟩,⟨⟨Z623,Z5034,Z623,Z623⟩,⟨Z1584,(R Z5599 u107 107),Z1584,Z1584⟩,⟨(R Z2502 u110 110),(R Z7085 u28 28),(R Z2502 u110 110),(R Z2502 u110 110)⟩,Z3825⟩,⟨⟨Z787,(R (R (R Z5268 u86 86) u106 106) u107 107),Z787,Z787⟩,⟨(R Z1764 u106 106),(R Z5710 u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u117 Z2758 117),Z7284,(R u117 Z2758 117),(R u117 Z2758 117)⟩,(R Z4226 u86 86)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4531,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1137 7),(R (R Z5388 u90 90) u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2021 71),Z6126,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7689 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4951 u90 90) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1385,Z5510,Z1385,Z1385⟩,⟨(R (R Z2346 u110 110) u125 125),Z6906,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3593⟩,⟨⟨(R u46 Z659 46),(R (R (R Z5199 u86 86) u90 90) u107 107),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1634,Z5625,Z1634,Z1634⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7131 u28 28),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3864⟩,⟨⟨(R u65 Z840 65),(R (R Z5291 u86 86) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1849,(R Z5737 u127 127),Z1849,Z1849⟩,⟨(R u117 Z2863 117),Z7419,(R u117 Z2863 117),(R u117 Z2863 117)⟩,(R Z4271 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4594 u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1174 71),(R (R Z5417 u90 90) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2081 u120 120),Z6306,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3372,(R (R Z7739 u28 28) u52 52),Z3372,Z3372⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R Z4979 u36 36),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨Z1447,Z5535,Z1447,Z1447⟩,⟨Z2408,Z6959,Z2408,Z2408⟩,Z3644⟩,⟨⟨(R Z700 u110 110),(R Z5222 u86 86),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1654,(R Z5656 u36 36),Z1654,Z1654⟩,⟨Z2632,Z7191,Z2632,Z2632⟩,(R Z4060 u90 90)⟩,⟨⟨Z882,(R Z5321 u90 90),Z882,Z882⟩,⟨Z1902,(R Z5768 u106 106),Z1902,Z1902⟩,⟨(R u121 Z2955 121),(R Z7502 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4332 u106 106)⟩⟩,⟨⟨⟨(R Z296 u86 86),Z4675,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1235,(R Z5446 u36 36),Z1235,Z1235⟩,⟨Z2196,(R Z6494 u28 28),Z2196,Z2196⟩,⟨Z3443,(R Z7852 u52 52),Z3443,Z3443⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z5005,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u126 Z1536 126),Z5567,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u46 Z2458 46),Z7042,(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3716⟩,⟨⟨(R u71 Z733 71),(R Z5242 u86 86),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1704 65),(R (R Z5678 u36 36) u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2663,(R Z7225 u52 52),Z2663,Z2663⟩,Z4103⟩,⟨⟨(R Z964 u84 84),(R Z5346 u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1951,(R Z5800 u107 107),Z1951,Z1951⟩,⟨(R u57 Z3031 57),(R Z7544 u52 52),(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4403⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4475 u36 36) u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1079,(R (R Z5372 u90 90) u127 127),Z1079,Z1079⟩,⟨(R u7 Z1992 7),Z5845,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3120,(R Z7596 u28 28),Z3120,Z3120⟩⟩,⟨⟨(R u71 Z362 71),(R Z4937 u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1368,Z5481,Z1368,Z1368⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z6891 u28 28),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,Z3563⟩,⟨⟨Z629,Z5040,Z629,Z629⟩,⟨Z1600,(R (R Z5608 u106 106) u107 107),Z1600,Z1600⟩,⟨Z2507,Z7096,Z2507,Z2507⟩,Z3829⟩,⟨⟨Z799,(R (R Z5272 u86 86) u106 106),Z799,Z799⟩,⟨(R (R Z1790 u3 3) u36 36),(R (R Z5716 u106 106) u127 127),(R (R Z1790 u3 3) u36 36),(R (R Z1790 u3 3) u36 36)⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z7290 u52 52),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩,(R Z4235 u86 86)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4556 u106 106) u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1145 7),(R Z5392 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u56 Z2044 56),Z6150,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u126 Z3303 126),(R Z7694 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4957 u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1389,Z5519,Z1389,Z1389⟩,⟨(R u62 (R u46 Z2356 46) 62),Z6921,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z3610⟩,⟨⟨(R u46 Z667 46),(R (R Z5203 u86 86) u90 90),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1639,Z5632,Z1639,Z1639⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z7135 u28 28) u52 52),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3880⟩,⟨⟨(R u65 Z849 65),(R (R Z5297 u86 86) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1858,Z5745,Z1858,Z1858⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),Z7440,(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩,(R (R Z4278 u90 90) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4614 u107 107),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u56 Z1186 56),Z5424,(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨(R u57 Z2089 57),Z6350,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3378,(R Z7760 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),Z4983,(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5543 u106 106),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2418,(R Z6982 u28 28),Z2418,Z2418⟩,Z3661⟩,⟨⟨(R Z704 u110 110),(R Z5228 u86 86),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1658,(R (R Z5662 u36 36) u127 127),Z1658,Z1658⟩,⟨Z2640,Z7199,Z2640,Z2640⟩,Z4068⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5329 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u117 Z1911 117),(R Z5774 u106 106),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u121 Z2962 121),Z7514,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4351⟩⟩,⟨⟨⟨(R (R u7 (R Z317 u3 3) 7) u8 8),(R Z4706 u127 127),(R (R u7 (R Z317 u3 3) 7) u8 8),(R (R u7 (R Z317 u3 3) 7) u8 8)⟩,⟨(R u121 Z1274 121),(R (R Z5453 u36 36) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2242,Z6514,Z2242,Z2242⟩,Z3500⟩,⟨⟨(R u12 Z550 12),(R Z5011 u127 127),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1554,(R Z5576 u127 127),Z1554,Z1554⟩,⟨(R u46 Z2465 46),Z7050,(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3757⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5248 u36 36) u86 86) u106 106),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1739,(R Z5682 u36 36),Z1739,Z1739⟩,⟨Z2695,Z7241,Z2695,Z2695⟩,(R (R Z4191 u86 86) u90 90)⟩,⟨⟨Z969,(R (R Z5352 u36 36) u90 90),Z969,Z969⟩,⟨Z1957,(R (R Z5806 u107 107) u127 127),Z1957,Z1957⟩,⟨(R u121 Z3046 121),(R Z7564 u52 52),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4424 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4490 u36 36),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5376 u90 90) u106 106),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1997 7),(R Z5856 u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3201 126),(R Z7628 u52 52),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4941 u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1374,Z5488,Z1374,Z1374⟩,⟨Z2310,Z6895,Z2310,Z2310⟩,Z3569⟩,⟨⟨Z641,Z5049,Z641,Z641⟩,⟨(R Z1604 u127 127),(R Z5612 u106 106),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u121 Z2535 121),Z7107,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3835⟩,⟨⟨(R Z806 u76 76),(R (R Z5279 u86 86) u107 107),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R Z1813 u107 107),(R (R Z5724 u107 107) u127 127),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u126 (R u117 Z2803 117) 126),(R (R Z7360 u28 28) u52 52),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩,(R (R Z4251 u86 86) u127 127)⟩⟩,⟨⟨⟨(R Z87 u68 68),(R Z4567 u106 106),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u71 Z1158 71),(R Z5398 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2061,Z6166,Z2061,Z2061⟩,⟨Z3320,Z7717,Z3320,Z3320⟩⟩,⟨⟨(R u65 Z431 65),(R Z4965 u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1393,(R Z5524 u36 36),Z1393,Z1393⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6929,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3615⟩,⟨⟨Z681,(R Z5209 u86 86),Z681,Z681⟩,⟨Z1643,Z5638,Z1643,Z1643⟩,⟨Z2599,Z7155,Z2599,Z2599⟩,Z3884⟩,⟨⟨(R u65 Z856 65),(R Z5305 u86 86),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1868 u68 68),(R (R Z5756 u106 106) u107 107),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R u57 Z2939 57),(R (R Z7451 u28 28) u52 52),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4295 u90 90)⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u8 8),Z4643,(R (R Z269 u2 2) u8 8),(R (R Z269 u2 2) u8 8)⟩,⟨(R u56 Z1197 56),(R Z5433 u106 106),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u121 Z2126 121),Z6382,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3385,(R (R Z7766 u28 28) u52 52),Z3385,Z3385⟩⟩,⟨⟨(R u12 Z500 12),(R (R Z4993 u36 36) u107 107),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1487,(R Z5549 u106 106),Z1487,Z1487⟩,⟨Z2431,Z7010,Z2431,Z2431⟩,Z3670⟩,⟨⟨(R u7 Z713 7),(R (R Z5234 u86 86) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1689 65),(R (R Z5666 u36 36) u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2645,Z7204,Z2645,Z2645⟩,Z4079⟩,⟨⟨(R u20 Z919 20),(R Z5333 u90 90),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1925,(R (R Z5782 u106 106) u127 127),Z1925,Z1925⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7519,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4380⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R Z4921 u86 86) u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1280 121),Z5462,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2248,(R Z6554 u28 28),Z2248,Z2248⟩,Z3509⟩,⟨⟨(R u12 (R u4 Z557 4) 12),(R Z5016 u106 106),(R u12 (R u4 Z557 4) 12),(R u12 (R u4 Z557 4) 12)⟩,⟨Z1566,(R (R Z5588 u36 36) u106 106),Z1566,Z1566⟩,⟨Z2486,Z7069,Z2486,Z2486⟩,Z3778⟩,⟨⟨(R u71 Z749 71),(R (R Z5256 u36 36) u86 86),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1751,(R Z5691 u36 36),Z1751,Z1751⟩,⟨(R (R Z2714 u84 84) u120 120),Z7247,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,(R Z4203 u86 86)⟩,⟨⟨(R u20 (R u4 Z982 4) 20),(R (R Z5356 u36 36) u90 90),(R u20 (R u4 Z982 4) 20),(R u20 (R u4 Z982 4) 20)⟩,⟨Z1969,Z5817,Z1969,Z1969⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7581,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,(R Z4434 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4451,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z1046 u53 53),(R (R Z5363 u90 90) u106 106),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R Z1976 u110 110),Z5826,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z3106,(R Z7589 u28 28),Z3106,Z3106⟩⟩,⟨⟨(R u71 Z327 71),(R Z4926 u86 86),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1341,(R Z5468 u106 106),Z1341,Z1341⟩,⟨(R u12 Z2258 12),Z6884,(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3522⟩,⟨⟨Z599,Z5029,Z599,Z599⟩,⟨Z1580,(R Z5596 u36 36),Z1580,Z1580⟩,⟨Z2498,Z7082,Z2498,Z2498⟩,Z3789⟩,⟨⟨Z774,(R Z5262 u86 86),Z774,Z774⟩,⟨Z1761,(R (R Z5701 u36 36) u127 127),Z1761,Z1761⟩,⟨(R u117 Z2749 117),Z7258,(R u117 Z2749 117),(R u117 Z2749 117)⟩,(R Z4211 u86 86)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4510 u36 36) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1129,(R (R Z5383 u90 90) u107 107),Z1129,Z1129⟩,⟨(R u71 Z2016 71),Z6102,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R (R Z3210 u110 110) u125 125) 126),(R Z7641 u52 52),(R u126 (R (R Z3210 u110 110) u125 125) 126),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4946 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1379,Z5501,Z1379,Z1379⟩,⟨(R (R Z2342 u110 110) u125 125),Z6900,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3579⟩,⟨⟨Z651,(R (R (R Z5196 u36 36) u86 86) u90 90),Z651,Z651⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5620 u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2547 121),(R Z7128 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3861⟩,⟨⟨(R u1 Z814 1),(R Z5286 u86 86),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1845,Z5732,Z1845,Z1845⟩,⟨(R u56 Z2833 56),(R Z7409 u52 52),(R u56 Z2833 56),(R u56 Z2833 56)⟩,(R Z4262 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4586 u106 106) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1169 71),(R (R Z5407 u90 90) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2077 u120 120),(R Z6194 u28 28),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3337,(R Z7734 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u12 Z456 12),Z4972,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5531 u36 36) u127 127),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2402,Z6948,Z2402,Z2402⟩,Z3632⟩,⟨⟨Z690,(R Z5215 u86 86),Z690,Z690⟩,⟨Z1651,(R (R Z5653 u36 36) u106 106),Z1651,Z1651⟩,⟨Z2611,(R Z7170 u52 52),Z2611,Z2611⟩,(R Z4055 u86 86)⟩,⟨⟨(R u20 Z875 20),(R (R Z5318 u90 90) u107 107),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R Z1895 u53 53),(R Z5763 u106 106),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u121 Z2951 121),Z7494,(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4318⟩⟩,⟨⟨⟨Z291,Z4655,Z291,Z291⟩,⟨(R (R Z1232 u86 86) u120 120),(R Z5443 u36 36),(R (R Z1232 u86 86) u120 120),(R (R Z1232 u86 86) u120 120)⟩,⟨(R u46 Z2154 46),(R Z6410 u28 28),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3427,Z7843,Z3427,Z3427⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z5001 u36 36) u127 127),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1498 u125 125),Z5564,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R Z2453 u107 107) u127 127),Z7039,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3708⟩,⟨⟨(R u7 Z722 7),(R Z5239 u86 86),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1700 65),(R (R Z5673 u36 36) u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2660,(R Z7217 u28 28),Z2660,Z2660⟩,(R Z4088 u107 107)⟩,⟨⟨Z954,(R (R Z5342 u90 90) u106 106),Z954,Z954⟩,⟨Z1937,(R (R Z5795 u107 107) u127 127),Z1937,Z1937⟩,⟨(R u57 Z3022 57),(R Z7527 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4391⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),(R Z4467 u127 127),(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,⟨(R u117 Z1067 117),(R Z5367 u90 90),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u7 Z1986 7),(R Z5837 u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3117,(R Z7593 u28 28),Z3117,Z3117⟩⟩,⟨⟨(R u71 Z331 71),(R Z4931 u86 86),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1364 u28 28),(R Z5476 u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),Z6888,(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,Z3530⟩,⟨⟨Z625,(R Z5035 u127 127),Z625,Z625⟩,⟨Z1585,Z5600,Z1585,Z1585⟩,⟨(R Z2503 u110 110),Z7088,(R Z2503 u110 110),(R Z2503 u110 110)⟩,Z3826⟩,⟨⟨Z788,(R (R Z5269 u86 86) u106 106),Z788,Z788⟩,⟨Z1779,(R Z5711 u106 106),Z1779,Z1779⟩,⟨(R u117 Z2761 117),Z7287,(R u117 Z2761 117),(R u117 Z2761 117)⟩,(R Z4230 u86 86)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4535,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u7 Z1139 7),(R (R (R Z5389 u90 90) u107 107) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2022 71),(R Z6130 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7690 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4954 u36 36),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1386,(R Z5511 u106 106),Z1386,Z1386⟩,⟨(R Z2347 u125 125),Z6911,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3594⟩,⟨⟨(R u46 Z661 46),(R (R Z5200 u86 86) u90 90),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨Z1635,Z5626,Z1635,Z1635⟩,⟨Z2560,(R Z7132 u28 28),Z2560,Z2560⟩,Z3866⟩,⟨⟨(R u65 Z843 65),(R Z5292 u86 86),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1850,Z5738,Z1850,Z1850⟩,⟨(R u117 Z2864 117),Z7420,(R u117 Z2864 117),(R u117 Z2864 117)⟩,(R (R Z4274 u90 90) u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4598 u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1175 71),(R Z5419 u36 36),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2082 u120 120),(R Z6310 u28 28),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3373,(R Z7740 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),Z4980,(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨Z1461,Z5536,Z1461,Z1461⟩,⟨Z2412,(R Z6961 u28 28),Z2412,Z2412⟩,Z3645⟩,⟨⟨(R Z701 u110 110),(R (R Z5223 u36 36) u86 86),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1655,(R Z5657 u36 36),Z1655,Z1655⟩,⟨(R Z2634 u52 52),(R Z7192 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z4062⟩,⟨⟨(R (R (R Z911 u84 84) u86 86) u90 90),(R Z5325 u90 90),(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨(R u117 Z1903 117),(R Z5769 u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u121 Z2956 121),Z7508,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4334 u107 107)⟩⟩,⟨⟨⟨(R Z297 u86 86),Z4686,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R u57 Z1239 57),(R Z5448 u36 36),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2198,Z6498,Z2198,Z2198⟩,Z3446⟩,⟨⟨(R Z545 u107 107),Z5006,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u126 Z1542 126),Z5570,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2459,(R Z7043 u28 28),Z2459,Z2459⟩,Z3753⟩,⟨⟨(R u71 Z736 71),(R Z5245 u86 86),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1712,(R (R (R Z5679 u36 36) u107 107) u127 127),Z1712,Z1712⟩,⟨Z2664,Z7227,Z2664,Z2664⟩,Z4115⟩,⟨⟨(R Z966 u84 84),(R Z5347 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1953,(R (R Z5801 u107 107) u127 127),Z1953,Z1953⟩,⟨(R u57 Z3032 57),(R Z7550 u52 52),(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4478 u36 36) u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1082,(R (R (R Z5373 u90 90) u106 106) u107 107),Z1082,Z1082⟩,⟨(R u7 Z1993 7),(R Z5846 u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3121,Z7614,Z3121,Z3121⟩⟩,⟨⟨(R u71 Z363 71),(R Z4938 u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1369,Z5482,Z1369,Z1369⟩,⟨(R (R Z2294 u76 76) u106 106),Z6892,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,Z3564⟩,⟨⟨Z631,(R Z5041 u127 127),Z631,Z631⟩,⟨(R Z1601 u127 127),(R Z5609 u106 106),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u57 Z2509 57),(R Z7097 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3830⟩,⟨⟨Z800,(R (R Z5275 u86 86) u106 106),Z800,Z800⟩,⟨(R Z1791 u3 3),(R Z5718 u107 107),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z7292 u52 52),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩,(R Z4246 u86 86)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4559 u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1146 7),(R Z5395 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2052 u8 8) u36 36),Z6154,(R (R Z2052 u8 8) u36 36),(R (R Z2052 u8 8) u36 36)⟩,⟨(R u126 Z3306 126),(R (R Z7695 u28 28) u52 52),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4958,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1390,(R Z5521 u36 36),Z1390,Z1390⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6923,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3611⟩,⟨⟨(R u46 Z670 46),(R (R Z5206 u86 86) u90 90),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1640,Z5633,Z1640,Z1640⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z7136 u28 28),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3881⟩,⟨⟨(R u65 Z851 65),(R Z5298 u86 86),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1861,(R Z5752 u127 127),Z1861,Z1861⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R Z7446 u28 28),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩,(R Z4286 u90 90)⟩⟩,⟨⟨⟨Z247,(R (R Z4618 u107 107) u127 127),Z247,Z247⟩,⟨(R u56 (R u20 Z1189 20) 56),Z5425,(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨(R u57 Z2091 57),Z6354,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3380,(R (R Z7761 u28 28) u52 52),Z3380,Z3380⟩⟩,⟨⟨Z493,Z4984,Z493,Z493⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5544 u106 106),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2420,Z6988,Z2420,Z2420⟩,Z3663⟩,⟨⟨Z705,(R Z5229 u86 86),Z705,Z705⟩,⟨(R u1 Z1663 1),(R (R (R Z5663 u36 36) u106 106) u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2642,(R Z7200 u52 52),Z2642,Z2642⟩,Z4071⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R (R Z5330 u90 90) u106 106),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R u117 Z1914 117),(R Z5777 u106 106),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 Z2963 121),Z7515,(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4364⟩⟩,⟨⟨⟨(R u71 Z318 71),(R Z4707 u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1276 121),(R Z5454 u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2243,Z6518,Z2243,Z2243⟩,Z3501⟩,⟨⟨(R u12 (R u4 Z551 4) 12),(R Z5013 u106 106),(R u12 (R u4 Z551 4) 12),(R u12 (R u4 Z551 4) 12)⟩,⟨Z1557,Z5579,Z1557,Z1557⟩,⟨(R u46 Z2467 46),(R Z7051 u52 52),(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3763⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5249 u36 36) u86 86) u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1741,(R Z5685 u36 36),Z1741,Z1741⟩,⟨Z2700,Z7244,Z2700,Z2700⟩,(R Z4195 u86 86)⟩,⟨⟨(R u20 Z971 20),(R (R (R Z5353 u36 36) u90 90) u106 106),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1960,(R Z5809 u107 107),Z1960,Z1960⟩,⟨(R u121 Z3048 121),(R Z7566 u52 52),(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4492 u36 36),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1099 u54 54),(R (R Z5377 u90 90) u106 106),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u71 Z2007 71),(R Z5862 u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z3203 126),Z7629,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4942 u90 90) u106 106),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1375,Z5492,Z1375,Z1375⟩,⟨Z2332,Z6896,Z2332,Z2332⟩,Z3570⟩,⟨⟨Z644,(R Z5056 u127 127),Z644,Z644⟩,⟨(R Z1605 u127 127),(R Z5615 u106 106),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7108 u28 28),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3854⟩,⟨⟨(R Z807 u76 76),(R (R Z5280 u86 86) u107 107),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1814,Z5725,Z1814,Z1814⟩,⟨(R u126 (R u117 Z2806 117) 126),Z7398,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩,(R Z4254 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4570 u106 106),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1161 71),(R Z5401 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2067,Z6174,Z2067,Z2067⟩,⟨Z3326,(R Z7728 u52 52),Z3326,Z3326⟩⟩,⟨⟨Z436,(R Z4967 u36 36),Z436,Z436⟩,⟨Z1427,(R Z5525 u36 36),Z1427,Z1427⟩,⟨(R u62 (R u46 Z2365 46) 62),(R Z6930 u52 52),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,Z3616⟩,⟨⟨Z683,(R (R Z5210 u36 36) u86 86),Z683,Z683⟩,⟨Z1644,Z5641,Z1644,Z1644⟩,⟨Z2602,(R Z7156 u52 52),Z2602,Z2602⟩,Z3886⟩,⟨⟨Z859,(R (R Z5312 u86 86) u127 127),Z859,Z859⟩,⟨(R Z1869 u68 68),(R (R Z5759 u106 106) u107 107),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R u57 Z2941 57),Z7457,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4306 u90 90)⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u8 8),Z4644,(R (R Z270 u2 2) u8 8),(R (R Z270 u2 2) u8 8)⟩,⟨(R u56 (R u20 Z1200 20) 56),Z5435,(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R u121 Z2128 121),Z6386,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3386,(R Z7792 u52 52),Z3386,Z3386⟩⟩,⟨⟨(R u12 Z503 12),(R Z4994 u36 36),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1490,(R (R Z5550 u106 106) u127 127),Z1490,Z1490⟩,⟨(R (R Z2448 u107 107) u127 127),Z7022,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,Z3689⟩,⟨⟨(R u7 Z714 7),(R (R Z5235 u36 36) u86 86),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1692 65),(R (R Z5667 u36 36) u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2646,(R Z7205 u28 28),Z2646,Z2646⟩,(R Z4082 u106 106)⟩,⟨⟨(R u20 Z921 20),(R Z5334 u90 90),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨(R u46 Z1926 46),(R (R Z5788 u106 106) u127 127),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨Z3018,(R Z7520 u52 52),Z3018,Z3018⟩,(R Z4382 u106 106)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z4922 u86 86),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1282 u90 90),(R (R Z5464 u106 106) u107 107),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u12 Z2249 12),(R (R Z6562 u28 28) u52 52),(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3510⟩,⟨⟨(R u12 Z559 12),(R Z5019 u106 106),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1569,(R (R Z5589 u36 36) u107 107),Z1569,Z1569⟩,⟨Z2487,(R Z7072 u28 28),Z2487,Z2487⟩,Z3780⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5257 u36 36) u86 86) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1754,(R (R Z5692 u36 36) u127 127),Z1754,Z1754⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z7250 u28 28),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,(R Z4204 u86 86)⟩,⟨⟨(R (R (R u20 Z992 20) u28 28) u52 52),(R (R Z5357 u36 36) u90 90),(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨(R Z1971 u110 110),Z5818,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7584,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,(R Z4435 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4462,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1049 u53 53),(R (R Z5364 u90 90) u107 107),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1977,(R Z5827 u127 127),Z1977,Z1977⟩,⟨Z3107,(R Z7590 u28 28),Z3107,Z3107⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4927 u86 86) u106 106),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1358,(R Z5471 u106 106),Z1358,Z1358⟩,⟨(R u12 Z2261 12),Z6885,(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3524⟩,⟨⟨Z620,Z5030,Z620,Z620⟩,⟨Z1581,(R (R Z5597 u36 36) u127 127),Z1581,Z1581⟩,⟨Z2499,Z7083,Z2499,Z2499⟩,Z3823⟩,⟨⟨(R u12 Z777 12),(R Z5266 u86 86),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R Z1762 u106 106),(R (R Z5707 u36 36) u127 127),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u117 Z2752 117),Z7261,(R u117 Z2752 117),(R u117 Z2752 117)⟩,(R (R Z4215 u86 86) u106 106)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4511 u36 36) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1132 7),(R (R Z5384 u90 90) u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2018 71),Z6110,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3231,(R (R Z7650 u28 28) u52 52),Z3231,Z3231⟩⟩,⟨⟨(R u1 Z398 1),(R Z4947 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1381,(R Z5508 u127 127),Z1381,Z1381⟩,⟨(R (R Z2344 u110 110) u125 125),Z6903,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3589⟩,⟨⟨Z652,(R (R Z5197 u86 86) u90 90),Z652,Z652⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5623 u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2548 121),(R Z7129 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3862⟩,⟨⟨(R u1 Z817 1),(R Z5287 u86 86),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1846,Z5733,Z1846,Z1846⟩,⟨(R u56 Z2834 56),Z7412,(R u56 Z2834 56),(R u56 Z2834 56)⟩,(R Z4263 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4587 u106 106) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1171 71),(R Z5410 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2079 u120 120),(R Z6226 u52 52),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3339,(R Z7736 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z459,Z4977,Z459,Z459⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5532 u106 106),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2404,Z6955,Z2404,Z2404⟩,Z3635⟩,⟨⟨Z692,(R Z5216 u86 86),Z692,Z692⟩,⟨Z1652,(R (R Z5654 u36 36) u107 107),Z1652,Z1652⟩,⟨Z2612,Z7188,Z2612,Z2612⟩,(R Z4058 u90 90)⟩,⟨⟨(R u20 Z877 20),(R Z5319 u90 90),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R Z1897 u53 53),(R Z5766 u106 106),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u121 Z2952 121),Z7497,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4322 u36 36)⟩⟩,⟨⟨⟨(R Z294 u86 86),Z4666,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5444 u36 36) u106 106),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R Z2160 u58 58),(R Z6442 u52 52),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3430,(R Z7849 u52 52),Z3430,Z3430⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z5002 u106 106),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R Z1499 u125 125),(R Z5565 u127 127),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2454,Z7040,Z2454,Z2454⟩,Z3713⟩,⟨⟨(R u7 Z723 7),(R Z5240 u86 86),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1701 65),(R (R Z5674 u36 36) u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2661,Z7223,Z2661,Z2661⟩,Z4092⟩,⟨⟨Z958,(R (R Z5343 u90 90) u107 107),Z958,Z958⟩,⟨(R u46 Z1939 46),(R Z5796 u107 107),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u57 Z3029 57),(R (R Z7529 u28 28) u52 52),(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4394⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4471 u36 36),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1070 u86 86),(R Z5368 u90 90),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u7 Z1987 7),Z5841,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3118,(R Z7594 u28 28),Z3118,Z3118⟩⟩,⟨⟨(R u71 Z332 71),(R Z4935 u86 86),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1365 u28 28),(R Z5479 u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),Z6889,(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,Z3531⟩,⟨⟨Z626,Z5036,Z626,Z626⟩,⟨Z1590,Z5601,Z1590,Z1590⟩,⟨(R Z2504 u110 110),Z7091,(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3827⟩,⟨⟨Z794,(R (R Z5270 u86 86) u106 106),Z794,Z794⟩,⟨(R (R Z1787 u3 3) u36 36),(R Z5712 u106 106),(R (R Z1787 u3 3) u36 36),(R (R Z1787 u3 3) u36 36)⟩,⟨(R u117 Z2764 117),(R Z7288 u52 52),(R u117 Z2764 117),(R u117 Z2764 117)⟩,(R Z4231 u86 86)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4547,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1141 7),(R Z5390 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2023 71),Z6134,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7692 u28 28),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),Z4955,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1387,Z5514,Z1387,Z1387⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6919,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3596⟩,⟨⟨Z663,(R (R Z5201 u86 86) u90 90),Z663,Z663⟩,⟨Z1637,Z5627,Z1637,Z1637⟩,⟨Z2570,(R Z7133 u28 28),Z2570,Z2570⟩,Z3868⟩,⟨⟨(R u65 Z845 65),(R Z5293 u86 86),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1852,Z5741,Z1852,Z1852⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7434 u28 28),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,(R (R Z4275 u90 90) u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4602 u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1182,(R Z5421 u106 106),Z1182,Z1182⟩,⟨Z2083,Z6334,Z2083,Z2083⟩,⟨Z3375,(R Z7751 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R Z4981 u106 106),(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5540,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2413,Z6978,Z2413,Z2413⟩,Z3649⟩,⟨⟨(R Z702 u110 110),(R (R Z5225 u86 86) u106 106),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1656,(R Z5658 u36 36),Z1656,Z1656⟩,⟨(R Z2635 u52 52),Z7193,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z4064⟩,⟨⟨(R (R (R Z912 u84 84) u86 86) u90 90),(R (R Z5326 u90 90) u127 127),(R (R (R Z912 u84 84) u86 86) u90 90),(R (R (R Z912 u84 84) u86 86) u90 90)⟩,⟨(R u117 Z1905 117),(R Z5772 u106 106),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u121 Z2957 121),(R Z7510 u52 52),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4342⟩⟩,⟨⟨⟨(R Z298 u86 86),Z4687,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R u57 Z1242 57),(R Z5449 u36 36),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2207,Z6502,Z2207,Z2207⟩,Z3449⟩,⟨⟨(R u12 Z547 12),Z5007,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z5571 u127 127),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨Z2461,Z7044,Z2461,Z2461⟩,Z3754⟩,⟨⟨(R u71 Z739 71),(R (R Z5246 u86 86) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1729,(R Z5680 u36 36),Z1729,Z1729⟩,⟨Z2665,(R Z7238 u28 28),Z2665,Z2665⟩,(R Z4118 u127 127)⟩,⟨⟨(R Z967 u84 84),(R Z5350 u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1954,(R Z5802 u107 107),Z1954,Z1954⟩,⟨(R u57 Z3033 57),(R Z7559 u52 52),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4418 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4479 u36 36) u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1088,(R (R Z5374 u90 90) u106 106),Z1088,Z1088⟩,⟨(R u7 Z1995 7),(R Z5852 u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3123,(R Z7625 u52 52),Z3123,Z3123⟩⟩,⟨⟨(R u71 Z364 71),(R Z4939 u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1372,Z5483,Z1372,Z1372⟩,⟨Z2295,Z6893,Z2295,Z2295⟩,Z3566⟩,⟨⟨Z632,Z5045,Z632,Z632⟩,⟨(R Z1602 u127 127),(R Z5610 u106 106),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u57 Z2515 57),Z7103,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3832⟩,⟨⟨Z804,(R (R (R Z5276 u86 86) u106 106) u127 127),Z804,Z804⟩,⟨Z1794,(R Z5719 u107 107),Z1794,Z1794⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z7322 u28 28),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩,(R Z4247 u86 86)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4562 u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1148 7),(R (R Z5396 u90 90) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2057,Z6158,Z2057,Z2057⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7696 u28 28),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z428 65),Z4959,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1391,(R (R Z5522 u36 36) u106 106),Z1391,Z1391⟩,⟨(R u62 (R u46 Z2360 46) 62),Z6925,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,Z3613⟩,⟨⟨Z679,(R (R (R Z5207 u86 86) u90 90) u127 127),Z679,Z679⟩,⟨Z1641,Z5636,Z1641,Z1641⟩,⟨Z2589,Z7141,Z2589,Z2589⟩,Z3882⟩,⟨⟨(R u65 Z853 65),(R Z5301 u86 86),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1866 u68 68),(R (R Z5754 u106 106) u107 107),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R (R u56 (R Z2902 u54 54) 56) u64 64),(R Z7449 u28 28),(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩,(R Z4290 u90 90)⟩⟩,⟨⟨⟨Z267,(R (R Z4619 u107 107) u127 127),Z267,Z267⟩,⟨(R u20 Z1193 20),Z5429,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u57 Z2095 57),Z6358,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3382,(R Z7763 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u12 Z497 12),(R Z4991 u36 36),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1478,(R Z5545 u106 106),Z1478,Z1478⟩,⟨Z2423,(R Z6990 u52 52),Z2423,Z2423⟩,Z3665⟩,⟨⟨(R u7 Z707 7),(R Z5230 u86 86),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1666 1),(R (R Z5664 u36 36) u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2643,Z7202,Z2643,Z2643⟩,(R Z4074 u36 36)⟩,⟨⟨(R (R (R Z916 u84 84) u86 86) u90 90),(R (R Z5331 u90 90) u107 107),(R (R (R Z916 u84 84) u86 86) u90 90),(R (R (R Z916 u84 84) u86 86) u90 90)⟩,⟨Z1919,(R (R Z5778 u106 106) u127 127),Z1919,Z1919⟩,⟨(R (R u121 Z2964 121) u125 125),Z7516,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,(R Z4366 u127 127)⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z4730 u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1277 121),Z5457,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2245,(R Z6526 u52 52),Z2245,Z2245⟩,Z3503⟩,⟨⟨(R u12 Z553 12),(R Z5014 u106 106),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1558,(R Z5586 u127 127),Z1558,Z1558⟩,⟨(R u46 Z2469 46),(R Z7058 u28 28),(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3775⟩,⟨⟨(R u71 Z746 71),(R (R Z5250 u36 36) u86 86),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1744,(R (R Z5686 u36 36) u127 127),Z1744,Z1744⟩,⟨Z2706,Z7245,Z2706,Z2706⟩,(R Z4198 u86 86)⟩,⟨⟨(R u20 (R u4 Z973 4) 20),(R (R (R Z5354 u36 36) u90 90) u107 107),(R u20 (R u4 Z973 4) 20),(R u20 (R u4 Z973 4) 20)⟩,⟨Z1962,(R (R Z5810 u107 107) u127 127),Z1962,Z1962⟩,⟨(R u121 Z3059 121),(R Z7568 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4430 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4494 u36 36),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5380 u90 90) u106 106),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u71 Z2010 71),(R Z5868 u127 127),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z3204 126),(R Z7630 u52 52),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z386 u68 68),(R (R Z4943 u90 90) u107 107),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨Z1376,(R Z5493 u127 127),Z1376,Z1376⟩,⟨Z2334,Z6897,Z2334,Z2334⟩,Z3572⟩,⟨⟨Z646,(R (R Z5193 u86 86) u90 90),Z646,Z646⟩,⟨Z1606,(R (R Z5616 u106 106) u127 127),Z1606,Z1606⟩,⟨(R u121 Z2541 121),(R Z7118 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3858⟩,⟨⟨Z808,(R (R Z5283 u86 86) u107 107),Z808,Z808⟩,⟨(R Z1815 u107 107),Z5726,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u126 Z2815 126),Z7400,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4258 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4571 u106 106),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1163 71),(R (R Z5402 u90 90) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2069,Z6178,Z2069,Z2069⟩,⟨Z3328,Z7729,Z3328,Z3328⟩⟩,⟨⟨Z440,Z4968,Z440,Z440⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5526 u36 36),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u62 (R u46 Z2367 46) 62),Z6931,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,Z3617⟩,⟨⟨Z684,(R (R Z5212 u86 86) u106 106),Z684,Z684⟩,⟨Z1646,(R Z5642 u127 127),Z1646,Z1646⟩,⟨Z2607,Z7159,Z2607,Z2607⟩,Z3915⟩,⟨⟨Z864,(R (R Z5315 u36 36) u90 90),Z864,Z864⟩,⟨(R Z1870 u68 68),(R (R (R Z5760 u106 106) u107 107) u127 127),(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R u57 Z2946 57),Z7483,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4307 u90 90)⟩⟩,⟨⟨⟨Z284,(R Z4646 u127 127),Z284,Z284⟩,⟨(R (R Z1229 u84 84) u86 86),Z5436,(R (R Z1229 u84 84) u86 86),(R (R Z1229 u84 84) u86 86)⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z6394 u52 52),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3388,Z7824,Z3388,Z3388⟩⟩,⟨⟨Z509,(R Z4996 u36 36),Z509,Z509⟩,⟨(R Z1495 u125 125),(R Z5554 u107 107),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R Z2450 u107 107) u127 127),Z7023,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,Z3690⟩,⟨⟨(R u7 Z716 7),(R Z5236 u86 86),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1694 65),(R (R Z5670 u36 36) u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2647,Z7211,Z2647,Z2647⟩,(R Z4083 u106 106)⟩,⟨⟨(R u20 Z924 20),(R Z5338 u90 90),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1928,(R Z5790 u107 107),Z1928,Z1928⟩,⟨(R u57 Z3019 57),(R Z7522 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4383 u106 106)⟩⟩,⟨⟨⟨(R u71 Z324 71),(R Z4923 u86 86),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5465 u106 106),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u12 Z2252 12),(R Z6594 u52 52),(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3512⟩,⟨⟨(R u12 (R u4 Z561 4) 12),(R (R Z5020 u106 106) u127 127),(R u12 (R u4 Z561 4) 12),(R u12 (R u4 Z561 4) 12)⟩,⟨Z1571,(R Z5590 u36 36),Z1571,Z1571⟩,⟨Z2488,Z7073,Z2488,Z2488⟩,Z3783⟩,⟨⟨Z758,(R (R Z5258 u86 86) u106 106),Z758,Z758⟩,⟨Z1757,(R Z5696 u36 36),Z1757,Z1757⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z7253 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,(R (R Z4206 u36 36) u86 86)⟩,⟨⟨Z1023,(R (R Z5358 u36 36) u90 90),Z1023,Z1023⟩,⟨(R Z1972 u110 110),Z5821,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7586 u52 52),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,Z4442⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4463,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u117 Z1062 117),(R Z5365 u90 90),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u7 Z1981 7),Z5830,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3114,(R Z7591 u28 28),Z3114,Z3114⟩⟩,⟨⟨(R u71 Z329 71),(R Z4929 u86 86),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1362 u28 28),(R (R Z5472 u106 106) u127 127),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2285,Z6886,Z2285,Z2285⟩,Z3527⟩,⟨⟨Z621,Z5031,Z621,Z621⟩,⟨Z1582,(R Z5598 u106 106),Z1582,Z1582⟩,⟨(R Z2501 u110 110),Z7084,(R Z2501 u110 110),(R Z2501 u110 110)⟩,Z3824⟩,⟨⟨(R Z782 u8 8),(R (R Z5267 u86 86) u127 127),(R Z782 u8 8),(R Z782 u8 8)⟩,⟨(R Z1763 u106 106),(R Z5709 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u117 Z2755 117),Z7277,(R u117 Z2755 117),(R u117 Z2755 117)⟩,(R Z4223 u86 86)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4515 u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1135 7),(R (R Z5385 u90 90) u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2019 71),Z6114,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7688 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4950 u90 90),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1384,(R Z5509 u36 36),Z1384,Z1384⟩,⟨(R (R Z2345 u110 110) u125 125),Z6905,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3591⟩,⟨⟨Z654,(R (R (R Z5198 u86 86) u90 90) u106 106),Z654,Z654⟩,⟨Z1633,(R (R Z5624 u107 107) u127 127),Z1633,Z1633⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7130 u28 28),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3863⟩,⟨⟨(R u1 Z823 1),(R Z5290 u86 86),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1847,Z5736,Z1847,Z1847⟩,⟨(R Z2851 u53 53),(R Z7413 u28 28),(R Z2851 u53 53),(R Z2851 u53 53)⟩,(R (R Z4266 u36 36) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4590 u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1172 71),(R (R Z5411 u90 90) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2080 u120 120),Z6294,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3341,(R Z7737 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4978 u127 127),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5534,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2407,(R Z6957 u52 52),Z2407,Z2407⟩,Z3642⟩,⟨⟨Z695,(R (R Z5221 u86 86) u127 127),Z695,Z695⟩,⟨Z1653,(R Z5655 u36 36),Z1653,Z1653⟩,⟨Z2613,Z7189,Z2613,Z2613⟩,(R Z4059 u90 90)⟩,⟨⟨(R u20 Z879 20),(R Z5320 u90 90),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R u117 Z1900 117),(R (R Z5767 u106 106) u127 127),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u121 Z2953 121),(R Z7499 u52 52),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4330 u106 106)⟩⟩,⟨⟨⟨Z295,(R Z4670 u127 127),Z295,Z295⟩,⟨(R (R (R Z1234 u84 84) u86 86) u120 120),(R (R Z5445 u36 36) u107 107),(R (R (R Z1234 u84 84) u86 86) u120 120),(R (R (R Z1234 u84 84) u86 86) u120 120)⟩,⟨Z2194,Z6450,Z2194,Z2194⟩,⟨Z3437,(R Z7851 u52 52),Z3437,Z3437⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z5004,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u126 Z1530 126),Z5566,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u46 Z2456 46),Z7041,(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3715⟩,⟨⟨(R u7 Z725 7),(R Z5241 u86 86),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1703 65),(R (R Z5675 u36 36) u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2662,Z7224,Z2662,Z2662⟩,Z4099⟩,⟨⟨Z961,(R Z5344 u90 90),Z961,Z961⟩,⟨(R u46 Z1942 46),(R Z5797 u107 107),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u57 Z3030 57),(R Z7530 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩,Z4399⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4474 u36 36) u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1077,(R Z5371 u90 90),Z1077,Z1077⟩,⟨(R u7 Z1990 7),(R Z5842 u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3119,(R (R Z7595 u28 28) u52 52),Z3119,Z3119⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4936 u86 86) u127 127),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1366 u28 28),(R (R Z5480 u107 107) u127 127),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),Z6890,(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,Z3534⟩,⟨⟨Z628,Z5037,Z628,Z628⟩,⟨Z1591,Z5606,Z1591,Z1591⟩,⟨(R Z2506 u110 110),(R Z7093 u52 52),(R Z2506 u110 110),(R Z2506 u110 110)⟩,Z3828⟩,⟨⟨Z798,(R (R Z5271 u86 86) u106 106),Z798,Z798⟩,⟨(R (R Z1788 u3 3) u36 36),(R Z5715 u106 106),(R (R Z1788 u3 3) u36 36),(R (R Z1788 u3 3) u36 36)⟩,⟨(R (R u117 Z2766 117) u125 125),Z7289,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩,(R Z4234 u86 86)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4554 u106 106) u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1143 7),(R Z5391 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2030,Z6146,Z2030,Z2030⟩,⟨(R u126 Z3302 126),(R Z7693 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4956 u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1388,Z5515,Z1388,Z1388⟩,⟨(R u62 (R u46 Z2354 46) 62),Z6920,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,Z3608⟩,⟨⟨(R u46 Z665 46),(R (R Z5202 u86 86) u90 90),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1638,Z5630,Z1638,Z1638⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z7134 u28 28),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3875⟩,⟨⟨(R u65 Z847 65),(R Z5296 u86 86),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1856,(R Z5742 u127 127),Z1856,Z1856⟩,⟨(R u56 Z2888 56),Z7437,(R u56 Z2888 56),(R u56 Z2888 56)⟩,(R (R Z4276 u90 90) u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4603 u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u20 Z1183 20),(R Z5422 u107 107),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R u57 Z2086 57),(R Z6342 u52 52),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3376,(R Z7753 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z4982 u107 107),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5542 u106 106) u107 107),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2417,(R Z6980 u52 52),Z2417,Z2417⟩,Z3651⟩,⟨⟨(R Z703 u110 110),(R (R Z5226 u86 86) u107 107),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1657,(R Z5661 u36 36),Z1657,Z1657⟩,⟨(R Z2638 u52 52),Z7198,(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z4067⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R (R Z5328 u36 36) u90 90),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R u117 Z1909 117),(R (R Z5773 u106 106) u127 127),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u121 Z2961 121),(R Z7512 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4350⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4703,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u57 Z1248 57),(R Z5452 u36 36),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2212,Z6506,Z2212,Z2212⟩,Z3469⟩,⟨⟨(R u12 (R u4 Z548 4) 12),Z5010,(R u12 (R u4 Z548 4) 12),(R u12 (R u4 Z548 4) 12)⟩,⟨Z1553,Z5572,Z1553,Z1553⟩,⟨Z2463,Z7049,Z2463,Z2463⟩,Z3756⟩,⟨⟨(R u71 Z740 71),(R (R Z5247 u36 36) u86 86),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1735 u2 2) u36 36),(R Z5681 u36 36),(R (R Z1735 u2 2) u36 36),(R (R Z1735 u2 2) u36 36)⟩,⟨Z2694,Z7239,Z2694,Z2694⟩,(R (R Z4190 u86 86) u90 90)⟩,⟨⟨(R Z968 u84 84),(R (R Z5351 u90 90) u127 127),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1956,(R Z5805 u107 107),Z1956,Z1956⟩,⟨(R u57 Z3034 57),Z7561,(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4422 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4486 u36 36),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1097 u30 30),(R (R Z5375 u90 90) u106 106),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u7 Z1996 7),Z5855,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3200 126),Z7627,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4940 u36 36) u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1373,Z5486,Z1373,Z1373⟩,⟨(R u46 Z2299 46),Z6894,(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3568⟩,⟨⟨Z635,(R Z5046 u127 127),Z635,Z635⟩,⟨(R Z1603 u127 127),(R Z5611 u106 106),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u57 Z2516 57),(R Z7105 u52 52),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3833⟩,⟨⟨(R Z805 u76 76),(R (R Z5277 u86 86) u107 107),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1797,(R Z5720 u107 107),Z1797,Z1797⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7343 u28 28),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,(R (R Z4250 u86 86) u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4566 u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1149 7),(R Z5397 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2058,(R Z6162 u52 52),Z2058,Z2058⟩,⟨Z3319,Z7698,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z430 65),Z4964,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1392,(R (R Z5523 u36 36) u107 107),Z1392,Z1392⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6926,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3614⟩,⟨⟨Z680,(R Z5208 u86 86),Z680,Z680⟩,⟨Z1642,(R Z5637 u127 127),Z1642,Z1642⟩,⟨Z2596,Z7154,Z2596,Z2596⟩,Z3883⟩,⟨⟨(R u65 Z854 65),(R (R Z5302 u86 86) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1867 u68 68),(R (R Z5755 u106 106) u107 107),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R Z7450 u28 28),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64)⟩,(R Z4291 u90 90)⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u8 8),Z4631,(R (R Z268 u2 2) u8 8),(R (R Z268 u2 2) u8 8)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R Z5431 u36 36),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R u57 Z2099 57),(R Z6362 u28 28),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3384,(R (R Z7764 u28 28) u52 52),Z3384,Z3384⟩⟩,⟨⟨(R u12 Z499 12),(R (R Z4992 u36 36) u106 106),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1485,(R Z5546 u106 106),Z1485,Z1485⟩,⟨Z2429,(R Z7000 u28 28),Z2429,Z2429⟩,Z3668⟩,⟨⟨(R u7 Z710 7),(R Z5233 u86 86),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1672 1),(R (R Z5665 u36 36) u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2644,Z7203,Z2644,Z2644⟩,(R Z4076 u36 36)⟩,⟨⟨Z917,(R Z5332 u90 90),Z917,Z917⟩,⟨Z1924,(R Z5781 u106 106),Z1924,Z1924⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7518,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4379⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z4731 u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1279 121),Z5458,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u12 Z2246 12),Z6530,(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3505⟩,⟨⟨(R u12 (R u4 Z555 4) 12),(R Z5015 u106 106),(R u12 (R u4 Z555 4) 12),(R u12 (R u4 Z555 4) 12)⟩,⟨Z1560,(R Z5587 u36 36),Z1560,Z1560⟩,⟨Z2485,Z7068,Z2485,Z2485⟩,Z3776⟩,⟨⟨(R u71 Z748 71),(R (R Z5252 u36 36) u86 86),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1750,(R Z5687 u36 36),Z1750,Z1750⟩,⟨(R Z2713 u120 120),(R Z7246 u52 52),(R Z2713 u120 120),(R Z2713 u120 120)⟩,(R Z4199 u86 86)⟩,⟨⟨(R u20 (R u4 Z976 4) 20),(R (R Z5355 u36 36) u90 90),(R u20 (R u4 Z976 4) 20),(R u20 (R u4 Z976 4) 20)⟩,⟨Z1966,(R (R Z5816 u107 107) u127 127),Z1966,Z1966⟩,⟨Z3071,(R Z7578 u28 28),Z3071,Z3071⟩,(R Z4431 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4495 u36 36),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R (R Z5381 u90 90) u106 106) u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2012 71),Z6030,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z3206 126),(R Z7632 u52 52),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z387,(R Z4944 u90 90),Z387,Z387⟩,⟨Z1377,Z5494,Z1377,Z1377⟩,⟨Z2336,Z6898,Z2336,Z2336⟩,Z3574⟩,⟨⟨Z647,(R (R Z5194 u86 86) u90 90),Z647,Z647⟩,⟨Z1614,(R Z5618 u107 107),Z1614,Z1614⟩,⟨(R u121 Z2542 121),Z7124,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3859⟩,⟨⟨(R Z809 u76 76),(R (R (R Z5284 u86 86) u107 107) u127 127),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R Z1816 u107 107),Z5730,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2825,(R Z7401 u28 28),Z2825,Z2825⟩,(R Z4259 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4582 u106 106),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1165 71),(R Z5403 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2071,Z6182,Z2071,Z2071⟩,⟨Z3333,(R Z7730 u52 52),Z3333,Z3333⟩⟩,⟨⟨(R u12 Z452 12),(R Z4969 u106 106),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5527 u36 36),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6940,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3619⟩,⟨⟨Z686,(R (R Z5213 u86 86) u107 107),Z686,Z686⟩,⟨Z1649,Z5645,Z1649,Z1649⟩,⟨Z2608,Z7167,Z2608,Z2608⟩,Z3947⟩,⟨⟨(R u20 Z868 20),(R Z5316 u90 90),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨Z1893,(R Z5761 u106 106),Z1893,Z1893⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7486 u52 52),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R (R Z4310 u90 90) u127 127)⟩⟩,⟨⟨⟨Z286,Z4650,Z286,Z286⟩,⟨(R (R (R Z1230 u84 84) u86 86) u120 120),Z5437,(R (R (R Z1230 u84 84) u86 86) u120 120),(R (R (R Z1230 u84 84) u86 86) u120 120)⟩,⟨(R u46 Z2147 46),Z6398,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨Z3390,Z7829,Z3390,Z3390⟩⟩,⟨⟨(R Z519 u3 3),(R Z4997 u36 36),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R Z1496 u125 125),Z5559,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2451 u127 127),Z7037,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3691⟩,⟨⟨(R u7 Z719 7),(R (R Z5237 u86 86) u106 106),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1695 65),(R (R (R Z5671 u36 36) u106 106) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2649,(R Z7213 u52 52),Z2649,Z2649⟩,(R Z4084 u106 106)⟩,⟨⟨(R u20 Z926 20),(R (R Z5339 u90 90) u127 127),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1931,(R Z5791 u107 107),Z1931,Z1931⟩,⟨(R u57 Z3020 57),(R Z7523 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4384 u106 106)⟩⟩,⟨⟨⟨(R u71 Z325 71),(R Z4924 u86 86),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5466 u106 106),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2254,(R Z6694 u52 52),Z2254,Z2254⟩,Z3515⟩,⟨⟨(R u12 (R u4 Z564 4) 12),(R Z5023 u107 107),(R u12 (R u4 Z564 4) 12),(R u12 (R u4 Z564 4) 12)⟩,⟨Z1574,(R Z5592 u36 36),Z1574,Z1574⟩,⟨Z2489,Z7078,Z2489,Z2489⟩,Z3784⟩,⟨⟨(R u12 Z770 12),(R Z5260 u86 86),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R Z1759 u106 106),(R (R Z5697 u36 36) u127 127),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z7254 u28 28),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,(R (R Z4208 u36 36) u86 86)⟩,⟨⟨Z1025,(R (R Z5361 u36 36) u90 90),Z1025,Z1025⟩,⟨(R Z1974 u110 110),(R Z5822 u127 127),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7587,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,Z4446⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27648 ok27648)
