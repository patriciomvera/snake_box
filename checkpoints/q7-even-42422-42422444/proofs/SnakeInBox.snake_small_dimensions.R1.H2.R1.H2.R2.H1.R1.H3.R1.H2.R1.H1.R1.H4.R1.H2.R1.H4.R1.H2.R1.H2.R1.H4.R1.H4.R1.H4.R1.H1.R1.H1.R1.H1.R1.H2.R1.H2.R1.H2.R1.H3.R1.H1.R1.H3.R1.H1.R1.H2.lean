import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s39009 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408225) (lf 127557308776480) (lf 90117)) (node (lf 6375596055) (lf 954857684640038936) (lf 6375596055) (lf 6375596055)) (node (lf 104466222612640) (lf 8412697184591615311930) (lf 104466222612640) (lf 104466222612640)) (node (lf 195719848542244) (lf 828743704692031500) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 79790579942186610048679940) (lf 94560952975371) (lf 7453376411968333201450) (lf 79790579942186610048679940)) (node (lf 56628003282983) (lf 8264916049926136627228) (lf 56628003282983) (lf 56628003282983)) (node (lf 99740291179273090748661770) (lf 8634085152666482901082) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040911023) (lf 7231799298206673846292) (lf 16040911023) (lf 16040911023))) (node (node (lf 1695919) (lf 128649974317067) (lf 1695919) (lf 1695919)) (node (lf 846773498580123812) (lf 954865381221548072) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 6107603027) (lf 127554355683364) (lf 6107603027) (lf 6107603027)) (node (lf 3514795) (lf 8191264177221939052564) (lf 3514795) (lf 3514795))) (node (node (lf 13745439023113) (lf 125351037042699) (lf 13745439023113) (lf 13745439023113)) (node (lf 100617327796375) (lf 8634058105779951190060) (lf 100617327796375) (lf 100617327796375)) (node (lf 14832853197) (lf 828744803935240200) (lf 14832853197) (lf 14832853197)) (node (lf 3440941) (lf 6051252716781923729434) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1335429) (lf 3359083) (lf 891813892295540772) (lf 1335429)) (node (lf 53328528744465) (lf 981886979388424216) (lf 53328528744465) (lf 53328528744465)) (node (lf 15235342531) (lf 1117004865827602504) (lf 15235342531) (lf 15235342531)) (node (lf 13208400242012121219110) (lf 7453160222693544607756) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1269899) (lf 116557561364504) (lf 7453376415266868084784) (lf 1269899)) (node (lf 22542605918217) (lf 8412553052910864777244) (lf 22542605918217) (lf 22542605918217)) (node (lf 8634058123378647646346) (lf 1103464381204840456) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 679987) (lf 6051252713483388846100) (lf 679987) (lf 679987))) (node (node (lf 11879587985) (lf 1053936877918584843) (lf 11879587985) (lf 11879587985)) (node (lf 11879702699) (lf 1008918473160097832) (lf 11879702699) (lf 11879702699)) (node (lf 186922681647172) (lf 111063023444042) (lf 186922681647172) (lf 186922681647172)) (node (lf 3244303) (lf 6493974572352735019030) (lf 3244303) (lf 3244303))) (node (node (lf 120407194837147) (lf 1053958868151468043) (lf 120407194837147) (lf 120407194837147)) (node (lf 105016045559963) (lf 918834384642572342) (lf 105016045559963) (lf 105016045559963)) (node (lf 15101321435) (lf 7453205256490795139080) (lf 15101321435) (lf 15101321435)) (node (lf 3359035) (lf 7453277323980437848090) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630585349) (lf 3539315) (lf 7453277330577507614758) (lf 4630585349)) (node (lf 2885984291) (lf 1008918473160097816) (lf 2885984291) (lf 2885984291)) (node (lf 117111747289283) (lf 1053967664244621384) (lf 117111747289283) (lf 117111747289283)) (node (lf 136355080093924) (lf 828752500785184780) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 112710479126669) (lf 774704907143184412) (lf 114362498351174) (lf 112710479126669)) (node (lf 90068884532267570048622602) (lf 8265123215508996046876) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 121509793800333) (lf 720657312494387220) (lf 121509793800333) (lf 121509793800333)) (node (lf 25233924214) (lf 7010501419716539875348) (lf 25233924214) (lf 25233924214))) (node (node (lf 12013723795) (lf 1026920779927552054) (lf 12013723795) (lf 12013723795)) (node (lf 97318457409680) (lf 1053967664244621352) (lf 97318457409680) (lf 97318457409680)) (node (lf 14967005383) (lf 134706148212846) (lf 14967005383) (lf 14967005383)) (node (lf 3522841) (lf 7231871356900223533078) (lf 3522841) (lf 3522841))) (node (node (lf 1279039888305635340) (lf 1053967666459263076) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12684992669) (lf 9150539923744552026166) (lf 12684992669) (lf 12684992669)) (node (lf 193520556818464) (lf 828755799051681800) (lf 193520556818464) (lf 193520556818464)) (node (lf 3211591) (lf 936838893184253984) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13221798021) (lf 3506557) (lf 7453376409769309945894) (lf 13221798021)) (node (lf 6778331173) (lf 1117015860944044056) (lf 6778331173) (lf 6778331173)) (node (lf 56630151012419) (lf 9150639015030982262860) (lf 56630151012419) (lf 56630151012419)) (node (lf 130857656139978) (lf 114361558466572) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 647199) (lf 1053928084040663068) (lf 1044946176975650878) (lf 647199)) (node (lf 26941055131661) (lf 918828887084204072) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040730831) (lf 101165405528090) (lf 16040730831) (lf 16040730831)) (node (lf 1949886) (lf 1044931880505704468) (lf 1949886) (lf 1949886))) (node (node (lf 116558702747794) (lf 1035930178205564986) (lf 116558702747794) (lf 116558702747794)) (node (lf 20669825044) (lf 954857684640268332) (lf 20669825044) (lf 20669825044)) (node (lf 12765696389844702937114) (lf 6051198663690790535176) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3309861) (lf 127555698081814) (lf 3309861) (lf 3309861))) (node (node (lf 121506572181645) (lf 1035913683047514136) (lf 121506572181645) (lf 121506572181645)) (node (lf 105015911309471) (lf 1008908577555415098) (lf 105015911309471) (lf 105015911309471)) (node (lf 6778806339) (lf 7453367386077380771848) (lf 6778806339) (lf 6778806339)) (node (lf 3490125) (lf 909828290536620064) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 286727) (lf 3514795) (lf 7453232293481722200100) (lf 286727)) (node (lf 12819112095) (lf 1053936877918584856) (lf 12819112095) (lf 12819112095)) (node (lf 1597507) (lf 8486511182484352008250) (lf 1597507) (lf 1597507)) (node (lf 128108474425509) (lf 7453151215494289850380) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 79791760605869320014209030) (lf 100064886702104) (lf 1044946175633473578) (lf 79791760605869320014209030)) (node (lf 88858040197222780681601030) (lf 819740898920677404) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 120410416455883) (lf 9150621008329054142554) (lf 120410416455883) (lf 120410416455883)) (node (lf 24696963120) (lf 8191029990041315360788) (lf 24696963120) (lf 24696963120))) (node (node (lf 2214731789) (lf 819749693805658123) (lf 2214731789) (lf 2214731789)) (node (lf 846773498580074636) (lf 1053944574500093992) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 6107586579) (lf 909818392448942118) (lf 6107586579) (lf 6107586579)) (node (lf 3227913) (lf 127557308678164) (lf 3227913) (lf 3227913))) (node (node (lf 1269787) (lf 136348770959432) (lf 1269787) (lf 1269787)) (node (lf 828762948696850582) (lf 8634085127377715462188) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 15101304989) (lf 936831194992132104) (lf 15101304989) (lf 15101304989)) (node (lf 3211569) (lf 7305631313796454940698) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1597575) (lf 3506539) (lf 7453340379872779288612) (lf 1597575)) (node (lf 10625756950164884619280) (lf 1053944574500093976) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1613893) (lf 1035944469373550664) (lf 1613893) (lf 1613893)) (node (lf 131407277777095) (lf 6051225687487578062860) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 42333143965709) (lf 123154362794008) (lf 1044946176036126768) (lf 42333143965709)) (node (lf 1333088032240467976) (lf 981870486714122268) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 182524098199620) (lf 1103492968507588616) (lf 182524098199620) (lf 182524098199620)) (node (lf 2007219) (lf 828750302298767380) (lf 2007219) (lf 2007219))) (node (node (lf 1204243) (lf 837769590141796363) (lf 1204243) (lf 1204243)) (node (lf 11745452199) (lf 981901273039798312) (lf 11745452199) (lf 11745452199)) (node (lf 14295916741) (lf 1103492972131467326) (lf 14295916741) (lf 14295916741)) (node (lf 3178773) (lf 7305631311597431685142) (lf 3178773) (lf 3178773))) (node (node (lf 120409073868947) (lf 1117009265149542484) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015911211163) (lf 1035927976699035702) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101321423) (lf 6272631650169745866760) (lf 15101321423) (lf 15101321423)) (node (lf 3506491) (lf 7453340374375221149722) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2483200005) (lf 3424633) (lf 855785095410728998) (lf 2483200005)) (node (lf 11476967587) (lf 981901273039798296) (lf 11476967587) (lf 11476967587)) (node (lf 117111747289221) (lf 8043735291414593568844) (lf 117111747289221) (lf 117111747289221)) (node (lf 16644907238) (lf 1044925282898968588) (lf 16644907238) (lf 16644907238))) (node (node (lf 112711552835717) (lf 837755301926486044) (lf 127556906319946) (lf 112711552835717)) (node (lf 102815948431523) (lf 9150566931048665137180) (lf 102815948431523) (lf 102815948431523)) (node (lf 990904631520952460) (lf 101165002874900) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16712016057) (lf 6494001592850987663380) (lf 16712016057) (lf 16712016057))) (node (node (lf 7748434236364146507923) (lf 1116992771199516683) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 417811) (lf 7822239236948668891180) (lf 417811) (lf 417811)) (node (lf 122059885166742) (lf 5903588682303826657288) (lf 122059885166742) (lf 122059885166742)) (node (lf 3277083) (lf 1044926383081701398) (lf 3277083) (lf 3277083))) (node (node (lf 88521223397517) (lf 1117019160754192486) (lf 88521223397517) (lf 88521223397517)) (node (lf 1432179320012783646) (lf 9150566945342316298294) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 123710025212065) (lf 7453277314084833198088) (lf 123710025212065) (lf 123710025212065)) (node (lf 3342663) (lf 7305658338692754096160) (lf 3342663) (lf 3342663)))) (node (node (node (lf 188423) (lf 102263909990407) (lf 1044946175365038118) (lf 188423)) (node (lf 125905692565667) (lf 1117021358502264856) (lf 125905692565667) (lf 125905692565667)) (node (lf 12027736546106338197510) (lf 8634058127770183745620) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1071985919098699946) (lf 936856484028383244) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1187975) (lf 94567328481320) (lf 1044946177378304068) (lf 1187975)) (node (lf 1351106279510458380) (lf 1053936877918584872) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14966972615) (lf 134705744920602) (lf 14966972615) (lf 14966972615)) (node (lf 3162371) (lf 999900282278887444) (lf 3162371) (lf 3162371))) (node (node (lf 1237015) (lf 1116994971498381370) (lf 1237015) (lf 1237015)) (node (lf 34638307581975) (lf 1035922479140896812) (lf 34638307581975) (lf 34638307581975)) (node (lf 121510733439179) (lf 7010429355525432049672) (lf 121510733439179) (lf 121510733439179)) (node (lf 3260711) (lf 7453367393773962166294) (lf 3260711) (lf 3260711))) (node (node (lf 8117414157133615939724) (lf 100059182333976) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12819292319) (lf 1116994970222919738) (lf 12819292319) (lf 12819292319)) (node (lf 15504023779) (lf 936859782294880264) (lf 15504023779) (lf 15504023779)) (node (lf 3473749) (lf 7305766425083811184672) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 548875) (lf 3424613) (lf 7453250307880231714852) (lf 548875)) (node (lf 14966579355) (lf 954863182198259736) (lf 14966579355) (lf 14966579355)) (node (lf 5570617411) (lf 9150611983537613340730) (lf 5570617411) (lf 5570617411)) (node (lf 1099005867797004452) (lf 8781316788803793485836) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 9195012228) (lf 9060286488) (lf 909828291610361904) (lf 9195012228)) (node (lf 127005338427555) (lf 8264961085922410414108) (lf 127005338427555) (lf 127005338427555)) (node (lf 129207314784459) (lf 8634112177562782056544) (lf 129207314784459) (lf 129207314784459)) (node (lf 974947) (lf 6125012668180596998164) (lf 974947) (lf 974947))) (node (node (lf 3288604689) (lf 918828891312324652) (lf 3288604689) (lf 3288604689)) (node (lf 4228259887) (lf 119852807815208) (lf 4228259887) (lf 4228259887)) (node (lf 14295916691) (lf 1103492970789290026) (lf 14295916691) (lf 14295916691)) (node (lf 3178765) (lf 6272586621870053474326) (lf 3178765) (lf 3178765))) (node (node (lf 32437673615379) (lf 1053954470104891403) (lf 32437673615379) (lf 32437673615379)) (node (lf 16644513974) (lf 9150638997438796218412) (lf 16644513974) (lf 16644513974)) (node (lf 8265136760400524181660) (lf 828747002958528520) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3391797) (lf 7453223280784909303834) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1335443) (lf 3375473) (lf 936857585150640164) (lf 1335443)) (node (lf 15100813471) (lf 119852807815192) (lf 15100813471) (lf 15100813471)) (node (lf 55530505150531) (lf 1026940568519524424) (lf 55530505150531) (lf 55530505150531)) (node (lf 131407143526567) (lf 7305604284502109274124) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 42334217805837) (lf 125351036649483) (lf 114361961480254) (lf 42334217805837)) (node (lf 32438747504683) (lf 7822338307344378200092) (lf 32438747504683) (lf 32438747504683)) (node (lf 114912724082885) (lf 1103463281961631756) (lf 114912724082885) (lf 114912724082885)) (node (lf 134155586912434) (lf 7453205263087864905748) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 3422740499) (lf 918834388870463542) (lf 3422740499) (lf 3422740499)) (node (lf 16040452263) (lf 1117009263874179112) (lf 16040452263) (lf 16040452263)) (node (lf 14295802005) (lf 134704134651972) (lf 14295802005) (lf 14295802005)) (node (lf 3162391) (lf 1044923084546768918) (lf 3162391) (lf 3162391))) (node (node (lf 8043618171440365453450) (lf 1053962166686400523) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 855787295844155546) (lf 8043699250522946633782) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 14967070879) (lf 936838891573641224) (lf 14967070879) (lf 14967070879)) (node (lf 3244351) (lf 1044942876024799258) (lf 3244351) (lf 3244351)))) (node (node (node (lf 10000343173) (lf 3539321) (lf 114361558679590) (lf 10000343173)) (node (lf 12013854883) (lf 1053958868151468056) (lf 12013854883) (lf 12013854883)) (node (lf 954875284410613892) (lf 8412697194487219961932) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 13355992209000575549514) (lf 936839991353720844) (lf 13355992209000575549514) (lf 13355992209000575549514))) (node (node (lf 7527046280383705464964) (lf 954848892238331932) (lf 7453367415764194721854) (lf 7527046280383705464964)) (node (lf 129205167022243) (lf 9150593952646429409308) (lf 129205167022243) (lf 129205167022243)) (node (lf 6375989323) (lf 114359142408212) (lf 6375989323) (lf 6375989323)) (node (lf 1007675) (lf 936839991890591764) (lf 1007675) (lf 1007675))) (node (node (lf 46731190542357) (lf 918836583665713163) (lf 46731190542357) (lf 46731190542357)) (node (lf 12282388627) (lf 9150404810258172526636) (lf 12282388627) (lf 12282388627)) (node (lf 16711950549) (lf 828739306377019400) (lf 16711950549) (lf 16711950549)) (node (lf 3440925) (lf 7231916392896497319958) (lf 3440925) (lf 3440925))) (node (node (lf 103914386186381) (lf 774704900767711256) (lf 103914386186381) (lf 103914386186381)) (node (lf 12819325103) (lf 8486529194683838267446) (lf 12819325103) (lf 12819325103)) (node (lf 15101305041) (lf 882806691161735176) (lf 15101305041) (lf 15101305041)) (node (lf 3162443) (lf 7305676353091263610912) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1237127) (lf 85763786211335) (lf 7453277332776530870314) (lf 1237127)) (node (lf 1026915284114751620) (lf 954848888546983964) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 180324806475844) (lf 8634085149367948017748) (lf 180324806475844) (lf 180324806475844)) (node (lf 7449927759) (lf 1044946173620207628) (lf 7449927759) (lf 7449927759))) (node (node (lf 1302667) (lf 102263909990440) (lf 1071984267817238596) (lf 1302667)) (node (lf 97318390292621) (lf 954863182198259752) (lf 97318390292621) (lf 97318390292621)) (node (lf 123709085556881) (lf 909815093914058784) (lf 123709085556881) (lf 123709085556881)) (node (lf 3227907) (lf 1044939577087213588) (lf 3227907) (lf 3227907))) (node (node (lf 10256524826167014998022) (lf 116553870278667) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 105015777091763) (lf 9150503889449974857772) (lf 105015777091763) (lf 105015777091763)) (node (lf 122610245001371) (lf 8191020976244990836744) (lf 122610245001371) (lf 122610245001371)) (node (lf 3457321) (lf 7453376400973216923670) (lf 3457321) (lf 3457321))) (node (node (lf 2214846491) (lf 116553870016536) (lf 2214846491) (lf 2214846491)) (node (lf 12819308721) (lf 9150503897146556252218) (lf 12819308721) (lf 12819308721)) (node (lf 15772475619) (lf 127557308579848) (lf 15772475619) (lf 15772475619)) (node (lf 3391835) (lf 936856485370560544) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359079) (lf 7305703376888051138596) (lf 77978150488493595035746308)) (node (lf 8191210140627843104918) (lf 1116992771199516696) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14161584323) (lf 981896874993221704) (lf 14161584323) (lf 14161584323)) (node (lf 56631493189671) (lf 6272568601973985820684) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 221195) (lf 112155286503435) (lf 7453340386469849055280) (lf 221195)) (node (lf 1035927981061849222) (lf 837755297430192156) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 129207314768067) (lf 9150639028225121796196) (lf 129207314768067) (lf 129207314768067)) (node (lf 1007699) (lf 7305604288900155785236) (lf 1007699) (lf 1007699))) (node (node (lf 14026940557) (lf 981879286095626284) (lf 14026940557) (lf 14026940557)) (node (lf 7449468971) (lf 128649974579240) (lf 7449468971) (lf 7449468971)) (node (lf 14698569923) (lf 134705745100848) (lf 14698569923) (lf 14698569923)) (node (lf 3293453) (lf 7453178242589612261398) (lf 3293453) (lf 3293453))) (node (node (lf 85232590831888008332066826) (lf 981901276328181844) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 11585104751532957909034) (lf 8264979114614571089974) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1576312652513787934) (lf 6125039683181291503624) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3522869) (lf 7453232287984164061210) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1089541) (lf 3482023) (lf 828755801064947750) (lf 1089541)) (node (lf 15100813457) (lf 128649974579224) (lf 15100813457) (lf 15100813457)) (node (lf 55531042086981) (lf 1026943867054456904) (lf 55531042086981) (lf 55531042086981)) (node (lf 1071984270166999206) (lf 7231844329804901122060) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 81000834017453136398098442) (lf 136347495104523) (lf 114362364133444) (lf 81000834017453136398098442)) (node (lf 58827831894059) (lf 8412670146501176623132) (lf 58827831894059) (lf 58827831894059)) (node (lf 112713566560397) (lf 1103490769752735756) (lf 112713566560397) (lf 112713566560397)) (node (lf 8121147495) (lf 6125057704176870785044) (lf 8121147495) (lf 8121147495))) (node (node (lf 10403094675) (lf 981884783653765174) (lf 10403094675) (lf 10403094675)) (node (lf 3288703017) (lf 1026943867054456872) (lf 3288703017) (lf 3288703017)) (node (lf 1728663) (lf 127556905820234) (lf 1728663) (lf 1728663)) (node (lf 3293463) (lf 7453223278585886048278) (lf 3293463) (lf 3293463))) (node (node (lf 18143888236557) (lf 1026943869671735392) (lf 18143888236557) (lf 18143888236557)) (node (lf 12685107373) (lf 8043735279319965663286) (lf 12685107373) (lf 12685107373)) (node (lf 1826975) (lf 7453232278088559411208) (lf 1826975) (lf 1826975)) (node (lf 3547567) (lf 8191264180520473935898) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074117765) (lf 3391869) (lf 7453340380972290916390) (lf 11074117765)) (node (lf 8338730055520019054755) (lf 1035947767908483096) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1026937276964839556) (lf 8486511192379956658252) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 109412288176132714901618730) (lf 7453277316283856453644) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 253969) (lf 1008892084880637963) (lf 7453376422963449479230) (lf 253969)) (node (lf 8633913990596238000266) (lf 9150638988642703196188) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7449862223) (lf 1103489670912180246) (lf 7449862223) (lf 7449862223)) (node (lf 1810621) (lf 7453250299084138692628) (lf 1810621) (lf 1810621))) (node (node (lf 117108525670547) (lf 981886982677020730) (lf 117108525670547) (lf 117108525670547)) (node (lf 169328146415636) (lf 8412553061706957799468) (lf 169328146415636) (lf 169328146415636)) (node (lf 52232909840411) (lf 936825697433911304) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211553) (lf 891813891356016662) (lf 3211553) (lf 3211553))) (node (node (lf 121506840682645) (lf 918820090991050776) (lf 121506840682645) (lf 121506840682645)) (node (lf 1564855) (lf 9150639002936354357302) (lf 1564855) (lf 1564855)) (node (lf 1013431976714698912) (lf 999900281473581064) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3342667) (lf 7453277327278972731424) (lf 3342667) (lf 3342667)))) (node (node (node (lf 40133852209157) (lf 9060024344) (lf 127555698245674) (lf 40133852209157)) (node (lf 1368103) (lf 1053928081825529884) (lf 1368103) (lf 1368103)) (node (lf 50032947060803) (lf 9150621005030519259220) (lf 50032947060803) (lf 50032947060803)) (node (lf 131407411994799) (lf 6051207677487115059220) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1433735) (lf 119856096297000) (lf 127557309120586) (lf 1433735)) (node (lf 103915728511141) (lf 1053942375476805672) (lf 103915728511141) (lf 103915728511141)) (node (lf 1008921229322190992) (lf 1103489671851704356) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3293443) (lf 7453376399873705295892) (lf 3293443) (lf 3293443))) (node (node (lf 12282159251) (lf 123154362794056) (lf 12282159251) (lf 12282159251)) (node (lf 105015777091735) (lf 8486457131592242069548) (lf 105015777091735) (lf 105015777091735)) (node (lf 990912328639266970) (lf 6051207670890045292552) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3260715) (lf 8191264178321450680342) (lf 3260715) (lf 3260715))) (node (node (lf 2080595991) (lf 126450682626072) (lf 2080595991) (lf 2080595991)) (node (lf 12685090977) (lf 8486457139288823463994) (lf 12685090977) (lf 12685090977)) (node (lf 15772442787) (lf 6051198665889813790732) (lf 15772442787) (lf 15772442787)) (node (lf 3539291) (lf 936857584882204704) (lf 3539291) (lf 3539291)))))) (node (node (node (node (node (lf 155653) (lf 3440993) (lf 6494001601647080685604) (lf 155653)) (node (lf 6375858207) (lf 981879282806915096) (lf 6375858207) (lf 6375858207)) (node (lf 104466222547104) (lf 8634058113476532584506) (lf 104466222547104) (lf 104466222547104)) (node (lf 1603336999258325028) (lf 7010429357724455305228) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 79791760533807327459983364) (lf 94567328481304) (lf 936857585553293354) (lf 79791760533807327459983364)) (node (lf 56628540153895) (lf 8412490002516081475612) (lf 56628540153895) (lf 56628540153895)) (node (lf 99740291233317385855918090) (lf 9150593986731289870426) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1076488969238724782) (lf 7305586274501646270484) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 7600842271574581133446) (lf 136348502523944) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 792728653582860428) (lf 981886979388424232) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5704933443) (lf 134702523793446) (lf 5704933443) (lf 5704933443)) (node (lf 3547567) (lf 1044946174157078548) (lf 3547567) (lf 3547567))) (node (node (lf 18143619768329) (lf 125353654517832) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015642742935) (lf 9150566939844758159404) (lf 105015642742935) (lf 105015642742935)) (node (lf 14832853149) (lf 7231799291609604079624) (lf 14832853149) (lf 14832853149)) (node (lf 3457325) (lf 6272613645666841002010) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1597573) (lf 3391851) (lf 909828290805055524) (lf 1597573)) (node (lf 10625473221738958618640) (lf 1008908577555300376) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 14161633475) (lf 981901273039798344) (lf 14161633475) (lf 14161633475)) (node (lf 131407277777123) (lf 936831195260567564) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1400971) (lf 119855827861528) (lf 936857585955946544) (lf 1400971)) (node (lf 26940786663433) (lf 9150422815860589019164) (lf 26940786663433) (lf 26940786663433)) (node (lf 8634058124478159274122) (lf 1103469878763061256) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13651140118577370775602) (lf 6125039689778361270292) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 14027071633) (lf 1116987273641295879) (lf 14027071633) (lf 14027071633)) (node (lf 11879702695) (lf 1026932871938015272) (lf 11879702695) (lf 11879702695)) (node (lf 186922681647124) (lf 13960151163) (lf 186922681647124) (lf 186922681647124)) (node (lf 3260687) (lf 828750302432985110) (lf 3260687) (lf 3260687))) (node (node (lf 102814874558611) (lf 1053958870366240852) (lf 102814874558611) (lf 102814874558611)) (node (lf 103916399583387) (lf 954863182198407222) (lf 103916399583387) (lf 103916399583387)) (node (lf 123710025195679) (lf 936836692550352904) (lf 123710025195679) (lf 123710025195679)) (node (lf 3391803) (lf 909828290133966874) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1409392645) (lf 3252619) (lf 936845490656772134) (lf 1409392645)) (node (lf 3422855203) (lf 1026932871938015256) (lf 3422855203) (lf 3422855203)) (node (lf 125907840311491) (lf 1117018059967332424) (lf 125907840311491) (lf 125907840311491)) (node (lf 136355080093924) (lf 7231862344203410636812) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 112711552868493) (lf 819740897712504843) (lf 127556637884486) (lf 112711552868493)) (node (lf 90068884532267569981440010) (lf 8412697168098940895260) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 990906280989769924) (lf 1103472078591655956) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 25233924214) (lf 7453223277486374420500) (lf 25233924214) (lf 25233924214))) (node (node (lf 14161207443) (lf 1053942377423388726) (lf 14161207443) (lf 14161207443)) (node (lf 1466419) (lf 1117018059967332392) (lf 1466419) (lf 1466419)) (node (lf 14967005335) (lf 5460866824533992112136) (lf 14967005335) (lf 14967005335)) (node (lf 3162395) (lf 7305658333195195957270) (lf 3162395) (lf 3162395))) (node (node (lf 1279038238836817932) (lf 1117018059967332363) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1564735) (lf 8265123229802647207990) (lf 1564735) (lf 1564735)) (node (lf 23623114784) (lf 7453250292487068925960) (lf 23623114784) (lf 23623114784)) (node (lf 3227975) (lf 1044925284241145888) (lf 3227975) (lf 3227975)))) (node (node (node (lf 7231862348606289805445) (lf 3539325) (lf 936857585284857894) (lf 7231862348606289805445)) (node (lf 6778363941) (lf 1053967664244621336) (lf 6778363941) (lf 6778363941)) (node (lf 12027628456416746422278) (lf 8265123246295321624660) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 130857656139946) (lf 127555697999884) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 647215) (lf 1116978478555529244) (lf 936857587298123844) (lf 647215)) (node (lf 24741897609229) (lf 954857684640038952) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893198023) (lf 1103490770692259866) (lf 13893198023) (lf 13893198023)) (node (lf 1818814) (lf 891813891221798932) (lf 1818814) (lf 1818814))) (node (node (lf 116558232961156) (lf 1053944574500093963) (lf 116558232961156) (lf 116558232961156)) (node (lf 1499191) (lf 981879282807144492) (lf 1499191) (lf 1499191)) (node (lf 12765696388194831515674) (lf 6124985639985762959368) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3162407) (lf 7453340372176197894166) (lf 3162407) (lf 3162407))) (node (node (lf 6936696433977169445004) (lf 1053928081825431576) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12819325111) (lf 1026922976333332538) (lf 12819325111) (lf 12819325111)) (node (lf 7181492323) (lf 936856483759947784) (lf 7181492323) (lf 7181492323)) (node (lf 3375445) (lf 114361558630432) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 548871) (lf 3539297) (lf 936839992964333604) (lf 548871)) (node (lf 14966595743) (lf 1116987273641295896) (lf 14966595743) (lf 14966595743)) (node (lf 4765294659) (lf 8634085135074296856634) (lf 4765294659) (lf 4765294659)) (node (lf 125909316706469) (lf 936830095748923404) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 79174032212100) (lf 102263641554968) (lf 127557308858410) (lf 79174032212100)) (node (lf 88859811084653856798556166) (lf 7527091322972686172188) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 129206509478091) (lf 9150639022727563657306) (lf 129206509478091) (lf 129206509478091)) (node (lf 24696963120) (lf 1044917586854330388) (lf 24696963120) (lf 24696963120))) (node (node (lf 3288473613) (lf 819749699509993516) (lf 3288473613) (lf 3288473613)) (node (lf 1433647) (lf 1116994970222805032) (lf 1433647) (lf 1433647)) (node (lf 1745107) (lf 134705745018918) (lf 1745107) (lf 1745107)) (node (lf 3260681) (lf 1044957169273520148) (lf 3260681) (lf 3260681))) (node (node (lf 32437673631771) (lf 954875276826345483) (lf 32437673631771) (lf 32437673631771)) (node (lf 855785096552431766) (lf 9150593961442522431532) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 14832804045) (lf 8191029983444245594120) (lf 14832804045) (lf 14832804045)) (node (lf 3244337) (lf 7453205266386399789082) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1204363) (lf 3539307) (lf 7453367401470543560740) (lf 1204363)) (node (lf 10625756950164750401552) (lf 1116994970222805016) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 42336097181763) (lf 1053958868151468104) (lf 42336097181763) (lf 42336097181763)) (node (lf 131407277777063) (lf 6272586616372495335436) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 42334217707533) (lf 123151744958475) (lf 8781560002974881234992) (lf 42334217707533)) (node (lf 1333091880732508168) (lf 1026906483658915868) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 182524098199564) (lf 909801899774525448) (lf 182524098199564) (lf 182524098199564)) (node (lf 1859795) (lf 7010483405318030360596) (lf 1859795) (lf 1859795))) (node (node (lf 1543675923) (lf 837769595577647158) (lf 1543675923) (lf 1543675923)) (node (lf 12819226795) (lf 1008922871206674472) (lf 12819226795) (lf 12819226795)) (node (lf 14295916693) (lf 909831586588475454) (lf 14295916693) (lf 14295916693)) (node (lf 3195157) (lf 7453205264187376533526) (lf 3195157) (lf 3195157))) (node (node (lf 6862900449933387776138) (lf 1008926169741606923) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 102816351084699) (lf 1053942375476953142) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101321375) (lf 6493992579054663139336) (lf 15101321375) (lf 15101321375)) (node (lf 3522875) (lf 7305793443383040573466) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4630683653) (lf 3449251) (lf 882806693175001126) (lf 4630683653)) (node (lf 12013838499) (lf 1008922871206674456) (lf 12013838499) (lf 12013838499)) (node (lf 125907840311429) (lf 8265096220299510841420) (lf 125907840311429) (lf 125907840311429)) (node (lf 16644907236) (lf 828753600296828940) (lf 16644907236) (lf 16644907236))) (node (node (lf 112711552966797) (lf 85770967253020) (lf 122059750834270) (lf 112711552966797)) (node (lf 129204227498147) (lf 8412724189696705167388) (lf 129204227498147) (lf 129204227498147)) (node (lf 990906280989720716) (lf 1103489670777962516) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 136905574121656) (lf 828753600833699860) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 1220629) (lf 1116992772475125814) (lf 1220629) (lf 1220629)) (node (lf 3959873587) (lf 8264961094718503436332) (lf 3959873587) (lf 3959873587)) (node (lf 1843413) (lf 6051162634893771505672) (lf 1843413) (lf 1843413)) (node (lf 3293467) (lf 6494019608349008805910) (lf 3293467) (lf 3293467))) (node (node (lf 121506840682651) (lf 1117021358502264843) (lf 121506840682651) (lf 121506840682651)) (node (lf 1432179319744348190) (lf 8412724203990356328502) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 15101321425) (lf 936845488643506184) (lf 15101321425) (lf 15101321425)) (node (lf 3408201) (lf 7453232291282698944544) (lf 3408201) (lf 3408201)))) (node (node (node (lf 319495) (lf 9060286475) (lf 8781559997477323096102) (lf 319495)) (node (lf 125905692565637) (lf 774704900767809564) (lf 125905692565637) (lf 125905692565637)) (node (lf 15503777987) (lf 9150566961834990714964) (lf 15503777987) (lf 15503777987)) (node (lf 1957999) (lf 7453376395475658784780) (lf 1957999) (lf 1957999))) (node (node (lf 1302673) (lf 100064618266664) (lf 999913479639646276) (lf 1302673)) (node (lf 1351104630041640972) (lf 1116987273641295912) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 16040714439) (lf 1103472079396962336) (lf 16040714439) (lf 16040714439)) (node (lf 3187075) (lf 127555698065428) (lf 3187075) (lf 3187075))) (node (node (lf 30238247673875) (lf 112159246352456) (lf 30238247673875) (lf 30238247673875)) (node (lf 65425170161703) (lf 1116987273641525292) (lf 65425170161703) (lf 65425170161703)) (node (lf 121510733373595) (lf 7305577260705321746440) (lf 121510733373595) (lf 121510733373595)) (node (lf 3309863) (lf 936856484699471894) (lf 3309863) (lf 3309863))) (node (node (lf 8117414155484147122316) (lf 102258474024984) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12819341497) (lf 7822338323837052616762) (lf 12819341497) (lf 12819341497)) (node (lf 15772459235) (lf 8191264170624869285896) (lf 15772459235) (lf 15772459235)) (node (lf 3490133) (lf 7453340377673756033056) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 286739) (lf 3457381) (lf 936842191987621924) (lf 286739)) (node (lf 12819095703) (lf 981884780365135896) (lf 12819095703) (lf 12819095703)) (node (lf 6644359235) (lf 9150620990736868098106) (lf 6644359235) (lf 6644359235)) (node (lf 1099004218327990436) (lf 5903633720499123699724) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 9664798854) (lf 4832034827) (lf 114361558761520) (lf 9664798854)) (node (lf 127005875298467) (lf 8412535038512355262492) (lf 127005875298467) (lf 127005875298467)) (node (lf 120410416439491) (lf 9150621011627589025888) (lf 120410416439491) (lf 120410416439491)) (node (lf 974931) (lf 6272586620770541846548) (lf 974931) (lf 974931))) (node (node (lf 9731940489) (lf 954857684640038923) (lf 9731940489) (lf 9731940489)) (node (lf 7449485359) (lf 123151745351720) (lf 7449485359) (lf 7449485359)) (node (lf 1794259) (lf 909820591472197674) (lf 1794259) (lf 1794259)) (node (lf 3195149) (lf 828747003898052630) (lf 3195149) (lf 3195149))) (node (node (lf 50031738740763) (lf 1117004865827602443) (lf 50031738740763) (lf 50031738740763)) (node (lf 1531963) (lf 837769591081353270) (lf 1531963) (lf 1531963)) (node (lf 1826911) (lf 7305604282303086018568) (lf 1826911) (lf 1826911)) (node (lf 3424565) (lf 1044925283838492698) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597587) (lf 3408241) (lf 936859784173928484) (lf 1597587)) (node (lf 10805813393) (lf 123151745351704) (lf 10805813393) (lf 10805813393)) (node (lf 46734412161093) (lf 1035947767908483144) (lf 46734412161093) (lf 46734412161093)) (node (lf 127008828350631) (lf 7453178237092054122508) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 80999653353768227677749252) (lf 126452897726488) (lf 127556101013566) (lf 80999653353768227677749252)) (node (lf 32438613270563) (lf 9150503880653881835548) (lf 32438613270563) (lf 32438613270563)) (node (lf 121510062301387) (lf 666609718919331852) (lf 121510062301387) (lf 121510062301387)) (node (lf 2040053) (lf 936836693355659284) (lf 2040053) (lf 2040053))) (node (node (lf 5570224147) (lf 954863182198259723) (lf 5570224147) (lf 5570224147)) (node (lf 16040583343) (lf 1008926169741606952) (lf 16040583343) (lf 16040583343)) (node (lf 9003002017000365523092) (lf 134705745264708) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3211543) (lf 6125057705276382412822) (lf 3211543) (lf 3211543))) (node (node (lf 8043618172539877081226) (lf 1053962168901124186) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 846779546229620890) (lf 8265060179407863906358) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 14967070927) (lf 1044925282630533128) (lf 14967070927) (lf 14967070927)) (node (lf 3277119) (lf 7453376403172240179226) (lf 3277119) (lf 3277119)))) (node (node (node (lf 11074084997) (lf 3187075) (lf 999900283486847014) (lf 11074084997)) (node (lf 15235080355) (lf 1117009263874179096) (lf 15235080355) (lf 15235080355)) (node (lf 1026932878448541828) (lf 8486484170782192386124) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 13355992209000575549482) (lf 7453250294686092181516) (lf 13355992209000575549482) (lf 13355992209000575549482))) (node (node (lf 7527046286980976582794) (lf 981870486713761803) (lf 936856487383826494) (lf 7527046286980976582794)) (node (lf 6862972516324592599178) (lf 8634103132980131954716) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7449731147) (lf 134705744871444) (lf 7449731147) (lf 7449731147)) (node (lf 3113082) (lf 8191102047635353419796) (lf 3113082) (lf 3113082))) (node (node (lf 5704458261) (lf 954865381221548043) (lf 5704458261) (lf 5704458261)) (node (lf 12550824099) (lf 837764093523214380) (lf 12550824099) (lf 12550824099)) (node (lf 16644833492) (lf 7231754255613330292744) (lf 16644833492) (lf 16644833492)) (node (lf 3490077) (lf 7453277321781414592534) (lf 3490077) (lf 3490077))) (node (node (lf 121506572230797) (lf 819740897712504856) (lf 121506572230797) (lf 121506572230797)) (node (lf 12819325087) (lf 8634103147273783115830) (lf 12819325087) (lf 12819325087)) (node (lf 15101304993) (lf 891813890416492552) (lf 15101304993) (lf 15101304993)) (node (lf 3195211) (lf 7453250305681208459296) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1368199) (lf 85770966892568) (lf 1044931881982099498) (lf 1368199)) (node (lf 125355399856260) (lf 981870486713860124) (lf 125355399856260) (lf 125355399856260)) (node (lf 180324806459400) (lf 9150593983432754987092) (lf 180324806459400) (lf 180324806459400)) (node (lf 61030076833839) (lf 127557308612620) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1433739) (lf 9060286504) (lf 936859786455629894) (lf 1433739)) (node (lf 103915460059301) (lf 981884780365135912) (lf 103915460059301) (lf 103915460059301)) (node (lf 123159329751244) (lf 134705744969760) (lf 123159329751244) (lf 123159329751244)) (node (lf 3252619) (lf 936856484565254164) (lf 3252619) (lf 3252619))) (node (node (lf 10256632915856673923078) (lf 119855827861576) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 101717107957927) (lf 8043735273822407524396) (lf 101717107957927) (lf 101717107957927)) (node (lf 999920078253867210) (lf 1044916486537379848) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3162411) (lf 936857584211116054) (lf 3162411) (lf 3162411))) (node (node (lf 2214846487) (lf 119852807553048) (lf 2214846487) (lf 2214846487)) (node (lf 12819308705) (lf 8043735281518988918842) (lf 12819308705) (lf 12819308705)) (node (lf 15504007363) (lf 5534689831825006821388) (lf 15504007363) (lf 15504007363)) (node (lf 3440987) (lf 8191237162221244547104) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1106053) (lf 3408231) (lf 7453277329477995986980) (lf 1106053)) (node (lf 1318945) (lf 102259413696536) (lf 1318945) (lf 1318945)) (node (lf 15235326147) (lf 1026932871938015304) (lf 15235326147) (lf 15235326147)) (node (lf 65428391780423) (lf 6493929530858903093260) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 352267) (lf 116553869885447) (lf 7453367408067613327408) (lf 352267)) (node (lf 1035927981531652230) (lf 7822257242551085383708) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8043708269824413548682) (lf 9150639029324633423974) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1007667) (lf 7453178241490100633620) (lf 1007667) (lf 1007667))) (node (node (lf 10805715081) (lf 1008900880973791243) (lf 10805715081) (lf 10805715081)) (node (lf 4228243495) (lf 136347495497768) (lf 4228243495) (lf 4228243495)) (node (lf 14698569875) (lf 134703329247300) (lf 14698569875) (lf 14698569875)) (node (lf 3326221) (lf 936833394954944534) (lf 3326221) (lf 3326221))) (node (node (lf 85232590957989897477251082) (lf 1008922874092453972) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 11585104751532957909018) (lf 8412553067204515938358) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1576312102422429726) (lf 6493974564656153624584) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3359031) (lf 828755800259641370) (lf 3359031) (lf 3359031)))) (node (node (node (lf 872488965) (lf 3506545) (lf 7453250308979743342630) (lf 872488965)) (node (lf 1008894837821505680) (lf 136347495497752) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 46734412128261) (lf 1053965465221333064) (lf 46734412128261) (lf 46734412128261)) (node (lf 1044962122311188646) (lf 7305631306099873546252) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 81000834017453136196747268) (lf 136348770959384) (lf 127556503666756) (lf 81000834017453136196747268)) (node (lf 58827831861283) (lf 8486457122796149047324) (lf 58827831861283) (lf 58827831861283)) (node (lf 121510062301381) (lf 1103492968776024076) (lf 121510062301381) (lf 121510062301381)) (node (lf 8121147447) (lf 6272631656766815633428) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013707411) (lf 1008906378532012043) (lf 12013707411) (lf 12013707411)) (node (lf 11215841098488869093392) (lf 1035951066443415592) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1827015) (lf 16443572432) (lf 1827015) (lf 1827015)) (node (lf 3326231) (lf 936838892513165334) (lf 3326231) (lf 3326231))) (node (node (lf 15944730714125) (lf 1117015861950873696) (lf 15944730714125) (lf 15944730714125)) (node (lf 12685107357) (lf 8265096208204882935862) (lf 12685107357) (lf 12685107357)) (node (lf 1843297) (lf 936839991085285384) (lf 1843297) (lf 1843297)) (node (lf 3195205) (lf 6125057710773940551712) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13221601413) (lf 3416479) (lf 7453367402570055188518) (lf 13221601413)) (node (lf 1351717) (lf 1053962166686400536) (lf 1351717) (lf 1351717)) (node (lf 43435608825923) (lf 9150593979034708475980) (lf 43435608825923) (lf 43435608825923)) (node (lf 131407411962059) (lf 1044931879968833548) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 385041) (lf 1008892087766876188) (lf 936857586895470654) (lf 385041)) (node (lf 8633913991695749628042) (lf 819749693805658152) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14027448523) (lf 1103492969447112726) (lf 14027448523) (lf 14027448523)) (node (lf 16376365244) (lf 7305703368091958116372) (lf 16376365244) (lf 16376365244))) (node (node (lf 117108525670533) (lf 1008908580441292858) (lf 117108525670533) (lf 117108525670533)) (node (lf 20669939748) (lf 8633913990591875072044) (lf 20669939748) (lf 20669939748)) (node (lf 50033349713947) (lf 5534689829625983565832) (lf 50033349713947) (lf 50033349713947)) (node (lf 3244321) (lf 909828289865531414) (lf 3244321) (lf 3244321))) (node (node (lf 103914654638221) (lf 981870486713761816) (lf 103914654638221) (lf 103914654638221)) (node (lf 1564847) (lf 918836583665827898) (lf 1564847) (lf 1564847)) (node (lf 1859683) (lf 127555697967112) (lf 1859683) (lf 1859683)) (node (lf 3375437) (lf 936845490254118944) (lf 3375437) (lf 3375437)))) (node (node (node (lf 22541666230281) (lf 2684551179) (lf 7453340383171314171946) (lf 22541666230281)) (node (lf 25841275035683) (lf 1116978477548240924) (lf 25841275035683) (lf 25841275035683)) (node (lf 58829979623499) (lf 9150639019429028773972) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040943823) (lf 6124994653782087483412) (lf 16040943823) (lf 16040943823))) (node (node (lf 1695879) (lf 123154362794024) (lf 130857454665838) (lf 1695879)) (node (lf 97318390243469) (lf 1116992771199516712) (lf 97318390243469) (lf 97318390243469)) (node (lf 123159329751184) (lf 1103490771363348516) (lf 123159329751184) (lf 123159329751184)) (node (lf 3318163) (lf 936857584076898324) (lf 3318163) (lf 3318163))) (node (node (lf 12282224791) (lf 123154631229512) (lf 12282224791) (lf 12282224791)) (node (lf 101717107859607) (lf 8634031084182186917932) (lf 101717107859607) (lf 101717107859607)) (node (lf 999919527894007962) (lf 6124994647185017716744) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3309867) (lf 1044946174291296278) (lf 3309867) (lf 3309867))) (node (node (lf 4228112411) (lf 128649974317080) (lf 4228112411) (lf 4228112411)) (node (lf 12685025441) (lf 8634031091878768312378) (lf 12685025441) (lf 12685025441)) (node (lf 8634112179769926238370) (lf 6124985642184786214924) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3277151) (lf 936859783905493024) (lf 3277151) (lf 3277151)))))) (node (node (node (node (node (lf 286725) (lf 3473761) (lf 828753601907441700) (lf 286725)) (node (lf 10805829787) (lf 1008900880973791256) (lf 10805829787) (lf 10805829787)) (node (lf 104465954111648) (lf 9150566947541339553850) (lf 104465954111648) (lf 104465954111648)) (node (lf 195719848296484) (lf 7231790286609372577804) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 79791760605864921497911300) (lf 100064618266648) (lf 936859784576581674) (lf 79791760605864921497911300)) (node (lf 56628003266595) (lf 8633850931400998748188) (lf 56628003266595) (lf 56628003266595)) (node (lf 99740291233317385788735498) (lf 8634103167064992415834) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 3014766) (lf 7453160227091591118868) (lf 3014766) (lf 3014766))) (node (node (lf 1187857) (lf 136347495235595) (lf 1187857) (lf 1187857)) (node (lf 846773498580123788) (lf 1008908577555300392) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 5704933395) (lf 101166210834470) (lf 5704933395) (lf 5704933395)) (node (lf 3178761) (lf 8781559987581718446100) (lf 3178761) (lf 3178761))) (node (node (lf 18143619751945) (lf 126452897726536) (lf 18143619751945) (lf 18143619751945)) (node (lf 855785096552530086) (lf 8412724198492798189612) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 15101305045) (lf 7305586267904576503816) (lf 15101305045) (lf 15101305045)) (node (lf 3506477) (lf 828750302701420570) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1204359) (lf 3441003) (lf 114361558663204) (lf 1204359)) (node (lf 87046200935750735069642768) (lf 1026922976333217816) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 15235375299) (lf 1008922871206674504) (lf 15235375299) (lf 15235375299)) (node (lf 128108608643271) (lf 8191029985643268849676) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1663115) (lf 119852807421963) (lf 936859784979234864) (lf 1663115)) (node (lf 26940786647049) (lf 918820090991411228) (lf 26940786647049) (lf 26940786647049)) (node (lf 1679437) (lf 134702523547656) (lf 1679437) (lf 1679437)) (node (lf 2007267) (lf 6272613642368306118676) (lf 2007267) (lf 2007267))) (node (node (lf 14027202705) (lf 1116987273641295883) (lf 14027202705) (lf 14027202705)) (node (lf 12819243183) (lf 1053954470104891432) (lf 12819243183) (lf 12819243183)) (node (lf 1531270608053633044) (lf 16443572408) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3293455) (lf 7010483406417541988374) (lf 3293455) (lf 3293455))) (node (node (lf 120407060603027) (lf 1117009264881107028) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015911276715) (lf 981884780365283382) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101321423) (lf 8191075019440519381000) (lf 15101321423) (lf 15101321423)) (node (lf 3440955) (lf 114361558581274) (lf 3440955) (lf 3440955)))) (node (node (node (lf 2483134469) (lf 3375481) (lf 1044931881713664038) (lf 2483134469)) (node (lf 2886000675) (lf 1035940071326973976) (lf 2886000675) (lf 2886000675)) (node (lf 125908377182403) (lf 1053968763756265544) (lf 125908377182403) (lf 125908377182403)) (node (lf 15638249700) (lf 7453223273088327909388) (lf 15638249700) (lf 15638249700))) (node (node (lf 95118293049477) (lf 819740903416971292) (lf 114362766786634) (lf 95118293049477)) (node (lf 102816082665643) (lf 8486484144393913319452) (lf 102816082665643) (lf 102816082665643)) (node (lf 936861435992506508) (lf 747678910258659348) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 25233924214) (lf 936838892378947604) (lf 25233924214) (lf 25233924214))) (node (node (lf 12013756563) (lf 1053942375476805643) (lf 12013756563) (lf 12013756563)) (node (lf 450611) (lf 1117019159478976552) (lf 450611) (lf 450611)) (node (lf 14161600663) (lf 5534653800828964536328) (lf 14161600663) (lf 14161600663)) (node (lf 3195163) (lf 7453232285785140805654) (lf 3195163) (lf 3195163))) (node (node (lf 1279039888305586188) (lf 1117018061242564708) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 11732412989545260630046) (lf 8412697182392592056374) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15101321437) (lf 828759097586614280) (lf 15101321437) (lf 15101321437)) (node (lf 3260743) (lf 828753601639006240) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1105927) (lf 3383707) (lf 936859784308146214) (lf 1105927)) (node (lf 6778298373) (lf 1117018059967332376) (lf 6778298373) (lf 6778298373)) (node (lf 98531217785703672605851654) (lf 8412697198885266473044) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 130857655943338) (lf 7453340366678639755276) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 81605370723245044590002182) (lf 1116978477548142603) (lf 1044943978355015748) (lf 81605370723245044590002182)) (node (lf 26941055082509) (lf 981879282806915112) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966972619) (lf 1103492969715548186) (lf 14966972619) (lf 14966972619)) (node (lf 15973728446) (lf 909828289731313684) (lf 15973728446) (lf 15973728446))) (node (node (lf 954848892909928580) (lf 1053944576715079738) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 34638307680295) (lf 1008900880974020652) (lf 34638307680295) (lf 34638307680295)) (node (lf 122610379350219) (lf 6493920521460625080328) (lf 122610379350219) (lf 122610379350219)) (node (lf 3211559) (lf 8191210135125922136086) (lf 3211559) (lf 3211559))) (node (node (lf 8117288054694580748428) (lf 1116978477548142616) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12819325103) (lf 1035930175722291258) (lf 12819325103) (lf 12819325103)) (node (lf 6913024067) (lf 7453376393276635529224) (lf 6913024067) (lf 6913024067)) (node (lf 3391829) (lf 999900283084193824) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 155659) (lf 3375461) (lf 1044926384021225508) (lf 155659)) (node (lf 10671579287) (lf 837769590141796376) (lf 10671579287) (lf 10671579287)) (node (lf 5033730115) (lf 9150593969139103825978) (lf 5033730115) (lf 5033730115)) (node (lf 128108474179749) (lf 8191020978444014092300) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 79174032212100) (lf 102258473893899) (lf 855785096081817648) (lf 79174032212100)) (node (lf 88859811120685952419553286) (lf 7822239228152575868956) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 120410282221763) (lf 8634103170363527299168) (lf 120410282221763) (lf 120410282221763)) (node (lf 3014704) (lf 5903651739295679725588) (lf 3014704) (lf 3014704))) (node (node (lf 2214731785) (lf 837764092583575563) (lf 2214731785) (lf 2214731785)) (node (lf 3288719403) (lf 112155286896680) (lf 3288719403) (lf 3288719403)) (node (lf 14698586323) (lf 127554489901094) (lf 14698586323) (lf 14698586323)) (node (lf 3293449) (lf 5903651740395191353366) (lf 3293449) (lf 3293449))) (node (node (lf 50029725442067) (lf 981896874993221643) (lf 50029725442067) (lf 50029725442067)) (node (lf 855784546461073558) (lf 9150611975841031946284) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14832803997) (lf 1044917586049024008) (lf 14832803997) (lf 14832803997)) (node (lf 3309873) (lf 828752501724708890) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1335435) (lf 3285391) (lf 936856485638996004) (lf 1335435)) (node (lf 10805829789) (lf 112155286896664) (lf 10805829789) (lf 10805829789)) (node (lf 46734143692867) (lf 1117009263874179144) (lf 46734143692867) (lf 46734143692867)) (node (lf 128108608413863) (lf 828747003226963980) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 42333143932933) (lf 125351036649479) (lf 127557308907568) (lf 42333143932933)) (node (lf 1333091880732491784) (lf 1035913683047874588) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 1495237412451287052) (lf 134704134160392) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1859763) (lf 7231844334202947633172) (lf 1859763) (lf 1859763))) (node (node (lf 1812111379) (lf 100064618414134) (lf 1812111379) (lf 1812111379)) (node (lf 16040452267) (lf 1026937269984591912) (lf 16040452267) (lf 16040452267)) (node (lf 14832804037) (lf 134705745215550) (lf 14832804037) (lf 14832804037)) (node (lf 3227925) (lf 936836693489877014) (lf 3227925) (lf 3227925))) (node (node (lf 8043492070650799079562) (lf 1008926172627337306) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 855787295844221098) (lf 1116992771199664182) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 14967070927) (lf 828752500516749320) (lf 14967070927) (lf 14967070927)) (node (lf 3162431) (lf 7453367395972985421850) (lf 3162431) (lf 3162431)))) (node (node (node (lf 4630814725) (lf 3473785) (lf 891813892429758502) (lf 4630814725)) (node (lf 15235063971) (lf 1026937269984591896) (lf 15235063971) (lf 15235063971)) (node (lf 125908377182341) (lf 8412670172889455689804) (lf 125908377182341) (lf 125908377182341)) (node (lf 1925227) (lf 7305658327697637818380) (lf 1925227) (lf 1925227))) (node (node (lf 6346382602072256233604) (lf 954848891969896476) (lf 15570960568) (lf 6346382602072256233604)) (node (lf 129205167038635) (lf 8486511165991677591580) (lf 129205167038635) (lf 129205167038635)) (node (lf 1695823) (lf 1103490770289606676) (lf 1695823) (lf 1695823)) (node (lf 1007723) (lf 7305658332095684329492) (lf 1007723) (lf 1007723))) (node (node (lf 1946329107) (lf 102263641669690) (lf 1946329107) (lf 1946329107)) (node (lf 12550856883) (lf 8412535047308448284716) (lf 12550856883) (lf 12550856883)) (node (lf 2040021) (lf 6272523563778688778248) (lf 2040021) (lf 2040021)) (node (lf 3375389) (lf 7453250300183650320406) (lf 3375389) (lf 3375389))) (node (node (lf 86322065875085) (lf 1117021359777448042) (lf 86322065875085) (lf 86322065875085)) (node (lf 11732412989545260630046) (lf 8634085132875273601078) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15101321377) (lf 1044931879700398088) (lf 15101321377) (lf 15101321377)) (node (lf 3457353) (lf 936839992695898144) (lf 3457353) (lf 3457353)))) (node (node (node (lf 581639) (lf 112159246352395) (lf 127557308825638) (lf 581639)) (node (lf 94569074278532) (lf 819740897712603164) (lf 94569074278532) (lf 94569074278532)) (node (lf 1035941177349128326) (lf 8412724220483030745172) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7449960551) (lf 936857583540027404) (lf 7449960551) (lf 7449960551))) (node (node (lf 1433745) (lf 100059182333963) (lf 127557309071428) (lf 1433745)) (node (lf 1351106279510409228) (lf 837769590141796392) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 16040845519) (lf 1103490771094913056) (lf 16040845519) (lf 16040845519)) (node (lf 3195139) (lf 7305766418486741418004) (lf 3195139) (lf 3195139))) (node (node (lf 30238650343447) (lf 112159514787912) (lf 30238650343447) (lf 30238650343447)) (node (lf 11437512784544503578662) (lf 7822338316140471222316) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122610245066955) (lf 7453151213295266594824) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326247) (lf 8191237156723686408214) (lf 3326247) (lf 3326247))) (node (node (lf 8117414157133615890572) (lf 4832165912) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12819341489) (lf 8043699252721969889338) (lf 12819341489) (lf 12819341489)) (node (lf 15369789635) (lf 1044946173351772168) (lf 15369789635) (lf 15369789635)) (node (lf 3539285) (lf 7305793446681575456800) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 548883) (lf 3506533) (lf 1044928583044513828) (lf 548883)) (node (lf 14966579351) (lf 1008906378532012056) (lf 14966579351) (lf 14966579351)) (node (lf 13356277955) (lf 9150639005135377612858) (lf 13356277955) (lf 13356277955)) (node (lf 1099005867796758692) (lf 6051207673089068548108) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 1138699) (lf 9328721944) (lf 127555698294832) (lf 1138699)) (node (lf 819750800901554310) (lf 8633895967397272535068) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 129206509461699) (lf 9150639026026098540640) (lf 129206509461699) (lf 129206509461699)) (node (lf 974899) (lf 828747003763834900) (lf 974899) (lf 974899))) (node (node (lf 10805715085) (lf 954857688331354156) (lf 10805715085) (lf 10805715085)) (node (lf 3154468903) (lf 125351037042728) (lf 3154468903) (lf 3154468903)) (node (lf 1728707) (lf 134705745051690) (lf 1728707) (lf 1728707)) (node (lf 3244301) (lf 7231817313704694988822) (lf 3244301) (lf 3244301))) (node (node (lf 50031738707987) (lf 1117004867103031372) (lf 50031738707987) (lf 50031738707987)) (node (lf 34638576050203) (lf 7527109351664846848054) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690034767) (lf 7453178234893030866952) (lf 53332690034767) (lf 53332690034767)) (node (lf 3473717) (lf 828753601236353050) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1597603) (lf 3441009) (lf 127557308809252) (lf 1597603)) (node (lf 123705863938193) (lf 125351037042712) (lf 123705863938193) (lf 123705863938193)) (node (lf 55530505183301) (lf 1053962166686400584) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407143297191) (lf 6272613637970259607564) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 81000833945388945089052676) (lf 136347495104519) (lf 891820490707484740) (lf 81000833945388945089052676)) (node (lf 58826892337187) (lf 8043735265026314502172) (lf 58826892337187) (lf 58826892337187)) (node (lf 114912724082829) (lf 1103472078054785036) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007269) (lf 8191075026037589147668) (lf 2007269) (lf 2007269))) (node (node (lf 5570256915) (lf 954863185889493046) (lf 5570256915) (lf 5570256915)) (node (lf 1450033) (lf 1053962166686400552) (lf 1450033) (lf 1450033)) (node (lf 1827027) (lf 134705745281094) (lf 1827027) (lf 1827027)) (node (lf 3227927) (lf 6272631657866327261206) (lf 3227927) (lf 3227927))) (node (node (lf 1286173) (lf 1117012562409111563) (lf 1286173) (lf 1286173)) (node (lf 855786745484361882) (lf 8412634131997808754742) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14967070879) (lf 828753600028393480) (lf 14967070879) (lf 14967070879)) (node (lf 3309887) (lf 936857584479551514) (lf 3309887) (lf 3309887)))) (node (node (node (lf 13221568645) (lf 3219847) (lf 127555698212902) (lf 13221568645)) (node (lf 12013887651) (lf 1008926169741606936) (lf 12013887651) (lf 12013887651)) (node (lf 1026937276495052932) (lf 9150566957436944203852) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13355992209000575352874) (lf 1044928581433901068) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 7527046286980775231620) (lf 981870490002604060) (lf 8191237178713918963774) (lf 7527046286980775231620)) (node (lf 8633859947400709554314) (lf 9150611967044938924060) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6375989319) (lf 127553281941524) (lf 6375989319) (lf 6375989319)) (node (lf 2007261) (lf 1044926382947483668) (lf 2007261) (lf 2007261))) (node (node (lf 5704491029) (lf 954865384912748602) (lf 5704491029) (lf 5704491029)) (node (lf 12550824083) (lf 8043618180232095678508) (lf 12550824083) (lf 12550824083)) (node (lf 1794139) (lf 7305541231908302716936) (lf 1794139) (lf 1794139)) (node (lf 3522845) (lf 936845489583030294) (lf 3522845) (lf 3522845))) (node (node (lf 88521223348365) (lf 837755296490422296) (lf 88521223348365) (lf 88521223348365)) (node (lf 1564859) (lf 9150611981338590085174) (lf 1564859) (lf 1564859)) (node (lf 123709890896033) (lf 909828288926007304) (lf 123709890896033) (lf 123709890896033)) (node (lf 3244363) (lf 7231916398394055458848) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1630343) (lf 85763786211339) (lf 909828291207708714) (lf 1630343)) (node (lf 1026915284114751620) (lf 1008892084880736284) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1663051) (lf 9150611997831264501844) (lf 1663051) (lf 1663051)) (node (lf 13503516619794991923246) (lf 5682272796012252938260) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1695883) (lf 116557292929064) (lf 127557309087814) (lf 1695883)) (node (lf 95119232770189) (lf 1026920777309929512) (lf 95119232770189) (lf 95119232770189)) (node (lf 1008921229322190992) (lf 134702523777060) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3260675) (lf 8191237155624174780436) (lf 3260675) (lf 3260675))) (node (node (lf 10256632915856606773254) (lf 119852807815179) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 101717107957911) (lf 8265096202707324796972) (lf 101717107957911) (lf 101717107957911)) (node (lf 999920078253867162) (lf 5682272789415183171592) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3195179) (lf 8191246163922941165590) (lf 3195179) (lf 3195179))) (node (node (lf 4228128799) (lf 123151745089560) (lf 4228128799) (lf 4228128799)) (node (lf 12819243169) (lf 8265096210403906191418) (lf 12819243169) (lf 12819243169)) (node (lf 15504007331) (lf 5682263784414951669772) (lf 15504007331) (lf 15504007331)) (node (lf 3473755) (lf 1044942876427452448) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1138821) (lf 3424615) (lf 936845490522554404) (lf 1138821)) (node (lf 53328528793625) (lf 918836583665713176) (lf 53328528793625) (lf 53328528793625)) (node (lf 13624729795) (lf 1035940071326974024) (lf 13624729795) (lf 13624729795)) (node (lf 61029808136231) (lf 828744804203675660) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 614411) (lf 116557292929048) (lf 936856486444302384) (lf 614411)) (node (lf 8486322024707295297670) (lf 8043618171436002656284) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8634004080183119200394) (lf 16443572347) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 811091) (lf 936833394820726804) (lf 811091) (lf 811091))) (node (node (lf 11879456905) (lf 1008900883859898412) (lf 11879456905) (lf 11879456905)) (node (lf 7449468967) (lf 954875276826345512) (lf 7449468967) (lf 7449468967)) (node (lf 1744981) (lf 134703463465030) (lf 1744981) (lf 1744981)) (node (lf 3162383) (lf 6051252714582900473878) (lf 3162383) (lf 3162383))) (node (node (lf 85232590957989897410068490) (lf 1026937272601968724) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 11585104749883086422042) (lf 8633913996089433210934) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15101321435) (lf 828750301493461000) (lf 15101321435) (lf 15101321435)) (node (lf 3408183) (lf 7305676349792728727578) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1409359877) (lf 3359091) (lf 828759099599880230) (lf 1409359877)) (node (lf 1335331) (lf 954875276826345496) (lf 1335331) (lf 1335331)) (node (lf 97926090784102505085681668) (lf 1117015860944044104) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1071983720075411622) (lf 7453205258689818394636) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 95117487743109) (lf 85764591550475) (lf 1071964475802632260) (lf 95117487743109)) (node (lf 90067113590792198824411146) (lf 8634031075386093895708) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912724033677) (lf 909804098797781004) (lf 114912724033677) (lf 114912724033677)) (node (lf 7986798647) (lf 6493992585651732906004) (lf 7986798647) (lf 7986798647))) (node (node (lf 14161191059) (lf 1008906381418037302) (lf 14161191059) (lf 14161191059)) (node (lf 11879702701) (lf 1053965465221333032) (lf 11879702701) (lf 11879702701)) (node (lf 1826967) (lf 15570960507) (lf 1826967) (lf 1826967)) (node (lf 3408153) (lf 1044925283570057238) (lf 3408153) (lf 3408153))) (node (node (lf 18143888187405) (lf 1117015860944044043) (lf 18143888187405) (lf 18143888187405)) (node (lf 1548461) (lf 8412670160794827784246) (lf 1548461) (lf 1548461)) (node (lf 23623114846) (lf 1044926382142177288) (lf 23623114846) (lf 23623114846)) (node (lf 3342661) (lf 7305649331493499338784) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11074183301) (lf 3441021) (lf 936856485773213734) (lf 11074183301)) (node (lf 3020234789) (lf 1117012562409111576) (lf 3020234789) (lf 3020234789)) (node (lf 56629748359235) (lf 9150611993433217990732) (lf 56629748359235) (lf 56629748359235)) (node (lf 131407411962027) (lf 891813890684928012) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 647185) (lf 1026906486276390940) (lf 936859785918758974) (lf 647185)) (node (lf 1417261) (lf 837764092583575592) (lf 1417261) (lf 1417261)) (node (lf 14027448519) (lf 134705744887830) (lf 14027448519) (lf 14027448519)) (node (lf 16040845503) (lf 7453277320681902964756) (lf 16040845503) (lf 16040845503))) (node (node (lf 85771907383428) (lf 1026922976333217803) (lf 85771907383428) (lf 85771907383428)) (node (lf 20669939732) (lf 9150422824656682041388) (lf 20669939732) (lf 20669939732)) (node (lf 12765696389844703002698) (lf 5682263782215928414216) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3277089) (lf 114361558548502) (lf 3277089) (lf 3277089))) (node (node (lf 121506840682637) (lf 1008892084880637976) (lf 121506840682637) (lf 121506840682637)) (node (lf 1564831) (lf 954865381221662778) (lf 1564831) (lf 1564831)) (node (lf 6913040483) (lf 7305766411889671651336) (lf 6913040483) (lf 6913040483)) (node (lf 3391821) (lf 882806692772347936) (lf 3391821) (lf 3391821)))) (node (node (node (lf 40134926016521) (lf 9328459800) (lf 7453367404769078444074) (lf 40134926016521)) (node (lf 30239321546787) (lf 774704902646890524) (lf 30239321546787) (lf 30239321546787)) (node (lf 58829979639883) (lf 8412724223781565628506) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040943791) (lf 6493929535256949604372) (lf 16040943791) (lf 16040943791))) (node (node (lf 1433759) (lf 123151745089547) (lf 1433759) (lf 1433759)) (node (lf 103915728511117) (lf 102259413696552) (lf 103915728511117) (lf 103915728511117)) (node (lf 123159329734800) (lf 909817292937314340) (lf 123159329734800) (lf 123159329734800)) (node (lf 3416479) (lf 8191246162823429537812) (lf 3416479) (lf 3416479))) (node (node (lf 819742003734659206) (lf 125351037042695) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015642841255) (lf 9150539918246993887276) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101305051) (lf 6272568599774962565128) (lf 15101305051) (lf 15101305051)) (node (lf 3375405) (lf 8781559988681230073878) (lf 3375405) (lf 3375405))) (node (node (lf 6375596059) (lf 136347495235608) (lf 6375596059) (lf 6375596059)) (node (lf 12416589985) (lf 9150539925943575281722) (lf 12416589985) (lf 12416589985)) (node (lf 1876069) (lf 6272559594774731063308) (lf 1876069) (lf 1876069)) (node (lf 3318163) (lf 8191264183819008819232) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 548869) (lf 3490145) (lf 7305658340891777351716) (lf 548869)) (node (lf 10805829783) (lf 1026915279751708696) (lf 10805829783) (lf 10805829783)) (node (lf 103366442483872) (lf 8412724206189379584058) (lf 103366442483872) (lf 103366442483872)) (node (lf 128108474425541) (lf 7305577262904345001996) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 79791760605869319544422404) (lf 100059182202891) (lf 8191264189316566958122) (lf 79791760605869319544422404)) (node (lf 56628540137507) (lf 9150359765465805717532) (lf 56628540137507) (lf 56628540137507)) (node (lf 113813212455107) (lf 9150612001129799385178) (lf 113813212455107) (lf 113813212455107)) (node (lf 24696963120) (lf 936831195797438484) (lf 24696963120) (lf 24696963120))) (node (node (lf 1140957193) (lf 136348770959400) (lf 1140957193) (lf 1140957193)) (node (lf 846771849111306380) (lf 1026922976333217832) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 6107586627) (lf 1103492970520854566) (lf 6107586627) (lf 6107586627)) (node (lf 3211529) (lf 999913476418420756) (lf 3211529) (lf 3211529))) (node (node (lf 1261025489527668744) (lf 136348502523976) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 855785096552530070) (lf 8486511174787770613804) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 15101305037) (lf 7453160220494521352200) (lf 15101305037) (lf 15101305037)) (node (lf 3178801) (lf 7231844337501482516506) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1335431) (lf 3457387) (lf 127555698196516) (lf 1335431)) (node (lf 10625756950164884652048) (lf 1035930175722176536) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 8338874188302428700867) (lf 1026937269984591944) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 128108608643239) (lf 1044917586317459468) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1155085) (lf 119856096296984) (lf 8191264192615101841456) (lf 1155085)) (node (lf 1333091880732508196) (lf 954848888547246108) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 42336231399437) (lf 1103490769484300296) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007251) (lf 6493974571253223391252) (lf 2007251) (lf 2007251))) (node (node (lf 7674638256168252833928) (lf 1116987274916986924) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16040468655) (lf 1117004865827602472) (lf 16040468655) (lf 16040468655)) (node (lf 186922681532436) (lf 15570763899) (lf 186922681532436) (lf 186922681532436)) (node (lf 3326223) (lf 7231844335302459260950) (lf 3326223) (lf 3326223))) (node (node (lf 120409073885339) (lf 1117009263874179083) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015911276699) (lf 1008906378532159542) (lf 105015911276699) (lf 105015911276699)) (node (lf 1843423) (lf 1044923083607244808) (lf 1843423) (lf 1843423)) (node (lf 3473723) (lf 127555698114586) (lf 3473723) (lf 3473723)))) (node (node (node (lf 4630618117) (lf 3408249) (lf 8781442903887011250214) (lf 4630618117)) (node (lf 11208532131) (lf 1117004865827602456) (lf 11208532131) (lf 11208532131)) (node (lf 125908377247941) (lf 1117021358502264904) (lf 125908377247941) (lf 125908377247941)) (node (lf 136355080093924) (lf 936838891842076684) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 112710479093893) (lf 837755296490422283) (lf 999910180299456586) (lf 112710479093893)) (node (lf 129204361732267) (lf 8634058096983858167836) (lf 129204361732267) (lf 129204361732267)) (node (lf 990906280989769868) (lf 1103475377126588436) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 3080313) (lf 8191093040436098662420) (lf 3080313) (lf 3080313))) (node (node (lf 14161240211) (lf 1053942377691824182) (lf 14161240211) (lf 14161240211)) (node (lf 483379) (lf 1117021358502264872) (lf 483379) (lf 483379)) (node (lf 14966907031) (lf 5682227753418909384712) (lf 14966907031) (lf 14966907031)) (node (lf 3244315) (lf 936839992024809494) (lf 3244315) (lf 3244315))) (node (node (lf 88521223397525) (lf 1053968765970890854) (lf 88521223397525) (lf 88521223397525)) (node (lf 1432179320012849198) (lf 8634058111277509328950) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 123710025212113) (lf 7305703361494888349704) (lf 123710025212113) (lf 123710025212113)) (node (lf 3293511) (lf 7231871362397781671968) (lf 3293511) (lf 3293511)))) (node (node (node (lf 73735) (lf 9059893259) (lf 8191264187117543702566) (lf 73735)) (node (lf 88255274378863047984037892) (lf 1117019159478976536) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12027736546106405347334) (lf 8486484175180238897236) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 129207784521898) (lf 7453367388276404027404) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 1187979) (lf 1116978478823964700) (lf 936859786321412164) (lf 1187979)) (node (lf 1351106279510458404) (lf 1008900880973791272) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 16040714443) (lf 909811795379175450) (lf 16040714443) (lf 16040714443)) (node (lf 15973728446) (lf 114361558532116) (lf 15973728446) (lf 15973728446))) (node (node (lf 116558702747780) (lf 1116994970222805003) (lf 116558702747780) (lf 116558702747780)) (node (lf 30239992635415) (lf 1026915279751938092) (lf 30239992635415) (lf 30239992635415)) (node (lf 122610379350171) (lf 828743704423596040) (lf 122610379350171) (lf 122610379350171)) (node (lf 3227943) (lf 7305793441184017317910) (lf 3227943) (lf 3227943))) (node (node (lf 8117414157133615939732) (lf 94560953106456) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12819325087) (lf 1053944574500208698) (lf 12819325087) (lf 12819325087)) (node (lf 7181459523) (lf 936857583271591944) (lf 7181459523) (lf 7181459523)) (node (lf 3424597) (lf 127555698163744) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 286731) (lf 3391845) (lf 828755800930730020) (lf 286731)) (node (lf 12819095707) (lf 100060390408216) (lf 12819095707) (lf 12819095707)) (node (lf 5033746499) (lf 8634103149472806371386) (lf 5033746499) (lf 5033746499)) (node (lf 1099005867797004484) (lf 1044916486805815308) (lf 1099005867797004484) (lf 1099005867797004484))) (node (node (lf 79174032212100) (lf 102263909990424) (lf 882806693846089776) (lf 79174032212100)) (node (lf 88859811120685952352403462) (lf 8043600157037493141532) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129206375243971) (lf 9150612004428334268512) (lf 129206375243971) (lf 129206375243971)) (node (lf 1007735) (lf 6051225691885624573972) (lf 1007735) (lf 1007735))) (node (node (lf 3288473609) (lf 837764098019508268) (lf 3288473609) (lf 3288473609)) (node (lf 3288719399) (lf 116553870278696) (lf 3288719399) (lf 3288719399)) (node (lf 14295916739) (lf 101166479269930) (lf 14295916739) (lf 14295916739)) (node (lf 3326217) (lf 6051225692985136201750) (lf 3326217) (lf 3326217))) (node (node (lf 50031738724379) (lf 1008918476045942860) (lf 50031738724379) (lf 50031738724379)) (node (lf 16711622839) (lf 9150620983040286703660) (lf 16711622839) (lf 16711622839)) (node (lf 14832738461) (lf 5903651732698609958920) (lf 14832738461) (lf 14832738461)) (node (lf 3375413) (lf 7305649328194964455450) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1597579) (lf 3309935) (lf 7453376408669798318116) (lf 1597579)) (node (lf 123705863954589) (lf 116553870278680) (lf 123705863954589) (lf 123705863954589)) (node (lf 46734412128323) (lf 1008926169741606984) (lf 46734412128323) (lf 46734412128323)) (node (lf 131407143526599) (lf 7231817308207136849932) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 42334217674757) (lf 125353386082328) (lf 909831590682116158) (lf 42334217674757)) (node (lf 1400875) (lf 1116978477548503068) (lf 1400875) (lf 1400875)) (node (lf 182524098150412) (lf 134705744773128) (lf 182524098150412) (lf 182524098150412)) (node (lf 1728691) (lf 7305631310497920057364) (lf 1728691) (lf 1728691))) (node (node (lf 1812127763) (lf 100064886849590) (lf 1812127763) (lf 1812127763)) (node (lf 12819226791) (lf 1053958868151468072) (lf 12819226791) (lf 12819226791)) (node (lf 14832803989) (lf 1103492972534120516) (lf 14832803989) (lf 14832803989)) (node (lf 3293461) (lf 8191075027137100775446) (lf 3293461) (lf 3293461))) (node (node (lf 8043618172539944263818) (lf 1026940571136852058) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 855787295844221082) (lf 7822338321638029361206) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1827035) (lf 7453223270889304653832) (lf 1827035) (lf 1827035)) (node (lf 3211583) (lf 936856484967907354) (lf 3211583) (lf 3211583)))) (node (node (node (lf 9463472261) (lf 3506553) (lf 909828290939273254) (lf 9463472261)) (node (lf 11476983971) (lf 1035944469373550616) (lf 11476983971) (lf 11476983971)) (node (lf 1026937276964839618) (lf 9150539935839179931724) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 61030076604459) (lf 7453232280287582666764) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 7526974222789667537028) (lf 954848888546885643) (lf 130855843856494) (lf 7526974222789667537028)) (node (lf 129205167055019) (lf 8634085118581622439964) (lf 129205167055019) (lf 129205167055019)) (node (lf 5302214727) (lf 1103492969312894996) (lf 5302214727) (lf 5302214727)) (node (lf 1007707) (lf 7453232284685629177876) (lf 1007707) (lf 1007707))) (node (node (lf 1946361877) (lf 102263910105146) (lf 1946361877) (lf 1946361877)) (node (lf 12282388643) (lf 8633895976193365557292) (lf 12282388643) (lf 12282388643)) (node (lf 2040033) (lf 6493884492663606050824) (lf 2040033) (lf 2040033)) (node (lf 3391773) (lf 828759098526138390) (lf 3391773) (lf 3391773))) (node (node (lf 121506572230805) (lf 85764591550488) (lf 121506572230805) (lf 121506572230805)) (node (lf 12819325111) (lf 9150593966940080570422) (lf 12819325111) (lf 12819325111)) (node (lf 123710025113761) (lf 855785093397463048) (lf 123710025113761) (lf 123710025113761)) (node (lf 3490121) (lf 1044926383752790048) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1122439) (lf 136348770959367) (lf 7305703380186586021930) (lf 1122439)) (node (lf 125355869642914) (lf 837755296490520604) (lf 125355869642914) (lf 125355869642914)) (node (lf 40136939708425) (lf 8486511196778003169364) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449960527) (lf 8191264172823892541452) (lf 7449960527) (lf 7449960527))) (node (node (lf 1695889) (lf 102258474024971) (lf 1044957172494745668) (lf 1695889)) (node (lf 97318390292645) (lf 100060390408232) (lf 97318390292645) (lf 97318390292645)) (node (lf 123709085573325) (lf 1103492970118201376) (lf 123709085573325) (lf 123709085573325)) (node (lf 3219847) (lf 7453340371076686266388) (lf 3219847) (lf 3219847))) (node (node (lf 84022336846697872777953286) (lf 116557292929096) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11437512784544503578646) (lf 8043699245025388494892) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122610245066907) (lf 936830095480487944) (lf 122610245066907) (lf 122610245066907)) (node (lf 3408169) (lf 1044942875756363798) (lf 3408169) (lf 3408169))) (node (node (lf 1302559) (lf 112155286634520) (lf 1302559) (lf 1302559)) (node (lf 12819341473) (lf 8265060181606887161914) (lf 12819341473) (lf 12819341473)) (node (lf 15369789603) (lf 8781559980984648679432) (lf 15369789603) (lf 15369789603)) (node (lf 3359067) (lf 7453367399271520305184) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 548899) (lf 3539301) (lf 828759099465662500) (lf 548899)) (node (lf 14966841503) (lf 1053942375476805656) (lf 14966841503) (lf 14966841503)) (node (lf 13624713411) (lf 954875276826345544) (lf 13624713411) (lf 13624713411)) (node (lf 1892455) (lf 6124994649384040972300) (lf 1892455) (lf 1892455))) (node (node (lf 106507) (lf 112159246352408) (lf 7305766433879904206896) (lf 106507)) (node (lf 1035923583015338118) (lf 9150404801462079504412) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 129207314800843) (lf 9150621013826612281444) (lf 129207314800843) (lf 129207314800843)) (node (lf 1007715) (lf 7231817312605183361044) (lf 1007715) (lf 1007715))) (node (node (lf 11879456909) (lf 981879282806915083) (lf 11879456909) (lf 11879456909)) (node (lf 4228243499) (lf 126450682888232) (lf 4228243499) (lf 4228243499)) (node (lf 1728659) (lf 1103492971191943216) (lf 1728659) (lf 1728659)) (node (lf 3260685) (lf 7305604289999667413014) (lf 3260685) (lf 3260685))) (node (node (lf 85231410240267290920763402) (lf 981901273039798283) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 32439015923739) (lf 7822257256844736544822) (lf 32439015923739) (lf 32439015923739)) (node (lf 12913153249393756454942) (lf 6051252706886319079432) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3506485) (lf 7305658335394219212826) (lf 3506485) (lf 3506485)))) (node (node (node (lf 7158066364012550996100) (lf 3457393) (lf 6494019617145101828134) (lf 7158066364012550996100)) (node (lf 15100813469) (lf 126450682888216) (lf 15100813469) (lf 15100813469)) (node (lf 55531042054213) (lf 1117012562409111624) (lf 55531042054213) (lf 55531042054213)) (node (lf 1071984270166999238) (lf 828750301761896460) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 81000834017446539126980612) (lf 136348502523928) (lf 909834889216999492) (lf 81000834017446539126980612)) (node (lf 58827831877675) (lf 8265096193911231774748) (lf 58827831877675) (lf 58827831877675)) (node (lf 121509793849541) (lf 1103475376589717516) (lf 121509793849541) (lf 121509793849541)) (node (lf 2007253) (lf 1044923084412551188) (lf 2007253) (lf 2007253))) (node (node (lf 10134659219) (lf 981884780365135883) (lf 10134659219) (lf 10134659219)) (node (lf 3288719401) (lf 1117012562409111592) (lf 3288719401) (lf 3288719401)) (node (lf 1728711) (lf 134705745313866) (lf 1728711) (lf 1728711)) (node (lf 3277079) (lf 6493992586751244533782) (lf 3277079) (lf 3277079))) (node (node (lf 18143888236565) (lf 1117012563684425818) (lf 18143888236565) (lf 18143888236565)) (node (lf 1548475) (lf 8633995060882726027318) (lf 1548475) (lf 1548475)) (node (lf 1827023) (lf 7305658325498614562824) (lf 1827023) (lf 1827023)) (node (lf 3350935) (lf 936859783502839834) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000375941) (lf 3375485) (lf 1071957877524906022) (lf 10000375941)) (node (lf 15235113123) (lf 1026940568519524376) (lf 15235113123) (lf 15235113123)) (node (lf 8412670172895966150788) (lf 8412724216084984234060) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13355992207350703931434) (lf 7305703363693911605260) (lf 13355992207350703931434) (lf 13355992207350703931434))) (node (node (lf 139275) (lf 1008892087498440732) (lf 1044942878440718398) (lf 139275)) (node (lf 8633913991695816810634) (lf 9150620974244193681436) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 7449731143) (lf 101165137092630) (lf 7449731143) (lf 7449731143)) (node (lf 2007229) (lf 6494019607249497178132) (lf 2007229) (lf 2007229))) (node (node (lf 83418980732527781374738436) (lf 981886979388424203) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 837769598262853778) (lf 8264979109117012951084) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 52232909905947) (lf 7453115184498247565320) (lf 52232909905947) (lf 52232909905947)) (node (lf 3178785) (lf 882806692101259286) (lf 3178785) (lf 3178785))) (node (node (lf 103914654638229) (lf 85766739034136) (lf 103914654638229) (lf 103914654638229)) (node (lf 12819292319) (lf 9150620988537844842550) (lf 12819292319) (lf 12819292319)) (node (lf 15101206689) (lf 114361558433800) (lf 15101206689) (lf 15101206689)) (node (lf 3260747) (lf 7305703374689027883040) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1122313) (lf 85771235328024) (lf 114361558712362) (lf 1122313)) (node (lf 125355869642884) (lf 1026906483658653724) (lf 125355869642884) (lf 125355869642884)) (node (lf 50033081294923) (lf 8634112170965712289876) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040943847) (lf 5903633724897170210836) (lf 16040943847) (lf 16040943847))) (node (node (lf 1302663) (lf 116557561364520) (lf 999913480042299466) (lf 1302663)) (node (lf 103915460059277) (lf 1035927976698888232) (lf 103915460059277) (lf 103915460059277)) (node (lf 114912791199888) (lf 101166076616740) (lf 114912791199888) (lf 114912791199888)) (node (lf 3285391) (lf 1044942875622146068) (lf 3285391) (lf 3285391))) (node (node (lf 100615985488019) (lf 119856096297032) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015777091751) (lf 8412670155297269645356) (lf 105015777091751) (lf 105015777091751)) (node (lf 999920078253801626) (lf 5903633718300100444168) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3244331) (lf 936859783234404374) (lf 3244331) (lf 3244331))) (node (node (lf 6375612447) (lf 125351036780568) (lf 6375612447) (lf 6375612447)) (node (lf 12685090993) (lf 8412670162993851039802) (lf 12685090993) (lf 12685090993)) (node (lf 15772442819) (lf 5903624713299868942348) (lf 15772442819) (lf 15772442819)) (node (lf 3490139) (lf 7453376406470775062560) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1204357) (lf 3457383) (lf 1044931881579446308) (lf 1204357)) (node (lf 53328528777241) (lf 954865381221548056) (lf 53328528777241) (lf 53328528777241)) (node (lf 14161600707) (lf 1053954470104891464) (lf 14161600707) (lf 14161600707)) (node (lf 65427854647335) (lf 7231799293808627335180) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1155211) (lf 116553869885451) (lf 8191237171017337569328) (lf 1155211)) (node (lf 26940786663461) (lf 8264979100320919928860) (lf 26940786663461) (lf 26940786663461)) (node (lf 8634058124478226456714) (lf 1103463281693196296) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 811059) (lf 8191048004439824875540) (lf 811059) (lf 811059))) (node (node (lf 14026940553) (lf 1026915279751708683) (lf 14026940553) (lf 14026940553)) (node (lf 7449600047) (lf 981896874993221672) (lf 7449600047) (lf 7449600047)) (node (lf 46734814781461) (lf 134703731900490) (lf 46734814781461) (lf 46734814781461)) (node (lf 3211535) (lf 6125039690877872898070) (lf 3211535) (lf 3211535))) (node (node (lf 102815008792731) (lf 1035944471588290644) (lf 102815008792731) (lf 102815008792731)) (node (lf 105016045559979) (lf 9150422830154240180278) (lf 105016045559979) (lf 105016045559979)) (node (lf 123710025195727) (lf 7305631303900850290696) (lf 123710025195727) (lf 123710025195727)) (node (lf 3522871) (lf 7453250302382673575962) (lf 3522871) (lf 3522871)))) (node (node (node (lf 2483101701) (lf 3391859) (lf 7305703377987562766374) (lf 2483101701)) (node (lf 2617548835) (lf 981896874993221656) (lf 2617548835) (lf 2617548835)) (node (lf 97926681079912863791333380) (lf 1035953265466703944) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 136904835916005) (lf 936836692818788364) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 95118293082253) (lf 774704900767711243) (lf 909835988728627270) (lf 95118293082253)) (node (lf 90068884478223274941366282) (lf 9150539909450900865052) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 121510062301325) (lf 134705744805900) (lf 121510062301325) (lf 121510062301325)) (node (lf 2039929) (lf 828752501322055700) (lf 2039929) (lf 2039929))) (node (node (lf 10403111059) (lf 1026920777309929483) (lf 10403111059) (lf 10403111059)) (node (lf 11879686289) (lf 1117015860944044072) (lf 11879686289) (lf 11879686289)) (node (lf 1630359) (lf 134705745477726) (lf 1630359) (lf 1630359)) (node (lf 3490073) (lf 828753600967917590) (lf 3490073) (lf 3490073))) (node (node (lf 1279039888305635348) (lf 1053967664244621323) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1548445) (lf 8634031089679745056822) (lf 1548445) (lf 1548445)) (node (lf 193520556818464) (lf 6494019600652427411464) (lf 193520556818464) (lf 193520556818464)) (node (lf 3162439) (lf 7453223284083444187168) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221666949) (lf 3473789) (lf 8191237165519779430438) (lf 13221666949)) (node (lf 55528357437477) (lf 1026943867054456856) (lf 55528357437477) (lf 55528357437477)) (node (lf 56630151028807) (lf 9150621000632472748108) (lf 56630151028807) (lf 56630151028807)) (node (lf 131407411765419) (lf 909828289194442764) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 385055) (lf 1053928081825431563) (lf 8191264200311683235902) (lf 385055)) (node (lf 26941055131685) (lf 94562832187432) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966989007) (lf 1103472078994309146) (lf 14966989007) (lf 14966989007)) (node (lf 1949918) (lf 936845489448812564) (lf 1949918) (lf 1949918))) (node (node (lf 954848892909928580) (lf 1026922978950807610) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 169328146415636) (lf 918828887084433452) (lf 169328146415636) (lf 169328146415636)) (node (lf 12765696389844703002650) (lf 5903624711100845686792) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3195173) (lf 999900282413105174) (lf 3195173) (lf 3195173))) (node (node (lf 103914386137229) (lf 1026906483658555416) (lf 103914386137229) (lf 103914386137229)) (node (lf 105015911309487) (lf 981886979388538938) (lf 105015911309487) (lf 105015911309487)) (node (lf 7181475939) (lf 7453340364479616499720) (lf 7181475939) (lf 7181475939)) (node (lf 3457357) (lf 891813892027105312) (lf 3457357) (lf 3457357)))) (node (node (node (lf 40134926082057) (lf 94567060045848) (lf 1044942877098541098) (lf 40134926082057)) (node (lf 30239724216359) (lf 7822194192156302082076) (lf 30239724216359) (lf 30239724216359)) (node (lf 99739700883462732043010058) (lf 8486511200076538052698) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040911055) (lf 828744804740546580) (lf 16040911055) (lf 16040911055))) (node (node (lf 1695903) (lf 125351036780555) (lf 1695903) (lf 1695903)) (node (lf 103915460010125) (lf 918836583665713192) (lf 103915460010125) (lf 103915460010125)) (node (lf 1728595) (lf 134705745002532) (lf 1728595) (lf 1728595)) (node (lf 3482023) (lf 936859783100186644) (lf 3482023) (lf 3482023))) (node (node (lf 18143619768341) (lf 125353386082376) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015642841239) (lf 8265123224305089069100) (lf 105015642841239) (lf 105015642841239)) (node (lf 14832853205) (lf 6493929528659879837704) (lf 14832853205) (lf 14832853205)) (node (lf 3391789) (lf 127557308694550) (lf 3391789) (lf 3391789))) (node (node (lf 4228112407) (lf 94562832187416) (lf 4228112407) (lf 4228112407)) (node (lf 104466222612656) (lf 8265123232001670463546) (lf 104466222612656) (lf 104466222612656)) (node (lf 195719848542276) (lf 6493920523659648335884) (lf 195719848542276) (lf 195719848542276)) (node (lf 3342687) (lf 1044946174962384928) (lf 3342687) (lf 3342687)))))))
set_option maxRecDepth 524288 in
private def p39009 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5c2946c2dd06814a2e298855282e3019c0c18170a51303ac07e8340a50f193c242525b8306496a942c71d01c946ce8d9828a907f216c41f86a28ed70a243b587fd0e7205d2941c067054200fc0405281872a0f1293fd22b0f1547668ec8704a4fb060c08682a3061e470293dc1ef0795470603391fd0ffa1dac1448013000a47028fec0670e1a1ce48fe51eda3da0a323d9c82d0f6549e609781f901360e541b4819724c21d1e8f887468ddf006407286ef0dd949de3fe877aa3a7028c8e9527183f60264938527584920c12939c13724711f263db87c8a4e30f140cb87b50ffa1d2a8f3d1e701c949be02c82f524db0924136526b8e3e039237bc39501ca1bdc0cb5269836a088a933d22d044549961f8838ca4c748ac38a5261825e05ba15ec3950579469e03991a6a4bf026c15e525d827207b23d1c85b0f45496e033810d03e6088c0b791f10eb549664168778a4af0afc92ac0b324a71dec3fe8718a4a3027c08b82fb2431493e927814f02a62af2927ca5102aa278a37cc77b00321ff437c524d85f60d02925c32305291b0e36188598da6211c42d8858a4931e543b8c8390ee1491e3648390a48b03ac07b91f48e031c043f551a78646469a8e2d1c50eed1fc642d87f0a48747c43bb484990962122392c72501c91f9642d87e4a4830d1c1ae515d8ee6457419d5215848a48548d8523f868e0d6a91ec115235548ee27081028df7044c37d523980e2084c1bc817ca44b0d1c9125237857e48d607286ef0ee948ce42987728117044c045523180a645a2917c8430ecd48b63ad922b90861c2290ec06b05464872914c06902e1489e0c18222a3d301a48f4522586b6462c1cd47a190ca1e82911c35b2443464c361521f80a244e290ec03d01011c4e42a8712a2231a8c3699111107946ee35191bb1019486e08c921980b2033290bc09b00d609149019215857e1d94909c8550ee947b68f68766a42308dc203520f80d6480a906c1f10372482e07280b523cf1c7442987108df7027c02780cc8dd71d8c3b586eb0df61c143e391e6a4131c8407251e7a3ce0212903c8430f8548163b587fd0f8d480e122828aa40318748ffc40f08d147f6040800302dd47ee0299130a3f302cc19d871323ef21543c451f580a2022a8f9c0a509b6040a8f7d1ef01c947ae8f580e4a3e3210c39a51ef8e6a47b64218720a3d71c8c8a9816ea3d3039439086f38de61cd40ba478d8df61e328f3c00708c9479602c826ca357027c0ea91aaa3c7214c39851c980d247228f0c069007e04340c191df810246b607291ad0e0947764168748a37b46f43b151db83f205ba8ecc6eb0e6205c28ebc8530ec5475642a8744a3a7092416d47bf90a61efa8e8c0e50e421bcc3e184628faf039437bc7450ddf215438f400b83321d143a486ef0dee1c7c3eb80e5001611fa8e7c749105a1f5a8e6c7570449472e088822301ca46b43ab41af814206ba8e4c12f238f039439091c58de61cd40b851c3826e05f239bc737105a1da28e0c16f010246fe39891bd90a61c12395c8550e5546ee432883c84ef028c13b5143814a450a8dcc6fb0ed546de027808a9047216c41151b5864a045c1a051b38ed6039437d872484ef0cac16b426f84de008413b41b3814206ca8d8c245051106ce09f81b2a35f0cec0728787235b214c38e51ab80ae03328d4c073065e469e1238294a34b14c40b148378d0e1bfe37f8836a347008c01a826ca3430154893485790ae1b4a8cfc11d06811e7e05081b28e071c0c3cf518ba3161e828cec25104a61ac28bdc3bf0b1e45ea1acc14b04b60d62380c701109d466e10f85bea333030426546fd8da6216437e9197900216f28cac18f037d464e423879190b61e428c6c6d30b82463442c5191a28a00da3cdc8650f35463e2de87e5231b216c400518b90ca1e3a8a3c35d0f271b4c8a38792a3131bf442c86d2a30f1d443f3c84b0fcd1cfe380873ea30b1fdc40487a88fc71f8c3f7c8650fdd460e1d783b106a60b528c0c75122ff212c3c9517d84ae0cb416a517b846603040f4511b8d4a446a8bcc3bf0db545de19582d2a2eb0ca416a51738b16111c26151718b7a13f6424884b100513ce27980ef09f945be00f803308a145b61ea83aea2d7151c2a08148a2cf1b642c29166a2d301bc0485167847608241ff516582760572897c41d225d458e05284e3083a128a8b0c13702b9457e0ae803104e545764298786a2b70ee41d947ad90a61eb28acc3bd0db5455e07780ff0475023608d808ca2ab1f148a9c82d0e6d4546236914f8c4a1ac28a6c0f501f600da8a5c60522931b4c4089147909621728a2c24b049a1ac28a1c4e5094545063648552a27f01bc091808ca27b13b4081513b8b0e131a89cc11b226144de2c384caa26b173c899c4df09f5023e037811d011d44c6037808ea25f0294271849a8bab175436d45c78b8e1b6a896c20b0476172436d5125814a105c892512b89ba44a603a841508d9449e037811f0119449625884db0935448e35391218b1e447e1e086daa23b1a9c88dc3bf2233163c36d51178d9e11ec88ac55d22271b4c3f7911190ca215a887c32d05ad443612782d2a2171b3c23d8654901f216c407510985ce441e36987831072217a882c6a72207161c36d51018d9e11ec2b150ff828e06b2362c6bb0d8914462878511006d43f612783290539) (ReplayFast.packedGroup 6 0x45404d83110f1209048049245036a065c3a288550e3e0394266929120c9491608a809f019e033411d82ff22051e26094801f072a026c188809f05864b943ba81b510aa03343c492ae81231bcc03880911f424104838809903f60e5418d824505861dec3fe874b0116396492a92b51fb206e4972812d248a3b7295ac071040e05f292ac099025204dc0cb81bb1db902463798311256a02447cf809924aa3f4c088808b1ca606e40f2d30322d1078e0f286d903c54c0e01c805320220a7c17291f8a48b49140be4091862201c404d824524aa022c9738e331f160b8415f877510aa1e24976829f1f22014c048530182160b840dc92faa5ff04a409b92e525fb4bf40dc81b71c114bf671e81bb1d614b9e18892e6a5f7026c1ca82c30ef61ff438c92e5000602ca976c31102220cea974c2e105be3912972c09b03f60e549748196a56b0c4481d8f99013607ec1ca92551f9604440458e4f05c206e4160877b0ffa1c643a592e48f87026c3ae8759105a21543bc87450f85022e0278071011547de8fb8774a4ab01c410392b4a3b3495416046f38de6476482c90991f5241ec1878099048a4bb47f581110e6a399417081b9057e1dec3fe871901664bce01c9168a5db4b0c73292ed25e34afc81452ed861e026412282e1057e1dec3fe87190216011405981bb25d7487c777408d809e02328ecd1d91f4241048388f5324c302640fd8395025e01ac18d824506d24bc28ecc3110e6a47649308f9f1e9a07ec09783690ed64a3e91890108ed701ac11f829f0ed54986188809b048a498478c8e2103f60e5408582e105861dd43bd88550ffa1e2438c874b251e3cac0dc92e58166000c0cb528f85c2042c95f8f39053e0cea930c24501360c440ff836924c238cc17082bf25ca1dd2930c36903fe091404d806b06220e5497951d9862201bc81d8f991e8a393c04d81fb072a04bc17082c10ef61ff43a58197037206ec7e58ecf023647d28e2c1fb00d60da493051ab80d2471239ac04f022644c2379c6f30e6a416484c8fa920f6377c7b1830f05460264122810f23b2060c0c08feb1dde04548d551d983f2043c122809905460c3c03592eb23b23bbc02b81f9048a0264151830f00d606d40ea8feb0e624a3c9764731825e07e438288530e6205c2976c10f25da0afc3ba88550e3e1d640728225099a16ec27d90dca5db043c040804121a2027c16e80d1097a43728ecc12f03f2043c03591d924394bae9759217057e185c3bb877510862154384871f01020224072804108be4bb2975c09f05ba0b7c8148059019a4a3e08c90dca42b00d4019827522e605928d5d1ab05ba45768ae82bea3cb026497547358de61cd4820903b1b723e647a2809b072a07ec09791e5032e48547e581b71d9e4a3c02b809b06220b0c160823d04820b741369008a42b06d41888115242a486604d809f05860b0412082dd243240228f2c39501360c443a4882d0ef20b0c160823d04820b748f29008a5f304bc0fd8067072a0c4497bc17525eb1ce4977c7b507991cd6379831b0e6a0da478c8f4d25cf02640fd8395048a0b0c3ba885525c31ebc1e4528180ae057239ac31b00d61cd46ca8fa11f3e3c6408782a3013609140ff927d236247047c587670302210c74d8777247a0b7415f4735863602640fd92e7072a0914161877510aa1ebc94046f3a5de1bcc39a904120763e64727831101360e540fd82e1058248563ba88550f5e0c441e4473586d24b8478c46f3a5de4854977809903f61cd4820903b1b723d147278311072a019c09782e10de60b0239ac1fb013201ac18d873520e23d4c1ca824525e704bc978c2c30de71bcc3bb4735863601ac0fd809925ce0e5412282c30eee210c39a876723620a8c6c3812f02e94b9e7a6812f063601ac0fd92e6a5df416484c8fa920f6377c7b18e6500d60c3c04c82450546043c0fc812f00760b8415f92170eee1dd43bd8617108621543fe86f10e121c7c38c8019010a039405b842b08b64bb686890d92256437290acf991b2a3e847198f9f00d60c6c151809705c24852975c19d25d3496416152e787961bcc3d852e590aa1ebc1e552e387720ec292cd2590e914b8604c831b06d23d4c6c38f4d1c420a8c0878395048a0b848ae82c2a5bf048c27b47b58ffa1ed296dc31b00d607ec94092db23614b7636c83fea5b71d9c42187b0a5b342441518dd4a5af413c96ac3691eb51f663db87d8811f014c04752d390a61d0a968c09702160b9402280b2a59f04ac0bf816ea59b028410892b8a597081c08152c9806a115a963c24704e51c8e0728723105a1fec2cb5235a46a0b0a887c0a3221d156e2ad9110a58b13a431e52c3809e44e2960c72301c94afe0299138a57b06d40cb527980d649e295dc12509ba040a95cc125256f137c08151e7a3ce02da95ac17d003e0232959c09b23d14ac63df8704a55f0b7419d52ad894a13da955c0e50fa61c7a943c40f250d47b68f680e4a5530c548d852a7824a4a8a952c7c10fa721543e952a381460c84081449f814a127a950c1210475128e05284a2a53f01cc1918102a52f07ec04c9296a53b03bc94dc10106814a661b491c0a52f04bc900c36923d11f0e1618013032d1c86072872110861f0c9005295807602da949d22b0eed4a462eb84fa8df3019c01f82410df20b0a393c72701c94a3e3bb88430e6a)) (q (ReplayFast.packedGroup 6 0x1f4642992848dd3214c37447b990a61f423d5c7b90f551e663dc87988eab1ee43aa47418f721d02403c809100d1fde40487f68fd720243f547e190121f823e7c8090f9d1d4e4048752904320e4413481f9072207a3efc8390fbd1f3641c87cc902720e440946f590ca1bd240cc86510411ffe43288188f6f1edc3ff47bd8f6e1ef23fec7fd105d1d863fe87608ff720b43fd475d905a1d72376c8550dd91eee42a87ba8ebf21543af46d390c61b4a42ec8610da5210642f86d2907b217436946a390821a8a37ac83d0d45006637a80188de31bc400c46ed8dda0062374c6e9003142260868067211145f61ca81fb062e0f128bbc06703e2043c0c282a3007a06dc844517580d64aa28b2c12f00d2476a89ac05d02b944360f892bca1ff01cc92550fd814645f2737c0a322e91dee05191768eeb01748b24763824644d224dc0a50935035604f80d481a3027c06846118d6a184214ac07305291276052849c89430294250429d80e60a7214cc07305310a5e0398296853701cc14d42db81460b6a169c0a305a50b5605182d485af028c16b471f8146443216cc0a305b111b603a846c82fb01c40be409380de024a067c09f019d033604f80cc81a7027c069460f8d6a183a30ac6b50c29184e35a86128a671adc29946cb8d661b2a379c0a121fd06b605081ac835702840d541b1814206c2230c11f23f5039603990fc81230ccc91d408b8de6024482c90991f5241ec1878099048a11847f581110116399417081b9057e1dec3fe8719016600e401d91691bbd022e84c84611fd63ea40f8907b013234ac0458ddf044e3bbc09b81111a5201c40be821521be039416e82df262240a2072c245061e01ac15f877510aa1c7c072874389aa1e0a113c2a3022207c41228099061e01ac0968185036e00f490e870510a61ba43a187630032089c95e47838a7e4362230d07b048a3ea404c9099061e470c77784611cca042c17080430376495a230d1c31dde3ea40468ddf213241ec230871d83fa14f486f4461807a0a8c087812d048a0264187806b0a7e14f486c930f21bd089e0cc92032362179428383970d7a4442046c071011902463798091044e11847d08dc91a2e41048388e59013207ec18d8395048a041c161877b0ffa1d2c92a92b51fb206e495e92fb1dba0b7417193112035118618884610e3a3e646ca8e331f3e3e2c151809705c2091415f91f725d91c76188809903f61c747378dc31a22394c7e9810f054600ec0dc878323f23b6416e82e520224c4602e813700e205f4078853f0a72058c8a2853104ea00dc2f68426a113499c0404e6f80d607ec04c831100e20e5412292ff058605f43ba877b01d603fc10a88550ffa1c7c38c91d9021e039498890891cdd4c4608780991cde0b840dc9295094a13dc7fd4e6f9cde135429f8e6aa60301ac040803902b947661888da12602355a844c2e125f51c7604c8311207636e47e58e4f072a043c0dc803b05c24762230c4611f3e40ec6e182a3021e01ac0fd80991a22470c76c8207062201c40be8031003e050c0a09311047e404429f853d21021ac484384d521120394304871d04e2214c16e93158f0e0cea989c2dd04d94c46151810f00d607ec04c803d025a0c4429f853d2102421c987c4d501ca46cc38e871f10a6215438286ed010a117400c44618622026c2308f991b2a38cc122810f05461d9e170915c88c3470c103831100e207ec1ca92e702fa0c4404d8395048a0b0c3ba88550e3e1ddc42187670de201ac0fd803302524b94986810f0546039490184cd0c2e4c3c0dd803d003211842368e6aa61f185c2668e0900760064230846d1df14c366b681bb1aad4b9e04d8e4f1d9e0b8409681bb058249640cb51c3840e1dce03891c2844f024437982271f4237248209071013207ec1ca80670636091416187750ef621543fe871f0e961dcc7ec810d01ca4af476e813700e205f410a90a709aa14fc85052bd813204b40db81968ee701c4103817d003e04a409b8788844f024437982271f3e40ec6e1809903f601ac15187731fa61e0c95e8ed8a5c317dc01b52bd826e015c188807102fa03ac3a4804120fb469483e521b897a13da3c1c10f030a06dc933921c8ee740ec103807102fa04dc76c803d003e0454151806b03f602641888749821e027c29f853d2102421c26a80e5235e1c7416e885301a21c14042846f210a12f483e47458f2a1c2641c8782844f0244379874900e21d1403592e71b2a3e2c3848e9b026e05f410a8fb901fe03ac09b81f5021e026c1889281036a1dcc072871d10a61d5c11385bb09f63eda3b9c4d50a7e3eca384c1f5021e091404d8311013e061490e87050e12214c42187730eb60afc11182dd05be06d47c8921b1f6d1d1604d831100e236e47cc8fcb021e07ec1ca930b1d9e04dc0be80eb25c221543a287750586486400992bca61706140db93058f86088a3a4c6f3260a1d22984c10f24394c161228207062201c40be801f025204dc3c49304a60f080c29e8fb8a60b081c6728ccf2607076c0ee86da999f045404f80cd248a0ef41804789822a027c97281b5019e033411d8587077a1b6c35b86a5199e199c927474981221bcc6dc8f99040e01c40be8129003e0e540fd8d0701360c443c482a5201249140da81970e9220b43bc833905811e26094801f072a07ec08780671a0e) (q (ReplayFast.packedGroup 6 0x6e41868fcb0222393c1709287a4fa48c48045285939e279c1e08304a4fb011412092538166494c15f51aba3560afa938c09b05be09048ae525781160fcc8275255a3e248a290bc4d50fa1480e091823a8837106c20c86b0a3ff02048df9164a3fb169c36f517781021ebe38282c1a3c648a20f2c36d0f361e3a045c08b06c60b040f287ae8f0747fc161476b80a244c238ec1bb23d9079638e82c101161dac3c181e4a133201c2de41e59ca63f4c7cf81b9213240441b181e51b86210c8bb8f4d1db204dc02e815d02c616348ecc3bf03d107967298fd31f3e06e40858099061e079284cc30f053e344e085804505ca479a3c1c76b05820c3c38e808b06c6091468987790f6642643c18fa8a1330b040458363048a0c3c38e8d130eee48bc14482a3053e1de43d9876b213247646ef5099a2fa48c48144d13857e42641708e328ed70b04901876b053e0a8c80892bf1b851dae04582c124063e7c38e8e530ed641ec1b191fd1a26370a8fcc12309e9344e01d810b03f60264689830f00d647e43b291b90e261c9426692552022485c05a84a525be421292ac03b021646e438680850eca1d7c389823f05ca099c41c8435249712a490ec7e110b947e60fd830f06c60a241468013047e404490b810b0132344c187806b23f249ac8ea921ca44b10cc29051f98076042c68991f90e0a4b4c90ec197243320f48bf923ea3f347e40425217836a06ec89a8ed8a3fb47f495f9010a3fb042c187823f05ca0a248eb93148ed741ec0fd83631e9a04bc3b58dc305460d8c085830f03f604bc3b58dc32382060476c9217047e404402e823d2626042c1b1833b23fa1e2a90bc289241b1da48a981748ed70c3c95f876b2021480e160830f0e3a022c1b18245240638cc17082bf0eee48bc144829f05463e4495f8d94a407091418790990eee1de491787b305120a7c151917d25e2377a89ac137226943669179174a1330b0c15f839505c2399238ec2c101160d8c38e87afa1323e848388317072a09143d747498306459238ec7350582022c38e8f9f20f6370c04c81fb0e923f4c8bb8ed906c6210c7a6805720f6043c1518d11061e027c03590750a7a421c86c8289047a08fc8089203210213548d782dd104d43663b487b307951d2618782a3021e4364103811520f607ec04c8d1100d60d8c6678ed9025a00f4906823f202201643a452158d9219228fcc45f23f148366888207199e3b6401e810f05460c3c03582890eca46e43868725010a1bb422d91f98a7e4202667c05703aa333a86cd07b03f60d8c7a691c103023b640ea928106a20e3238ec2c1061e1cd4035808b06c6026c122871d23f2377c6958fa91fd60a8c087884303e2089c8ba8f631dde1d948dc92130e4a0afc16f902900ae34a404f853d21be135486c90af240704dc038837502c614ac3589145084200da8fcc245061e0d8c8fc82a31b2a0e543d7d17d0586484c3d751f9848a0c3c1b191750eca1da490987b305860e543c1cf8b03ea0f2a38ec24501360c3c035836323f2377c7d482a3021e45d43b291b9245e484c38682bf05ba48f4777812d007a4c24376808503023d8c3c1871d24111e0e22d8782a3f30914187836323f2081c901829f054636bc6548d9500b2333c0ea8789025a35b2901d1f9048a026c187806b22ea1d94917921305860e546ca810f24064c1c9045203822a13349488fb6a3f3091418791f9054636546c3839503f604bc161877723fb47c40ba51f9848a0c3c8ba87652372484c16182bf072a0b746ca8f19247a043c0ff91fd03023a6a8f6c12d22cd0b0604583631f32416481d9041072a0c5c8f68e4f05c20b043bc87b322f947d60978174a3db3e6482c81fb20760c5c1ca904101160d8c04f87351b72043c97c8f4500e247e47e583c523ea1ebc767921300ae04dc16182c1047a004c12082dd006e49c480481b52432035408c91eca3f33e640fd8395240647e40ea8ecea3f33e641ca81fb23f2480e08a8317243247fe3bc87b3078947e67cc812d062e0e540da9270a3ef080c97b51f583e24c2a005c09d00154576186915ca3db008c90a51e7812e47e28f0c09723cd46ce03591b2a3b701ac8f651b7821248328a8c07522a11be604d86f88dd701b437551b183e647828b3c31725c90af604d82bca2bf0274943486589b2166a431c31b252d218626891fe90bf16348b3485b80ba457a42ac1f3259d214e08e91b6909701d495d417183e605c2421c1f324f920e604b9294905f0c5490b482d8da24892413c05d04d9021603380848103019c040408780ce021a041c0670105022603380888cb31b3432c46558d9a195232bc6cd0cad194e36686528ca31b3432845618d9e15822aec6cf0ab9065e04c8196851301ac14440b7812e02da05dc09701750afe04d82be833302640cc419d81320672232c06d08c902ce04b80b289030274240446380da118a234c06d08d1119e0368466833702640cd428f80d60a3a145c06b05150a36035828c82eb01a40ba417380d205ca0b7c06902dd11fe04e847e8907027424140b5812e02d205cc09701710b0e04d82c2890b027424243998da20e622b1c6cf0ac5157e367855e873b1b441ce439b8da20e6a160c09b0581207603891f49023212c40e4809909620423eec85b0fb91dfe42d877e8e9f216c3a746f190861bc2396c8430e59) (ReplayFast.packedGroup 6 0x22c1e181db022201346738d95105a3a6c02b92731e32060c42181f306ce34e416e80d1097a3eb402080810e0a48cc99182c2809b1e2c08c81db2576022c0268cfd00ae49cc39881831ef61b2474282dd019a077c0f087169d0b4c944174731a4e6015c0f881191a720b7406680d1036a077c0f084bd0e623da4697c04121111cc608887311a5e1b6a69cc11102320914035830d01360afc3bb9213245647c49358081099a000c02084f7097a05c47b44cfd83e2044408c8245061a026c04f8cfd030a060c7428071042614f429f8f011df213548d9861d01223c1267ec21b023233f402c8d39264e0b7406680d1097e4c1a993c82f0d924c9630b8648a6470e6c990c7a110ad1cc6020873101014b3e9678704a63f10542285317806a114a3c5d2bb0e6a1e2c1518de88f171e2c7db482d848a0c340c2930926261c14919882d05851e2e0ed92bb011601343c5801f00ae016491c8cfd030a060c742478ba62e49cc3c5903383063dda3c5d03313f64c64088878aa0674c4c8195317a62e061477f5317848a0c3467e89fb262e0afc98cc2dd04994c5e3bb922b26123bfa91bc2dd246d33f69898cfd036e3b0a69ccd39044e3c0a0edc08b03b64c561f98f8aa57700247cc52578fa24732338c5cb09f5013695d808b0012491c92b93151952015c08881f1048a01ac186809b009a1c9493b82bf05ba4c7c066404d9bd249cc6c3812f195201346d7931903be078465486da809b1334122806b061a026c16f882f057e185c3bb86711bde1b746f584d51bca44ac6f0846d009a1024378531580ae44c23a3d2290e8e0662987c1f10eee1de490991f123ba1d749358199044a16546f586dd1bde135c9148de50a8e361a92bd2572577044c08c8de8a4af086c122830d24ae4aec15f82dd05be1cd46d78059019a03442c79307877e079a95dc09f022207c4035830d0136484c93b926b0e6a35b40bf8d8700e2084c29e93071bd613646f75257848a0c3492b82bf05be0b7439a8daf00b24ad612689faa4af04440f887790eba1cd46b681b70445491e004808b03b60a7c151924724ae36849188fbea4af091492b921f07e64b6292bc30d07e6397c77282e1021606ec0219252a48f0a8c92b83f325864b627ffc02704d93fbe19c82be8ecf0b7406841db8012091404d92b5021e076c3b393151c7933c696087fb0b311d9e0048245256a022c3b381db262d1d9e087830d01361d9a0edd2b5021e0024122830d0136022c0ed8cf11fde3ac47f092731e5607e409792bb248e3ffa66dd1b919b54aee1b1920d22e93fbe035812d007a0604795853f0a7a3fdc7fe81fd261d33c60ed92b5011633c47f092731e5604bc0fc93131f7e01640879321257603043d7808100823fbc7ff860d0a62116295dc10f25760b743c5532199de4c6498fc1df263b078436d5259832e4964161531980b24aec067816705fe49162c586da99e3076c95a93131f7e01646788009048a01ac186809b1d6204b4984803d0e0a1c1c8eb92330dd21cac144920f057e0b0c2f286bd05ba0e5c98c81b5019a04647fd41dba56a022c1f9810f1a3e49c4811820900b249140ee81db0db54c6e2759128a6334c640ab5313821e0c3416f929699fb0914035830d01364c4c16f8ec319fa04b4984803d0e0a1c1c8eb92330dd21cac144920f058617940ab86bd072e4c6691f85030dea1e3a989c10f048a0c3494b82bf1d861ddc9159308a56b0024122809b01164c4c95a8e3d05c2042c8ae52b5a56a042c98bc3f31cbd4ad6122809b256a355c98ac2e122b94ad608d91fb048a4ad2989d31324ad436686c8776a627022c39a83f31ba94c1e1998103099a13b439281fd1bd54bee1098772a5ef07e40979228a56b026c938915d05c2391292bc7351b410936136824d0ccd076e02c811505fe076c0665217a2a648a2684d1490c05336e26a87248e2f336c36d40098116495c7e58d090e2e36e48278009030a4bda004c7171b72413c08892171c9e002417081b9007649cc0598f450e2a04bc95a52178e2e36e483482a502220c3490b52e78c1a115290bd04f20124b9c90b8ecf24e63d1409786c907220d8c92d5217a0124b9c01e812d209e019c0f8809b260e3d1429e86c90a7e419c97d921720c14c4601e81f12617499c0415307807a04b482781f10d924b3c97dc7290eae055c112851d25f316ec2a952e780b2341c0da81b7250e3b3a95ad1f102e14a1e42d877502ba182409ec13d0d611c5e18681110e6a393c17081b9250d002618681111c9e0b840dc927d03e2026c76792e7025a010c05987150e221c5c39692d324661d740ab8199057e0894280923f00121e3c3e892958fde16542ae4d09a4ae3f2c088808b252a36e495a8e4f05c206e401d80b30e2a413c9158d0901024bde767818324e63d1295ad2b5209d1e2e186809b067645743c5800524560202972c1f1036e00f484452b59a123b3c93992b51e894b3e8f18170a56b060c02b8111256a0b7439880810082416c83292bd823212f406852bb80ae059c0ae80cd01aa00c408c917304e94ad6088818301364ad4040800522b94ad6186811125531c343c6833aa52f090401f82bf25260202684c067022207c4684830d013606dc0c2812d007a020438287070e164b4c3e8872b0eba06640ab82250a0244562ca9114a52b495c7e587351c9e)))) (q (q (ReplayFast.packedGroup 6 0x471268bc1b50df603346d08057036e35b237cc009067a0ff472f86fb1ba9063600486f903191ca609284f6831b37246dc818d1c9e041c81d8f9920b20c5c1ca8daf0e52345c7e54e59820213d2394cdc91b7240ec82c8317031a393c0838daf1976402401d8f991cb21c140418711016a02cc16e87291d9e419425281fb00ce02640048f53099a4b047bdc7b31a0d3d4e09084f68e533964394812d0e3a055c11e843304da018482d4daf9f3206347278009037236bc7e54d0787fa45f41b191c325ad0636004818d0df30fc4827418d9f3240ec7828fcb20b20c5c0c68dc91b7204341ca8d1688b70fd482c418d8012413c1f88009022e06d47cc8f051f9606dc7678057019a0bf416e80cf1b9236e408681f124a24024834803f2076090404f8067013241641d88317072a0af43bb9213245649ac04184cd1a0e116c094812f031a3d14038810302be288410a858b0aed116e266903b0df2102422d906108da18a43328a289a0f1334683832720d6136483290670b8e13ea782cdaf00113a1603391150fa139c672c87050102000c00291669cb30e5418b92d32466378400982c29bc30e540fd81969b933e640048d2f1b5e3f2c8278e4f021206e481d8dc907e241626e4c3171976023c8044daf87fa413a697c04d00110f4e1e981029a430c9410b92b88173085c05c4d1f8be2199a68bc1f1260933f62058462809b01bc4294009809a00248484ce780c21142048c21300e2024266dc225016a333e3898758801301340049074905b00ec0dc9088844f0dfc35840b9866644f2045c5eb0ccd00260268fa300120914187808b05c2013492381b919ce0b0401c91691ba9022e0268fa3009a397c92381f10222026c004830f00d6013404587351baa0a8c05c818503063b947ad8213026e05f429e83630a7e431c8ba8cdb217d02e60f880b9044e0a8c989902300ae43140f0882d019a03440da84bd1a5e42da416cd1f06cd1e2e9168224844f046486240b99a42089c772404d8116013405c90411f4241c468b8e59062a0fcc7ec81b9021232ec80d8ccf1b921e2c76e927300ba3d4c097882d21511e2e18a8245037200ec3c5810903e20264035812d215220bc8f186e90fa205c47a984cd08121e2c68b93112472116c0a1814122a24282667ce5920820c547d08fd90372042465d9231203532ee171927c8f5f09c430486b0858300ec0839252817301340458009061e0b0408880b91f3e38cc12282e1057e1ddc91587af1d3649cc78c8cbb1b2a0a8c01d8183010132ee1878f9f1c6609143d78d391d351ebe08881bd00861eba05cc0b91976394c667818503063b649398f4c999f00ec0dc82a303e2422265ec347073132ee1878245197600ec6734cbb82220a8c65e82271c1249cc710812f199e010473381832626391402e8cbb1ce24a1c30681b504de0b749424ccf83064b3c04040b98172370c6678cfd1d0a3d3267ec17f1a723b62667c0b91b86333c14f928e999f02e472981b91b86086c72989cf03c6014494289fb05ba0b9412690108173333c6d78039017245a467e40b99b5e00e41228111061e05fc9798d571ada0b840dc8047057e378493b85310e32058c05c8033094a11426d7c245061e339c6ab8daf1c423a1691c8ded803e45a26d7c30f048a339c0bf8e091a7301448b44ccf848a0c3c667829f1bda34e49798cfc9a7301ac1878245053e37b400181f11a7236bc17091aa9bdb339c6ab8dafa462391267ecd571b0e010c9398d6c999f33f46674d39825e02640888d5705c206e498782be99fb00e41228099022234e418192e913cd333e122809902220c3c6738d57199e09140288cfd1c8a34e64fd931922b933f612d82df0606279a673c11103721eba667c21b25fa078c4e747af85c2494a160c08b262a022c92383f31fa500267cc800920750136045809f0e6a01348208fa120e23724035831501320fcc7ec81f1021a1e2c85281190f5e0a8485482c11ea601c410992731dba06dc41787d1099a040c19990ab09b2135c853854721410b060f8812f0f16406c02c810d1a2e20b476e81b7058220be3ab8222905b1b241c8928706c606d492d47af82321e2c08681f101320c54122806b013e0f0c3d780810e0a1c1c96991d724661f443959175241e0b0c266834b0d7a20b47a9836f00e2084c939879d02063b743f88333025a06dc0ab90ab0dd2066428184d90ab920b609791768f5f046418a824500d600e4020909b097a034416e82bf105e1ddc9098617245649ac895808908be42823c5c18503063b749398f528e6345141394019a452454c00c41db8d92192a026c7350116013481d8d111f3e370c08781db1db2015c9398f4d03f204bc3988fd3210a04640f0878b20220d9c38b80cc8f17060c3d792828e63082466741db821e3e7c04c830f00d60f0c096803d07e63f4c0f881b7030a4c2438287070e164b4c3e8872b0eba44340cc8157044a0d1c1cc85010b2a1ea43fb855c809b1cd404592bb00d609143c5804d053e0a8c6d78ca91b2a37b402c924703b60784943871783be1b6a1b3c2ff0db5078608c81e1097e033a0edc1111b2a07c46d7805919520c3404d8d6d03b605fc6c392390062050c0a0853d0a7e1ac46f58de50c12135491b827083b70c346ca8d6d036e04b4088809b261e3fba026c78b02324aec122830d0e6a) (q (ReplayFast.packedGroup 6 0x4a647a68f391ca600ec04087050e0e475c3898f5301660b748178ed9105a0d8c8358289202208f4413482da38620b47e94f5383720ff47e94f39a0f60c6c7cf81fb25323d3479c8f52a0d708fc94191bd051140be1fe92e51fa53d4e1fe8fd3211200e401f8f5320213ce60da83fd1fa606dc76c805722c10b0600481351b86062e08e8092826b06340048135031641ac16081f11ce30fc43e1c3f51fc10b0618a82450f860fc472f82c1024a4312160c32507ea3f840dc928d05811f0e1fa87c30e161d7473882a107e2408c7f0926924a139c618a87c30e0a091491982bf05ba0b0c368870b0eba0fc47f08f391ce23b9279cc11700ae49a406647c3822e0c9494183f1249a408a0c5c00903163ea481787c29ccf0c9c37047c3826a062c004818d1e723ea40cd87c3024a3eda3e1cf8b1cce0a847c88e3300760c5404d806b21421f0c0da909a8f87017418a8245226a3c641b487c3057e0b74852c82700620572850cf8b1c6600ec18a809b00d63a6c0de909b84461d643ab87130fa202d426684a509ee3eda733ce3300760c541228e6725320afc78c82e31f223e8c1fe8f8b211206d40de91351d353ce67d48f39205f07d4815c19b1f153ce608b8ce503363e2c79c82a11f221c0c7d14f399f463ce4933928301023e4401c8f5385f64ad279cc11719ca0c540da92511f224a5c16e80d31f6e12fc3514e858b4e1b8a0c5c18d0012062c09081250bca4372722d263016917967d085e499574bf47228e2103723caa0c5c009031607ec7d083fd215d062e09a818d03160a8418a809b00d600246558e85215e399401d83fd1fd606e411187590eae1c4c3e880b5099a129427b90dc9d0b17940c64e45836a44d472281b91f7d39ae8508e5e9a57391438e8ec2995717946949029215e1c0e92882fb00b203442c786a387ee1b6a2f2c3150a070914217c39505861de43d98fac83230ff4811418b826a063418a8245013601ac0048f3902d232ac0fd8fa10a06399401d80810e0a1c1c8eb92330e261cac8ba82c3057e0d8c0c5819105c6470c05a86e920523bbc252840902ae147421790d100c2115c30690e08a0707ec6958fa1062a091404d806b213648f4777812d007a0204382870723ae48cc374872b22ea483c16185e50d7a0e5c0c581570a061a8c381836e9ccf0c5404d806b0eee484c915922f24d60204044920f099a010401d845f0c2e399c8948e6a995700240c6813519563ce2738c315048a026c035812d007a06dc04087050e164b4c374875d033208942838e8499573d4c6558e711cca20b47f54e71862a09141ca8e7125fe0b0c0da92fd0eee48ac9804cab862a40ac7f592e51dde015c84d80cd077e32aa815c315048a026c03583951ce20b0c0da877724264944915922f24d64a0c0408089241e1334020845f0c2e40ac894902e9ea70ff47a990af048a4b6c1b18e5f2386428638e8ee49ea70ff47a9925105f6016406889fb2236199a7a9d0af062a09141ca82c320461ddc91592829e733d4c18a824521423d8c1ca8e7125b60b0c0da92d50eee0ff49158f2b250620b479c92511c41428618a91c106d242bc1fe83f71fd64b94777882d1cca32ac84dc2dd05f64a5c8144cab9a52015c98e80cc826b06340048135195641aa848c67b0dbd41c608e876aa0d70fc47d14cab99563f661f88dd499573f646555069a472416e00f91309fb30fd418a83f11fb232ec0479022a037478c8e64fef8bd6183a7ecc1b91fc132ae02683f11cbd1be694682be879b0b7415f4135801204d408e81251bd104d60c68315001204d47d48d9503363e2c0268e33079a3c6437c81bd103a3a6a1e6c369009a38cc0cd8f8b03ea0f3418a824505c60afc3e1c77723e205ca37cccbb079b023c7c8419b87fa3e8a09ac18d062a091404d806b00121be41e68fa11bde3f646558ddf1b420e548b387c3058604d41128779242647749358857252a066a7ecc31519763f6404790289fb30c5465d82450e3a49e47ec881d011e3b0a7ecc08f1e7137be0538315048a06e497e8da11fd60e54161877723e2471440e8f2a879b0c541228deb1bde377c1ca81fb0e3a49e41618d6d1b0e1de48e187b306c60f326f7c315197637bc9784f7b864e0d026f7c2450e3a023c90f8ec29bd7029c18a82450376341c6ef930d1a5f0e541618f7b0ef1341e9758315048a0e5416187790f660ff46838ee48df3063418a8245013601ac00486f91fde3e846978ddf1aae36841ca9279013e1f0c1618d87044a1de4909807123ba49ac0cd84cd0b2a37ac10a85470206379419384d71bdd34be0c682451a5e3f627f7c6f9031a0c5412280091fde377c1ca9167058604b43bc8f7b1ad93fbe37c818d048a4b0c7ecce6522ce49e40968e21103a38226e4d0af048a459c0968ee48df300240c681b50df237246548d571b42345c0db82fd1ada015c0678de9097e1b6a6e4c315048a1cd46e48e649f5b0e541e446f98df2063418a8245013601ac7d68ddf1aae0e540fd809f05861ddc90991f124d647142668d8700e24b2a7d6c18d062a091404d806b001201bc9618e65072a07ec1618777242647c493591c5099a38841038103111e0fec1d84f5383f607e47b146f9836a063400486f91ea53e860fd81f11fd53d4e18a8245067a345c7328d571b934bf41ca881d058638843bb8dafa3e2) (ReplayFast.packedGroup 6 0x234004819b0432375402681050ed5086606c8315048a41c410c8d8724e610bc6ef4219a0e2498437b419b848a0b040cd81052262013c654419b80de214c97e83f11bd501360468315048a01ac04d8087001201340cd82191f1606140c18fa31d363c64939853d1f523ee40fa8fb7079a03f429f8fb309aa34a21e6c53d1f720c54122806b013614fc7d984d50e4a46e493b83cd026e33940be83630a7245d41508d2b1f2108660cd804d011a0c54122806b0136021c0048cab0eee049410c83250bca355c93990c71fc214fc0fb90bf09aa1be22f2c53d1aad08660048087011a01340cd877719560c54122806b01363e846dc871901fa08642f290df0e8634a63929277057e0b743c1c12506811c667d08315048a01ac04d8719026e05f41b18783026a1c9469491b924ee14e48ba82bf05420b748148d2ba28a209a3c1c7830e86437a38ccfa1024a0c54122806b1b420e5409a82c3099a49dc38c8d2b03063de426c84d51efa3dc4193884b013e13dc71084a5007606e405a4d2b872a0c540358f2b1a563ff26dcc19b010e02346dc804c9bdf17e49704db98a7a3e8418a8245085e36823bbc7771956355c93990c49aaf355c0c183f11eb51dde6558fa11b721ddc10a8def21b91be639292770df137be122806b026a14fc87b84d521e51dde7d08da120661dda65dc62f0d611dde1228315072a0b0c3bb91f119763caa6dccfa11b7204dc0be836321ba1e0e18a8245072a1e0a6dcd0331ff536867f581831ec532ae18a82451b420fc46554da19dca06147f04cab9f4210bc77781851fd5066e004819b001202342818315048a0fd46554d2f8bf61ac265dc12f06d205d2655c3fd1a5e42ba3c4c12103aa015c06781670b161adc1fd450387ea0ff412290af1cd60ff48578245062a0e5416187790f6607ec1e2836325aa3b94103817d025a007c3c4404d811a002438e804d1b4237546ca86f7062a07c428146fb8b1a1b6a37bc3f11bbd116e1b4917c85830b047ec86fa809b00240469071062a116c0478f8b1d363e440268e33037a32ea22dc08f062a091422d873525fa32aa22dc08f00de214c97e845b07e21bda695c12f06d247da38ec009011a0c54122871d243e36541fa8d2f1bbd32ae72f8cbb20451c7600483fd1baa00241fe8fa3001202341fe873507ea3ce237bce65197640a222dd1671a5604b465d8e08811b021c0048f99011a36e40338f051f9604340c28183209e3b3c7a292730a7a4164833845b09aa14fc830441f8842107c358445b9f9607c409a801304820bf480481b524a232aa17ec09b062e1bda046c00920e2023209ac09b062e0e5491a408d8012021c0479009048204747cc8ecf025a02347e5817f036e413c7a2916720d24162046c009011e40247678f9904824b0c727871d08b5021e0048135010e02346e1810d1fa606461fe9074811b0bf409a4087826a0024046810d010e40aa0c6c5d709e5021e09a808d020e043400480871c7a0ff472f4087826a0234086818d0012021c0c88e711ea506461508def247a0bec0c84f53810e04d4046810d031a091406d80091ea63fac1ca82c30eee47c48e28f2b026e4a040ef83b113d53d4e122923d05ba0afc3bb922f22ea0d8c8e183fd1b934b5c8574087826a02340048dc9010d37be6778fbf0e063f826e4c10d1ce1355e1f88fe081af106c2284087826a0234086818d048a035c06c80db00d600246ab8feb1d623fec1ca812d007a0b0c92c8777036a48ac91786f124a210247df82a1010e483c22e86171b5e3fda6abc08d031a091409a80d901b600246ab82a107fa42bc7729023072a04b492881b524b1355e09a808d01ae036c0c680091aae0ff4772812d007a37248574de583ba0fee1fd86da9b930914035839505861ddc915922f0de2021c907840908ba185c85f8daf89ba11b26abc3fd2189023609a808d1b2a0bf60828092811b04d400482fd0119345e0b18d078b1a07a217ec2fd07e20fd4654ce5f02123f8217ecfd9020a013c898408d826a00240468ca905fa41c46ab81091b410bf617e818d026a037406d8009009a37541228ddf072a0b0c3bc87b30eee481c8b380151b5e341c8be828308d214fc6f24d0793d60fdc1d84ca9811a00241fe921f1ba90bf6046814b031a04d408280091a0e37bc17e90711aad0bf6004818d026a02340a58d07020a345c17e805720e232a46f481e10db5341e68383fd1ba902360c68245026a036c004808d0df637240268deb9bd604b48b38e6502123faa6f5ceb1021238226e4c18d001204d406d808d1bd6372279cd0af048a39aa6f5c3fd00111bee6ef91ed1ad9023604692fd009a0b02046c1b51bd60ff437d8e5f011a375237dc2450df636be1228ddf1b0e0e548e29243058520b686c82c28df7397c37d82dd057e1ddc8578daf1eb50b066b681b71b4104d6004813505820fc483a472d8a621152160c135058241d2394d22f05110b0609a8f9f20f607ec0c6831b05820264688806b001220b415090110e06394c396805d1ea61ca48e28f4d026e44d40b1858d07fa0fdc0f4472980761ccc8a98713258202d426684a50e524212396cf9f03f63e7c68890110e06394c76c81bb07fa3f4c11181bb025a00ec3ad875924561cb438991d50106055c05a8197247e10cc25487e10f2d1c0e08b8702905b3e7c83d81fb0636))) (q (ReplayFast.packedGroup 6 0x52c0a981eb0b1a24d2464c54d119139d605280a10afe4c62464c02b003a057445088c9125622244628935068e0d743cb87530fd639d429180a50a0224e40439327127939d646280f101ce029410d823b037e063c468c08712712286468814f02aa2282468c87702a62342464c8c9005600740ae80f3005a0a5496180f101ce234473a854f047539d647b88a101ce00748988e91043e153c4cd48c99cea23241a5835d0f2e1fac291850125d62352748cea31abe39dc1b482a31d560fc47534e759cea23c41a2835d0f2e1cfc3f58e91014a021c4ac93298a02148a748c88f12b6087c0c3894f80fe253a73ac02b003a0574079802d052a039c89892c301e2027c05092eb1d22153c11d8e752652063c6ae81831d194ca647c89ad12ee087c03f8d5e9ceb39d46f981b91ced3a461a580a1114e0d740c7878f1cea3a443d0836907354c9e10f86c91d6d4c96291932386ba4c763cc87ec9a2f027c015801d0142345c0f153198a1a15e298ac01d005a09b2989c79306b54c4601d8080a61f188c358530d90821bfc34253078da24c841ce5305877a027c00e80a3005a4564980c717060d4bfe41087a6906f20dc42052fd8a7a1b8a979c841102617fa715c09f014602847158f83037a3a4a978c5e90d614bbe00e802d04e53ac67588652a5d702940509286a5d31b448c452e58bbe1802933c6d124cd4b8604f80a11f0a38b40de8e94a5b713ec26352d7868e451a96ac0a501424b2e2898578a58700ac078817ca57703cc0738340a56b1bfc42052a58a023e467c8883ca52f40a429052958d9e4622949c6d9080d4a3e3608847251b203c8c486970c014a1e28985af0af54a16194824f052d4a068df816ea4fb0c8c92f5279965a2c7421a8b0ea4cf0adc42b87a10731498612a82570d61497e1238296a4b340cc1e080cea4a7133c2078469254a1212374c06b047e1ba2926c4d3081e187423452478c3a119a921c49d094648f62c08f52a46f027426887d0a46b042c0888d48a3ef083c8f7c3a9035547b61048102a39b04848e3c20b020547161908340a387137427b51c184920b4a8dec5010abd46ae2ef860290b32164362517b8d0e45de37f884ca2cf13ac36f516182460454705515d8a76108436f862f08d945562ac847ea27b01740b15137900e217289ac0a30656040a88ac32f052944362d7879ea1ef04ac0978df4a1e71bb438350e180d2471a86fd29324bd437617090d9848a497a868c0610c1a09ca863c061006d42fe2f986b0a16f0cfc1de80c306090afe186824105be0afa857c021226141a62719068a15707cc8f78172a1530ea43bd50a78a961142850c11701a1426e18281dd06cd421e1e7834d075942062c780cb03d941f62ee860082cf04e40d5416182ce007c0b0507b823213e2834c41d08d9419e3aa81c2a0c30d7c22cc69f0c05113e227802308b14166420903b8dfe1a32819c11901a140be20b8450a0570d143cc835aa0531fac42e50118fbe12b2804c69f0bfd3ff63f2880f0bfe1a742904feb8a1a14ca7f0c5810196069c0f54fd9888e14ca7e9c8411042195a20cc6ab0c22183c030841908a13f2e22386129f7f1e948bf92409f730b348ad4fb78bd619827d4c581092215ca7d1c75310b93e862f780369f3f026404e8da10a023e663f98f918fce148a7c5c8470d813de67bc835c9efb17bc2f680369ef31a543604f718a1a15ca7b1c1a71ea7144c2ba4f4d813a026c32a423587721b6a117c235045e040a7a2c3330d053ce60aa81c29e57086c0e04f1990661a12782c6831ddf0ccc3714eb1904221023a6c7a10e9939c616686629cd71b4c34786c09ccb215c1a387a10739397e1ea8e538b5e1b8a727c2cd075938f61a3839c9c67092416a4deb813a025c2554db9813a026c6dc4ddf87aa1b8c37083ad065a13b43414dc3909220926dcc5df0cad368628085629aaf01ac3e3920723724824007828a9a53027426987d09a23027c08a81029a0f0d5c00f826c99df163c8bd83bf0206027c0f44ce58b0215e2667c05b019d32ae24f84a3082e44da654c05d04e5214e38987c0905b119495880848eef082c09192b68e8701a4430915502e91c76021806902121c6442a91e30e211c660de80b2878b0c441e247178d6a09ca381c5f10cc11be618892ef0e491bde08584a7008e47822f2c58903d916b6020846f08ca4ac4041404f809e033a281c32709c21a0a217c5ad079b144c2b942c1841a04fc0d542198ade1bca0f0c0b3199e08920c8c11d00aa44c2046c1ff06d205ba043c5130afa16742b9404d835606bc0a3857280130024043804d207634440c58dc303223f4c0c2818320ea3b647a68137011a0a84808805d226a1c0c0b183f71a0d023629e908724e641ec18d810d1f3e07c404c806b011a394c01d81b9210a049429f908109aa46dc3e884a50e2202cc16e819b8682040427b408d826e14f4843927320f60c6c0868f9f03e202640358d110a7e420426a87d10e0a0234042803f0e064042046c05708de41f2026c08700120234026819b00f6043408382191ff638f47f08cef1f160914160805703c20f3479581370e2e4a021e6c3cd062a09141ca836910590b067c58eb105820f361f88fea858304b40a7916684330ff47d183fd0a061e2472f419b809a002438e819b1b2a3e2c037810910a638ca0cdc71d009a) (q (ReplayFast.packedGroup 6 0x180c787835c932b1fa43f688130f3241824c7c5df0bfd25ee3498695264925862c485d892bf0f6437149598a2615cc834854892ab10d42ff494f841244d2495c26106be1e543cb88130fd6180434e8522923310dc7fe451f8d3a147c301491183d2079c02b80d0921f1244264490b8fc2205246ec6110c1e018481748d590821f7c25748c5a2fe2024804835c918319b42f18650911f0f0406583049113016c06a4877814a028c68f486f80120acc36883bd013e028c183825b243121a66da904b08de41323e1c6450d9511f681c904f0c9e415a23cc80910690ace159825b111e24ac00483bd05ba232496180f301ce029404f802b003a028c016829511e21c5c898847906ae09cc1a2808b12ca0c1419a87c304fe0a0c4b085e908fa253c6c0447d911e21a404f802b003a05b4358850b0a2625540b1895902a6380423d847d1ace041c01d91e08f873cfc1538db503021dbc3c8835e88f33d6c8278dd51b924b640c187c2856700241de82b1813e09360518306815745fc1ad4009801202ac4b488c912561aec961824d07861b0435d80a30142211c422879b23121b3c34d86cd1a1e335c670836d062a09140fc812f23c9093600488c91256243c96180f301ce00b44788339052a0d047a7903d06d24232057c5930b8102ae004892b119223142a786cb0156258448780f501e6039c05280a311e20d04057833905064104045903712ca1a0c3279046815f257c48780f301ce007401688f1068209c419c825f0506400a055c90f01ea03cc073801d005a18fc478834109f6257c138833904be4072004c0090a9e002447b824d2676232449388e70156161c0578e35136d02be49388f711ce0d2c0c780af1d222732057c927014a0074051802d0142022c4e286670be2190413a82631f2502ae04f80a1132a02c448e88c1136d002699d88c9014a028c004892710ee39d44db8889132a02ac9a189cc81574cec00488c910ee22244ca8e75136e249c43780a5013e025400e80a3005a028404589c504ea098c7c68e412046403c0c98195015e02ac15882b308f123060c78e2c911303d407380a5013e162c96d4877a6760024493824d06961b4446489a910ee222446089cd01ea039c27d80a320e9230605280a30cce176c2f891110d7a2722444c0a5014213fc2808ce5136d21de07a80e709f2232499d8009124e26544d480a5005e00740519075139a022c4e28457087242e2004c8c901ea039c017801d10ee153444484f508a200244cd897b1216263a004c00911071b4437e48778a9a002436888770dfa236a43bc8c901ea03c4073802b003a4bac11d815f25c2063c4d68999114e087c0a884fb1d650026975824d11924b0c07880e7014a00bc015801d014624444418009135a23544d9854d0116266411d815f114e25dc22a89af043e054421b8eac8013231405280a10146002407880e7005600742ac854d0476057c97088c111ba21da441c64d123238ac460818f110538ae1a585930dc60f0c933491981e2039c015801d1232153411d815f1c55244646488c5049a4b0c07a80e70146252c2c78e8d09f23e6c488891920eb0adc83b491181ea039c27c80a520ea244423d90c4a0eb0d2c05280a3056e41d415b8559260d3e6e07980a5014600b405089b3001215649a24e8da586029405186670b2603d4355915d0a91252e1df892e927b1774888492f8d661b6a468ce23094e3daa444c58f11112316079802d0529222607a80e7014a027c96d424da67623244a5824d11124bac49c48898a9a22244628935077e03d4073802f003a24bc468858f126213d4228890b886642e2468c6d1013e02840f5814b2549222649e80f101ce00ac00e80a1036a063c2a68935111208ec0af821f02a23a32126c8c911a223dc462818f049a242a468c0a511a10936052809f003a028c0508f9b1c5a0adc1718947049a3e329a2c34b0da23c4c36987ab07360da414a8f94a64f0294051808b013e00bc00e9326a6870adc23d9074a6831fac290533f813e00ac00e80a102c607aa99ed22124814cee3689339a3124cde42386c6a66b0f0c37053338da22172998cea91d2a06e4700491d8afa38d2441c8c1110603c407380a1123a08ec10f8f84a65f0f0c742532788aa1322911d22106b9419e33586e09f071aec7c0c6d10d853c4604f80a306093c3e40987949d270d140a7835c9d1f0d141ae48f7877e027c05088f691c309741a2922291bb029405180a111ba022c47082b71e223a4c0bf8f8291bb0b7400e802d014209d446e82631d1e3e040bf8f0e9c53098c714447988ee11e43774ec1a0ce1b4a464c8c907213a963c8923e9d230adc9834e2b91aa26cc15b8e2a9c6b029405085a10aed38ae0518e2b1c6a06e40dd8ea49c6b38ac04f80a31bfa06dc71a48f78b1208dc0f448c9a58603cc016829511920efc74883bf1a2e0fcc1fe809f014223dc2c68e7503d6052c1a2835d0f3245fc993895911f31b4441e48f7813e00ac00e80a3005a02840b181eb0b060c1413688f711f22664453891902a6097473c8eb906d23b0247bc34511ee223c4aa932d82a60d74995d31d265123de1a2932b11ed24560a9932891ef49041ad88f702a621f412e888291ef23dc12e8914a6571e64993c6cf0da54c6623d855c9d2324ac44483471d220d743cc8eab8da21b4a748c09f0142) (ReplayFast.packedGroup 6 0x1e447474e9f86d2436a665ce9f199601d40378d6b0c123aca74fcccb00ea169c77e4d718b964d0a6b4c0751d323abc0f18d711c0d332e07d80e919963c243388f0a999735a43048ccb268611bc74f8ef29d6722a403f88fa9d3f3a7c9c18ec49d3f01cc76882a111f5332e6b4846f19953a7607d80f701d200943cf81ad0776486c2f24e8983723e22665cccb00e601c403280290036152c74e8f071da63a2477a85d7214e4b9c75a935b09623b1c086928310ce021c780803f047e1c1c9bc840f1d3e04bc3764e9d8a96332c03980710052006c2ce85cb1d0e3b4477992e708a2173476293791d663a7408690b1025e4b3c9414d71837221ca6b4c06f1ae2169c6b2c06f272d186603780731ac60c6c1878d6907e23592304c06f0b76182430c9397a68635ba9cac7c5240e454c904800d245118662dd8618995b13ec6f342a98f2a1dc415446198c321824413c0fb01d201bc012802709f632b46d8913d0a5e209a9c8d3970db54e2e36388b68c33182407d80e909f61862945c5e90c2137366e68dbca2e31b1c23987cf109d1866037825b11d64a2c6f8816b8c961924099c5e90c2504c6187806524d61c9496d86ed2372187c30c813102660a2437a816b108a1b0445b460991d601cc038938b22e24a2c304939508de4e649a1905d27223daa9ccc8eb251603ec07b80e900e613ec7f8905d07fa08ec0ea82a1213a06d46898e68a72b03ec07b80e900ea01cc9ca84fb20c63fe415083fd0476075485181b51cda344e1878d12a72f0efc0ae539581f603a403a807300e213ec8318f7327230a840c188788c1345c447585530a5e1adc013860908de4e44413d159104d4e4607d80e900ea13ec8184609a2e223ac94580fb01d24e548b888eb0aa61adc9c88027195218242de880113321e441a1835ea72b13ec81653938bba17fa9c8d39101f603a403a84fb21e94e4607d80e908de4e4427d90eca72345c4475928aa2e303ec0749171271f13ec784517181f603a403a917109f63bea8b8c46f26863bcc8b888eb0c9545c60398ed111d6183476282a1120645c43634ccb8052006c35b86b508aa332a9c5c0fb01d24e2c27d8ee6a71b4d0c9c3538b91d603ec07480750aa614c427d9386a71342ec23790c2a70f43049c2c46f21714b9e014801b25cd410680b9040a70718349a24f89812e00ec05a87150e2248ac8f887d1010209fc0b74e319c623e240dd8e3a9c6306f40db8e30a70301d40388f2903023aba7ecc50b0b163f629bfc4910cc14df61b4831b21554dee207847ea39307e48e4537981ee00940d6902f0f3d4dde42393758f220d6a9b9c261247d35766c78d5f1a8606e46ae4d8fa6e635240dd8d8ea6e706f40db8d46a6e3098c302536f80de35ca9b6c017000a20b29b5c07100de36329abc3bb26ad3aa6038806f1d5105ae0b6816b0ddd4da638287bf08c5214e42980b4a0870e3c365503f82a6149a2d6c40b0b59401e03a807300de36dc80382a5207d402e039806f1b76402c1529042a6cf41f49aacf0f06b542663429099107522160c1888491eb054c47a488590f24d544424ea99cfe3aa46b3807100de4d960bf8d809d5301c473f806f1b3939fe7548183030a39fa754cea903023c8a906d20d051d4d8e012801b02c54d860c08f5ca6bf03dc074935d877e08ea9adc18103063ad26d2c07100de362c6d2817f1ae1373614f8dcca1030f0484053578b06069c0f350b18306061474348eb91d61b2485893430a9a21e4012801b11ea058c0a98f08a16323ac364838f01f603a49ab84fb00de006c01390b104e64d246f8807300fe24b44c29359850641b29abc0730036009c4429343216209cc9a4906d26ab0a0c459535387aa4d2e1db840299cb48fc4454ce199c23392980c5830db54b8698e9240a19f01cc03883e3069a0e32858c07300de37c483682a1206923ae0398071260223aa820c07300de36d481e82a52009405e15182a1202d23ae07d80e900e601c403784fb21963d748288dd7208242c41b4888511d601fc496504180de375c039905100ea43040388f5d01ee009436e90cf063a187426b90411f4a02640fc934b07ea424c08782a325c24d468d9934f802e11a29a5c0711eba07e404c806f1bae4d2c7f1810d23914d361518878a69701c40378f5d1bae060c7f1534980ea01cc9a3c5e90c75408603a806f1ba60a8481053458036009c13951979232465a9a1c0fb01d213ea983c07300e24c061ec838aa5d71b5c98043c583ea0f128dfd1bf02e54b861878d56a5b70c3c8d946eb8dd60a2a96cc3b9075d4b0e2c181eca54b0c74145405580aa45a28fad14d08d94796275846ca21b17c4334508d8c5a497a83ac4b920c3105c24d50478626042c904456f8ade1e7a820c3d5221940de8ce8294a05f0eec88c50238ab20672807c1f923e9402628a84250d61400e2b8912e9f370c541474f93839a059a7c6c1ff02e910be2c08489085d1d1e0fc812f036e05fc3a34f5b889a01743094f4f847213c42ec4e91878207a42f28e8d82721e7a720c4e70cb6109424e4e35845e2582715c841104219426eac8210fe9372640c878e9a1f0edc84349df9a1e277c0a98ab89a1f053c0aa8a4c99cb21cc0aa889c99c3053c0a988cc99af01cc14b802d020526de423880f0bfd26be1db86da9333142c3584995886e2654292869d0d42))))) (q (q (q (ReplayFast.packedGroup 6 0x36140f9812b00e636dc65282250eb647c404683eb1bb9329603a806f037a355407b80e900ea01bc012801b036a06dc6c980cc937706f466d48fb8036009c1b3826c90c3183c0ebc6ab0a6501e607d80e900f213ec0eb46098aa60a1e2c5850b0a65075e143806f1bae0a1c0eb89bb00f218242c9807500e21b24430478b80de368a0ebc06f1be101e6143860900f2075a2ccc5d71bcd075e03781d70bae33c46af41d7999a23ec03789bb03ae368a238c599012e0c3c085872680f311c42dd828700f2182403a806f03ee1e2c6528d671ba6374426a8dd70ba234746b68d510db6077c6ac4d6d8e3603ec074806f00ca009404b8109008e1c9c18d831509ee373c6e084a5016a06d40dc91f71b21347603780751ba613542cc478b850e1e2c666c025003617442c2858902be26ea64fc07100de36223c5c079050e23ec3c586da937701bc6b748fb80de009400d86b702c6327a3c5c78b0db21b5c00d802722b209b23c5c78b0d9205aa3c5c06f11f635ca238c28700e601bc47d8d62850f18242c9807500e60a1c23889bb1d9911c62388041050e18242c980751ada39dc2dd85d10bae39e40fb8ccd1dc6347436d878b1ab3009400d815c8f1701c403a8f59021a006c01381b507821e2c1369020999b174403a80711ab2333474186db199a1a8c1f58edb1ad63bb26acc025003635649c84e7980ea26ec7574e77a68635b614386090b2601d44dd8efa9ad70da442141d783ae1b6a3c5c1830f160202445c2e5016d11c6143807900ea438c07d80e908e213ea282c5e90c1d11c603c828700ea01c47b385d71fda060c85a90e508e21b243e688b7109a1b1a143c50508de01e44458505050e11bc03c80710bae35ac74081831d5935ae47d85049acb0c3c8db4505850e11bc03c80710a0a35940c193431ed535966ac93431fe2075c9cb86da9ab701d49c6488b91f63bca282d3431de50a1e304807908de0a1c44584d501f603a428284fb1de61824678c5931375141610085bb0a9e152c45b889d0d8e211c3f285250a0a140491485970f6e1cea4ddc07500e215242959362911703ec0748071004a006c7ab8cd91ed63a047b786c9116e13ec3638587108e1e440ae9241111618661dd86da850f11bc03c828701f603a427b8ef2850f18242c9861908de01e403a8071050e42e436488fb10c3154c2958548850f03ec07482868c3311bc03c80fb01d23bdc876828791f613d2098d0a709e901e600d802900f2114429486090b2601d4038854880f3009400d91a500f104be038806f03ee08046bb40798c1204bc26a8e9d1bd201cc03281310b0e0a1c100807926de3c2476a84b10bae3c0c75b809d03064d6c3518ee080f318240978e9d026216ec26a806f00f235bc4dd84bd0bae350c6af81090c3101e674e86c90c1204bc09882870402161c26a8de900e61a8c4308cf1097a12e47688cd11dbe3bfc04e840f00f133c603980651c1637ec6ff84b10bae38246fb809d03064d6a430cde909aa12942c3828704021b243518cf10962175c083803b012e080426a807300ca192c324860d0c2e21846ad807f03063a8c7838ea09ab701cc032935b1d720a9443c486180e601947648ea71dba3af40c1886125624a0a678cd6d1dbd0a1e2c384a509aa37a40388e87097a175c6f98e770db607dc14383f71cf90a1e038806f1ab6041c01d8e8b00e639ec032801b004e0a8c1878f0723c235ac73c41318c1204bc26a8e9d1bd201cc0388d6519e21b249a18e871da233441008ec51c16130425c8eff081e1a8c76f809d00f30c3c151810f00ca4d6c9048079240e04c42348013050e47a2762cde9268612946b68edf0d4614b48a04d6d820e00ec0398ed100ca006c01382a3061e3c1c8f08ec51ad70b74306827099e303ec074938e9377025c04e8d43097235b230cc06f0c3201c46ad820100ca33c2097c075025e26ec77d4d69847e0a2243fc07500e21aac2a4412f8c124d0c4dd85d100ea01bc6f486db0bae03dc0748071004a006c6b58e831d5e060c09792591c0e35a444b83bf10e606ac05883b910fd3be607b80250f3e0eec0d6412f80de01d46b580711d06060c086820100e63b342dd859301ee019425284b1097a3be470384d1007604bc74c83b7009a06d466d412f8306043409753998f320d8274ece9d27364d8a74ed3990052006c9cd84510962182407d80e91dca13ec2eb8ea9010e3a7445185591d294e6e9cd9398a73b175c9a1539b81f603a42a584faa73326ec77345998f6e1662744c6af0a911c063808520825f04bc744539781ee03a40ec823aa6b7043c151830f0fa2438438280030101488612291b2a41f3c3c30250d5862a483a835c2a120d5427e19a82a3200d075e012801b03ae05727c4c58708a1364e6c98f0b877206aa783c30f047e0b948f080b708be1c54917828a9e030a7c96d4efda4423a3a77ac6770dc137a6014801b0d6e1ad422a4d59804a006c35b8162999737a42538d588c13332c47d86089d6743ac2eb8ff2937714c49b148fb8a964d8a413d0d507e2427a304c6091d6603ec074806f1dea209c4758648904f23ac66580750c123bf475989bb01f603a4039806f09f636ec363884d0dfe192c2f488fb0c7a19ac413829f0d153bf675980fb01d201bc77ac4fb1be13b4e15090249d8f01d40378cad81f603a46564eb5908e) (ReplayFast.packedGroup 6 0x4384399873b0dda1f2414284688ec304c417f846f21da1b24039905d03e6043403c80e900ca006c0678e69012e06f446b88e30d8e213c40385bd09aa4df49ad90d307e24272397c2a120391cae6f48d308b330cd403982a320da402c973905c8857052c0378d8f03c621ca13fc11121c104c603c814b02623aa4037807104fe36049ce936084ff01bc09880790302052c754939d1bad04c603781311bae01bc03881311b0209fc39d939d1b3a07cc9a185bb0b9634746ec427fa73a01bc098807900e236040958d9d03e648a213ec0fb01d2486a098c13100fa21e213dc0e90052006c22980d10b3217f416e872f0ec2099a0abc029003613046b6413180ea01cc0ab8131270e4144866928327064092098c07902ae0bfc23780fb01f203a403981311a36412c984908f068213ec2e89158826301e401e8157010204c413d9383208109ee6f480fb01f203a427b834109764562098c0fb01d200a400d827b219212c4098427b85fe055c03c807320aa4c2484a80711ec204ac01e808100ca0274267840f04f61ccc9ce8fe710aa07cc653827f241109ee0388f6100e6415403286ed04fa09ec8f581f303fe3f9c1fa90b282af0bfc03c803d01f603e4074807500e601c403280270e0a1c1c3dc871302ae4e2482a8f61219a33b42eb812b09ea129425884bd2192398c267840f090202dc6a8864d05ba0b5483c41578e0e21b46c28d5500f201c47ae812b1bd21cac389803d01ee00a4012801b1b2211442cc851d0a5a39840ab8cf1036a10aa6c8c0f7004a129425b84b91cc202d40da81bb085710ac7d24d5580f20bfc0388f5d025601cc82887070e561c1401e80650052006c862809d081e1ba46a8902520ee4b9c306851d0a5a114c0ab81b51aaa131a6c2c86d273a33b6676807900e21c148f18fe31eba35c60f98d5f825648a2676cde901f603a427d870b0eba01e403885bb0ba2172c36d8ced1e463d7c0fb8225037a06dc70e81d11e2533b603c870523c604ac6768fe51ab708049144ced9ae201e2436c70523c60bfc237807900e242e47ab812b1ab6175c0b88fdc885726bc0d542ff80ea10ac17f939d2181166607480290036033c22881b51b0910ae03c859905fe01d4038939d085606047b9442d85ca02ca215c59905fe01d49ce83fd00e6418c9a690a285f30be46ac42ff8b3201e403a82ff1fbe10b47eb842b10da03a400d80cf00ea33b407d86a30b1213d47fc486d80ea33b435184bf1ff110ae03a80711e5204ac0398fc902964e0401e80650052006c71d8097020e21b46af8715016602d416e84a51ab23ef4941823f0e0e1bb4395842b02ae3fb428e84509abf01d40388f29025601cc7e4814b270247c404683f11fd121b603a80711e5204ac0398fc902964e0407b8025036a38c40d5839307e23fa40ff831b06d24bd4046442d80f201d403882ff1e5204ac0398fc9029616649c080f7004a4c2418787052466478c0468fe9085a06d44368e3b1c6247dc0d58fd107264372436c0790b320bfc03a842d036a052c9c080731f924c24386878d061e0a8c08780e900364abc066442d80ea01c4794812b02964e040398fc926121c14383872b0e26043c01e806502ae14747fc8d5f1fda10cc21680b51aa238ec7e8926f1f7a1ba404e886d096a3fda6afc0750052006c22884a5097a02d471d42ff85fe357c2cc8079030a01d4039807120c63dcc8518d6f825635ba6c2c51d02ad357e6af82ff0b3201e403a807300e243048318f7302560fc474f925a9ae304ac9674d5f85fe166403c8185021a03dc074807500e601c4012801b036a06f40db90631ee639b47da81f3019a06ac16e83931abe4944178903121064a0c11f831521bd357e01280f703560e4c03880751ee601cc83190a31abe4c2415192990e0a436c91991f721b2420a6b7d2cf261135b629684509abf01d4012830f06360c5484b91f720dd32e6984830f2359074607b80e9004a006c0e88f0b01990bfe17f81f300e201d40fb8d711ee90bfe07d80e905fe13ea653d1f10256215413e86f0994b498c98442ff8b3201e40c2810d007a052c074801b194e1d6c9158081194a0bfc65c925910e603e407480750036009c840834104da357a65cd22b030a01d4039807119723d0c67dc12b24a932e60c2810d250632e4671c5d10db532e603a801b004e1c5c67d4ca58b3201e40c2814b1972179465288729973166403c8185021a00f43ad922b0eb21c4c07d80e91972338c95680b49abf427c80392832031356600d8ffe99c71b6436b807500e6397472693090d46395a65cc0f700ea00940da8e31076e06aa653c5bb0b3201e40c2810d0451329607b81b5004a01d403c859905fe38c40d6857d037a01d465c86da85ff06dc0da80f701d2009400d80cf0b0e12f425a82ff194a021c0d64ca580ea338c36d42ff81d206d400d80cd036e0614086803d01ee01d4039807100ca009417b82ff077206ac7d98f8f1f3a3eac7cb8f17081a4a0c0958d510e0d166603a806f00f2329c6e985991b3e3b1c6f385d1194a04443518dc6994b17442dd806f00ea01c46c2817f194e329436d4cad837a32b26aac0e900360bd40664d51813609143764cad821202d22ccc07500de32b411b807500de03dc0748599047533c602181bb02ad336e014801b0b0a3e22666c3f90db53296037807500e2)) (q (ReplayFast.packedGroup 6 0x19413e84b11c4e385c7128e210ec2135404e8cb91c350bde07480710052006c92c90a71c3d07860c2810d0dae00f42e885bb00e201cc0de89bb044a0784252875b05ba48ac04086a31ab20bdc15182a51e650bde23780710052006c8538f50825f09ec2e585d700e201bc04682ff00f232846bb8d8b025e338c1d1882705ee35121d1c4d500e201bc074801b04fa49640e88d83094a12d46ba840b1b0e04b40db855908fe473c0cc42f780e201bc046827b05fe04c42eb85cb1b1604bc26a8d7700f2010c08481bd1b1a01bc03880731af601943b08d7f061e49ac389842d016635e416e8d58850b03e4038806f004e026c04b80991afa35146ba82f707460b4a13dc08d04f601c4037936b05fe037c14293831af10a16038808d00de09ec09882ff01be37a466d80790d4635fc0398d7b053e21e42a588f484f70bfc04680df19b601c40988079029609ec79690b1011a0bfc03880df1bd204c414284718d463d52142c08d00e201cc9a68f4684f7336c6f48ccc81bf01c464f846f1ed5023617f80df04f611bc046828509723fc42e68eb3040211c225cc28502620bfc13d846f01be0234395807320ba01e40c081f31ade11c484e90eb0b8a1a8a142c13105fe09ec23780df011a43b436480790302052c2a9938b0a16213c2998807050a238a046d39d01f603a404684fa8857162c299408d80f209ec0c0886705fe11bc06f813100e616ec2e5842b03e60434238905f1ade0232238c5bb00f209ec0c082ff08de04ac26a8d5b0a961cec2a7889d0f6e22dc3808596885701cc0328ff31f8e3fd410084d50ec24d6c7ea427b81be01e409882ff029601bc13d817f0856166439485d70b96174465184b910fe366c68d84710c9623ec309447180de175c238472980f204c406f827b02fe166403a80710f16173442a80790262037c13d817f0b321e2c2e98ccc8c3f0724067447188e235222ccc14b01f603dc074842b0aa6142c299858d0b1608ec27a878a88571b2468d427b81be04c403c827b0b3210ac2a94599829603dc074806f004a006c28585330b1a162c2bf823b10e606b40678d8e885701bc36493431be109ee13d854f116d09ee363884d0f9a211c3c884730a9622742198897086e22bc35a858701be169c36d887f19ca184a06fc13100f210a421586c901be05fc45b9171026210ac364807901be05fc03a807104f622a42a9938b0a52213c4038d1c84f716ec06f810d00f205fc0f9812b04f648a206fc13108561b2421482ff00f201d403980290036037c2cc8729116e187c22a92e70bd218f443c86c70cd621343e686ff08e61a2c15182a51f75187e2a5807905fe04c421585990e521b246784599826210ac3648079273a4e0c30f81811a6210a443c83fd0b321cbc805461f826210ac9c1939d0d9210a4039806f08e636ec6d887cd109a0ff43638dcb053e240a06fc13108561b246f480df1146187c2a9935f116714b436d461f8a9610a42158079030211cc3e6884d00e604c49ce806f1b761b2417f899f0c3e1b040a989a4914704c46f480df08561b2445b88b30d721b04427880711c6336c66640df826210ac364842905fe01e4014801b0e5222dc45986b90d82211c426884f0fca1f34403847311c6336c2a590a701be22742588087114633b6280852091c7170c45447298d92052c07d80e900e601bc03281811b32368c13e87611a92366c021923508e2154c27a84a5088e1ca4471447180de01cc6cc80650b76172c6d2820109aa11c2215c079085633b40c08d1a933f054c4cf4d1b80de37c49ce8da699db33b42a68ced085610a403a8071113a153c45488eb0b26152427f85210fca20042e14ced885200a400d88b71a8e11542a9889d1a3633b26a3c42b1a63152c678c8a92716213c40385c2885733c403c817f08564e2c42788070b76154c294807500e234762de85930a9110ae67885bb00f205fc10d8de9085201d40388029003623ac2c9854d10fe152422a8451113a184427f85130a424de43f6879919ca1b6c25d8157050a10aa672c25b00f233841dd8ce499e301e40bf88a90a9e01e40bf88a90052006c45b854b08aa33c468dc6b9269222ca678c07902fe22dc2a5889d085233b636088470fca01d403885a70a9213fc2904ca7847e3c02471d3451b2d1ca611f830f053e222c783871502da1ca246bc711081e1ba2466d1370b8521b62b881ac90ab1a9c2a4427f83e609fa413c099012e026c07c80f700de009401388271a8e35341d182d3078206aa413c099013a03a4037801b03a2496425a8d948ec303ec07c80e90d9213ec32583410ba21d1e35a9158897303ec074806f194613ec2e886a2811b07cc095808d04f747c43ad8228811b356c046882681bf11bc395803d025601cc7f88fcd200209ec71f938301be3f0213dc27b27063f0213dc0731f9a00f403282a1047e09ec25c86a31ff63f6c04e840f21e64c2206fc23f0542025c08392830e0a478c8eb86e92452117406f828a850b01e409582850a5a055c0b8802900361144252810d007a01cc39991530e261c2c65680811ca239cc15092e71c8d0a1617f846f026201e407b802521da1b24142858f0b02162c0d68faf0e8e06dc47188cd0e031b1c2808700850b0bfc237807320ba07cc0868079007a04ac07d806500521d842c1849b21ce0274267840f02e2) (q (ReplayFast.packedGroup 6 0x3bb612e8b2c9dc74c8c2934edf82aa39948d54edb869a343c1e7838f050a0e12768c38f07093b363ff88449d930d1435e86f49d8f1854308844b1f413b161308ae29d6b3c3c1b04eb382a6275a715ce2b0d893aa636f866b0ca13a9e02c80d49d47098c750c34506b53a7e9cc86d29d3b0edc4974e9184c60d82743c0b109593a0e35386da9d03098c05882ea9cfb40ac3694e7b8f320d7a73cc3b71cef0d341e783ae9b8705546e14e6f80b2033a736c3451cb939a6787835e9ccb205440b87990fd6398c1af4dc392f6370a731c6a10a49397612d835a9caf136c24e4e518f2e1e643f586d30d321492726c3e30dc535166a285249c8f40a42934e3f883a138c24e4e3b8d9a177c8a486009c570d149bb4e278d9a177c715474d8e9a267a712c4a309b6132a711c21f119938861de892e930f01e44c34e1f82d6185270ec0ff02f9385e0c48e3c9c2700cc01181629bd30d141af4ddd82a60d726ecd18b1979374e36892d69ba314946e5c7eb102935be273832d1b95269642b8d6f0fde26926e7c66b2669372e16d803509451d8635c87611181371e106813f0359370e36088471a8f1e443f28d469b83048c27d4db7a6ee1b1a6d8d189107a211c8bf8f788adf18fc2b74da58bba4bca282c63f0a09368e81485249b3f208c78c4d9b8fd6148a6ccc5df1145365e8bf83609b2b05f42a44d93806e0d546c8c5170d61363e2808da10fc614826c5c1790293145c0a44d89804609ca6c3c205080503e601380f905b5361619f830889fb13f43634d839c7a462c91f4d819d6a1b126bfc44b1afb09ac3094d7b82aa1b4c6b787990d3e0d726bcc205020535de03490aa9aeb054c0aa89dc9adf1b347e94d6d82aa3592465c079119535962938d59a63a0d826aac07912dd3546127832905b5352607680eb05b600c40d54d1d8d9a34726a3c5231a8b1a841ae4d318da2399268ec5df1fa5346e0aa8ec09a27162474842fd83f60bf209ac1fb026933c608591e685e7139c1794ce5812e411a3a1c2010e85222e022888a99b707f4811490f8b02243a4ccc6b71331336626b92468e33010c38c4ccd87763f8215ec317057932e6267915e90cb080c432482784a2209a436c21110d932b60218cac994b161c9934ca38b063d8a41cc107107132861db916c8227084408941318c4e04c210cc2110431327e32e90fc8e3f0ca438f4a6b893e127428684170a6526ee30e86e8934b1a742b1499f8132026c71e496189da0cb40814903a3020d7247dc6d1108123d61ea86e291c70cd420148d784c60baa45bc14b06c122ce11b8960915f18fc29d86369153091c14a48a384c2180244ec3d50dc1225e335887987b21b82439c25f20f9219e191829a90ab00c400f8272904f0dcc14c478b848e0a623b3c49b01151d866e186c08e5f17ac308472b8d1a1ca68bb86c68e030b7c97646eb89ce0cb432f86828dd34db437545d1848a3e6a2e2c5af1ea5166602e81648b2f10e48d5456f8bd218da25ccc2702aa2aaa23fc439086e2c32238cc790872317a089c1470add013e089804e88bb0924138442d8a1a15d21d1c21102cd0e86358841b05ff17d401b42f78c524792179c65f24850a161278e6e84fb1834030827105e6338c36d84bb09e5078608d809283a317dc2478660832f065c12e82611505065e535826314ed055e166830082631a94355812fa33a037e1918296811b1874952407980e201bc046813105fe04bc0cb807902ae32846bb939d01be4dac459914082af03ec0748029003611bc17b815709ea037c459845082af11bc13e80f701d201c42c7815704763cb20abc071273a12ec7934079832e04bc038808d02620bfc03c807303a200f4237818505ee07842528157050a4d0c7a38e230d4632b46528f54850b129417b807100e601942c09379050a12ec2598f411ede387c78a8f690ec2025c2678d651ea10a162c584a500e601c406f8f471efe388c78d84b725ce025c656812d1eee235c79d415783c20a140ab84bf01bd0a16237827d85ee1b6a0f0c46f05ee0614086803d00e203ec07480730052006c27a80df1e8e3dfc22884530a5a17f430686a31e763d54150823f25061c1c389875f03c2099c3b38e2284f7163c0f641d180de0234038812f268636220cbc12f011a0bfc07d80e9032e11bc27d8c9e832f04c4097935f00e201bc04682ff00f203ec07c80e900e6019401381d11af635dc1428d831b1213d413e84a5096235146c38043037a133c2078cad0e224b4c3dc847f090215543268ef91aea04b40f891b7032e0c541c982db1af907469af86d90dae01c40a58073007a4d0c06f8f7f1e8e4e0c79d82a11e5a42c408692830e0a1c1c389847123ae01c40398f47047e0c3c145845d03c2388c0e88f1b013204b437441e1837a10b2097c08d02620bfc03c827b025e11bc0f08ce305ef01c46f48cd883c311bc2e585d700e2078417b81f503ee0fac7b242f780e203dc03980251e4e3c7c7988f2f04fa1d849c181fd0406384c7908f1d1e1a3c9415183a1035606d468941e188de00f42e585d700e201cc03281e11e4e3c7c7988f2f04fa1d8426a8e131e42025c08382a3061e49ac3e887130e0a02049c18f1d029e10b20f0c46f0b9601cc0388065021a06140f082f707463db47a08f6f1c3e13543b081d11ea23c541879309013246b21d1c07100e6) (ReplayFast.packedGroup 6 0x4b3e59f828319254abe1178103017e344a952c51b0ae94a660bd8548a51f162436d526fa2f61b1a928c6b524aa496416685eb0cce198c27392350782029424d802924a1496635a912087a70f441e952558b064562928c67d07aa040c0cf83b0a48f16248ac5235878202fc19f83049957146424e4487a27632ac2439142a467483c1ad51e7855e479a90dc1a70af1479e23a8656a3c3098c5c751cfa35a02aa8dec3e31d0946de33591fc9d8b098c76251ad87aa3a128d5c3bb07ce067c1d751a5887210dc60c519987ca3ecc1d6461989e213bc08140ab8156163435b86189c3b3de470e518f8d9a4ce27cec6cd1f3945c635882ff8be60bfa8b6c4410a6545262149113a6aa46aa5e5c263107a20248bf836106b6052c34f91490a65290619c82ac815702ac5208bcb1fee3266642933881572f2c0558a4118ea29040558c990d9a21743f58ff7190e436648a8a6497973fdc5e590d917024ce286ccf6f1795327e356863697972f2c7fb80ab1f82327c5c1883d0fce24545054c9f97960f5464f850101563fdc7e083bb1f6a23d40c485931fff444c2af4c9f81563fdc6458fc10dc219ac64f4fd78f721c4276dc5b70dbd327e8c488571c7620cc40c868705be45025e5cff717963fd499c4bcb81562df477b8c7a94b7296c3c74b7f9f2e040a4cac7eb19d902ae3598c9f01563f5c5208bcb01563f5c5208b85191a1b3441e917f1e523a82055cfd701562e241318edb179a0d144ca8c81262526561dd8ffe81570eec7fb8fd71f6a23d40c485930a9a02ac5bf8a0516ca2dd40a984370a024362055c9950d9a215c41e87ef0abe1a8413180aa932b2954617899518c537761a28ddc9e67098479950b584c642d28afc18903cd45262148602a283177c32951379ee60baa87ec26121f91ff636687fca1fb3a8478792e497031b3c3668b80a1e7098c875d35525c9202e41e917f10120d6c34f86008e831d04405447988f21a32642c6cf0d9a321278cc11b03d9246648c8f18a1cf1e4439e50e38bc61af433690df8506188286ec6e121b713b43714dd59baa194286cc5251b96263a78ac5011e2a4a5a4cac15304c62652869c1532081432621c8f6aa16b0d149b34f1d88723c72808d0110fe942c60f381e92157015c0b150a782a63592851c331206d427e1a2932ca13b054c77150998c1e0184136501981fe13d27ebc3d511ea1b842c9866b213122be2f488ae9fab19ac2c986de9ef3139424f4f4186721a1a0b5c42902d5351e28a86b099471fbc0c4900a94b71fbc2af4a419faa0eec7bc8a41034e160c6518a5b1e823f5c634c0210062058a52dc583034e0eec35783550af2139424e802302c64062520ca411faa23d42c9909d14b61b3c37e4a5b98d2296c0a98d46a13b1b3437e508f8866463c6764fff834e3ed27f6c80710753e862c983c30dc53d9e02d81ea9d5311ec88085610d3a164c7544f5186ee0eb2520cfd507761ad47bc8c9f1f6a06240d38c810da620f442e87990fce1fdc7b38f51068a0d6c7f68a41211d3d9e7b38b889ea32eec7d085011785327e1dd834d07c63d448438e4d0dc2327c7ff50978c421ffc418508fa28e054c52a508382a6451a83bc15306c1290628091010a46054c5204fb587aa3ed26a3c5bd1a8e2002837c5130d61418e272849ca0bf1b348c4505d88f63f34811c7f12045411e1988294a0830d148a34fcd9f9a1572818c50108f610cc29084a920571f7c3f450239002408a814c85d100e408e7e685bca043444c8de501d8b2616f280cc1e703d60454068500b8a024402803c021006a1142640c6cf0d9a32027ffc5430d613fee35a92f090a321443cc835b0d361a543614ff98d360d6a7fbc5af19453fd636786cd18d13fce19c90589fe30ce41734fed965609745ba4fe980f222427f3c35307593f96360903b10993f8624f8fdf89ca3f7627386de9fb7178c33686529faf0eec7a081e703d6008411980d09fab16341dd8fd38d6a1b6a7e8c3af0762028c1a94fcd8b2623d27e4c0a101460ec21a9c35306aa00da7dac3b101463ed270ed163093e38742a44fc787aa10027e0c6cf0d9a322a735c6cf0d9a2f1a428c8511cd5389671284c89f7b132408c84fa9f770c8416a4fb587aa460c1d88fb3865a1b827d7c427006d3d461a683e31ea20e327d5c3ad193e1ac27d0c6cd17862ecc7cec8570fde44027cdc41709393e5e11984029f1f09741ad4f898bde17a48fa4f67979a0d147b3835a9ef31ad48174f75a28a09b27b9cd970f01366e34c869b06be366c3cb4f6f84c636de6db928e9edb09747504f6b8d9e3c1a7b4c8490d8d3d9e12e8b3c9b6336c4347869b244506fe10f81be9ecb1d443aa917f0da61a6c1ae4f639e1e41f27b0c26304c22b9a7afc39108013d662fa86b09eaf098c1308aea9eab01fc0c34f51850a0eb2797c6ab1e5d3d0e366883c9e830ecc1d7832b05a93cee82882a31bad3cce1318ae49e5f0a4c31e4f2d8d5a0eb2481c345029e240c0e14f2984ba2ce26dbc6951b6d3c9e0888ca69e4b15fc2868f2380c201742994f21a2fe3a8278fc34d07693c764c78f1ba682205278bc58f23311ff68a4898e8f8f1ff43e34f15887210dc60f4f1382a6148a780c7991e013c3621b85209e17018422a4f078a024a5a781c4391ff93c0634a835a9df70abc1834ef980620b5277bc2631c75)))) (q (q (ReplayFast.packedGroup 6 0x554639546f84c62992a36c153157d51ae36a86b50d6e007405284c708ad51a60a98a66a8cf47942a45465868e0e7615b839ca8c7192c31c54618be2198aa2fc95f239a21e2a2ec58b125d437e35e90dea70349249c0545b841623d29dbc3d521ba1b8c37083b7276d51661d582191f5518861a286bd05063e3c31087ff8ffe1e3a9dbd3b71f8d515e2f894558cee198aa29c6b70df70f0437d545184be4b921d1c3a30ae53e2e7fe8f8aa89f1ac431e9449a33a5122a26c66b261918de33b8636a62f008498b544ba5ce43b2a24c32f06fa0a52a23c035052951161308db6a88719dc43c54418d9e20f2457c8af0dbd4e969d28036a39b13b48e6543f8cee1b7a23cc4790c0950f62dc86e2a86f13b42728702875f08441d750458cee18e21b6c28306d9403635a93029b9b40346e68db2a01b403415182a1203d403680682a520894aa629c90369953091c6544f85a83e0a949544e2d8d6e15fc36d475f8afa16240d645e18db20c12218c2cd07620eb4356814510da199a133d4371f0a38b2003c2e5002e001c3b287130ebe222c13385e108624bcaa1dc5a111e950e62c68532a86f06f471649bb89ae26ea86dd0db0d0550d619682da9f0f409c84a829f20a93a669da86e2934b1b344d24e2f9c5e06ec0db8e389c5f38bc0de8f869c6f381c75781b91d3138b671b81b71c593e160dd8f84a867098412e8b4ca863014c7ba541f807e507aa17c2a3000950b68ce8296a85700ec0595429a4c20b4aa13c20f07520132a12c4e520c14c2e0f981832615508e2aa81aca8431afc325522da45a0202a0fc2a50101507620784cf08c9506e01d8082a83303ac07f84f69f37136c7cd54178162282a1cdc34b073550569518d0f0721504e10881aaa4e337fc6fc92711bf94c8e01a803326451c6e3de871a959b047c0494a91952229d41418acca82317a4a07c63f0c21503612783290529502e9f4829b028603f40be540980a2058aa03c011002e46caa02c13124fa184aa01c4d90b7950062be85a10ae94ffe198829aa7fb15fc2e245f38be611ac31d53fb8dbe16bc9fcc4e509354fde6cf8650a7eb0184952507b896a41ea9f9c5af26914fc616782c501554fbe11d858707f54fb610281aaa7d707340d653e9a33a0a62474c0a3013e0c0c47451298c5a44a29f3c2011abd4ade08f806f042e4ada9f2c4cf081e118a0ccc12d03e206629f1c2d705a6095c33053e1827e21b29efc3ef0db54f761008174a7b717ac331442d8afe10b23e5c7e50f954f661ec8390a7af043c04253d584c24d9a9e9c5f11ce14f4623a8660a79f197c24e53cd82aa3a3a9e5c34707350db61a5836ca617043498553c388de43b29dcc58d22f14ece28985af0a91369e0c0817f1b4d4e560388e8a9c9f0ee472753098bd201d40399308a5eb39c41668f2c92f301e44bc527b8c6a4d526b8c17f1ae1489606592f4a437160c90d4d6f8cbe35ba0abc3b902ad222e085888a8e33042438c41a58b060692902c6cf0ab547ae18f927a9cff01a48f546f983ea1be25e3c06927290a3630e924d240a0a32002c7690e160204002828a952b02648e44a17867e0cf408149439cfe16145df8a172772250c5ec8bc70a02162454a81510a461fac735885c9cff4ee44a185a70bb12f662be93b2928f3bbc36f4943a44a2edc2c38a17128e250c74291fd0a960ccc2a78bbf0c322f641078e7f0d8e2f1c42385010fca3c4a912cbab278647f43358685106620d43f288490d82152c3499225177d4f2634086e08a07140c37253c782aa49029e2c12324754f0e2a78bd8a773169c9dc86e2a78346548c09240a77f1b841969199076205140d653bd84724ed29ddc14f24454ee611b8a9507aa2e744a1894704724ed42d48a170462086c36f84e70ba601342bb8bc7230e152c5df51878a020544291918723294ede1ff91cd864e47329dac3dd07b6040a9d9c5a10bb13f1e1db8fc6a7630c24183833d05b5361605f8d84a75f198c38f863ca75b027c05284c8a75702840528578a75305e41c453a789a215649bd53a5a6c236429d1c6af070d4e8630a86110bda11429cfc3bf046e17929cec5010a494e6e2f782690c214e66102879ea72f07b40f4813922793f4601b81a31fa14d9615b82e69cff16747a94d9d9cfe36749b28d669b9337243295391888a143c29953878142028c1d952a5814a4e1a1d7c217075d06960d292a4a71f0adc1cc501981d640629b7c5eb0c224dbc9c6c0610c1d4266356824b21314e2e106813f02f94e26107879ea70f105c01b52f196560a0c637483f86560b6a211c4230935155e3d1883f0aae0e6a8a6c32f052d13a6274846ca0c7160c28d81a5229a418c2bc514d8b064bc42ba849d034a45329c1c1a10ae9405e9b086b09b8b00f40414dad9b8a36b480b9004a7030974153537d84ba48fa9bcc1430d614dde29a9144a6df17ac333926d0c214d861a79360a57b016c95e536d8a721ac29a4c51325e137169a48dc4a6d7138427a536186a200da9afc4df09e94d6e03c88f2a6ab0cc414b534d80d64d6a9a4c2a5053e36d29a2cddb212a4d061519054a66b145c1a886b0a64f1abc1c24dc5a07a405c6e2532386ae106a989c05f02c504f62c4892e827704ec09e53098c7e18ea97ac58f09914bc62c18572884f145421352ed868e0d145cc52e78d9242e209ac2450269) (q (ReplayFast.packedGroup 6 0x431e1c08df301d603f48638d4322620084a6e8294a18f0e046f980fd178e3844700952906f622a21c0c0fd07020d8c0bb8d4300222f1c0c1807f1c2237dca9482050416091c92f90f71c1a49ec30b8e0727ba1354a93438181d603f414a8021048e0e048988d43178e54a47084451a452083c87b438181fa0a5401080eb226200420bbc0eb012503de26b8e10802303f46a1801124be0a6c6fc94e908a237ca008ce0f1a86019c0f780eb01fa185c315862d1c22381c26b80111be6084c10682071c0637d46fb831f013204342d6926b1c0a484c07b8295281a08f46fe82bd05ba0ce41a08dfe81ef03dc0788cb1052653a41c08177218e37e2008ce0f0c5638443168e0709ae350c00880fd052a091c6fc84519a8638041528dff07fa0fc42288df68023381c708861703de0d8c0b9873b0f92119c234807d0022005473f831f06325364701552b81fa53f6a7e8296aa5337e415295219c1e54846ff55278e761f2423354758ff61f125e3d475178e37daa3ac0fd1962060c6f98e0128ea37ec954c37b255151d6a9281831be614fc703810d03de019c1098e03063e08346fa8099241248bc903952719b211a403f9474aa4f18748d84bc7840e2f1c6f9552589ae1364a91ce07296714ec70651b18a7e381a5e3c1831bee03fc07592911c1514a61b1940d1bfa0c6404d80fd052a091c6fc8021053603ac8988d432362383c26b862d1c0d11467078d43021a03fc07580fd19622f1c1b188a9052a0a6c7008df9004200d412982510c2e18b431582a50d62381c7088dff09ae16b47028e0b0a520fdc228910509f52f1e7078d43021a380c07e8cb12a3a37e41528dff2a42384418f8bc71c0e18b414b92851bfa52cc04d8e0d09b235daa90c0eb0c563dec942951f877a0c1a5e3c1ef063e135c5e38d77013600446fe84690c2e4a12a8ece0f1a86043407e8247211a497c70386170c56384426b85ad21a23812a8dd41f1bf15466a06809b1bf9545e1778340aa2b0d8c14a5513aa0a37faa6cd4d91bf95446188831f1bfe384409284e1253d543e19884eb0d0554361ca819ca41b07fc0348369241a48248f4922f00260a3a906c00d001e483296dc09b048a329c96d8df9054647ec6a1500f86160c8c1928dfb1c0609141b4828f0e6e403aa85ce1101da135c26c84d31c16381c7068e0928c2458c2ce913295bf0c0c16f82a515bd54263e887570e4a1ed41b1837b078a45f46f983931bea060c73f9227025253baa83c1f303ea0e0e6f983831c0554160928e0aaa07060ca80c17d1be553fe18682df1f0953f63158e0e8c6718cc35854fb8c9a0b6aa7cc013051553de00e80e7226153d6037811d020553ce2e58e0aa9e30e4ca77c1b5035553b60fa83110fa153ae04d831724114a9e18783151bfe4a9c6fe54e9854238041bd8dfaa18f106c86354e780e632c4a0f80811bf200e41238041006e106c70254e59c020dec6f954e385be37f2a70c3f11c014ade26a92b71c19537e1fe8e00a9bb0dec70054db915237e2a6cd40d29af0ddc700522181364882a6ac53d1be5534e14f82a31bf2350ca68c4611c153e6e2588f9aa56f133c7048e0b014a4adaa67c4b11c0953362b89162a997080c0fd8e0d0ae237d2a64cdf30a8e3832a63d4c31c0153161528df8a9874e2c6fa81f103f637dc1f98e02a983187420584d708d11dee7df93ca873f0e7c1e0877aa8cf0f0405f81ec98071b3460153318a16519a133c267266152ce2a0919ca44f04349134f37877252ca70dc4b70d45385670a82e305be386a70ace1505c23cda4e8c9d1029e054c53f49d1940205544e853838b064e0a601c6cf0da2300a77fceff094e382a963c6b5258d52fe0308456a97b015c0b254bb80be0592964c6b50d6e008496454b993e205544e754b7a50a49f418354b5a04e41541508ddaa967456c10783aca96327840a98abaa95f426413754ad829e52aa7ccc5011f321572a55cee11ae60a8c76a54a9828a06aaa53c11f0ed552964398b0e9cc7055473191469f6b0edc7da54a38b064b2aa50c6d10d9a2592a4fc155228d527628081510a45526e2c5844727594cb61a3932c9bab11ec6ea855c9d7b0b8c1708ebca9330edc9c3518587b23a12886d1850ac538de05280a3221938c690393e49b570f0468b4d4f814602841a6915a9a9b38c471b4d4b9a9a36ac6a582df1a9d36ae17082e31b5539f612d8e7ca92f03cc341549583720892971c0a3014236a26dfc0a301424b8a6d4c3b7076135366a68da905ca36fa31bc5f10c6d524e289857a85530aa41af5491806a00cc1ab41d78b16111c0eb8fca81f30c1c18480f925452dfe1e08b7e891312242cf8572a91f0cf450b8619091244eaa46c5eb00660b341aa8e710116456c27381a90935522e05180a5011535f62268d7ca9130b341dc8157290f0c1ca42c117019d498e2f782691f950eae1d586b0a45b16bc36f422ba45a08aa41cd26310714dd6508815513a54bae24586609ec31aa436b802d0146007404f938725d6002222cc45926e93ca67b08f291709520e35a86b30c95520635a805304e6092413786d70e6a023c182547f834e39e25bfca1716fd4ac695893e4a8fb12d408c84db09ed51ee1668d0ea37746ec2ff5479847e51de187828aa8eb005c1454ccf897a333a764c5dd1d9151ce0ff8d5ea8d700bca35547195a2) (ReplayFast.packedGroup 6 0x104200bd1b1090a384400b802b004a004409a8103020a4a9c6fd813f1bea02641c0861d09ae45846fb81f11aae4d4200bc0171c064a9c2098dfa890b00cc09f8141028604d401580250022040c65892a71bf6383c9878769020a005c701806b1bea02641c086b10dba38340fe92c10ff61214704865b19b112160fe85590b3504d600b8e03254e37ec2098e0b090a04d46fe84cd01de005c70192a71bf604fc6fa83810056137404884df1c0e3844706861d03fa4882242c0171c060de46a1810f021a37fc1fa8df686f32b347054135802e380c09a8e0106f2530a09ac13509b6382a209d4d329c237fa1b2d1311a8504d609f8df501320e0426692a71bf601ac96091dd0e4e1f6409a8129006238241b282db0726336c208c53d1c190d9670484cd01320e0403587270fb219347db83650ab238341b5c4df1c150d962668033003e1214241840d094a114c7024135899a04a401884eb09da139c7038e0d1c12156466d840f29f5005e9538dfb00d604fc6fa809902820e040948031078607ec00b84130dea477409a84cd09d613b427387271c0e383470487d90ab2336c20783950822121209ac0170286050465894e90dea477400b8413027e37d40fd83c3254e37ec0a18141025200cc0188769236604d470488652a42450c6fe85552a1904d60198017082604fc6fa81fb254e37ec0a081430ed21bd43d991dd078604a40188cb1026a54846fe839522fa1ac40ce836b06ca176c902413580d632c432686b10cba04d28d9c017082604fc6fa92a71bf600cc0a081430ed21bd48ee83c3025200c46588e0d2366382466d83951bfa5364a9051b39bea219466cc4a3093a16042ba486580d6193432f8135826a37f23b4ccb10ed238342688e090ef3490c35847699962151c7038865099e382237ac0330282050c00b813f1bea07ec04c8381254e37ec0358413258200ac0128011099a040c3bc8e0d0ed20f0c0188cb11c164ae408f8dff1a860a8c37a8e07099e3824432861721aa37f432f952090cb1a0c422c65b0d611bd665886f48ef332c426a8e070deb32ec8f24413804a00ac008810502060a3e2708e0a802f04fc6fa92a71bf6009401580111c22005c08281031c16137426f84db1c0e38347048559051d104632695211bf90a3e926947510c9005e708813f1bea07ec9538dfb00d602641c08cb30ef2458c39292092372481c29f8e070c3a530466c84691c0a005c209841123660a3c1b5836500aa380437a8d43108a01fc3608e0f0d92299a3bcce11027e37d40fd83c3254e37ec0358099028605041c08129006600c465886b10be254846fe8245072a1de4161864f1c12458c96091dd033a15548a186e6a2c7050409f84d909ae38348b58e068ef302641c081290ef2484c8ee926b033a135c26985551c0e458c704552185b64b6416a52a7a9ba4a9aa7dc485072653eaa8eccb10d6253f63138e0ea54f00c414a4381a54e0c2c0188295254e53f4708831f070153f6953830b006253f2a8dc6310d61544696c8285076953a69878e0ea54f37ec0128e0b063b0c74708801109c24a9aa6cc65d0d614f761f88dfea487139c32d92429e5f0d3c7978f58a7af135c2698e0b1c0e3824052884a86ef37dc0f98363020a039c6ff8331002201dc0c181271c020ddc70195110796383c3d8862b2456497ca8d50f7830607cc094800321ee53bc844528387fa37da93dc2a327ad48eea6f8df6a42b0c9c91d4461853e11846fc51ffa9c2380a8f5c6dd1c0547268dc85d0802300447054bc78a76381a3c1d2151c010c560208e0482ef13548e48e06802300440bb8d4280232f1c70182090426083c6fb8df321ee004410bd15302e100467078bc71c06085c70691eb041e08246fb810d0f06381c8e48df5013200446fd806b03de1c2c9418df9062a4b028e4c4d909a238449ee8e08862b00446fd80fd062a0c3c8ff4783978e380c1078df5013208246fb810d042e38341098df321ee47ac0088dfb03de03f426a8d5b269a47248a98dff062a1c2c6fe92830f0637e25e3ce0f002237ec0f780ff01d60c6c93d8df3041a08541038df51c1a37dc04c810d178e53643ab8228a9b300446fd806b03de48dc3e88e0909b213547088e0727bb107417b4229845216ec27d4bc799662f1c986527b81fe03ac93d818325534a446fb527b802237ec1b481ef02e600446fd8369063607bc39c87b5079547fe6fe8dff0f070bbc3c151eb8412084c6fb81831be5459693082daa18f17c432f8638a15f12c427b47018222043c6fb81e11a851146087941e8023004407e8cb125523802008c17700210e06a6b8e0284a318b414b4011802238446f98d43178e0e042284011aa5603ac010913100220e046f94011848e093c6fe8251002237dc10282091bea0ed47018e01072a0ff4294cdfd1bf237fc18182df15b911466fb82091c0608146fa80fd08a20a54a9583631c22459439c87b523d511466fb82091c0608146fa801104a2093c6fe83b5072a27aa1c0cd43002204340c183811c2254ac123824f1bf237f401f80810e0a1c348f1878d08a2380c380952088a307bc22843819a86060ca928381007e54746fc438183060044294810d03de0e04040800d25010e065e38067002207bc086852923fe477c6fa831f041e380a008c0eb01fa431c0088381215e0a521c0c38129c9))) (q (ReplayFast.packedGroup 6 0x380c6fe81ff06d24aca18ac1491bf60a3c706807b1bea005c6f98381025215c4704809d062a0d9470883331c0607fc9004365862a01ec6fa828f1c1a15c47048555029237ec0028e07002e37cc1c0861d241a494c701864f065637f218ac101051e383400b8df3025203643808e0b1bfe116c193832102ea38446fe87330fa60c520a4c14900f637d40a381452a390c5603d8df5000a381c2aa8571197238220a4c315064637fc38080171be60cbc70181ff065237f404d8148862b01ec6fa81470066007c012802b006232c414a829729fa405a14ec02500560044082836b02050a3e00b80050b2601ec6fa81470a91067690691fe81bf01ec6fa80330062026c04e8dfd01be38220a1c65f286904d630e94d30119037e273865f05b606a4251408d9aae501c234407b80f6037c708802500560044193808d2a0a040a046c0df051e384203dc0df1c220a3c6ff8701002e37cc0fc8381013201a409a87270f6e02346fd807b1c020da470180df1c221b7470680171be607e40198cb10b3615542ac8e0909360fac36d84b31c1504d600b8df3011a37ec03d83691c06037c70880051c0e135436e8e0c80f737fc03d808d1bf6001470380171be600940158011026a380c0a184cd256e040c8b08d43108637da0a1cdff0e020d9209ac07b0e0202346fd80171be6218c00b8df3004a00ac00884cd0206382c08f91611a8635ac6fb407b8e02037c708808d1bf6005c6f981f9000a381c094803302020ccc1968e031bfa0da41ca807b06ca067426785551c1219f425140df811a37ec00b8df303f202640028e070702187426b80df028637fc3808769026a350c1b486f51c05050e06f80051c0e02346fd861d002e37cc190900f1bf9037e0028e07011a37ec30e80171be60a7438080df028637fa14ec0051c0e135c0468dfb0c3a005c6f981f9013201a41c087250e4e46e43e4829d1bfe534c242429d802e37cc0468dfb026a050e700836907e2380a09ac005076a381a06fc0051c0e005c6f98129004a00ac00881050206382c26f84db1c1a1d0c704408d8062023409a870101be37fa09ac189011a04d4018814306c904d60028e07002e00c426b8e11066204d414e408d8062023419794d70529023600b8031062a1c047058dff21fe2b341a88387011a350a18ac6171c06383c313862b062a00147038e11076b135c1b2c0171be602640fc8129070247a218ac0051c0e384426b80171be607e404c8069070204a4019803106c60c546ff8701052a50349358727020237f48ea87c9072a06742aa8663094638242078468800b005c6f983b5002e37cc1b285d11bf638041b48e0327ba005c6f983651c020da47018ded1a8610fc30b838102521c0415183f31bee060c90b80048deb0c941958dff1bfa1c0415192208ba310fc294c62d1c1d117e70191351bf9116e00b8df3004a00ac008845a887f00cc21f846c88b734840928e03253e0da46fd436586ca10fe26e8e0a86cb007c7058365224e350a1b2c3651bfe382c019851708da005c6f981290a763834100817522a610fc0c18df722c24a4221fc7010c2e005c6f98381196250bc6fd86330c6a05147088df509b22a521b2ce0b006611b4012802b00220d94092884b242a4a8ca8543b5840252ca1b2c0171be604a4019836506460c941908dfb1c0637f423686171f1a1cdc2e84365802e37cc1c081290066009401580111962040ca7a81050242350c6fb818303e639fc04c8df5028a051c8a88e0e862b0c8c018951482930e04094803123d2050e1b18298826b0d440a4407b8e961ed422d4017870204a40198cb1027e05040a18df50132005c09a807b1c220c9c199832d066237fc7018dfd1bf61c041ca806b062a381c2a38e0d0ef2382466d84d10fad0c5600b807b1c220cc46fd832d1bfa091400f80ed064e37fc1b28e0f027e37d41998e03072a05041da8135028604a40188cb10a520c540ce874b24ee0af416e87ae862b007c00b80ed00f638441988dfb064e37fc1b2832d1bfa1bd41228381051644c46a1806b0e0204d409f8df50132155421f870724d6133c22f8e091c1649ec8928314887f155400b807b1c220c9c1998141027e0cb41da8df51c0637f41ca801f01da37fc1988dfb06ca14a412283811c1e44c46a18101006600c490987bb057a0b0c16e864d04e2128c2fe860d1c123814207847b08de010421f436585460d9237ac01700f638441988dfb00d604fc6fa83331c060cb46fe8395048a0c9c6ff8701026a040404c8381025200cc3b2922f2426475490482c3033a133c32687b280f704d400b813f1bea02640a18141070232c437a8dff06461fec03d818b1a8638047078865229e381a432cdfb00d6135c935808d821a4a0a03dc7fb0eca005c37a8dff064637ec035813f1bea0c9470183211bfa0e541228141076a04d404c838122c649ac4328e070c3a02340c58d4300f6289a432c0170dea37fc09f8325028219ac8b586e68ff704fc6fa80170dea37fc1928e03064237f41ca83231bf6091409a8101070204a4019921323aa0b0c0ce864d0c9e1ece2aa84a31c111bd637a8dfb1c0205040a1803106f6547414c46f5a9a61c0429e8e0d09b21bd23b4c7010c3a329ca688df88deb04d4035813f1bea02641c09209240e1c948dc853f1c0e1874242d34f011904d609f8df503fa) (q (ReplayFast.packedGroup 6 0x185c06f81351c0e05240bb8e03002e37ec1878701241a37cc2a386e682ef04d470384dd002e01d40a480df1bf61c0400891351bfa41a430b92db0a7e14ec6f982011c19005e0bb8df3099a04d4703807502920de46a180112a4a38441468e0d09a2382c70491f3002e4aa2146c135178d05de8d88135857e0014008828d06c6540409a828d02ee380c0f98df706cb0fcc700416d86c60014008816d2a010a3670583791a86052438080df1bf60c3c151831d05163844374846f1c0a0a34704832989b642ba18ec61d05210afe26784d51c12383470584df06f2350c15f846f29e6533c27a42bf9c16052406f8dfb061e0de46a182a30e0226ec148c28b1c2104d60a480df1bf60c3c38082911c22135c09a42918516382a147c567035905de0ff836481bf382c7078cb101be381c3168daf0842351c4138e0081bf05dc1948dfd01360cbc70183311c220c2c0a4870106f2350c03384d701be0a3c7048f9b082e12c4892864d27b6114ca6580610e4a37e493b82be851f05dc1948dfd0662384432780df02921c0419a8291051e49c2148c3791a860a946fc828f848e434206fc3791a863814237828f02ee0ca46fe8149066a037c3c58adf1bf1037e1bc8d4302ee0ca46fe832f1c06040406f8df71c021b242eb860909e90a3e0bb83311c22135c1948dfd01360cbc701830b0202052438083791a86185c3138291063a38248578e050082102c237828f10590c767088dfd01360cd41bc8d4308ea193c2078669051e2c642378e0521a237e418182df15d10a3e30b84d70e020de46a18067000a004465882a51bf238048688e0508de1194903828f241207fc6f9417780e6004470591f31c120c740bb8e06863b382c039801109ba040c0178e0f0c5a36ba0bbce0b02ee383426f94f309f505de7058149000a00441458e1102ee0c4c20784cf013a1c041bc8d4300ce4824903846906261c0404e83791a86019c39387d91a521c1400280110c2e497c6fc941f033a37dc1b59502833b175c33684f3094a12020bbc177040254020a4c1491c1505d61b49500829337fc0ce84dd029205d20ceccb1063a0674705436586c6531c6f9431d9c0e05d41b28dfb1c160de46a194df1bee0434266810101f603d4033801105164ae426d831d1c22383470481f7013a1c821b2d29b0db20ed42668e0f296e18ac705836508c2116c91d4461a81a469c183445b86f2350c08686d9000a0044149836b0b5a381425d84f30ebe161473c844f0c1a4ec20baccb102e910fe710864a878b540c6fb43b5876a3dec1a083250dc10ed61da8dfb067a382c30b80110516384430e8e0709ba212c017846c876b185c191927d250a547c1a043218642545a1c1c31324110e061da81aa86ef18ac94241778402080c1c140df9c0205dc6ff831701360dac086836306f637cc7058d77024a0c8c00884cd27ae4a7c06f8e1082ef0c5c157809b06d6541c086836300e6019c0028011066a0ddc1528e011c1e37e41bd9509048e37cc2668381087e020c0bb8e0500c20f1221fc4cd00e6001401c80411c0a0f1695291291c12133c70343818e0a0e043d683b587260f120bbc46f02ee548a1c0c00500221c1438587ad0eba45f491394ef1be90dde1b5950706c637fc38080050022535c701838106ee38041bd83731be6539c87b92808703380c6fe80a11bea3c7c1ca88f086ef0dac1b18701000a0e4c1a683c50f6248aca73436b830653921b2c4db0e050c562f58612851f0e040be428b862a047c6a1828f1bfe383c70082f906ca37ec151830f1bee1c04002801119620dac30b86290c46381c364864b06ee1ba42378e050c1a37e411f828b23ae1c14a0f81832a0637cc1c0c37526d90dde0bb8e0d00f653521b5c7831c1d0d96076862b05360dec1bb8df2862b1384707801106ca0a3c6ff830f1c1e0c5470082f91bee1c0427086c909f619242e586170c523834703817703ee023218ac4e100220c546fd82a308c2350a1b2cdfb062b0cc43158cd685f3048c2709290853b105417b428f89c232c4092819d829205d63518e00829313dc2c384fa81c71e7c6fa40dd83ee48da06cc125242901ee6fb8d430306036403d8dff23fe01d470384cf1c12037407180731bf6380407484cd19620da48358df905f21a8c2e384b309f1036606f801101b20c9c95c40df800a00b400e802f014a382470784cf1c0e18a48fa407b80e601ec6fd40d99bee350c6ff8017099a0044081807b1bf60ddc6a180170306037407188a91c1e37e43158f8501ca538a03dcd6b23d5005e19883331bf635ac7014005996200cc0028e0700f637d40a28147002e133426b84d5099e38447068e090ae22114251401780f637d400b8df3070204a4012802b00220a3c70680d90292384406f84ed0206382c8b092cd023e37dc6ff8d43030609fa0a4c0d9051e38340ba8dff002e37cc0a48dfb053a0e040028e070c3a06720bac0051c0e05246fd861d051e383406c829d002e37cc1c080250056534c04681f31bee1ddc70540d9829237ec0028e07002e37cc1c0831501b20d94708861d241a380c192832b1bfe37f4a6990d51c161db43e4924d298238248928e0481b304040a48dfb051e38340028e07002e37cc09480d90e02382c6ff845b064e0c840ba8e111bfa1ce430e91c886cb05246fd80171be60e040948333065a) (ReplayFast.packedGroup 6 0x15ae2b58e151c311ece1ea8ef48f5f017c298916f02c51e0e1a3835e8ef33ad483e476d84c23ad44514387870e0e24197942c8ed33f1479f81831b69171e2e386e28ebf0f542e388f48e97098440547498dc2198c1e182e28e8716bc2898fa88e6f20d4394c81121bd1c6e023843d0e3602d2393c26325191c860ad85311f5d1c060f982248df3060c0f990888deb0d1c91946e982424fba316c62b27fd188e2d485d18cfe1b7a2e3c40107fe473437045ad835606c4108857288ff11fc2a38b228b37017c70984548ad7029c70a8f3505ca3d2a2a3d27908fe10cc58a447f88fe49e2294d4b102aa053c52744b3a4e650f40be448589b6126a241c4d122a911960f4805703cd118603382a3061e477a22fc2b71fb5116e41e86970bfd104e32992ff07310e8e1d192ca88233e8c8ca43c5822a0ed602b80ce8707199c18384e720e90e062d1938286f300d416982d9065a074215fc261057e0d82089c3a902250dae16683b9060d0da61ea90dc86cb39e468783cf027e4a141c64359887217fa18ec44908550b8e157839885870f040f342bf9e1e180a14ad0b320f20e547d3429186060c2436c83b91ade131a146c68f26710a2e142838c85131ca4342424f82a23e42122c0330046057210bc153029e2ad20cec0a509ca471a006c00d1cb6392416f8e5482ef3d7477381811bad05d6108879e82df4d5433141318d66410c768838707fe04c49b6416d8bee351a0a4c15525c2149a09ac69f0bb6111c7e58359085503de33593da81cb0f040d183b305ea078a071c7931ed9037e1668666811b1244333407b866647b200bc13927d500460888382801f0efc201400d801a41cc171901e801b0b941709014800b016c9524003822e0bc48e2400186f2037c000801700f637fc09383130521000600b800322c20002001c07b1bfe0de46a182a3000a37ea000c00106f201ec00b8127001a38246fb800f1c0e02346f98d4301c637ec001870523c6475c834861729f205c2006c08d1be60de426984d10019000e6fb80e31bf602346f983791a86060c03d8017024e37fc0088001001e381c0828081026a000c702912b0c2e085ca1740e38022005c07694db011a37cc1bc8d43030601ec6ff8017020a038ca7f8dfc81c70044000800f1c0e14a4072400580f637fc00083791a860014a62407baa0a005a008c00106c600446fd808d1be6005c1bc8d431c1645840928df7108637fa008c36301c202346f98017020a0de46a180051bf2382c8b081251bee37fc0c191bf283d003e0468df3002e0de426b84d51c164584006ce1100f63832002c247002e03b414b8e0f211a18ac07b8e06800300340008dfb000a535c00b83791a8646a46fc82a52a250016006808d1be60de46a1800f011a37cc00280df0339001600680011bf600140468df3002e04141bc8d4300ce477c001803f1cfe37e41b18174800b005c00280111962026c04e80991bfa38246fa824f075247dc854879f0ad64f7ca334001801a0de46a1808d1be60004007ce0103060fcc6fb4001801a02346f98017020a0de46a1806719660004382870b06ca1d746fb81f3244e1f4404c8ec08003003c00b810506f2350c04080e300020522071c017011a37cc0f980e2829305246ff808d1be60de49a68d4282935384006400f8826003600b9513001a0de46a1800f054a0a8c0b68df9048e37ea007c017020a0de46a18067011a37cc70181ff001e482491791f1029237ec1b4816f00263e320a4c00d06f2350c0a4803f1bf205d6123801701da0a520a4c00d011a37cc70181ff06f2350c0338017020a003c002801123be540c06f8df6826b0de46a180410291003e0068e03011a37cc00b80ed013600040078dfd026a37e4124816d02921c148eb816f115237ea0b7c369051105b600b80ed06f2350c15182951bf5052600b810506f2350c0028011010245841e24135801a02346f98e0306f2350c15281351bf60da44764135aa3200360068e0281bf458400b400d802e544c06f80991bea00341b1808d1be607fc00b83791a86001400891611bee060c0b7925b0e7206d43da838081bf0d8c0468df303fe005c08283791a86019c3e892090eae47c40468df303fe005c08283791a86019c00280111c1645840928df71bfe1d2437c8df529e2489a046c0172a0a46c46ff80df1bf6104418783791a860a8c00b84d5011a07dc071d1611bed023600b8105011a0c7470540df800a0044a6e817c802f382c14581351c0e137403a83791a86052406f8dfb05461c040088175051a44d46fe80e30c2e44ac7028041002e1f54915922f010205b48ba4017826a381c26e80e30c2e11b420481771c123844008807502ea0a3489a8dfd0c9e005c9568480833b07cc6fb40e382ee382470881351c0e1374008807502ea0a3489a8dfd0c9e037c6fd8245002e052418783791a860a8c00290d50eca484c3e982c3072613dc25284830aaa064c071417582ee382404e81351c0e137400b80750292037c6fd830f06f2350c151870100220674910817508bd06760a480df1bf60c3c38081771c1202741bc8d4300ce005c39387d91c2204d470384dd0546185c895846d1c0a1024020853f23be37cc0c1819d1bed05d600b814901be37ec18783791a860a8c38080050022476c1b18174851b380c0ff8203299105de09a8e0720d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b443678e5317bd01c636886cf17be16bc36883d917261b345f386970dbe50fc3358be50d0a20d43948afc80df3fb434240298b0212447d48577223a146c0d540278b5e48b470a867712b1009637186df078619ac1cc869f0ca5006e36091770d09004600d854f0021006e00888eb0b26009c039806f004a006c014807120861b2c03c935b1fd2153443f897f12de37340b1826102a60ff46b088851d7101c603880290022009c012801b00f24d6c4bf82610a9a058c4b78fe902a63afa014c02700524d0c03891b326b501c63648010805300444758593004e21fc3084027802201c4013854d12e5009e013801b002209cc9848079130a006c013801100e209b48b680e92322161c067858526c6338400080fb005215f424d8079071e096c03988f3125a232c4b7896b068a0a0c71984a71d9d01c6983825b002201d4038854f0a9a23ac2c9854909fe01e4448896f125a054c789931d1bd121ae205843c843b052c911401180224d6a032c3bf242100464c3806512f200446aa894d004a006c1c881631b86459c11b88ca80cb4be4008cfe900f22534496854b12f221ac07d80e909f61b144278807109a1bfc03c807500de01942de86850b861364395821d1e8e00441518283240e38246f3494d80f2433c99d894ca36701bc6eb8073204a46c61509050910b01d40398eb7272a18ec44251a987223f1a27ec4fd0b7d464600d8027232209b28cac03f26153d1e039806f1e8e060c6dd4f4780e601c47a35191877a006c01387170db5461e35b85850db5460e6e585fe92e70e3c03c807500e223ac2c985491aaa24b47f48513213e25ca7f5c57f1fd545f62aa849aa2f71ae433688eca2eb0f040658308a2db0f0409e516b8a624c4a8b3c07100de36747f451638cee18f27bbc6af1eee0b441d94f6780be3d9a3afc3b707aa3f243af5161a76a171a851cdf1278643d257bc6b90d762bda64fc6ad0d5e18ec8518c9ea2bf1984333832d285145561958e0ea29f19dc4574861888e162c4304e519ca20d7434d86a11b45450e14c91358bde091c3085129831e34c26bcc0a11af11c768008e730e3a3c22893c0b1000144961de8308a20f4a2c22a4e338692055471950f78d6215b62b684e5084535463308d509f3311ec7cc50eb8a2214ca6a3cd47274935466a883049eef146c28c803691a323447bb4adf95be1a226eac5e30cda37522ccc5992976184a738c0df09ce39c2873c05904e5435621a84a8a1a314c40b050b38b9613ca857c3b9059a0c12844c4e7279d25860518960874f083c1d394a8a10703ac07f84faa0f71adc9225079876e0eb2798c1f704023cc283ac26324313af675e8000a0e71b848e686e2a0c7418c0f1506b83c607b42c19388810300f408681850101418e96181b2a08b05f41038fe2a03f026c1869208a02b049427d500f87aa003a7ffd24905593d8e1308f6326e51bd613086f49fb717744aa4fd188523daa7d9c6490e5d3ebe10f9186828f06c40d78dc7028e00cc07f846d0a913e9e10881ae9f47087c0a7924121ce3d527cdc4151c1a11b273fc1b1028e00cc0a281af1b8e03fc1089299041e39fc2364f97a6c200dc2fc89989f1b1b4490c47038e962caa33cc6790e05296e0c78a5b24813e2e08393109f13085c0aa8a489ef70824a1e4f71a5c24ca27accf59029e51b27acca5302aa27927a7d189100210cc72385c3037a23527a5c14f049e1a848a34f35868e420a78fceb71b4e3cc2787c3471da309848754ec182aa4b5a75acacd099539fe36b86330719396e72a8a9b02a6275272ac155029e287a550cbf7279a2a82724c31b062e40e2719d31d06bd38664ac8e158a7a0b047a94e118a2616bc91693fd1bea0b042a489590cee38fa707c6a90d5e4592706c5b722cd382e35686af24c23544a1a863886fb0df437045ad8b5a15e20a2c145036132e67e49182879707c465c420384060f2a1b2c35106c912ce09b84b29c1313542334431877210c2703c3bf1f2d38160f992269ad700c46b54d85877e3612701c4cf26f5011609280449c0318d4a874dff8b1645b2244c57d091137f62f890449bf7041ca0d4df989b641ea0ccc1b7033137de2c38f4e9beb15fc7b843c583aa0f126f9c09f28d506ce10681b2999f046466745578da2155a13ec24904f937b61f293be9aef0eec7e84d6b803e418a6abc3db1f65350e2f68f889a430d3c7ac4cdb89ba4b7a30fc1150c3d336602e919099730424a4a4cb385c250aa1e5c31f07950a3e1088139039e0a3a658c3ed0db5329e196865f1c652f1e197829a964710e47c54b1989fa466a58ac6b90d8517162c085c495d34624400930d15bf3f542de4a958466101a4a5c58f12950db635e836c944f16f42c988a98dbe19ac342456f8ade4d1c9458331115126ee38482ec936f1b0c3608697136d0a4e80086c91fc50966149825891e3063c7ff48eda2f61b022afc5012652157c432c14b22bd218e2f48fca9097083c0d742898cd60a2203dce8500f647f23b2c4e723f9180631f904286930554293414d84c64d9a035c6011e1e1e0a022c4e109f5001e14f823f00d6011404b8765000e1c4c37692d1069205348a34845870a05f2421c843020616d474c48438b664242416c5b12705209e058910705d91fee33b87028fb317c42fa82da8faf05041ab47b78a62166a396c05f0e59) (ReplayFast.packedGroup 6 0x176c3ca8be506721c2433b82e7055e198a2cac76d15f9093e1ca86b300d601c489085e70b2a14043599121077a10ec31b824f07b20ffc200943d0dd118de280843b071e093a21dc07113ae054c7c8424f8a0201c4127843b141d179e359912100e22f7c54c85010b8305547c845959d822aa221dc18f10ae23c43d08fa1073510963a58b1a872b0e546138c2d288a2c3a1cac3950cea01c442e87eb0a023c4c51d439f81960c1a1cac675186d064e8e9830480d701ac0c98c1f18362c341308e3a832b00442e383dd22c2285c54a419380d606540c98c23234a10920c9c19500d60e541cf8fe108760e5c4b8847b0d6601c4420885710ba389c68e88210dfe1fbc403866b0cde19b415b8ea90dc21b7c43c8b61031e064c1ed8593154e157492384ff09e6309481b8e3b15be170479390648877065403580711e2a30aa0cac06b073e309c6208c3108f614044c0897d00e2215c420885d1f3a445c3d088190fbe1bfc403818f032606542c988c115561b7c61f866b004a18dc32882bb057230e42f3924b0b2a12ac56f843b02161bba1cfcbe717c60e7c5ee4395872a308433ac07126710e560358395184630ac613847b1c4e19ac6118c2b08f61b7c8fe8f7909e6192c87c44258ffa30d21cac06b072a109433a8071108220f440988490872263c1ac8c470d221b0233acc41186211ec280807110ae3e74420883d10ba445c3d088190312063c3ef87e7100e164c555863718724ca42e184ab0296086c05381e28c6f00444c186df0c461b8c01283331c6a0adc117941909ee04646898b66884b2f9c5f1839f97be0e5e2808f1c872b0e5421c8ce90ffa31121cacc311882310c61f847b0ec101ae1ca8425072e113c0358439073d01ae0358189186201c481084238b26513436f43978c6e25e44c3897f087201c46748f07186501ae03584230ff60e540388397184e1d2c587439780d60e5c27f816508720e5c29087e910264e4c37a8b16872f2f8c1cb8bdc8c6f192c25c44e99e064cda25cc637225e1fea211c4230ada4242035c06b072b306c1ca8b0c80d701ac212cc27161e0e56038874a80d701ac1ca8439089e0e7e2a784f328950e5e21c839f17bd0e565f1816598624cb451a406b80d61b540b285f10cee1fec370912f289d0596038898500d6261c320844f00e225fc21c8fb1072a10e4274818f19d205921cacda518650596556858909e643b2035c395225e19d43598fdf093610943588343072e05945ed8c17183630742ee84b916be1b6c1df8aa504c6055403544b9983630742ee8c19182e140435980710db60f04552911102aa25ea1cbc6b30d6219dc31e94490dc105967ef849b004600d4359816518462f747108b61184e1b6c1df8aa701aa09d4058818f1c510596038816512d630c20b2c165087214045b486b30db60f041cb41658a023f7c24d802300661acc3e38b670db60efc55584b902ca035489347c78d6601c436d83c109723e4233ac395225e19d461089730d721f1c60e4675872a44bc33a87c78c9618da33ac071172601c467090c912fd13a621c839f97ca4e4c4ca8814872b0e7c68f83951c4213a460c8c1716be307433a8c1b00e22104409887308fd13a668f8e2100e22e4c68f84e90f8e2d8461480711082204ca5247c7887219d60388f0689d3309c23bc50100e221743f58f1314690e5e0388ce9155a05546d14395873e347c03889851a3e113c0388b9300e219044bf8ce10c9a01c4280843920fe25647d890e908ee1f1c1ca839721ae1b7433490f10bb617dc18c91bb09d2439430d867528391f1e5f48be50d722c8a1cfc39f0f8e1acc37092610cfa45641694ce980e236923e3c39f1dea01c43e3898598422c5460e47c7873e261477a807112fe1f1c670cc2d162a30a23e3c43916d119d63e3867496d301c46d2914b04c62da24c2c7fb130a25e6610897918392e4e618896b184526163fd83bd0c82113c4bf87fb130a261e61689791851261621c8d330db525fe6218c3f12f31ae44b9c0710d850e7e15783c3073e1fec4b98c1922522f6a4b9c973186225e4611497392e625e48948bdc92f310e403888571b4a1e8465e8be492e744a45f1496f887236924b5cc33234a36924acd0ef21d215647d8439f8656113c1cf82d327c6095436e867729b21acc4ac439f87860abc03882cb12d61acc36d839f15324c8465e496b889e456435286610dba19dc4acc6411a6e33a469f8d330ab230c48d28c22927b14041a386b9127925361668f2d01bd24b62268f5b0a65222606a888900ae14ca479c0d51112016418a48eb8d5e486a471c58109220234a1385769197192446e465b8afa168435585730cb60f92448c50d0d6e1b7c371842d1bea196c1d386b0910b098c51a487f8d6220d60088dee8e5319dc9e943e58b421b7a07dc5810db503de1f2867d0dc101e62d3943e80e3004403886cd0d1e1b3c1db83d525c601e407b85a10b5616a461a80fb186e1b84335867d020623b411c88e281ef1b3c07b80fb186e30bc03c859300e20f541db868f0dc219ac47686c1066a213c20188070c43086c2df40fb80221b3c3668c3500f201c41ea92e30d2e4edc3d986e1071e30cc33593ff16222e941418d0d0c4219145b19251086103de2d7807881d30abc07b407991ea01c2039cf5327162562038c07100e501d62bf8e1080e7)) (q (ReplayFast.packedGroup 6 0x37fc4b5494d877225326b5c0331ad537fe2f68e10874b0e948aa450f8a1e37fa0ecc1d90a5e0582390c52b0e413dde1d494589d631b3475843838706198a098c38f02613d6e03391de88c3043c230422b821a08aa6f6c0fd1bd90d5631f856e81cb0d540724547894a151a7a9c11129d93d1e0878f84930f3f244c34d11845e479c91243a38746127407f81671a213d1602f84569e5b10dc21a8a3c9e57300c99c4f278cfe2dfa1f3c0c104f50ebe1f383af0dc516de37085b713053c761ea8c1a9e2b08dc2c4939f027247625cec6d10d9a2e7217dc2fb2141140e28184029e0f087c2e14f0389be3bee27086de9b2b3a147a291fc97a31aec35c8bd0993f1aa464f4b098da21b34584482d8a024c620d2c82d0a2606946ca45a38462168a767c0ed04753b260c48f2a9d8f1b3436944ada05612b26accd5906013b060aa8ee29d7f0d14a4f4eb98d6e16148ac4eb3822a0c12754c3910ebd2f8e1088be28b63142c2bf85730af233a42d894a89d331ad48814e7b82c2000271ace850b4e37dc4c145218d321482714c2b7252e1a747584e2782a63e625adc6d10d9a2d6a70cc3c11fa53846221860e9c134f6c0458def8cf6126a191d2850645057e09d815e9bd3261411c83bd0805375660d8dd50dc1379e8a2854307193756198838c9b4b096c4284da3888e183a6cccaa50b210f362d783cc9b2716248bc45d989de17626bcc60b16d10c8e14b832306010fae1f586da8b47168c2ec4d778d6a17ac99a416fa50a05ba6b0c1790719356673783049aab25cc4cc4d1f8d5a347a6a3d23100aa185268fd0990c2120c61f488309a3b15f436d4271806a008c13840d1803e0342607c6d1181d344e9d1942c9a2310b427283a2905b144c4164d0d845a10021d1c50d0afe0e8a677d3490582524a145c34d079e02ac73c8d0f1b8e0a2a674c6b70a1a1ac2288c6b70a222a62670c05706110f7e1ef83e1020533667ae81831bad332e18090e7060932ae4af84ed10f1167e2cf8573091222cc24984971cad31162768aa48d031a0433f8102981f1b346074c4387724bd228ac515162130fe19a8c3e9883096c77d4c3f878630e261dc3c10196163c0f44c39846e003a61ad26105b108561a68215042254441c64c319b8e0e32617c41f22a1309e1ea83b712be309c43c4c2b8bbe1e943d388090e12208430188d7094e195a613d4591a1d307635b93b89837436c3704c19901a20648a044258b164562035c06b0a9a109260bc5af1c312f9e33b86e697cb067c4c24ba18b6e040a58bc3f516c52c4e6658de2961b398486284a7217128ce1ec8009130524ae2d586830dc920c62d586e28fd316dc2e847c7801e4f6420346878f3e47622f2c3db12e111de9918452873f12443fd422f87820e7a0e3cb17045e040c08c85e480d7109403583d525c62c8c1c781c7184e2c3c5d18261068a4d9c87e8c290f6630aa0e3c1c70b2a01c423b859b8d423e422cac1551d6511de0389146838f2f94035836907aa4b8ca1e81c70f664f2455280aa838f01ac1ea92e3084a2c8c5f2859b0dc614d437086b3076e071c7d583430ec211dc3e3943d06d202ac07b81031c0e0cd4335838f00e216543438c19183a2e8441885011d911f1e5898a3302a624aa23bc4771861071e212806b07aa4b8c59186450dc20e3c9ff8be50b361d84a1e86e30b260da41db8aa5130a03b49f880f70806024c6d481c717ce1fa40a994ab0f8e2c325f3cc1b186230fc62085011ba910960388675084a310a2cdc3d5076e40bc3549079235623d437089610466381c09280c11e2e166c13d4be5a35a01aa5f1c219035a0d547d54bdf9ab24ca23f4c7e9145900460088f7697bb00448754961802225825c9c0111af12dfe00891608ebf00443af4b698022351a5b3c0111f2d2d960088cd896c700448394b2380224eda03dc01100f5210e00888428b8f00442e3472180221c820cec01103392c5e0088e3485ff004417f4b11802245c2556c01123e500160088004955700449fa40d980220362554c011291d2a960088b7e9533004480b4a9580223df250bc0111b25275e0089414932b0044a2f498f80223a624c3c0111fcd26160088a16930700449da498180224ef24bfc011278925f600891cc92f700446bb497980224a921e9c01107a51866008861892e700449b0497180224aba1a9c01106a525ae0088ec6874300441d0494f8022253a4acc0111a2108be008822e91e30044677477780221dda05cc0110171221600892b8820700440814037802200da288c0110a2121ce411881a8f8f16543e347e994720e5c51847c798760e5c6174783887228b22bbc5a1280232ac2bb406b80d61ba62d786e88ec30efc2c1892e8dd31b7c3358071261919be02685768c6f16bc4af45e78022188c74c459588723ff421dc8011066289a208c3c327950e562a09428849f0b6ca1a832b0dc105962f893ae80d701ac1ca816517ba309c5178c2300e2093c83a8b60849f1acc03883bd2242440c5538c25029e087c2084165849e16540b2843b16c628c41a3815304c60d7c3ca88130e1241f46198b111b32228c7f88c350bb60abca2a443b80d60e54127859502ca14042a7894b0bce10ec7d7949d02a22d943f6834704c639ea2f3c9ff13ae22140aa932b0f0516565f18b5314363bdc5f3815304c616541b0877915fa) (q (ReplayFast.packedGroup 6 0x2a2c53686c724261cac42383bd066a1f740b540af99ae483435d86c1108e21240578a85107a4ba43668ff528762fea542c6bb0d82211c3c893cd1092335c5428f4314f12a1635d86c1108e1e449e680af10920d1466b86b51f1e3e1454283bd1a3a510456340af8d761b044278807109a1bfc4238cd7241a3e6497486c30d9a2fec63883d51fca1a141db83350cd6100c372821b015d3e6666b86bb0d82211c3c893cd109e201c42686ff10923d0c5138ace99af1afc3978649241a3fb466b86b51f321ad42c8915899af3fb4906872f0d7e19248bc859119ad3fb635f872f0c920c54906916f200e1ad48f591f506ae3fb28f5d20d23d5484e36388472442484c82f8b4ea443417c57c5219823a0c220b5c3090602029c39a940d095e05ac6e649bb93761e5290bc6bb11c1485636088470f223e3c34d86c2a427097442852119fd62cd2906c54b0d7e0e442798d2326710e8e12283a2a40b0f54201915728b6256266bc6b5135e335a8f5c31522de401c2f586b5235a47ac66b5203a3ce3eda54ec6d1153948061dc82cd070547fe2d58102907320e47c551f5a912016c1b551f3a00e45bc8f5c35720dd45e62d7943ea2c717ac8f59162a1d71cbc35f86488a4314848c44cd7862a17ac803916f19ae19f48bc82d321d547b6254868523b711d48ed51eb8c5244bc7db51db8cd63eda16dd171076a03b416d506198624b627a8d2851ea13eae4fd89e713f2117c4f54eb59f760fc41d64cd7a7b63edc169810120c132ee9878cbb21cd150e84383e323b6150c7d5400d81e2028c07380f301ea335c898809f0019150e9938543071923a602a8eb4801b00346e688e887d303f41f48c1aa3d319dc9ed51e7a916472275ac6d90e6a3ad28efd2fd0719477652e847b148d476e0f183a90dc1473683491e50cc9472e27084df0dc92bae53d8b2701622baa60ccc1925c93cde79b81ac851f4b6414786e29a5f451469751c98cfa19ec08151c796022c1c2748afe873b1f9421d434b86960e72362c6c5181106969f985af034947165d0898ea37f499c6e78eb08d8b1b1460542fb80b20bea8ddd261049d46e61ed93c8a3630fc460d487388f621ca7ccc6770ff646c48ac4ecda0ce1a125dbcbd3177e13a45db4873918221cc87146c58d8a3b3487140cd9f3203328d9c299222244d27e1d29d29e93cf67e18f3d030636ca5aac6cf0da22d521acc6c10d86211c36786970da230044078bf306b22fb28d8c5650dbd43de1ee81aa925703f407f83dd125501be03785c29aaf355c8e04fed8be250fc87b87fa8d1716f47f6868aa34b1b3c3688a20a277186489d4e3f8cce198433e91c0882f382420b808a9bdf37bc33341a59c7e06928cbc17d1b19464636886cd1829106e98b841b0bf545e601180210cfa19ec169849b0ccd150e28b854324721b8a8bbc1af041e08443714495892a457633d8660a0f3522402b836a9d773af475d4eaf893650948ae4379906a0de401b4be789e6348a1d3d3fd0b5e0e9c5f348e38afe305a32dc5a10cb6238c3714011834e00443584dd199da2dba6c8cc47184211ec61b4b13887237441ac43818702040a468ceaf162606044684d4ba0d24c6c330456b8ad606046a54d8d9b2236346b94783945e1e0c51a4519834e160c28c84990af1391e63d907917f9147e4208e47252e204c28f51738bee0de61bc9140a2e3521c1804a6b8cce43a433045ad924e0adc4b444938a1e15fc8b385ad092629aa8b3c0330afe12642d651618c56198a8aec67b0dc9455633d8edaa2a31b3c3688c0498031b3c3688c00a283123c333509189ca1b7a4b6c0a5013e2c344b64f1f947e01fc58f4eff98da10cc62b4c4b886a10dc6254ef3a53a4052756c64121993a5e22790e69d1711ac64f42ff85fe18f270ece1d00661282717c0b105d936568488b469b233c7c0c281831d1535768fe84e11b29278614189e09a9b35346ae846f1c5e000475681b91d2d14566c88515006d3abe77f8ef29d5b3ab42378eaea25317c44cc511da472152288bc03308a9369e26e84fa9b1b369c6c645039306140a88ac4f321994446a06862d27b543fe850806aa1e3018422950ef8b161322875c31512f2022a874c32d05a5439e851806aa1cb43fc88a8402a1af017c0af45d58baa480a867c44f2141432607680fd0475430601e803b0001066e092819aa14343049c28dd6a133111c2795091964e11ec59b47cb80fe1f2a2bbc57d0aed41fe31f86caa0f30adc5be5075a2ae47e2839c3270d05419681291b11bad1d068ab8dc082a3087c03f81510b861d040c34d559082204c21b85ff0d3a4a5a48cc9191faa465a39bc7370d091f2e219815108e61f2c2934bdd8b063f4a251ca951aa903360eb949b088e162c9c88e2500b22f7493180cd01de04642519172a05700cc0d550219f3a116a80bc25b05d53ff612e8af2972b2e5c5cd84e91729116e4238849101e116a7f4c69d0a493f9e35a928e9fc31a142e185bd0d1a500c18981f723953ec639a8db49f5f096c71543a5a86a0e943704f9d88523faa7ccc4471fd53e5e1308ea0948301fc5204f918bd2266278cc0930e6a34e478c4f858d9a21627bec15b02b22a527bcc47507992e862dc8ba09c2311bc6ed4e0d817e040a2d1ce0d22b90f862be85a2842b0f8410a4a3387aa28ca705c6a91c1532ce0838cb292d7) (ReplayFast.packedGroup 6 0x21e41df800f1c0e08b44b09087018a46e433b8544818b00440d183bf00360f64703895f10f2003c1168961210e32ac35f8643001a47240818331018a0c0c39a8dcd15b503161ec8c391509003600e800c8037068c00d80c5072e0d6419f88ed0cee19fc07c48ed802203144988359872e006c0d183bf0d7e3c441ac867f072206521acc01103460efc00d86bf1e2203141cb83d507ba190c9ff83591b0a472460188ed10ef1afc1c8435987b60d6434184e727e50e5e0d1801b018a0e5c49a8d8507ba1b7c43b8edb01f30f541ee83bf1306027c07c487790ee50dc4c24935802203141cb893187e21afc3218c3491db3e1c5764397818a068c00d83bf1e22361476d898286b3160c6c293051085031600d801103461afc6258335067e0cf406286e10cd60d64371945311da1aec5db8ba1127224d44a08397126116d65d086e286b30efc2c190db0dc619fc2da8aa11549031600d86bf0346312c19f80c50dc221bca1e91c88037068c1ac801b14ee0f547954a77877e1afc62592bb106b0e442e343598346069400dc01103460d6433586bf0cee19f441a801b07222b7200dcaf7003520d635f867d077e312c1a082331ebd0d6600881a3245a2b8460e86e107aa29dc5418c1d18060d6435d883517292b8691680110d7e1b841ed86df07222b8400886bf0c862b746938aed95ee1b0a570c5f10ff6518ca2393f895bb2f1c3218add233e3e1a56ec64319012a8673a933e94ef51144138aed21e62c92274ccab12be0ef4a3d8d4f1a1e08541628985240a0c220d1c28903460ef400884e914ee2a8456dd3390d9e1b445818e2d238d2a861ea83771542463c57c4aa18d761b044238aa10d763bf442c845b02961b3c366842924212a8682f8b2494ef004453b8af51b86216459686d10d9a2c1c5f28b4089d3068ca22801109d22a84569cc0f26712a8600883bd09d22a847168c0106d61b0c369834717a21eac33b85f10e912a8614686c10d86211c368879115422e6a274c3d506ee0f5427486cd231220cc76644e995a62f4c35d83452776298a218c3d520cd0dde21886e28347068c1bb88790cd613a4a228f6f0d0a2b7437f88fa89d300440d1837709d2257c2c988790d7e0edc6878e79055e3ddc56d82631e52065c1308b1913cd2b6e35b81610cd6306467f8cc30c8619dc92744e9a30a0dde0d194451ede2b6c57086bb1dfa13a43608377029640845714aed95ba3e0c56d4827868a0d1c57643779ede1b0c3678ae483470044413887906ee068a549c6d12619068e33581a30d1e4c320d1c0110d7e068c3218677181e1b0a0d1cf8103450dde4af887907b20edc687834d1cf23ddc35b816113be334c29e83770719209e008882695072c1c7c18af4904f2a0c34786bb176a2bd45498b4d28660ce44134a83950629dc57a8345277627da541c6c3242a1a6c54193bb140d20d642c94331f190dae42c8b9a834700445838b5904ba3404361415788723b7a062c15706d6361404f80c5129a0f4c73886ad106a068c7dc438191ee16242cf838097cb0b34a4491f520f2007c0118feb17ca1ab479b8fb897cb037c738849a964b2c942748b2e929b0b344a68da91886139c5f24cd7886a01aa640cbc72969312e1df839107fd30d6693933884a7094c3314c2798963bfa5fdccff1a160a846574beb8666100a5eed49120112efe1df930092db42844b64b9d89ce18f25b6c179070d2cd634284a90cd64f4216dc05705b52c26a4583151aee128a290c7e50a412bfe36886cd17f52b1e6a585488d571aac7be9438950b18dc0558f2a8947113422284a293af32ac73c819f13ae1d7a488d185015503460688686915308dc2c483bf1221166609d85988a8b040ca50933887470e8c7f5446b8a7a0e2a12cc34f04b10a1628a80370d5e11ac2a4427784ee0a1416c910f186a09547978545071900460088289851221e2432c3cf107d1a1e11b85891e2a1a1a28cc6bf0aa50e0e36c816a86a70f6443c8cab106237a48e4416b87b2171a057cc271cf10046057801128a605ac5df80af06a6152c008c16b015e00441df8bdd1cd64ce21a9c0ab173a4ce2008c0110e5e1afc8888864802302bc54285830bd60c54a4586b50776069c28c8f6706a600420b5c38302d622a435d86c1108e462436786cd166922a65b680af02d622a405583830d762c24361416b862a0e0c35d84290d822b1c7c0816a958f1b0442686ff07aa3b320b5c16b15fd22a635d86c1109a1bfc2d388a887070e0c0578bbf17d6163435a9159242e02ac5634beb8a960e0a5dfc6bf0e5e444432491630d7e1cbc8bc864890cb458c3244383815e0e0c5df86bb0d6a1b04426884f0dfe201c6c986c3144e320224ac7e923890e0e35d86c1108e1e8c5df80af10ca0f042f5831507060b1c157842924a2522c6c28beb267a38f465e814b03120f0c24a4beb908e1f940b58bed19da2faa24accd7045a47240818661092a3aba66bc3c103c60bc42014bbf90ca2db60578b5b8d6a4952542c5eb062a1ad48f948e187823f9a432c6bb11c221945428ac796b62162432ca85015e02ac35f8864950b02bc18a8429150a2a2e1df8bdc950b1aec3609217108e1f940b58dd116d929b635a8d9290cb08dc8d4472ba0162194994416b909a1bfc42387dd23d902be66b80af241a05ac8c78bbe82d7370c0578cd70d7e)))) (q (q (ReplayFast.packedGroup 6 0x34b46858d8706360f1c3d8922f1ad20a7c5fd8fc31a310f1e1e78d2d07260d8c1e3454384de33fc0e7cf571dad072e36a947b039651fc05741cb8de6343ca3d82d1288639e40e783b70396074c36a834d17a6150a379c3b7079e39e4a3d8d870daa0d34a4c81ad0de6007c019893506c9361e9448d869daf2d0c12e8b8c9b2b006c6ca4e8b805e3a2c28a4ecf877e3b3635a91189d7b16249cb4eb38bd62da2757c6d31e021b0a6eccdd9248102362f59251059a0c54900808d23e93a0e1b488f50d6639bc73ac53b06a939be1ea83b71c9e1b8447a8e6920e603b41968403060a39ae981912c9cd3393c60d4e338f221f94719416b871e05aa72cc14f043e4f02727d25106ed38ee19c828327023db2719c35d0d423c4a6e4c2b71b924902712c3391c0d20261308ff10f0245fc4048f8f0d3e228a703c25d26ca1d149be46af8d5e42841ba85489bd309ac13480369ba34304041412f8d5a04ba3ebc24b0fad327e08a8e6e86630cc4a16951b0c560dcc64f4dab80da02742679208853f0c3c14f8d688223044411fc2e50675001e11f8007053e51da6c5c1ed03d204e4a044d89812645a4075801f02f936067768b769a23018402d93b085af02ac16b490f87aa243c1bb47fd8ffa38ec420842904b62084688425f84be2bea693ca0b056e28aa689c3bd202a0c223ffd0e30ffe3a3a686c10b203d33a612d8f8c99af04ec89e49e1858e0c1a4e9c9e113a5329600f911699031cd490c8092989703b472c4c45978e4ffc3704c3583ae004242fc85f252530aea378a0a983313b496244d5a09a135482945ad8b5a273212cc2c904b1303e78286de97cb0c549d84bd3a50a45341d64bb7877a0fd45c0496ba73600dc135896a96db25cc5b68036976b09ac2268e1e8e3b1c747bf4b958bde09a43094b819d6635625acc5811c412d561a88d8a81a7282c52381611eb2034c89389e487d305ac1f446418a261ad42f5864082d70efc0b54b4f888e387a5a0c061006d1a3e98686850d2e1a3c84b471f8bd64dfa123d2b51e8105be123816e8a8b14342bf85eb19d215144968972889717c438f91608887110c2258972964b191c89894b4960f46040e24b0398f2055456b44118312104257cc15516612bde5be8155150d0d9e1b3830892df1b444b741278186049a57ac3bd02d52bb63598d1307152b8e0008ebd05ca3b5a570c9f11c66273a56ec9ef087227c256dc26315b5089e29c822695b709844f34aa9950e053c5054405831e4f2a1f4c87907b232ac1f48c1b20e63b3c2024aa186a24ea254ece6920f92a161a683cf076e04c2541c2450a1d219680484a084930c14184824910c90f5e1df83d71a1928a636886cd145129e61a68e4e87c70d34a3d83b923320f8c60d46418922457a28fc51f0d2e1a6478d860289df1a5c34c807123063c32247d26122e112265d0895e88ab190485141a3856e068ca324441803a00bc22a93ac872f162c1cb8441091e0bd426444878b0e4eac2448102884b032c1e0858f2102121c0f443bb8b1e0eec74184ee84f7307413d822d04660efc88d842516fd09ee7e38009077e100488d827a946b13746e0419d833a3f72195c0fb183a0caa263c58f260a0efc8ac86a9136e446c89180cb2102476409c8a35098e100a51ad38926fe1b747d449b7877e0f548d5919911ea311437048858722101a2e8c5b30ba1121e09c931286570cac28c427b87aa0f7413d80c1084a28ca13dc58f077e121c13d44c78dc61b841088327110a1e7c2b884c6929b23b45b2490f929a42ba278ce1326263892277c4912435121e8ec81392626243c3cf432b81f626dc2c7823709de032c8ec8a790b9608441958487146a1a1a277c0fb09e2169c27744f191ee29e42d485ab150603042788f17273e3c549894a839466472437044ef91ee08dc1df88b31bee179c277850294f323dc4598df709de263a195c2370b1e032c8ec821111ee2aa42b8888f18720cac89d48ed806a36221e9d23507a522a68e48c4286cf0d9c9cb40d1915203443cf445b84de006a212d1c925d503ee8c789b711da03ec146c6b7084903ee47680fb288a2cbc6e18a7881f729dc14689b70d82211c07d91890d9e1b445418dc317e503ee07d842908b52a0e3678a9c946b161c65291590d521a9451a4a7787aa0dda07dc3bd0b02124407d890f260a1a940618667058e210a476ca83150a3dbc53b814b267223b47ce8b80950b3dbc4db86b70b1626bc3a18b5526712a0e7b785fd288a36dc0cb8dc315c529de7b78d81169d28d61668e4f1ce242dc1e949d7806606b24dbc01b04b636da49ccc0126710b6e16d93b08a4b10e429249358be22a62498c555225d23b64db86910d1e4bca3c1ca43149a10cc51a47219e5a1e0a2fac5fd19ad15162869166874b09541d242598bea09621cbc5f7228106561de819486b30564390424d81ce37a20d1c263185503e60da8f88818b40ac72b401b803603140d180f9049a0cfc43c83270d7e275c1df895f0cee2e84016809f2761093643c8677122218dc79540f9803621e406283271956068c1df80f906b22654116895904990d6619f8879064e257c6d58ba081f3006c06288790d7e0c9c1ec81a3077e0d0495d9289022e171c07c83590d0e30742a9412f825e0e321acc3d9077e0d347a891de81f318dc00d40c580360f640d18cab12be) (q (ReplayFast.packedGroup 6 0x414092903d0232392c08f8db503e2095c765870b0eba1c1403380eb01ba0c4418690492072088c0da81b91f2a04e48f742578e161d742b84129a09a1c2c3ae870523c607c40889057023e36d403381231f8a04647258125207a041412b84cf09aa413c29e8f3f25ee48a47ca812924d221b212bc7050f7e48ac686903908c633f49f284092096413c258908883e3047c6da80670232392c01d809702463f14092903d01d6039c6818769030a1dcc76581370a7e14f429c904d09aa414c0fb833703e21c1491587bf1ea6343467e8463209240e48258409044e095c02f8036866f047c6da81231f8a1da40c28ecb0a7e04dc17fd16b10d107c6033811f024a041407380851b5a2d94204833723a1044608f8db50232392c01d8123020a0bfc08890530a8221a40f88083047f14f43b441f18a82413426b811120a6049481e8313023e36d403381191c96025c0918fc5020a1c1411f87d103e23e522a0c111059f14ec829411185fe049481e83130cd6047c6da80670232392c04b81231f8a041426c81f719ca1f44903922b0eae0b3c434854102223b2c2b8c1bd044504460918fc503ee04647258097023e36d426c8105024a40f418982ff2096019c672922b0cd6481c16788690a8204440738d0300ba14fc79f853704fe45140948037083a413c37b82dd2345150608f81230a7e1da2167cdb51bf61da429f82cf209908fe38387130e0a0bfc8258125207a0c4c08f8db500ce0464725803b012e048c7e28105047e3d4c3e8904903e63cfc09f8541094e413c2b893e1036606d46598625875240e22a0c0b7016a0b840da91f7207108fe0828125023e046472581231f8a08fc383871301ce340c26b84d3209a413c20e9003299a129465690691d9615046fe86250e1b04ec5b2423f8e1a1e3481e83131b5a08fc802427180c200ec9a0860d0e5a09c416e80b70e32129476585310665044604b8db500ce1f443c3903d1b5a044480242ff82463f1417f893583ee07cc82988f98a7a3cfa17fc8f9209a135c092903d062619ac08f8db500ce0464725803b012e048c7e2810501d63394935922b0e260bfc7ad80810ed21dcc765817922d50bfe08f8db50232392c0918fc5024a40f407393411b5a1834030872d00660bfc322472d88a61cb42528cad1d9523e6092903d0626047c6da81191c9600ec04b81231f8a04140738d03082a14ec29f853720a63cfc3b484d903ee3d6c13f8dad025245145a047739f8a36d43b481850ee63b2a479d135208d22a666986da9143131c8ac9305046608b435291c926fd21860f582af1c2d1ec6a228b048adf1d0c21785af181d0eee1dd80aa88e3401c5ca435f9d321ad436d9259029621846ff88a112d60b14135939b06be17a430784c1096e11c43d88553266a15ba3d8c4eb142e145470585e1130a12fe1ee943c88e3228499a8639142e469c6a8435f8296218492c924f0d6a1b6c2ca8dff1a8e4e6c294866d06be183c23884bf2146479487d45958b2a28bc0a78aa688e31ab46ef847086bf49640a588610d6a1b6c6ff82c504d64e6c30584c106be11c6294924f049e178419a833d18360fc4365917b1eb10d7e4508a16858b4e6c35a872f251618541de86db09820c1c9d882c51e390a5e538814f13e1067e4b98384800300043c9819f15ae0a5c1af8bd68003067c3d884711826000436683771935067e3d88471182600041de819f058a0cf41d888a903920c12454c001033e0cf4238900f1825067e3d88471182600044e488a9033e36a41668c1a91532a9407788a918351ec623883d5182511c63d88ad7052e2f5c36884708f6300043d8829717ae30745ad8c791912427c53347b1992e23e48bf829717ae3e5c5a2465b829e3a4c10f8b068003196c56b8b8f052e2f5c0008c5f01622d1419c8f6d04ba26ea238c83d22fe0d7e7498a66800300042c58b8f0d6e0a5c5eb89af0f62304a000c00119361b3432d8297160611c2000c35f192e1ad432d8b0315ae2e3c2f5893518be23cc0588599000124d649a829708e341045eb435f8cb62c0c14b8bd7068a4784238835f18be1e647638c9b0da624d63678743191111c62528c79160611c440cc35f1cca1e5c301877d8fd63fa232dcb8f052e2f5c32d8c970d6a1df48bf9441177e322232dcc1d171e196c14b8bd723c211c49078ea28f631b4441e917f0efb3db45a2465b971e196c14b8bd71d9e325c8f08ea31f1a1e6460986d307761b3c644465b971e326c14b8bd70d9a20f48bf8ecf1d46325a14bc29718261b4496b865b19260a5c60986d112be1bce2c986fc8cb751a42a58c7885cf09747f842979a1e0b9c16482c5069a0f3c32d82970709196e1b2834d1cf20f3c1db8f51071a083432d86370359196e173834d139226da173c1cb1936343c15783cf171e2d1419c825d05ce1e043be917f10323e3c34f90670ca515ae25884f30aa2113a243c10d24ad0cce306844e841f2a5c0aa8bc08243196c2d085870d4e1b5c2ba83e50dc6083c19984870c32030c6a48bd902420c12233c10904450f1e20684a709063f5c05a431b8ad62b8c75d42d1839602aa167ccfd08ce42f430e904a853f08cc08141cb876e072c7e983b72886072ca3d8a850c8609bc14f8cff0db50a7e0e5947b04de2a14a218643135e0edc68782d1069a510c5e982cf293251ec73c83cf06c6) (ReplayFast.packedGroup 6 0xec08380472096004c0da85bb00160f2c3ac8713016a12943d740c7824a004a023c047020e04240638db4808f004c05b812d1e7e1dac0238429036a16ec00580b71b6a41442eb8fc50e021d6c3ac922b0e2637ec05a8869094a470a096c013036a16ec00580b70a7a414c40e8db520a2175c7e281f7044a1d6c91581431bf503f66fd81071c89010627681028027414409b80131f8a04b482580b70ed636d40208da7209a03f438287bf19fa1d8c26a40fd801603f209bc0b70ed604da009c13b0026058209dd051016e529c6da810d02e23e5409d819f0e0a1ee489984f309f637e482984dd209e413425293a6833f04b482594a71b6a01040058137010504ee096904b294e36d402081b5001604ea0b8c12d2096529c6da8041036a002c0e6813b9c9604ec05a8715245604dc6fd413b816e1294253901918962ab48274137825a02dc4348da720a104b60968013194a340c09d860720a904b69898013a0a2004c279411f85ca20e2009c4a50a3a002ca5385311b6a412c0208013146a4134434886b0f7a1c3c07ecdfb0106392c08787892079004e82594a71b6a02dc0098fc4802b103c26793691bf5004e0098da710d1004e08680410016020c382870723c61eec435843d209a005429f81711e7d002e0098fc5016e41442eb800b210608ea005c0131f8a41442eb800b1c9602146da803b020e02dc0da84fb09e6040426684dd09b61384252858f209a413c05a840f0e221ee424090550c9a11f416b9259087d031e90f8fc4801741440098fc5023e04dc063800b227e36d2005d051026e12d482784a500263f1408f81c91f2a0754765812d03ba06d468181811e7e03f429e93df07f6414c824903d09a21564188810f001504de09b84f320a104de0098fc5024b175c828411fa0a2004c7e280b7023e175c11d411f8e6a36d40339051199e412c0098fc503de08141058209040e3e5482990491e7e02640c08ecb0f120f1481e84a5096a043c188904f081a13449558482820b152c0b040fd83fa14f482940b3a5de2532049c13722d5021605b8092802741440098acd1b69005e39a8e4a8027086c03b87690a7e041403b821b047e414c0c28ecb0ed204dc086904d002e3e54042801302c21474298842d209621a4020840b02ba091402b8e4b03720f1c38d904f094a12148284013842606d407e80f120a607dc09b810d22d601dc434904b20923e5426a904d026e019c68185390166392c02b801310fe4984a904085802e01dc10d823f09aa413408281851d961da409b810d016e340c29c936d023e392c04f805716222a54855916b0a9a412c434804119fa1f243878085129a2c9208fcf9509aa413482981f7021a06e401d81370132019c05b916b0286412c67e83c7240e047c827401780ee086c11f84d5020a414c0fb81851d961da409b810d00ce02dc050820d2716211400b8e4b012e04940da821f1b8e47dc2aa90390e460c6482b809120a1005e0508f93039a005c1ef842f07690496826813700760494827916b0286412c9f284a710a5049604b820d026e019c05b916b0286412c67e9207023f482418581f0820b01dc10d823f20a607dc0c28ecb0ed204dc0868067016e047c7258097024a0dfc1a6916b2096050c29f904d09aa067c0828f9503660b04106934903e32ab48284105a0a607dc08681b90209067e1859209240e33f20a1c13722d601dc29f8868824b047c7258077043608fc82981f7030a3b2c3b48137021a1dcc97d938b0a7e03f47ca904d09aa06e417f8105820a02ce824803b012e019c05b8cfd0f82481c389920901660c4416e83412079047e3568077043608fc82981f7030a3b2c3b48137021a019c05b8d0300ae047c109820d1f2a14fc09280cf0eea057c7e5853110d201aa092c4d5209a026482480fd00ae027c0da801304aa00dc204812508c6481c9048311207a0bc447a82d2824b414443484bd2831004e82680992072392417e94eb0e4a0054009920724ee0af423182dd20a24af4434411f80ae027c356823f0ed204dc3b9837f069a0d3c0cf853f20923e4c0ae81630812413426a8f950a620d6404c886908c6481ca75920920720c7c0a19056822314dc6174105a2d6412a06ec1bd203635c205bd051020a340c09281190246047c81e8e4b1f8a36d404b803b00ce07c405b845101063e2c802893526820374826886904e2183413e87130c9640e42b5830d209e133c93540dd8222415c092903d023e36d408c8e4b03e202dc7c5934102463f1449a8451200a03bc0768d030a760a7431482f720a6412c29f90690d06192420484211e7e413c326854d094e134466b84811d9633ec3ea40b783e2044482b811f02463f1408c8e4b024a40f408280ef01da039c68187050e0e48ac3dc871301ba24d412b8ecb05c2414c05b83372096415431482f720d21a0c204904f0c9a129c2688480866f14c48958415053a017c31791070a6e1c3205bcdb500ce00ec04b886909aa14c402f8f531a1a41548249039016e401444592d1094a06d40dc916f23ee3e5205bc3330c1a129422e82dd016d0b866da803b0b9614ec434805f20aa13cc252888b016e401416e82e10c1a117481c41298dba412206ec1231f8a24d40948337209e03741674337824a048c7e2811f0222415c0f889350252107417b934513d903760918fc5126a))) (q (ReplayFast.packedGroup 6 0x11d49ed82af0bd61ad40488b751336496438f81d11afe2adc6318973031e1ac471e84ff221902de048947b16e9024605b80b9039602445fa40b7977602dc5dd80b90da22fd43d98c6f1c762caa05ccc710d9a02e463980bb10b22eea05dcc710d9a02e463986d30f321b0c348869510f219ac1ad8eb105be20da05ccc7101722a145fa8e25165502e65dd8c710d9a02de0718b2a816b097412380e9221102467c6825d1655021699c8c7280ef2cac130874b0d364d9a036d07d102e1e641ad869b101501a6503825d13ed01262c3801a8087168477783e4807b0d044c18e6680332a6481b40178b6e1b7a00ad06d21f6187487a40138d66182c66b40038026000c7e280b720a213749484013a0a22b348288019036a000c7e28017040e004c76580b71a0636d401e801510d2175c17c935d20ae01240218e4b00d2129425d80b50a7a07ac9ef871120a64e2c82487ad06c6080a034c0031f8a063482840438bae010a024c1071c96010e25e84f2802b004c7658019010a413c82680031f8a002c681801527ca392c3e4870f1b8a043c6f2903c803341440018fc50bae000c7e28017040e02dc11d40178032005c0098ecb1e7e04ac042904f209a103c267806d00063f1404e80690e661f4c3898e0309021554326804920a615647ca8077036a07247258043016a042c05d86ed207a0b7411e82b51f7640e203bc0031f8a08140d6801f227101268268085209e3cfc00b80690e661f4c70185550e721ed438991d500063f1405b820b0092258481c80770dba41240488f95035a3e9c00f8033076e261a048c31703f23eb203bc1b5012201dc7ca4091836a000c7e280131d9602840e4897d1c9640f4021810b016901de0018fc5041602dc4b0903900263b2c0958de1025101268268085209e103c2678f3f002e01dc23480690e661f4c24085e31c061ce43da801900263b2c095806d013a02dc682905708fa19cc30d91fb200a012437682430122156c7ca409180da0214827809d00263b2c095840f00921bb411e80031f8a133c3e984810c9a380c2aa80b7010641240ff83c90726416c9cc4083875220fa034c085209e413479f8017081e133c00c80131d9604ac03680031f8a027400580b71a06357c6ad92f728e607bc8298f95209247ec802804900d212043ea86f1047a090481c894f075242a41fa83ef0b6606bc981830880d302dc05080b9010a340c326806880ef004c765812b010a413c20784cf001602dc68187c10f8a1f4c8a984811ab64bdca39864d20a63e5482480a1017201a623e8113075246ea00cc0131d9636d401e80171e7e04ac042904f209a103c267806d00063f1404e800b20a20be482b80dd20a608046ad80190e661cec11e87d30f921204234864d08fa19cc870810f020e40f472582f11f75011e2e7935e802f41442528003031a3f12001d0510006412c0708085209e004c76580171c96129c65687150e2647c404180472099005e0018017209a024439a8868802f005c042904f01c213440fb809d0a7e011c79f915300d201dc9604091802e03840fb8085209e031c7188daa8107005c042904f01c213440fb809d00da031c9354077821a3ec200bc0db00263b2c001904b00960214827800b002e3cfc03b8db50a7e4134434813a80ef005c79f8077031640f203bc0b706220c3418990492072415c0518090802f004c7658d7100ee36d4092801680ef454c38591f10eb6036c0098ecb0006412c02580e103ee002c05b8077010621a426e8228800703840fb80131d96002c07e80031e7e35c48f8875b020a036c111410581c2000c79f80131d9604ac042904f09a207dc04e800b21c209fc086903d032236d2001c0fd010a413c07084d103ee02740058d03234236d403381051f2a083400185551b8e06cc08484870b7640bc2794109814202dc185810309c2415c18f83190c4a4122001c53f209a46840828f950436000c042904f234236d4086806701fa038426881f7013a002c243926b0b761f4c70184a509e5000e09f820d0142004c05b830b0206138482b8313063e0c6481e904920720ea48fb83bf0006418a082cdb5021a004c76580fd010a413c07081f7001615640cc92d3105d03f60098ecb036a06f46678e4a81c3414482980dd816e137c33840c7821204347d88e4a810b021406382ce810b04dc72580851f8a004c76581bd20a204b4825804b001604142528acd1b6a21a407e40c7810a3f140fb81371c96004c765905109b6042400580b70a7e011c79f873301ba1c4c2dd80c709e9021605b80851c96414426d84b50bae13e2042c085014e025c0098ecb001602dc6da8107027206ec7ca80e109c6107429d853f1726414c79f830b0256080487084d920ae0bdc82a40e19b6a04b482580131d96002c82688691ba21c143df91e319fa038426a8d5f11f104e66da810700263b2c096904b0096002c05b905109b6175c09c886901fa129427c4139a0a2004c765812d2096012c66d853b094a414c09c80b482774ac404141398e2a47c4023c0131d96002c29f8046826f51f4828412d816e0ca4828412583e6004c76581bd001635c48f8875b08cd041626d80b709ed031e0098ecb094a12d46568e4a808f4f9c79f4013802604140238e4b03be004c8288d0319c5011e023904b018e3e5409c916a818f031c7e28d391b6a) (q (ReplayFast.packedGroup 6 0x80e37f87df1026255421a85db166907fe227944a83fb06047bf41fb8cd6091a0ddc07f1a8e36f205bc677113a02da056c6d1162902a623d818f27821dec92081f50f2a1e3c3cb88210fde1e843a991010ac238f40e1869d0a0e142415c82bb015a02a432884d90ddd042e2f58023089a35f47048315238238fc080849a8097098c2ef8347056e48fc6c191130f2a1e3c025870910421e8446b93650ca6195c65e810b0376129c18f84d303f6482a0fcc6b7266205b6a48816c83e30f5437088f50cee16bc14541df84320eaa09bc3cf026d071e19c825d1ffe3e3a0a1d0df1b9e0db2090c76d011b1a5c3a5400b838e002c4288c0c8017071c0a1801917c22c140058b570672288c03f82ad0ede1e4483b400b960a050c00c812117c2002c31f94110a0a288c6a3807f02a60232005cc09160a04844ad8a2300ee002a0e3c1c704b604840ef8c090bd22c1412e8b57281e49640088c0c83bf071c582825b024209745ab9259002230344ad816b0016288a0e3c25b153e071c6068121028600640aa81df160a09745ab81f103f20ef47e9858117fe4ca43f68799279a0e3c5cc41f9960a2f84511807f1ace1cd40c5912483e71b2477341f1960a050c00c8be117de1f2c51141df828605820e3c1431b8600620a1c1210a9a30340a1825b03432d3c00841438a9a30340d08c090d721b0442387910242050c45b8c348287071c2a68c0d0342302435c86c1108e1e441ad8343024209a4135854d181a050c0d08c090d721b0442386b512b63acc82f8c0a838f15346068be1160a06846048b5706721ae4360884d0ee20ab403f8a228343153460686c7108e1e442a68c0d0d8e153460681210bd2066412d884906b61a6c41e41438a9a30340908b990d761b044238791028630242f48e6d0331050e2a68143160904865118121181a2f8460381a10d8e3dbc4238b570fca0a340ef41218342301c5f08a2302422d5c13187270ede2904582412182420ef40e388150fd615340efc019086e40fa0e3c605086e517400c41a1834230344ad81c702d62f846038bef17322c140eac43504c2483c7cb41c7953e2f846038bef086a2c141308605102e1e641b0814f144506863d88c06828730341958c07181a2e6430b86c51f5e43aa005cb990506185c0a18c0d07221b148d9800a82872e6414192ed17c201fc2a6801902a60aa412d8ee308520c543ff8c0a82430984582407b995e01ce69a846f1a65013660f8bdb1c4a2d7a021c91d0242010c11c807a808701cc5ec8121287616842be804301d637dc0a1943f009a15da0a1c0730afa50ec60b40438242010c0a140738b421b8c043891d07b60efc09085a107ba071c0218a331bee257c60e8bd90b4215f4709807300f2395a090c5a102423bec5ec412181fe1684a1d857d046e1d9433740438b4250ec48e857d077a3f4c0ef81a103e204842b9804301fe136c24b84e703562f643728031003e187c1fa883f10aa0c0a021c57d0b4250ec0ef81a103e215cc48e8121077a07cc371804307ca210c4c0865f067e2f6408c83048343168448e88b303be06840ea83db077a50ec4af8f03038e26140328f93046e0e442be86b30aa20d9a090d43b0afa04848ac41f38afa1684a1d81df03e215cc1de849d006606ac9f680eb07c2179c28141f18a3643dc37141df8afa5004353915883ab30e48e5898483a33f6c21a890b095d07363a58b368393098c7c6411382262d420dec14f15a106ce532819f84c227f20cccfcb002106360e5832a818b0a0c347404d818a01320b8c39106e2100a0b2cad9159211ec559415fa3ba29a20a1ca331d0904fe02e90a48277027c4c48d4d11cd04e69c68610826f0d34830412da34649b43b3412b948e505c4f2406995b601a2094c1cf204d049636d86a90759044e12f8bd4821b1b5c35483b2821323ac1d94107847208c48dc8623020504166d1844729361aaa07ecf591cf503a639a8d8a816f1ad433b91b9016e50fa070d43d1549037635a92591b260eea06dc283000502de8f4839502c900f694e803c8123163c1e080cb10c208ba042c0a3014a199a00cc085003101de1c78af480332cac5dd8345003231bc03b93d518d901de0488b7517762cac00c92f1077a292c612807f00ee11c414c80b7018f48c4640407796562eec525809116ea01dc638801918de496455b814f0ffd01de5958bbb00324bc48d98a4b184a01fc03b80b7017301549188314816f13cc6dd407780ee2cac5dd801925e246cc5258c2500fe17ac0488b75129635fc55b816122d2053c6b1401980ee1acc595809116ea266c05b8c710be2388405c894b156e031c6368505282218fc1aa8d7f1bfe12dc29b916902be19e43338a4b00320bbca5640c780ee02445ba80b916b2318c367870281733094595807709e602ec636844f184e09848168a4b246201fc6f140b780ee02dc05c8c6d01771414a08835500c24c7a05ccb2b21fa2eea05bc64d165601dc5dd90fd18da1414a08863f00ee02445ba8c25077a2cac525807f06be351c046c0131ae5021603b838f1336024457a8b7480ef02dc5dd8c7301222dd404280b90e5231bc03b8c6d1f5e023205ccc73016e2eec7c18bf4816f02dc042cc710d9a021205bcc73016e2fd436880b90cee2c5463740b998e602dc5fa80b918da511459540b9817233a400840b99f6e) (ReplayFast.packedGroup 6 0x7ac1a68037072e00cc0d5854d050a183c32482410cee0df2142c34f04e506ae122834f06a206aa0f5c3bd0a161634a1c81eb12f20bd433341ab894609ca0bdc24506a20d3c1a686ad0a161adc0508037035608440bd9299050a10547f59439028d06ae122834f06a2028401b834d035616349c88272848b153412289990bee17ac2fc9129077a142c35b83850056007c0bc88550646191c8b48b6d071a0fc41f982be870b26642f583c925de0e1419f83aa870b17ac2fc83bd07090f262a682450a9644a44cc83bd0a161adc158887f063a17ac2fc83230c8e0a841c2cccb0cba21e2150c18b09e640d46f8906d1e12433415083fd015a06148004245933217ac2fc9129077a142c35b83c9048a14bc3518cb101660c8c1c24245877a142c35b8f1110fe056c12243cb986e07245f48c3d1cb22aba1e4d1290d6e142c4cc852f02f217ac2fc83bd07920e34654832287930fac1c342459e2209145b28ce102b90f1e35a84431af10f162d78cef27650eee7078304876732ac4af86b5077a26141828403022a39aa1d5d155131e005c33e8ba087531b443678c6b1cbe2ff21cac22d001d07760ee92928083082c02043839e5201a410f819686ff093c1824367a81a219c180435f9f1a080a1acc0b10cb50cde3cb88071e0d0ca66c28016811b3e5c3ca8813011a228a18fc2610ef10c66368874a862f173c8fc430da6ea053c0a98a8c8617161c3a342ff843e3d5217ec26108722062177c39d12290b3e16780da85cb215489e42e1867238ba167cbc710ce0ffa160d24100150afe6e68d8d01590af67698dd685773d247e781831b790ad621b90a6855b48fc00542a9969a0cac5a84109834e04220f2c34503ca3a3a101c21d0406153c0054203840628a4574420385520ab41018a24855b08742a68fef08521cbc12d82ad13aa35b450f42a98552287410e8203144a1d0c51082b5062a153412d82ad13aa287c72a8bde856b080c51282a9143a1d0c5108429088e3dac50f42a9843a16ec25284f30d92348c15689d5043a07247a782a88407080c50e8ae90e864692101c1c9055a10d41018805108246942778a1f203a2242156c21d0ec2469457442a98a9a287a14ecfdf09390956a2880ac843b28ac10e8a2504aa36da10eca2b1ed228ac14e82ad056a28341a286bb043a287c6e18ecf13a9087610e82a8856b010c8d29338855b0a745068a2b1f5e004214ed4410c6e288213fd17f1cd908be0aa826106c20afc3be879683930724359822f141e2a1450d827f22b227fc056829784ba3e3213fc22f141e0e3c44a8382845f08bc51c806b229e28dc0568e3b13fe081450d8ce9045e28e403580ad229e28dc71d89ff1c420ef41b18c450506000c44a831504fe0c244f0833f07e216d213fc42900e2029c26088d5145908be14b8a0f04fe02b411789ff1e8220cc3c88f6c852f0a5c13fc27f00d50a5e0e4806b052e180451b4297845e27fc0568f411066208c0e4845f150a286a117c1c9112a01dc117427f839219ac336827e845f283c03581c90d66225414b8a1b045e0da4737429780d602b40e492e91f1a206c12d90e3282228da117c63f045d09fe4578a3684ab098405641c98cea28ea0c6c80f04c2116207dc153052d02b60c686b301f606844fb80ad0a9a27c456e94b91ed6147c4f9925500d1063605689fd029b214412d801a81f736c44fe854d034227dc05689f115ba3942056c87d04aa273c05689fd01f6279c1de807716b241ec4f489f313e21b3c75f40fb834227dc13180ad13fa03ec4f586b305ba095405789e91d421e641a2814d0da627e436687b313f503ee0d081c913ed02b60d089f704aa03ec05689fb1dee36c44f3828d297102b60d089f7031a510c4f580ad13f109560d089f704aa252c4fe827f1ede279a13fc1a113ee252c4fe832b10fa131c43c83d9195608b433e8aa484ab068412a8069239e3e344f54255834227dc4fd85df0d9a1ff20d0c0130a960a742a7801393ea0ab44f88223002627bc21985210875004e0d0801313ea18fc574856f0d9e27ca009c2ad13e2068415d82b524b209544fd872f1fde10a40098f6b13e609fc320425585760ad492c89e713ea0ab44f881a10c9a1b3405589eb108220847d585050852095215ac2ad13e2273c15a89fb0d9a0af215ac72f056a3fba15ec2ad13e20b040d042bb855a27c40d082bb139e0af44fd86cd0583410c75f89e8857b3fbc214872f04b60aec15681a1208627a41a28ae084ab09547ea86fc857706841568419044627bc4fa89f10d960aec4f99031211e27ec2c985eb229e3fbc6a586e322de447215dd3f3245a390446e42b584b610a46b642ad8a9a06864fe829d1b4a0682154c4470c110a764fe829d0022096c42889fc853b27f44f88dc31d9e273a145c069247d09fe66683ba84fb4cac74742718c5a23ca12fc57d0b3d00ce2868032808f048c023425787820ac212ac6cd1c5109365f18fa684870fdc75a41479f4e051a120d1631bf900ce0198492847f03ac126423d82aa14040c78a5b1f421dea11dc14f037d08be2f486b5273604e450b8515069a3a2a111c223044a01c44f68a850a9a2bf479a8b0e8447088c112422982a601c482042258cea2c6a111c07115de153458790d313d9084e41e825d1b2d083642a81ac84134b3c5e742078c8a410a102c3d51c9d))))) (q (q (q (ReplayFast.packedGroup 6 0x3c604a8099012e26f43b088d901e2246c03b893b120622aa078c76111b2025c04d80f11156053c89b40f184ba23f2064c3d121924d2a05ec58122b1017e60e80078d6e001402f80b302da15341de915520f638b402083ab01d60cfc24d87fb000e042c1c88647080e175486640078d6e001402f80b302da45541de8e2d20f6126c3fd846d00820eac19f854d0a96001c27983051c12013c035847708a9001e05e805f077a1adc02083ab20f638b4003915501661534002849b006e1fec23680c90a161adc36e94d9028207e2064c7fb067e3edc035847704e60c240f5811908a902f602f83bd0082153400288348083007402040b380be307453b405f8a9a015e02b8005077a41ec00d825b00be3e3415983d51f91017e002850b077a41ec60e854b0d6e0e443af85c723762edc2798407067e005c79386492199015ea29805680b70e4486640578a960ef483d84f3000a142c1de907b016601d470e805b0042007c1ab86b700ae0e448628ee702ca053c0af40578d6246ec011801d00420ef402f805d00ae01445f283030bf60cfc65d801681670014754405b800a0e4402d4063930e275c1d8405b877a41ec2a580050a161adc3af91bb00ea45dc70e806309e6101ca428fa5218a016c0788e6080c70ef47bd92a11701016e2798fe280a749d41844007806a001a020c02d291600ca003c5f905960a12002c6b70a1600140208085000e014c4768d2e80a7001c042854d008200141de850b00b6018c2a5806100ba014c02c831d09e6192c03590cd214614fc1c683f10491018e28586b7010a1cc4003405b8a16010435b90bf000e021402d858b21e2142c0028085000e010435b89990c4e016c2c58585027648c405e405b8d6e001c2859145010a3c8c13940078a9a0104002850b0d6e03242a580630166001c1438feb10ca0ef4063805b09e60a8487c8dcd1b29001e03180410a161adc003805baa3621e2003c0630166185c04283bd008203242a5850b0d6e17cc003858b063a0ac402d8aa10741016e1de82b107d635841d0400788a6016c27982a11a7a41b481a90ad000e39ca0a3c17916aa020c1c64063810a1534323806301920a1c28783bd0a16162c0208085000a1adc4cc85fb24c2547c18084bd0d464332031c54b010a13cc03580c9010a010400283bd0a161adc4cc841b2872051c20f8062828f01044cc80c9010a00141de850b0d6e50e485181eb0046018a09dc41f233a18cc2fd40c9877a1adc29786da817b13cc87340b3810a15343254085877a02142968fd2810b02142a68e1e810b01044cc860b010a17b42858ffb000a0ef405e80b31fd603246f480f323623c42064c365028e2d5205ec60b0d6e163435586a31e2102ce2978746810b01044cc85ed0bde142c7fd854d077a1adc1c38179010a16142c580b3176a2db2059c01d01ce03d4a7b82b11a8613d4305896c810b1adc020850b1ff626642f785ed0a9a2ed49828b6c80c717ec6978021091d01062a68c1d010a02f435686130c1e19246be916904b6018c0208351069a00141de850b0746057460181b10a6602cc19e833f10f212243148eaf027502ce0b89292810b153404280630192142c05e943906a21adc05983bd0b1a3c640da854b008206ac1ba8e892166192c8519001206a37c48ca8f7e810b14ec4af4063817a0d441a7834d000a018c04240c981920d3c139805910b6152c020836305ba06ac1ba864b09e61c72078c1b902c903261a680050a960d3c1de82db019206ac1b9864b054103261a7834d000a0ef41d28cca80c7162c9d68063050e00dc0ae841d2449021605e804106a20d3c1a686ad000a142c2c593ad00c60a1c01b815d084e30ec2468084817b0ef429686b70db50106020854b0d5a35f400e89950179018e1de850b01920c7402e93b08083152c0208af50a9a018c1a78351008200dc1de907b04360d34002837307fa44e4476801b2322192c6e688cd167d02f61a7834d000a0ef428586b728a6332c864916480c701041de907b06a20d34356800528a6128c3098c9f00c60ff486483ba80c72bd4020c3bd01e2152ca2992a11e2100ce13982b0800b00cc1228351000a1adc37d815c8067001402f805d00ae152c019858b21de132c2458d1280671534122834d000a01740ad8033003645441a1814b228d00ce2bf83a7182d00161228351069e0d34356850b0066008c18e94530082018c2d88feb1e4a001429d951f085a47dc84486e680c7010412286ad0a1600cc18e912f0cc213ac01182f7097211b2020c24500661ab46be850b063a152c020806100a601ac27990a103b6428a020c2450d5a00cc011850b063a05ec14282c70a9a0d34a29801d0a960ef400d8063017a013c02d83cb05e20afc330936b21420dd41b885490082100a15fd3f9090a1aba142cdef0cc5018e01983bd06120a14296818b00c50a162858033063a09142a686ad1afa152c1de86b706121a8c0d5c4f30c9643320bdc245069a514c2bf8e15276500cea298032810b0d441a6817525321e7a019c245069e0d441de8085056200dc1a6803302f61ab44bc86610a1e15340d541eb8e6a486489841ab80364544a26417b848a0d3c1a883bd010a0ac401b850f0a163faca1c895f069a0ef48b88351069e0ac401b86ad0a76109c6b78878810b09143568085048a1ab41a7835102f6) (ReplayFast.packedGroup 6 0x3b045294171824a29940b88ecf148d05c60928a6502ba080c1a386d1107a45fc72e8169862a10a492591db261905760928a65039628641028a0b016e05c2092c5fd024a057450c834502d208741db83d506ee30ac79087510f0205e483d8f59153a20f400086cf073e29720bcc5fd1856282c1ea83b713ca291c0958e811c5e0abc19a83b11d924d4a0b4c15d143204944f281690cee50fc37083c30b2605e42d38a6082f31b448c68dd30da606dc3d5839a82d3057450c834502d10576a2181cb0002080c1a393d513f904960ae8203068e0494a21816980024f54056412594320494505816902e3000471d89fc82d346e4a1f83911176049413d8a470bfa30ac0ae8c1d28ae1fec52982d3238215b421c9261259233e2092c39111760494a1f943703290496a298a531432057410188bb000225bc52384c7045a08cc8e4812482bb17f445d83d5039628641a280bf18564d9c77a8000817f0f541df890f059a1b8c62180bf076208448e4413ba47e080a092c0ad0722036c9428253053103c62a58f5881bb33a47e5409da93e1a842e0409b8296374a04cc25d13f9025e8648776812b03c436388470fba1e8c078813b0656026c82f80950e8e025c10285eb01ba267c0b440978fe21f7404e8097013226c42c0815c8133026404e8da100be268204ac3bd012a26fc4cf895d07aa243c16683771b52074c092415d8956264206ec7a3133e1e443a780f10132025c49488c71d423ce412d819912a5026e078832b108e208c3d1809901ba3d34335809b127e247c1a5889d12b9026e4118f4d0cd6026c04e86570d3e176c07886cd0fca05c40ae825b0332184c21481790f461d3c04c80971d9e1b841e183d5271e254c79c88c682f3244c7678e63117d05763c8877f02ba3a84484417181e2004412d88231e9a19ac3d18171133e1b841ea890c82e31dfc0aec09701360baa06ec0f10656211c3c8877f012e026c0b88945137e248474782eb0296096c00880dd03ae268206ec09d01321fc46d089b10f461d3c04b815d1e72037446f4171813203c419588470fe21e8c3a7809d012e05c448f89090bd605e400881991226267c79c8da1121a22fc06e891682f3211c3c88e6c82e303c419588470efe025c04d82e905d60ce412d88ff02cb02dc875413b908e04ec3d188231b720594078899f288a23ba0b2c0f103965114480415d933e258a09dc8470276211c0ae87a3133e05920b4d2591bd625420b2c0f1109a1bfc42387f10d7e025404c809d02ca258c43c895f0cd6164c4778f41121a0d4c005821d0ac22c644ab8b5b118d059635a8095076e0d346878e79079e072c43c895f233219ac86d89011e8217a449089b703bd04ee411813a82bb208c3d1899f12ba072c4df813b912e3d32086ce770ace3932085c6cf10b903c6078854f01e2042c09d854b134d042e08589cb0f5220a44cf8f4d0862259a085c10b11ca04344928099012e026c0b283b712ce267c3d387a90e121f7c3a988d71e72270c4d3815d202e0c520b2c10d124a05a408588e501e2026404e80970db634742c289b502ca269a0b4c09701361adc35a89a7138604ec3c288d6821b042c47280f1012e026c1de8eb9134e04ec3d4899f12ce0b340b48d1d021a32dc0d494bd02aa331a0b4c8e50132027404b89b502cb36843fc87551e7104ee08588e50132025c3a98f38821703c404a80990136042c09d81651396491c35281691a62259a0b4ce71059a0f4a0b2c10b02d2270c6dc882b0f56267c0b241698276026404e809b16b626944da416587aa259a09dc905124a03c453689c301362022085ce8501e303c40b2810b117203c40b2810b136a04ec4d3816501e2042c4da80970d6e307400388e50cb639644a480af12cd042e085817102d2153444f416982e2027404c81790ac2158c35086930d3a13fc2c986b3013a026c2a688f50dbe257c37189530cd624cc1e1899f0aae1e9c3ce882106de19640b489a10a92455433b816d08d905e63598099013a025c3fa87f90fbe1d543d5823b133e15344678953205e12ac4c54171813a02646d087f90f561fcc3f38d8f1f3e1acc48a8155133e223443a902f113210cc449410b8d66025c452854d132e25d40a9817112ae2a1449b810b0cb6263481788d28217027404b810a82e33efc4cf416581e226f44d5854d003222ac09dc1531f3d042e21984ad0a4d03c604c809701e2042c72f8967133e1e9c3d487090fbe1d4c09d88e51e72070c4d3814b1fd6057435b857f22b224920aec429013a025c04d88d713863a1c22389928277397c4b3899f0f4e20843ef8709012e026c2c18a8b1386235c6dc8925139622846f589928217026404e810b0ec2057409d854d02c2059454288f51d3a0c342b385651d35059631b89288277042c3b0813b02ba025404c809701360e4c4cf87a70f521c243a988d71e7208ec458889f110e18041c7854507d1057609d80970cb60574446899f0f4a45fc7b6887a82bb026404e83b711ea3a7471685670aca058444f81551d3504ee09d8e5f118d04ee4cf83470f4a45fc7c788bc82171acc04a8bbf021622fc1de80771c5a230c46788751cbe231c6ee918b133d042e04c810b0afe388474e8881121a1d3411d410b8132025c09d81c302161d4209dc14f02aa227a085c7e722fe0254747835d0d42148c49980771225)) (q (ReplayFast.packedGroup 6 0x4282046c54d0bfa04f40b8808d02e23ccc0af84370c0a205440b87eb0f32057c21b8f33056a0d244538a0313b63db40b58a1282e32ca4056815f1e660ad209ec13d0a9a2ca40af891902c7153c599413d8a9a17f4046815f086e098430288150fd60d241de8919214e295409e89da81a7211c3c880d282bf19d409a415d81da03bc4b84157841a39e209dc291003504d609a8c36817f0f5405f8376815f46f416880ae826b153c0358977026a257c1ec8879071e18041f4853d0cfa2bb209ac54d184628c403890d3174904ce1418363228606ea095cbdd093504960a98e3282131cd41de818b24620c22044d3450006425418790951bb6043c19d927f011103f61118dc1214503c61f683dd067e01044c191c92122199206cc6490c21035654b8a7b1c762a1a069d2ed06b503367db85650db5032e3368b46813300045ea8afb1ec62e7a046cc65011a0c645f9408d98ca09840468db718d502360468a85177102360468c64810f0f5437280d926a5015e0218c8e809706bc0d6801f00c500e602580390afe3de4043812514d21b344208821009600e42bf86b7118200042e88e5f079a18dc5ee849c807300e40438a47024a29a402586cd02be21043ef88210956230400091b900ae1fa4095849f01560b5c69384f32109021e025858b0d6e049453486cd22b2282c0438ecf019a26bc29582031a4e20f41a3917f026a46fa043c04b0b161adc8ac8a651416049477b8a688097012c4f28a53024a29a4366809c8097021c0928a69007202ac6938203077e012c23a8a53266634c43f587f7031202642c792cb14ba1564065821b0abd032e01c812514d2021c05582031a4e2984698804b08ea062404c858f259629742ac9333100e16fa04cc039024a29a404380ab0406349c6988189009611d4a51815e810f012c092808724b22d6c0af4087810e032c2c7804b08ea1324212821b007229840928a690d9a2332043ca6505ba0efc025847514a604945348a4702be10e42c1808701320874289921a8133012c23a8d3103124b2a043c5df036a11d436682af0c9e042410182b925d2342446a883304ca098467886888097021c157804b14a6049453486cd013235ec4f24099824a29a415780990002034c45d866b10f246e41c8940d0dbe1d7c0ca87d91831034e6cf86548133178c33693f6810f021c0d9804b010e096c0928a69077a1b3418380a701324964523921d09550266529812514d21b344f28f59293e346c6e983430312456c10e40879f1a08746878ea88097282c04c835f024a29a401c86cd01563d6474f4039824a04ec02580390086057c0438a0b0256152c7ac816101a603f407680ef01aa045c24f80211dba3b0c16a82df1db1021e092804b0086057c5238a69010e03c453285df039210d486a890b0bfd03c62c28746810f02540218a5d0096291c01c89e50276049453488b514a63d640438a65015208740b8917f0fce4f341ae939d14320d0c21483cf1cf2343c09992851861021e52980390096291c4f2812514d2067c0ab4039808600e40258a47027604945348a5d02be152c529808701e204cc00040f1846e16241df88c1104a20a43f387f70e55021e52e854b14a60494025815f046e16241df8a4714d210a48b784a92162328c3ed40398a9603c40a58a65046e16240258a47024a29a452984390072029c8ec8189010e29749ce87e32015021e02580f11c2604942ce80871cae22ca01cc0f10096384c7a28a65148e294c21c814b046e06d409d85bb024a05746b590ab2812058c71c8d531c8600e4130822a82bb291c0928a5d02be12b49ce40f1824a29a453282370b120efc0258a47273e079c053818901e2519c02f8a5302f229740af815c82f3012c2ce85131166097c27b415d8872404480540f1877e162411b81e7031204945348a650096291c50581a3239e0872025c0950276049453488b501e20574505817b14ca05e48e7804a82f73b3c0784179824a04ec078815d141629a461591cf06c2080c69387950f1e0d1c38487a126ca30fc1cc415d846e0efc2c39175220a032c6c29081067a3c541c0945309e103c62c3813b01e205e410e83b71d3229940bd823520f605840ae417b824a29a40bc821d076e3a6453280f1141630ac1b08795102609520bcc0f11ba505760cf8cc2827706640d5814b027605e47ac815d0d6e05ec10e417981964e7a0aec34703320ef409d91050356052c0928a6902ba299412d8f59229210aa09dc25b0352205c3cc813b035606640bc81a9101a1fbc52381ab029606640928a690b1208dc161935703122974a29900b14a506ae0928a6904b61b3474f41a982ba29940928a6904b6291c2cb854b14a506660ae826e8097012c101415d82ba45fc0928f4314d1057612d813b02ba1ad40bdc9af1b2616147ac41799d723d620aec25b1b2e05741de817104063a6404a86b51a3a29740928a69116a291c054928f13c905c61de86b51a3a29743f981251d323ae40af8a530a023f320aec25b1416057410e83b71d3205c42c4823702f2029c2a5939682f308dc3c082ed066a4d4a0b8ca4714161e043a889e5025638bc0e2833504364d4a0aeca0b0f020494534825b26ca0ce44fe4125824a1e640ae8eab04050496092825b02ba04ea092c12514ca0c54214817113ca057410183470da217ac0b48a471f96) (q (ReplayFast.packedGroup 6 0xbec0f1404597ba3822019c6c709fa211c752800a803700343af86b5015e21da006c4bf00520034019832b1931003e0f48e8d03d900360078033001a0efc35f801b0b1e1b6c7b0839104f5006e22d800f808a00cc195800d0052012c00d800f043608cc37086e30b26258402f84fd1372021c5b1888e810f31f462b8a5f191a389c00c400f809600340c5800f00a343744c2401b801a006c0c5800f130a19ec370401b80661afc1c8800d04660efc1ff833d0186006c158858f020603bc88f91c90d4a1b7c272915c80970f540198214808b00341df802911ee08dc022804b00a222cc2d4898526a617942014051801a0114025823711ee00a42e5808702ba3c0c4c7404b91ee03fc1ee82570729011635f800d0066116c025804523f9012e1ee92890729011611b83bf012e23dc30c88b30dba20d2019c00d077e00a465583d912be21e401988f7046e30e48de8831012e2614028845a806700341df804500660114006895f018208b443c823312c2012c65586bf12fa1a044478643003613e447691fb297e038629d90e681830114006887907b232ac1df8d17012e0382022c04b0d8e213c40388470f22257c2c9800d10f20f6465583bf0052116c168858f008a4cfc310800f012e01462c783bf251200f447880c124ba05d2025cc1d0019011679482ac804b0ffc95d85c6801b00a4012800d077a01141ea83771bda3c72022c029008a21e40284045804a5084025804500360474093d2bf11da479487890e6823b138496f40c3a5de2c5a022c04b001a0ef4a1080c307fa349488180452199030e006804b077a3c44061876309c2048c4c740c3801a012c35f80c312be17340d840c3a8421afc02d404b805200341de8097004a012c3418cab00a1012e25f800d0cf6012c00d80c325de2612061c00d077a00a420183d900a1012e33d800d097e012c1de8097005241ec08e89850206100c09390b701860f6432f813b098a3c2ca409322823b0ef4019404b801a0ef40258097864e2faa025c4e100520034025823f00a30cac49c404b801a00941de901509f63c4408c811d06120cac12d8bd10d82464c0a6400d804a00341958bd10d8221240258029065651045e2404b801a0cac0128e2b068a2f440cb93bb00d10036a1086c712be211c4278791100e4614006804b00a2047404b83b7159a09bc2c986bf042214f479e8f29070616fa08ec95f07b2025c2014051a30a1afc22d80511506154a028c45b230a1afc08e916900aa0144304411da84232ac012846d0d7e433422d800d230a21e44af83d91a76439c29a8553066211244b991de8097116c43c8327230a00341ec80250d7e012c0108031006a306c5b38552809721e48c2800d004a508435f812f21d2012c0f886a90d5a32ac011846d10f20c9c02283d91836199c121811d0079090e7568e1b21cd07c643c83d926aa477a097c75f03960d34121404b90f20c9c8c28045001a0f646558025284200a48bb90e9183645cc1bc91cd251253d45aa90d121cd00368c2887912be0f646558025284200b4051801d013e029413a801b0a7a14d40068045098a37cc097866720e500960f8918504b207c48dc802904ca19dc01283b707aa23d465c85ab00950096014832b04ca19dc642825903e209cc13f802506d509fe42c8942804b210441086d30f560adc2d3802484e71afc42c82a884cb47f40f8425983e2188c8dc823f04b247f211fc3bd07b220c411f8103006700b400e803284bf188c8dc83d511ea4b8c11f91fe84b30cac0148677190a096442c894084b30ef40f886230d7e041c4428257930a0cfc12b4215865600a449c41f1805207c4195821507aa24e210ac1f1065600a43708677193107c6014815728863caa0abd44312be07c410a815709d1095e2d5898e829b48fc7158b9a80eb0efc3e340298b5e397c03a86e307ba00a40a6407592be01d41958e5f15a509569f99287078a52a42d1906e84a71ad45ee84e7093a3904844867720de47343eb93b2834b53647db407580ea1afc021855280eb01d40088ecf20f6218c1db88e280eb15fc35a89af034a3fac60e8074834b094c2988fef04aa3b3c31b81a484ab3c942bf87472149094e792857f0e8e183460e90a51fd501d62238074849318549cd83c124b2514c68893a0819f3564a1a8021019e014a106c20d0bd20d346a786b503d62da2122c4f31be108d6279906c8457166c8a3421d8eba06ea0c8c08f03221852108c28b04390836134825883f348c402a861283d709ac6bf801080f307ac8c28bc103f201e40008e3b166107e60f5918517820d148fe866b1d0a0f0c0218c6b235a2ff416e89a918f6391c9c784130f4e178c410800122161fa471a8c4e83d70ea416e88410e1207ac0fc81ad876e23d47da83d51cbe02ac6f685b9009706b477c804a83f30b7472382e7166107ae0f581f917fa4df459841f98752072c5e080e3166107ae3cc83a90da5076e35a859883af2a1c5518ad91c0e29ea0e9d16f200e0d5a054c07120823d2c5d14095812a02a20e2c0951fc1070e04a84608377025496041b7812a46ba0d9cc6116e20adc5f841b1800a154a0d5d0bb1c22430a0d4c2f103b9068e21c826105fa1a7c35086031b9614920cfc78b06cd066641e827f02d1062e977825682f72e5418a883e82f30edca5783ac82e30974170413d8d92) (ReplayFast.packedGroup 6 0x9e013801b0b9a0074008821b07e60ff41fc838f0d921b8460d8c450a7a19ac19690c900521ebc806802f1b9a09240d0831b00de2b9a017c6b30c16153420c8305295e1ac2014c01b0b9a004400e83f318364324370832d071e14f462290dd0d920fe41fe80470a761acc85180fd0392373472985350256426c3598d2b009a3dd402c88d0804f006c29d804700d60784014813d2145006e36f801d0dc60fcc0f0894712be0a6c00d82f907ea00b200dc6e307e6009c1fa83ef0d66006c42f86da80371b8c1f98f7b0dbe257c0f082f900361ebc8b7817d02ed006e36f801d12be21bc37183f303c2009c4c784eb1fbe3dec4a3829b05f20fd41f786b3002242841118dad23a624bc2e9801b26062c34182804c804f1b7c4a3801d002203bc341401d9ef646e400e86df0dc619fc1f783f507e600dc365907f0236048c013402d815a3cec849401da372007401686b30a6a40da016d043005718ac43c401d803a0e3c1ec846a803b17347bd802f0dc243748fc801d0d0200ac364811b0a764d1c01490e680573dec00e868102361b2c83f80278c52009c035401d8d6600b400e802b0a9a23241ab86cb20fe035c31481e121fd00de0818f11146500be1f9907f00d6173427981e10a76009e2a690ce802300448dc85f1287e510c33b80270d6600bc29d863c805f1fec2b69036804f003401c80110cee1b841ea8e37287e041c2c9800d004e08cc10d922d22a2463456881bd19064f0400540278cee38dc1d540159ba62a8a008c00d00220054013802f00660b740088015004e00bc02283d507b20fd45e38037001a00046928099000645641418b271686209c9b3825b06120c0405381a9022a013c1da81d114f63bac0a78088808b00dc00683ff0066010458b4037801a0ef4019c26f025100be00a80110c85009e00a80110c860fcc370867b002a0e444af83170cfa19ec00a839112be082c4ac83f907fa0044013826f25de23b442a92bf00a600dc03080e0804f19f433d80150722257c105895900220fe41fe800d0612073c81a401580223dec00a8a8507aa4b8c07b88f50ebe0da462286e1162e47244bf85cd0d9202fc08d853d04de3734056853b01fa1edc78481fd1be100560088207002a19f47bd867b002221bc9ff8b17239225fc11c811b004e0fcc36486e3024e373429d80fd00531534227402780221f0a00ac0110dc20fcc3e140118d6a004443c8fb70dc21b7c7ef83d507de03340954011a916005458b8f7b002217ac33d867d23ce25641198029004e2c8c1ea86c90e5e04e49368178804f004400a8f7b29162c5c33e867b12b2479c11980290d6a00bc36d93df07f21b8c2f586b5004e14d429e942d2852457c1c58044805f17ac35a854d0b22006c31b906f04a6074c30940298d6a0ef43a38205060a1bac2a6801b84aa164200ac01109e617ac00680010c921cbc307816f1f36005433d801b005208b411991e68053001c2a9401b8bd604e439786b51a3e41bc096401381f6004a008d48b005d003635f800d00361d1c008830b0b0a00a42e48231047200cc8f385eb287e232c7db4029801a006c3a38011009209a418583bd0052018c14490e50482012c03a40638096006c00687470022161418580290d7e192403183d9010a357402d408588321ad42f58fef11ba105c0e981a480c73a14008404b803600343a38011009209ac47083bd00520f5497180bf04be4d2c495833f0642018a019c01b001a0044470830b077a08e48d691fd1d0a0fd4067402f84720eaa008c0110096003400d83bd0d7e1cd401780330c924e6c0c8837e806700bc006801b00221cd402583bd237217a40f59131067e064c184402f801a02e4008c01b009600bc008833f00660c84078807580523caa019c02f0022006c1ee83bd0562261419a8edb0cd649ba008c02f0096003400d8747077a00cc0088301061213040bd40338d7e00cc00d83bd110a003400d8269077a3c4401783dd07b6012c3a383f300ea077411981950bc20674901824e80eb012c017801b001a09a41de83dd07b601d441f830522ae256203ac029009645dc017821b0036003412d83bd1e220f741ed80330e8e1ad42f591570baa02144ac85e10b26017c0b6943f0dbe16446f482f3098a145c03a8ac6805f00cc006801b0e8e1afc017839125b9021627e80d30d8d00be00d833f067a1b8437190dd001a012c01983bd287a2e844b080a1005e027c05282b311920ac414a901505ee1834262896c809700cc35f8ea88067006c1de800d07b200cc1a69199041a39a2019c00d0036012c0088269012e093c4af859307b21d1c0148085287a16441d980a1005600ca04bc04b10f20f64655800d00361d1c014948b0cfa0214a1e8d988097006c1468518803700a4025801b1e55021e74c85871c6a169c74283ef0bb101d63eb9378809701d443c867d001a02dc35f804b1f66497c4af83d9291617ac35a86490c1e04e4a578de7078d01d600680b700963b3c35a80290d7e01d41db83d511ea1b841268ca10c92347a03ac00d02ca01d4371804b001a17ac05b8e3f0d7e17ac35a86490c1e12c425b83eb219901d600680750d6a4dda03ac00d0bd601d405b8e3f0d7e145c55586490c1d01d600685eb0d6a341c358404b8052006c00680111aae468c7048f2a80670034008825b0d7e44f4019821b00ea)))) (q (q (ReplayFast.packedGroup 6 0x2e0c1a290b51d4643cc000878f19161e8433b86e107860f5460282e328ad0126006803d000e321c0248bc9077a41ec62a81d5166d0126006803d000e321c5648c6b02aa048459b4007807a00345e48345000e2e0c59b8025038e01fc01c4007807a00340248c5502be2f241a28ac9000e31ac0aa804f88663b8a024c03d001a2b241858c831792012401c403d8a9e1534046803d009e276c5248a1314ae03e41a280ad279a3b043ca878f0f2e10a440f879b0fd6201c29185bd0d3a164c28288f514b2050c101404f809e29cc0248af2809f02342a68025009e2a3c55a8ac3068a054c092909d0e7a10a47aa821b00b21414562404f81f20bfc39e8791024a3a3c5dc403d811a15340128ac11786006452a8c7d02aa0d14092909d0e7a2ccc214807f030e086c282805918fd00be11085c280575034a30400f809e0034015800f0daa1ad436b86b30d6e48c439a80e906123d6401e802e809f0784015403f9aea006201ec6b702c100d60068af880571acc35a802b0c9634ea015c02500a600f400786d50d6a1b5c35986b7009e0184033864b1a3233fc67982a5021e00fc01580731a6611fc2a38035088201ac2288081030622a4692927319b901ae30b84dd001e3464382870723ae1c4ca3c888b1a1632fc1978635023251f46a081031a6e0c4c0f78d28806b1374679800f1a3214ec23690690a7e34fc01a8d3719ba3cc48a684d10306070c685402b801e346415286b50d6e113c25e802b094a047c65f4061a90632ba029c00f0dae100c027c6b30d6e175c2a9403d809e0094a41807b2906003c35a86d709ba32bc68c8067021e09bc47682dd08da14ec29f8d3f19ba080401e86351a160a8c03084d11a6e51f41828053218e0bcc04186e280c30c3c0db403d8402003c68c810f00ce1b5435286d71a8218e418984d9007a06ec45491530302357a027c061001e1ad436b86b704de23b438b8457097a014a01ec05d258d00ae36a86d7195e33cc0c281831152024c66e400f8056003c02786a5290614fc31d400f8056003c3549265071100ae007804f0056003c13c8363066a1ad435986b71a4a0fc41fe837b1a5a33cc66e81f5007a00e405681730d8e47c4426875b0ee20a9c15582611c0a370c526403d8daa1b5c0c1817f195e41c4454400f9ec2013c007833d067e1252007c6b50d6609bc00681cf19ea0fc41fe86b504de1acc0e78ceb25123d8402783350daa1b5c74286e11ca600f433b8117035a32d4007917703ae06e466f4051801a073a027c6b50d66190c69283f1287a00340358d2507e2013c028406b8d6a1acc2a1404f8daa1ad435286a90dae1acc35b80a3014a03cc07a92d5270e199c64e8d151a6e1a0c6a0864f138e27344d18965136624f44e0402f839e330a012c0250a9a00ba012c06b0dd200940278c291866072448a87eb0215013e0178601005e15340e48071005e01ac2828355115e453c83f80551c02013a038c025175208a4614404f805e01ac2a682230d6602ec2828e750bd23b3c86b86e30b2a013a025c617059d0096017854f005e1534017806b0c2e012c1df8071071e0f64026802480e300bc3598bbf02be01ac7678617005e01ac622801b04460724038828301b601643648d471f9e06146de4071974e0bbc5d140598c2e311414180db00de1b2469c84b30575012e017804b00d6185c0268c45044607242ca816100b201be14180db0d923b5202cc0a91511013e1f886c92955013603b83d901e6522c60d404b80e2013436c804b16c2027453e404b80d6088c03880e30672091c05a866d00962eaa026c02f1d3a088c30b80710b2a305c0af821316a63dc45b0404b805e0e3c1ec8024805f19d40278aaf005e30b40aa80711ba621048208be90e1201645d6402f80d601342f5804b17d203740258be9005e2dac0278aaf1842088c9be874502e101360258be9005e2dac0268c46809700bc5b5807110821c2402c804b175901660178b6b1a1e0abc1738222805f013c55780710da61e640178be9278e001c616402f809e01c43698799077a01ac3a383d50d6a01645d6834d1cf221e44af810d005e0864a8d813680b3013c55793cd016630b2027c06b00b22fa4038804f188e072c5d681991d9e3082027c05917d2013c61e864d0156496403a902300dd01d602c8e5f17d101be326805917d230dc6c88c1d1f9a14046164059931201c4111805900c74c347c6866b04b60ca202cc29716d5013e536806a809b3894112404b81c60892022c045001a153c63a4045965a003463a86b3003201145de8345009601ac526807f0092071c55c86c916ee0efc06391210489012e025875f17ed0116596800d18ea267403b8879008a07ec5bb404b80321b44211888280930cdc74940458d9e0114024804b1cbe0232025ce5f18c9012602283d50dc21d7c3648a851d0606b4023c72f26de329c0bc40458da21b3c3598bf3177e2a6c0b08e5519921b2466a4037806e17f4035843712322b3c1178b3c806f493c0908b2e805f0ee48cc8e68805b00749a940299f8e00768d68011003a009e02f81ac803b154c00dc01b11ea1734008804703c215343af86c911ea2a140d6853b1d063a5a00dc1e1004e006c023801d0b9a1acc0088029188a21bc29e8b17005a00bc60d93df03b205da017cf7b01da04049ae8b7e805332ac43c949707d1) (q (ReplayFast.packedGroup 6 0x6a62aa81ae800f15d400341a78af2001a0d2c57b000d06862488006833b126400341978ad2001a0cac5b3000d064e2b3800683231594003418b834e001a0c0c51b000d05fe2c1800682fb15fc003417b8a26001a0bcc1cb12210136300804c80830ef4020401d803a46ca0bac5fd0e4105ce72f800681f317a407c416d8e86001a0b5c25d02450596067829c82c716bc003415f84ba036c085415da082042a0adc7a30f2248fc6208cbc801b0034a384033801a00ca039c00d00e50056006801480f3003403c4157801a06ca06ac00d01a90546006820e8073003401c40cb801a032a0a6c00d041100060068000828b00342d64143801a2baa09fc00d155104f60068af6827700348c84139801a3d6209bc00d124504d600689a8826700346274131801a2dc2096c00d18b504ae0068a7a825300345594127801a2a1a092c00d1781048e0068b3e823f0034483411d801a2df208dc00d171504660068926822f00345e74115801a2fc2089c00d16b904460068b9e821f00345fe410d801a25a2085c00d16a1040e0068aa28203003458540ff801a2c9a07ec00d15f503ee0068b3080c7003455f404382a6374a013c00d0072009c63d8043192a018c56c8b4702a20092013c00d01f63054021802681f7003401c800d068e0e4c0318043192a2b640a78e5906ba001c3cb8753037e062431b922d0b5e4a1c91e84e7019e1272021c54b001a010c8d68c1480870034021800700c62b6411e8c7a80c7003407d80fd182a46444e6806281f7003407d80fda35a00347fb8c951f8240a207dcc1517220a5c5a340f9869a01d207bd3fd000d03d69208a6e81e70efc2c78076815302a400340e18ae6001a05ec15b2871026e219802480af162403d4033806603cc07080338066397c00394410fce03d2019cc110066323c02b80a3000e2b542a580f8806730441a386d101ee00cc05e8ad50136527c63a40f9847a31d207bc00718221b4442e87eb01eb017c86c8c74806703d401940f381e6304207ac58300f500ce31b83910c9600ca079ced71f19026e62e86d101e6026c23a86f31be9026e368924b0852026c7f540f38da231743698755000e063c07980b100be2e32079c1c1043e2992078c5c5000d03864e283b700b20f5441a40dd8b0e01ea06bc0fb297100be2de86850d1a1364189802e81a7010c00340d18d9a08aa007c00f1ee9033e0078bdc817b003c05e40cd801e05b2061c00f03bd03060078e6e8173003c08840b3801e089a057c00f04ed02a60078bbe814f003c9b640a5801e0faa051c00f1b250286007915e813b003c8174099801e2a6204bc00f2645024e0079430811b003ca054089801e4fa2042c00f1a41020e00786a28103003c4d7407b801e456203bc00f0db501d600786b080e73a7c820811280cb3b146c04061804a183c86681ab0bda17a46d7405380be04fa027c00f262a09b4324824b1621012e2c08006805f16f42e1802f03ee06da015c00f22410076138802a800f014c03084a5003a00942a684f3000e17f421a81fe800f0184012804f0866001c025806500e62b92032c061004a013c2198076809f001c00e854d009601940128bb916e60d1403a8b28800f00742a6804b00c2001c1df8065004a013c2148433177231942828b29033e01ec633404f809e00742a6804b00ee2ca41ce903e80f7036c364813280ef012c012807f009e11cc3e687cf100a20ec513404f80a600742a6804b00c201940128bc300320d140a9804e80eb01fc0e3404b809600742a68a48809701d402580ac80eb0194509404b80c2147402984a5003a001c1df806500ea13cc02586c91a7a3fcc50180bb033e4d6452c404b803a001c1df8065009641fc52c407580c200940ea8a5680e701940a9909d1aca0d147fe4061803a153c030801d1296001a035d0a1004901860358bed0da2009400e80611892355462884f300ca2ec458f8ff316de11c405d829918a6036c14186c920d901ae0078061000e00748178c4909e628fc0a9806b0d9201d47848d391be101ae51f815300ca2ec400e8007077e009477387af217210dc628907f18a6012c58f4065800e00740358a85071e0f5c03b83bf1d9a0194343916d00e501de00e800700ee26b40b54077803a0e3c00383bf00d63b345f38ae880d7001c00e8a8500d6300403b821b046e233463e4077800e00741c783bf080e0cd400e806b150a300482c40759e3e0092039c11701a101c61e080c680d7023400e40618a9a0072029c54f003b0034007805300c2001c6c98c8307aa00749a586e111ea0cd433585930d1501868a8800f00c2001c1e0928f15d2320a030cb8300c245447f98b3680c3014c02c8029872200a202cc00f015d014e029915100b2073464340599d9e001a029c00f205e001a01ec4370049001e003800d00790126a458d770bd6142c2c5892d16cd001e2a68007150a012452480ad13b6229c8d28155042601dc5014049800e0e3c2a68161150a410c10b8053009239fc0a2884b0261014e0128a7300fe07cc5668d6680930094024807f1ace1cd40f0826680932ca40b1812510023c1a01ec03d230a001a01ecc83007a30145648135166e3e8c01c403d807a001c1a683cf1cf229e46e3895f237a375410c8ffb02ad00f60078007015e4544003944d10f1001e0af800d007a001c6438bc90092) (ReplayFast.packedGroup 6 0x3c006811b1c4a048a006c027001a003c15b80a301a60e4c9208dd90f2a0f0c41086e10cd6442c0dd400d8146034c0078131026e46dc920847b0f2a1e3c04a88210fde049c32883bf0b1208dc34e855d0ac6164c0c481b8800300540078001003e06a2000c00f0726000433b94430ff603349fd4001802a010400883bd001e00141d5915501da03ac19f840307860f6400081170d7a048c0a6836d03ca1e74006809f02b5005600a800f014649043c7801f000206bc8c28a6d0f424cbc069800f080a035200fc0a301a60e4c33b86231dea17c4a2183c31bb20abc03e8668802b046c0b58f8d001f007c00a801f0226040419c825d00520004028825d067201b401980b5001e091a028c69b06b640ec3ca4029805219dc05b811302020974019826f0e9621e41c88cf6805304ec0898ff30201007e014810d077a007c0d48623020e095c20393d90805007e00f802700520454028800b000a043c080805b0066068c0a9803880b70ef47e9817f073a017a028c6cd10ba1b4c3f58799000a043c081809b1a8900a60288028806b058c01a401f80ba007c002805b021d017e04d8cec80b751043f389150071007e00f805b00bb010405f405b8066040403d817f02fa040c090401f8bd6007c0ce87fb1f6e0364335825b0d0a20cc3c88ff92619007e02d8101291617ac02e87fb1f6e000433581b1003e060404c80c50221017602d81150202522c2f5805d003e060404c801d022217ac03d817f02fa0644081943f0332076c00082831989017623a8115291637a418a842909521f8441d86850cd64fea02dd48b0bd6037c394948d033a06c202cc04b00f5014e07780ed01ce0efc0db83e680a30ee41a68a8502f239e468783cf03960b241f1807b11ea22741d7828f0326030ca118631028d00d60c481a4802b05e400a402380960684261401580b20054002802102e6008c08e827d0215008e109904101f900863678172802b001409e8151002a009c01a8e3b0f66000200ac00502a204f436680e30069001602f802104de016c60e802300a6152c143908300be01442a68021029600140b3801500e5014e2a5802300b612c425e84290a9a307401080050a16018480a912500a61b3c02e40619e06008a029c03300a6452a02ec16301c1016e011854b09e5014e131815c80a3162c040402380461534010864a809f17d487640238a9a001402d40218a9a00141c880230042152c7ec91148047153400283910a9a008401180390a1614cc303844d0a963f64279800522d2012677381771bae029c0c281412089008e2a680210a963f642798005004618349188039072205dc017c53f00d5008e2a6802f0046387a017c54d004205f43678fd900be04c47f980fe804710a42a6817d0d9e05a40d3924a804315340028021088e008c1c88061294e4332011c023005e1dd42a6850b1ff61922017c0210a9a008c02e850b00be056402840218a9a152c279850b005e056402f802300ba008402790cc805f014c011c54d169e152c011854d0a5e001428584f3004240940178ffb0002017c044888902be050c0de402f8a621ab430940238a5e0efc03b40218a9a00141c840158d9e03da007c66d004d00162a68015000a142c01c8021001e008c02a854b088a426401780f90bd20214057851104da04640a2811f04ba404a017c0270d9a00043248df100fe032c986400f802a0014285800f1611008e002850b0042003c70f801480430054285844d017a00542268023000a142c01080b10bd601245848fef01423c8c324817d089645f44988b9c8043152c0108005005d02c600a844d0162017470f40b1800a008416c80270a96005422680230072142c7ec853309e605f40d580b10bd23e4430981bb1d4e2c341ba81f911a102c6324815680a3013c08240158a9a0052017cd0f039604bc06482d4802b00540198039000a05f4367858510ba201c01780511e0e046a028c02f0b1a05f4367883d22fe00e42c5805102f63a42017c58d000a162c017812680a31b3c05885f511a900be094826302fa1b3c2fa914a802b1534002854b00a203cc017814b027e152c00a803912be164c0b186cf252a20f4400917f23360b0209fc00500b100be2a6854b000a00cc2858533007210a40df8137023604fc0bc81130da21bd48c48801106600ba09fc039024e04fc78388c5100506fe2858533085200cc1319371102e1e641ad869b179506f62798e608207040c0aa810e837704c407f8e250229055e01384f3211643e423d8156837311942c4823723b240cc45940518c9613cc028826f206906de116829e82f31d7c1c8817907aa06da04fc09f1c1906de47a809d005a0cf419f8dbf174106ce6cd822a835306bc1de81b300ae0c2c06085a7035106ce0d7830b077a015c2d2895f005206a20d8cde901b106a605180d3230e257c36f86e307ba06a49ec81611d2a3ba42ac8ee509ce01f20d7c1b101ba06ba0d8c03303620004051831e836300042ee80a301fe034c2a580fb0a022c4a0d7c0a3006600040288778834f11ec01341958136149a095c1750f0500d601a812a8147152c051854f027105ee0a7812881c305f4070415d827e0572018c1a1009629ac0d380e10062504a067c67b032a1b7a03ec0cf22f9001e0bd8163000d009603e802480ff01fc01241ad8aaa16420d5c5550941))) (q (ReplayFast.packedGroup 6 0x493a013c00100060094364826f00d23402004c00100061b4410183b70d9e1b24013800926de17ac68f892f032e01d2004c0ad0d9a00149278a090012278a013c00100061b44101838f1d0500960008003071e1b2411580a302aa054c0568025004e0ef40168015033e00bc4e98234806319b439b402f804e00b4054822b02a6052c7e8800100061b249cd83bd0c2a183c12d826b0d5a17b47c68203270e2a544bd83f301c900b601680250456054c05680050146055401f89d910e2277c21c818d100220cc0e2402d8456054c0518155005a297c456802f040623ec97486ff10020712017c22b0146054c52f80251486009c054805d0a024174531402d845600140a9802502ea08ac0a980ad04c23e34101802508f20cd401640278456054c0518001000602b41c78027067221740719189100e28544198ade804f2ba450240258456054c0568025004e3b3c008c001000a000c1c780110619009e056800500d23e34101809d004d00961158153015a00140158025004f1d2c4ef40258002000c1c7801f04b63e347418202804724bc4748006803f000400186c9058900560008003071e001405d400f8002000c36480c7004d00361b480c08017000400186c9000a13cc227847f21d9000e3af800315d2002a001c003000a05843688e5b1991002e00080050ebe153c00180190016003400f800f002a2b2c2f581db007e27740fc807f1acd005601e86f4801f0004002854f0032055400f875f00164f1c3cb87eb0a4613fc0a48429000608f4006800f0136008c83f8315009a17ac00a816f1766036c62c40238002153c002801902aa1d7c00593c70f2e1fac29184ff0f1e1e840a48429000608f400683470d96003c18a85eb002a024c8d184f30e920bdc035400f8002153c0028019047a0524214803d0136315c01181a10096033c007401f800200342a780050ebe002c001801914ea08f40a4816d01362c82006c0010a9e000c0068025159d003600680250002153c0018a74801b000400f83bd0a9e1d7c00580031e1e009456588db20fe01342e38bc700190096000801f077a153c002875f001600640aa823d278e01643cb801b0fd6100429183c307b213fc3bd81650069007e000854f000a1d7c00580030032007c012907f005e2a045c48ae7170e05543ff8f7100622d2a017c0010006153c002875f0016007c012907f003200bc5678c91167a055471d8bcd1ee200c60b1895e805f00042a780050ebe002c00180190002153c7128b3b14ea19b42f181551b9100965c28c8d1c4a2ce200fc001068e00142a780371da23bdc57340038002000c4a5801a80070efc2038043003e0bec01284f3000500961df80051d79000e1df84070086007c17d808f036a000c6eb8fe31cc200ec37c8f5d000200143658333005d000e00083bf080e010c00f82fb011e100419281b5000a375c7f1806700fe0094365939706664b9c0bf806b025614ec29f8931211a41fc8658f5d161a43140018a4503ee134470282810439007e0008043077e1004002805300ae13cc02d86cb0062113c80386070f5e50441918003057a13cc056801f01660122018c00100a6015c36583bf080e016c02184f308020c94035853f00a200cc128805f006202b202fc00309e60af2028c00109e601ac29f86cb003e01440569411280a419202dc10900a70efc2008407064a467c0218053077e101c0cd8005089e42e423f812b00fe375a029c3bf0802101c02191b5000a014c8b787af0ebe41aa029c0530c260efc203929d0086066c35680b900d5014e365800080a313cc028802f1b3901462798005025642e2021c005008202741df858f01d200ac2008407064a0f0c94e834125123bcc47880531d9a06240a587b70ef601ac101853f006101062a78000807300048218d89000a17a4046911b1b7a14a4141830c80670014634403180020a4c66c86c91be2060c7bf402980021b242a784f30976001a00fc1091b39005e03f8df0800f000482180051d3a38840038e5b0da2005a003c001010600140b08e21000e02947708ef1003e009e03f8d72803f0c4400283391ae628047a381b2800f00040028e9d125e0fe40b080d7004e007c53880f51ee21e3c3d08006803f1b44056801f0f260b02013c00501ae02b40b0800b14de007e10f8eb6802f0c3406b801181c62742007cfbd09e50036548800280030014000400984ba3dcc0b840018002003406e800f1d0a47f42d3918507ba37dc0048681010e06ba006c0390022054c00080d10456009c367816c800f058c0068006802b012c2f581a1062a00c426482f50115004601c801900f20474008813900c601e408e83bd0002374c7b2810f0476062473b812520821b3c078401180024964019800102f2043c3688dd31f1a215c0a5825b04c61e84048811c801f00042c38080801b104437140018022003c00286d1000200cc3a580fb001a003a000c005001e0004006813280031d1c0008005001e1b442dd88570f421fbc00a866b0dc21b7c1e1859302c632f40d682af246a4f6c00b8027105a04d200aca93001d004600780050022003408e4011801e001403c800d808600e2000c001001a0ef48c380570146034c0078e85078649043bd8797031e1fac094806301364e72006c005001e0e4c09680190072054c16087970fd60652000c001004e) (q (ReplayFast.packedGroup 5 0x3e340078b791d062fe2007c00100061b24005800d071e00740048007077e3b34020828304690036003800b077e3b34020800f01560054006400f800a006c57f804115d20062004c00100360014001800700160efc766838f15e2002405486cf1fe6009c5a4400780020024005801b000a010400c8003071e001c008800f175e0c34546802300961b3c72c8213172e3a0c5a4400f800200440038003000a0584004800b00360104364800f029e2ac46a3807f002e00a43a0860f00723632007c011000e00140b08009003601040098ab100461b6402586cf01c6003c53f401380220014004801b0082006410f8e930f2e1cfc03f818680230004004800b00360014020801900060e3c009801f15e1001e004800b0036001402080190022001c009801f94e20cdc74740118002006c002804100321294001816100120e3c1868a8d043e388c660907519a1001e00f80070d9a00448204007800e002400d8005008200645bd83591579001e000800b0082000c3648fef26de17ac0cc8d1f00aa1b3c03a8197000d007e00084a50016001400186c9071e005400f80211d063fbc397809719cd0086000800500061b24005801502c2006c9278c770832009200fc01b000a010400c80090d9a388c55d85e300610026000800b00360014001838f015a284400f8a3d0042002441e8199102229448718015149d008600080050036000c00f8a3d071e2844056800b0d92008412d825d0e5e28045288e19282205fc4398a4e804306d401080010006001400d8f8d04060e3c50880ad00163db47418a008043001400d889b008200643ca87970dfe201c0e2401f80163b3c000800b00060e3c00d8005142202b4020802300961b3c0718a011cfa007a005c02d0016006c0028021149a00bc6c083bd005605844ef800e8043002c1308f8d005e080c010874a805f000400580030d9201fc0179035159a36ca017c00100160014020802d00060e3c36482e504de2154918802b002e420c3a09196805b0004005801b000a010400186c9005a28f4626826109e6005c9189034805b000401680050082000c36484f3089e013a013c0010082000c36484f3004d00b600d80050089009e0388016801701040058005005a035c00d809d00562c040138f8c805b000400d80050006010400c8dd3160202b4364800b013a05845388cd51c45009e00280648047000400186c9004500960008003071e185c044806e8037000401286cf0da200bc0a980270296080c1df817f0316027400d81e6804f0004012802f02a61b3436880030d92001472d924f005a0f5444e8047004d00be34d8699264900b6366800500ba) (ReplayFast.packedGroup 1 0x1400d800b000e0efc7668009001a02a4367800103322c72000c001000e000c364800b001a02a4367801b000a0024071872f04b60efc7668015071e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39009 : (runProg 6 (evenMask 217) (s39009,get4 s39009 0) p39009).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4009 := (m.poolC true [11, 41] [2] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 18] [60] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 36] [60] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6667 := (m.poolC false [36, 51] [60] 0 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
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
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h40 h46 h52 h54 h56 h64 h76 h84 h90 h96 h100 h107 h108 h118 h120 h127
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u32 := (R u96 Z1606 96)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u126 (R u96 Z3294 96) 126) 127)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s39009 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3759,(R (R Z7481 u40 40) u52 52),(R u1 Z4 1)⟩,⟨(R u7 Z723 7),(R Z4774 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R u96 Z1655 96) u128 128),Z5560,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z6891 u28 28),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z162,(R Z3983 u76 76),Z7667,Z162⟩,⟨Z924,Z4930,Z924,Z924⟩,⟨Z1894,Z5819,Z1894,Z1894⟩,⟨(R u127 Z2869 127),Z7045,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4175 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1124 u118 118),(R Z5105 u84 84),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u57 Z2089 57),(R Z6395 u52 52),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3337,Z7160,Z3337,Z3337⟩⟩,⟨⟨Z548,(R Z4491 u100 100),Z548,Z548⟩,⟨Z1381,Z5288,Z1381,Z1381⟩,⟨(R u126 Z2382 126),(R Z6754 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3530,Z7293,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3801,(R Z7524 u28 28),(R u65 Z22 65)⟩,⟨Z776,(R Z4818 u76 76),Z776,Z776⟩,⟨(R u65 Z1701 65),(R Z5661 u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2635 u52 52),Z6911,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4012 u76 76),Z7712,(R u71 (R u65 Z231 65) 71)⟩,⟨Z973,Z4973,Z973,Z973⟩,⟨Z1922,Z5962,Z1922,Z1922⟩,⟨(R u57 Z2947 57),Z7068,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z368 71),Z4239,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1158 71),(R Z5141 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z6547 u28 28),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3385,Z7191,Z3385,Z3385⟩⟩,⟨⟨Z629,Z4575,Z629,Z629⟩,⟨Z1476,(R Z5443 u100 100),Z1476,Z1476⟩,⟨(R u127 Z2430 127),Z6787,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3589,Z7347,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3841,Z7582,(R u1 Z39 1)⟩,⟨(R u1 Z817 1),(R Z4852 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1743,(R Z5694 u100 100),Z1743,Z1743⟩,⟨(R (R Z2713 u100 100) u120 120),(R Z6949 u28 28),(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩⟩,⟨⟨Z288,Z4056,(R (R Z7749 u28 28) u40 40),Z288⟩,⟨Z1047,Z5029,Z1047,Z1047⟩,⟨Z1968,Z6111,Z1968,Z1968⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z7086,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),Z4348,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5179 u84 84),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u107 Z2226 107),(R Z6710 u52 52),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3439,Z7219,Z3439,Z3439⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4680,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u126 Z1546 126),Z5471,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),(R Z6819 u28 28),(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3644,(R Z7406 u40 40),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3878,Z7612,(R u65 Z71 65)⟩,⟨(R u26 Z879 26),(R Z4887 u76 76),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1777,Z5748,Z1777,Z1777⟩,⟨(R (R Z2766 u118 118) u125 125),(R (R Z6996 u28 28) u40 40),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z315 7),Z4108,(R Z7785 u52 52),(R u7 Z315 7)⟩,⟨Z1079,(R Z5062 u84 84),Z1079,Z1079⟩,⟨(R u71 Z2013 71),(R Z6255 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R Z7126 u52 52),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4404,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z5248 u100 100),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R Z2319 u46 46),Z6734,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3495,(R (R Z7255 u28 28) u52 52),Z3495,Z3495⟩⟩,⟨⟨Z696,(R Z4746 u76 76),Z696,Z696⟩,⟨Z1591,(R Z5525 u100 100),Z1591,Z1591⟩,⟨(R u57 Z2515 57),Z6857,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3677,(R Z7447 u28 28),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3763,Z7495,(R u1 Z10 1)⟩,⟨(R u71 Z739 71),(R Z4780 u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1659,Z5567,Z1659,Z1659⟩,⟨Z2590,Z6895,Z2590,Z2590⟩⟩,⟨⟨Z166,(R Z3992 u76 76),(R Z7676 u52 52),Z166⟩,⟨Z938,(R Z4954 u100 100),Z938,Z938⟩,⟨Z1899,Z5830,Z1899,Z1899⟩,⟨(R (R u56 (R (R Z2902 u40 40) u54 54) 56) u64 64),Z7050,(R (R u56 (R (R Z2902 u40 40) u54 54) 56) u64 64),(R (R u56 (R (R Z2902 u40 40) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),Z4195,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1128 u118 118),(R Z5111 u84 84),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u57 Z2102 57),Z6427,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3353,(R (R Z7165 u40 40) u52 52),Z3353,Z3353⟩⟩,⟨⟨Z599,(R Z4508 u100 100),Z599,Z599⟩,⟨(R Z1391 u123 123),Z5294,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R u126 Z2390 126),(R Z6759 u40 40),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3546,Z7300,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3808,Z7533,(R u65 Z27 65)⟩,⟨(R Z783 u32 32),(R Z4822 u76 76),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1712,(R Z5667 u100 100),Z1712,Z1712⟩,⟨Z2645,Z6918,Z2645,Z2645⟩⟩,⟨⟨Z262,(R Z4022 u76 76),(R Z7721 u52 52),Z262⟩,⟨(R (R Z994 u28 28) u52 52),(R Z4994 u100 100),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z6006,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2953 121),(R Z7072 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z387,Z4315,Z387,Z387⟩,⟨(R u71 Z1167 71),(R Z5149 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u108 Z2164 108),Z6578,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3412,Z7195,Z3412,Z3412⟩⟩,⟨⟨Z644,Z4584,Z644,Z644⟩,⟨Z1487,(R Z5449 u100 100),Z1487,Z1487⟩,⟨(R u127 Z2435 127),Z6794,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3595,Z7364,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3860,(R Z7588 u28 28),(R u1 Z43 1)⟩,⟨(R u65 Z843 65),(R Z4860 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1756,Z5709,Z1756,Z1756⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),(R Z6957 u52 52),(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩⟩,⟨⟨Z292,Z4068,(R (R Z7757 u28 28) u52 52),Z292⟩,⟨Z1054,Z5034,Z1054,Z1054⟩,⟨(R Z1975 u118 118),(R Z6131 u28 28),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u108 Z3117 108),Z7096,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z436,Z4363,Z436,Z436⟩,⟨(R u57 (R u26 Z1245 26) 57),Z5212,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R (R u107 Z2241 107) u123 123),Z6716,(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,⟨Z3446,(R Z7225 u52 52),Z3446,Z3446⟩⟩,⟨⟨Z680,Z4704,Z680,Z680⟩,⟨(R (R Z1577 u32 32) u63 63),Z5486,(R (R Z1577 u32 32) u63 63),(R (R Z1577 u32 32) u63 63)⟩,⟨Z2484,Z6833,Z2484,Z2484⟩,⟨Z3651,Z7416,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3918,(R Z7621 u52 52),(R u7 (R u1 Z99 1) 7)⟩,⟨Z897,(R Z4899 u76 76),Z897,Z897⟩,⟨(R Z1791 u43 43),Z5764,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R Z2771 u125 125),(R Z7011 u40 40),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4124 u84 84),(R Z7806 u52 52),(R u71 Z319 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5069 u84 84),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u71 Z2021 71),(R Z6286 u52 52),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3317,(R Z7134 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z493,Z4416,Z493,Z493⟩,⟨Z1358,(R Z5253 u100 100),Z1358,Z1358⟩,⟨Z2326,Z6739,Z2326,Z2326⟩,⟨Z3503,Z7266,Z3503,Z3503⟩⟩,⟨⟨Z702,(R (R Z4753 u76 76) u84 84),Z702,Z702⟩,⟨(R u127 Z1598 127),(R Z5530 u100 100),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u121 Z2535 121),(R Z6869 u40 40),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3712,Z7454,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3778,Z7506,(R u1 Z14 1)⟩,⟨(R u71 Z746 71),(R Z4803 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1674 1),Z5575,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2608 u118 118),Z6900,(R Z2608 u118 118),(R Z2608 u118 118)⟩⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R (R Z4002 u76 76) u100 100),(R Z7691 u28 28),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z956,Z4959,Z956,Z956⟩,⟨Z1905,Z5843,Z1905,Z1905⟩,⟨(R u57 Z2939 57),Z7055,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4212,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1137 7),(R (R Z5130 u84 84) u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2119 121),Z6470,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3372,Z7176,Z3372,Z3372⟩⟩,⟨⟨Z611,Z4539,Z611,Z611⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5308,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2396,(R Z6769 u28 28),Z2396,Z2396⟩,⟨Z3564,Z7314,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3826,(R Z7547 u40 40),(R u65 Z31 65)⟩,⟨(R u96 Z794 96),(R (R Z4841 u76 76) u100 100),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1718,(R Z5681 u100 100),Z1718,Z1718⟩,⟨Z2652,Z6925,Z2652,Z2652⟩⟩,⟨⟨Z267,(R Z4027 u76 76),(R (R Z7736 u28 28) u40 40),Z267⟩,⟨Z1025,Z5002,Z1025,Z1025⟩,⟨Z1951,Z6030,Z1951,Z1951⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),Z7076,(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨(R u1 Z401 1),Z4328,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u71 Z1174 71),(R Z5155 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u108 Z2177 108),(R Z6610 u40 40),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3422,(R Z7200 u52 52),Z3422,Z3422⟩⟩,⟨⟨Z650,Z4635,Z650,Z650⟩,⟨(R Z1497 u125 125),Z5456,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u107 Z2440 107),(R Z6801 u40 40),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3609,(R Z7375 u52 52),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3864,(R (R Z7592 u28 28) u40 40),(R u65 Z63 65)⟩,⟨(R u65 Z851 65),(R Z4864 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1760 u100 100),Z5726,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R Z2740 u54 54),(R Z6966 u40 40),(R Z2740 u54 54),(R Z2740 u54 54)⟩⟩,⟨⟨Z296,Z4084,Z7770,Z296⟩,⟨Z1067,Z5040,Z1067,Z1067⟩,⟨(R u7 Z1992 7),(R Z6151 u40 40),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7102 u40 40),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z453,Z4379,Z453,Z453⟩,⟨(R u121 Z1277 121),Z5220,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2280 108),(R Z6721 u28 28),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3454,Z7240,Z3454,Z3454⟩⟩,⟨⟨Z686,(R Z4734 u76 76),Z686,Z686⟩,⟨(R u96 Z1581 96),Z5494,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u108 Z2491 108),(R Z6840 u28 28),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3661,Z7427,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3973 u76 76),Z7637,(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z913 u84 84),(R Z4911 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R (R Z1839 u40 40) u44 44) u52 52),Z5770,(R (R (R Z1839 u40 40) u44 44) u52 52),(R (R (R Z1839 u40 40) u44 44) u52 52)⟩,⟨(R u56 Z2831 56),(R Z7025 u52 52),(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4136 u84 84),(R Z7817 u52 52),(R u71 Z324 71)⟩,⟨Z1105,(R Z5092 u84 84),Z1105,Z1105⟩,⟨Z2071,Z6327,Z2071,Z2071⟩,⟨Z3321,(R Z7143 u52 52),Z3321,Z3321⟩⟩,⟨⟨(R Z515 u43 43),(R Z4475 u100 100),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1368,Z5266,Z1368,Z1368⟩,⟨Z2336,Z6745,Z2336,Z2336⟩,⟨Z3512,Z7272,Z3512,Z3512⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4758 u76 76) u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u96 Z1637 96),Z5540,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u121 Z2544 121),(R (R Z6876 u40 40) u52 52),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3735,(R Z7463 u40 40),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3784,Z7515,(R u1 Z18 1)⟩,⟨Z754,(R Z4811 u76 76),Z754,Z754⟩,⟨(R u65 Z1694 65),(R Z5655 u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2629,Z6905,Z2629,Z2629⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4007 u76 76),Z7699,(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z967 u84 84),(R Z4967 u100 100),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1914,Z5858,Z1914,Z1914⟩,⟨(R u57 Z2943 57),Z7061,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z364 71),Z4224,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1145 7),(R (R Z5134 u84 84) u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2126 121),(R Z6526 u52 52),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3378,Z7182,Z3378,Z3378⟩⟩,⟨⟨Z621,Z4560,Z621,Z621⟩,⟨(R Z1469 u30 30),Z5424,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R Z2426 u43 43) u63 63),Z6780,(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,⟨Z3570,Z7326,Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z35,Z3830,(R Z7568 u28 28),Z35⟩,⟨(R u96 Z804 96),(R (R Z4845 u76 76) u100 100),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1729,(R Z5687 u100 100),Z1729,Z1729⟩,⟨(R Z2661 u123 123),Z6938,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨Z271,(R Z4043 u76 76),(R (R Z7743 u28 28) u40 40),Z271⟩,⟨Z1038,Z5015,Z1038,Z1038⟩,⟨Z1957,Z6074,Z1957,Z1957⟩,⟨(R u57 Z3020 57),Z7082,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4340,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u56 Z1195 56),(R Z5172 u84 84),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u108 (R u107 Z2219 107) 108),(R Z6667 u52 52),(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨Z3428,Z7209,Z3428,Z3428⟩⟩,⟨⟨Z654,Z4652,Z654,Z654⟩,⟨(R u126 Z1535 126),Z5465,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u127 (R u107 Z2446 107) 127),Z6812,(R u127 (R u107 Z2446 107) 127),(R u127 (R u107 Z2446 107) 127)⟩,⟨Z3620,Z7385,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3874,Z7599,(R u65 Z67 65)⟩,⟨Z859,(R Z4878 u76 76),Z859,Z859⟩,⟨(R Z1764 u100 100),Z5733,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2745,Z6986,Z2745,Z2745⟩⟩,⟨⟨(R u7 Z304 7),Z4095,Z7776,(R u7 Z304 7)⟩,⟨Z1074,Z5052,Z1074,Z1074⟩,⟨(R u7 Z1997 7),Z6202,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3209 126),Z7112,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z473,Z4392,Z473,Z473⟩,⟨(R (R (R u26 Z1309 26) u28 28) u30 30),Z5229,(R (R (R u26 Z1309 26) u28 28) u30 30),(R (R (R u26 Z1309 26) u28 28) u30 30)⟩,⟨Z2310,(R Z6726 u40 40),Z2310,Z2310⟩,⟨Z3470,(R Z7250 u28 28),Z3470,Z3470⟩⟩,⟨⟨Z691,(R Z4740 u76 76),Z691,Z691⟩,⟨(R u127 (R u96 Z1586 96) 127),Z5504,(R u127 (R u96 Z1586 96) 127),(R u127 (R u96 Z1586 96) 127)⟩,⟨(R Z2504 u128 128),(R Z6845 u28 28),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3670,Z7438,Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z156,(R (R Z3978 u76 76) u84 84),(R (R Z7650 u28 28) u52 52),Z156⟩,⟨Z917,(R Z4917 u84 84),Z917,Z917⟩,⟨Z1876,Z5781,Z1876,Z1876⟩,⟨Z2864,Z7039,Z2864,Z2864⟩⟩,⟨⟨(R u71 Z328 71),(R Z4160 u84 84),(R (R Z7835 u40 40) u52 52),(R u71 Z328 71)⟩,⟨Z1113,(R Z5098 u84 84),Z1113,Z1113⟩,⟨(R Z2080 u120 120),Z6370,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3325,Z7152,Z3325,Z3325⟩⟩,⟨⟨(R u107 Z535 107),(R Z4486 u100 100),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1373,Z5272,Z1373,Z1373⟩,⟨(R Z2346 u125 125),Z6750,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3522,Z7280,Z3522,Z3522⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4763 u76 76) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u96 Z1644 96),Z5546,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u121 Z2551 121),Z6887,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3741,(R Z7469 u40 40),Z3741,Z3741⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3760,Z7490,(R u1 Z5 1)⟩,⟨(R u7 Z725 7),(R Z4776 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R u96 Z1656 96) u128 128),Z5562,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6892,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨Z163,(R Z3984 u76 76),(R Z7668 u40 40),Z163⟩,⟨Z926,Z4931,Z926,Z926⟩,⟨Z1895,Z5821,Z1895,Z1895⟩,⟨(R Z2874 u120 120),Z7046,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4182 u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1125 u118 118),(R Z5107 u84 84),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u57 Z2091 57),(R Z6410 u28 28),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3339,(R Z7161 u52 52),Z3339,Z3339⟩⟩,⟨⟨Z551,(R Z4492 u100 100),Z551,Z551⟩,⟨Z1384,Z5290,Z1384,Z1384⟩,⟨(R u126 Z2384 126),Z6756,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3531,Z7295,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3803,(R Z7525 u28 28),(R u65 Z23 65)⟩,⟨(R Z779 u32 32),(R Z4819 u76 76),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u65 Z1703 65),(R Z5664 u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2640,(R Z6912 u40 40),Z2640,Z2640⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4018 u76 76),(R Z7713 u40 40),(R u71 (R u65 Z232 65) 71)⟩,⟨Z976,Z4977,Z976,Z976⟩,⟨Z1923,Z5970,Z1923,Z1923⟩,⟨(R (R u57 Z2948 57) u58 58),Z7069,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u71 Z369 71),Z4245,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1161 71),(R Z5142 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R Z6551 u28 28) u40 40),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3386,(R Z7192 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z631,Z4576,Z631,Z631⟩,⟨Z1481,(R Z5444 u100 100),Z1481,Z1481⟩,⟨Z2431,(R Z6788 u40 40),Z2431,Z2431⟩,⟨Z3591,(R Z7356 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3854,(R Z7583 u40 40),(R u1 Z40 1)⟩,⟨(R u1 Z819 1),(R Z4853 u76 76),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1744,(R Z5696 u100 100),Z1744,Z1744⟩,⟨(R (R Z2714 u84 84) u120 120),Z6951,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨Z289,Z4063,(R (R Z7752 u28 28) u52 52),Z289⟩,⟨Z1049,Z5030,Z1049,Z1049⟩,⟨(R Z1971 u118 118),Z6114,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7089,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),Z4354,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1235,(R Z5181 u84 84),Z1235,Z1235⟩,⟨(R u107 Z2228 107),Z6713,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3441,Z7220,Z3441,Z3441⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4687,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1553,Z5481,Z1553,Z1553⟩,⟨(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),Z6823,(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64)⟩,⟨Z3645,(R Z7409 u52 52),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z87,Z3879,(R Z7613 u40 40),Z87⟩,⟨(R u26 Z882 26),(R Z4890 u76 76),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R Z1787 u43 43),Z5761,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R (R Z2767 u118 118) u125 125),(R (R Z6999 u28 28) u52 52),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z316 7),Z4114,(R Z7798 u40 40),(R u7 Z316 7)⟩,⟨Z1082,(R Z5063 u84 84),Z1082,Z1082⟩,⟨(R u71 Z2016 71),Z6266,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R Z7130 u28 28),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4407,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1341,(R Z5250 u100 100),Z1341,Z1341⟩,⟨(R Z2320 u46 46),Z6735,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3498,Z7259,Z3498,Z3498⟩⟩,⟨⟨Z699,(R Z4747 u76 76),Z699,Z699⟩,⟨(R u127 Z1592 127),(R Z5526 u100 100),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u57 Z2518 57),(R Z6858 u40 40),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3707,(R (R Z7448 u28 28) u40 40),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3764,(R Z7496 u40 40),(R u1 Z11 1)⟩,⟨(R u71 Z740 71),(R Z4782 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1663 1),Z5568,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2596,(R Z6896 u40 40),Z2596,Z2596⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R Z3994 u76 76),(R (R Z7680 u40 40) u52 52),(R (R Z188 u76 76) u84 84)⟩,⟨Z940,Z4955,Z940,Z940⟩,⟨Z1900,Z5833,Z1900,Z1900⟩,⟨(R (R u56 (R (R Z2903 u40 40) u52 52) 56) u64 64),(R Z7051 u52 52),(R (R u56 (R (R Z2903 u40 40) u52 52) 56) u64 64),(R (R u56 (R (R Z2903 u40 40) u52 52) 56) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),Z4196,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1129,(R Z5113 u84 84),Z1129,Z1129⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6442 u52 52),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3355,(R Z7170 u52 52),Z3355,Z3355⟩⟩,⟨⟨Z602,Z4515,Z602,Z602⟩,⟨(R Z1392 u123 123),Z5296,(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R u126 Z2391 126),Z6761,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3547,Z7301,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3809,Z7540,(R u65 Z28 65)⟩,⟨(R Z784 u32 32),(R Z4824 u76 76),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1713,(R Z5668 u100 100),Z1713,Z1713⟩,⟨Z2646,Z6920,Z2646,Z2646⟩⟩,⟨⟨Z263,(R Z4023 u76 76),Z7722,Z263⟩,⟨(R (R Z995 u28 28) u52 52),(R Z4996 u100 100),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z6007,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2961 121),Z7073,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4316,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1169 71),(R Z5150 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u108 Z2166 108),Z6579,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3413,Z7196,Z3413,Z3413⟩⟩,⟨⟨Z646,Z4623,Z646,Z646⟩,⟨Z1490,(R Z5450 u100 100),Z1490,Z1490⟩,⟨(R u127 Z2437 127),Z6795,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3596,Z7370,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3861,(R Z7589 u28 28),(R u1 Z44 1)⟩,⟨(R u65 Z845 65),(R Z4861 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1757,Z5710,Z1757,Z1757⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),(R Z6961 u28 28),(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩⟩,⟨⟨Z293,(R Z4074 u100 100),(R (R Z7760 u28 28) u40 40),Z293⟩,⟨Z1056,Z5036,Z1056,Z1056⟩,⟨(R Z1976 u118 118),Z6138,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R (R Z3119 u123 123) u128 128),(R Z7097 u28 28),(R (R Z3119 u123 123) u128 128),(R (R Z3119 u123 123) u128 128)⟩⟩,⟨⟨Z440,Z4364,Z440,Z440⟩,⟨(R u57 Z1248 57),Z5215,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 (R u107 Z2269 107) 108),Z6717,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨Z3447,Z7227,Z3447,Z3447⟩⟩,⟨⟨Z682,Z4715,Z682,Z682⟩,⟨(R (R Z1578 u32 32) u63 63),Z5488,(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,⟨(R u108 Z2485 108),(R Z6834 u40 40),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3653,Z7417,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3927 u100 100),Z7622,(R u7 (R u1 Z100 1) 7)⟩,⟨Z909,(R Z4904 u84 84),Z909,Z909⟩,⟨(R u107 Z1805 107),Z5766,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2825,Z7016,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z320 71),(R Z4130 u84 84),(R Z7809 u40 40),(R u71 Z320 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5071 u84 84),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2022 71),Z6294,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3318,(R (R Z7135 u28 28) u52 52),Z3318,Z3318⟩⟩,⟨⟨Z496,(R Z4470 u100 100),Z496,Z496⟩,⟨Z1359,(R Z5256 u100 100),Z1359,Z1359⟩,⟨Z2330,Z6741,Z2330,Z2330⟩,⟨Z3505,(R Z7267 u40 40),Z3505,Z3505⟩⟩,⟨⟨Z703,(R (R Z4754 u76 76) u84 84),Z703,Z703⟩,⟨(R u96 Z1633 96),Z5532,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R u121 Z2538 121),Z6871,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3713,Z7455,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3780,(R Z7507 u40 40),(R u1 Z15 1)⟩,⟨(R u71 Z748 71),(R Z4805 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1675 1),Z5579,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2611 u118 118),Z6902,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R (R Z4003 u76 76) u100 100),(R (R Z7692 u28 28) u40 40),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨Z958,Z4960,Z958,Z958⟩,⟨Z1908,Z5845,Z1908,Z1908⟩,⟨(R u57 Z2940 57),Z7056,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4215,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1139 7),(R (R Z5131 u84 84) u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6471,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3373,(R Z7178 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z615,Z4547,Z615,Z615⟩,⟨Z1447,(R Z5419 u100 100),Z1447,Z1447⟩,⟨Z2401,Z6772,Z2401,Z2401⟩,⟨Z3566,(R Z7318 u52 52),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3827,(R Z7552 u40 40),(R u65 Z32 65)⟩,⟨(R u96 Z798 96),(R (R Z4842 u76 76) u100 100),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1723,(R Z5682 u100 100),Z1723,Z1723⟩,⟨Z2655,Z6926,Z2655,Z2655⟩⟩,⟨⟨Z268,(R Z4030 u76 76),(R (R Z7739 u28 28) u52 52),Z268⟩,⟨Z1028,Z5010,Z1028,Z1028⟩,⟨Z1952,Z6031,Z1952,Z1952⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7077 u40 40),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u1 Z402 1),Z4331,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u71 Z1175 71),(R Z5165 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2187,(R Z6622 u52 52),Z2187,Z2187⟩,⟨Z3424,Z7202,Z3424,Z3424⟩⟩,⟨⟨Z651,Z4636,Z651,Z651⟩,⟨(R Z1498 u125 125),Z5457,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u127 Z2441 127),(R Z6804 u52 52),(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3610,Z7377,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3866,(R Z7594 u28 28),(R u65 Z64 65)⟩,⟨(R u65 Z853 65),(R Z4866 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1761 u100 100),Z5727,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R Z2741 u54 54),Z6976,(R Z2741 u54 54),(R Z2741 u54 54)⟩⟩,⟨⟨Z297,Z4091,(R Z7771 u40 40),Z297⟩,⟨Z1070,Z5043,Z1070,Z1070⟩,⟨(R u7 Z1993 7),(R Z6162 u52 52),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) 62) u64 64),Z7104,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u26 Z456 26),Z4383,(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R u121 Z1279 121),(R Z5223 u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),Z6723,(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨Z3456,Z7242,Z3456,Z3456⟩⟩,⟨⟨Z687,(R Z4736 u76 76),Z687,Z687⟩,⟨(R u96 Z1582 96),Z5495,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u108 Z2493 108),(R Z6841 u28 28),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3663,Z7428,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3974 u76 76),(R Z7641 u52 52),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4913 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R (R Z1844 u40 40) u44 44) u52 52),Z5772,(R (R (R Z1844 u40 40) u44 44) u52 52),(R (R (R Z1844 u40 40) u44 44) u52 52)⟩,⟨Z2838,(R (R Z7029 u40 40) u52 52),Z2838,Z2838⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4142 u84 84) u100 100),(R Z7818 u40 40),(R u71 Z325 71)⟩,⟨Z1107,(R Z5094 u84 84),Z1107,Z1107⟩,⟨(R (R Z2077 u100 100) u120 120),(R Z6342 u52 52),(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨Z3322,(R Z7147 u40 40),Z3322,Z3322⟩⟩,⟨⟨(R Z518 u43 43),(R Z4482 u100 100),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1369,Z5269,Z1369,Z1369⟩,⟨(R Z2342 u125 125),(R Z6746 u52 52),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3517,(R Z7273 u40 40),Z3517,Z3517⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4760 u76 76) u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u96 Z1638 96),Z5543,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u121 Z2547 121),Z6884,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3737,Z7465,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3786,Z7516,(R u65 Z19 65)⟩,⟨Z758,(R (R Z4814 u76 76) u100 100),Z758,Z758⟩,⟨(R u65 Z1695 65),(R Z5657 u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2630,Z6906,Z2630,Z2630⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4009 u76 76),Z7706,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z968 u84 84),Z4969,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1919,Z5864,Z1919,Z1919⟩,⟨(R u57 Z2944 57),Z7062,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z365 71),Z4227,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1146 7),(R (R Z5136 u84 84) u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2128 121),(R Z6538 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3380,(R Z7183 u40 40),Z3380,Z3380⟩⟩,⟨⟨Z623,Z4564,Z623,Z623⟩,⟨(R Z1470 u30 30),Z5425,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2427 u43 43) u63 63),Z6782,(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,⟨Z3572,(R Z7333 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3831,Z7572,(R u1 Z36 1)⟩,⟨(R Z806 u76 76),(R (R Z4847 u76 76) u100 100),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1730,(R Z5689 u100 100),Z1730,Z1730⟩,⟨(R Z2663 u123 123),Z6939,(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨Z272,(R Z4044 u76 76),(R (R Z7746 u28 28) u52 52),Z272⟩,⟨Z1041,Z5016,Z1041,Z1041⟩,⟨Z1961,Z6078,Z1961,Z1961⟩,⟨(R u57 Z3022 57),Z7083,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4343,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1203 u32 32),(R Z5173 u84 84),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u108 (R u107 Z2220 107) 108),(R (R Z6682 u40 40) u52 52),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨Z3430,(R Z7210 u40 40),Z3430,Z3430⟩⟩,⟨⟨Z657,Z4666,Z657,Z657⟩,⟨(R u126 Z1536 126),Z5466,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2454,(R Z6813 u40 40),Z2454,Z2454⟩,⟨Z3633,Z7398,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3875,Z7606,(R u65 Z68 65)⟩,⟨Z864,(R Z4879 u76 76),Z864,Z864⟩,⟨Z1766,Z5736,Z1766,Z1766⟩,⟨Z2757,(R Z6990 u52 52),Z2757,Z2757⟩⟩,⟨⟨(R u7 Z305 7),Z4096,(R Z7777 u40 40),(R u7 Z305 7)⟩,⟨Z1075,(R Z5058 u84 84),Z1075,Z1075⟩,⟨(R u71 Z2007 71),Z6210,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),Z7121,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨Z484,Z4396,Z484,Z484⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z5231,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2313,Z6731,Z2313,Z2313⟩,⟨Z3471,(R Z7251 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z692,(R Z4743 u76 76),Z692,Z692⟩,⟨(R u127 (R u96 Z1588 96) 127),(R Z5521 u100 100),(R u127 (R u96 Z1588 96) 127),(R u127 (R u96 Z1588 96) 127)⟩,⟨Z2507,(R (R Z6846 u28 28) u52 52),Z2507,Z2507⟩,⟨Z3671,(R Z7439 u40 40),Z3671,Z3671⟩⟩⟩,⟨⟨⟨Z158,(R (R Z3979 u76 76) u84 84),Z7654,Z158⟩,⟨Z918,(R Z4919 u84 84),Z918,Z918⟩,⟨Z1879,Z5784,Z1879,Z1879⟩,⟨(R u127 Z2865 127),Z7040,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4162 u84 84),(R (R Z7848 u40 40) u52 52),(R u71 Z329 71)⟩,⟨Z1114,(R Z5100 u84 84),Z1114,Z1114⟩,⟨(R (R Z2081 u100 100) u120 120),Z6374,(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨Z3326,(R Z7153 u40 40),Z3326,Z3326⟩⟩,⟨⟨(R u107 Z538 107),(R Z4488 u100 100),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1375,Z5273,Z1375,Z1375⟩,⟨(R Z2347 u125 125),Z6751,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3524,(R Z7281 u52 52),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4764 u76 76) u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u96 Z1646 96),Z5547,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2556,Z6888,Z2556,Z2556⟩,⟨Z3754,(R Z7474 u40 40),Z3754,Z3754⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3761,(R Z7491 u28 28),(R u1 Z6 1)⟩,⟨(R u71 Z733 71),(R Z4777 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R u96 Z1657 96) u128 128),Z5564,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6893,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z164,(R Z3990 u76 76),(R Z7673 u40 40),Z164⟩,⟨Z930,Z4933,Z930,Z930⟩,⟨Z1897,Z5824,Z1897,Z1897⟩,⟨(R (R u56 (R (R (R Z2899 u40 40) u52 52) u54 54) 56) u64 64),Z7047,(R (R u56 (R (R (R Z2899 u40 40) u52 52) u54 54) 56) u64 64),(R (R u56 (R (R (R Z2899 u40 40) u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨Z334,(R Z4183 u84 84),Z334,Z334⟩,⟨(R Z1126 u118 118),(R Z5108 u84 84),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u57 Z2093 57),(R Z6411 u28 28),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3351,Z7162,Z3351,Z3351⟩⟩,⟨⟨Z557,(R Z4494 u100 100),Z557,Z557⟩,⟨(R Z1389 u123 123),Z5292,(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R u126 Z2386 126),Z6757,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3533,(R Z7297 u28 28),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3805,(R (R Z7526 u28 28) u40 40),(R u65 Z25 65)⟩,⟨Z780,(R Z4820 u76 76),Z780,Z780⟩,⟨(R u65 Z1704 65),(R Z5665 u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2642,Z6914,Z2642,Z2642⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4019 u76 76),(R Z7718 u40 40),(R u71 (R u65 Z233 65) 71)⟩,⟨Z982,(R Z4991 u100 100),Z982,Z982⟩,⟨Z1924,(R Z5990 u28 28),Z1924,Z1924⟩,⟨(R u121 Z2951 121),Z7070,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z370 71),Z4247,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1163 71),(R Z5144 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z6562 u28 28) u52 52),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3388,Z7193,Z3388,Z3388⟩⟩,⟨⟨Z632,Z4582,Z632,Z632⟩,⟨Z1484,(R Z5446 u100 100),Z1484,Z1484⟩,⟨(R u107 Z2432 107),Z6790,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3593,(R (R Z7357 u28 28) u40 40),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3858,(R Z7586 u52 52),(R u1 Z41 1)⟩,⟨(R u1 Z823 1),(R Z4854 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1746,(R Z5698 u100 100),Z1746,Z1746⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),Z6953,(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩⟩,⟨⟨Z290,Z4064,(R (R Z7754 u28 28) u40 40),Z290⟩,⟨Z1051,Z5031,Z1051,Z1051⟩,⟨(R Z1973 u118 118),Z6119,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z7090 u40 40),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),Z4355,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5185 u84 84),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u107 Z2230 107),Z6714,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3443,Z7221,Z3443,Z3443⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4688,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1574 u32 32),Z5482,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u108 Z2481 108),(R Z6829 u28 28),(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3647,(R Z7413 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z88,Z3881,(R Z7618 u40 40),Z88⟩,⟨(R u26 Z884 26),(R Z4892 u76 76),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z1788,Z5762,Z1788,Z1788⟩,⟨(R (R Z2769 u118 118) u125 125),Z7003,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z317 7),Z4115,(R Z7801 u52 52),(R u7 Z317 7)⟩,⟨Z1088,(R Z5065 u84 84),Z1088,Z1088⟩,⟨(R u71 Z2018 71),Z6270,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),(R Z7131 u28 28),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨(R Z491 u90 90),Z4408,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1352,(R Z5251 u100 100),Z1352,Z1352⟩,⟨Z2323,Z6737,Z2323,Z2323⟩,⟨Z3500,Z7262,Z3500,Z3500⟩⟩,⟨⟨Z700,(R Z4749 u76 76),Z700,Z700⟩,⟨(R u127 Z1594 127),(R Z5527 u100 100),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u57 Z2521 57),Z6863,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3708,(R Z7450 u28 28),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3775,(R Z7499 u52 52),(R u1 Z12 1)⟩,⟨(R u71 Z742 71),(R Z4799 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1666 1),Z5570,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2602,Z6898,Z2602,Z2602⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R Z3995 u76 76),(R Z7688 u28 28),(R (R Z189 u76 76) u100 100)⟩,⟨Z942,Z4956,Z942,Z942⟩,⟨Z1902,Z5839,Z1902,Z1902⟩,⟨(R (R u56 (R (R (R Z2904 u40 40) u52 52) u54 54) 56) u64 64),Z7053,(R (R u56 (R (R (R Z2904 u40 40) u52 52) u54 54) 56) u64 64),(R (R u56 (R (R (R Z2904 u40 40) u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),Z4199,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1132 7),(R (R Z5127 u84 84) u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2115 121),(R Z6443 u52 52),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3357,Z7173,Z3357,Z3357⟩⟩,⟨⟨Z606,Z4523,Z606,Z606⟩,⟨(R Z1393 u123 123),Z5301,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R u126 Z2393 126),(R Z6762 u52 52),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3550,(R Z7310 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3823,(R Z7541 u40 40),(R u65 Z29 65)⟩,⟨(R u96 Z787 96),(R (R Z4838 u76 76) u100 100),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨Z1714,(R Z5670 u100 100),Z1714,Z1714⟩,⟨Z2649,(R Z6922 u28 28),Z2649,Z2649⟩⟩,⟨⟨Z265,(R Z4025 u76 76),(R (R Z7725 u40 40) u52 52),Z265⟩,⟨(R (R Z996 u28 28) u52 52),(R Z4997 u100 100),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6010 u40 40),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2962 121),Z7074,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4322 u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1171 71),(R Z5151 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u108 Z2173 108),(R Z6594 u52 52),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3415,(R Z7197 u40 40),Z3415,Z3415⟩⟩,⟨⟨Z647,Z4624,Z647,Z647⟩,⟨(R Z1495 u125 125),(R Z5452 u100 100),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u107 Z2438 107),(R Z6796 u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3606,Z7371,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3862,(R Z7590 u28 28),(R u1 Z45 1)⟩,⟨(R u65 Z847 65),(R Z4862 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1758,Z5711,Z1758,Z1758⟩,⟨Z2719,Z6964,Z2719,Z2719⟩⟩,⟨⟨Z294,Z4082,(R (R (R Z7761 u28 28) u40 40) u52 52),Z294⟩,⟨Z1058,Z5037,Z1058,Z1058⟩,⟨Z1977,Z6142,Z1977,Z1977⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7100,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u26 Z446 26),(R Z4374 u100 100),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨(R u121 Z1274 121),Z5216,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u108 (R u107 Z2271 107) 108),Z6719,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3451,Z7232,Z3451,Z3451⟩⟩,⟨⟨Z683,Z4716,Z683,Z683⟩,⟨(R Z1579 u63 63),Z5490,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u108 Z2487 108),(R Z6837 u52 52),(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3656,(R Z7418 u40 40),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3931,(R (R Z7625 u40 40) u52 52),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4906 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1814 u100 100),Z5768,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u56 Z2826 56),(R Z7017 u40 40),(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4131 u84 84),(R (R Z7810 u40 40) u52 52),(R u71 Z321 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5088 u84 84),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u71 Z2023 71),Z6322,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3319,Z7138,Z3319,Z3319⟩⟩,⟨⟨Z499,(R Z4472 u100 100),Z499,Z499⟩,⟨(R Z1363 u28 28),Z5258,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2332,Z6742,Z2332,Z2332⟩,⟨Z3506,Z7269,Z3506,Z3506⟩⟩,⟨⟨Z704,(R (R (R Z4756 u76 76) u84 84) u100 100),Z704,Z704⟩,⟨(R u96 Z1634 96),Z5534,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u121 Z2541 121),(R Z6872 u52 52),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3715,Z7461,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3782,(R Z7510 u52 52),(R u1 Z16 1)⟩,⟨(R u71 Z749 71),(R Z4806 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1689 65),Z5582,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2612 u118 118),Z6903,(R Z2612 u118 118),(R Z2612 u118 118)⟩⟩,⟨⟨Z194,(R (R Z4004 u76 76) u100 100),(R (R Z7695 u28 28) u52 52),Z194⟩,⟨(R Z964 u84 84),Z4962,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1909,Z5848,Z1909,Z1909⟩,⟨(R u57 Z2941 57),(R Z7058 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z362 71),Z4216,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1141 7),(R (R Z5132 u84 84) u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6486 u52 52),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3375,Z7180,Z3375,Z3375⟩⟩,⟨⟨Z618,Z4548,Z618,Z618⟩,⟨Z1461,Z5420,Z1461,Z1461⟩,⟨Z2403,Z6773,Z2403,Z2403⟩,⟨Z3568,(R Z7322 u28 28),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3828,(R (R Z7559 u40 40) u52 52),(R u65 Z33 65)⟩,⟨Z799,(R (R Z4843 u76 76) u100 100),Z799,Z799⟩,⟨Z1724,(R Z5683 u100 100),Z1724,Z1724⟩,⟨Z2658,Z6934,Z2658,Z2658⟩⟩,⟨⟨Z269,(R Z4041 u76 76),(R Z7741 u28 28),Z269⟩,⟨Z1030,Z5013,Z1030,Z1030⟩,⟨Z1954,Z6046,Z1954,Z1954⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7079,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u1 Z405 1),Z4332,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1182,(R Z5168 u84 84),Z1182,Z1182⟩,⟨(R u108 (R u107 Z2216 107) 108),(R Z6646 u52 52),(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨Z3425,Z7203,Z3425,Z3425⟩⟩,⟨⟨Z652,Z4643,Z652,Z652⟩,⟨(R Z1499 u125 125),Z5458,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u127 Z2443 127),(R Z6808 u28 28),(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3611,(R Z7378 u40 40),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3868,(R (R Z7595 u28 28) u52 52),(R u65 Z65 65)⟩,⟨(R u65 Z854 65),(R Z4876 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1762 u100 100),Z5730,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2743 u54 54),(R Z6980 u52 52),(R Z2743 u54 54),(R Z2743 u54 54)⟩⟩,⟨⟨Z298,Z4092,Z7773,Z298⟩,⟨Z1072,Z5045,Z1072,Z1072⟩,⟨(R u7 Z1995 7),(R Z6163 u52 52),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3205 126),(R Z7105 u52 52),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u26 Z459 26),Z4384,(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R u121 Z1280 121),Z5227,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2295,Z6724,Z2295,Z2295⟩,⟨Z3458,(R Z7243 u40 40),Z3458,Z3458⟩⟩,⟨⟨Z689,(R Z4737 u76 76),Z689,Z689⟩,⟨(R u127 (R u96 Z1583 96) 127),Z5497,(R u127 (R u96 Z1583 96) 127),(R u127 (R u96 Z1583 96) 127)⟩,⟨Z2495,(R Z6842 u28 28),Z2495,Z2495⟩,⟨Z3665,Z7436,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3975 u76 76),(R Z7646 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z915 u90 90),(R Z4914 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1871,Z5777,Z1871,Z1871⟩,⟨(R Z2851 u63 63),Z7037,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4150 u84 84),(R (R Z7825 u40 40) u52 52),(R u71 Z326 71)⟩,⟨Z1108,(R Z5096 u84 84),Z1108,Z1108⟩,⟨(R Z2078 u100 100),(R Z6362 u28 28),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3323,Z7149,Z3323,Z3323⟩⟩,⟨⟨(R Z519 u43 43),(R Z4483 u100 100),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1370,Z5270,Z1370,Z1370⟩,⟨(R Z2344 u125 125),Z6748,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3519,Z7275,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4761 u76 76) u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u96 Z1640 96),Z5544,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u121 Z2548 121),Z6885,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3738,(R Z7466 u52 52),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3787,(R Z7517 u40 40),(R u65 Z20 65)⟩,⟨Z765,(R Z4815 u76 76),Z765,Z765⟩,⟨(R u65 Z1698 65),(R Z5658 u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2632,(R Z6907 u28 28),Z2632,Z2632⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4010 u76 76),(R Z7707 u40 40),(R u7 (R u1 Z207 1) 7)⟩,⟨Z969,Z4971,Z969,Z969⟩,⟨Z1920,(R Z5947 u52 52),Z1920,Z1920⟩,⟨(R u57 Z2945 57),(R Z7063 u40 40),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4228,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1148 7),(R Z5138 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2136,(R Z6542 u28 28),Z2136,Z2136⟩,⟨Z3382,Z7188,Z3382,Z3382⟩⟩,⟨⟨Z625,Z4568,Z625,Z625⟩,⟨(R Z1472 u30 30),Z5427,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u107 Z2428 107),(R Z6783 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3574,Z7336,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3833,(R Z7578 u28 28),(R u1 Z37 1)⟩,⟨Z811,(R Z4849 u76 76),Z811,Z811⟩,⟨Z1734,(R Z5691 u100 100),Z1734,Z1734⟩,⟨(R Z2665 u123 123),Z6940,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨Z285,(R Z4051 u84 84),(R Z7747 u28 28),Z285⟩,⟨Z1044,Z5017,Z1044,Z1044⟩,⟨Z1963,Z6079,Z1963,Z1963⟩,⟨(R u57 Z3033 57),Z7084,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4344,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 Z1210 96),(R Z5174 u84 84),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u108 (R u107 Z2222 107) 108),(R (R Z6683 u40 40) u52 52),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨Z3433,(R Z7213 u52 52),Z3433,Z3433⟩⟩,⟨⟨Z663,Z4667,Z663,Z663⟩,⟨(R u126 (R u96 Z1541 96) 126),Z5467,(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),(R Z6816 u52 52),(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64)⟩,⟨Z3641,Z7404,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3876,(R Z7607 u40 40),(R u65 Z69 65)⟩,⟨(R u26 Z875 26),(R Z4881 u76 76),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1768,Z5741,Z1768,Z1768⟩,⟨Z2758,(R Z6994 u28 28),Z2758,Z2758⟩⟩,⟨⟨(R u7 Z306 7),Z4100,(R Z7782 u40 40),(R u7 Z306 7)⟩,⟨Z1076,(R Z5059 u84 84),Z1076,Z1076⟩,⟨(R u71 Z2010 71),(R Z6226 u52 52),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u127 Z3257 127),Z7122,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4399,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z5233,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R Z2316 u46 46),Z6732,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3472,(R (R Z7252 u28 28) u40 40),Z3472,Z3472⟩⟩,⟨⟨Z693,(R Z4744 u76 76),Z693,Z693⟩,⟨(R u127 (R u96 Z1589 96) 127),(R Z5522 u100 100),(R u127 (R u96 Z1589 96) 127),(R u127 (R u96 Z1589 96) 127)⟩,⟨(R u57 Z2509 57),Z6849,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3672,(R Z7445 u28 28),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z160,(R (R Z3980 u76 76) u84 84),Z7661,Z160⟩,⟨Z919,(R Z4925 u100 100),Z919,Z919⟩,⟨Z1885,Z5817,Z1885,Z1885⟩,⟨(R u127 Z2866 127),Z7042,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4163 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1116,(R (R Z5103 u84 84) u100 100),Z1116,Z1116⟩,⟨(R (R Z2082 u100 100) u120 120),Z6379,(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨Z3331,Z7155,Z3331,Z3331⟩⟩,⟨⟨(R Z540 u76 76),(R Z4489 u100 100),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1378,Z5275,Z1378,Z1378⟩,⟨(R u126 Z2377 126),Z6752,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3527,Z7282,Z3527,Z3527⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4766 u76 76) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u96 Z1649 96),Z5549,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2560,Z6889,Z2560,Z2560⟩,⟨Z3756,Z7476,Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3762,Z7494,(R u1 Z7 1)⟩,⟨(R u71 Z736 71),(R Z4778 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R u96 Z1658 96) u128 128),Z5566,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2589,Z6894,Z2589,Z2589⟩⟩,⟨⟨Z165,(R Z3991 u76 76),Z7675,Z165⟩,⟨Z932,Z4935,Z932,Z932⟩,⟨Z1898,Z5826,Z1898,Z1898⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R Z7048 u40 40),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4184 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1127 u118 118),(R Z5109 u84 84),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u57 Z2100 57),Z6426,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3352,(R Z7164 u40 40),Z3352,Z3352⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4506 u100 100),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R Z1390 u123 123),Z5293,(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R u126 Z2388 126),Z6758,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3545,Z7299,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3806,(R (R Z7529 u28 28) u52 52),(R u65 Z26 65)⟩,⟨(R Z782 u32 32),(R Z4821 u76 76),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1706,(R Z5666 u100 100),Z1706,Z1706⟩,⟨Z2643,(R Z6915 u52 52),Z2643,Z2643⟩⟩,⟨⟨Z247,(R Z4020 u76 76),Z7720,Z247⟩,⟨(R (R Z992 u28 28) u52 52),(R Z4992 u100 100),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1931,Z6002,Z1931,Z1931⟩,⟨(R u121 Z2952 121),Z7071,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z386,Z4248,Z386,Z386⟩,⟨(R u71 Z1165 71),(R Z5146 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R Z6563 u28 28) u52 52),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3390,Z7194,Z3390,Z3390⟩⟩,⟨⟨Z635,Z4583,Z635,Z635⟩,⟨Z1485,(R Z5447 u100 100),Z1485,Z1485⟩,⟨(R u127 (R u107 Z2433 107) 127),(R Z6791 u52 52),(R u127 (R u107 Z2433 107) 127),(R u127 (R u107 Z2433 107) 127)⟩,⟨Z3594,(R (R Z7360 u28 28) u52 52),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3859,Z7587,(R u1 Z42 1)⟩,⟨(R u65 Z840 65),(R Z4857 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1755,(R Z5703 u100 100),Z1755,Z1755⟩,⟨(R (R Z2716 u84 84) u100 100),(R Z6954 u40 40),(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩⟩,⟨⟨Z291,Z4067,(R Z7756 u28 28),Z291⟩,⟨Z1053,Z5032,Z1053,Z1053⟩,⟨(R Z1974 u118 118),Z6122,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z7092,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),Z4356,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5188 u84 84),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u107 Z2233 107),Z6715,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3445,(R Z7222 u40 40),Z3445,Z3445⟩⟩,⟨⟨Z679,Z4696,Z679,Z679⟩,⟨(R (R Z1575 u32 32) u63 63),Z5484,(R (R Z1575 u32 32) u63 63),(R (R Z1575 u32 32) u63 63)⟩,⟨Z2482,Z6832,Z2482,Z2482⟩,⟨Z3649,Z7415,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3895 u76 76),Z7620,(R u7 (R u1 Z89 1) 7)⟩,⟨Z887,(R Z4896 u76 76),Z887,Z887⟩,⟨(R Z1790 u43 43),Z5763,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R (R Z2770 u118 118) u125 125),Z7010,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z318 71),Z4116,(R Z7803 u40 40),(R u71 Z318 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5066 u84 84),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u71 Z2019 71),Z6271,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),(R (R Z7132 u28 28) u40 40),(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4415,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1355,(R Z5252 u100 100),Z1355,Z1355⟩,⟨Z2325,(R Z6738 u28 28),Z2325,Z2325⟩,⟨Z3501,Z7265,Z3501,Z3501⟩⟩,⟨⟨Z701,(R (R Z4751 u76 76) u84 84),Z701,Z701⟩,⟨(R u127 Z1595 127),(R Z5528 u100 100),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u57 Z2524 57),(R Z6864 u40 40),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3710,(R (R Z7451 u28 28) u52 52),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3776,(R Z7502 u28 28),(R u1 Z13 1)⟩,⟨(R u71 Z745 71),(R (R Z4801 u76 76) u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1672 1),Z5573,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2607 u118 118),(R Z6899 u52 52),(R Z2607 u118 118),(R Z2607 u118 118)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R Z3996 u76 76),(R Z7689 u28 28),(R (R Z190 u84 84) u100 100)⟩,⟨Z943,Z4958,Z943,Z943⟩,⟨Z1903,Z5841,Z1903,Z1903⟩,⟨(R u57 Z2938 57),Z7054,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4200,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1135 7),(R (R Z5128 u84 84) u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2117 121),(R Z6455 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3359,Z7174,Z3359,Z3359⟩⟩,⟨⟨Z609,Z4528,Z609,Z609⟩,⟨(R u96 Z1427 96),Z5305,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u126 Z2394 126),Z6764,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3563,Z7313,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3824,Z7546,(R u65 Z30 65)⟩,⟨Z788,(R (R Z4839 u76 76) u100 100),Z788,Z788⟩,⟨Z1717,(R Z5680 u100 100),Z1717,Z1717⟩,⟨Z2651,Z6924,Z2651,Z2651⟩⟩,⟨⟨Z266,(R Z4026 u76 76),(R Z7735 u28 28),Z266⟩,⟨Z1023,(R Z5000 u100 100),Z1023,Z1023⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R Z6022 u52 52),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2963 121),Z7075,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4324 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1172 71),(R Z5153 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u108 Z2175 108),Z6606,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3418,Z7199,Z3418,Z3418⟩⟩,⟨⟨Z649,Z4628,Z649,Z649⟩,⟨(R Z1496 u125 125),Z5454,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u127 (R u107 Z2439 107) 127),Z6800,(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩,⟨Z3608,(R Z7372 u40 40),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3863,(R Z7591 u28 28),(R u65 Z62 65)⟩,⟨(R u65 Z849 65),(R Z4863 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1759 u100 100),Z5715,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2735,Z6965,Z2735,Z2735⟩⟩,⟨⟨Z295,Z4083,(R (R Z7762 u28 28) u40 40),Z295⟩,⟨Z1064,Z5038,Z1064,Z1064⟩,⟨(R u7 Z1990 7),Z6146,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7101,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u26 Z452 26),(R Z4376 u100 100),(R u26 Z452 26),(R u26 Z452 26)⟩,⟨(R u121 Z1276 121),Z5218,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 (R u107 Z2274 107) 108),Z6720,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3452,(R Z7238 u28 28),Z3452,Z3452⟩⟩,⟨⟨Z685,(R (R Z4733 u76 76) u84 84),Z685,Z685⟩,⟨(R u96 Z1580 96),Z5492,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2489,(R Z6839 u28 28),Z2489,Z2489⟩,⟨Z3658,(R Z7421 u52 52),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3966,Z7636,(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4907 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1822,Z5769,Z1822,Z1822⟩,⟨(R u56 Z2828 56),Z7024,(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4135 u84 84),(R Z7815 u52 52),(R u71 Z322 71)⟩,⟨Z1103,(R (R Z5090 u84 84) u100 100),Z1103,Z1103⟩,⟨Z2058,Z6326,Z2058,Z2058⟩,⟨Z3320,Z7139,Z3320,Z3320⟩⟩,⟨⟨Z514,(R Z4474 u100 100),Z514,Z514⟩,⟨(R Z1364 u28 28),Z5260,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2334,(R Z6743 u40 40),Z2334,Z2334⟩,⟨Z3509,(R Z7270 u52 52),Z3509,Z3509⟩⟩,⟨⟨Z705,(R (R Z4757 u76 76) u84 84),Z705,Z705⟩,⟨(R u96 Z1635 96),Z5535,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R u121 Z2542 121),Z6873,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3733,Z7462,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3783,(R Z7512 u28 28),(R u1 Z17 1)⟩,⟨(R u71 Z751 71),(R Z4809 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1692 65),(R Z5653 u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2613,Z6904,Z2613,Z2613⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4006 u76 76),Z7698,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z966 u84 84),Z4964,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1911,Z5855,Z1911,Z1911⟩,⟨(R u57 Z2942 57),Z7060,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4223,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1143 7),(R (R Z5133 u84 84) u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6510,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3376,Z7181,Z3376,Z3376⟩⟩,⟨⟨Z620,Z4559,Z620,Z620⟩,⟨Z1464,Z5421,Z1464,Z1464⟩,⟨(R Z2423 u43 43),Z6779,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3569,Z7325,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3829,Z7567,(R u65 Z34 65)⟩,⟨(R u96 Z800 96),(R (R Z4844 u76 76) u100 100),(R u96 Z800 96),(R u96 Z800 96)⟩,⟨Z1726,(R Z5685 u100 100),Z1726,Z1726⟩,⟨(R Z2660 u123 123),(R Z6936 u28 28),(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨Z270,(R Z4042 u76 76),(R Z7742 u28 28),Z270⟩,⟨Z1032,Z5014,Z1032,Z1032⟩,⟨Z1955,Z6054,Z1955,Z1955⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7080 u52 52),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4339,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u56 Z1189 56),(R Z5170 u84 84),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R u108 (R u107 Z2217 107) 108),(R Z6666 u52 52),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨Z3427,Z7204,Z3427,Z3427⟩⟩,⟨⟨Z653,Z4644,Z653,Z653⟩,⟨(R u126 (R u96 Z1530 96) 126),Z5460,(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨(R u127 (R u107 Z2444 107) 127),Z6811,(R u127 (R u107 Z2444 107) 127),(R u127 (R u107 Z2444 107) 127)⟩,⟨Z3613,(R Z7383 u40 40),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3873,(R Z7596 u28 28),(R u65 Z66 65)⟩,⟨(R u65 Z856 65),(R Z4877 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1763,Z5732,Z1763,Z1763⟩,⟨(R Z2744 u54 54),Z6985,(R Z2744 u54 54),(R Z2744 u54 54)⟩⟩,⟨⟨(R u7 Z302 7),Z4094,(R Z7774 u52 52),(R u7 Z302 7)⟩,⟨Z1073,Z5049,Z1073,Z1073⟩,⟨(R u7 Z1996 7),(R Z6195 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3206 126),Z7107,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z462,Z4391,Z462,Z462⟩,⟨(R Z1282 u90 90),Z5228,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2308,Z6725,Z2308,Z2308⟩,⟨Z3469,(R Z7249 u28 28),Z3469,Z3469⟩⟩,⟨⟨Z690,(R (R Z4739 u76 76) u100 100),Z690,Z690⟩,⟨(R u96 Z1585 96),Z5501,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u108 Z2498 108),(R (R Z6843 u28 28) u40 40),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3666,Z7437,Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z141,(R Z3976 u76 76),(R (R Z7647 u28 28) u40 40),Z141⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4915 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1873,Z5779,Z1873,Z1873⟩,⟨(R u127 Z2862 127),Z7038,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4152 u84 84),(R Z7834 u40 40),(R u71 Z327 71)⟩,⟨Z1110,(R Z5097 u84 84),Z1110,Z1110⟩,⟨(R (R Z2079 u100 100) u120 120),(R Z6363 u28 28),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨Z3324,(R Z7150 u52 52),Z3324,Z3324⟩⟩,⟨⟨Z531,(R Z4484 u100 100),Z531,Z531⟩,⟨Z1372,Z5271,Z1372,Z1372⟩,⟨(R Z2345 u125 125),Z6749,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3521,(R Z7278 u40 40),Z3521,Z3521⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4762 u76 76) u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u96 Z1643 96),Z5545,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u121 Z2550 121),Z6886,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3739,Z7468,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3789,(R Z7520 u52 52),(R u65 Z21 65)⟩,⟨Z771,(R Z4816 u76 76),Z771,Z771⟩,⟨(R u65 Z1700 65),(R Z5659 u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2633,Z6909,Z2633,Z2633⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4011 u76 76),Z7709,(R u71 (R u65 Z221 65) 71)⟩,⟨Z971,Z4972,Z971,Z971⟩,⟨Z1921,Z5958,Z1921,Z1921⟩,⟨(R u57 Z2946 57),Z7065,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z367 71),Z4231,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1149 7),(R Z5140 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2145,(R Z6546 u28 28),Z2145,Z2145⟩,⟨Z3384,Z7189,Z3384,Z3384⟩⟩,⟨⟨Z628,Z4570,Z628,Z628⟩,⟨Z1475,Z5429,Z1475,Z1475⟩,⟨Z2429,Z6786,Z2429,Z2429⟩,⟨Z3579,Z7337,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3835,Z7581,(R u1 Z38 1)⟩,⟨(R u1 Z814 1),(R Z4851 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1735,(R Z5693 u100 100),Z1735,Z1735⟩,⟨Z2694,(R Z6941 u40 40),Z2694,Z2694⟩⟩,⟨⟨Z287,Z4055,(R Z7748 u28 28),Z287⟩,⟨Z1046,Z5019,Z1046,Z1046⟩,⟨Z1965,(R Z6094 u52 52),Z1965,Z1965⟩,⟨Z3071,(R Z7085 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z424 65),Z4347,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 Z1222 96),(R Z5176 u84 84),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u108 (R u107 Z2224 107) 108),(R Z6702 u52 52),(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨Z3437,(R Z7217 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4679,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u126 (R u96 Z1542 96) 126),Z5469,(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6818,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3642,Z7405,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3877,Z7609,(R u65 Z70 65)⟩,⟨Z877,(R Z4883 u76 76),Z877,Z877⟩,⟨Z1771,Z5745,Z1771,Z1771⟩,⟨Z2761,(R Z6995 u28 28),Z2761,Z2761⟩⟩,⟨⟨(R u7 Z314 7),Z4107,Z7784,(R u7 Z314 7)⟩,⟨Z1077,(R (R Z5061 u84 84) u100 100),Z1077,Z1077⟩,⟨(R u71 Z2012 71),Z6238,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R Z7123 u40 40),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R Z488 u76 76),Z4400,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5247 u100 100),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R Z2318 u46 46),Z6733,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3489,(R Z7254 u28 28),Z3489,Z3489⟩⟩,⟨⟨Z695,(R Z4745 u76 76),Z695,Z695⟩,⟨Z1590,(R Z5524 u100 100),Z1590,Z1590⟩,⟨(R u57 Z2512 57),Z6850,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3675,(R Z7446 u28 28),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z161,(R Z3982 u76 76),(R Z7665 u52 52),Z161⟩,⟨Z922,Z4927,Z922,Z922⟩,⟨Z1893,Z5818,Z1893,Z1893⟩,⟨(R u127 Z2868 127),(R Z7043 u28 28),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4167 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1119,(R Z5104 u84 84),Z1119,Z1119⟩,⟨Z2083,(R Z6394 u52 52),Z2083,Z2083⟩,⟨Z3335,(R Z7158 u40 40),Z3335,Z3335⟩⟩,⟨⟨Z547,(R Z4490 u100 100),Z547,Z547⟩,⟨Z1379,Z5285,Z1379,Z1379⟩,⟨(R u126 Z2380 126),Z6753,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3528,(R (R Z7285 u40 40) u52 52),Z3528,Z3528⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4772 u76 76) u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R u96 Z1654 96) u128 128),Z5559,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6890,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3757,(R Z7477 u52 52),Z3757,Z3757⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39009 ok39009)
