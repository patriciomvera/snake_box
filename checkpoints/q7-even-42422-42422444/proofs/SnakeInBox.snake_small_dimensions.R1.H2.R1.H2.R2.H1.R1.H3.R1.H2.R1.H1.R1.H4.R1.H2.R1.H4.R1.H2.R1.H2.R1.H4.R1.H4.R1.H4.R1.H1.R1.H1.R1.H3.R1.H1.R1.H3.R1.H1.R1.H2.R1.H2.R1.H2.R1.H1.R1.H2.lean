import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s24759 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8486484153190006341676) (lf 155653) (lf 155653)) (node (lf 1417261) (lf 1117018059967381604) (lf 1417261) (lf 1417261)) (node (lf 16711950549) (lf 8781559983183671934988) (lf 16711950549) (lf 16711950549)) (lf 3342663)) (node (node (lf 918820095555379332) (lf 1035926878798266420) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 3557064724) (lf 134700107366420) (lf 3557064724) (lf 3557064724)) (node (lf 1099008066820014244) (lf 909817289648947236) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 112157300195339)) (node (node (lf 85232590831888008332066826) (lf 8265123235300205346880) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1613893) (lf 1130514568553513002) (lf 1613893) (lf 1613893)) (node (lf 7584202800) (lf 130854232637544) (lf 7584202800) (lf 7584202800)) (lf 125351036928024)) (node (node (lf 11476967587) (lf 9150611993433217990732) (lf 11476967587) (lf 11476967587)) (node (lf 1679437) (lf 828750301493461000) (lf 1679437) (lf 1679437)) (lf 3219847) (lf 8855247889082935050268))) (node (node (node (lf 1409359877) (lf 9150666019036560490540) (lf 1409359877) (lf 1409359877)) (node (lf 1062946280693907596) (lf 1130484879457419272) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14832853197) (lf 101165002637332) (lf 14832853197) (lf 14832853197)) (lf 3252619)) (node (node (lf 2214731789) (lf 1080973869248479290) (lf 2214731789) (lf 2214731789)) (node (lf 12953526453) (lf 137999044902938) (lf 12953526453) (lf 12953526453)) (node (lf 130857387704486) (lf 7453340380972290916390) (lf 130857387704486) (lf 130857387704486)) (lf 1080987063388209163)) (node (node (lf 88521223397525) (lf 1035933474525855808) (lf 88521223397525) (lf 88521223397525)) (node (lf 125907840344261) (lf 1130534360165761072) (lf 125907840344261) (lf 125907840344261)) (lf 2007267) (lf 981894675969933336)) (node (node (lf 125905692565667) (lf 1008922873220038740) (lf 125905692565667) (lf 125905692565667)) (node (lf 1695823) (lf 1071957875511640072) (lf 1695823) (lf 1695823)) (lf 3244301) (lf 8412670146501176623132))) (node (node (node (lf 13221666949) (lf 8265042163909842763828) (lf 13221666949) (lf 13221666949)) (node (lf 62126769446929) (lf 137997836664840) (lf 62126769446929) (lf 62126769446929)) (node (lf 1843297) (lf 909811794104107034) (lf 1843297) (lf 1843297)) (lf 94566456066055)) (node (node (lf 3422724115) (lf 119855223881786) (lf 3422724115) (lf 3422724115)) (node (lf 69823350956063) (lf 1130494776941264932) (lf 69823350956063) (lf 69823350956063)) (node (lf 60480320979018) (lf 882798992432857130) (lf 60480320979018) (lf 60480320979018)) (lf 85765799510040)) (node (node (lf 4228112411) (lf 954873080621727816) (lf 4228112411) (lf 4228112411)) (node (lf 56630151028807) (lf 1130514569895690302) (lf 56630151028807) (lf 56630151028807)) (lf 8121139304) (lf 1117009263874179096)) (node (node (lf 1324114368157466630) (lf 8855446081551400173658) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 16174915785) (lf 7231790286609372577804) (lf 16174915785) (lf 16174915785)) (lf 3211553) (lf 8855473069064303984668))) (node (node (node (lf 614411) (lf 8486484157588052852788) (lf 614411) (lf 614411)) (node (lf 16174817457) (lf 134702523580428) (lf 16174817457) (lf 16174817457)) (node (lf 15369789635) (lf 882793494874718240) (lf 15369789635) (lf 15369789635)) (lf 7114014731)) (node (node (lf 83418980840616371656237060) (lf 1117024657037197370) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 141300197744817) (lf 137999849930790) (lf 141300197744817) (lf 141300197744817)) (node (lf 69826438324327) (lf 96764003139632) (lf 69826438324327) (lf 69826438324327)) (lf 918833285130780696)) (node (node (lf 106113677893777) (lf 9150620998433449492552) (lf 106113677893777) (lf 106113677893777)) (node (lf 58829174317131) (lf 16442523718) (lf 58829174317131) (lf 58829174317131)) (lf 69826975096895) (lf 1080990361923141656)) (node (node (lf 101166882275492) (lf 8486529217773582450784) (lf 101166882275492) (lf 101166882275492)) (node (lf 1744981) (lf 828755799320117260) (lf 1744981) (lf 1744981)) (lf 3178801) (lf 1116987273641410604)))) (node (node (node (node (lf 286731) (lf 8486511174787770613804) (lf 286731) (lf 286731)) (node (lf 26941055082509) (lf 1117018060370149476) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232909840411) (lf 828750302298767380) (lf 52232909840411) (lf 52232909840411)) (lf 3293515)) (node (node (lf 139275) (lf 1116991672091082804) (lf 139275) (lf 139275)) (node (lf 1098979476296319124) (lf 1130493676758532122) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 57731273252903) (lf 765703200816054310) (lf 57731273252903) (lf 57731273252903)) (lf 1035944469373550603)) (node (node (lf 14631010459) (lf 8855419045659984740416) (lf 14631010459) (lf 14631010459)) (node (lf 55530505183301) (lf 134702523875376) (lf 55530505183301) (lf 55530505183301)) (node (lf 16175194289) (lf 104460584534078) (lf 16175194289) (lf 16175194289)) (lf 136347495383064)) (node (node (lf 12013887651) (lf 9150621000632472748108) (lf 12013887651) (lf 12013887651)) (node (lf 42336164282380) (lf 720650714149552136) (lf 42336164282380) (lf 42336164282380)) (lf 3285391) (lf 1116978477548388380))) (node (node (node (lf 2483134469) (lf 98963160514612) (lf 2483134469) (lf 2483134469)) (node (lf 11879702695) (lf 1130493675550572552) (lf 11879702695) (lf 11879702695)) (node (lf 15101304989) (lf 7453205266386399789082) (lf 15101304989) (lf 15101304989)) (lf 774704900767711243)) (node (node (lf 3288604689) (lf 112157300195386) (lf 3288604689) (lf 3288604689)) (node (lf 2039993) (lf 1130496975696117792) (lf 2039993) (lf 2039993)) (node (lf 66528037642343) (lf 909818391173873702) (lf 66528037642343) (lf 66528037642343)) (lf 1080989262411497483)) (node (node (lf 88521223348365) (lf 1080969471202246720) (lf 88521223348365) (lf 88521223348365)) (node (lf 125908377247941) (lf 16845832262) (lf 125908377247941) (lf 125908377247941)) (lf 1859763) (lf 109958276907032)) (node (node (lf 15369347237) (lf 1026937271729553492) (lf 15369347237) (lf 15369347237)) (node (lf 6375989319) (lf 855758702970912776) (lf 6375989319) (lf 6375989319)) (lf 3211535) (lf 954848891365916700))) (node (node (node (lf 581639) (lf 900818889976905780) (lf 581639) (lf 581639)) (node (lf 11879702701) (lf 134699302060040) (lf 11879702701) (lf 11879702701)) (node (lf 794656) (lf 7453232291282698944544) (lf 794656) (lf 794656)) (lf 954862082686615563)) (node (node (lf 1220629) (lf 1080987063388209210) (lf 1220629) (lf 1220629)) (node (lf 1432213955031851038) (lf 1130500274499485732) (lf 1432213955031851038) (lf 1432213955031851038)) (node (lf 16175177957) (lf 909820589526040618) (lf 16175177957) (lf 16175177957)) (lf 1026906483658555416)) (node (node (lf 53328528793629) (lf 981894678385999944) (lf 53328528793629) (lf 53328528793629)) (node (lf 12027736546106338197510) (lf 138001460822078) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 2056411) (lf 1080983764853276696)) (node (node (lf 1892519) (lf 9150612001129799385178) (lf 1892519) (lf 1892519)) (node (lf 16174915729) (lf 666609717644263436) (lf 16174915729) (lf 16174915729)) (lf 3227941) (lf 85770363551772))) (node (node (node (lf 80999653353768227677749252) (lf 8412724202890844700724) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1466419) (lf 1130514566540247052) (lf 1466419) (lf 1466419)) (node (lf 1035953273856082082) (lf 909815092638990368) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 8456192011)) (node (node (lf 117110136283269) (lf 8412616123096857378880) (lf 117110136283269) (lf 117110136283269)) (node (lf 1153027620231119024) (lf 137999850209318) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 132507192058063) (lf 1071961177267748926) (lf 132507192058063) (lf 132507192058063)) (lf 1026919677798285336)) (node (node (lf 123158188531868) (lf 109959619362888) (lf 123158188531868) (lf 123158188531868)) (node (lf 99739700883462732043010058) (lf 138002266046538) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 69826907979838) (lf 8456585240)) (node (node (lf 101166882259080) (lf 1026943868799320160) (lf 101166882259080) (lf 101166882259080)) (node (lf 5704810516) (lf 101164465569804) (lf 5704810516) (lf 5704810516)) (lf 3162431) (lf 8043645201829859950636)))) (node (node (node (node (lf 548899) (lf 9150611975841031946284) (lf 548899) (lf 548899)) (node (lf 97318390292645) (lf 9150666050922397696102) (lf 97318390292645) (lf 97318390292645)) (node (lf 51683154018330) (lf 828753600833699860) (lf 51683154018330) (lf 51683154018330)) (lf 3162467)) (node (node (lf 647199) (lf 1008911876090232890) (lf 647199) (lf 647199)) (node (lf 1515699) (lf 1130500273828397082) (lf 1515699) (lf 1515699)) (node (lf 4353927054535982596166) (lf 7453277330577507614758) (lf 4353927054535982596166) (lf 4353927054535982596166)) (lf 1008926169741606923)) (node (node (lf 18143888236565) (lf 8486511185782886891584) (lf 18143888236565) (lf 18143888236565)) (node (lf 97926090784102505085681668) (lf 1103489672657010736) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 974947) (lf 909834883848290372) (lf 974947) (lf 974947)) (lf 954868679756480536)) (node (node (lf 55528894341157) (lf 1117004866230616140) (lf 55528894341157) (lf 55528894341157)) (node (lf 13758980237) (lf 7453250292487068925960) (lf 13758980237) (lf 13758980237)) (lf 3178761) (lf 8855301932278463594524))) (node (node (node (lf 9463472261) (lf 8043645206227906461748) (lf 9463472261) (lf 9463472261)) (node (lf 12819226795) (lf 1103478674856214536) (lf 12819226795) (lf 12819226795)) (node (lf 53332690034767) (lf 7453250302382673575962) (lf 53332690034767) (lf 53332690034767)) (lf 1035913683047514123)) (node (node (lf 1187981) (lf 1008922871206674490) (lf 1187981) (lf 1187981)) (node (lf 34638576050203) (lf 1130507970812559392) (lf 34638576050203) (lf 34638576050203)) (node (lf 62129454227529) (lf 7453277332776530870314) (lf 62129454227529) (lf 62129454227529)) (lf 1080990361923141643)) (node (node (lf 720662262378037388) (lf 1080969472141819968) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8412670172896167502018) (lf 16443179112) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 2007253) (lf 1035940071326973976)) (node (node (lf 125906229502117) (lf 1035944470984310868) (lf 125906229502117) (lf 125906229502117)) (node (lf 1958095) (lf 1071931485487693832) (lf 1958095) (lf 1958095)) (lf 3326223) (lf 8412724189696705167388))) (node (node (node (lf 9740205138888510980100) (lf 8265096207105371308084) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 16174686383) (lf 1130491476795719692) (lf 16174686383) (lf 16174686383)) (node (lf 1843361) (lf 792721500045443104) (lf 1843361) (lf 1843361)) (lf 1116991671687872519)) (node (node (lf 29139004497941) (lf 125352782102586) (lf 29139004497941) (lf 29139004497941)) (node (lf 1581121) (lf 1130534359360454692) (lf 1581121) (lf 1581121)) (node (lf 15906676909) (lf 101166881488944) (lf 15906676909) (lf 15906676909)) (lf 85770362912792)) (node (node (lf 53330676293661) (lf 1008916276150272072) (lf 53330676293661) (lf 53330676293661)) (node (lf 57729259986953) (lf 134703328510020) (lf 57729259986953) (lf 57729259986953)) (lf 2105589) (lf 1035951066443415576)) (node (node (lf 12416589991) (lf 9150621008329054142554) (lf 12416589991) (lf 12416589991)) (node (lf 16175079569) (lf 828750301761896460) (lf 16175079569) (lf 16175079569)) (lf 3260711) (lf 7822230229749414133804))) (node (node (node (lf 95117487743109) (lf 9150593965840568942644) (lf 95117487743109) (lf 95117487743109)) (node (lf 3959840803) (lf 1130488178797658132) (lf 3959840803) (lf 3959840803)) (node (lf 57181383442468) (lf 765702101304426532) (lf 57181383442468) (lf 57181383442468)) (lf 1008911876090232843)) (node (node (lf 116560313360516) (lf 900825487046672448) (lf 116560313360516) (lf 116560313360516)) (node (lf 1597507) (lf 1130500274902138922) (lf 1597507) (lf 1597507)) (node (lf 1080995317645164718) (lf 1071964475802632260) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 1116991671687872536)) (node (node (lf 2617548835) (lf 9150539935839179931724) (lf 2617548835) (lf 2617548835)) (node (lf 120410416455883) (lf 16845176926) (lf 120410416455883) (lf 120410416455883)) (lf 17249018049) (lf 7822194192156302082076)) (node (node (lf 10994520700901422022666) (lf 123153758896224) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 1098999269653250196) (lf 1071957875780075532) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3309887) (lf 8486403088396713525292)))) (node (node (node (node (lf 1597603) (lf 1035922480751755308) (lf 1597603) (lf 1597603)) (node (lf 130304007577765) (lf 131949851967594) (lf 130304007577765) (lf 130304007577765)) (node (lf 1126020867820175514) (lf 7453277320681902964756) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3285391)) (node (node (lf 1695919) (lf 105561572507706) (lf 1695919) (lf 1695919)) (node (lf 1564851) (lf 137999044624410) (lf 1564851) (lf 1564851)) (node (lf 15973802210) (lf 909828290939273254) (lf 15973802210) (lf 15973802210)) (lf 1080983764853276683)) (node (node (lf 17594132414484) (lf 1026926275271098432) (lf 17594132414484) (lf 17594132414484)) (node (lf 117111747289283) (lf 1130514568956166192) (lf 117111747289283) (lf 117111747289283)) (node (lf 811059) (lf 1071967769371164742) (lf 811059) (lf 811059)) (lf 1080969471201902616)) (node (node (lf 10773348927598900822020) (lf 8486511196778003169364) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 13758931085) (lf 882806691161735176) (lf 13758931085) (lf 13758931085)) (lf 3293449) (lf 900805695837372444))) (node (node (node (lf 10000375941) (lf 8855301945472603127860) (lf 10000375941) (lf 10000375941)) (node (lf 8781505959783715651750) (lf 1103486371437723656) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 69825364451407) (lf 7453340374375221149722) (lf 69825364451407) (lf 69825364451407)) (lf 900814488306286599)) (node (node (lf 11879587985) (lf 1035947767908483130) (lf 11879587985) (lf 11879587985)) (node (lf 32438948806682) (lf 134700912590880) (lf 32438948806682) (lf 32438948806682)) (node (lf 13282196222757368004680) (lf 1071957877793341482) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 8456585227)) (node (node (lf 990879889489035404) (lf 8043735289215570313288) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 8412670172895966150788) (lf 1103489673596534846) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 8523800679) (lf 1008922871206674456)) (node (node (lf 1368103) (lf 9150666041026793046100) (lf 1368103) (lf 1368103)) (node (lf 16174932173) (lf 6272559594774731063308) (lf 16174932173) (lf 16174932173)) (lf 3195163) (lf 1008892086894460956))) (node (node (node (lf 109960827576452) (lf 9150539922645040398388) (lf 109960827576452) (lf 109960827576452)) (node (lf 16174686381) (lf 1103475376589717516) (lf 16174686381) (lf 16174686381)) (node (lf 7181475939) (lf 101165808025632) (lf 7181475939) (lf 7181475939)) (lf 116553870163979)) (node (node (lf 46732801187861) (lf 126452293746746) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362469408) (lf 138001058676774) (lf 4362469408) (lf 4362469408)) (node (lf 62129856929895) (lf 7453340386469849055280) (lf 62129856929895) (lf 62129856929895)) (lf 981879282806915096)) (node (node (lf 53330676293649) (lf 9150611991234194735176) (lf 53330676293649) (lf 53330676293649)) (node (lf 13490495625) (lf 1130534361507938372) (lf 13490495625) (lf 13490495625)) (lf 2007261) (lf 1035953265466703896)) (node (node (lf 11879620745) (lf 119855224012890) (lf 11879620745) (lf 11879620745)) (node (lf 1080987069697327248) (lf 7453223273088327909388) (lf 1080987069697327248) (lf 1080987069697327248)) (lf 3195179) (lf 900814488306401324))) (node (node (node (lf 112710479093893) (lf 9150611980239078457396) (lf 112710479093893) (lf 112710479093893)) (node (lf 1482805) (lf 1130500273425743892) (lf 1482805) (lf 1482805)) (node (lf 1099008066820260036) (lf 909828290805055524) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 105561572507659)) (node (node (lf 50029725442067) (lf 8486457142587358347328) (lf 50029725442067) (lf 50029725442067)) (node (lf 13624713411) (lf 1130511270018580522) (lf 13624713411) (lf 13624713411)) (node (lf 1974385) (lf 130854232637510) (lf 1974385) (lf 1974385)) (lf 112155286781976)) (node (node (lf 6644097059) (lf 9150593979034708475980) (lf 6644097059) (lf 6644097059)) (node (lf 113263389532354) (lf 5460866824533992112136) (lf 113263389532354) (lf 113263389532354)) (lf 1157561459784024256) (lf 8043591149838238384156)) (node (node (lf 95669055742114) (lf 8855473108646722584676) (lf 95669055742114) (lf 95669055742114)) (node (lf 1843401) (lf 909804095509413900) (lf 1843401) (lf 1843401)) (lf 3162439) (lf 8265096202707324796972))))) (node (node (node (node (node (lf 286725) (lf 9150566939844758159404) (lf 286725) (lf 286725)) (node (lf 26941055131685) (lf 125352782151780) (lf 26941055131685) (lf 26941055131685)) (node (lf 16711852233) (lf 1071933684510949388) (lf 16711852233) (lf 16711852233)) (lf 3162443)) (node (node (lf 918828891648401540) (lf 1116991671688314932) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 99517816152213) (lf 137998642249748) (lf 99517816152213) (lf 99517816152213)) (node (lf 1892455) (lf 1071946878650204196) (lf 1892455) (lf 1892455)) (lf 1080976068271767563)) (node (node (lf 85232590957989897477251082) (lf 8412697187890150195264) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 46734412128323) (lf 138000118562858) (lf 46734412128323) (lf 46734412128323)) (node (lf 7584153648) (lf 882809985267433534) (lf 7584153648) (lf 7584153648)) (lf 126450682773528)) (node (node (lf 12013838499) (lf 1026932873683042380) (lf 12013838499) (lf 12013838499)) (node (lf 42336231399437) (lf 7231844327605877866504) (lf 42336231399437) (lf 42336231399437)) (lf 3227907) (lf 9150395794262824747036))) (node (node (node (lf 2483101701) (lf 1116987274044571692) (lf 2483101701) (lf 2483101701)) (node (lf 1062944631225090188) (lf 1130488177992351752) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14832853149) (lf 101165002719252) (lf 14832853149) (lf 14832853149)) (lf 3187075)) (node (node (lf 3288473613) (lf 1117002666804314170) (lf 3288473613) (lf 3288473613)) (node (lf 1515701) (lf 1130534358689366042) (lf 1515701) (lf 1515701)) (node (lf 62129454243941) (lf 7453367402570055188518) (lf 62129454243941) (lf 62129454243941)) (lf 123153758814219)) (node (node (lf 88521223397517) (lf 8855473088855513284672) (lf 88521223397517) (lf 88521223397517)) (node (lf 125908377215173) (lf 138001461477438) (lf 125908377215173) (lf 125908377215173)) (lf 2007219) (lf 1008916274136809496)) (node (node (lf 125906229436579) (lf 8486529211176512684116) (lf 125906229436579) (lf 125906229436579)) (node (lf 5302214727) (lf 7231979435594699227144) (lf 5302214727) (lf 5302214727)) (lf 3260685) (lf 8486457122796149047324))) (node (node (node (lf 13221798021) (lf 8486403092794760036404) (lf 13221798021) (lf 13221798021)) (node (lf 1369129474381414416) (lf 1130514566271811592) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 794718) (lf 1071941381092343834) (lf 794718) (lf 794718)) (lf 98959939239947)) (node (node (lf 5570207763) (lf 1026943867054456890) (lf 5570207763) (lf 5570207763)) (node (lf 69823216705567) (lf 1103475378200330276) (lf 69823216705567) (lf 69823216705567)) (node (lf 60480320978986) (lf 909820588183830570) (lf 60480320978986) (lf 60480320978986)) (lf 900805692213133336)) (node (node (lf 6375596059) (lf 8265123239698251857992) (lf 6375596059) (lf 6375596059)) (node (lf 12027628456416746422278) (lf 134702925856830) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 991350) (lf 116556688949272)) (node (node (lf 15503515811) (lf 1008926171754922074) (lf 15503515811) (lf 15503515811)) (node (lf 13758963857) (lf 666609715362562060) (lf 13758963857) (lf 13758963857)) (lf 3244321) (lf 9150620974244193681436))) (node (node (node (lf 1155085) (lf 8855419039062914973748) (lf 1155085) (lf 1155085)) (node (lf 16174686353) (lf 1130507969470382092) (lf 16174686353) (lf 16174686353)) (node (lf 15369789603) (lf 909815090625691680) (lf 15369789603) (lf 15369789603)) (lf 131948912001035)) (node (node (lf 99516339626117) (lf 131949851967546) (lf 99516339626117) (lf 99516339626117)) (node (lf 106115288670369) (lf 1130514568285077542) (lf 106115288670369) (lf 106115288670369)) (node (lf 69826438324303) (lf 1071953475719970864) (lf 69826438324303) (lf 69826438324303)) (lf 954862082686615576)) (node (node (lf 123708011454621) (lf 1035937873914544200) (lf 123708011454621) (lf 123708011454621)) (node (lf 50032947060803) (lf 16845176902) (lf 50032947060803) (lf 50032947060803)) (lf 69826438225983) (lf 1117019159478976536)) (node (node (lf 96768164659336) (lf 1026943867457142880) (lf 96768164659336) (lf 96768164659336)) (node (lf 5704925252) (lf 765688907164893196) (lf 5704925252) (lf 5704925252)) (lf 3211569) (lf 94566456180780)))) (node (node (node (node (lf 548875) (lf 9150593961442522431532) (lf 548875) (lf 548875)) (node (lf 26391299309604) (lf 1080990361923174502) (lf 26391299309604) (lf 26391299309604)) (node (lf 50033349713947) (lf 7010483405318030360596) (lf 50033349713947) (lf 50033349713947)) (lf 3277151)) (node (node (lf 139271) (lf 900825483422728250) (lf 139271) (lf 139271)) (node (lf 9002839869819446395028) (lf 1130494776270176282) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 56631493189671) (lf 7453250308979743342630) (lf 56631493189671) (lf 56631493189671)) (lf 116555346771979)) (node (node (lf 14631010459) (lf 9150566950839874437184) (lf 14631010459) (lf 14631010459)) (node (lf 55531042054213) (lf 138001058758704) (lf 55531042054213) (lf 55531042054213)) (node (lf 16175177905) (lf 909831584642318398) (lf 16175177905) (lf 16175177905)) (lf 8456192024)) (node (node (lf 15235113123) (lf 1035940072937799756) (lf 15235113123) (lf 15235113123)) (node (lf 5167939596) (lf 828753600028393480) (lf 5167939596) (lf 5167939596)) (lf 3293443) (lf 8043645193033766928412))) (node (node (node (lf 4630618117) (lf 1116991671687921716) (lf 4630618117) (lf 4630618117)) (node (lf 12819243183) (lf 1103473177297993736) (lf 12819243183) (lf 12819243183)) (node (lf 14832804045) (lf 7453223280784909303834) (lf 14832804045) (lf 14832804045)) (lf 85765799510027)) (node (node (lf 9731940489) (lf 1117004865827602490) (lf 9731940489) (lf 9731940489)) (node (lf 12953526453) (lf 1103478676466827296) (lf 12953526453) (lf 12953526453)) (node (lf 62129454243913) (lf 8781559997477323096102) (lf 62129454243913) (lf 62129454243913)) (lf 125352782102535)) (node (node (lf 121506840682645) (lf 1116998268758081600) (lf 121506840682645) (lf 121506840682645)) (node (lf 117111747289221) (lf 134703731900490) (lf 117111747289221) (lf 117111747289221)) (lf 137455329886386) (lf 1080973869248479256)) (node (node (lf 12148056197) (lf 1035944469642133588) (lf 12148056197) (lf 12148056197)) (node (lf 7449731143) (lf 909801897828368392) (lf 7449731143) (lf 7449731143)) (lf 3244303) (lf 8265123215508996046876))) (node (node (node (lf 1122313) (lf 8265060178308352278580) (lf 1122313) (lf 1122313)) (node (lf 106114751783085) (lf 137997836943368) (lf 106114751783085) (lf 106114751783085)) (node (lf 1843421) (lf 828755800662294560) (lf 1843421) (lf 1843421)) (lf 981883680853491723)) (node (node (lf 29138736029715) (lf 1117015860944044090) (lf 29138736029715) (lf 29138736029715)) (node (lf 1432213954964701214) (lf 138001058660388) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 16175177933) (lf 909820590197129258) (lf 16175177933) (lf 16175177933)) (lf 1035913683047514136)) (node (node (lf 53330676293663) (lf 8412724213885960978504) (lf 53330676293663) (lf 53330676293663)) (node (lf 1646665) (lf 1130534361105285182) (lf 1646665) (lf 1646665)) (lf 2105595) (lf 1117012562409111576)) (node (node (lf 11879637157) (lf 1026940570264436826) (lf 11879637157) (lf 11879637157)) (node (lf 16175079625) (lf 8781316788803793485836) (lf 16175079625) (lf 16175079625)) (lf 3162407) (lf 9150666010240467468316))) (node (node (node (lf 81000833945388945089052676) (lf 8486511179185817124916) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3959857203) (lf 137998105296908) (lf 3959857203) (lf 3959857203)) (node (lf 1876069) (lf 828753601907441700) (lf 1876069) (lf 1876069)) (lf 954868679756480523)) (node (node (lf 98966516703364) (lf 8486403099391829803072) (lf 98966516703364) (lf 98966516703364)) (node (lf 1153027620231119008) (lf 1103512761730449446) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 132507192058031) (lf 107764488126532) (lf 132507192058031) (lf 132507192058031)) (lf 1035926877187244056)) (node (node (lf 1008911880453062800) (lf 9150666034429723279432) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 99740291179273090748661770) (lf 138002266128458) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 69826371108926) (lf 1117024657037197336)) (node (node (lf 1400875) (lf 9150621011627589025888) (lf 1400875) (lf 1400875)) (node (lf 14832804037) (lf 909828289194442764) (lf 14832804037) (lf 14832804037)) (lf 3211583) (lf 8412580083304722071596)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035922479409578028) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97318390292621) (lf 1080990362862747750) (lf 97318390292621) (lf 97318390292621)) (node (lf 50033282596890) (lf 7453232284685629177876) (lf 50033282596890) (lf 50033282596890)) (lf 3228009)) (node (node (lf 9961593097067841011718) (lf 1026926274868150330) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 12819308711) (lf 138001058578458) (lf 12819308711) (lf 12819308711)) (node (lf 4353927054535982596134) (lf 855785095410728998) (lf 4353927054535982596134) (lf 4353927054535982596134)) (lf 1026940568519524363)) (node (node (lf 18143888236557) (lf 8855446067257749012544) (lf 18143888236557) (lf 18143888236557)) (node (lf 97926681115941660810297348) (lf 1130511270421233712) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 974931) (lf 1071964470836527172) (lf 974931) (lf 974931)) (lf 981890277923356696)) (node (node (lf 55528894275589) (lf 8412697198885266473044) (lf 55528894275589) (lf 55528894275589)) (node (lf 112713566560397) (lf 765686710423339016) (lf 112713566560397) (lf 112713566560397)) (lf 3211529) (lf 9150449837458353291292))) (node (node (node (lf 10000343173) (lf 8265006135112823734324) (lf 10000343173) (lf 10000343173)) (node (lf 16040452267) (lf 1130500272620437512) (lf 16040452267) (lf 16040452267)) (node (lf 69825498701915) (lf 765696606027989018) (lf 69825498701915) (lf 69825498701915)) (lf 1080949679992307723)) (node (node (lf 10805715081) (lf 1080980466318344250) (lf 10805715081) (lf 10805715081)) (node (lf 34088820293674) (lf 1130511269347491872) (lf 34088820293674) (lf 34088820293674)) (node (lf 66527500738633) (lf 101166478835754) (lf 66527500738633) (lf 66527500738633)) (lf 1117019159478976523)) (node (node (lf 990879889489084564) (lf 1116998269160849472) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 7822338331541218279556) (lf 16845832296) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 2007221) (lf 1080976068271767576)) (node (node (lf 125905692565637) (lf 1080980466318524500) (lf 125905692565637) (lf 125905692565637)) (node (lf 16040714443) (lf 5903624713299868942348) (lf 16040714443) (lf 16040714443)) (lf 3178773) (lf 8486511165991677591580))) (node (node (node (lf 9740205143286557491204) (lf 8412670159695316156468) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 132504104607919) (lf 1103472078054785036) (lf 132504104607919) (lf 132504104607919)) (node (lf 17248821409) (lf 792721502327144480) (lf 17248821409) (lf 17248821409)) (lf 1116991671687872523)) (node (node (lf 46731190542357) (lf 126450951569466) (lf 46731190542357) (lf 46731190542357)) (node (lf 35738356162593) (lf 1130496976098770982) (lf 35738356162593) (lf 35738356162593)) (node (lf 15906480301) (lf 909828291610361904) (lf 15906480301) (lf 15906480301)) (lf 810742494416699416)) (node (node (lf 35736342700049) (lf 8486529204579442917448) (lf 35736342700049) (lf 35736342700049)) (node (lf 57729259970569) (lf 138001863393348) (lf 57729259970569) (lf 57729259970569)) (lf 2105581) (lf 1080987063388209176)) (node (node (lf 11879637129) (lf 1035947769519194202) (lf 11879637129) (lf 11879637129)) (node (lf 1080987069697327304) (lf 720652910891106316) (lf 1080987069697327304) (lf 1080987069697327304)) (lf 3309863) (lf 8264952087519248678956))) (node (node (node (lf 95118293082253) (lf 1008905281033994292) (lf 95118293082253) (lf 95118293082253)) (node (lf 1482931) (lf 1130491477332590612) (lf 1482931) (lf 1482931)) (node (lf 55531914428452) (lf 7453250307880231714852) (lf 55531914428452) (lf 55531914428452)) (lf 1026926274868150283)) (node (node (lf 18143619751945) (lf 9150503900445091135552) (lf 18143619751945) (lf 18143619751945)) (node (lf 4765294659) (lf 134702523826218) (lf 4765294659) (lf 4765294659)) (node (lf 131957436039342) (lf 111063023042630) (lf 131957436039342) (lf 131957436039342)) (lf 98964502642712)) (node (node (lf 2885984291) (lf 8265123241897275113548) (lf 2885984291) (lf 2885984291)) (node (lf 120410282221763) (lf 138004682096734) (lf 120410282221763) (lf 120410282221763)) (lf 17248952545) (lf 8043555121041219354652)) (node (node (lf 10994736873683535806474) (lf 9150666047623862812768) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1843413) (lf 7453340366678639755276) (lf 1843413) (lf 1843413)) (lf 3350935) (lf 9150485875051465343020)))) (node (node (node (node (lf 13020446852) (lf 1080958476085968940) (lf 13020446852) (lf 13020446852)) (node (lf 130304007577741) (lf 136347898544234) (lf 130304007577741) (lf 130304007577741)) (node (lf 137453651968154) (lf 882806691967041556) (lf 137453651968154) (lf 137453651968154)) (lf 3309935)) (node (node (lf 13825851536) (lf 954873077803057210) (lf 13825851536) (lf 13825851536)) (node (lf 1466535) (lf 1103492969715548186) (lf 1466535) (lf 1466535)) (node (lf 130857387704486) (lf 101166210596902) (lf 130857387704486) (lf 130857387704486)) (lf 119855223881739)) (node (node (lf 17594132414476) (lf 8855464081656258527296) (lf 17594132414476) (lf 17594132414476)) (node (lf 125907840311491) (lf 134701986332720) (lf 125907840311491) (lf 125907840311491)) (node (lf 679987) (lf 130849266450502) (lf 679987) (lf 679987)) (lf 1116998268757737496)) (node (node (lf 11611185315) (lf 1008922871877861460) (lf 11611185315) (lf 11611185315)) (node (lf 14832738445) (lf 101164197134344) (lf 14832738445) (lf 14832738445)) (lf 3326217) (lf 9150503880653881835548))) (node (node (node (lf 11074117765) (lf 9150449850652492824628) (lf 11074117765) (lf 11074117765)) (node (lf 1450033) (lf 1130507969201946632) (lf 1450033) (lf 1450033)) (node (lf 12913153249393756454942) (lf 7453367395972985421850) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 1008900880973791243)) (node (node (lf 1319057) (lf 119853881704506) (lf 1319057) (lf 1319057)) (node (lf 1564735) (lf 137999447474208) (lf 1564735) (lf 1564735)) (node (lf 13282196226605860028488) (lf 7453340383171314171946) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 131949851967499)) (node (node (lf 2214846491) (lf 8486457146985404858440) (lf 2214846491) (lf 2214846491)) (node (lf 8412670172896167501956) (lf 1130511271360757822) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 1684415537923154022) (lf 1026937269984591896)) (node (node (lf 161630826807302) (lf 1080980467258097748) (lf 161630826807302) (lf 161630826807302)) (node (lf 15101190345) (lf 6493920523659648335884) (lf 15101190345) (lf 15101190345)) (lf 3277083) (lf 9150611967044938924060))) (node (node (node (lf 106507) (lf 954862085505450036) (lf 106507) (lf 106507)) (node (lf 132504104607917) (lf 1130496974353940492) (lf 132504104607917) (lf 132504104607917)) (node (lf 7181492323) (lf 1071957877122252832) (lf 7181492323) (lf 7181492323)) (lf 119852807700491)) (node (node (lf 83417800140907063963435012) (lf 131948912394298) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 106115691389105) (lf 1130507971215212582) (lf 106115691389105) (lf 106115691389105)) (node (lf 69826572574827) (lf 882802288686039088) (lf 69826572574827) (lf 69826572574827)) (lf 1116987273641295896)) (node (node (lf 87045020344130017658339344) (lf 1026930674659786824) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 13490495625) (lf 134703730999366) (lf 13490495625) (lf 13490495625)) (lf 1941725) (lf 1080989262411497496)) (node (node (lf 12416491657) (lf 9150666044325327929434) (lf 12416491657) (lf 12416491657)) (node (lf 1080987069697294480) (lf 828753600296828940) (lf 1080987069697294480) (lf 1080987069697294480)) (lf 3244331) (lf 981879282807029804))) (node (node (node (lf 112711552835717) (lf 1026919679543509044) (lf 112711552835717) (lf 112711552835717)) (node (lf 3557179428) (lf 134702523645972) (lf 3557179428) (lf 3557179428)) (node (lf 1099008066820260004) (lf 101166076461092) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 1008916274136809479)) (node (node (lf 50031738724379) (lf 8855392024062220468288) (lf 50031738724379) (lf 50031738724379)) (node (lf 15235326147) (lf 134701583482922) (lf 15235326147) (lf 15235326147)) (node (lf 62129856913457) (lf 111063023206474) (lf 62129856913457) (lf 62129856913457)) (lf 116553870163992)) (node (node (lf 3422904355) (lf 1008918475173527628) (lf 3422904355) (lf 3422904355)) (node (lf 119860593524939) (lf 7453115184498247565320) (lf 119860593524939) (lf 119860593524939)) (lf 3162371) (lf 8264952078723155656732)) (node (node (lf 11678351531) (lf 9150621013826612281444) (lf 11678351531) (lf 11678351531)) (node (lf 2040033) (lf 76972793839628) (lf 2040033) (lf 2040033)) (lf 3211591) (lf 9150539918246993887276))))) (node (node (node (node (node (lf 548869) (lf 981879285223211052) (lf 548869) (lf 548869)) (node (lf 26941055131661) (lf 9150666049822886068324) (lf 26941055131661) (lf 26941055131661)) (node (lf 136354475966664) (lf 828747003763834900) (lf 136354475966664) (lf 136354475966664)) (lf 3195211)) (node (node (lf 918828892453732493) (lf 98964503085108) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 101716973625493) (lf 1130534358286712852) (lf 101716973625493) (lf 101716973625493)) (node (lf 61029942616135) (lf 909817291662245924) (lf 61029942616135) (lf 61029942616135)) (lf 112158642372619)) (node (node (lf 85232590957989897410068490) (lf 8486484164185122619456) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 55531042021443) (lf 138000118644778) (lf 55531042021443) (lf 55531042021443)) (node (lf 16175194349) (lf 882809987549134910) (lf 16175194349) (lf 16175194349)) (lf 7114014744)) (node (node (lf 15235063971) (lf 1035940071595622476) (lf 15235063971) (lf 15235063971)) (node (lf 5167988804) (lf 720650711867850760) (lf 5167988804) (lf 5167988804)) (lf 3252619) (lf 810733703289798684))) (node (node (node (lf 4630585349) (lf 900818886352912436) (lf 4630585349) (lf 4630585349)) (node (lf 1062946280693858444) (lf 1103469878763061256) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 15101305045) (lf 1071957876316946452) (lf 15101305045) (lf 15101305045)) (lf 3219847)) (node (node (lf 2214731785) (lf 109959619084346) (lf 2214731785) (lf 2214731785)) (node (lf 16711622837) (lf 1130493677161185312) (lf 16711622837) (lf 16711622837)) (node (lf 66527500755045) (lf 909818389160575014) (lf 66527500755045) (lf 66527500755045)) (lf 1035953265466703883)) (node (node (lf 86322065875085) (lf 9150620994035402981440) (lf 86322065875085) (lf 86322065875085)) (node (lf 117111478853765) (lf 134703329247300) (lf 117111478853765) (lf 117111478853765)) (lf 2056419) (lf 1026930672914726936)) (node (node (lf 12148121765) (lf 8855464092651374805076) (lf 12148121765) (lf 12148121765)) (node (lf 6375989323) (lf 855758700689211400) (lf 6375989323) (lf 6375989323)) (lf 3293453) (lf 8855392004271011168284))) (node (node (node (lf 73735) (lf 8855337974269622157364) (lf 73735) (lf 73735)) (node (lf 1369155862660481040) (lf 134699301978120) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 6510329888) (lf 7453223284083444187168) (lf 6510329888) (lf 6510329888)) (lf 864790088797028363)) (node (node (lf 3422773267) (lf 1035951066443415610) (lf 3422773267) (lf 3422773267)) (node (lf 1432179870104240158) (lf 1130496975964553252) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 60480320782378) (lf 93465468256298) (lf 60480320782378) (lf 60480320782378)) (lf 954848888546885656)) (node (node (lf 6375858207) (lf 8486484168583169130568) (lf 6375858207) (lf 6375858207)) (node (lf 98531217785703672605851654) (lf 138001460740158) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 991336) (lf 1008926169741606936)) (node (node (lf 1433767) (lf 8486529214475047567450) (lf 1433767) (lf 1433767)) (node (lf 16175079629) (lf 7453151215494289850380) (lf 16175079629) (lf 16175079629)) (lf 3277089) (lf 1035913684658733084))) (node (node (node (lf 42333143965709) (lf 9150566944242804670516) (lf 42333143965709) (lf 42333143965709)) (node (lf 132504104607889) (lf 134699570216972) (lf 132504104607889) (lf 132504104607889)) (node (lf 15504007363) (lf 87967910117408) (lf 15504007363) (lf 15504007363)) (lf 136347495383047)) (node (node (lf 117108525670533) (lf 136347898544186) (lf 117108525670533) (lf 117108525670533)) (node (lf 141300197630113) (lf 137999850127398) (lf 141300197630113) (lf 141300197630113)) (node (lf 69826438291535) (lf 1071953475720249392) (lf 69826438291535) (lf 69826438291535)) (lf 981883680853491736)) (node (node (lf 105563922071696) (lf 1080973869248757832) (lf 105563922071696) (lf 105563922071696)) (node (lf 58829979623499) (lf 134706147213382) (lf 58829979623499) (lf 58829979623499)) (lf 69826908110942) (lf 126452293746712)) (node (node (lf 101166211170440) (lf 8855464099248444571744) (lf 101166211170440) (lf 101166211170440)) (node (lf 5704925204) (lf 7453250294686092181516) (lf 5704925204) (lf 5704925204)) (lf 3244337) (lf 7379562415175108132908)))) (node (node (node (node (lf 286739) (lf 1008900882987483180) (lf 286739) (lf 286739)) (node (lf 26391299309580) (lf 1117019159479009382) (lf 26391299309580) (lf 26391299309580)) (node (lf 51683154083914) (lf 7453205263087864905748) (lf 51683154083914) (lf 51683154083914)) (lf 3293535)) (node (node (lf 253969) (lf 954868679756480570) (lf 253969) (lf 253969)) (node (lf 1098977826827436180) (lf 1130496975293464602) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 61029808136231) (lf 828759099599880230) (lf 61029808136231) (lf 61029808136231)) (lf 1080980466318344203)) (node (node (lf 1786011) (lf 981890280339488832) (lf 1786011) (lf 1786011)) (node (lf 55531042086981) (lf 1103486374122078256) (lf 55531042086981) (lf 55531042086981)) (node (lf 17248952497) (lf 909831585313407038) (lf 17248952497) (lf 17248952497)) (lf 900825483422728216)) (node (node (lf 1351717) (lf 1117004865827848268) (lf 1351717) (lf 1351717)) (node (lf 13758980293) (lf 7453232278088559411208) (lf 13758980293) (lf 13758980293)) (lf 3318163) (lf 8412580074508629049372))) (node (node (node (lf 4630683653) (lf 7379562419573154644020) (lf 4630683653) (lf 4630683653)) (node (lf 16040468655) (lf 1130494775062216712) (lf 16040468655) (lf 16040468655)) (node (lf 14832803997) (lf 828753601236353050) (lf 14832803997) (lf 14832803997)) (lf 864776894657298443)) (node (node (lf 10805715085) (lf 112158642372666) (lf 10805715085) (lf 10805715085)) (node (lf 16711622837) (lf 1130500274231050272) (lf 16711622837) (lf 16711622837)) (node (lf 66527500755017) (lf 828759099868315690) (lf 66527500755017) (lf 66527500755017)) (lf 125352782102539)) (node (node (lf 121506840682637) (lf 105561572851776) (lf 121506840682637) (lf 121506840682637)) (node (lf 125907840311429) (lf 138002266783818) (lf 125907840311429) (lf 125907840311429)) (lf 2040053) (lf 1117002666804314136)) (node (node (lf 15369412773) (lf 8855473099850629562452) (lf 15369412773) (lf 15369412773)) (node (lf 7449862223) (lf 909801898499457032) (lf 7449862223) (lf 7449862223)) (lf 3260687) (lf 8855419025868775440412))) (node (node (node (lf 9739988966106397196292) (lf 9150503893848021368884) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 132503030849709) (lf 1130534357481406472) (lf 132503030849709) (lf 132503030849709)) (node (lf 15101304993) (lf 765699902281170976) (lf 15101304993) (lf 15101304993)) (lf 1026919677798285323)) (node (node (lf 29139004465171) (lf 125351439925306) (lf 29139004465171) (lf 29139004465171)) (node (lf 12953575599) (lf 1130507971080994852) (lf 12953575599) (lf 12953575599)) (node (lf 16175177901) (lf 1071950177185366058) (lf 16175177901) (lf 16175177901)) (lf 1080949679992307736)) (node (node (lf 35736342732825) (lf 8486511190180933402696) (lf 35736342732825) (lf 35736342732825)) (node (lf 57729259987013) (lf 134703328313412) (lf 57729259987013) (lf 57729259987013)) (lf 2056429) (lf 119855223881752)) (node (node (lf 12416508069) (lf 1035947768177016922) (lf 12416508069) (lf 12416508069)) (node (lf 15101141137) (lf 6272586616372495335436) (lf 15101141137) (lf 15101141137)) (lf 3211559) (lf 1116978477951549468))) (node (node (node (lf 81000834017446539126980612) (lf 1008905279691817012) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3557187619) (lf 137998105378828) (lf 3557187619) (lf 3557187619)) (node (lf 57731139018789) (lf 7453232293481722200100) (lf 57731139018789) (lf 57731139018789)) (lf 981890277923356679)) (node (node (lf 116558702747780) (lf 900825485704495168) (lf 116558702747780) (lf 116558702747780)) (node (lf 1153027620231053472) (lf 1130534359494672422) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 131957436235982) (lf 909834889216999492) (lf 131957436235982) (lf 131957436235982)) (lf 98963160465432)) (node (node (lf 123158188531856) (lf 1080973870188331080) (lf 123158188531856) (lf 123158188531856)) (node (lf 99740291233317385855918090) (lf 1130534361910591562) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 17249018097) (lf 136347898544152)) (node (node (lf 58827831877675) (lf 1035951068054077536) (lf 58827831877675) (lf 58827831877675)) (node (lf 14832803989) (lf 101164465766412) (lf 14832803989) (lf 14832803989)) (lf 3244351) (lf 864785693569187884)))) (node (node (node (node (lf 1335429) (lf 8855473077860397006892) (lf 1335429) (lf 1335429)) (node (lf 95119232770189) (lf 1117019159881777254) (lf 95119232770189) (lf 95119232770189)) (node (lf 137453719216330) (lf 765693305211404308) (lf 137453719216330) (lf 137453719216330)) (lf 3309929)) (node (node (lf 1433745) (lf 105560230330426) (lf 1433745) (lf 1433745)) (node (lf 1564857) (lf 1130507970409906202) (lf 1564857) (lf 1564857)) (node (lf 4058752127208773959718) (lf 882806693175001126) (lf 4058752127208773959718) (lf 4058752127208773959718)) (lf 1035947767908483083)) (node (node (lf 15944730714125) (lf 9150593972437638709312) (lf 15944730714125) (lf 15944730714125)) (node (lf 117111478853827) (lf 134701986136112) (lf 117111478853827) (lf 117111478853827)) (node (lf 974899) (lf 111056983244870) (lf 974899) (lf 974899)) (lf 1026926274868150296)) (node (node (lf 10773132750418740527108) (lf 9150566961834990714964) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 14832738501) (lf 828759097586614280) (lf 14832738501) (lf 14832738501)) (lf 3227913) (lf 864776898818342940))) (node (node (node (lf 11074084997) (lf 8412580087702768582708) (lf 11074084997) (lf 11074084997)) (node (lf 16040452263) (lf 134702523547656) (lf 16040452263) (lf 16040452263)) (node (lf 69825498701903) (lf 7453277323980437848090) (lf 69825498701903) (lf 69825498701903)) (lf 85770362912779)) (node (node (lf 11879456905) (lf 1117009263874179130) (lf 11879456905) (lf 11879456905)) (node (lf 34088820293658) (lf 1103492970118201376) (lf 34088820293658) (lf 34088820293658)) (node (lf 66528037642313) (lf 909828291207708714) (lf 66528037642313) (lf 66528037642313)) (lf 126452293746695)) (node (node (lf 990879889489084556) (lf 9150503904843137646664) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 8412634141899923931268) (lf 134706147819630) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 8523817079) (lf 1117004865827602456)) (node (node (lf 125906229436549) (lf 1117009263874359380) (lf 125906229436549) (lf 125906229436549)) (node (lf 13893214409) (lf 6051198665889813790732) (lf 13893214409) (lf 13893214409)) (lf 3195157) (lf 8855446047466539712540))) (node (node (node (lf 9740205143287027277830) (lf 8486457135990288580660) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 12953460909) (lf 1130493675819008012) (lf 12953460909) (lf 12953460909)) (node (lf 1859683) (lf 101165807747104) (lf 1859683) (lf 1859683)) (lf 98964502642699)) (node (node (lf 29138736029701) (lf 1080990361923141690) (lf 29138736029701) (lf 29138736029701)) (node (lf 4362584112) (lf 1130500274633703462) (lf 4362584112) (lf 4362584112)) (node (lf 1080994217999302828) (lf 101166881767472) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 94561892663320)) (node (node (lf 53328528744465) (lf 1026930673317609544) (lf 53328528744465) (lf 53328528744465)) (node (lf 57179504148488) (lf 134703328591940) (lf 57179504148488) (lf 57179504148488)) (lf 2105565) (lf 1117015860944044056)) (node (node (lf 12416508041) (lf 1080983764853407834) (lf 12416508041) (lf 12416508041)) (node (lf 1008919579920498832) (lf 7453205258689818394636) (lf 1008919579920498832) (lf 1008919579920498832)) (lf 3326247) (lf 9150395803058917769260))) (node (node (node (lf 112710479126669) (lf 8486529193584326639668) (lf 112710479126669) (lf 112710479126669)) (node (lf 12148170915) (lf 1103472078591655956) (lf 12148170915) (lf 12148170915)) (node (lf 57181383196708) (lf 828759099465662500) (lf 57181383196708) (lf 57181383196708)) (lf 105560230330379)) (node (node (lf 2147688468) (lf 8265096213702441074752) (lf 2147688468) (lf 2147688468)) (node (lf 5033730115) (lf 138001058709546) (lf 5033730115) (lf 5033730115)) (node (lf 1080995317645164718) (lf 12348801094) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 105557411708952)) (node (node (lf 2886000675) (lf 9150566957436944203852) (lf 2886000675) (lf 2886000675)) (node (lf 120410416439491) (lf 134706147213416) (lf 120410416439491) (lf 120410416439491)) (lf 17248952513) (lf 8486276978811053899804)) (node (node (lf 10994736881380184383498) (lf 1117015861346893920) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 1745097) (lf 882782497476739084) (lf 1745097) (lf 1745097)) (lf 3195205) (lf 900814491930394668)))) (node (node (node (node (lf 1089541) (lf 1116987273641803820) (lf 1089541) (lf 1089541)) (node (lf 792728653582860428) (lf 1117024657439916144) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 15101305051) (lf 101165002440724) (lf 15101305051) (lf 15101305051)) (lf 3342703)) (node (node (lf 1187857) (lf 1008916274136809530) (lf 1187857) (lf 1187857)) (node (lf 1564839) (lf 1130514567479771162) (lf 1564839) (lf 1564839)) (node (lf 15503999142) (lf 101166210678822) (lf 15503999142) (lf 15503999142)) (lf 1035951066443415563)) (node (node (lf 15944663597068) (lf 9150611986836148224064) (lf 15944663597068) (lf 15944663597068)) (node (lf 125908377182403) (lf 138000521216048) (lf 125908377182403) (lf 125908377182403)) (node (lf 64877763379250) (lf 130849266532422) (lf 64877763379250) (lf 64877763379250)) (lf 105561572507672)) (node (node (lf 12148056227) (lf 8855446078252865290324) (lf 12148056227) (lf 12148056227)) (node (lf 15906480269) (lf 909828288926007304) (lf 15906480269) (lf 15906480269)) (lf 3178765) (lf 918820094346887196))) (node (node (node (lf 13221601413) (lf 864790092957876276) (lf 13221601413) (lf 13221601413)) (node (lf 62126769446957) (lf 1103489669972656136) (lf 62126769446957) (lf 62126769446957)) (node (lf 105785658228184424664121374) (lf 909811792090808346) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 94565113888779)) (node (node (lf 1450129) (lf 1080983764853276730) (lf 1450129) (lf 1450129)) (node (lf 35738356244511) (lf 137999447556128) (lf 35738356244511) (lf 35738356244511)) (node (lf 61030076604459) (lf 882798990151155754) (lf 61030076604459) (lf 61030076604459)) (lf 774704900767711256)) (node (node (lf 4228128799) (lf 8855392028460266979400) (lf 4228128799) (lf 4228128799)) (node (lf 43435608825923) (lf 134702925660222) (lf 43435608825923) (lf 43435608825923)) (lf 2039929) (lf 1035944469373550616)) (node (node (lf 1324114368157466630) (lf 1117009264277127252) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 16174932169) (lf 828743704692031500) (lf 16174932169) (lf 16174932169)) (lf 3293467) (lf 1026906485403975708))) (node (node (node (lf 221195) (lf 8265123228703135580212) (lf 221195) (lf 221195)) (node (lf 132503030833297) (lf 1103478675124649996) (lf 132503030833297) (lf 132503030833297)) (node (lf 106993846205060452603936802) (lf 7453340377673756033056) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 125351036928011)) (node (node (lf 83418980732527781374738436) (lf 136347495776314) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 106115691389089) (lf 1130511269750145062) (lf 106115691389089) (lf 106115691389089)) (node (lf 69826572574823) (lf 882802290967740464) (lf 69826572574823) (lf 69826572574823)) (lf 864790088797028376)) (node (node (lf 87046200935750735069642768) (lf 1035937872572366920) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1646729) (lf 138002265882694) (lf 1646729) (lf 1646729)) (lf 1153058959936815324) (lf 1117018059967332376)) (node (node (lf 12416589961) (lf 1080983765792981082) (lf 12416589961) (lf 12416589961)) (node (lf 1080987069563076752) (lf 747674508655378444) (lf 1080987069563076752) (lf 1080987069563076752)) (lf 3260715) (lf 1035922479140782124))) (node (node (node (lf 112711552966797) (lf 8855473082258443518004) (lf 112711552966797) (lf 112711552966797)) (node (lf 3557179412) (lf 138001058529300) (lf 3557179412) (lf 3557179412)) (node (lf 1099004218327990436) (lf 1071957877390688292) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 981896874993221643)) (node (node (lf 50031738740763) (lf 9150539929242110165056) (lf 50031738740763) (lf 50031738740763)) (node (lf 15235375299) (lf 138000118366250) (lf 15235375299) (lf 15235375299)) (node (lf 7584202856) (lf 111063023288394) (lf 7584202856) (lf 7584202856)) (lf 119852807700504)) (node (node (lf 6644129827) (lf 8486529206778466173004) (lf 6644129827) (lf 6644129827)) (node (lf 119860459299010) (lf 7453151213295266594824) (lf 119860459299010) (lf 119860459299010)) (lf 3187075) (lf 8412526031313100505116)) (node (node (lf 11544125602) (lf 1035953267077333092) (lf 11544125602) (lf 11544125602)) (node (lf 2040009) (lf 1071933684510670860) (lf 2040009) (lf 2040009)) (lf 3227975) (lf 8265123224305089069100))))) (node (node (node (node (node (lf 548871) (lf 8412724198492798189612) (lf 548871) (lf 548871)) (node (lf 24741897609229) (lf 1080989263351119972) (lf 24741897609229) (lf 24741897609229)) (node (lf 1794139) (lf 7453178241490100633620) (lf 1794139) (lf 1794139)) (lf 3260747)) (node (node (lf 918828892453707908) (lf 9150666023434607001652) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1098979476296319140) (lf 1130491477735243802) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 61029942616103) (lf 828755801064947750) (lf 61029942616103) (lf 61029942616103)) (lf 1026937269984591883)) (node (node (lf 1278107) (lf 981890278997311552) (lf 1278107) (lf 1278107)) (node (lf 46734412161093) (lf 1130534359763107882) (lf 46734412161093) (lf 46734412161093)) (node (lf 17248952559) (lf 909831583300108350) (lf 17248952559) (lf 17248952559)) (lf 131948912001048)) (node (node (lf 11476983971) (lf 8855473095452583051340) (lf 11476983971) (lf 11476983971)) (node (lf 5167988748) (lf 7453205256490795139080) (lf 5167988748) (lf 5167988748)) (lf 3260675) (lf 981870486714007580))) (node (node (node (lf 1409392645) (lf 1008905279020417076) (lf 1409392645) (lf 1409392645)) (node (lf 11879702699) (lf 1130491476527284232) (lf 11879702699) (lf 11879702699)) (node (lf 15101305037) (lf 7453340371076686266388) (lf 15101305037) (lf 15101305037)) (lf 126450682494987)) (node (node (lf 3288473609) (lf 981896874993221690) (lf 3288473609) (lf 3288473609)) (node (lf 1581241) (lf 1130494776672829472) (lf 1581241) (lf 1581241)) (node (lf 57731273498697) (lf 909818390502785062) (lf 57731273498697) (lf 57731273498697)) (lf 125351439925259)) (node (node (lf 121506572230797) (lf 1035933475868033088) (lf 121506572230797) (lf 121506572230797)) (node (lf 125907571875973) (lf 16443179078) (lf 125907571875973) (lf 125907571875973)) (lf 2056371) (lf 1035937872303685656)) (node (node (lf 11611185285) (lf 9150611997831264501844) (lf 11611185285) (lf 11611185285)) (node (lf 7449731147) (lf 7453340364479616499720) (lf 7449731147) (lf 7449731147)) (lf 3162383) (lf 9150539909450900865052))) (node (node (node (lf 319495) (lf 9150485879449511854132) (lf 319495) (lf 319495)) (node (lf 1369155863667154960) (lf 137997836861448) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 6510329888) (lf 828753601639006240) (lf 6510329888) (lf 6510329888)) (lf 918833285130780683)) (node (node (lf 5570256915) (lf 123152416636986) (lf 5570256915) (lf 5570256915)) (node (lf 11732696719620923932702) (lf 1103478676735262756) (lf 11732696719620923932702) (lf 11732696719620923932702)) (node (lf 58830449360938) (lf 1071950177185087530) (lf 58830449360938) (lf 58830449360938)) (lf 981870486713761816)) (node (node (lf 1318945) (lf 9150566955237920948296) (lf 1318945) (lf 1318945)) (node (lf 12027736546106405347334) (lf 134702925938750) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 140754200461496) (lf 1026940568519524376)) (node (node (lf 15503581351) (lf 8855464095949909688410) (lf 15503581351) (lf 15503581351)) (node (lf 15101173905) (lf 666609716973174796) (lf 15101173905) (lf 15101173905)) (lf 3195173) (lf 1116978477548781596))) (node (node (node (lf 42334217805837) (lf 981883683269722164) (lf 42334217805837) (lf 42334217805837)) (node (lf 8855301943827497320592) (lf 137998105100300) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 15504007331) (lf 909815091967901728) (lf 15504007331) (lf 15504007331)) (lf 136347495383051)) (node (node (lf 117110136348821) (lf 7822320312737077985344) (lf 117110136348821) (lf 117110136348821)) (node (lf 869299194036617376) (lf 134701315325990) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 13503584177088541540430) (lf 909831590682116158) (lf 13503584177088541540430) (lf 13503584177088541540430)) (lf 1008905279020367896)) (node (node (lf 123156108116112) (lf 1117002666804592712) (lf 123156108116112) (lf 123156108116112)) (node (lf 58829979639883) (lf 138004682096710) (lf 58829979639883) (lf 58829979639883)) (lf 69826908110910) (lf 136347495776280)) (node (node (lf 101166882275464) (lf 9150612004428334268512) (lf 101166882275464) (lf 101166882275464)) (node (lf 46734747664404) (lf 828759097855049740) (lf 46734747664404) (lf 46734747664404)) (lf 3309873) (lf 7822284272944942678060)))) (node (node (node (node (lf 548883) (lf 1026915280154820652) (lf 548883) (lf 548883)) (node (lf 24741830492172) (lf 126452293779558) (lf 24741830492172) (lf 24741830492172)) (node (lf 51683154083866) (lf 7453223277486374420500) (lf 51683154083866) (lf 51683154083866)) (lf 3318163)) (node (node (lf 647185) (lf 981890277923356730) (lf 647185) (lf 647185)) (node (lf 1098979476296204436) (lf 1103478676064174106) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 65427854647335) (lf 792724798580326438) (lf 65427854647335) (lf 65427854647335)) (lf 116556688949259)) (node (node (lf 1286173) (lf 8412724209487914467392) (lf 1286173) (lf 1286173)) (node (lf 55531042021381) (lf 1130507971886301232) (lf 55531042021381) (lf 55531042021381)) (node (lf 1153054011731837104) (lf 1071961172301643838) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 918839882200645656)) (node (node (lf 29140078338083) (lf 9150666036628746534988) (lf 29140078338083) (lf 29140078338083)) (node (lf 15906480331) (lf 747672311913824264) (lf 15906480331) (lf 15906480331)) (lf 3350935) (lf 8486367050803601473564))) (node (node (node (lf 4630814725) (lf 7822284277342989189172) (lf 4630814725) (lf 4630814725)) (node (lf 11745452199) (lf 1130496974085505032) (lf 11745452199) (lf 11745452199)) (node (lf 14832738461) (lf 7453232287984164061210) (lf 14832738461) (lf 14832738461)) (lf 981870486713761803)) (node (node (lf 11879456909) (lf 981901273039798330) (lf 11879456909) (lf 11879456909)) (node (lf 16711688377) (lf 138001058627616) (lf 16711688377) (lf 16711688377)) (node (lf 66528037642341) (lf 792726997603581994) (lf 66528037642341) (lf 66528037642341)) (lf 126450951569419)) (node (node (lf 121506572181645) (lf 9150666030031676768320) (lf 121506572181645) (lf 121506572181645)) (node (lf 125908377182341) (lf 16845832286) (lf 125908377182341) (lf 125908377182341)) (lf 2007269) (lf 109959619084312)) (node (node (lf 15369281669) (lf 9150621005030519259220) (lf 15369281669) (lf 15369281669)) (node (lf 1695947) (lf 8781559980984648679432) (lf 1695947) (lf 1695947)) (lf 3293455) (lf 9150566931048665137180))) (node (node (node (lf 79791760533807327459983364) (lf 8043735278220454035508) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12953460911) (lf 1130488178260787212) (lf 12953460911) (lf 12953460911)) (node (lf 2105569) (lf 7453250305681208459296) (lf 2105569) (lf 2105569)) (lf 98963160465419)) (node (node (lf 46732801122323) (lf 1117018059967332410) (lf 46732801122323) (lf 46732801122323)) (node (lf 12886466734) (lf 137999715909668) (lf 12886466734) (lf 12886466734)) (node (lf 15906676941) (lf 882806693846089776) (lf 15906676941) (lf 15906676941)) (lf 1116978477548142616)) (node (node (lf 53328528777241) (lf 9150593976835685220424) (lf 53328528777241) (lf 53328528777241)) (node (lf 40136939708425) (lf 138001863196740) (lf 40136939708425) (lf 40136939708425)) (lf 2056413) (lf 1026943867054456856)) (node (node (lf 11208532105) (lf 8855473103149164445786) (lf 11208532105) (lf 11208532105)) (node (lf 16174882961) (lf 7453178237092054122508) (lf 16174882961) (lf 16174882961)) (lf 3227943) (lf 7379508371979579588652))) (node (node (node (lf 81000834017453136398098442) (lf 8855446060660679245876) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 3557187603) (lf 1130534357749841932) (lf 3557187603) (lf 3557187603)) (node (lf 57181383442500) (lf 828755800930730020) (lf 57181383442500) (lf 57181383442500)) (lf 981890277923356683)) (node (node (lf 116560313417877) (lf 9150485886046581620800) (lf 116560313417877) (lf 116560313417877)) (node (lf 1153027619828400288) (lf 1103478677137915946) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 131957436235950) (lf 107764488405060) (lf 131957436235950) (lf 131957436235950)) (lf 1080962874132037656)) (node (node (lf 1335331) (lf 1117002667207360584) (lf 1335331) (lf 1335331)) (node (lf 99740291233317385788735498) (lf 16442523742) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 17249018081) (lf 6641602571436743295004)) (node (node (lf 58827831861283) (lf 1117015860944126048) (lf 58827831861283) (lf 58827831861283)) (node (lf 14295802005) (lf 101164465848332) (lf 14295802005) (lf 14295802005)) (lf 3277119) (lf 9150449846254446313516)))) (node (node (node (node (lf 1597573) (lf 9150620983040286703660) (lf 1597573) (lf 1597573)) (node (lf 97318390243469) (lf 1117024657037197418) (lf 97318390243469) (lf 97318390243469)) (node (lf 137453719216282) (lf 7453250299084138692628) (lf 137453719216282) (lf 137453719216282)) (lf 3342697)) (node (node (lf 1695889) (lf 1116998268757737530) (lf 1695889) (lf 1695889)) (node (lf 1515687) (lf 1130511268944838682) (lf 1515687) (lf 1515687)) (node (lf 4353927054535982366758) (lf 101166210400294) (lf 4353927054535982366758) (lf 4353927054535982366758)) (lf 119853881704459)) (node (node (lf 18143888187405) (lf 1008911878103760960) (lf 18143888187405) (lf 18143888187405)) (node (lf 125907571876035) (lf 138000521019440) (lf 125907571876035) (lf 125907571876035)) (node (lf 811091) (lf 111057654333510) (lf 811091) (lf 811091)) (lf 1035933474257109016)) (node (node (lf 10773348923200854310916) (lf 8412724220483030745172) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15906480325) (lf 792708308187611144) (lf 15906480325) (lf 15906480325)) (lf 3260681) (lf 9150485866255372320796))) (node (node (node (lf 13221568645) (lf 864790091615698996) (lf 13221568645) (lf 13221568645)) (node (lf 16040583343) (lf 138001058430984) (lf 16040583343) (lf 16040583343)) (node (lf 69825498701855) (lf 909828290133966874) (lf 69825498701855) (lf 69825498701855)) (lf 94561892663303)) (node (node (lf 1187977) (lf 1026940568519524410) (lf 1187977) (lf 1187977)) (node (lf 34088820228122) (lf 1130514567882424352) (lf 34088820228122) (lf 34088820228122)) (node (lf 13282160193960349040712) (lf 101166479114282) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 126452293746699)) (node (node (lf 990878240020267148) (lf 918844283602698312) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8412670170696942895236) (lf 138004682702958) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 8121147495) (lf 981901273039798296)) (node (node (lf 8412526040113556504708) (lf 116556689129556) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15101190349) (lf 6124985642184786214924) (lf 15101190349) (lf 15101190349)) (lf 3162395) (lf 9150593952646429409308))) (node (node (node (lf 9731907717) (lf 8855392017465150701620) (lf 9731907717) (lf 9731907717)) (node (lf 11879686289) (lf 1130494775330652172) (lf 11879686289) (lf 11879686289)) (node (lf 6913040483) (lf 909828290536620064) (lf 6913040483) (lf 6913040483)) (lf 105557411708939)) (node (node (lf 46732801155093) (lf 1117019159478976570) (lf 46732801155093) (lf 46732801155093)) (node (lf 4362584096) (lf 134702523793446) (lf 4362584096) (lf 4362584096)) (node (lf 1957999) (lf 1071957878195994672) (lf 1957999) (lf 1957999)) (lf 954857684640038936)) (node (node (lf 53330676293657) (lf 8855464086054305038408) (lf 53330676293657) (lf 53330676293657)) (node (lf 1646789) (lf 138001863475268) (lf 1646789) (lf 1646789)) (lf 2007277) (lf 123153758814232)) (node (node (lf 12416589989) (lf 1117012562409242714) (lf 12416589989) (lf 12416589989)) (node (lf 1080977173958426768) (lf 828752500785184780) (lf 1080977173958426768) (lf 1080977173958426768)) (lf 3162411) (lf 864785690750566444))) (node (node (node (lf 95118293049477) (lf 8855464075059188760628) (lf 95118293049477) (lf 95118293049477)) (node (lf 1466531) (lf 1103478675661520916) (lf 1466531) (lf 1466531)) (node (lf 125909316706469) (lf 101166076182564) (lf 125909316706469) (lf 125909316706469)) (lf 1080969471201902603)) (node (node (lf 1269787) (lf 8412670166292385923136) (lf 1269787) (lf 1269787)) (node (lf 5033746499) (lf 1130507971483648042) (lf 5033746499) (lf 5033746499)) (node (lf 131407076245678) (lf 12348883014) (lf 131407076245678) (lf 131407076245678)) (lf 109955995090968)) (node (node (lf 3422871587) (lf 981896877409255500) (lf 3422871587) (lf 3422871587)) (node (lf 981897982156300482) (lf 138004682096744) (lf 981897982156300482) (lf 981897982156300482)) (lf 17248821441) (lf 9150359765465805717532)) (node (node (lf 10994736881380117200906) (lf 1035953265735155812) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 2040021) (lf 7453367388276404027404) (lf 2040021) (lf 2040021)) (lf 3342661) (lf 9150503889449974857772)))) (node (node (node (node (lf 872488965) (lf 94566456573996) (lf 872488965) (lf 872488965)) (node (lf 1062946280693907620) (lf 1130480481410842632) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14832853205) (lf 909828289731313684) (lf 14832853205) (lf 14832853205)) (lf 3162487)) (node (node (lf 1140957193) (lf 1026930672914726970) (lf 1140957193) (lf 1140957193)) (node (lf 104465954128038) (lf 137999044821018) (lf 104465954128038) (lf 104465954128038)) (node (lf 15973802150) (lf 1071957877524906022) (lf 15973802150) (lf 15973802150)) (lf 123152416636939)) (node (node (lf 17594132365324) (lf 1026926276613275712) (lf 17594132365324) (lf 17594132365324)) (node (lf 117111747322053) (lf 138000521297968) (lf 117111747322053) (lf 117111747322053)) (node (lf 2056437) (lf 1071967769371328586) (lf 2056437) (lf 2056437)) (lf 954873077803057176)) (node (node (lf 15369281699) (lf 9150593983432754987092) (lf 15369281699) (lf 15369281699)) (node (lf 8707854107422429315212) (lf 101164197412872) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3195149) (lf 8043735265026314502172))) (node (node (node (lf 11074183301) (lf 8043681235024925491252) (lf 11074183301) (lf 11074183301)) (node (lf 62125695672337) (lf 134699301781512) (lf 62125695672337) (lf 62125695672337)) (node (lf 12913288357382577569822) (lf 909811793433018394) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 1116987273641295879)) (node (node (lf 1812111379) (lf 1117012562409111610) (lf 1812111379) (lf 1812111379)) (node (lf 69823350956091) (lf 1130534359092019232) (lf 69823350956091) (lf 69823350956091)) (node (lf 58830516477995) (lf 7453367404769078444074) (lf 58830516477995) (lf 58830516477995)) (lf 810733698323546136)) (node (node (lf 6375612447) (lf 9150539933640156676168) (lf 6375612447) (lf 6375612447)) (node (lf 56629748359235) (lf 138001460543550) (lf 56629748359235) (lf 56629748359235)) (lf 8121139304) (lf 1080980466318344216)) (node (node (lf 161635054706694) (lf 8412724223781565628506) (lf 161635054706694) (lf 161635054706694)) (node (lf 16175079631) (lf 7010429357724455305228) (lf 16175079631) (lf 16175079631)) (lf 3178785) (lf 1035913683316555804))) (node (node (node (lf 352267) (lf 8412697181293080428596) (lf 352267) (lf 352267)) (node (lf 12953460881) (lf 1130500272888872972) (lf 12953460881) (lf 12953460881)) (node (lf 15504023779) (lf 882793492593016864) (lf 15504023779) (lf 15504023779)) (lf 7114014727)) (node (node (lf 83418980840616371454885892) (lf 8456585274) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 106115691323553) (lf 134701315047462) (lf 106115691323553) (lf 106115691323553)) (node (lf 69826572574799) (lf 909823886718713904) (lf 69826572574799) (lf 69826572574799)) (lf 900818886352863256)) (node (node (lf 87046201075363972919820304) (lf 8855473093253559795784) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1663051) (lf 16845094982) (lf 1663051) (lf 1663051)) (lf 69826975227967) (lf 125352782102552)) (node (node (lf 828759099600830600) (lf 1117012562812010586) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 6107603027) (lf 7453232280287582666764) (lf 6107603027) (lf 6107603027)) (lf 3309867) (lf 94565114003500))) (node (node (node (lf 774704907479523460) (lf 9150620987438333214772) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 29140413874196) (lf 1103489670777962516) (lf 29140413874196) (lf 29140413874196)) (node (lf 9003074083391570215076) (lf 7453340379872779288612) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 1026932871938015243)) (node (node (lf 85231410240267290920763402) (lf 954868682575216704) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 124258371535043) (lf 1103492970789290026) (lf 124258371535043) (lf 124258371535043)) (node (lf 62129789796400) (lf 1071967774337515594) (lf 62129789796400) (lf 62129789796400)) (lf 123151745237016)) (node (node (lf 11208532131) (lf 8855464088253328293964) (lf 11208532131) (lf 11208532131)) (node (lf 119860593516738) (lf 7453178234893030866952) (lf 119860593516738) (lf 119860593516738)) (lf 3195139) (lf 8486313007608072929308)) (node (node (lf 11678343330) (lf 1080989262411546724) (lf 11678343330) (lf 11678343330)) (node (lf 15101239497) (lf 909804097522712588) (lf 15101239497) (lf 15101239497)) (lf 3293511) (lf 8412697176895033917484))))))
set_option maxRecDepth 524288 in
private def p24759 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1efc184807d13091dd65718a431b86029c6a741ef901236b402f808b053a14942508d6106da2cdc2a488010fba204c40c81ef097a138c0588ddd15c62a7407e80fb1b361dd4053858d1a7120266d6805f053a378c29284a11ac22cdc1b6854f0a92363c6f581351bfe37c410280a310021f744098de10eea07bc04c80fb102a2a2c54388090292366a6f8c05f14ae293c5288dc3015204ec6bc48158a9220043ee8813102a1dd425e83c501f60dec54e4deb81160db459b8df11bd637fe1d68df387562d7a6f8cd61013a029c0518a1f0b1a114469f4deb9b1e36b402f829d1bc614942508d61166e0db46f880951bc208146f54df19b1e36b414e852509420db459b805f1bc635846f582051bfe37826f5c05f14ae293c5358df11b8537862a488010fba204c40c84db1bc136b614e8de3166e0db46d68deb1be537fe22882cd02d937f6049806b0b4e188c2ce4dfb81620e6401e80829bd708c40fd8deb1b1d36b60458dad046207ec0ff8d8f002a37e605580589b5b022c14e85250942358459b836d0a9a152c54680b70b1a36b428785f89bef028c10482449beb00c403f47c191b2136c46945f98a92273c46a80fb0f81163602c857d8a9e00c4019813681170a746f18b3706da0d2c6fa8d8f1aee022c52d8ad315fa028c1d5857d06ba28ba2bec01f1b6201440de8591002215f42fc8344811735846fa8d8f1aee36bc1a5829d0a4a128459b836d0a92022c1ae858d075e0dec1e08df7040a2056409881909b620526fbcde314ae299c50f8dc3075636c26fac34b053a14942508d6106da2cdc1ae8deb1b5e37d42c68ddd875e37722c6c5491ba216340538a23148634e425e89cc9ba30e9c1d58b5c8b1b378c2a4858d15c22a645ae8dc3097a173c46989cd0b0a03f46f6458d9bee370c2e98db10b1a290c2ff8dd09bef15245458ae3097a0bdc46989cd068a03f42c7c6010126163c2d84db18b96174c2be858d0b2217fc6d84df5853a37ac6f18b3706da37ce5698afd145e0eac0538d61151a36bc0df8b031be3173c0a18def8b0a37b62d580929bd708c40fd8215052a077a6f4c0930b4e16ac2be85850b2217f46d8cdb100a1379e31085fc9bc3358416782d1048e17842be85a70b96024c0df8de09bcb174c30785fe9bc7011c0248ae09bc303f45454dd9837a37160b781fe9b830a54597408b811637046e1829515b1370e0ba81bc9b83023c04585d30b1a17fc6e08295165137061a5834686db0a7459b8ad51b863704044809d1bb22bc41b68dc49ba30bdc1a2436d806205d46b08a911ba217342c0836d1639374e2468dd29ba3011c6e84dc5852a079a1b6cdcf0bb218146e28ddd163212f420481f306da08046efc381010537762a48d809bb707b446a4dd385ee0d226e0c29d15aa2cdc6e18dd915e205d46e98dcf008e06ec6b085cf152216142d58dc10125376611881fb042a0b3c6ebc2a703c1374e02e8dd29bab08c40ff4dd39ac22a426e8c1bd1b9b121c58f4dc3853a2cdc56a8d8f1aee2bc40ba80470376173c2c285ab0b9a16043028a5f00b6373c6e18093014237345564dcf87562c5a6e6cd611522363c6bb8af114be016c05d8b1d1b8a37246e5c2cd0135372605d8dc788a205b26e2c3ad075e2c6458b84bd05ee10241b74dc39ac22a446e0c143163936fe24683469b7b0e8405d809a9b7701a41218db98b3e36de31285e292630ebc04d4923926224a427089229b6b15342a5850e9b6716342f34db1800a0d126d7c05d00be2a326b6c1291ad935be02680931ade16426d6c4fb160936ae30c85ba9acf152c0568d669b53061c0ff4d9785a2365a6d3c5ab01360e840494da5812616ac6d1c5850b9e35d26d0c22b1b3f09541674d9d8742026a6cdc0471aff35fc0494d998b0a173c0dd4d839b06172a6cbc2431a9a06ea6cac6230b95364e15382ee9b2318942dc4d8f8a9a362e11082250462362a6c6c2251b1706040ff4d898c4617e2303c5b90b1318942d44007820216e42dd85810b1216a43038093000e0da26c3c22b05be0b3a2dfc5bf02b935fe6bf85ae821715240854d8585ba0b3a6c1c6230b2116d631285b49b030e441bd4d7f837635f62c685d29af711642604d798ba6024c2c685ae9aef08c40fd4d7582ea06ea6b9c2431ae3024c2f08d6f8c46169a6b6c03900fd35ae1d48b669ad30fbc0784d6785de0b3a6b2c1c90935358e29c85669ac3152408645418a6a150259bc295166d357e292849a9abb08dc1674d5b8a9a152c16682610a1e0ec427b4075885e01d26acc0fb0231355e299827305113556296856d0a8d354e0c1801a84cb055c16b425384ca094c04d4d518316261e11981f880eb058403a813487bb08bc0fc43d387a6025c1ee497f850603aa4bec97d12fe128c257898892ff263c252898692fb26044bf84a912f9353e1228d4d8b96352e31185e08bd3188c2f44d49812e059a0c2c0b300b1060e0c181850a55351e05d8d4586ba01626a1c0b302c9350621984469a7f02cc0b34d3d816634ca69dc22d09e9114e229844d0ab934e65218409148d34de29981ad090106d617c81b49a6b02dc699c35900b106d61c683af06ed068e0da81a3003534c6217855c9a5f0d942064d2d846607ea695c365098934a6213855c9a4f0d9420943cd87760f3404d4d258a86145413d4d23847a140a690c23d0415) (q (ReplayFast.packedGroup 6 0x8c0264e23960e08445684e21808a35ba70fc4bd16d13876022802506a6013a70dc2d3048d38661a783449ad70eb46b54df18c3217ba6edc5af03e2371630785de842306041084dbd81320f6a2f8c14100ba17c26d6c181044136a61138ad28c0317cc3004213842607ea2f8c2c501fe17c430785bc9b3f16a404946078562024c30380fe9ae32bc41588b0e842308440fe4d679be2056a6a7c5250939352e022809f00d2013c538cdeb0b41280e15881f0925b08ac167492980be07c2490c4e90a4a126248cc2bf05a9241e11381fe91b718642ee48a98bbe183c2d24829815e085c3df481f9b0e2a4240dc187045e07fa409c34f152d203e30c85ac8fdb1424279465f87be0f92304c5af01250f366b08a9284e309ac13e40cb9ac2032a0dcc5d71a96090a065c0cb101e2a541388527038a2a2c14f82a7054606e40f58233154618241e6865f12591826551865f11bd0f3615f8885057b09ac15c41b9808e2a346d781751ae1032e407860904e206e40658a8a83732a542a58da903721f7c40f82bf01aa1fb20dcc54d043e073454940cb8c12203c2a581b90196035615382e881972a2c023860904e215242a68813150e0af445d87df0cc2206c54985d30b9e0a8c307862110521c142c585db03ea2a340ff801902de060411280ad02ca04a403e8a7106fa22a406a80cb153a0d8c00942bd90262a1c4078a8b0c122a4454a8271057a0274053816502da288c1e6858c857b011c46d82bf057a206c2e9860f0b5e36f435c80929037011c40d48db808e090c2f286210b9e206e6ba81bb1b8a2a32409c80f1516011c3048a91152a09c42a4813d05a602a433a8907125a35cc21c8a9e901f18241388d611522356c6c7808b1c2e203c6b38e0c901f385c6ed46099ac209c440786091c2e147c2a588db04aa0b6c1308d7710362a3448c81c90a8e2a8440984a9103924665458775090613742778b3691b709c430488cd9c2e0b3a407c6091c2e367c40f46098c12147c29385250a9a358454a880f04b2233415f8a1911b60a7c0e581c9154211ec50784a31405236e28f85250a9a075c1548aa108f6286c2578a02919b358440782550492096429388db03920a7c4668aa091b713bc6d68aa2901f358454a86090a3e149c292854d103e0afc3f68261054e206c14f81cb03922a8423d88130946203a466c5250a3e075c2a6847b119a07443f6891904b224a4251849d1241233612a82af04c2206c40784af103918263ef825911b6358428f85250a9a2a4c0eb82a9154211ec46e84af119909c630482710a3e14942a68d611526075c544847b119a064415188288c1335845498a9104e2386454a88df1a9e18245448203151a08cc551865f8ac62a7a304c271040207341b58a8b0cc2197c3048a8c9a9f09c4330865f040207ec546820315120734545860982ea353c0fb436b830207f2138ce1b1c3a0ae41388d610402152454681fd03f6005400c8181030e025404c822704660dfc5448a8b15222a8c54e8209008e06ec03083a7149e174c041860f070218241b582f507322a5a70ec2011ac2387c15f8e21152638740e681d714462a2c5508a91008a029c6ba82050ba6293c307803b0b3202c40418399152e0d4c01280509c432a24549851f0a4a153423d82a7054620dc0c889189c3f147c292854d1c422a2471182a31c3d388e28f85270a4a15341438e1e9c432a4c10081d7054e2a444968205047a0b4c5278a19150e02b401d8083078a05b270fc885032211ec5014e1d83ba076c54882031511386e70c8d611529386670b8d61059e0a9c5494e17846e3856115808a9adb02b46b64e138732020a708ca8d097a2a726f1cd391445356e6bb82951ab608ec0458237059e0b446f1809d1c19383e24e84f69c1b0ec404d4de39bc6090c2f286210b9e382c6ba8ad89c17378c5698afd037e12245824d5b8476022c11b8d5d0392356c2774e0987522b82703c0ab1be9381616e8d428b13024c2c485d8958b188c2eb4a0b958a282c52d4e03846207fc0b78d9a9c0315241bd8db70702007c03541c182ea12340e04809808e35d440481be9bff18842e74ac5841208145624df18b8637ae3108594930b011c4c24de187562b826efc26b04f5376e15382ce9b6f15241bd839114cd36d605480a7144d36b6490892309ba24b26b8c1f31a9f17642c0c5810b9a35d252ac5d91b6e0912505c20314a906160198184930b0084026408b81162614505459f8c4a167a574cd710489282e14e8b3715c2121457449f79bba295a4c2c08b166e12342438b62902b2a2c2438aa09013123457e47dd81621efe01d807e8b0b024c2d585850b9e06fa3bac05f008e05d46e181f30b9a17e631285d888eb058c177436d808e370a045cd61166e0db414e854d0a9614942508dad1012022c2fc850f08e917e6101820100be378c2a484fb0f8208fc0f68a0f139a137c0588ddd0bf2024c07e8aa08bf3017c6f185a90b5616042c286050b9e370c5708ae315820bdc1b5803b1bbd11d66ed8a0a811720246d6805f053a378c6b08b3701162a2c0ba8dc30b9a16042ec81f3097a377454e41ef89b6274a045c54d1b5a07ac0f7821f031a06a4404808b053a378c29284a11ac22cdc1b680b11bba36d423a87bf0bf216343ba47bf89f62daa23ac549097a257446989cd141627dc07d84fb08ea) (ReplayFast.packedGroup 6 0x17402280930b5618842fe8e1501fa179c0228b3f15b6386459d42398a9202641bf82f905e2149425081eb1ad6050c02e804505760ac411c8e390126027c6db8e2b0ac6236424689f69c7314942508e390ac6236446f84d904a2238a71cc5ab0c4217f46b580451c722d9a1bec17d06fa2d2c700437d80de03f41be8e451c9e35ac02e81430bce011404985ab0c42173c0e0808b15b5393e0458b3e9c8b2d2c0be437d81fa05f4037814300ba0ac41be856311be149425088d909b2238c6f7c3af1c9d0df61be809f1c550df657681750a9235ac02280930b4e16a431186250b2217640f88b4b1642102c10282f914de0e4c1be4b4b875e2be605e809a8abf12245bb406f80de157c40d829d15ed157e07e806f0bce05f46b5814300ba15242af8af9013208c4113837f167e2b6c58782f9091a029c72d8b3a95f3157c0be85491bdd179e59b8b4a8abf01bc57b829515e901be0be80fd1ad6050c02e80450a92157c04c837f05f201bc40d822915fa2be45788025069e029c721406f82fa15242af809906fe00642f3822703fa01bc700cddd1cd101be10080fd0a9205f41bf82f91ad6050c02e80450126169c2d686230c3216442f7840b0ac63774165805d008a024c2d386230b3a15241bd838101f601bc7008a570bdb12342c2440b808a2d9c2058b588bcf03f458385ed013e39122afc17d01fa35ac0a1805d008a152472b85e710362bf404981b50abe2be272bc09d1261179e07e854902fa35ac0a1805d008a024c2d386230b3a179c2f68def83fe00646ccc3af06fd35fe00f806c8bdb158c07e8d6b00ba050c02280930b4e188c2ce854902fa14942508afd15a6123446c80fb1c8a0ebc00f8e4100d5179e02e8549160e07ec0ff8201003206041be8ad107020e44011806d14dd05f620485e71afe10246f78b010bce03f45b68d6b0286017402282b10ac617b41148b19014e05f22f6c0fd08122db42b18def16020ac40a18ae302ea01141658d990bd937be07e8d6b00ba050c2f380450812089c58c80a710362b8c5b68585090e2daa2f3c0fd081235ac0a1805d008a179c5808def1cae2d0472e80930b5618842e78e5e9cbb02940538e5d156d395e04d80bd1cad37be07e840916da179c5808d6b028601740228e61012602940538ab71632361c5a082b10ac637bc5ae892116d6121446c4e6181fa10242f38b010b5618842e78e171682397e5ab829d15c5385e2d7860f0c362db46b582b10ac62d745b68def09f2139c2428b6a9bdf237c29288e309b2126446c45e78812179c053809f1632084c5344d7f9c2e2d025abc0451ae9179e07e84091ad6050c02e8045103607fc571816f1afd03f602e80450a9203f42f38b57076639341bf8b5f16060be45a98025069e3774535809f16c608b411a8b1d15ca08140ba81f100a235366f585da96c70ecc72784f296af179c02e804516d22d5c1168235046e08cc58e8ae5168a2c0c053817502822d7c1d18d7909122dc25abc3b10bce2da402e804b09e6142458e8b7116ae05045a28295053a079a5abc4f709062d7c5a7c0a7074638ea570c2471a9a35d256ec2db165d179e02e81430bce08b411a823715ba2cfc5878adb1cca2d2256ec5e7046608d411680990812050c07e805d0a92399c1bd8ddd071a0dfc1788e611cd22b741e283c11cbe2b845a7835316c52b861a8834f16ad2b7602284ed09062b745708e63162d2b7602283a91bde2b72734c0a7013e297a56ec0450bfa173c1a2834f1b862b72730c14300ba01147228afd15f2027c00f83a91cc1399e11a822d16322b8c5b58b5d1ccb029c1d484891c75398e0ba84ed090606f46bc85cf0872188447185db0bda07c411e82c69cc30d3c7214e5b869e37a22f3c409028601740228e5b076213cc27c85091c9e2d0458c82cf014e0b4412385e70c1e16bc04983a916b9397e4528433113939766c38b189cb710241d884f31c9e39661d884f30a12392c04d8e5796322c0415d854b0a9a02ec0588ab705da394653482210faf08143eb4e4f8a92394c1bd4e4b8a9a07ec0ff809b0302393a6fec00f068503f607e8dfd1b8337045a24dfd8a9a0ac4581823303f607fc0c083b11ca103f672580fd1cae2cfa07ece4b081203ec07e805d008a15241d483b11cae38d46fe8b409caf0ec4292823709ee395614e849c9ca70f2404d4e4b88120ac47258afd1c9a2d72728c4f301361424727c0b10449393611981ff003215241d9837e9c970ac420480fb01fa0174022854907520ec47078b011c8a37f61bd809f003e0e046fe4e0f8762149440d82331c1d392611981fe9c8f37745354e35968a298c2048e349c8b2c0c52d84091bba2c022d8c5b1012505ee15884bd02f510fe2b1843e9c87024c2d386230b220142720c38106f538f60228e3c82f705ec46f4e3f81963844551436f897a0dba71ec0930abf169c3118591008a102e012834f00a105ee0fb855f081605ea71dc3511bd301146f44e3986860d3c5ac481385e20be4409834282fb024c2d686190bde0b2a0bdc17d02f614726e8cdd116ce0e8c5b64e378b4e024a71acddd16811f5e16982b10fad38ce6d78a8d02ea35e2718c3a9153138be1d48b3e9c5b09640fd4e2b9bba29ba714c54915ee2c042b1840913a538662468e189af335e40de4e25808a3892713cdeb0bc9015602280549c4b))) (q (ReplayFast.packedGroup 6 0x12fc163806f00ba011404985a90c4a16e42ec88d315b60ac40828103001a043c0f88201040a080c52bca570fba2b02469c5ab0c42173c5ab44bf9c1e2bdc0a084bf06a22c12163c0c5058e022c16380c5046e0ec427b8525093a0a4c58542c7818a0b1c58b45618936274a163c0c5161e050402e80450ac2024c2d486250c0a01bc469881b15e209741634561818a2c3c0a0805d008a024c2d486250b722c5c0628b0f028201bc02e8e0f15e235c42b0810502060d3c05f810f162629e45acc04107de03b2594c2bf048d07be0f789cc91a714942508549161e2b545908b1d1003158c24689d28ac3017402280c5012616ac31085fd0b5218942dc81eb00de35c46df44bf80ba011404985ab0c42173c2d386230b222b4c0288003037510fe2a489dd13aa13844e7425d961e05ec59040c584ba08a406283a115f1031612e80c50282234c6c385ec818b097414e80c504ba08a440d806f15f2031e57e80c7167e06d65af817b8a920ac42b188c0818f0ec45b340c584ba0a7412e822915f2017402280c501262d142d486250c0a0ec412e881b058d031612e8229103601bc02e80450762024c2d486250c0a031457b85e716960dbc5a040c580ba011404985a90c4a16e4037854902f60ac445d88c11c7a04142b1856116b2031c06281b51c2e12fc28e42c780de01745b98b03058e2da41b7c2f706dd05ee2d686190c1601bc21f817a8bdb05040a18b4484bb09742f68da904562d2c6e845ed8bda09741158af88bdb09746c3880104ba08ac16782db0bda2ca2557c22b059e0b6c6c38aae8bdb0ec412e8b3704560b3c16d8ad900ba01142f64801828604ec55d425d80de097405e8dc1074220026e0c25d168a097405e806f02863704400c7ed167e179c56d85490a4a123425089cd1172274c04d84db044e273c57b824d03da20026e0c25d15b6017402283af07622d0459f85e705ee123404985ab0c4217f41a2835116910976037825d074236a46b58b7307562d4a6d4c3a10fd9097603785491bb21fb412e8ae515da158c05e88c101360ac46d4425d828201740228dd90fda0974049448b960602f46e0425d80de152429284a116a6122c24689cd1172274c158856309b62c0c12e89ce891716a431285b9028201bc02e854916e605ec15888c1020a22e42b080c7018a122c28e47ed845a1fb26ecc3b111c6050402e8045012616b430c860b00de14942508ab10282017402280930b5618842e7809900de15246f7848d1172274c15885631bb22c0a6f7c14100ba011404985a90c4a16e4037854916e605ec1d78e17056222ec6f4c8c1020a12fc2b080c7018a14726e0c227013536fe6fe810496a715242928b5f16ce12842b189d31182276426c82b113ba2bf412ec22704b92b7602280930b4e188c2c88051000635e212ec1fb04ba026a558cae5087e2bb24fbc03d0101238e04c806f0a9214945af8b670942158c46089d913a60ac426c8afd1c5a277246fcad30426295a46aca6304262bda002c0930b4e16ac31186210b2217f4002834291a704ec14e8ab08f8315241bf461b8f8223522f7cb07042629ba2d7c23516c50016002805086c701141b1417b8b5618842e78b0710362bb40228e2301fb05c40dd40f98466392a037c0fd00de03e40bd82c71b810d8e2468d78858f0d8c02e8141058d0d8e04f8e46858f2dcc2a48b5f0756011404985a70c4616741638b1d1bba0ebc1be8a6a858f0b1c5b98b5f0756011404985ab0c4217f42f78b7316be0eac0228dbf15c905ee07e806f16e603e45af83ab00ba2c0c40d8ae5091a16bc0bd8b4502820d8a2d7c06f160603e40538e57044e2c721b1c2c71bd22d7a163c54916be0d3c0da8b5281f303f40378b730a4a2da407c80a5014e027c55d8b1d14d6361c5a28213160612f41588b5f09322dc424288d28427089c10940f980de2da407c8b4501fa01bc045822b15ba0b3a0bdc05d008a206c1188d7715ca07fc167820102de0b440dd85d30b96183c31185af0bc2024c121813b163a361c55d40f981fa01bc5b983a700ba01140a080930b5218942ec80f9103605ec581423983ee003407f40f981fa01bc5b983a700ba050402280930b5218942ec8ae501f22c0c25e82b102ea07da07cc06f15ca03f45b983a700ba0504022809301f22c7411c84fb16e108e604985ab0c42173c0becae9040207f40b781ba81f316a4312857f0b4e188c2ce806f00ba0114113821303f607fc535820102de007c6bf806906c603e4009406f81fa05f40378239058e186c04f829d1c69186e03780fd02fa08e41638d6b0286017402285490126169c311859d0c360a7458789f71c690df6102837c8c3705f411c85ef84522d2a163c14300ba0ac46f782291c0215246f7809906fe0be4178822903d635ac022854d012638542d585ad0b5e158c31086190c1e17f42f7861b058e377411087e311be139c70c823d162d237e2a688df0a96136428788e29c3301142738345047a0d3c5894def9cae07ac2a48d6b008a153404985ad0c3217bc5a58e150ac60b1c6ee81b5075e37bc110837b0136238c3f183c3047a2c4c452834f162d38566b580450126169c311859d1642152471589f7840a0ebc1bece411afd08e6037817d01fa0df411c89f7013e38d41158e0093ef03f40be806f06fa08e42a4809906fe0be41788d6b0286) (q (ReplayFast.packedGroup 6 0xbc440d85af018a01bc1b1806f008a35845488daf1546029c1d580930b5618842fe83af10261f02178c06f018a01bc17883639ac22a62178c211042635840da806f008a2a8c5488a8b102a0eac05383af0f820be454b834f15ba36c400481bc836b01bc02283b31c9a1f0417c8d61152e2a4454c8a8b151a00941a780a700a2164431185cb036a370a109c21305e20d8c40d8d61058d0dbe169815a86c708441788d611ba201bc5518a9d15160314246806100de2a440538e3b15410bc61098549021a0ec4108806f15222a7403082f1046a13dc2418aa1018a2d3a178c21100de2a440378a8b00c2031454f8e65154108460378549042209760868a948423031c108881b04520972108c211042735840378a988423031c109806f008a1524108837f00320bc46b08aa3151620541d583490bfe183c2e9890700de01146e18a8c8423031c6b08dd100de01145518a8b153a0b1c24682f704220d2454485ff02e2183c2e981bc858f01bc71f421384260264063881b04bb358403780cb15462d2c708421380de1524109810d1531084e04c8b4b00de03140638d610742026403780cb15462a2c54e8e1100c2084c0ff8a4f02de027c1b141b589122a820becd890b21031e1d887ec818b05146b08a9e80df031404e806f018e022c0bdc2371c19031e03780c5014a2aba037c0c5014e01bc0be80c702f6097458e417b818e01bc0be85490a4a06d41148b4b02f6179c5a08b3f097a2d2424c8485139905ee03781b504522d2c0638549056222ec163817b1c3d0b1e037817d036a152428f85250a9615340e581d108f62ddc24c8547116e22e425288be836b031c03780c5013e05f40da8a630bce37745a084bd15b6179c2a4852509422cfc24689cc836b152403780c7056205f446088bb0a4a128445c84e115da157c5b340c780de0314053817d0a92031c5878b2115e22c7440d856315aa06d46e689d2836b031405380c702fa2bc440d8d5e818f01bc062809f02fa14942f788d5036a206c1148b0316962be40638b050932121471441b5818a027c46f817d0bde01bc0da8b530a92149424684a113a6158c24541b580de05f42a485250942238c24689d3036a158c1a88b70836b15244e689d3128a136c1de843e82fb0ec43f680c5014e06d458782b100de027404d823515aa0294556808d00ba0114293829f1aea0a9c40485d2818b0314163808b058e05f41d080c5046e0b3c27b84f305a213e41b78b6303920f242c28e0915c916160228ae087932c641d28b1c86df08dc07c8b6306de2c02163c17d00de152416383c91ad6161415888bb1182138c5b9460585a6223a2c2c17d079235ac5a243c9858e05f42c2823516c60f2459f83a316810f261d084f316c601bc2a482b11cb222ec1b0809b0792229a2c2c17d0b0a38bc5a245858c0a0b1c2c2817d056201bc2a48ae5012201740228527053e35d415385d3111e183c16985bd1576040c52bc0bb11a7043c0b2460580de03140be83a1058e161430282b111a607ac2a4854d1b6e377410282210fb5234e0be83a516b9202630781650b7a043c08146058b0a0b1c0be83a9168a05f41d483a3018a01bc15881eb0a9215345b48ddd044229ac2f6c2050fb516160628b1702fa03141d48b1c858f05f41638d6b1be62dca205cdcf16410b1e0be80c501f20b1c57e436f874a2c0a163c3a9160503e61d080f8836b03e4578417d818a05f40da808a838308dc16782d1008a35d42e586230bc2091c27c83b109e506d60be829d02fa08dc1d88d4f09ed05f6163806f00ba01142f680930b5218942dc85d9038205f41b781b5167d0df60588084836b17b402e82b1020a040c00680bf021e07c41008205040606d4205436f82fa07042f6805d008a0b1c04985a90c4a18142d386230b3a01bc2a485850bce0dbc5a08ddd075e0df4531458582fa07042f6805d008a0b1c04985ab0c4217f42d486250bb216e40378549056222ec46081050206003c00680bf021e07c410082050406102c270834888172a145378ad1007e07ba0bec17d1036102c57a44bf89f62772205c29702f907062f6805d008a0b1c0be80930b5218942ec85b9046a070420583b109ee120c59f8e3b1691102e11a806f00ba0ac4082800d03e208141d88b6309ee026c72c8483016229b45a78a66838308d440d83b109ee120c57e8e3b160905f60be8b3f0bda017402284bf012616b430c860b00de2ac40be85ed00ba011425f80930b4e188c2f082c7018a01bc2a4854b0a9a16145b381c113b2136428789dc8383152427084dd165222ea0bec5ed00ba011425f80930b5618842e785a90c4a17642dc85a70c461644163817d08160ac456d81c10bcd102e29284a100de01742a488bb1182041408188b9001a02fc08784e103e22a142058201040a010453781ef816201fa0bec4bf0a4a12842f682c700de0174022854902fa2b6c57b85e7091a27346bc89d302de136c0fe820115d105f603784bf0bda017402280930b5a18643058ab1097e17b402e8045012616ac31085cf058e20240f784f902f907be29284a100de1524469848d03de10fa469c05d058e2dcc7328b769013202458344bf8bda12fc4698b3f00ba011404985a90c4a17642dc82c700de0ac40828103001a043c0f88201040a080c52b80451b49234e2f684bf0762031407c8afc897f) (ReplayFast.packedGroup 6 0x24c037823f0126206c2a681d305e20d8c0ea81cf043e2cb4158854916162cbc20487db04062b2a1b1c2f10562074c049881b00de0d8c1b381cd146d0d9e0378a330a921534514821f06cd0d8e0378d3885e3024c40d806f145e075457a41d38126074c03781d1146d08fe51d81d5164503e605b8058818b16240fb4093812603e454e806104262a5454f80c51546158c5498aa3152201bc511851f0a4a152c2a681db07922a242878aa108f62a5c27d846d140d031654a843d15262a2c54883b1153e38c4062806f1446147c292854d03b60f245448aa108f62a5c236823f05e2028c527803106c50bc60b880471af22ba42418203087613da11fca910762153427c82f109e6090411f8233043e1faa21eca8b15222a7c7188a95018a01bc51180470a960b4417481db1512122c2af8a4e887708cc5464093842603e454a8a8b15222a1c0548a9d00c204f40238a9f1c62024c2d386230bc2386c27c82f1154613ec55042f1808e0ec427984ed0466120c71940f9842603e45a082f1168a1024591806f1476147c292854d03b60f2459d847f1c1e2b3458785490a9a2bdc10f82030ffe11b45a443c9806e34d2178cb450812179c58785250a961534287849b169213ec21f41b5846613da07cc0f9042606d45b68b690ac62db458c8ae30a4a152c2a68560836b12fc0da80f904260bc41e4843b15ca14942a5854d0a1e126c5b884fb090e248c30d82bf142510ee292854b0a9a10f2178c14100de29345768b730166011c6b5840905e2076c568817102da06ec22085d30c1e183421d45618a1e126c5b584fb090e284a25fc54b0426035221ec50f093610f2245c209014635ca21ec5490812158c21f89d9081713644e943c996422c74204856316422b542a485251b9a15821b3c2030fb5084625e8b72836b152c10982ed01f206d458c8ab705a62da40378a4316da153c2a48563121a226407d87950afa04d40558d44836b084c07c82110a96084c17680f90a920d9c20582d307922bb46f08ae5081219b40da440b8a9615242a68abf157610242b1850f097e2af21e4c3c9028201740548047074e024c2d586210bfa152c17681b5074e011c6e98b5e879302a4023814100ba2dcc6b5809305e216ac31085cf03b606ec0b88ad086cf01bc2a48a4d144e378c52382d30ac62432108c54b05da2b54556840b1642011c0da8b1c83e3011c0de41c18a9a36340fd41b5828201742a484090ac624343a6815702a610f4049880f0c1503e6109854d036a08cc0fd81ff0302089407c80ad1c1903e610981b50a9a08cc0fd81ff0302089410080f9028201740f881c100de28b45138db5008e0b4c6b941f180de28cc0e0c0ab1c1906d6109814100ba06d45718b01008e05d415881c103e201bc521803104210d8e1d880b300b20d8c0b6421180de351c52141f196022c642a4854d044229a410280a30fb607c43f185d90c4a16a4049843916d1070658082b100de290c58c854b05da2adc16981c1015600c410843638a4a0f2c1e442118a92223c44c806f14862da421982c7112107065808b190a9a39420dac2130a4a15341d881b5017607042c28363042200c424582f08423050402e806f145a291c023858104210d8e1588213028201742a4854d044216b41b1820501461f6c31b87df08120d9c572809302ea376a2d6c06f0a92378c2f68a1e8b0b0ac42a4806f0a9a28cc58e840905e2076c10f8ac90fb6081c52f855f8062351a0e0c0bb0762050403785250a9a28bc5788ad31606011c1d2840905e20704018848b80b2076c10f849d01060f0427641c180de28bc58180bb00ba296c05180930b4e16a42d686230c4a18642ce85b90c1607040b3844108750706051805d021e04040ed8001141601a20dac2130a92152c17681c115a62b5455382b105a606d444743cd8b5a024a0e0c0470a96084c176814100ba0f34245855f056216bc2c2840915760b4c054889506ce024c2d486250b7217640e08203159e076c59745858062152c176851f0a9214942a682f1111e0b4c69a81db08fe2acc5528585157916be018851f0a9214942a68b1d08120bc469a81db162611fc5648b1f0b0b11b445b455f828201745788aa9160602a41d280930b5618842e78e0a8917153c2a68221026a122c158855f0b0a102455d87d714d516162a4888f0fb60b4c1028a508abf15245568a5f163a044c2048786891715245788a5b15522c0c08982d308121e2a1e6c06f0a9228bc5198a271bc60ac430243c9893a13b21b1c54d0442152452f8a6b08121f6c50581db05e3149c14f42c787f20162109c21300de0b1a109c0c704261494250806f0a9228b45268a411bc6200452342c7842628ea149c24f01350976128809a8427149c0ee829e842317642dc840900de15245168a3b02ea0ac46f481f6838307c40068175020a2b8c0dac40915c902366a784ee80df084414e81b51ac2084c12e808d042201bc0228a8b152207046bb823103fe0804167816f1b2d0706037825d011a084416381c1151909766b08211052609740dac213042206d4045425d84220a7412e4293852601bc549425d84ba358405380a5042201bc40f8a8684bb35840378a9d151609741d28a9e84bb01bc54e8061042201140498e030b56368c5464213842201bc11582cf05b60f32108c06f0a920974108806f0426)))) (q (q (ReplayFast.packedGroup 6 0x30c408985b902f3028c01482090c45037e04982c502b630c407e8be519760d045c880df196903d605d83d481bf007c051814100ba011c06f85cd1afa167c2cc860900a20e841a580f518e60d8c035838102df02ec22883d481eb007c0518d7d0b3201442e6858b0b3e05c410481970c2a0c241c240df8522007c051814100ba2bfc0a38047037606fc0b7800d02f205dc0b88c7306c6037c60b8285007e14ac1088ded1bd603d402642118422080425fc1b70877118400d4211803e028c03485a11bd6084206fc01f01460174023843b1b3e37b42cf85b51b2237ac03580ff020201446ef80df091f0f7c18383e28877007c05182110b22164c17885b501fe04046ef80df07be14742478cc2842308440284363821e04543058c16868312fc051802902e208240dd85cd1b2a167c2f080690486043c1688d4282b70b140ba80fd02b62f3c102833d887607ca0adc17506c607dc0f982b1040a2fca07ec2c5091603f4162815b186232ec5c8805d028233246618e65199508461a08cc282b70b1407e804700be08440ad8ba718723174053813b06ce35f430482c99a160ea4683415f83ee17e42f5415b82ea017c02383670b9a17446be85f90b8a37c40fb81f30562080c5bf8c291856029c0ad82d3027a301c1648609067a043c0af8435187d0cf601d860501d60a1414f421182ea017c0238211174e30e405383670b9a35f46ff85f90b3207cc1008d6d184e02fc010857f00a20cf46f681431a150cf619e8d068423024c056817500be011c1b385cd1afa36546ff85f90b3217840fb81f3056208041018b7f1ada30ac0538c070076008404180510422172c6f64211953602b4108824705a217040b6421187420d2c27c82108ac302fc06540fd858a03f4245ccd9186a10fc65843638bb637fc0dd40fd806202ac1628363186232ec02c80fd0696023c1e48cbf1996330c1798489037e37941a240fd996a050402e804701fa35f430485b719910d8e162848b0ac10b166178ca11916324415882c517be081405181f50bba37146f885a50c360b441698c4919320d8c5c6801f14ae01a21b1cbdf0146322c1028c2f03b6350c636810f02e6169a162cc2f1942050464582b1192216ec62482d3058a17ac2fc81f7001a17c408780b106c516ee6178141056218942dd8129182516ee61782b1028216ec312c0ad02ca0d8c16885dd1be20b122ddcc2f017e02b4158810f0b7617c2003c061000d188e02d8dba8c43011c6bc461f80c22d3a30ec0491b61186602f8a028c2f016c6a5461580b635fa028c04500a10136022804c80a70114029404f808a013a07fc05d01fd06ee02381ba80db016c03641f380be07ca080c05d0201041602e8104868b01241a2406980b601a21a1c04906850d260248348868f01241a3410380ba040a0dfc047037d0da6030836880d7016c03541f780be07da0fac05f03e9160e31085828c27188430945c98c42172229dc6230a751176311845c8c23188c71b457b8c4615ea301c6230c0517ce2f9861c8c1f17cc30b45f78be617da2fac60f0c29171630c85c48aff18942bf45c78c4a17d22c5c6250b8d14ee30f853a88bb184422e40138b16004a2c3c5870025160e2c180128aff15fc009457b8af6004a2cac0a5008a165230dc2b102820b12306c0450276029c079802102221652305c285007e03aa302c03f12fd11ee297847a851714cc145428d8a660a3220bc549082d10662a48418882b152420a44798a5e11e2240c52f090111f6297847c88ff14bc23f43f18a620fc2144c53305110a3e299828e850f14cc14345478a5a151a20dc549083502361af808c8bfb00dc69e45ef80de290a2f6c06f1465179e0378a2e8bbf01bc51345d980de28822ebc06f143d174e0378a4a837306e40f945cf899e15722cacd670099056e169813d014e05d402f80f3130a16442ca86230c42175c2e181f302b60804101810f0fba30aa2e5c145187d17061ce84528b770b446e345b983b631ca2dbc3a9198516be269821e8b5b37d4041842f026506f602385db037a17622d5c20517d516a62d4811302222f122d4cbd5022a30322d3c05f056207dc2ef860f0b4a032c00080688b1b02a416982428b1307cc2ec85df0c4a183c2f185a5048601a416888d28b0b08141018bd88b0312243ba40cb80be050415880cb01fd08e602f85c50b82186431285dd0b7208e22becc7f03b6339a2b0cce703b631fc68682030a3f1dd42448d06897f31cc0ed8cb481fb011c0ed80fd18e5122e21f817500be011c6ba85cf0c42176c0f982031856076c61b443f82ea10f602f82b103ee10ee2ed86210b9e0d9e0238d7486c7017c0fb81f502e608043df8c6c842311441ed40cb83ee236c2dd408d9ac2024c11582cf011a09546bb408d85b6024c1b18211019608ac167822b0a92149413081d9011a126c59b83670812276421f840b89ba27321b3cae5160629ac5678b71040e121c3ba4363816a024c115809b06c6368404943638062020c6fa83b50b19084610880c71c7d0846049822b059e1524292821104c2023424d8b37087e136c20542118812031c10842db83a6024c11582db059d0bc631185b6847f016c0518209005201a20dec6210c4a17242e785e3032e06f425182448423084458140939ac2024a0e9c06f146d024e037809303a6288c0ea8a9283a7) (q (ReplayFast.packedGroup 6 0x170602a82c7011207cc06f85c1183e02fc01085cb19cd0b96172855c8b9705d402382b103ee176c6f58dff0b06014c1b6833f19e5170604e82dd85c6371a163c0df058e08e20dcc2df0371056e236815a858f01540f980df0b820b742e5834103ba19b4019809d05be0b1c0b645cb85ba0d0401c809d03ba076402c8299050e0fd407842e185c22cb4595855c8b77086c2e542dd85ba0d040ee85bb0cd91f6e0508bea8cdb2fac0508c568b77027416f85bb1a850b761a0809d1b0e05d419e82dc8b8307cc06f85c102ea1f6a2d4c1dd0fb503f6673817501f915865d3856116f915f65be8111170d122e1ef840c80ab015465a805503e615f406f81d718e605c42458e248b1309cc143457d80aa037c5c8816583ba32d202ac1f301be059402a857d037a16442c4457d83ae157c712804d003e2f6202ac55f1c4a013402a801d004a15f40578c79042e19b4041457d83ae32041a88c84877729c4035424b8b52043c125860b0afa2faa125cbd90226311207ecbeb01fa307a0b2c1f301be059411c80bd04960d0614a8b9c8497092c1dd81dd068215f60898c5687770b7c0ee8d43021e0d061a081d918f1092e1dd824b0276050c633424b8456026c1d0824a8777203c16f816d045600c404d83bb00b1092e0ba805f1b35059606f80bd01be059411ccb7f03ba30da0b2c1f302ea017c02380df049605943ef857d04720d040ec81dd18f115f60318175021e044c2d48b8718ba00cc15881f70bb617240ec80eb188a09e40148207032905960ba81650afa1f6e21e8ba68afb0d0421f857c82cb05d408785c1174e0ac40fb85dd1be20592125c1f302ea017c02387db04961f7c3f18239974e2e1c158823903ee05742ee85f91b56367c081843117551f8e0f980df0b8320240ba82b103ee176c6ff81dd0b81092e3ed81f302ea092c5d38b7b0562032c0fb80bf0bba2df46f8812902cb1f740b2424b83e605d4125843d17e5092e3ed81f301be077412587eb0fc5092e06f81dd0fb607cc12587eb8252339c0ba80cb017e307a3edc0df03e605d402f80470fb61fb43ef8801174e0ac43f548019002203e0ee8bea90130774673480182ea043c19e8e068fff077463c8cfd19da11b4017815a8fdb1f6c08781f302ea017c02387e30fda2e9a3f1c1f302ea017c02380df0fc62fcc3f6c2b102821fae0fb85f91b3a367a3f1ce0704aa350a3edc10f03e6037c12587db174e0ac438247db8fbe08b40ba805f008e1f6c5f98c01056207dc2fc8d9f07562fe23edc10f0fb51f7e0a0813b18b9092e06f822d02ea017c023824b1a862e9c5d78bab056205041d680c48fb70924703424b84960b8c5f58e07173907d6284826683e7037c645819703e62f7c3ed81f48a171434285855c8fb730bc5c687db013e0d0463681d719311f6e0878113189202e4178c2df02c907d60cb8b8d03e62f7c04f8c8b185e32840fa82f086c702641ea41f5985e322c0cb8b8d03e62f7c04f801f01be01340898c49017232840a082b1013e011402e8591158a17a430881f504021f6c3ee82670a120d8a3eec2d10c351f6e116836399560eb465341f381be02bc0cb8b8d185e322c0f98c49014a0d8c1788ca104561f6c00e8023004a31b465182171c251f6e052813b008a01740268deb1b4d1836215855c85e30bc42c8804d0002000c06542f185620bc456287dd001a07da1b1c0a5015e043c0888829182631b401c807f04020d8a0f9cc990fb6065c5c681f30252304c010860d0b22014c65283511951183661780bf19160bc430687dd8562050407f47db821e07ce0f980de8c1b0a5465041f3993202bc1718164832f183464c415b82e607cc0ad81968faf0bcc1a1460d83ba037e3068cd30c1a037c65a47bf84220cda162c2990a55037e3068c3701be04ec054805f058a011c3068cfb0b4f0d9c2d38cf28cdb0e646764637815600c46a24341840e0d02312c26b056518562af8052873702c4097839b0101161601283530b0917ae00c83348b7f18442df45c18ba20db22d6c19d00350cf6100833c85bb00c42d641b98252059206fc2c502ea017c06f82bb0372029c2f585c101760b722c4c04d003e2faa0dec17503790b762f581b9058a037c0ba858905ba2faa2c4c0a700be081400f85888bd717ac3068c568b4f35f42d3460d852a037a2f8c29518ad17ae0dc80df0bd6012c0f345ab830606da2c2c0510abf360c1b3448b8b2206f66ca81ba83730b140ba805f01be0aec2af81bd17aa081405181b8837b06f40518b7b07922fdc5f5817503b616145ec81f3005e176c2e4819708da2ffa0dec17500be0aec0de848b16f506f60de85ab0b6f17443ba41bd83b6381408781bc8abf0b142db80df0abe2e742f5c0ad05bb0b746e345d199fa122467945cb873a020a2e0cbd5091708140dc41bd82ea16140f9877509160d045ff81bd005e0f245fb45bb82da10a409b45b78b6e2e1a2dcca5503e516de2dc85b7188916e60ed8c568b6f05d4101833c8b4f0ea430445a582ea0cf2245cc85091232021b1c173004607cc6a6804c868300a40b98069115207ca0dcc2d703710b1606f82951931084617d852a82b717242ed40df858a037c24540fd822a158206fc0fd01be056c65d8cb517ca313c1698c31022605e463982111722183460b803f050a03ac078842d026908465f28c4f05a6) (ReplayFast.packedGroup 6 0x214a513c067023d288e29b853e944315dc2ae4a1f8616282e22c846e94070c24259846e939b237c4c2c517098125fe59b823709dd255e15788949253156c09a81330072020a491c45f08f1241e033838a91c7136c6bd48df8866103246dc4d908b6130246ac4d300fa0882469c317064e006a460ccf117420d3c67c48bb971622de64a88a9869e325a453ccb717de081466a489984122f8244ac5710a8d2246186846e905313242ae481f8ab6088240ac45908e1204e1b284c0901f0f7c06b83e49013007c0cbc3a3032d200622d87ff83da130a3f6c5330ab91fae2708d628fc707b415947df817a0f621a3c48d068d1f761bc837f0842105a3edc061074a18423bac03500b11ade25984af12bd1ace25484ad094a255a358c45908e51abe11e82d48d4b080c494469d88120da2344c2050d111a5601f80f08d1301a445489288cdb29c40344631873a020c26683d88c4f05cc10389288c3711942954615875612141a24607815e020a2fcc42f00fa04e2286c45708e1114e12a82ee8427136c2b3411b80b6084c318805d02360474229869d029e189a229c2130c62114c35984010d12034c313421384261a5422986b30a1a0fec34e42138846152435b806100be1abc109857d0d61084e22986b30a5a15b4109855c8be302c41ec45dd8ada15722e8c05b00be083e0c8820e8677146423943318662005c19d45cb8962140a2e4c0b10105170601e839305f20cca2dcc2bf056d16de02d805f041916ce19483f08b5315d4130850e8b4f15cc2ae4581865211fa2bec4db09890bae2bb816305d515860c4818b0a55147e231801a8a1b1adc02e8061082310cc20844e580ba018402344bf8a360ae2229c6b7087f14d42a1443d8aea0984177423184620b3a21dc4210a5e173a21cc5750ab90d061f285130a850cfe0ab8448867b03941f842f188c610ea170c139028e1122106c23d04190b7e06c811c85bb06b414342c985760b5a163c18103f1092e030805b070d08e6030805f03ed08ae12a82e88437017402d81510235084e030805f09921a9435781f788b2131a023c3df0825002602385ff1bce35f46f6800903e107ce03083a70c2106e62108418832f0bdc1a88195868a05d60be805082d70094053835300a10596214813882bf00c4040415b876213c20a9c4d3073d040e0c184be81fb0b4c09e859481bf107420a40c58242041a044c20302e616e202ac0df00aa322c0b28b91018a313c65a8cc9014a30c409d805d008e330c1d486110b2203f40288023011103f61a88cca818b084c65a408983ae31ca02ac0df032a031404e8055014a022462b8c2902ea0a540f9408985ba022461b40cb849635b40948039043605a4076853108a5022616e8d8719ce057c6e3405581be08e404480c5032a015406f80cb01fa2e74062819501be07640ad81030fb605aa081c0c5013a00cc02c80df032a0e6c2dd822b0ba21dd4100808307820b8413340fd82ea07745c38153052a040c5d340cb82ea06e40ee835d013a0164018866c811303f40658089173903f60658c370196031404e819501be114407e82df02d903f65ce8d47006203f2065c19502ea037c0cb82950b5103160ca80cb018a30a461b8295187204f461f804700be30f41d48da4818b032c0ca804700be031414a8cfb18ae04fc2d340c581be01540ca80cb0fbe011c02f82c71b4a0e841648175056207dc2ed85dd1bfe37c40f8861b0906053406285091a750b1e0ba81f3887a3172081c2b103ee17746f8861a8197037c08180b90195040e06f81f3032903160ba80470562050406281f70bb617746ff8dab1be207c408182cb0872139468f429988d214aa125c0b91ada04a401c821b010203b4215853105c907ce6c3821319ce057c0f9421385c607ce05c8dc682bf05d40af41bd885a15720dcc57d068215820b5cbd5188a31a463182070b01056e0ba85d119ce0db4158816b0b9902260ca80df03b207740c283c9011204a40ad81b9087e1ffc6158207179d056e05c822b05be05b41e58267040216da044c1d9011206f45e78c2b18763104014820702b5057e158815f0fb906f60ec80b9011210fc17881b997e631fc68682070a3d022601980b90372084c07685310111065e0ee8b7e832b037c6178197171a01140de8c49014a326414a8ca1194e06541d48ca4832b312409d80c5001a05cc0ca8c6d021e20a412541bd81be02e416e8c98832b017c30340c580be0ac4062416b8bf207da044cd6d0252086c12a845302d1015606f8055013a02240b58b91014a313c16e8cb482d7037c0b2808980aa027406f82c7014a022461480cb85ba30da044c055058e027c0f98089087e2fcc14a8bea8113015416380a5013a037c04480cb037217c2065c0890072015416380a500de07cc0ba809d01be05ac62e8ab505620e6c2dd81f70bb637ac2e48dff06da065408780cb0aba000428680530e0e12ac6344195807220a403f80eb188a080413c8023032905ae0ba833d1ad9022602a82c703e6037c04480a502d630340108c690c2a0d44631416b852a307c0de85910042014c1a580bf0b6601bc0b5810f01ba2cac67983e1069e0a6419f8cec82d70b7c04e845102d50cfe01e839904220cca044c055058e02940f981750112011c2e08c5d181a0ac405f802103ee176c6f58dff0b06014c1b6833f18c5))) (q (q (ReplayFast.packedGroup 6 0x130a233c57504a60bba1eec52b08ca0f720e1c4670385359e18c83f09abf0a9c5a9c57516a533ee0c8828104f6032428c8cfb07e1353e0e48d4d88ca12726a5c4330e951676301859c9a8b07ac1e14d43902a13fc10183c29a7b0ff44204d3b96922702548c079152134e607b81329a6b0d941c44ca98ada32a2698c0d71515347e15d86ae9a1b06341434d0b81ae0a02683c3fd11cd31ce11e8c7299f70c042394ced89b60f0a66cc4b109f90f0e22c84c2876b0ed41e14ccb832209ea664c30b032932fe1868a0a9977055c36c4cb1817605b2655c157088932a61568546989f313c01e8136994f08f427f4ca586ca2cba651c0d704f932864ce89a1192308f426d85009917219421f8866990b0c040ca41c38386127263fc4c914b531e6264848098e7055c16c4c6d90962104247885c98cf035c3964c4f826604dc056808298930f7c6934c4589b613f2620c03703c530fe0d78480987b0c6c23f4c3b937a26d43f589ae986b018c1c54c2f88b613642614c2b826604dc056816c985336641cf4c27844e07e2609c2f906f1301e1b286b6980b072422f849a95ab133c56a4bff89b61304288856697ef10cc2214be580ce2b2a5a7c23d169d11f622f847c93ff08f4280496587ee286a4aac965095e12d44aa496593fe12cc4b24bdf86522f662678478979f10cc2b44baf83222e1a5d5c4670a552e1e13f8b8708e52e9e231819f08f5298e5318542966f132459b4b9d8a8614dc4f64b978a6a14dc4c54b9188c6068423d4b8d887e21ca5c3c30101920fc2526c0a914992dfe021803f07e12bc657889b495a313245684b7d91fe2dee21f88fc96e710fc4d04b4584762d125b8c30908dd0cee19d827a96db0c341f14b6b81ae0d025b4c19110292d9e06986f296c7148424c4b5f875e0dea5aec5f50bfd2d5e18683e68a3f120423d832d0a3d2d4e13082e8969f054416c4b4b83222aa25a4c56d15412d160a382d884bb098c12e4b4182a205343734b3f8a7a2cfa41ec83d087e20ea59fc87b087e21e259dc5370a850e2618681f70712081c54d4b3795a21932597c45b09c21302596c43f0f792ca601d808096471ea421f87a6964310fc47f4b1f8392127258ec01701012c6612c8b06961f03645874b17861a0e12589c2fd08d127360c6827a910b221444143e7939a0f9a587c30d07d12c2e06c8340960f06a410f4b05875e0f6a581c151029a1d3a580c14f08911c5638a878c95ff12cc2a24afd895e12c44b3433d88560cac19e4af9819209c257bc0f705792bd600b80f095e310fc4db43c38786026a576c52d0ade1572572c25904492b8e0e4849e95c30c041f1437f85fa0dfa56ec0d904e12b4617e8ad08317062c0c0847a95b70aec2b34ad58642248a442c43f11092b4e05d83da95a30be423c4acf946e0dfa566c32115392b2e0a8811e9593115c251846e95330f7c1f349b384aa2a624d5c9b309ba26aa4afc4db09c2257a562c4db09c226b2560c0d901ae1b4246fc3df11bd177629685dc957f13644d84abd857e233a55dc255044925764ae8964956f03641f24ab58a3209f2559c7cb01b226e2558c4dd1ac52abe0c68280955b036413e4aa981b20a02553c15115470afc16b4a9d8352120254cc1a904491c560a78714951b03641f44a1f8962287a35fc1570d7d2a2e1f289cd8a3609f2311c23309e516b60d585ac80db028c3114029805201b235bc4db139904160a181048d5314c42954631816218c21a3c3ab068d1a9e25286b68d0702a470d4617803e185a008c027002119fe251850c8b7702c42dd411b80ba018454e8a9900be2a3440d8a8b1c9a2a8c292811a873700e41cd464f802e19361d783788c8f017402f82bc82371234250811a8ba3191c125806100be174426484cf0c7b1a04341857d0d0917462e8867f09961aa4353806100be15f435645d18ba218f4269864c8c7b08e431e464d84721a02323c24b0c8e133c32782390c992a962a98aa18552151a2dec27b0a360f8a2c6c2030b19000e00185bc953f33f468084bd196d2a6e18686b0952f1d6c399830d0e7d2a5625884ab096a27ea549c95d12c613644b4495d89ba136c4ae4953894612c425789608d672564359895282bf007c54940ab8156057a1eec4670035061e0c383dc9527027c336804c8bdf15840ff44ef885215cc2f744ed89da02642774a91885e04e2544c12301012a1e0548b96950b113c225855c94f310b41f84621847a0b621a4c3531699004608b80a100d5002e2288166801300241a4800b00221882036c20900d929c6264892294df05c40dd4a6d88123012535c151089129a66c2809294cf064414045ef899a1572046c08d0bdd298e28a827c94bf10ac1f84a5b88be11ea52bc5331a61295600f8d6e94a3142c0f34a4f9966081466845b3885616ca526c1710c410da617b8368832b0f7c1f140038022000c0ca4a4b8b2236241a14a4789a21572521c0d707d1290671382448d1314e426e85648c3b108c2ae461988be12722dec61d03e1168e0b881f080d300c46fc40018562081403480ff0002003434440698b7a36ac6e285a30c32000c03441058812041251dc0ad024601fa51bc2fd0a5528ce0928106945f10841b8c371082928b60a382d69453034c1f247a187660bf41bc477d8efa1cec36480d70f411cee06880d90e751df6374877d01a6) (ReplayFast.packedGroup 6 0x168c5db8bc909120d3417983a9068a17fc6be836d1c822ee22d1c5fd17963a045e08bc9176e3a6c2d1834d17853a6e01a8d469d032f2427d81dc8b472ed474085a28c232d9c5da413d827a184274cc05f1bd93a5e2448bc883bb2eec0ee8bbc848b080c1224da5852e2ef25aec48517823a041a6861516ba12da3dcc38d0f712d9e0ed8bbc957b07345de4929842e37ea41dc07302711f4626589288ee30a1c6ab803f01d91dbe2b385351b491d0e55e891c8daf23f43c980d910751b4e56087428d7b1af4369877101ae1dba369c0d101a61f4235ec6d70d7a03643694aeb85e6185256fcb7516c21234573433980860ce23d1c7a3090e12245b247a395d6121456f444d889a03d23bfc6cb0f46035c3bf4ac195822d9c3c24e95816e3702749c1571545204e22d88129d2305446ac4e8f8392079a1a0c34101923a1a746c06703da0832745c42308313a2603380d9023d3a1e1518d5694c7034453149b389a226ca742c2590a1d3a0e151827305b9293e5278be89d032ed42368bc09cff072473ec49d1cf714a414f451f899e147a73cc1c904b213340f18069044939de26685dc84df088c0578080819b09bc066827c82ef05dc42c4e7581661dd243ac87d10ea12a443b4177861a21320b8c17102ee09ea029c05302fa386a739c39101620ebc1eb4e7182fa014a737c39913ed39b63db80d9133d39ae297852d0a623992734c4a90eb5399e37881910eb91e9e3d380d70f0539964d389b9094626ba4d2c52f0a62269425484af134526962978531134a12944d64e638ec6035c43f4e6189d6143a72fc2af0455397611d8e14837b14c40de4e5b820e106a72cc1ed1a4117ae00a85ea9c4b029c7124e5783523946268847a9c9f09b413e43cd808a029c1e64e4d8a62152420f855c9c971f0417c80929c8f136c2614dd389a2374a722c4cf0901390e15185889c8308cc5684c3380be01746194e3f8386353400d4c13813e01425e6c2a705cd13ce11b84f28213101c0844243840a090a48bc01f009d1ee61d78c128f67019c36d479580be01745e6478f89a211e23abc7b30d96055c3c7471d806603c2307c0b302d9168e24385a30baa183c25b46d18da2245c38e814f0f291b4636887b9029a1d5a368c15702a21b4271ec4c90b5138ee2a9821e83bf01a40ef4e39899a087a26fc4df086a159271bc2ad035a0a1c71ac5290a8e154c23d4e3381ce355a718c54908461772717c261054e38b60e481e09b6b07ac3124d33835a38aa27bc2610aea31fc2878481076213dc6da823503c600dc69942a18542355a715c2a10b11385622c8e1508e138a612d857505d9389e0218ddc8be30e442f84e23825a15722c3c2f5005e161a70fc0451c85386e1d182f70685040605f813b0201386620f84169c2f09ac15a4e15878606340f5821e9c2313342ba825b0a1d367603e8d9c9c1f134454e4581899e1602014c0a30051379620e8416972313445c841bf9bca06fa6f7c04101d9374e0d48a5a9b8300cc02c41c7838e126a59bc479174e234a199c04106652b4605d8e0c94d3034413e4a2987be28a2081c4c9020606b41518dc08207040c1e281030317062c2648ba7080a209400d426384c607821b4c3a508120da20c5c4c9065a30fa081c4c90a5e040c0d48259163211ec112852500e6169c0c5482588c20c7423c4001814600021dfc48108f611841994251857e2092081c4c90a5e2cdc128842d1b4e040c1df85730a1e13a427583d11ba62b4402c85a71bc229a40e943bf820629c459b83ef0a5e1324128842d1c1e369c70841039c2e14bc2648b3704a237bc2a58da7077e12040818478877f094459b852f099210b41df8da707de38462e48e109b4f13241978c3e877f15d42d48e0f02c60efc6e882ec84a3132413082511b4e385470bc3f3166d369e24084790396075c6d34e15966e0fbc197826304c210b4041816d02712cde264852f166e30fc24084790a4a040a709cd910b252cde700840508a237ec59b813082cb058c0b24b37966e0432708ce030271383e2ba8db102c202c46f84e0b88be2c7a704c0b703cd369e2948da69c0f02540b64e058d2a04e2701cda101e9380602080f09ab707fc1b1c09506c509361118225049a07fa2f6c1ed0579175e2f68d5b0bad37f644084ad109132b6101862498df132423d4899995a22646374b37966e366a6fcc5491b9937d615f82b49be7089c0fd4df19bc21572568cad106f137be6d88db50a1d37a66da8db09ab735dc6ad82050bcd378e0f6820a9bc3358409a4ddd85f2006a6edc57504b6087c6ea82ec9bb3220c3ea47c18f82024a6e7c52f1b9d374e1e285c89ba308dc27b4dc39b86208a6e7c2730a5536c66d8850e9b9b36ec2954dc791fa0afc45a42cf812a0b3a441c82b03da220a6e1ca1b03da23926e0c47b0a520a1a6dfc275003536ee13b801a9b6f0a442954db5812a025c27b4db187620f526d7c50f1b533574049418b83160d8c0ff4da7859e0a7a4bdc97b06ca270a2d3c4290b4d36962b58d6313a210cc4f54da3857e0aca6d0c09702d9367621781529b37108c20a4d99857e2ac26cbc4291441363622c8a0290fb1294257887c9b0f079c3ba81e09b0b129c5084d83855610f26bac30d1ae935fe4108191110d35e62588d429aeb0c2c49a4d71894613646a14d6f878e0edc04d4d6b88b6)) (q (ReplayFast.packedGroup 6 0x31e44e682248de713ec16a46d395821b4c3d480d110b5066e0cd81a7003509fe13f873701b21b92378c6f1087e1bca3d3cabd0f4e034c0688858957b1d0436780d90de12a5618383e90892045c1c5475384d6328a38cc7530e3205443664a89831a377a088c111154529560d48c788a47041c20b44f7857e385a121c5230a4e17ba032c42d00c9028e0518242879b017c1e64141899213da000c14100011dfe05e877e948f134c56643ed8aea0fb2501c44104c5024605e809093e310ac6b345d79b1e175a1b8c41d06e126964d28e6a922f027c48b49e984b638e2311c01f182517c61d785f087670ecc3114101822204024eec41f0829044e094811293b30d7474a479580b61e524e6c0b11cdd272e2668dda830306046ad424d899a09324c5c0a7032d260e2a4852a92f7134458c497784ee2eaa4b2c0ad15110e4e01f8d52858f00f417c8393066908ce11982c6910b0d34575486d89ae301241bc23b0a05201625588568ddb201443688850dda20da0dec4cd0379254e12f816105dd07760ee8e10910b255c44248298a5e20a24a4c1811c9124de2ba8e4c881f0f7c32f840f123f032469c4907854e0baa456c45f0b01219e0a68aa290af137427e484f8a5e291a406c4cd144120161fd88848fa303dc6f246ed8892055c37647c98602241a3dfc32914e11ef62688255160d1e9606c81188a1b0644286479d8f3a28442708a168f3b136c26e8a0c8f0b285450e84d914351e0602d8045013e29523bfc3b11d3907761d88b53087a02ec0ee46ab87de1aaa05cc0b902d916260208d68854b0a942c4476988ae2242375c4e11ad50eae02483aa8d6b12c4257896e8d671634234801501d51ac62b68e8486430c8472246ab80822bd419b469d80c6081444c464180821efa142c2850d2917ce3bf85f301a6036437545f38e7a034442a45a9869e139a2c7c3a50d39139e0ba8e1a889b07b461743ed899a3932089c0ad010300e40404065883e10ac032811309ce0fb41b283f713bd0fb621580650b1e0fb420f842507ee0fd42d485f31a9211322f9cb5f13ea1db40a78c0d01a20f4c6c188888b5327d4535893289cf0fdc4c84149854a355a089c96500cb163c212806513e22c043b440658b1e0fac215855b00ca05241fa89370a8a12cc08989828293107c1b2874d084a107c2158b0112f501962c7806502920fd4397414987ea298c1f68e8710910196032842b07d6052457f8982829310ac20f89770ab6044c29f8513082603ec4564113895a11e422f898a80cb107c08980650892053c3a64113884a0e141c3830900ce27a440684251ba62e72032c34b083e0fac21584250aaa156c53586b1096a12b403284b308aa145c23c8113123e281c4fe85a904c21d7c2748db116be053c22680b117a9019635884ad096a280c1c3805b00ce019422481490886130421884e70be616c432086b51ba61aaa358c3870226144c29f41138892044c693458f8f92163c1fa87988b1f163c1fb87cc8b1f10ac3ce858f1b1a1ef22c7c3eb0ab612040c681ad0f0a0fdc69287cc8013002454a858f096612b44fc458f952a28142358a951b090eae57583ab0b1d1a9e26687d08c9f132c2b98d288c3f13340d38ae48c232cdc5d382f111a630fa195c32b14bd17f6715803f0541179613982a31a1a11c2131c2630a6a14dc57189d285bb119424c42638a6e14d428a89c313a6098c43382dd13b217944e68c7e8bcb14d443389cb0a6a17f425985e48bfb14d429b89d316d220141e58815031a39e216ec53513ba14dc4e981c90a8a14d429b89d3095e18644e542638a6a09cc2a2826313ba12bc4e582a305b9098e29a853713a613ac27482a30392353404d85ad04c517961fc89488bab069472145a389a608922c6c01701d50db606980d70ef50d1e1a380d301ae1e021a3c7a501a2215a13fc27f0f3e0344427427f81a6035c3bc4245875e3602107c55305d1045613581910bda07b4107811504fd08be26c84ab09f908a6180818d0d6107d62aa855303de0e7a0eec237013506fe2aa8138812308b40fa40898722193c2e440098d661a9c4a9896a80072f0c6d28bb7178e000c1d48009027e02ec5d940098006027400440039786000c0488228800707745bc81bf1d3602245db8e9700062f22114c22907522f1a114c1bf01122edc74d8008800b01140024089845208bc5dc8235179606fc74d81dd16f22f2427d8abd176a022412284bd0bca2f146f587b902d62f02114c931178a2f0c5e38bc9037e07745bc809b07622f2c242861f1d422ef20dfcbbb17922d740df8489178506fe5ae80c7179607745bc81bf013608a45e183ab000506fe0ee8b7901320e840df8bc300070d4400141bf83ba2de40df8e9e83bb077405b85a317662f0c1a385d517960ec404d8235046608dc5db8bb9177e0db46ff85e50b1a18422eacbc3179213ec5b383c90bf90d1e05b8bc9091212145db8bcb046a3832114cb791d362eec1168229044e2f2c5db8bb9090e0db42ea860117860d441a34e9f813a3a6c5dd8e9f1796026c5e183af1d460bdc5e24ea386a218523edc13f0fb5002674b800896bb2d745db4de79bce386a750c145052a2efa74fc22d1c193a7628483da9d3702a40538bb30b462de2740c42507e12d760e88bbc8bfb2f041798b5c8b47168c0ea8bbc8b472f0c5e385fd1782) (ReplayFast.packedGroup 6 0xd3c5cf46bf96821afa3c8c3291c89071e2c081c70b651c563c881570f691b263648b030e2a243a2b8c5711cbd1ec62a78de085171184145478d860e0e122d4c0250b511a7611d869c827b02a409e458780c2161a364c78d0d92055c3d846bf8d7e1dea4d4c01700f6010461449a39a122ea41a78d04926f0894111824903fd07866f981e08b5b15241ee427584e614cc30d85ac838709d40e1832b1b7d249e02b8544912710b40994881940e12945094607842e181a43dc0770c3d201e57e81e2851f13342eb89e8850f0a1c0d5819d100d0a1e143828f01c636fa146cbc30519201e5e18dbf05110236194808c8f8b132c49b4799899a0ca454e4737899a1cda3b2c5d7043d186626b8e3c8a7b02b411044eb81f60ae2256c45f17bd119e29883dc816302c4594437781de000a145c31b17b106be267837680af015c1fa81ae811b10b4267828b1c89015e02b8e0b08ce02342548e83087e220224cc2a704aa11d223dc4d11441119e02b8e0b011a12a421f876516d626c2046c08d00ae382c59d8806835f015c0468e0b035e12a425a887a835f10fc4b684ad1425067e0d7819f0035071e23084630385023604683f9038e0fcc046428b904a14bc23c85251389071e04680570a7a040c0e384c9078a0a2c3cc41c788be071c24c83d1013509765e18e86811b015c04684c90c21094e12e8b52838f13ac0e3418b839e1862046c0570a7a040c046818b08ce10fc12987c51676258a145cba7054609cc0d68d3708f60a2c23081c306651d463ab814d02a21d42233c2a71c7a0ec407a84668f8b12b43e28a6b13d91e6621f8dfd112612b44a08b0b0f31224e4d88b0b0f89175e59482208a3f068c2308dce86ef120418d851e831714f40c5805684a7249c25688f0811b14f402b825314e231fc021845f099214bc24c8893080a20946fc83771b9a152c72582cf1b6201640e4808c84a729c463f804308be13242978499080a20946e68e4b04a620e405b80b10bad224e538832908090d06139877080af2cec1a080571ab50d0644983f5094a015c21f876513622dac1a088809127015c25284b310f710fc4b144e9883a1572083c1071c3112662748498907315d41298e6101350976166825c8ebf14c44c142c981f6349a12ec3bd1345070e074801a80af0b240e48d4d00ae0a9c1308d6903ba07847478035038606da02bc9a91072015c21f887a80cb156c2aa850e80af072424f843f0392353416484e913521d7c4688b6b112614c427584e90392353471f80650136097402b89ad03c627161c983f0935b010c62049a985922b8c48dc4eb0392246c4d1c3cf013520e60e48838923713a424f483984e60a8c41c487b909212cc43d4893928212cc4d4475f8ebe12cc397487d86be277241cc29f059e24b46c34807887e284a164c807059214f400484a5095e20e41fa89ac907312bc252876116d60d0443e48078a7a0b24259880707f235da403c80710720b24259889290731ad416484af123621bc41c833f0ddd246e16484af07ea246c39f899d067e23ea48dc2c90a86144c6068d2491a323343e042c99a720b2425a88938a7a35da3a7c3f900110b261fc82c886e310541b883750c990b2616489e51aea12a44f086b510d20fd44cb8b6b0e9d1ad672181c91a9a16b2164cd3905921ad4139853309523a1c72180c90b5a039c6a789a307ca0f7c4e2854910ef108c51b84148d6b12a46ad86b5100f0a9c0e48b1f15c639ec1d884f28d6b12d435a843f10f61d7c69883f513511ad629e8bd50d6a23a4749872485932cb41648d6713f10b260e488d1100e279448d8151059221dc531875a859309cc15182c9053d201e468853d096a201c6ba8bd50d6a2a9c474480791a2224c461890f167e21a413982a30baa201c5ae89e302d21d3c0a68c4a967f09ac13e80d10e9d224e468889305462cfa449c8d11126357453588349abb09c41fa873a912729ac4494b3f83922c7c5718d5d1cf523466a78d69167e10fc4684b3f967e09c4068843f0ebd35de21f86b49aeb252c25a89e49ad316b47154d678952356e21f89fc9a7310fc50349f9967627e2689caad127d2aee0f68cec83bf09540ef8aba9a23136c5e446b592b61ad44b64d0d8ac207f2660c10d026d2d162fc8b450b4532260f28c8903c1323e0f281e1006e322605a805897ab2f544514c3f81ce3a1a149c25f0525304e07b81eb0579280e5018542981b11b41f14bdd84aa168a5eac89f095e22825e5c4d300fa088a5e4ce5d09fd1ac626686b095930c345644bc7927e35d44ac4bc582a21c8a5e1c0e300350c4617983109783132c30644758aee11d25dfc41f07e12ef61af80de8b4701f42d14bbb827e05723f6c573099a1fb25dcc4d909f92ede4a784b113e52ed61dc8e5293c7278c0f688c295fb206c10f495592aa280457e8a169767272421989e69757019c0014b9d84062f5a5bcc4cf14b52da6186838a820304047098ac096cf0144311802100052d760c38d77053d29060538a4102d51836298860c966f344c66084bd1a212c660c88dde960f20844118ab1102d2bae1a386cd01b21bba572ca15143a128c5044acd97ba323c1028c889583008405280f300991e761a78ac08f0b1e743c24ac18fae009473848d389a22a745c888d2957b03dc70c485b855230223d4c0291b7237da39bc1a904b2))))) (q (q (q (ReplayFast.packedGroup 6 0x6b610881a483571d2c1b28734834b060c14c419d8076181a076c0c90b65000635a800081d312c44fc40c5821a313a03fc03d126d000603f82ad1aaa03a406280011c6e0a94743842f050e09cc00b83f70a660ff407180ed1542268c2a9854b039628dc1cf8125037213b413a84ed0192230429f87b515260f941f484fb07be2baa076c6410a96151a074ce4301d203b41fb807e81d3052403fc0c501d201fc0ce83c1080906761e280c480ff01fc721819d031a3a0c2ea80c5124e00040d6825d034a0dcc6cd41a58f0a20540d581a50ede1eda0d6c001124e390c0c685d51d0620540d681ab84a60aac0d541ad9d061d3a0d5c8cf1022396450040e9987e01fe0d581ad1d0e03a403f81c5176a031203fc0c50856132c13982a30baa0004299829f059e01fc0e188cd07721dc457141ad835a06ae0d58e86835b1754151827316ba249c3c284ed018a0fd40d6800916ee3334354876908aa17920d6c1ad038d1ede46b88cf0cfe23823daccf70f6a33ba26ac3c903c5031606283fd07f60d065a483d281c7073c4bf8058818b0d04721819d031a3a1c07180c91d0630fc1398927000214cc06284d50f6e152443b801a8f6f225446c44d59b8e30ea1a0c2a30682041c26a41ab9c8603b60d580ec89ab0a8c1a083f507ee0a8c00085d5124e355c0648e8311b20fcc440898d09aa1edc4d884571356129c4c849b191ae1f0c6ac89d09357259c49a8ca5128d147e28f8bc68e871d0c50449a383ce24b414f499196e225e43cd88ab1d2225d218cc319131d1da63b48a00931b1c6c36d87350d9e2f943aa4815925e247440a8924930717ac108846891031fbc3c988f31102289a0f7cc29007207ba4bfc2cf053d1dbe15f876e92db11c4364495f89ba329a3dbc157029a1eda274c4e91102055c3db48d9940226044fd8a09194a272244ac65f07d20c344ba48818e3613a43c9481992ce24d41b28946902b24ac6b887ee871f2a141c784148fd71d9c3b584db0ed912a625486ce8fbf1f7c4d143d187a21dd23efc7df17460d4468147df86a60d345d247718a462b3a3b4c8cf03da2042391cb05073d1c5e4da89ef116914fe29f8ac5135518762518bc88bfb152430e44f5812a025c27a4267845a099a2a0c98306f514fe4dd8abf136d14d64dc84db137909be137821e8a3f147c4d383070616260228fc309061625c20d2c1a515c913a60a7814d122912ce251876a89531d540a8871a876b0ed44af44658a9213a21dac4b509661d6a177cbc50e190bae6aa8404859b1d4438b42ab902a19fc5064253942e205450241a5910212a425789fc800300041fc80d28003000415040c5943626444de8a9b1411000606980010556094a000ce2b033a06ac3918001059a03140d282bb01ce255c0d682eb08460bbc02b8ae50f0a1dba175ce2b033a06ac00080c50576255c14181ad0a660bac02b8ae51ad20ed451b8785082a1dba1dac78512fd0bae0698e2b033a06ac3918001059a03140d282bb01ce255c0d682ea85df0aec06982eb876a0bbc28f8785160e1da417542ef8a7e145429a8537103223643f18a0e818b2c7c232801a80030aac7158283053e072c174854b0e462c2c09580c5034a35b40a381c9030e06b40ce85330a56105c23482110bfa255c71581ad0e46039c08781a50002015c572854105dd000627687710f0a343c6218ccd1806000467247718a7e14d45cb85371032274c50789fd1a6a26c23b4cd430fd51c8e71582ab05061dc41fa80d28bfb0ba42fe854b146d17f6217820f05ce04a41cf42eb85d626322a0c449133e25e44f38ac913d5135626a88228a3f263c5028a110ed226e226ac7cd12da289c4c84319861a26e204dc09b1b350bbe4ed8d4113e50bae4da8a0d1592280210cc3b10fbd034e0698e950541034e29982ab01a638ac2fe82ef02c610a42bb847505d60b3410c854d1be235bc303421985d60b3423a8e2b0a66365c28f8afd04321352177c0d3055638cc4ab840484eb257466b8cf9174233c467f81f5814e16a2069c0d305560fcc1a040d38556074c15588950baa1c8c069857517821012069c2ab068209d474180091c56067413985fd0e460aac3548b1308d20c640fa81fd140e0bbc11d80d309da2a7a069c0d30a82140c50c47eb93f61fac5044b0389da2c0a585c29f03960b9a391c72307a509d613a8e2a96072574680472384c215d415582ef1a9203d2390c7210e5e10cc3914afd8852142a575c30b138d0dd6216842f0661026e1ba809a92bf1dac258875c92bb257c4ae4ae388560e7a243cae3090e122467c4ae3992e121464f404180820cda54ec09f014a2f42549ccd1199e0d3c5ca4a63812a059a26aca851ade13524faca13166e0d3c4fa4a218042007c001495f9526257a509cbad172612f45d849f59a3a345c25e8cc483870fbc18c81c28c1b133c306496d8eda27d40a787cc92bf257c4b649ef83da1fea4aaccf9193e122468040d393de0fcc69987670f8e26d40698967140225541858c231bde33ba4f7c9ef0f8e2c043b34a079a922b4a4fcc30b07c6145c237495d92ba25a24f6c5490846213a4f2c2f11b761aa24f1c5a31796278611385ee822313dc088827085130bc43c741a38516068c0d741c383860a223f6c549083a1fb24e2c14d0e29243e07282f0906f20dc2d1434795d60d1c39f47b59d2a) (q (ReplayFast.packedGroup 6 0x27645c580070431070e0908c9513b22e2c012810f000e070a17bc121192a27645c58025021e001c09281c397b6070c03585a1050737ac10cce1d1939070e46b838107060d8c4988c98833b002c20241759716048445b41438c0e1f5a090c00b11ae0d6c090833305f60cc456c8b591c02101414181c307a5048664b800717160e641c68bdb1932243c090412b825639a43ae412b894a12ca005c00707de002c1fa8c9b13ba276445d87208017002c46b83af07ea0f52005c38107c2001c56c89d907de2e2c64a80250016325c45d83110bee166c065c917009e2f6c05380cb1919002e64a89d91716002c623412185ee0e8c5258916801722a40528025000e013c2c985c70622325a003c175188e235c2288167021e05d46238451000e2f6c0058b8b003e027c56b8ad9028604840958c2d033a325452883450696188c64e81e7192e16442c982f31b12167c30a806b193e0e0410c4345800e2f6c0058b8b003e027c46b83db19360ebc2c7419d800216220a1c175188e114456b8ad91b92050c1ab819d01ea2b4c1ca84cb087106760058b8b000e2f6c00f809f075e325c64c890f09cd050e0ba8c4700162e2c6e4800717b6235c64a80790696188c64e81e7192e1644063829305e6362424383a1068901e622880788017001c0ba8c4711ae0f241ae89d908a2002c03cc079026f29e4202407988a235541ed83d3075e10bc09b8d9b0219001e0ba8c47123e067403c80071a8e2e2a003c19d072232641ce838102ea311c48f8123185a04a460880bf025a043c56b8ad91b92050c1728c9b191a0e9420480a7000d067649e8175188e247c0948c11025a235c56b8ad90c6e2e2c0108c97033a0f541e983af0762142c64c8c9f193a3234242898a833b18dc4a4819d03c925260ba8c47123e04a4608863717160d2c3038123185a050c010805d191a029c70f493d82ea24962288c46923f05d42ffcc4711ae002a25cc3f301dd050e0a18c9a82eb32740ba8b8b11ae015c1ad8c97192a181c1a687d706ba17fc3ba8d870bea31ac063846d090e12e21adc35b006e32240ec8d8692272e2c01988d700021c741fa80589223000407741758096181c64b80f3182202940008589192a22ec01281750fad163e2c78c9881e30004078490f86a2327246bc0bd1c111ce609f8c9a8387070c63746c58e72054436248c195062a042ae432d8a5e0cb2429cd8b05d11e462768d008e33304c09b47158002214a279cad50205127e0e48a2f093e13cc73f428b818e06be2d1894911a9067e145819f035d1a563b781a90f22291c34a8aa108090b3638a871884ff09fc16647b7857e1eda2b1c07d09a206a45c88936888f158c223487f86be0e12150c2a111ad205e1b28bfe8f8b10a43e1c7c305ad17e66ef818d05aa189411d81eb1c710c7e57c8a2d0bf10a8650a88c11bbe0a8449282bf0c4a063443f823b03d6080c40b831f043a2f2c031821f131213444fd87c516d226ba43fc2a1123224923e2c2a1124a0afc18f842d15461f0e0a382aa8ec7246411d8a890b45114e2898bce863f1f0c15081111249094e129810285432304150827111ad0b8615384528543285443f89eb05422fdc4e842a181920a8473189af177e0c0418f8989186a21fc06482a11cc626bc4f58763085a0b8218fc0c90542398c4d78bbf06021f14194831f13f600245058a0c90ff03241508e6307e626ba3b1c00110fe235c13587c304fa03443b148d9956a130a460c00110fd167600086ec8b1f0bd41c1858f0b3a01aa1dcc3b910f122861b58c6e908b352c3b6472b8e56249c4b5472b8e56211446088a0919b05a460448c184d60fdc651893c908b0004422489581a2053c6ac42af855e0772440c1c111a909464b788ef057e228a0d9c251105906860d981a1003521de510804e815b02b4594483592c225bc2708966902b012403083a31bd920064a5815711d11d5e38e813884ff1d5c13f814f12211c5638a814f138a244a03fc04300fd1d463a8834d06a62e123dbc4db17fe15ac20484f68ee32a6c0c68e1113d2135c6a2476f8a4a395a30ec4d90c391ba657b84188d2b14bc37442998db607b438442838d2a0a0c14c476586a212e20cbc021032d1d4662f835117051d3e05c81388e47368456946e9899e34a235ac60f037d07861b581e08c83399c36d4607992e0ea464d45e5868e1b4c26e85f288f308c4496822084a70c8c129847888c7118c268893688c7134423181a108fd14f629e876485e306a4268893700f60bc461e801a8bab07ac61740858db61cd407787a7010a2eac36745cf9436370c6b58a148b5720d40ab86e8865b10bc2e7431b86360cb46dd458d8f8e03644da453f8322342a27dc72307a513d6633884688cb072400086950e3a07921f2c58d13e10ee644384a310fd099e27a8266875715841374359807e06da19bcdd510360a7a020c33700822a4218ece010bf10b3e14982ec855b390470842ab84e2247c70b40fb81f61042151c191041502060408936853314b4295428f800216aa146c34d07550a1e12d828e84ff0b443a84275821e09fa12ec359100d020601c808084a7243c53c40d58aee0352108c4e1100107fe197831d13c9072e40d8e511722375473d408b84aa022a05ac0b50449071e1048be8810309bc040809503fd070e294846108c60a320dcc57308c9) (ReplayFast.packedGroup 6 0xdb61b6830710de0e9c435839b1ba621a42578871096234f21b6c873060e21bc37684db09fe0c1c43784db0736134c1d3886b0476374c70a8868860f0dbc1bb884107361334183836d0ac638c4434885d07ee3324010436d87ee0c1c01088330ef60e6c26680530d7e05a4077836d14e617742108a2910b90c1e1bb884110960e741fb8021060e0fa41b686e6873b0e6c2668e31073a31b41bbc87307fa0dda1d3c3a700ae21c45a4886f095634f21d3c3af074e2ee437643af944621c21d3cb4910dd0e6e493887107fa1bb41cd886f074621a443984db0fa635e442043a39c16249c438839b10de1bb443584d905520ff42768841095634021cec3f700410e6e4938b4910e10de6264825286ef10fc438436f924e21c21b5ccd910820fd465f802086d321f4260435b925e27cc53587ca826f04dc0b4434588a21c8a199c92711960ff4000882706660d140108d0b0dfd0cce199889d031a0da4464835b096a12ac46588c5154a296a1b4c18d066631fc4628b491676232a1adc18d11920d6c4628333124e296c55288ca86b72ee4463434587ee249c465433391860ccc4658aff11390cce44e88c31692232425883f713f20082188c56104450bee57a864d01bd0bde52482ef96c20d3c5aa42eb813e19b45b3428d8db61f5406b87fa8507015c732423798ca31841a78b8880a71bc41fb86f112ae0fec029421989b61bb20e1c4bd0dd906ae0d583a5075a34620d5cd15074e346a0b7c3fb07f2040c1f98927000205bc07787a70bb215cc2258828833b06ac3b341758002211a0b7c3f907a20f2463c41438dda1384444413d98f20f240f4413b8e6a1ecc367412f8fc2208c15f87ee82431e9c1bb40f180d21d5a065c52f08f502ae15d890680f300e409280ea80a71b74373844902ae014c1fe86f080a7055c37184050dbe1afc0ab80530dc20b440cf85ab0dda287c5a486ee80a70c1c3c6819506be366c372404f885e01f438c8bca805b21d41dc4021809e008401687f9169226740298aa11ba626842a989971a22266a029c02116922674154804f1332268426e8790809f268402988f5009e0afc458405392ae0082027c00110a2008402782a905aa159c11d85150a7209ec4cc818d1c59013e010802d0ff2135c35886f3133900b6010802d12ae23d2016c99b00422d24650402196e6267a005c55f0c45001e0278c470016235c055800707920d7431b8078800f325c5c5890f00163044010802d1932325c0038052815717fc027c04f192a00b464c800b182202ac5ed83830022167c0658c968157013c64b80ab0c6e22ea055cc9b027e00b464c80ab1bce2052065c02d1932326c1d2813f00c201246cf80ab814202945ed86371715013e02783c9171632741a88c96809f04840168c991936002c6088007008a0084052804f0fb61642041c10307a500c6341813d0bc100b60168c47010600c2016c00b182202ac64a802d11ae2b5c56c80cb17b60ebc1c8845102de0f6464b834b06ba32740978c9f01e22212097c391075e141c2828e23163a0de2078cb8b000e39c2065c0ab0016032c1d7845106ba2b4c0b78a5f05d5032e0318b8b013e2e2c0558c950016001c64b88bb033a21da055c357075e0e34018816f188d020e1c8812f17b6167c02d80a1192e012464d8607027e367a018cc97075e235c56b8ad901e22e2c1ae83d707aa326c0658bdb0062020c27780aa81e3325c0058c110096029409d85910b2e36242e280f1021e045c5ed89cd192a22ec0a140f191ae05d464a8c9d110a327c39c80f1126105d61d7800711ae0d5c1ea8c9b08822eea09dc00b15823042097c00b18220e041c8801117b503c6003822d046e323464980a906dd032e220892500b60ea4024800b1822001c09f80a1022e16fa015c00101d5002e005802b07e62442015c0f1192a00ac5ed8129188e0494616813b0016043c220800713b22e2c05280ca81e300ac5ed8129188e0494616813b0072043c00580f102430f245c540f18882001c56b8ad9014a05742e185c51bd603c46358e25191a16ec54240f19bf624a410a8c8d190e181c1e6402b8242311c0788b8b013e00ac64a800b0852043c220800711ae2b5c56c83ef06ae113c5428c9b072e04fc198815d192e11ac41485c307ae327402b86130762121c3b2412188a2002a078c02b192a235c1ad402b8056027c489402b8016043c220800711ae326c0158b8b08a2311c09f80cb82ba0a0c2e1402b9b820ffc078400b8196001c1a5800b021e05d41c0812f07222f6c0908c950056244c48b809f077505d664e812f075e235c1ec817517b6002c0878121192a032c1a58007192e0bcc4ec8b8b122e185c2c882011b12185464f8509191a08241028c6b06d6321a0bac00b025e0ebc0908c9515ae2b6401c839b025204943188c470aba142c616813b193a141c646805d193e02a41468c968017002c488412f9932048464a800713b22e2c64b83a30f3904861ab80ca81e300cc07840cb82ea04bc6238121192a235c6e08b8b004a325c065819d8b2236240a140cb800e2b64065417591ae37040ba412f91ae37045c58121192a22a4003812f033a034c17786c2833b04bc00580ee825f051c0ce88d715b227645c580a505ee30b40e1812f0432164430182fb07a617c464d8c99192e0e041b442fb8d4e177210cc121192a))) (q (q (ReplayFast.packedGroup 6 0x10e29280b503a6174c14b849d026900ae05c8531008610ac29181c50055010e021808081730fcc07281ff0172367413983d2826b09cc00440b9816a0fcc122842d0a62088c1128227021a17bc09a81d305c602e20ffc0e5085a02c401985310a921d7c2d684151c322c4c5198310838b10ac4d440b189a21dbc0d481ff0901026e1dd836a80e311a40d28043802a0eaa019c52900861e3c1fb83f5016201c413b8033085a039400d824d0136085c04a81c500b20a440f3421780e200cc21680b101ca09dc00d824d01360fcc12188d5042e01cc11084cd07a509260048376842f01c4019842d0162039413b801b049a026c02c82910536079a04dc2170492095c09a809b02190936058803301ca0934139c4cd04b202d4403424d806614c429389e305c900ce058827307e609dc0758605007200cc4938107049a0f44225823b04aa0d6c2e582688163010c1f9827714f2297c1f8855b00f602c40c083d280f724dc034880704b20f4a021c04304ee006c18a852703fe09cc355804304ee37744ee8071021a224c4e6807a84d3247409bc9e7067e1d7203dc3f300860fbc03d89f11b7501ee1f583f507ee01c41f7813904ee01ec09b8161030309640c0416187ea0f4a09bc18d00e209cc134855305c2249c201844908ed01ee03d8936808709dc1f98043064a00f403f807b849a0e5a038c3dd04ee058403d83f707ea0fcc266807f0c3e00e40388077026e298c121828687bb09dc0b0807b07ea0b9203dc4d300f60cac01f893685cb0fcc1e9416187e60582162c009160505b6493878482c332c412a852702c20a9c2948531058a0ba20b0c3f31b7615542a982730a4e14c40b682e502c20f9453182430a79058629385550aa614c40b682e505220fd40b0829b1b0d05b62a9816907ba04a40b643dd8aaa05a42a989f1185625940b6c16d017202541ee41818302088223dc50707a502d603480b500b111de13d836a8897251c0f288471146253c44a8796887f377c02944398da210fc201c4e909510ed61da81e4863714bc18d84770a550bfe23082fe87bb090c11043279bbe22d218bc327062e36ec29783dc87ff29ec53e855c87d302546de43e183d613aa1edc05304e203a21cbc39707a50f6625184a70e550f4610e881b03c50f36000838e877709c419943b9977e0b1c20c42838fe6129c408412b8256000401680d705060fd4004412b82561d843ac83af895e0a821d3c6c50e210da6000882c8347000442a4173930227245008ca5141103ee0b986a481d303ec38083a301d22d2438340e987460ff41fb81e501d21bea07dc3af074e0e8c22f80fb0e0e255c72b86f51a461b5207dc1a30df20eec199870b074e1c141b4800101f5068e1d7845f07460e9c25684cf17b21bec52d8301031a068c1dc87070ada35540ed85d307c6295c28d827b00a50ee60d1856307721b520d1c3af095a1bec360845f17b20c0454681a300a50ebe38183cd075e1c1a1e6c70b07460ff440281e487770fec1d143b9874e0e8c69189570de90e9e1d183a70e021c141d787071c160ff4381822f03c90e9e1d183af0e0e12c41d343af96920e8e493870886d310fc38484c906d238c437e4369887e1c241b288df074503ee21f836901f61c2438086f908b22dc41d3c3fd03c903ee21f80fb0e6a2d241dc40fb887e0e9c07d8b490d9d03ee1d38b4906d210fc3ae845911221d04083874b033a03ea1d3c369188a10fc3ad876b08b211bc5b88a97080607921b4c3a7031a014c21f8369075e31143b586cd00a609ac55683f70e7d0ee66228732875f014c1d3818d18fe0da421f83af0e6a1cc42708d63057e255c38743af831a31fc1d786cb09c22cbc409835f1cb61b1a1d7c18d04d6132424083010716112408b827c86d31b0437c8c450e0e132463f8c6f0e06120422a84e110260c0437e8a8d06d21bea1d3c053087e377c38486c115520e8e1fb86fa83cb079439442a585aa377c11d818d1b6a087a0d8c1b105490e76219856a83cb0e744ab872f0002014c1ce83a3031a0aa41d385130a721c9c1fd8aa103920fdc0f2871f08ca01a455b86b50d850e9e397870d074e1cac26d8567057e1bda1d3cb4907390e8e00080531bbe1bda1cec9270e590e6e3b7860c846f1d4411b4371883a0dc21c7c927110d038e01a80e286ef0d2c3da4337884e0e3a178c0d716ad0506046836e80cb15546f48064811b0504395808d1542255c2a982f11c1e248c240895d031a377c1d142f182820fdc1cd8aa10aa62e9c4ab82a906020e7471a8a5b066e25742768c7d19720ddc49b803d05e20efa1bbc72b07460ddc0f68203123223b21d1c88b13fe1f621cec18d1bbe16f444d439b92ae0fec4a888f1067e1cba046c08d124e0fcc1cd88a281db09ac1f98d12811b050449388a304d602343cb8aad04fa24fc07683d2811b0504395892712ce25bc451826b129e0e6c0468935180e09f44a380c90a9207fc5df439b84d609e449f84f504f90dde3f28d990fe105065a48141031a377c452843f114505065a481030282249c4b788a30f2e0444477436f86ee23a41b7895712b10dde1bb889f12b60afc16882d710021c921bbc36f07f625621b7c43f12b508ae153822a86db2e443588e4912f50dae5c68871060f255c376830710de21cc26d83a310d20db44258cd910820dac25783fd10e1) (ReplayFast.packedGroup 6 0xcca051c0a3015a02d610d8079006a0174030805f0cae19d40fb82bd0ce606c432240a380c2017c2be80a2815b019403c805d00be18ac2dc862c814700d41fd869e80cb00d403c83fb05520194051805d00c2016c5f58c37024a052405a406581460194154805d00c2016c02f8beb186e32d41188ce7057e02b2032c0a300ca018402d805f066602e415d810b05522fac65a8123030e315c14f82d30312309c669410b80ba01841548c3681730174030805f017230c41188c388173018402f80b904620aa465a40b980c2016c5f9812318ba055c07440b58cae191c32240a3817202d40938125014605242e885dd0be102d608580b4815b049433481490159042e05c80650a5a358468640b980ca02e40fd81fd013200643ee40f587221722071cb490d4102e603280890f2902d602d805f05522f82038c02b0169019603283f7000201c2056c6470ca9019600080ad0ac6038c056806509a615242118e7708f2018402d828b021603d45f980b9180103d6056837301e9042e02e805f0cc20af437640f58a9214b40cd89e28173136c05c867681c7018402f86ad03ee1ae205cc6bb057e198a056c549084639dc056407180ba017c03884e50cb60af4325407180ba017c0388658816b1a6c023868e80cb01942668e31017202d435140b980ca133471880b501c5019603e80b900ca03d403e806100be042c2be869e82170184125867d0d6e1a0207ac05d00c21a8435d84110d31019603284230be21062071c67100ba017c2dc83328173092c34240b580ba017c05a866f0d3616e432d40b580ba018402f8411082612fc334406580ca15b405a40b78056008205ac07d015b092c030805f0c790196093852d014601942ae40a39ac2046a040c10b023501ee153847480f3255c01a40738ba23932038c2bd0c91019600085d0806b000432986470ccd00a601480651c5e00d40e48e3e80cb00a41308e8e8053098401481e7053a2d4a014c35d1aaa01540148e75087900a603481dd0086355413082d1027a00a402b828311321da425388a303da259a014ccd517de32dc45380a30bc6167c63d8927102200a411f87d50fe6043c068830918462d646774055924e0a82021c18703c100f60a08846806701f427d40319b5a0892015c3f5005602c41fb80330a6200f40328031008606b453c82a700e215d40de40438a960a9c1708e7503a500c6032803d005602c41fb80330a62010c05681d7006206b42a6854b00f61ec400482c71b5d00c6021802b07ee02c401e806503ae00c42a6854b0a9201ec02b80090542143c0d780b480630194298842d00660fdc058802b007a066c51b8d9d14f20fcc1e984cd0062015c05b82a0806301942988033016200ac02180ad0002066c51b8d9d07e60f4c0de847b09f21aa422a8a79039a075c0ed818d040202e403983a1052a04a410a80790102038c0228c3301ea1f7c4fa803100aa33742d48ce0825300ac01980650a62066c51b8d9d07e60f4c266818081eb029454340738a620194019802b033628dc6ce83f307a613341ea80730301038e238836e815b010c01e802b01620fdc0198531015a06b42a6854b00f6075c004850f0f7236a2056c04300ca00ac019853107e629e47038da10252066c0eb80ad146e0bf44408540815b367407a404380ca00f401580b1006614c405686a9030606b458983f31b3a380c032802b016210b42988033015a060c01e81ad0d522c4c6ce8a7907e60fdc4ec804300ae002415084cd016f02d420b8a33030102d60b984a7126a25bc4a38ca512cd01c612482c480cb00f401580b107ee00cc2988071016a1aa40c181a5035a2c4c1f980e300021acc1f283f100ca02dc3ba406582d2010c004825900c9010e62c8b9f19ee33f40218cee81c701c42988033016200ac01e83f7016a06b41f986a9034a060c58984550c160fc44f881db02d206340eb806512da02e66348b8918c231940fa8c5280cb156c0328008816b0fcc0b480ad03b6177c03d8057080502b607181d280e300f406983f300e2152c15382e11a7e074a038c02b016200cc29886a9035a1acc038407b9666076c2e9407180560fc452f855b0aaa01c201ec02b034e00cc01e846680e30b841538255015a214a01ec02b0a9e2dfc03881d3039a00ac6a6803c80e3073c71f403d807a149404b877503a60a5c24e403d8a4a39543e0402b87ea00ac038803d00f60fc42ad81c9054e077a03dc03d00e207241538c8e807b01c405883f7006600ac1f9853100f615342ad84d3099a1aa430d83f108aa0cd4180803d039226b43a78927016a100c2248bb704d101ee0388531005602e41f8854f12ee297c1f9807a81730fac05c822500d2201a05cc0b10a6202e403482c7026a0b6c2ae413580e202c401e80330a62152c30d8399066902e603883f30a62088c4f082230a4a206c3bf849a816b249c237826880e301c40158a5f09a614c405a89f1016200cc35484690ac20e6411140b5805601c419580b107ee04d405a4071806600ac1f980b10a620b9426680b914f20fc42a786a900e2005c1b185ef04dd02e617284cd005602c41fb80330bd602e405a807f026902e629889830d5102d62a6854f0ba60fc401b80b4805700ac26984cd05c902065c98b8f14261692021c0a50b5100ae1f780b107ee02e401585490a9e010c00a89a90101)) (q (ReplayFast.packedGroup 6 0xe8a02ec0610eba016c02e871b0002014c20f83ed19f61b6a030c05b06f200ac36786db00be1cd43b3806108b60a843e48a7080c3017c3b384c900ba1c6c2ba805b1c9a067430c84c080bf016c3b3805d0e361db402f857500c21d743df82a108b613841cd829909850186000805300b6017438d805f01d209ac215876708b201845d78b870db6063412d85a280c31d9c000805300b6017438d805f01d209ac36781150db6377c1f6825b031a1d2c1f085ae80bf1dac3f584fd00c2017c02d40618ed61d9c02d800100a616cc06483f503ca0a04117818d115a0a8202fc3f50769016e000808100be1d9c14c80e90002014c02d835f0e820af407b8061085e10643a5840900da051c207406d8002014c00c876700be03a414c8755057a016c1af80f700c210bc20c874b08121112030c00100a61d9c02f80e905320af407b805b06be3a2c0ce405f80ba1c6c02d805f0ac6067421187bd03d601b202fc05f000201f4217805b06be054c18e8147003211243aa405f80be1dac3ae820100ba016c3a087670002014c39a819d061a108c030806d8746016c1af80010dd2014a030c459021e12f4239838b032601b4280405f8eba017438d825b00b60d7c3a087670ee21cd4217807d0b4608a40a9405b80b607ac02f876700c21dac03c873700e101e602f80610ed6016c0f587410ece01c402e871b0aea27b42b1874b0e6a123c469872c80c3016c0f5805f0ece07dc61780610eb9016e02e871b00be1d0403c818d010a1d7412a85af043a016c39a408580ba1c6c3de805e80f3017c03c805d0f7a1c6a03cc05d0e36017c3ae82550ece1d04000805315361cd414088d50f4d017e3b382990ece00043a0805f00f21904263851708b60a84570847c80e307dc3ae40198002017c051801900e2067405a86db02760fcc3d380ef010a048404a8097010e02bc1bd80151832303c0fc8203182d02d60158019000202063d3805304e20e8a038c0190146017438d80010a921074038876b02de020432083ed101a0f2c3d380ef0662147c53f408180e21dac0b7875d0032028c39a87671536041c3a040718eda10742a4876700ba1c6c2bb84db0102213c038875c81031f4400c80a302761b6c39a86cf0002014c16f811d0e8203243e48e808033017438d857702c6006404089ed06e2000402986db0ece017438d80e904d61f8c15d82ce810300640b7876b0146017c3b3819d0102236c23e82a08103028c0ce80810e6900661f9801901921d7405187350e820c3405a80a300020bec00c40b595321d2a00cc76700ba1c6c0b1842901461cd409980f7016a20ec0158741003231243a5401980ba1c6c0b180a300be037c1b8864d07f20f5c00c89ca816b017438d842902c604cc07b87670002014c36d85ed0745028e02f805d0e36000402980e317ba1b6c05180ad0eb9028e02e871b00be038c2bb852f065a133c2fe85250e96160423f8c850e81017e0c6807880bb000402982d1016a02dc05c805f00ba1db43b183a280bf028c3b5805f078a1cd202fc767016e1d7405a805f0e960d940158b170e8102e605c80e380020f6c00083f30f4d02e605a802b05a2000402980b70d9e100c16c805d07021d5405187410f4e2aa43d48aca816f02d4051876b02de02dc39a8799148e101205bc05f0e96028c3b5816f0eaa02d4266876706ca02dc1298741108a122a05bc0b501461cdc3b540b58ece1b6c000805301d209ac3f182bf0ed902b658c80e881471d9c00080a3016a02b436d8641047a378c1d140b581461d7427c876700be06743f58d7a815b000402980ad019203a46ef818d168a00ac3d340ad80020f6a051c001014602b41ed8563019216cc3d340ad81461d9c02f819d11b60182051c76700be1b6c11e80e90532378c051819d185e131443682a08147133c3b3818d14b60c8415081e509b212ac653408186020e1203cc0e9000210fa039c0c9009d017e02f876c80e32ef46bd40619ba60a8202fc3a30002014c02f81110d9d017e15f805f083e00043e1805280bf0004029805f08461f0a02fc7410002014c1358aad0d9d017639a875d0ece09e402e8741161e0c3454d86cf07ce063432080c9070a2da40ce806308461d3c09c860f07a101763ae87670e6a09e422c802b0c8211cc18483f50e59016e0318b68808f21343c180670fa900d64938001008e01741fb8034808f016c023806100e2086c31d405b80b6017c106803500e2038c10d806080e30fec01a406596960dba030c06500f218b40238629006a2d242db863280bb019403c805d00b618b432282df0cd5011e039805d00c201c40408073008e02dc2728690808f00d4039805d00c2017c056857d014605bc34c8401008e1a32056c05d00c21a5c023802b0d15028e02e806104721a4c02384010d0d0206039806500ba018405a8635082218ba039c0a30172042c051803500f219e4039856f04361a8a039c0a300f219e4085827900ba0204351815100e61e94347408184f200d403280810ba202b2085c065014618d205cc0010ca902b620e8aec814701e402e805f014619842dc86748147028c056803500f202e408d810b043632a4322411b80ba017c33185b90ced042e02e805f021616e433887ed0c89042e32187ed066502e6030805f0c8e02e40fb865c8173028c323866300f2195c056816f0436) (ReplayFast.packedGroup 6 0x79205ec1e500ca258c0468945129a00f46a0815712ae23aa05dc00100ca382c05e8842811b00f4154808d00ca02ec05ec087127502ee01e8b49093e0f4a046c03d000221241b58957000220b40d982d702ae0792032c0650176023429c8483007a0abc2b8895d15b502ee05d80df0e5602340a083d910ad02ee24180df12ba000404685390366159a046c001109205044b48065017a00f45a4861d0e55021e69881e480cb00f40438b4900ca023424184ed12ba00f45a4872b08d60b4400082a90282212468f8001036633a2046c08708d600040a087ce810f0dbc01e808d010e038c3fa408786de03b431c8065007a2d2439583d901c2137427f8ab1048202ec1608d7d010d03b61b7808d01c600f2046c065000221243e780df0e560f644af406580ca00f43f2808d06de000441680e38a1a2d241ec408d811a0da2070c45709ba14e424883a90d11037e5a4803c817b2a9401e409787f600f2032c9570079013e15f82aa807b249c0ba80970e5600f402780e112de0dbc4b3881911c5013e0328797084601943cb804f11de228c12887c2807b228c4b780650f2e09e402788ef057e0c7c3f98ddf032200f2032c8a304d6013c47780970e562ab449f8065129e2d3c01587f280cb03b4451404f81a6211c0278797017a1fcc071893f00ca11ac06f40e3817a1fcc06988471146038c0698847114602f43f9804f0f2e040449a8067020e20641c3410792ce034c42388a3017a1fcc55e85ec82032be42d940df81a600f205ec0d3108e013c3cb88a315ba037a027c8a3012e1cac0698847009e1fcc05e896701fb09ac13e85ed1bbe032407b818d089a0a8452d847d0ab6133c62740bd81c61fca027c0d3108e09ac04b80bd04fa377c064818d009e0f4a07acdd30f7a175415040bd81a6211c45181630aee259c05582e10fe502ae13580ab0fc5025e04b87f3000202f442340978002211c451809701c72c641b740978002025a070c46b04f200f205ec967114613346ef818d04b239e410f82a1106a02f206fc02b127d03761b586250665036e6ef88dc8187233c0c8882a801f22640078b9d17cd01d6086807480ff108c702401b88c22e4426881a1003601fc24040c1888e13f205bcb7d006b030c06088f9016e23ec0008dd315420aa40e488f70ade23fc003802107fa239c25880b711f620bc060888d1bbe110c2248503086e10d401a40c38fce030c47b8001105e06446ef888c8187030470588f8818302dc47d80c109ba23fa060cb2111fa02dc24188fb05521e442558d06817b07ac6b540bb8a72137425184570cfe29bc24940b9951231fa05bc8ff16922dea05ac3fb004102be213876f0195028e18b89228143000442c818d064d025e235803c806b00d45264005806a001204ac0350afd023e01a85b0811300d46f64087806a1822009c0350025021601a8582810300d45744079806a35ca038c5470aa6296a036c7e919761ff202fc02b132900ee2ad82a4804f2ab44ca4017802e1d344ab83fb121a0cfc4e14017924e277a008c011040e0824577401195860814563400f91321a741038c7480170e941d480270016003c67980bd045a24c2007c201054e0242005c3a9074a005c008829700de0ea41d28017002208046968089007636dc1d483a5002e08046968089159a1ee4047805f001e32bc670800b19b5017e5fd8be30b0a2fd2007c3a9074a005c3d0838105fa01bc1008d2d011200ec3dc808f003e08241028c71198a32f41c9816b182a164c006805f0b3e003c03580bb021e059a02fc3a907420e9400b837f0f4208046968089007601bc19b403b94ca2bec1028b14802308046688011046602240e38c76802333441008cb3149e080c0088c76802f33cc66f801700de337c5ad820100be330c102820317f2320401d8d5280bf01bc5ad805e802f01bc5ad8201002e330c02fcd511b6d005e00b8b5b040208141018bf9190237ec17f828e804f017c10083ad075206ac0448cf917fa331c1028207004e338a02fc3ad075201bc5b282011a19009e0eb8c82802300ec07a400d81e60032005c3530015003e1008d51189a318c62882050f420e445e9400d822e009c0af8ac10b26167c2da8011001a017c1d2878d00da081c007405f827e1e02007cac10b26167c09f81170142165c2e2815d0022057c0138595001a16d42c885e9008a10d41d284310f1a040407082bd00f20b2c16a400d806a017c09f811701422b042cb85c502ba164c2cf80110b3217d42c585b50b22057c01385951bd601c406d80e1001e003406180c107c62db44ff83830332021416a8205098a38841d484351b2a06ec0404085827e16544ff8d950bd2011407e820b1d320ea421a82cb03da0d9c040c081010a150c25d8496810b144429b84bb0929020625b845d0a8a14ec28e4071827e045c0508ac10b2e17140ae85930b3e00442da85c70b2217a40af80270b2a37ac022807905aa020403882071d32377c21a82ca80e30a8c105818f00e102063ed838480e301c400780cf062501c601a807101b901e601a80a1022e009c104806d04f61f6c067826d070a01c6181857a80db037407080c104f50186493805a80bf04fc1d6878080bb055c010405b8032017402f816100b5017602f873500321d543b380610eba11643b6805d0e96067442284c71a5e144c2088bcf0562)))) (q (q (ReplayFast.packedGroup 6 0xb5415f8e0b117100ce11e80170402002416882a919aa382c1338d0109b6102a016c011138e005c0048e0b139e00b410889d4804f0fec004401196920022005c42f00ea00ca004c92700222724013800900022194005846d00b6290c02f4009801600244ba8011139200dc186805e806f00444e48a0b13ad009e4eb80111392002c00489751536017a00ec191067500464eb80110352134400c8009003a276c129887b14aa096412e83be803b00446e982a1117e03d44858d99002d004600c800110ca200c45f801113b603f44eb40118992200c00c88bf003a0a8422f8c7f1142040c4eb81ed0316179c05140098032005c00489db117e00444e4856309e6275c401821105410046001800913b6132c00c842f004e15d42ae8011100601f412d8d8f0455009e45f801712160afc00c801110060c7c0134011802222fa004c019001227242b184cf13ae200c45f8051006e296a028c44d054100de0c680508013005c0048803006e22fa004c00110ca006402b8bcb031a002202bc01703d633b44eb40518002377c43240379576275a013c00110c9006601b8927004e0fec00c4049861600f201bc0570056012402c80371392014403280d114ce200a01bc05100ca0344557803700920164013816f13b60144485814d00ca034402b8001011225d408f806300ce200c26889d7044609f400b81eb0a32391a044c42507ca0ca426785b303de113c34a40658002012443280599406009a02bc0490002322c028800104ea01244938a8b13290146024802708821ebc131854280930fec013c0271692014402488bd006e24243d681511546005a024c049006e015c493890a80af00dc0008049111e1e2c418826b155a0fdc05b404980a200040248a6b0ef101260288a6b0f0e005c024879f1a621b1a024c2bf005601243b940518e8a00041b587ab01a2026a024c0370d5e1e2a01bc957004f249c013402d969222f2013c00b000221943d788bf04d600ac013400b80160a8400ec803117e005c10889d68023000458c88648017002c4ed8803117e0004432801116322722008c0b9117d002e401800110ca002c4e489d71c160a8422688be80170644004cddf117d00160aa84488007000c01685510aae143c0058003000a156429785510a5a14c42ab853300d22d8c0048b7513b2031c46081390bc9000e001800b86ba0012001c011124e002c002802d0ab214b4298853303b601a407887a7003a075426a80028023249c0058005005a14b429885570a6602cc0ed818500b201a400a8037044a000c14689870021000e2ab802d044a156429785510a5a230453a8a7714fe000c236820910210076298853301dd002e002835d000a002c1e48b2480172cc401e834d164d001600285310a5e0124296801d00160cc2024c0050121002e1e28404800b012400e84f9005a15442ab83cf06ae143c0028b1b16a22dbc053816b0b3236cc0168b1b02f62d0c341824715720b446e44005805a155c2a8850f06ae0f041e583cf069613e40bd800516222c54586802505e60ea40a283430bf618046c8859b00a2029404f8aab02ce3904089810f02462bbc53b8a8f056202fc07f4005808a029c00583a9000a2d545a387d7028a0192002c3a9000a2ce43eb817d02d500161d480a7028a0012005c0a7008a2d345b08b3d02d605146f58a4100160222024ca45005a28c400e85510a5a14c42ab8a3f00920ea4046840506960f3c1de83570a1e292451e87d702f6180451c8145011e02a45128dc915a220e411a8057012a28aa046c01d0a5e14c41e583c5007a0cc40468a48819f249c497409789460eba008c02d00222974529820314b1007600e8097005a0a5c0f44097803a025a063c52d0a62114420240bd8a6a26d204fc02d014e027c52e4097805a078a00ec01d039a148424e852d124e0a8427687a315bd025624482a08123024401e401d803a28d404a8b31164e025c2418485166a02ee1d8823509e1025e5928b27005a2c2405385590a5e154429885570a66025c19c82f91656065c57a83fe812f00b458480a7164a0e3404b88091655025601681e6803b00740168b09146a2cd4598816b0b2236244428b26803b00b40f383b1046a007404a80bd09e1025673983f90be100760bf8301005a156429785510a62155c29980bb018e06dc1198359003a2c2451a8a6115e60ffc04a820505d6043c35e40c7805a155c1d98220817b120c598802d161228d45938b2b004a262a05dc3010ab2155c1cf852f0a5a07245988a6116560e0c4be4097964a0e64530409580960234177409185ee02360468349147d02361a683511479021e47288e109b62372032c601011d00b601681c90a42031c250402d924e0194016852d09da1e145ba402d80ca2694299852f0a5a00b40958a8a80cb01942968261124e0a840438ae704b22d84246809116e9021e13080650a5a249c150825901221e8a032c1d104b214b41308b3100ae0a84593848501222cd201ec09700ca0fdc01e4065800200f404680bb06de02f4043867b060e250c0108065007a0aa40e4800702e2065432f81f1061e0c1406780950b99021e00080df1092021c4a040df811a00f407089390866255c06f80b681c3021c0468001107e038407140ed857e10cc2068bcf073a14540e182b281c7000401e89571059038621980df9956) (q (ReplayFast.packedGroup 6 0xdac004801109b635ec1b2811309a6344425883f9007902be0048bf7011d028e1c08065002200ac09e887f1b3501fe2e0828880cb01942a480e7011e01fc0b7841d019604541c7407f815e044c05880e300ca152407384d1011e0804092836b00fe015c54a803d028a0e3c553883d0146015429c84dd1562137c28082c300f202744d989f71c1d05160058aa7107901fe0588065015e044c1b58449028e366c1af8385070e0c04031807f08c50196015800901ce023c07183df00ca002c0b7883d01da0daa032c0af0226002403280e6822b20f46cc815680cb0e3c047803300da205c03282b11a5502be0478115015e20f42b1812d80ae018443380e6822b04541c78033025a03d441e412d822a023c1b58bf700121dbc1688579087504562b18057011e002c0b7883d06d62a9c073409f829a00cc08a8033029a382c04f411580da35ac02a40e18576357c09740d399f6004205fc3090079027e1e1801080eb08dc01e40738226064408a405b81ee106a005c00b01a600de03082a70051002e1e08e1100b6096c2ba84cd077a3744714800b036a14f2005c00b006e04b4720881e80b7246c7084033806600ac578805b00021bb40a28a8a80b701cc019c0bf013e00cc070805b057e0b5400080750dd901ce2ce805b0066038404f82bf0bf201ca0abcdd300a905564938e6c817b249c05e4011924e004201ac9270069021e49380868143249c05040c3924e030a07ec92701f903d649380f4808f249c0234143924e050a090c927024104be493812e82a7249c2e7414d924e37620a4c9271afd0516493858c8283249c559413d924e05da09dc927063104e64938716826f249c3d34135924e1b5a094c9271b8d049e4938882824b249c3284123924e18fa08ec927112d046e4938914822f249c4b84115924e1fda089c9271099042e49388f2820f249c4c74101924e25e207fc9270f3503c649387ca81d3249c3bb40e7924e20aa071c92710b10386493892a81bf249c3fd40db924e2082063c9271015031649387ee817f249c40e40b9924e208a059c92713e502b649389328157249c50e40a9924e2392053c9271379027e49388dc8137249c4554099924e1f8204ac92711c1024e49388b48123249c332408f924e2222046c9270f25022e49387888113249c3e6407d924e1f5202dc9271435015e49387828067249c01989b511ba016c3a9859c806700ac49380010dda207401980110322036a019c927006605bc50b8a1b00fa0aec558805680fb00cc483807c80af382c1504033924e01f400086ed006615d41bc84c9136a015c004880f00b500ce4938a1b142e382c15382a11562201415d803d0066083c308407d924e1f1c46e80010dda09ac534805a80e7249c46e8a170d5e0b5c40e8147054a156c155406d924e222410c838e8067249c153806d1cf6382c1508261006613b44aa406d924e09540c38001054e09840368e0b09da1e1465c8dd907ea016c698871680db09840cf83d280cb136c1b289851a4d001619f800480a3106c0044031882a0022005c00b0a9a095410f881b1bad002e2a5800b03b2076c174895302f6022a005c1d30a920a540498051048a152c12a82ed012615242a68499006208840e080991c4e0dec156800a80a315245af854f0a920fd403e828519810046008805100da0222008c9e700da2474504805100222ecc221405180ca014402d406d80ca04dc1688743119e1f1450481110f7501463dd80d100d9005e15f87c280230004008800100b621e401589a701ae01b2008c8cf00b601cc40884230a9221e4135801107ea0cf450087e305760a9c517801700a20a4c00782e71ada28ec1dc4089923a126448e8001102221e450080ab119d01d66568dde802326043ae807300ea0fd453c801113ba0d7c1c2830114f201d606480e704e221e2039c9a7000234c443c406d84e2233a032c00110f1017e49389b880b3377c138818d00e5001622184fd0a060eb40024003800606e202bc0030bf901460018d0c809f000c32740418006169a01bc0030ab900d64708333112e31cc3f0403389ae35943c240278842002200cc9190406368a00bc00316fe0a3a002c4430892001409f807880230dd419883ef018900260048957006e00f40088009055235544848017120a12ac000883107ee1c4c01a80d71846162401e83771845005e00880171c16240a00bc0110012005c5a48908802f0044004801707f6240200bc037007a110427c846b00020044418800900320aa40e4871307ee35341e98345006a1194020830b01ae306a008c0091692000401380170022217c43180090552382c43084ed09b2340401b802c804f00442ce40178002004400480171692218c10c801100122d24431803719b200f2008c011004e0024019853f0322377c1fb88ae805b12ac01e40278012009c0278d3b0066009c016801900560044027802101ae290c140846d061a063441b8972809f0cfc019402d804e00b2019c0330db202b4008403b857e17e2019c0170066051c55180e88067006407482bf0076013a008c00907f600cc00880091692014419f874880a300244e087fd06da26fa019c01100a200b400c856309f200dc1e9402d85a201b422487fc80230044016803300a300241fb87471a62264a019c033007a00de1fe8008806708f400b80330956) (ReplayFast.packedGroup 6 0x332c00884c90c22040a020c035009e024a01dc035007e00ec021401d8086000402080e3003a037c01dc03b01250076020800101c605bc0088035003901060008041013e0f14089406784e2035c030404f951a022a021c001107a02dc020c035007f290c0304035800200fc41e811d006a00fc02080c5016e010c027810a808300fc000883d060204740208dde80b720f405b808d15ba047201fc301000200fc04980e30076016c06f403b8076029a02dc09301ea132402d8480807f00fc02b80670002023c07380611d260f2c1b540678092040c008404f86020c3452a80108087158c1e08142808306340c88c79002100fe01f804f0002010c02080579a620182027c03f02de00441868049000204dc54583c10225010e000836b02aa0eea01fc001014e2c8c0718111012500e656e80f0806f13f4280846d02f20e2a01ac13504e1001e2428489174202ec003402b8002000a00ac18d03222de4008400f83d60352002c3f7000a003c194832300c200d40438e0b02da01ea007c00f0002005401580eb07e100ae01a8061010e0fcc002802b1c16010a015c42b07a5005601a82a707ea0014027800f002a30140b68cf101f204845d040159c1613b2007c3f5005600dc01983f3000a0cbc00a803503fa015c01f803905ca10ac26788ad073e13ec153805506be097c0078b2f0171015e01b83f3000a16cc1e940379b4e001201ac005005600d41f9805701ca10e46d3803680af001401a83f30b660fd46d383d2806b00141fa803507e616cc041800507ea00d41f985b302d210e402b83d30992177c41289e480af0fd407c4035800a0fd400080eb020603241f9802b00c2000401a80b2800b00041fb800500220184015842500ae019c58080c680cf015c21680610856019c089811914cd015e216802b0856015c07480ff032202fa033c06700f20e2a05fc079067502ce069836a806b09c401a4037889202cc0634005817e0fdc1f9800500220dac58c8332800b0fdc0028011017e018401b8cfb01a7023c0738e93107902fe1fb802b000a0fcc063806101c2099401b80c480f30fd405f400580f20fcc015801107ea028c03080d30246001406340d3800200ac069806c80f300ac00880db023600ac06d842d00f210ac078810700ce0e1c1b280328237000409240f59632004206ac12b00a9027e001807d011e05bc06a8011013e10a40738033024e34d41c482b706be011a06ac2bb01ea20f413080d48203022c06c809281bb10a406e810108860cca080c081000204f409c8081085203740808133057e110c08d413d820210b406e8081012602dc05382bf0265040621784290202037422141338ad2144c09940dd800210a4040813d0866156c199811b057e0dac06e82d5054a377c10180c6827b020421680a7000204e6047880f00c104ce6978032825700cc0b68d6a8167046c31080b2824b33ec1c74097800220f2021c95702da0a9c2768d010002010c00180970f7a06a40e54097802204ac04b8114808701840b684ed0002010c65c83f5023f0534698813880f70a9c02a800109da34041e9802d023e0492023c0f70139002e1fd807b026600040058046810f0a9c01440478aee027c15d82ed028e011a005c3fb00f600040058061023e0a9c014808702da13b425c8c24810f000408f828104e2026470580c280f704cc03d400b87f615dc11582bb0002000c005811f04e209f405480870a2a159a039c18d00020f9c180847d00220c34039413382660fcc1fd813d00c209541308001023e382c096803300da0044138819101262a6c04d41438092004209ec24f1add04ce1fd800104aa098411d811f02da01b41388501012904b606f807d0ea60262092c115071d04860768cf8823f0fec08f83f3000204da08fc0c902ca10a40b1811f07f239cc09980a10061047e2bb816304c2364a08cc11301a203fa08ac2710129011e0018057022a011c08f83f3026d045621383f300ae038c09b865f0232002607b8008813f043441e8115013e0f1c1db8dcb07e604dc07784511815027e001812080db01b404f411580060454090c04706fa0fcc0904115821a20f40a383c7078a0edc6e5811504762f3208ac38f00da1402086c12d011d03d615f80e6807b0d5401e40ed869e00f2065c351007902c61a6803c815f0d4c01e40a3896200f2050c4070219002620b8008813b106400440818846002203cc41f001101964ab80f480b72d24050404f9692040a014c001005101065358056800701e41c780e700b61334019814300aa01040048003011e01e41c7800b00b6138c41e82bf040204941b58aa305aa05640a580808083023c03c838f001620f415f804106d6114c076404180b6135c03c838f0016133401580e307be0194020804f00ae0b24089406585ba2484468405b80f20e3c005883d00ca0044047805b0012039c01982bf0ace35ec28a856b081237d202dc03300f20e3c005883d00ca004404780e7057e35ec2b3835f00b501e604784f900da019400880331af60d7c05780e7013a01e4280409d8426016e28a805b056901e611d8033011e019400884f900da0f0c05780b101ce044c6bd836103d6080409282c3057e032c03c85531c76027405185d681970aec15f822b107902c627c806d00ca00440198d7b06be02bc2108414815f00cc0478065015e))) (q (q (ReplayFast.packedGroup 5 0x26c744814f00c1005e00a8279018606341008321099e296c00b400b8016000a00ac00f04f204dc138400f8006003c24c8015066602a400c89b300ee2fdc040803111a601fa00cc06100220054049801905e2026a00cc00f002a024c00182550b4606346858060802b003c02c800f002a043c008800909f2000c16880610ea6377c05e8037022d0056001800900ca00ca007c00f002a382c00bc00909f201540b68153005a215a00ac279001213e40078013031a0c840198061025a047c07e80d50126035c039400f801e004e0308d0b1bbe024a007c0110322026403380de8013000c1538009000600a40304009879a025402f8039012a003c0048059079900260048011012a00041c781491bbd002600780ab012a158c000838f099e377c0c68a5b00aa0024019400f8002017c0078011027600fc1c7400f8066000c00987bd1ba6003a009c0ab0012382c02a400981b61bac0f68094800700640018009079a050408a400980060024000805a8013000c00480150026000c000810c802700cc00b801b09b6004a00dcadd0151004e06c828100360afc0488aad151a033472788d90a3200bc26082f50b0e004c6d58dc50c4e145416f81050ac9006e2b385151559005e0198089011603fc15f84f70f6e2ffc07b802706be0272004c009002b029c0498001016e000c591811101c5002601980030012136c00a8091011600040738aad02022aa454680cd04da23640178303010a14042ed80fa802b000c0048015011a2b7404b401580660afc1098bff102e14541af8df501ee0142004c033015a02240548e8d01722b7401540038006029c054800100ce023a001c001006600ec00a80dd0006044c00b809a8007006c0048011006a0c340308a43000604b200dc03b01ba038c04981290f85002600e803b006a005406e801b0226026c3db800909ed006e26d80dd00360afc5ff8567102e0d7c28a80471be9006e04c81a9003500ee01a8015003a0314085811d000220f46ef818d0066136c01d801b8036394201dc83d1bbe043c01b8010806b00d400a810b003a037408e803309b607b469584c3098a14641af8047057100d60198c91003900560008035002a016400140158066000401a801d003200ec0f6806d0082010c05680151a41010e0218459033e0042021c035003a136c3ff40418066113402a403b8066007401a80b9018a000403e87b7025e03745ff835f006100d600080e700ae024a00ec019015600641e68019019e037400b809480330004021801d0032023c073836b1d26018200cc043008200ec01a826b1bbe00fc053801901bd010601d80350082024c04c83e30a36) (ReplayFast.packedGroup 4 0x1401c806b021e2a340094039802e0f4c1c6839907d2056c5f68beb17e204fc0f9403780962a74052839900e900360068017033e002a006ccf5002e00dc0138c55002e001400086ab06620e6460e800d17d100de67580af19ed007600e80010be600d4604400f80020014007401199de33ac0658b98801300440044035802209fa001c071000500ce00886b4805f3554001402b80221b22014c0111259009e0088dc8803b00440b4401b8a8e000a00cc3fb0005005e1fe80028027000c0088013016e000400b871505520fec0108151002203bc39d88cc802f004400183fb001205a400b82a90022000c1fd8169001200040778b49001e0ff462c8c09005a034470581a2802f000c00b82a91c160ff462c802d0e79005e0018b490e7d004e00180130169005615480028027004400980b702a211040088003000205a407786d310b5004e0098011016e054400a8016801f00440074017802202dc55188b2801f0d1c00740158022000c05b815105ae0ff405180c080272d24001401192ae000a007c00102d20b340778c0880170d040014009816e01741d34003800a0004001800909f201b401580038006002c00a80990012024c019825500ca0044054801319da06340f5821d0b5e018c5b4809a8017004c00a800b0666024c007808b002e)) (q (ReplayFast.packedGroup 3 0xf4c0038b99170200d41cc8589037d003600b8069000a000400d800d0e3a00ca006c02f002e001400080ef003a003c0168c230bca1e42005c00b005e007c012802300de005c00083d3001a0e645108bd706361aaa006c04b002e0042005c04b002e003407680cb002600dc0798011004e005c000800b07320e341ca8589007200c460f8c21021229b201cc0010b1200c40508130806f009c62c4013802e009c0258005000200bc1e983e90702056c01b804d0b26167c009807518b60e642c48bd1181201ac08785e48027005c00680ed0096004400b800d01da009c01783d3006e01342c9859f0b220e040008053008a) (ReplayFast.packedGroup 2 0x2a006400381c900023a3c0148e7c8003001c0008005002e01a400d84650065000600b8007005e000c4ec8a07000a002401580010efa3022004c0050016012c051800d00420024224400d809200f2005c02f001d000e22f8003039e1272003c02f0016005c000800d1736006c5cf80b1004e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24759 : (runProg 6 (evenMask 217) (s24759,get4 s24759 0) p24759).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3043 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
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
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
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
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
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
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  intro h23 h28 h30 h46 h54 h58 h61 h64 h69 h75 h84 h91 h93 h94 h104 h107 h108 h116 h117 h127
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u76 := (R u107 (R u91 (R u75 Z529 75) 91) 107)
  have u73 := (R u107 (R u91 (R u75 Z535 75) 91) 107)
  have u79 := (R u107 (R u91 (R u75 Z538 75) 91) 107)
  have u20 := (R u84 Z970 84)
  have u27 := (R u91 Z1341 91)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u105 := (R u108 (R u107 (R u75 Z2219 75) 107) 108)
  have u111 := (R u108 (R u107 (R u75 Z2222 75) 107) 108)
  have u99 := (R u108 (R u107 (R u75 Z2224 75) 107) 108)
  have u123 := (R u108 (R u107 (R u75 Z2225 75) 107) 108)
  have u44 := (R u108 Z2242 108)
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
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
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
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s24759 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5287,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1076,(R Z5858 u117 117),Z1076,Z1076⟩,⟨(R u108 Z2280 108),Z7026,(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3651⟩,⟨⟨(R Z295 u69 69),(R Z5411 u127 127),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z6162 u116 116),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R Z2612 u116 116),(R Z7546 u99 99),(R Z2612 u116 116),(R Z2612 u116 116)⟩,(R Z4539 u117 117)⟩,⟨⟨Z621,Z5625,Z621,Z621⟩,⟨Z1712,Z6472,Z1712,Z1712⟩,⟨(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R (R Z7768 u28 28) u116 116),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184)⟩,(R (R Z4820 u76 76) u93 93)⟩,⟨⟨(R u65 Z843 65),Z5741,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1924,(R Z6783 u28 28),Z1924,Z1924⟩,Z3320,Z4949⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5310,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1126 u94 94),Z5960,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u126 Z2382 126),(R (R Z7134 u28 28) u111 111),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3854⟩,⟨⟨(R u7 Z336 7),(R Z5529 u93 93),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u91 Z1421 91),(R Z6288 u116 116),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R (R Z2665 u99 99) u123 123),Z7599,(R (R Z2665 u99 99) u123 123),(R (R Z2665 u99 99) u123 123)⟩,Z4663⟩,⟨⟨Z679,(R Z5643 u117 117),Z679,Z679⟩,⟨Z1750,Z6532,Z1750,Z1750⟩,(R u121 Z2951 121),(R Z4841 u76 76)⟩,⟨⟨Z897,(R Z5773 u127 127),Z897,Z897⟩,⟨Z1977,(R Z6847 u28 28),Z1977,Z1977⟩,Z3375,Z5015⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5356,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1202,(R Z6004 u99 99),Z1202,Z1202⟩,⟨Z2454,(R Z7386 u116 116),Z2454,Z2454⟩,(R Z4249 u127 127)⟩,⟨⟨(R u1 Z395 1),(R (R Z5565 u93 93) u127 127),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1563,Z6352,Z1563,Z1563⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z7665 u116 116),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,(R (R Z4737 u76 76) u93 93)⟩,⟨⟨(R u7 Z719 7),(R Z5671 u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1771,Z6580,Z1771,Z1771⟩,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R Z4866 u76 76)⟩,⟨⟨(R (R Z943 u23 23) u27 27),Z5820,(R (R Z943 u23 23) u27 27),(R (R Z943 u23 23) u27 27)⟩,⟨(R u104 Z2068 104),Z6893,(R u104 Z2068 104),(R u104 Z2068 104)⟩,Z3470,Z5048⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5392,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1226 84),(R Z6062 u28 28),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u121 Z2541 121),(R Z7466 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R (R Z4407 u93 93) u117 117)⟩,⟨⟨Z466,(R Z5584 u93 93),Z466,Z466⟩,⟨Z1641,(R Z6424 u99 99),Z1641,Z1641⟩,⟨Z2836,(R (R Z7716 u99 99) u116 116),Z2836,Z2836⟩,(R Z4788 u76 76)⟩,⟨⟨Z798,Z5700,Z798,Z798⟩,⟨Z1874,(R (R Z6646 u99 99) u116 116),Z1874,Z1874⟩,Z3230,(R Z4895 u76 76)⟩,⟨⟨(R (R u84 Z1018 84) u116 116),Z5838,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z2136,(R Z6972 u28 28),Z2136,Z2136⟩,Z3545,(R Z5233 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z5293,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1088,(R Z5862 u127 127),Z1088,Z1088⟩,⟨Z2310,(R Z7072 u28 28),Z2310,Z2310⟩,Z3668⟩,⟨⟨(R u7 Z302 7),(R Z5417 u127 127),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1337 u94 94),Z6240,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2623,(R Z7571 u99 99),Z2623,Z2623⟩,Z4571⟩,⟨⟨(R (R (R Z647 u69 69) u73 73) u79 79),Z5629,(R (R (R Z647 u69 69) u73 73) u79 79),(R (R (R Z647 u69 69) u73 73) u79 79)⟩,⟨Z1724,(R Z6494 u28 28),Z1724,Z1724⟩,⟨(R u104 Z2914 104),(R (R Z7780 u99 99) u116 116),(R u104 Z2914 104),(R u104 Z2914 104)⟩,(R (R Z4824 u76 76) u93 93)⟩,⟨⟨(R u65 Z854 65),Z5745,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z6791 u116 116),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,Z3324,(R Z4977 u93 93)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5336 u93 93) u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z1161 71),Z5976,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u126 Z2390 126),Z7301,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z4055⟩,⟨⟨(R u7 Z342 7),(R (R Z5538 u93 93) u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u91 (R u84 Z1429 84) 91),Z6304,(R u91 (R u84 Z1429 84) 91),(R u91 (R u84 Z1429 84) 91)⟩,⟨Z2671,(R Z7621 u116 116),Z2671,Z2671⟩,Z4683⟩,⟨⟨Z689,(R Z5647 u117 117),Z689,Z689⟩,⟨Z1755,(R (R Z6544 u28 28) u99 99),Z1755,Z1755⟩,(R u121 Z2962 121),(R (R Z4845 u76 76) u117 117)⟩,⟨⟨(R u84 Z903 84),(R Z5778 u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u7 Z1995 7),(R Z6854 u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3384,(R Z5020 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5362 u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1209 84),(R Z6022 u116 116),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64) u176 176),Z7417,(R (R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64) u176 176),(R (R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64) u176 176)⟩,Z4275⟩,⟨⟨Z440,(R Z5569 u93 93),Z440,Z440⟩,⟨(R (R Z1578 u23 23) u27 27),Z6360,(R (R Z1578 u23 23) u27 27),(R (R Z1578 u23 23) u27 27)⟩,⟨(R u126 Z2809 126),(R Z7675 u111 111),(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R Z4745 u76 76)⟩,⟨⟨Z762,(R Z5686 u127 127),Z762,Z762⟩,⟨(R Z1791 u43 43),(R Z6596 u116 116),(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R u126 (R u121 Z3156 121) 126),(R Z4880 u76 76)⟩,⟨⟨(R u91 (R u84 Z952 84) 91),Z5826,(R u91 (R u84 Z952 84) 91),(R u91 (R u84 Z952 84) 91)⟩,⟨(R u104 Z2072 104),(R Z6899 u116 116),(R u104 Z2072 104),(R u104 Z2072 104)⟩,Z3491,(R (R Z5053 u117 117) u127 127)⟩⟩,⟨⟨⟨Z268,Z5397,Z268,Z268⟩,⟨Z1235,Z6080,Z1235,Z1235⟩,⟨(R Z2556 u117 117),(R Z7477 u116 116),(R Z2556 u117 117),(R Z2556 u117 117)⟩,(R (R Z4419 u93 93) u127 127)⟩,⟨⟨Z486,Z5592,Z486,Z486⟩,⟨(R Z1654 u94 94),(R Z6444 u116 116),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2857,(R Z7740 u28 28),Z2857,Z2857⟩,(R Z4793 u76 76)⟩,⟨⟨(R (R Z807 u76 76) u79 79),(R (R Z5704 u117 117) u127 127),(R (R Z807 u76 76) u79 79),(R (R Z807 u76 76) u79 79)⟩,⟨Z1893,(R Z6664 u111 111),Z1893,Z1893⟩,(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R (R Z4900 u76 76) u117 117) u127 127)⟩,⟨⟨(R (R u84 Z1022 84) u116 116),(R Z5842 u127 127),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),(R (R Z6994 u28 28) u99 99),(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170)⟩,Z3606,Z5239⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5301,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1103,Z5866,Z1103,Z1103⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R Z7097 u28 28),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z3765⟩,⟨⟨(R u7 Z315 7),(R Z5514 u93 93),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u91 (R u75 Z1370 75) 91),Z6252,(R u91 (R u75 Z1370 75) 91),(R u91 (R u75 Z1370 75) 91)⟩,⟨(R Z2634 u179 179),Z7582,(R Z2634 u179 179),(R Z2634 u179 179)⟩,Z4623⟩,⟨⟨Z653,Z5633,Z653,Z653⟩,⟨Z1734,Z6502,Z1734,Z1734⟩,⟨(R u57 Z2939 57),(R Z7806 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4828 u76 76)⟩,⟨⟨Z882,(R Z5752 u127 127),Z882,Z882⟩,⟨(R u104 Z1954 104),Z6823,(R u104 Z1954 104),(R u104 Z1954 104)⟩,Z3351,Z4988⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5344,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1169 71),Z5986,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2403,Z7337,Z2403,Z2403⟩,Z4103⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z5544 u93 93),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1461,Z6316,Z1461,Z1461⟩,⟨Z2678,Z7637,Z2678,Z2678⟩,Z4699⟩,⟨⟨(R Z699 u94 94),(R Z5651 u127 127),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1759,(R (R Z6562 u28 28) u116 116),Z1759,Z1759⟩,(R u126 (R u121 Z2997 121) 126),(R Z4854 u76 76)⟩,⟨⟨Z908,(R Z5782 u127 127),Z908,Z908⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z6883 u116 116),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,Z3390,Z5036⟩⟩,⟨⟨⟨(R Z164 u20 20),Z5375,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1215 84),Z6044,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u108 (R u104 Z2498 104) 108),(R Z7437 u99 99),(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,Z4305⟩,⟨⟨Z452,(R (R Z5576 u93 93) u127 127),Z452,Z452⟩,⟨Z1606,Z6400,Z1606,Z1606⟩,⟨(R u126 Z2816 126),(R (R Z7690 u28 28) u99 99),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R Z4750 u76 76) u127 127)⟩,⟨⟨Z774,(R Z5692 u127 127),Z774,Z774⟩,⟨Z1828,(R Z6618 u111 111),Z1828,Z1828⟩,(R u126 Z3200 126),(R Z4884 u76 76)⟩,⟨⟨(R u84 Z1001 84),Z5830,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u104 Z2076 104),(R Z6936 u28 28),(R u104 Z2076 104),(R u104 Z2076 104)⟩,Z3503,Z5198⟩⟩,⟨⟨⟨Z285,Z5401,Z285,Z285⟩,⟨(R u57 Z1253 57),Z6108,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z7505 u99 99),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,Z4443⟩,⟨⟨(R (R Z490 u73 73) u76 76),(R Z5597 u127 127),(R (R Z490 u73 73) u76 76),(R (R Z490 u73 73) u76 76)⟩,⟨Z1659,Z6452,Z1659,Z1659⟩,⟨(R Z2874 u117 117),(R Z7747 u28 28),(R Z2874 u117 117),(R Z2874 u117 117)⟩,(R Z4797 u76 76)⟩,⟨⟨(R u1 Z814 1),Z5715,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1899,(R (R Z6704 u111 111) u116 116),Z1899,Z1899⟩,(R u126 Z3303 126),Z4927⟩,⟨⟨(R Z1044 u23 23),(R (R Z5849 u117 117) u127 127),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R Z2187 u105 105),(R Z7000 u28 28),(R Z2187 u105 105),(R Z2187 u105 105)⟩,Z3611,Z5253⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5306 u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1115,(R (R Z5870 u117 117) u127 127),Z1115,Z1115⟩,⟨(R Z2346 u105 105),Z7122,(R Z2346 u105 105),(R Z2346 u105 105)⟩,Z3823⟩,⟨⟨(R u71 Z332 71),(R (R Z5520 u93 93) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u91 (R u75 Z1379 75) 91),(R Z6268 u99 99),(R u91 (R u75 Z1379 75) 91),(R u91 (R u75 Z1379 75) 91)⟩,⟨(R (R (R Z2660 u99 99) u116 116) u123 123),(R Z7591 u28 28),(R (R (R Z2660 u99 99) u116 116) u123 123),(R (R (R Z2660 u99 99) u116 116) u123 123)⟩,Z4639⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z5639 u117 117),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1743,Z6512,Z1743,Z1743⟩,⟨(R u57 Z2946 57),(R Z7822 u99 99),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4835 u76 76)⟩,⟨⟨(R Z888 u20 20),Z5769,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u104 Z1963 104),(R Z6840 u28 28),(R u104 Z1963 104),(R u104 Z1963 104)⟩,Z3357,(R Z5001 u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5349,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1177,Z5994,Z1177,Z1177⟩,⟨Z2415,Z7364,Z2415,Z2415⟩,Z4205⟩,⟨⟨(R u71 Z368 71),(R Z5561 u93 93),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z6338 u111 111),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R Z2690 u20 20),(R Z7651 u28 28),(R Z2690 u20 20),(R Z2690 u20 20)⟩,(R (R Z4719 u117 117) u127 127)⟩,⟨⟨(R Z704 u94 94),Z5664,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1763,Z6570,Z1763,Z1763⟩,(R u57 Z3029 57),(R Z4861 u76 76)⟩,⟨⟨Z917,Z5786,Z917,Z917⟩,⟨(R u104 Z2059 104),Z6889,(R u104 Z2059 104),(R u104 Z2059 104)⟩,Z3443,(R Z5041 u127 127)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),Z5380,(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨(R u84 Z1221 84),Z6054,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u57 Z2512 57),(R (R Z7451 u28 28) u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,(R Z4383 u93 93)⟩,⟨⟨Z459,(R (R Z5580 u93 93) u127 127),Z459,Z459⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z6412 u28 28),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2826,Z7699,Z2826,Z2826⟩,(R Z4776 u76 76)⟩,⟨⟨Z778,Z5696,Z778,Z778⟩,⟨(R u104 Z1857 104),Z6628,(R u104 Z1857 104),(R u104 Z1857 104)⟩,(R u126 Z3205 126),(R Z4889 u76 76)⟩,⟨⟨(R u84 Z1008 84),(R (R Z5834 u117 117) u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u104 Z2080 104),Z6953,(R u104 Z2080 104),(R u104 Z2080 104)⟩,Z3519,(R Z5223 u93 93)⟩⟩,⟨⟨⟨Z291,Z5406,Z291,Z291⟩,⟨Z1288,Z6128,Z1288,Z1288⟩,⟨(R Z2607 u116 116),(R Z7525 u28 28),(R Z2607 u116 116),(R Z2607 u116 116)⟩,(R Z4467 u127 127)⟩,⟨⟨Z606,Z5612,Z606,Z606⟩,⟨(R u65 Z1692 65),Z6464,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2878,(R (R Z7753 u28 28) u99 99),Z2878,Z2878⟩,(R (R Z4815 u76 76) u93 93)⟩,⟨⟨(R u1 Z827 1),Z5736,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R Z1920 u69 69) u117 117),Z6713,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,(R Z3315 u127 127),Z4944⟩,⟨⟨(R (R Z1072 u69 69) u117 117),Z5854,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R u108 (R u107 Z2273 107) 108),(R Z7016 u99 99),(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,Z3642,Z5270⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5290,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1077,(R (R Z5859 u117 117) u127 127),Z1077,Z1077⟩,⟨(R u108 Z2282 108),(R Z7036 u116 116),(R u108 Z2282 108),(R u108 Z2282 108)⟩,Z3661⟩,⟨⟨(R Z296 u69 69),(R Z5413 u117 117),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1322,(R Z6164 u116 116),Z1322,Z1322⟩,⟨Z2613,(R Z7551 u99 99),Z2613,Z2613⟩,Z4543⟩,⟨⟨Z623,Z5626,Z623,Z623⟩,⟨Z1717,(R Z6484 u111 111),Z1717,Z1717⟩,⟨(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),(R Z7769 u99 99),(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184)⟩,(R (R Z4821 u76 76) u93 93)⟩,⟨⟨(R u65 Z845 65),(R Z5742 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1931,Z6785,Z1931,Z1931⟩,Z3321,Z4950⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5312 u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1127 u94 94),Z5968,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u126 Z2384 126),(R (R Z7135 u28 28) u116 116),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3866⟩,⟨⟨(R u7 Z337 7),(R Z5530 u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u91 (R u84 Z1422 84) 91),Z6292,(R u91 (R u84 Z1422 84) 91),(R u91 (R u84 Z1422 84) 91)⟩,⟨Z2667,Z7606,Z2667,Z2667⟩,(R Z4671 u127 127)⟩,⟨⟨Z680,Z5644,Z680,Z680⟩,⟨Z1752,(R Z6536 u28 28),Z1752,Z1752⟩,(R u121 Z2953 121),(R Z4842 u76 76)⟩,⟨⟨Z899,Z5774,Z899,Z899⟩,⟨(R u7 Z1990 7),Z6848,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3376,Z5016⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5358,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1203 u20 20) u23 23),Z6008,(R (R Z1203 u20 20) u23 23),(R (R Z1203 u20 20) u23 23)⟩,⟨(R (R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64) u176 176),(R Z7397 u116 116),(R (R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64) u176 176),(R (R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64) u176 176)⟩,(R Z4259 u93 93)⟩,⟨⟨(R u1 Z396 1),(R Z5566 u93 93),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1569,Z6354,Z1569,Z1569⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z7667 u99 99),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,(R Z4739 u76 76)⟩,⟨⟨(R u7 Z720 7),Z5680,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1787 u43 43),(R Z6590 u111 111),(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64) u188 188),(R (R Z4867 u76 76) u127 127)⟩,⟨⟨(R u84 Z947 84),(R Z5822 u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u104 Z2069 104),(R Z6894 u99 99),(R u104 Z2069 104),(R u104 Z2069 104)⟩,Z3471,Z5049⟩⟩,⟨⟨⟨Z247,Z5394,Z247,Z247⟩,⟨(R u84 Z1227 84),Z6068,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u121 Z2542 121),(R Z7468 u99 99),(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R Z4411 u93 93)⟩,⟨⟨Z483,(R (R Z5585 u93 93) u127 127),Z483,Z483⟩,⟨Z1649,Z6428,Z1649,Z1649⟩,⟨Z2839,(R Z7717 u99 99),Z2839,Z2839⟩,(R Z4789 u76 76)⟩,⟨⟨Z800,(R Z5701 u127 127),Z800,Z800⟩,⟨Z1876,(R (R Z6648 u99 99) u116 116),Z1876,Z1876⟩,Z3231,(R Z4896 u76 76)⟩,⟨⟨(R (R u84 Z1019 84) u116 116),(R Z5839 u117 117),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),(R Z6975 u99 99),(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170)⟩,Z3546,(R (R Z5234 u93 93) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z5296,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z5863 u117 117),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z2313,Z7073,Z2313,Z2313⟩,Z3754⟩,⟨⟨(R u7 Z303 7),(R Z5509 u93 93),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1338,Z6244,Z1338,Z1338⟩,⟨Z2629,Z7572,Z2629,Z2629⟩,(R Z4575 u117 117)⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u93 93),Z5630,(R (R (R Z649 u69 69) u79 79) u93 93),(R (R (R Z649 u69 69) u79 79) u93 93)⟩,⟨Z1726,(R Z6496 u28 28),Z1726,Z1726⟩,⟨(R u104 Z2920 104),(R Z7784 u111 111),(R u104 Z2920 104),(R u104 Z2920 104)⟩,(R (R (R Z4825 u76 76) u93 93) u127 127)⟩,⟨⟨(R u65 Z856 65),(R Z5746 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R Z6808 u28 28),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166)⟩,Z3325,Z4983⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5338 u93 93),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1163 71),Z5978,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u126 Z2391 126),Z7314,(R u126 Z2391 126),(R u126 Z2391 126)⟩,(R Z4067 u93 93)⟩,⟨⟨(R u71 Z361 71),(R Z5540 u93 93),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1431 84),Z6306,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2672,Z7622,Z2672,Z2672⟩,(R Z4689 u127 127)⟩,⟨⟨Z691,(R Z5648 u117 117),Z691,Z691⟩,⟨Z1756,(R Z6546 u28 28),Z1756,Z1756⟩,(R (R u121 (R Z2964 u105 105) 121) u123 123),(R Z4846 u76 76)⟩,⟨⟨(R u84 Z904 84),(R Z5779 u117 117),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u7 Z1996 7),(R Z6871 u111 111),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3385,Z5029⟩⟩,⟨⟨⟨Z141,Z5366,Z141,Z141⟩,⟨Z1210,(R Z6024 u116 116),Z1210,Z1210⟩,⟨(R u108 (R u104 Z2491 104) 108),(R Z7424 u28 28),(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,Z4283⟩,⟨⟨Z443,(R Z5570 u93 93),Z443,Z443⟩,⟨(R (R Z1579 u23 23) u27 27),(R Z6364 u28 28),(R (R Z1579 u23 23) u27 27),(R (R Z1579 u23 23) u27 27)⟩,⟨(R u126 Z2812 126),(R Z7676 u116 116),(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R Z4746 u76 76)⟩,⟨⟨Z768,Z5687,Z768,Z768⟩,⟨Z1818,Z6600,Z1818,Z1818⟩,(R u126 Z3195 126),(R Z4881 u76 76)⟩,⟨⟨(R u84 Z997 84),(R Z5827 u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u104 Z2073 104),Z6900,(R u104 Z2073 104),(R u104 Z2073 104)⟩,Z3498,Z5054⟩⟩,⟨⟨⟨Z269,Z5398,Z269,Z269⟩,⟨(R u57 Z1242 57),(R Z6092 u111 111),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2560,(R Z7491 u28 28),Z2560,Z2560⟩,Z4431⟩,⟨⟨(R (R Z487 u73 73) u76 76),Z5593,(R (R Z487 u73 73) u76 76),(R (R Z487 u73 73) u76 76)⟩,⟨(R Z1655 u94 94),Z6446,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2858,(R (R Z7741 u28 28) u99 99),Z2858,Z2858⟩,(R Z4794 u76 76)⟩,⟨⟨(R Z808 u79 79),Z5705,(R Z808 u79 79),(R Z808 u79 79)⟩,⟨Z1894,(R Z6668 u116 116),Z1894,Z1894⟩,(R (R (R Z3235 u61 61) u64 64) u191 191),(R Z4901 u76 76)⟩,⟨⟨Z1023,Z5845,Z1023,Z1023⟩,⟨(R u108 Z2173 108),(R Z6995 u28 28),(R u108 Z2173 108),(R u108 Z2173 108)⟩,Z3608,Z5241⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5303 u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1105,(R Z5867 u127 127),Z1105,Z1105⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z7101,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3795⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R Z5515 u93 93),(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨(R u91 Z1372 91),(R Z6256 u28 28),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R Z2635 u179 179),(R Z7588 u28 28),(R Z2635 u179 179),(R Z2635 u179 179)⟩,Z4627⟩,⟨⟨Z654,Z5635,Z654,Z654⟩,⟨Z1736,Z6504,Z1736,Z1736⟩,⟨(R u57 Z2940 57),(R Z7817 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4830 u76 76)⟩,⟨⟨Z884,Z5762,Z884,Z884⟩,⟨Z1957,(R Z6827 u116 116),Z1957,Z1957⟩,Z3352,Z4989⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5345,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u71 Z1171 71),Z5988,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2404,(R Z7341 u116 116),Z2404,Z2404⟩,Z4111⟩,⟨⟨(R u71 Z365 71),(R Z5548 u93 93),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z6320,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2680,(R (R Z7645 u28 28) u99 99),Z2680,Z2680⟩,Z4703⟩,⟨⟨(R Z701 u94 94),(R Z5652 u127 127),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1760,(R (R Z6564 u28 28) u116 116),Z1760,Z1760⟩,(R u126 (R u121 Z2998 121) 126),(R Z4856 u76 76)⟩,⟨⟨Z909,(R Z5783 u117 117),Z909,Z909⟩,⟨(R u71 Z2019 71),Z6886,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3412,Z5037⟩⟩,⟨⟨⟨(R Z165 u20 20),Z5376,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1217,Z6046,Z1217,Z1217⟩,⟨(R u104 Z2500 104),(R Z7442 u116 116),(R u104 Z2500 104),(R u104 Z2500 104)⟩,Z4307⟩,⟨⟨Z453,(R (R Z5577 u93 93) u117 117),Z453,Z453⟩,⟨Z1614,Z6404,Z1614,Z1614⟩,⟨(R u126 Z2818 126),(R Z7691 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4768 u76 76)⟩,⟨⟨Z775,Z5693,Z775,Z775⟩,⟨Z1834,(R Z6620 u111 111),Z1834,Z1834⟩,(R u126 Z3201 126),(R Z4886 u76 76)⟩,⟨⟨(R u84 Z1002 84),(R Z5831 u127 127),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u104 Z2077 104),(R Z6939 u99 99),(R u104 Z2077 104),(R u104 Z2077 104)⟩,Z3505,Z5201⟩⟩,⟨⟨⟨Z287,(R Z5402 u127 127),Z287,Z287⟩,⟨(R u121 (R u91 Z1265 91) 121),Z6112,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z7506,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,Z4447⟩,⟨⟨Z557,Z5606,Z557,Z557⟩,⟨(R u1 Z1663 1),(R Z6454 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2875 u117 117) u127 127),(R (R Z7748 u28 28) u99 99),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,(R (R Z4798 u76 76) u127 127)⟩,⟨⟨(R u1 Z817 1),Z5725,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1902,(R Z6708 u111 111),Z1902,Z1902⟩,(R u126 Z3304 126),Z4929⟩,⟨⟨(R Z1046 u23 23),Z5850,(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R u108 (R u107 Z2269 107) 108),Z7003,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,Z3613,Z5256⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),(R Z5307 u117 117),(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73)⟩,⟨Z1118,(R (R Z5871 u117 117) u127 127),Z1118,Z1118⟩,⟨(R (R Z2347 u105 105) u111 111),(R Z7129 u28 28),(R (R Z2347 u105 105) u111 111),(R (R Z2347 u105 105) u111 111)⟩,Z3824⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),(R Z5522 u93 93),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79)⟩,⟨(R u91 (R u75 Z1381 75) 91),Z6270,(R u91 (R u75 Z1381 75) 91),(R u91 (R u75 Z1381 75) 91)⟩,⟨(R (R Z2661 u116 116) u123 123),(R (R Z7594 u28 28) u111 111),(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩,(R Z4647 u127 127)⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5640,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1744,(R Z6522 u111 111),Z1744,Z1744⟩,⟨(R u57 Z2947 57),(R (R Z7831 u99 99) u111 111),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4836 u76 76)⟩,⟨⟨(R u84 Z891 84),(R Z5770 u117 117),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u104 Z1965 104),(R (R Z6841 u28 28) u99 99),(R u104 Z1965 104),(R u104 Z1965 104)⟩,Z3359,Z5010⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5350,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1182,Z5996,Z1182,Z1182⟩,⟨(R Z2423 u43 43),Z7371,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z4227⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R (R Z5562 u93 93) u117 117),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1553,(R Z6340 u111 111),Z1553,Z1553⟩,⟨(R Z2692 u20 20),Z7654,(R Z2692 u20 20),(R Z2692 u20 20)⟩,(R Z4727 u127 127)⟩,⟨⟨(R u7 Z707 7),Z5667,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1764,Z6572,Z1764,Z1764⟩,(R (R Z3043 u27 27) u43 43),(R Z4862 u76 76)⟩,⟨⟨(R (R (R Z938 u20 20) u23 23) u27 27),(R Z5787 u127 127),(R (R (R Z938 u20 20) u23 23) u27 27),(R (R (R Z938 u20 20) u23 23) u27 27)⟩,⟨(R u104 Z2061 104),Z6890,(R u104 Z2061 104),(R u104 Z2061 104)⟩,Z3446,Z5045⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5381 u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1223,Z6056,Z1223,Z1223⟩,⟨(R u57 Z2518 57),(R Z7452 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,(R Z4391 u93 93)⟩,⟨⟨Z461,(R (R Z5581 u93 93) u117 117),Z461,Z461⟩,⟨Z1637,Z6416,Z1637,Z1637⟩,⟨Z2827,(R Z7705 u99 99),Z2827,Z2827⟩,(R Z4782 u76 76)⟩,⟨⟨Z779,(R Z5697 u127 127),Z779,Z779⟩,⟨(R u108 Z1859 108),(R Z6630 u99 99),(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u126 Z3207 126),(R Z4891 u76 76)⟩,⟨⟨(R u84 Z1010 84),Z5835,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u104 Z2081 104),(R Z6961 u28 28),(R u104 Z2081 104),(R u104 Z2081 104)⟩,Z3521,(R Z5227 u93 93)⟩⟩,⟨⟨⟨Z292,(R Z5407 u127 127),Z292,Z292⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z6130 u28 28),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R Z2608 u116 116),(R (R Z7529 u28 28) u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z4485⟩,⟨⟨Z609,Z5614,Z609,Z609⟩,⟨(R u65 Z1695 65),(R Z6466 u99 99),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2885,(R (R Z7756 u28 28) u111 111),Z2885,Z2885⟩,(R (R Z4816 u76 76) u93 93)⟩,⟨⟨(R u1 Z828 1),(R Z5737 u127 127),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R (R Z1921 u69 69) u117 117),Z6725,(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,Z3317,Z4945⟩,⟨⟨(R (R (R Z1073 u69 69) u93 93) u117 117),Z5855,(R (R (R Z1073 u69 69) u93 93) u117 117),(R (R (R Z1073 u69 69) u93 93) u117 117)⟩,⟨(R u108 (R u107 Z2274 107) 108),(R (R Z7020 u99 99) u116 116),(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,Z3644,Z5275⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5291 u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1079,Z5860,Z1079,Z1079⟩,⟨(R u108 (R Z2294 u76 76) 108),(R Z7058 u28 28),(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,Z3663⟩,⟨⟨(R Z297 u69 69),(R (R Z5414 u117 117) u127 127),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1328,Z6168,Z1328,Z1328⟩,⟨Z2619,(R Z7555 u116 116),Z2619,Z2619⟩,(R Z4551 u127 127)⟩,⟨⟨Z625,Z5627,Z625,Z625⟩,⟨Z1720,(R Z6488 u116 116),Z1720,Z1720⟩,⟨(R u104 Z2907 104),(R Z7774 u116 116),(R u104 Z2907 104),(R u104 Z2907 104)⟩,(R (R (R Z4822 u76 76) u93 93) u117 117)⟩,⟨⟨(R u65 Z847 65),(R Z5743 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R Z6786 u99 99),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166)⟩,Z3322,(R Z4951 u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5328 u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1128 u94 94),Z5970,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u126 Z2386 126),(R Z7136 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3868⟩,⟨⟨(R u7 Z339 7),(R (R Z5531 u93 93) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u91 Z1424 91),Z6296,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2668,(R Z7612 u99 99),Z2668,Z2668⟩,Z4675⟩,⟨⟨Z683,Z5645,Z683,Z683⟩,⟨Z1753,(R Z6538 u28 28),Z1753,Z1753⟩,(R u121 Z2958 121),(R Z4843 u76 76)⟩,⟨⟨(R u84 Z901 84),Z5776,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u7 Z1992 7),(R Z6849 u99 99),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3378,Z5018⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5360,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1205 u20 20) u23 23),(R Z6018 u111 111),(R (R Z1205 u20 20) u23 23),(R (R Z1205 u20 20) u23 23)⟩,⟨(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176),Z7405,(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176),(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176)⟩,Z4263⟩,⟨⟨(R u1 Z404 1),(R Z5567 u93 93),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R (R Z1574 u23 23) u27 27),Z6356,(R (R Z1574 u23 23) u27 27),(R (R Z1574 u23 23) u27 27)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R Z7671 u99 99) u116 116),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,(R Z4741 u76 76)⟩,⟨⟨(R u7 Z725 7),Z5682,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1788,(R Z6592 u111 111),Z1788,Z1788⟩,(R (R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64) u188 188),(R Z4876 u76 76)⟩,⟨⟨(R u91 (R u84 Z948 84) 91),Z5823,(R u91 (R u84 Z948 84) 91),(R u91 (R u84 Z948 84) 91)⟩,⟨(R u104 Z2070 104),Z6895,(R u104 Z2070 104),(R u104 Z2070 104)⟩,Z3472,(R Z5050 u127 127)⟩⟩,⟨⟨⟨Z262,Z5395,Z262,Z262⟩,⟨Z1228,(R Z6074 u99 99),Z1228,Z1228⟩,⟨(R u121 Z2547 121),(R (R Z7472 u99 99) u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R Z4413 u93 93)⟩,⟨⟨Z484,(R (R Z5586 u93 93) u127 127),Z484,Z484⟩,⟨Z1652,(R Z6440 u111 111),Z1652,Z1652⟩,⟨Z2842,(R Z7732 u116 116),Z2842,Z2842⟩,(R Z4791 u76 76)⟩,⟨⟨(R (R Z805 u76 76) u79 79),(R Z5702 u117 117),(R (R Z805 u76 76) u79 79),(R (R Z805 u76 76) u79 79)⟩,⟨Z1879,(R Z6650 u99 99),Z1879,Z1879⟩,(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R Z4897 u76 76) u127 127)⟩,⟨⟨(R (R u84 Z1020 84) u116 116),Z5840,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),Z6976,(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170)⟩,Z3547,Z5235⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5297 u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z5864 u117 117),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z7076,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3755⟩,⟨⟨(R u7 Z304 7),(R Z5511 u93 93),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1339 u94 94),Z6248,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2632,(R Z7578 u28 28),Z2632,Z2632⟩,Z4579⟩,⟨⟨(R (R (R (R Z651 u69 69) u73 73) u79 79) u93 93),(R Z5631 u127 127),(R (R (R (R Z651 u69 69) u73 73) u79 79) u93 93),(R (R (R (R Z651 u69 69) u73 73) u79 79) u93 93)⟩,⟨Z1729,Z6498,Z1729,Z1729⟩,⟨(R u104 Z2924 104),(R Z7785 u116 116),(R u104 Z2924 104),(R u104 Z2924 104)⟩,(R Z4826 u76 76)⟩,⟨⟨Z864,(R Z5748 u117 117),Z864,Z864⟩,⟨(R u104 Z1951 104),Z6812,(R u104 Z1951 104),(R u104 Z1951 104)⟩,Z3326,Z4985⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5340,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1165 71),Z5980,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u126 Z2393 126),(R Z7322 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z4071⟩,⟨⟨(R u71 Z362 71),(R (R Z5541 u93 93) u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u84 Z1435 84),Z6308,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2674,(R Z7633 u28 28),Z2674,Z2674⟩,(R Z4691 u127 127)⟩,⟨⟨Z693,(R (R Z5649 u117 117) u127 127),Z693,Z693⟩,⟨Z1757,(R Z6548 u28 28),Z1757,Z1757⟩,(R u126 (R u121 Z2992 121) 126),(R Z4847 u76 76)⟩,⟨⟨(R u84 Z905 84),Z5780,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u7 Z1997 7),(R Z6872 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3386,Z5033⟩⟩,⟨⟨⟨(R Z162 u20 20),Z5371,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1212,Z6028,Z1212,Z1212⟩,⟨(R u104 Z2495 104),(R Z7427 u99 99),(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z4291⟩,⟨⟨Z446,(R (R Z5573 u93 93) u117 117),Z446,Z446⟩,⟨(R u91 Z1584 91),Z6368,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u126 Z2813 126),(R Z7687 u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R Z4748 u76 76)⟩,⟨⟨Z770,Z5688,Z770,Z770⟩,⟨Z1821,(R Z6602 u99 99),Z1821,Z1821⟩,(R u126 Z3197 126),(R (R Z4882 u76 76) u127 127)⟩,⟨⟨(R u84 Z998 84),(R Z5828 u117 117),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u104 Z2074 104),Z6920,(R u104 Z2074 104),(R u104 Z2074 104)⟩,Z3500,(R Z5056 u127 127)⟩⟩,⟨⟨⟨Z270,(R Z5399 u117 117),Z270,Z270⟩,⟨(R u57 Z1244 57),(R Z6096 u116 116),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2576,Z7495,Z2576,Z2576⟩,Z4437⟩,⟨⟨(R (R Z488 u73 73) u76 76),(R Z5594 u117 117),(R (R Z488 u73 73) u76 76),(R (R Z488 u73 73) u76 76)⟩,⟨(R Z1656 u94 94),Z6448,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z7742 u28 28),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,(R (R Z4795 u76 76) u117 117)⟩,⟨⟨(R (R Z809 u76 76) u79 79),(R Z5706 u127 127),(R (R Z809 u76 76) u79 79),(R (R Z809 u76 76) u79 79)⟩,⟨Z1895,Z6672,Z1895,Z1895⟩,(R u126 Z3301 126),(R (R Z4903 u76 76) u127 127)⟩,⟨⟨Z1032,(R Z5846 u127 127),Z1032,Z1032⟩,⟨(R u108 Z2175 108),(R (R Z6998 u28 28) u111 111),(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3609,(R Z5243 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5304,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1108,(R Z5868 u127 127),Z1108,Z1108⟩,⟨(R (R Z2342 u105 105) u111 111),(R Z7111 u99 99),(R (R Z2342 u105 105) u111 111),(R (R Z2342 u105 105) u111 111)⟩,Z3799⟩,⟨⟨(R u71 Z321 71),(R (R Z5517 u93 93) u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u91 (R u75 Z1373 75) 91),Z6260,(R u91 (R u75 Z1373 75) 91),(R u91 (R u75 Z1373 75) 91)⟩,⟨(R Z2636 u179 179),(R Z7589 u28 28),(R Z2636 u179 179),(R Z2636 u179 179)⟩,Z4631⟩,⟨⟨Z657,Z5636,Z657,Z657⟩,⟨Z1740,(R Z6506 u99 99),Z1740,Z1740⟩,⟨(R u57 Z2941 57),(R (R Z7820 u99 99) u111 111),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4832 u76 76)⟩,⟨⟨(R Z885 u20 20),Z5766,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u104 Z1961 104),(R Z6829 u28 28),(R u104 Z1961 104),(R u104 Z1961 104)⟩,Z3353,(R Z4990 u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5346,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u71 Z1174 71),(R Z5990 u28 28),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2409,Z7347,Z2409,Z2409⟩,(R Z4119 u127 127)⟩,⟨⟨(R u71 Z366 71),(R Z5549 u93 93),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z6326,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨Z2683,(R Z7646 u28 28),Z2683,Z2683⟩,(R Z4705 u127 127)⟩,⟨⟨(R Z702 u94 94),Z5661,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1761,(R Z6566 u28 28),Z1761,Z1761⟩,(R u57 Z3019 57),(R Z4857 u76 76)⟩,⟨⟨Z910,(R Z5784 u117 117),Z910,Z910⟩,⟨(R u104 Z2057 104),Z6887,(R u104 Z2057 104),(R u104 Z2057 104)⟩,Z3413,Z5039⟩⟩,⟨⟨⟨(R Z166 u20 20),Z5377,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z1219 84),Z6048,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2507,(R (R Z7446 u28 28) u99 99),Z2507,Z2507⟩,(R Z4311 u127 127)⟩,⟨⟨Z454,(R Z5578 u93 93),Z454,Z454⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6408,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2821 u117 117),(R (R Z7695 u28 28) u116 116),(R Z2821 u117 117),(R Z2821 u117 117)⟩,(R (R Z4770 u76 76) u93 93)⟩,⟨⟨Z776,(R Z5694 u117 117),Z776,Z776⟩,⟨(R (R (R Z1844 u40 40) u44 44) u164 164),(R Z6622 u116 116),(R (R (R Z1844 u40 40) u44 44) u164 164),(R (R (R Z1844 u40 40) u44 44) u164 164)⟩,(R u126 Z3202 126),(R Z4887 u76 76)⟩,⟨⟨(R u84 Z1004 84),(R Z5832 u117 117),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u104 Z2078 104),Z6940,(R u104 Z2078 104),(R u104 Z2078 104)⟩,Z3506,Z5206⟩⟩,⟨⟨⟨Z288,Z5403,Z288,Z288⟩,⟨(R u121 Z1270 121),Z6114,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z7512 u28 28),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,(R Z4455 u117 117)⟩,⟨⟨(R (R (R (R Z569 u11 11) u28 28) u44 44) u140 140),Z5610,(R (R (R (R Z569 u11 11) u28 28) u44 44) u140 140),(R (R (R (R Z569 u11 11) u28 28) u44 44) u140 140)⟩,⟨(R u1 Z1666 1),(R Z6456 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2876 u127 127),(R (R (R Z7751 u28 28) u99 99) u111 111),(R Z2876 u127 127),(R Z2876 u127 127)⟩,(R (R Z4813 u76 76) u93 93)⟩,⟨⟨(R u1 Z823 1),Z5730,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1908,(R Z6710 u116 116),Z1908,Z1908⟩,(R u126 Z3305 126),Z4932⟩,⟨⟨(R Z1047 u23 23),(R Z5852 u127 127),(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨(R u108 (R u107 Z2270 107) 108),(R Z7009 u99 99),(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,Z3633,(R Z5257 u127 127)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z5308 u117 117),Z35,Z35⟩,⟨(R Z1123 u94 94),(R Z5872 u127 127),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u126 Z2377 126),(R (R Z7130 u28 28) u99 99),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3825⟩,⟨⟨Z334,(R Z5525 u93 93),Z334,Z334⟩,⟨(R u91 (R u75 Z1384 75) 91),Z6272,(R u91 (R u75 Z1384 75) 91),(R u91 (R u75 Z1384 75) 91)⟩,⟨(R (R (R Z2663 u99 99) u116 116) u123 123),(R (R Z7595 u28 28) u116 116),(R (R (R Z2663 u99 99) u116 116) u123 123),(R (R (R Z2663 u99 99) u116 116) u123 123)⟩,Z4655⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5641,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1746,(R Z6524 u111 111),Z1746,Z1746⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R Z7832 u99 99) u116 116),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,(R (R Z4837 u76 76) u127 127)⟩,⟨⟨(R u84 Z892 84),Z5771,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u104 Z1966 104),(R Z6842 u28 28),(R u104 Z1966 104),(R u104 Z1966 104)⟩,Z3372,(R Z5011 u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5351 u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1197,Z5998,Z1197,Z1197⟩,⟨Z2425,(R Z7377 u99 99),Z2425,Z2425⟩,(R Z4239 u117 117)⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z5563 u93 93),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1556,(R Z6344 u116 116),Z1556,Z1556⟩,⟨Z2735,(R Z7660 u99 99),Z2735,Z2735⟩,(R Z4734 u76 76)⟩,⟨⟨(R u7 Z713 7),Z5669,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1766,(R Z6574 u99 99),Z1766,Z1766⟩,Z3071,(R Z4863 u76 76)⟩,⟨⟨(R (R Z940 u20 20) u23 23),(R Z5788 u127 127),(R (R Z940 u20 20) u23 23),(R (R Z940 u20 20) u23 23)⟩,⟨(R u104 Z2062 104),(R Z6891 u28 28),(R u104 Z2062 104),(R u104 Z2062 104)⟩,Z3447,(R Z5046 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5390,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1224,Z6058,Z1224,Z1224⟩,⟨Z2530,Z7455,Z2530,Z2530⟩,(R Z4399 u93 93)⟩,⟨⟨Z462,(R (R Z5582 u93 93) u117 117),Z462,Z462⟩,⟨Z1638,Z6420,Z1638,Z1638⟩,⟨Z2830,(R Z7710 u116 116),Z2830,Z2830⟩,(R Z4786 u76 76)⟩,⟨⟨Z780,(R Z5698 u117 117),Z780,Z780⟩,⟨(R u108 (R u104 Z1862 104) 108),(R Z6632 u99 99),(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,(R u126 (R Z3210 u94 94) 126),(R Z4892 u76 76)⟩,⟨⟨(R u84 Z1013 84),(R Z5836 u127 127),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u104 Z2082 104),(R Z6964 u99 99),(R u104 Z2082 104),(R u104 Z2082 104)⟩,Z3522,(R Z5230 u93 93)⟩⟩,⟨⟨⟨Z293,Z5409,Z293,Z293⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z6132 u28 28),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R Z2610 u116 116),(R Z7530 u28 28),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z4523⟩,⟨⟨Z615,Z5615,Z615,Z615⟩,⟨(R u65 Z1704 65),(R Z6468 u99 99),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R (R Z7757 u28 28) u116 116),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184)⟩,(R (R Z4818 u76 76) u93 93)⟩,⟨⟨(R u1 Z830 1),Z5738,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R (R Z1922 u69 69) u117 117),Z6742,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,Z3318,Z4946⟩,⟨⟨(R (R (R Z1074 u69 69) u93 93) u117 117),(R Z5856 u127 127),(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨(R u108 (R u107 Z2276 107) 108),(R Z7021 u99 99),(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,Z3645,Z5285⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z5292,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1082,(R Z5861 u127 127),Z1082,Z1082⟩,⟨Z2295,Z7062,Z2295,Z2295⟩,Z3666⟩,⟨⟨(R Z298 u69 69),Z5415,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1336 u94 94),Z6236,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2620,(R Z7568 u28 28),Z2620,Z2620⟩,Z4567⟩,⟨⟨(R (R (R (R Z646 u69 69) u73 73) u79 79) u93 93),(R Z5628 u117 117),(R (R (R (R Z646 u69 69) u73 73) u79 79) u93 93),(R (R (R (R Z646 u69 69) u73 73) u79 79) u93 93)⟩,⟨Z1723,Z6492,Z1723,Z1723⟩,⟨(R u104 Z2912 104),(R Z7776 u99 99),(R u104 Z2912 104),(R u104 Z2912 104)⟩,(R (R Z4823 u76 76) u93 93)⟩,⟨⟨(R u65 Z849 65),Z5744,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),Z6787,(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166)⟩,Z3323,(R Z4971 u93 93)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5333 u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z1158 71),Z5972,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u126 Z2388 126),Z7139,(R u126 Z2388 126),(R u126 Z2388 126)⟩,(R Z4031 u76 76)⟩,⟨⟨(R u7 Z340 7),(R Z5534 u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u91 (R u84 Z1425 84) 91),Z6300,(R u91 (R u84 Z1425 84) 91),(R u91 (R u84 Z1425 84) 91)⟩,⟨Z2669,(R Z7620 u111 111),Z2669,Z2669⟩,(R Z4679 u117 117)⟩,⟨⟨Z687,(R Z5646 u127 127),Z687,Z687⟩,⟨Z1754,(R (R Z6542 u28 28) u99 99),Z1754,Z1754⟩,(R u121 Z2960 121),(R Z4844 u76 76)⟩,⟨⟨(R u84 Z902 84),Z5777,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u7 Z1993 7),Z6850,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3382,Z5019⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5361,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1207 u20 20) u23 23),(R Z6020 u111 111),(R (R Z1207 u20 20) u23 23),(R (R Z1207 u20 20) u23 23)⟩,⟨(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R Z7413 u28 28),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176)⟩,Z4271⟩,⟨⟨(R u1 Z405 1),(R (R Z5568 u93 93) u117 117),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1577 u23 23),Z6358,(R Z1577 u23 23),(R Z1577 u23 23)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z7672 u99 99),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,(R Z4743 u76 76)⟩,⟨⟨Z758,Z5685,Z758,Z758⟩,⟨(R Z1790 u43 43),(R Z6594 u116 116),(R Z1790 u43 43),(R Z1790 u43 43)⟩,(R (R Z3119 u116 116) u123 123),(R Z4877 u76 76)⟩,⟨⟨(R u84 Z950 84),Z5825,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u104 Z2071 104),(R Z6898 u111 111),(R u104 Z2071 104),(R u104 Z2071 104)⟩,Z3489,(R Z5052 u117 117)⟩⟩,⟨⟨⟨Z267,(R Z5396 u127 127),Z267,Z267⟩,⟨Z1232,(R Z6076 u99 99),Z1232,Z1232⟩,⟨(R u121 Z2548 121),(R Z7476 u111 111),(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R Z4415 u93 93)⟩,⟨⟨Z485,Z5588,Z485,Z485⟩,⟨(R Z1653 u94 94),(R Z6442 u116 116),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R Z2850 u23 23),(R Z7735 u28 28),(R Z2850 u23 23),(R Z2850 u23 23)⟩,(R Z4792 u76 76)⟩,⟨⟨(R (R Z806 u76 76) u79 79),(R Z5703 u117 117),(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,⟨Z1885,(R Z6652 u99 99),Z1885,Z1885⟩,(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R Z4899 u76 76) u117 117)⟩,⟨⟨(R (R u84 Z1021 84) u116 116),Z5841,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z6982 u28 28),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3550,Z5237⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5299 u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R Z5865 u117 117) u127 127),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z7089,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3756⟩,⟨⟨(R u7 Z306 7),(R Z5513 u93 93),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1340 u94 94),Z6250,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2633,(R Z7581 u99 99),Z2633,Z2633⟩,(R Z4587 u127 127)⟩,⟨⟨Z652,Z5632,Z652,Z652⟩,⟨Z1732,Z6500,Z1732,Z1732⟩,⟨(R Z2926 u116 116),(R Z7796 u116 116),(R Z2926 u116 116),(R Z2926 u116 116)⟩,(R Z4827 u76 76)⟩,⟨⟨Z869,Z5750,Z869,Z869⟩,⟨(R u104 Z1953 104),(R Z6816 u116 116),(R u104 Z1953 104),(R u104 Z1953 104)⟩,Z3328,Z4986⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5342,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u71 Z1167 71),Z5984,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u126 Z2394 126),Z7326,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z4091⟩,⟨⟨(R u71 Z363 71),(R Z5543 u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1438 84),(R Z6312 u28 28),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2677,(R Z7636 u99 99),Z2677,Z2677⟩,(R Z4695 u117 117)⟩,⟨⟨Z696,Z5650,Z696,Z696⟩,⟨Z1758,(R (R Z6560 u28 28) u111 111),Z1758,Z1758⟩,(R u126 (R u121 Z2996 121) 126),(R (R Z4848 u76 76) u127 127)⟩,⟨⟨(R u84 Z906 84),Z5781,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6873,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,Z3388,Z5034⟩⟩,⟨⟨⟨Z163,Z5374,Z163,Z163⟩,⟨(R u84 Z1213 84),Z6040,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u108 (R u104 Z2497 104) 108),Z7428,(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,(R Z4299 u117 117)⟩,⟨⟨Z450,(R Z5575 u93 93),Z450,Z450⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),(R Z6392 u111 111),(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨(R u126 Z2815 126),(R Z7689 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4749 u76 76)⟩,⟨⟨Z771,Z5691,Z771,Z771⟩,⟨Z1822,(R Z6604 u99 99),Z1822,Z1822⟩,(R u126 Z3198 126),(R Z4883 u76 76)⟩,⟨⟨(R u84 Z999 84),Z5829,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u104 Z2075 104),Z6926,(R u104 Z2075 104),(R u104 Z2075 104)⟩,Z3501,Z5196⟩⟩,⟨⟨⟨Z271,Z5400,Z271,Z271⟩,⟨(R u57 Z1245 57),Z6100,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z7502 u28 28),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,Z4439⟩,⟨⟨(R (R Z489 u73 73) u76 76),Z5596,(R (R Z489 u73 73) u76 76),(R (R Z489 u73 73) u76 76)⟩,⟨(R Z1658 u94 94),Z6450,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R (R Z2873 u117 117) u127 127),(R (R Z7746 u28 28) u116 116),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,(R Z4796 u76 76)⟩,⟨⟨Z811,(R Z5707 u127 127),Z811,Z811⟩,⟨Z1897,(R (R Z6702 u111 111) u116 116),Z1897,Z1897⟩,(R u126 Z3302 126),Z4921⟩,⟨⟨Z1041,(R Z5848 u117 117),Z1041,Z1041⟩,⟨(R u108 Z2177 108),(R (R Z6999 u28 28) u116 116),(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3610,Z5245⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5305,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1114,(R Z5869 u117 117),Z1114,Z1114⟩,⟨(R (R Z2344 u105 105) u111 111),Z7112,(R (R Z2344 u105 105) u111 111),(R (R Z2344 u105 105) u111 111)⟩,Z3800⟩,⟨⟨(R u71 Z322 71),(R Z5519 u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u91 (R u75 Z1375 75) 91),Z6264,(R u91 (R u75 Z1375 75) 91),(R u91 (R u75 Z1375 75) 91)⟩,⟨(R Z2638 u179 179),(R (R Z7590 u28 28) u99 99),(R Z2638 u179 179),(R Z2638 u179 179)⟩,(R Z4635 u117 117)⟩,⟨⟨Z663,(R Z5637 u127 127),Z663,Z663⟩,⟨Z1741,(R Z6508 u99 99),Z1741,Z1741⟩,⟨(R u57 Z2945 57),(R (R Z7821 u99 99) u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4833 u76 76)⟩,⟨⟨(R Z887 u20 20),Z5768,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u104 Z1962 104),(R Z6837 u116 116),(R u104 Z1962 104),(R u104 Z1962 104)⟩,Z3355,Z5000⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5348 u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1175 71),(R Z5992 u28 28),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2411,(R Z7356 u28 28),Z2411,Z2411⟩,(R Z4197 u93 93)⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z5560 u93 93),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z6328,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R Z2689 u20 20),(R (R Z7650 u28 28) u116 116),(R Z2689 u20 20),(R Z2689 u20 20)⟩,(R Z4707 u127 127)⟩,⟨⟨(R Z703 u94 94),(R Z5662 u127 127),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1762,(R Z6568 u28 28),Z1762,Z1762⟩,(R u57 Z3020 57),(R Z4860 u76 76)⟩,⟨⟨Z915,(R (R Z5785 u117 117) u127 127),Z915,Z915⟩,⟨(R u104 Z2058 104),Z6888,(R u104 Z2058 104),(R u104 Z2058 104)⟩,Z3441,Z5040⟩⟩,⟨⟨⟨(R u84 Z179 84),Z5379,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z1220 84),Z6052,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u57 Z2509 57),(R Z7447 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R Z4371 u93 93)⟩,⟨⟨Z456,(R Z5579 u93 93),Z456,Z456⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z6410 u28 28),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2825,(R Z7696 u28 28),Z2825,Z2825⟩,(R Z4774 u76 76)⟩,⟨⟨Z777,Z5695,Z777,Z777⟩,⟨(R u108 (R u104 Z1855 104) 108),(R Z6624 u116 116),(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,(R u126 Z3204 126),(R (R Z4888 u76 76) u127 127)⟩,⟨⟨(R u84 Z1007 84),(R Z5833 u117 117),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u104 Z2079 104),(R Z6949 u28 28),(R u104 Z2079 104),(R u104 Z2079 104)⟩,Z3517,(R Z5222 u93 93)⟩⟩,⟨⟨⟨Z290,Z5405,Z290,Z290⟩,⟨(R u121 (R u91 Z1276 91) 121),Z6126,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2596,(R (R Z7524 u28 28) u99 99),Z2596,Z2596⟩,Z4459⟩,⟨⟨Z599,Z5611,Z599,Z599⟩,⟨(R u1 Z1672 1),Z6460,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2877 u117 117) u127 127),(R (R (R Z7752 u28 28) u99 99) u116 116),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R (R Z4814 u76 76) u93 93)⟩,⟨⟨(R u1 Z825 1),(R Z5731 u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1919 u69 69),(R Z6712 u116 116),(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R u126 Z3306 126),Z4935⟩,⟨⟨(R Z1049 u23 23),(R Z5853 u117 117),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R u108 (R u107 Z2271 107) 108),Z7010,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,Z3641,Z5266⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5309 u117 117) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1124 u94 94),Z5956,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u126 Z2380 126),(R Z7131 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3850⟩,⟨⟨(R u7 Z335 7),(R Z5526 u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R u91 Z1389 91) u123 123),(R Z6284 u111 111),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨(R (R (R Z2664 u99 99) u116 116) u123 123),(R Z7596 u28 28),(R (R (R Z2664 u99 99) u116 116) u123 123),(R (R (R Z2664 u99 99) u116 116) u123 123)⟩,(R Z4659 u117 117)⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z5642 u127 127),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1749,(R Z6528 u116 116),Z1749,Z1749⟩,⟨(R u121 Z2950 121),(R Z7841 u111 111),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4839 u76 76)⟩,⟨⟨(R u84 Z894 84),Z5772,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1975,(R (R Z6846 u28 28) u116 116),Z1975,Z1975⟩,Z3373,Z5013⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5355,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1198,(R Z6002 u99 99),Z1198,Z1198⟩,⟨(R Z2427 u43 43),(R Z7385 u111 111),(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z4245⟩,⟨⟨(R u1 Z392 1),(R Z5564 u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1557,Z6348,Z1557,Z1557⟩,⟨Z2738,Z7661,Z2738,Z2738⟩,(R Z4735 u76 76)⟩,⟨⟨(R u7 Z714 7),Z5670,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1768,(R Z6576 u99 99),Z1768,Z1768⟩,(R (R (R (R Z3092 u44 44) u58 58) u64 64) u188 188),(R Z4865 u76 76)⟩,⟨⟨(R (R (R Z942 u20 20) u23 23) u27 27),Z5817,(R (R (R Z942 u20 20) u23 23) u27 27),(R (R (R Z942 u20 20) u23 23) u27 27)⟩,⟨(R u104 Z2064 104),Z6892,(R u104 Z2064 104),(R u104 Z2064 104)⟩,Z3469,(R Z5047 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5391,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1225 84),Z6060,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u121 Z2535 121),(R Z7461 u99 99),(R u121 Z2535 121),(R u121 Z2535 121)⟩,(R (R Z4405 u93 93) u117 117)⟩,⟨⟨Z465,(R (R (R Z5583 u93 93) u117 117) u127 127),Z465,Z465⟩,⟨Z1640,(R Z6422 u99 99),Z1640,Z1640⟩,⟨Z2833,(R Z7712 u99 99),Z2833,Z2833⟩,(R Z4787 u76 76)⟩,⟨⟨Z782,Z5699,Z782,Z782⟩,⟨Z1871,(R (R Z6644 u99 99) u111 111),Z1871,Z1871⟩,Z3229,(R (R Z4893 u76 76) u127 127)⟩,⟨⟨(R u84 Z1017 84),(R Z5837 u127 127),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u57 Z2089 57),Z6965,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3524,(R (R Z5231 u93 93) u117 117)⟩⟩,⟨⟨⟨(R Z294 u69 69),Z5410,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z6138,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2611,Z7533,Z2611,Z2611⟩,Z4531⟩,⟨⟨Z620,(R Z5616 u127 127),Z620,Z620⟩,⟨(R (R Z1706 u99 99) u105 105),Z6470,(R (R Z1706 u99 99) u105 105),(R (R Z1706 u99 99) u105 105)⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z7758 u28 28),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,(R (R Z4819 u76 76) u93 93)⟩,⟨⟨(R u65 Z840 65),Z5740,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1923 u69 69) u117 117),Z6773,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,Z3319,Z4947⟩,⟨⟨(R (R (R Z1075 u69 69) u93 93) u117 117),(R Z5857 u117 117),(R (R (R Z1075 u69 69) u93 93) u117 117),(R (R (R Z1075 u69 69) u93 93) u117 117)⟩,⟨(R u108 Z2279 108),(R Z7025 u116 116),(R u108 Z2279 108),(R u108 Z2279 108)⟩,Z3649,Z5286⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24759 ok24759)
