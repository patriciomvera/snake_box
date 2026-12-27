import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s38851 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506539) (lf 891809488611885104) (lf 57349)) (node (lf 3288653833) (lf 1026915279752052780) (lf 3288653833) (lf 3288653833)) (node (lf 113263053914246) (lf 134702523580428) (lf 113263053914246) (lf 113263053914246)) (node (lf 109412288176133265261609034) (lf 7969660049559096819724) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 11611021453) (lf 100064618512438) (lf 11611021453) (lf 11611021453)) (node (lf 3154468903) (lf 8634103147273783115830) (lf 3154468903) (lf 3154468903)) (node (lf 6375989319) (lf 134702523777060) (lf 6375989319) (lf 6375989319)) (node (lf 7986798647) (lf 7010483405318030360596) (lf 7986798647) (lf 7986798647))) (node (node (lf 10256632915856606773254) (lf 1116998270033264704) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 135802102669463) (lf 1008911876090413120) (lf 135802102669463) (lf 135802102669463)) (node (lf 136354476007624) (lf 1103503968992739416) (lf 136354476007624) (lf 136354476007624)) (node (lf 3162391) (lf 6493992588950267789338) (lf 3162391) (lf 3162391))) (node (node (lf 10671579287) (lf 123152148201483) (lf 10671579287) (lf 10671579287)) (node (lf 12819292319) (lf 1117018059967332436) (lf 12819292319) (lf 12819292319)) (node (lf 123709958095008) (lf 855775192826560520) (lf 123709958095008) (lf 123709958095008)) (node (lf 3178821) (lf 6494019616045590200356) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1204359) (lf 3473785) (lf 1044943977549987910) (lf 1204359)) (node (lf 90068884478223274941366282) (lf 9150638997438796218412) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48933166948361) (lf 1103489670777962516) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315693613) (lf 8559982881516640485388) (lf 7315693613) (lf 7315693613))) (node (node (lf 1695889) (lf 100062403674123) (lf 1695889) (lf 1695889)) (node (lf 1450033) (lf 8043681238323460374586) (lf 1450033) (lf 1450033)) (node (lf 1513262256791027728) (lf 1103490771497566246) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 1007723) (lf 7010510426915794632724) (lf 1007723) (lf 1007723))) (node (node (lf 12416458901) (lf 109960491745352) (lf 12416458901) (lf 12416458901)) (node (lf 1531963) (lf 9150611986836148224064) (lf 1531963) (lf 1531963)) (node (lf 121510733373595) (lf 882786895388639240) (lf 121510733373595) (lf 121510733373595)) (node (lf 3178785) (lf 7305793443383040573466) (lf 3178785) (lf 3178785))) (node (node (lf 123708011454623) (lf 1117018059967332363) (lf 123708011454623) (lf 123708011454623)) (node (lf 869299194305118384) (lf 128649974825046) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 59930162274341) (lf 96762392346632) (lf 59930162274341) (lf 59930162274341)) (node (lf 3178833) (lf 999900283352629284) (lf 3178833) (lf 3178833)))) (node (node (node (lf 2483200005) (lf 123154362793995) (lf 8560181067388035842110) (lf 2483200005)) (node (lf 26941055131685) (lf 864791190858891318) (lf 26941055131685) (lf 26941055131685)) (node (lf 127557845983428) (lf 1103490770423824406) (lf 127557845983428) (lf 127557845983428)) (node (lf 1949872) (lf 7010510422517748121612) (lf 1949872) (lf 1949872))) (node (node (lf 2214731785) (lf 981886979388424203) (lf 2214731785) (lf 2214731785)) (node (lf 483379) (lf 1053944574500323386) (lf 483379) (lf 483379)) (node (lf 12544200349672429731908) (lf 1103490772168654896) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 16510730430) (lf 8560181044298291658772) (lf 16510730430) (lf 16510730430))) (node (node (lf 120409073868947) (lf 128651921014868) (lf 120409073868947) (lf 120409073868947)) (node (lf 855787295844221082) (lf 1117002666804428872) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15101305051) (lf 720660604922314760) (lf 15101305051) (lf 15101305051)) (node (lf 3440941) (lf 8191102054232423186464) (lf 3440941) (lf 3440941))) (node (node (lf 11476983971) (lf 8412535047308448284716) (lf 11476983971) (lf 11476983971)) (node (lf 13624729795) (lf 9150639026026098540640) (lf 13624729795) (lf 13624729795)) (node (lf 61029942616103) (lf 1044939574134423560) (lf 61029942616103) (lf 61029942616103)) (node (lf 3490135) (lf 7305703377987562766374) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1630343) (lf 1008900883591462956) (lf 1044953867785797712) (lf 1630343)) (node (lf 95119232770189) (lf 1053942375477051446) (lf 95119232770189) (lf 95119232770189)) (node (lf 14832722061) (lf 747685507328426016) (lf 14832722061) (lf 14832722061)) (node (lf 2007251) (lf 6051207677487115059220) (lf 2007251) (lf 2007251))) (node (node (lf 12013707411) (lf 1116994971498381370) (lf 12013707411) (lf 12013707411)) (node (lf 1499191) (lf 9150639005135377612858) (lf 1499191) (lf 1499191)) (node (lf 1777753) (lf 1103503967247908926) (lf 1777753) (lf 1777753)) (node (lf 3178761) (lf 8560036930209727168534) (lf 3178761) (lf 3178761))) (node (node (lf 1279072873855746060) (lf 136347495612427) (lf 1279072873855746060) (lf 1279072873855746060)) (node (lf 11732412989545260630046) (lf 123151745466452) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1008928926708908190) (lf 1044923081459761160) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3440955) (lf 7969885240535582031904) (lf 3440955) (lf 3440955))) (node (node (lf 125355869642914) (lf 900814489111822380) (lf 125355869642914) (lf 125355869642914)) (node (lf 15369576645) (lf 134702925594632) (lf 15369576645) (lf 15369576645)) (node (lf 66527500738633) (lf 1071975465952673800) (lf 66527500738633) (lf 66527500738633)) (node (lf 3539297) (lf 7969885243834116915238) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 155659) (lf 3482023) (lf 8781695110963702595632) (lf 155659)) (node (lf 7046832165) (lf 8265123224305089069100) (lf 7046832165) (lf 7046832165)) (node (lf 57729259987013) (lf 1103500665357533196) (lf 57729259987013) (lf 57729259987013)) (node (lf 109412288176132714901618730) (lf 5682272791614206427148) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 385041) (lf 100061329932299) (lf 385041) (lf 385041)) (node (lf 7449468967) (lf 9150639002936354357302) (lf 7449468967) (lf 7449468967)) (node (lf 14966972619) (lf 1103492970386636836) (lf 14966972619) (lf 14966972619)) (node (lf 2023607) (lf 8191075026037589147668) (lf 2023607) (lf 2023607))) (node (node (lf 84023517546408279781031942) (lf 109960491597896) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 135802505322647) (lf 1116998268757917760) (lf 135802505322647) (lf 135802505322647)) (node (lf 51133398212635) (lf 720652908340805640) (lf 51133398212635) (lf 51133398212635)) (node (lf 3293463) (lf 6272640667264605274138) (lf 3293463) (lf 3293463))) (node (node (lf 14966579351) (lf 1053965467436007520) (lf 14966579351) (lf 14966579351)) (node (lf 175926223028272) (lf 1008926169741606998) (lf 175926223028272) (lf 175926223028272)) (node (lf 6913040483) (lf 91264834125832) (lf 6913040483) (lf 6913040483)) (node (lf 3162439) (lf 7010555471708161441828) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1335435) (lf 3219847) (lf 127555697705040) (lf 1335435)) (node (lf 129204361732267) (lf 837769592020877366) (lf 129204361732267) (lf 129204361732267)) (node (lf 57729796874249) (lf 1103500665894404116) (lf 57729796874249) (lf 57729796874249)) (node (lf 1648378493627121710) (lf 828750301761896460) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 1302663) (lf 1116992771199516683) (lf 1302663) (lf 1302663)) (node (lf 3288702993) (lf 8633977048683239768122) (lf 3288702993) (lf 3288702993)) (node (lf 6107619411) (lf 1103500667102363686) (lf 6107619411) (lf 6107619411)) (node (lf 1007709) (lf 747678907372978196) (lf 1007709) (lf 1007709))) (node (node (lf 101165808402580) (lf 9060401236) (lf 101165808402580) (lf 101165808402580)) (node (lf 11585104751532957843482) (lf 109956934828104) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 999920078253867210) (lf 972858889278226440) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3260711) (lf 6272631663363885400096) (lf 3260711) (lf 3260711))) (node (node (lf 123708011454609) (lf 128652189450342) (lf 123708011454609) (lf 123708011454609)) (node (lf 869298094524989600) (lf 8634085152666482901082) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 13134568224772871192612) (lf 104465953177608) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3293521) (lf 7305793448880598712356) (lf 3293521) (lf 3293521)))) (node (node (node (lf 11074117765) (lf 819749699509993516) (lf 8560181070686570725444) (lf 11074117765)) (node (lf 59926672416805) (lf 900819986804178998) (lf 59926672416805) (lf 59926672416805)) (node (lf 12175328519692063694858) (lf 1103509462121775126) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 974947) (lf 8560054939110678544396) (lf 974947) (lf 974947))) (node (node (lf 5436088337) (lf 1008908580441292858) (lf 5436088337) (lf 5436088337)) (node (lf 3691405347) (lf 981886980193992762) (lf 3691405347) (lf 3691405347)) (node (lf 12544200349672429617172) (lf 1103509463866605616) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 3187075) (lf 1044916484390387732) (lf 3187075) (lf 3187075))) (node (node (lf 981886983751221386) (lf 136347495596043) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12953559227) (lf 8634058121173113978952) (lf 12953559227) (lf 12953559227)) (node (lf 53332690034775) (lf 792718200033984520) (lf 53332690034775) (lf 53332690034775)) (node (lf 3375413) (lf 855785095008075808) (lf 3375413) (lf 3375413))) (node (node (lf 15235113123) (lf 7379535393577343860780) (lf 15235113123) (lf 15235113123)) (node (lf 15235375299) (lf 134704670924888) (lf 15235375299) (lf 15235375299)) (node (lf 108203214782563847118798918) (lf 999906875724562440) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3440987) (lf 882806693175001126) (lf 3440987) (lf 3440987)))) (node (node (node (lf 106507) (lf 94567060521004) (lf 106507) (lf 106507)) (node (lf 103915728511117) (lf 100062403936310) (lf 103915728511117) (lf 103915728511117)) (node (lf 13557596300) (lf 1103486373048336416) (lf 13557596300) (lf 13557596300)) (node (lf 2023603) (lf 6051225691885624573972) (lf 2023603) (lf 2023603))) (node (node (lf 14161207443) (lf 105562445086784) (lf 14161207443) (lf 14161207443)) (node (lf 65425170161703) (lf 8265042170506912530496) (lf 65425170161703) (lf 65425170161703)) (node (lf 53332287348809) (lf 1103500669115629636) (lf 53332287348809) (lf 53332287348809)) (node (lf 3326217) (lf 6051252716781923729434) (lf 3326217) (lf 3326217))) (node (node (lf 4228128799) (lf 1008926172627337306) (lf 4228128799) (lf 4228128799)) (node (lf 12953575611) (lf 136347495612500) (lf 12953575611) (lf 12953575611)) (node (lf 53332689952801) (lf 101166075904008) (lf 53332689952801) (lf 53332689952801)) (node (lf 3211583) (lf 1044923081460154400) (lf 3211583) (lf 3211583))) (node (node (lf 125355869642884) (lf 8412616112101741101100) (lf 125355869642884) (lf 125355869642884)) (node (lf 1026930679425286276) (lf 16442327048) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16712016101) (lf 5682263784414951669772) (lf 16712016101) (lf 16712016101)) (node (lf 3457381) (lf 8560262118987189125158) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 548883) (lf 3473779) (lf 891820490707484740) (lf 548883)) (node (lf 1333122667527847972) (lf 8412724198492798189612) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 44535120453641) (lf 1103464382010146836) (lf 44535120453641) (lf 44535120453641)) (node (lf 129207851638955) (lf 6125012663782550487052) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 385031) (lf 981884783653765174) (lf 385031) (lf 385031)) (node (lf 12819243183) (lf 8043645209526441345082) (lf 12819243183) (lf 12819243183)) (node (lf 16040845519) (lf 1103509463061299236) (lf 16040845519) (lf 16040845519)) (node (lf 206716307161176) (lf 828752501322055700) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 100615985488019) (lf 981894675969933323) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076626847213796245654) (lf 8634058116775067467840) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 104576584825608357357961242) (lf 675621309442588680) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3277083) (lf 8191102050933888303130) (lf 3277083) (lf 3277083))) (node (node (lf 4362346527) (lf 125353386098788) (lf 4362346527) (lf 4362346527)) (node (lf 106115691421873) (lf 1117012562409111638) (lf 106115691421873) (lf 106115691421873)) (node (lf 15772459235) (lf 1071947978161569800) (lf 15772459235) (lf 15772459235)) (node (lf 3293511) (lf 7969786163542802956324) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1597603) (lf 3441021) (lf 1071975470918910040) (lf 1597603)) (node (lf 102816082649251) (lf 8633913996089433210934) (lf 102816082649251) (lf 102816082649251)) (node (lf 119310502125765) (lf 1103469879702585366) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040943823) (lf 7969714092754625363980) (lf 16040943823) (lf 16040943823))) (node (node (lf 1695903) (lf 900822189115768890) (lf 1695903) (lf 1695903)) (node (lf 12953460911) (lf 1008908577555513402) (lf 12953460911) (lf 12953460911)) (node (lf 14698569875) (lf 1103509463195516966) (lf 14698569875) (lf 14698569875)) (node (lf 2007229) (lf 792714903646765076) (lf 2007229) (lf 2007229))) (node (node (lf 118759605141652) (lf 119852807913483) (lf 118759605141652) (lf 118759605141652)) (node (lf 105016045559963) (lf 109958008569928) (lf 105016045559963) (lf 105016045559963)) (node (lf 999919527894007962) (lf 738672804676943880) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3162411) (lf 8560027928508030550048) (lf 3162411) (lf 3162411))) (node (node (lf 2885984291) (lf 136348770959462) (lf 2885984291) (lf 2885984291)) (node (lf 5570601027) (lf 9150612001129799385178) (lf 5570601027) (lf 5570601027)) (node (lf 125909316706469) (lf 12348686344) (lf 125909316706469) (lf 125909316706469)) (node (lf 3391829) (lf 972867685371740196) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13221798021) (lf 900814492534374444) (lf 8191327254005001420868) (lf 13221798021)) (node (lf 11068532859376786292772) (lf 900819987877920822) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 15772278987) (lf 134702523695130) (lf 15772278987) (lf 15772278987)) (node (lf 1007699) (lf 891813890684928012) (lf 1007699) (lf 1007699))) (node (node (lf 11879587985) (lf 102263641915450) (lf 11879587985) (lf 11879587985)) (node (lf 12550824099) (lf 1008908577958264890) (lf 12550824099) (lf 12550824099)) (node (lf 48934106488855) (lf 134703731900490) (lf 48934106488855) (lf 48934106488855)) (node (lf 3285391) (lf 6051225692985136201750) (lf 3285391) (lf 3285391))) (node (node (lf 6241394715) (lf 123154631229526) (lf 6241394715) (lf 6241394715)) (node (lf 1564735) (lf 8634085142770878251080) (lf 1564735) (lf 1564735)) (node (lf 12913148743045081579550) (lf 747685501624123400) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3506485) (lf 972878685319921696) (lf 3506485) (lf 3506485))) (node (node (lf 6778298403) (lf 837764095536480300) (lf 6778298403) (lf 6778298403)) (node (lf 55531042054213) (lf 82471626653704) (lf 55531042054213) (lf 55531042054213)) (node (lf 108203214782563297027211302) (lf 972886377069330440) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3162463) (lf 972878685722574886) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1155211) (lf 1116987274916986924) (lf 1155211) (lf 1155211)) (node (lf 846773498580123788) (lf 8412697182392592056374) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1695823) (lf 1103500666699710496) (lf 1695823) (lf 1695823)) (node (lf 1108019663920054450) (lf 7010456383720266088468) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1220629) (lf 1008911876090232843) (lf 1220629) (lf 1220629)) (node (lf 105015777091763) (lf 9150485886046581620800) (lf 105015777091763) (lf 105015777091763)) (node (lf 66526963769429) (lf 1103500669249847366) (lf 66526963769429) (lf 66526963769429)) (node (lf 3293453) (lf 7010483408616565243930) (lf 3293453) (lf 3293453))) (node (node (lf 6375596059) (lf 1053962166686400523) (lf 6375596059) (lf 6375596059)) (node (lf 12953575599) (lf 1053962166686400596) (lf 12953575599) (lf 12953575599)) (node (lf 12986944728738600517664) (lf 90165322481672) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3326271) (lf 828753601907441700) (lf 3326271) (lf 3326271))) (node (node (lf 819750800901554310) (lf 94563772039212) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 56630687883331) (lf 134706147213320) (lf 56630687883331) (lf 56630687883331)) (node (lf 136355080077512) (lf 6272559594774731063308) (lf 136355080077512) (lf 136355080077512)) (node (lf 3408231) (lf 7969903260431649685546) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 1204357) (lf 3375481) (lf 909835988728627270) (lf 1204357)) (node (lf 58827831877675) (lf 1026915279886385196) (lf 58827831877675) (lf 58827831877675)) (node (lf 48933703852101) (lf 1103473178103300116) (lf 48933703852101) (lf 48933703852101)) (node (lf 129207784521898) (lf 7010456379322219577356) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 1187979) (lf 1026920779659116598) (lf 1187979) (lf 1187979)) (node (lf 16040452267) (lf 8633941019886220738618) (lf 16040452267) (lf 16040452267)) (node (lf 12396644407632502259728) (lf 134702523793446) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1121531563521933528) (lf 8191093040436098662420) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 14563860629) (lf 1026930675263766600) (lf 14563860629) (lf 14563860629)) (node (lf 136902151184567) (lf 8634085138372831739968) (lf 136902151184567) (lf 136902151184567)) (node (lf 122610379350227) (lf 747678904554258440) (lf 122610379350227) (lf 122610379350227)) (node (lf 3440925) (lf 855785094605422618) (lf 3440925) (lf 3440925))) (node (node (lf 53330676293649) (lf 1053967664244621323) (lf 53330676293649) (lf 53330676293649)) (node (lf 106115557171377) (lf 1117015860944044118) (lf 106115557171377) (lf 106115557171377)) (node (lf 15772442787) (lf 101166881308680) (lf 15772442787) (lf 15772442787)) (node (lf 3162443) (lf 891813892295540772) (lf 3162443) (lf 3162443)))) (node (node (node (lf 2483101701) (lf 3383707) (lf 7305793463174249873470) (lf 2483101701)) (node (lf 8633859947400709554314) (lf 864791189785149494) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1044953874296258756) (lf 1103478675795738646) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16040943823) (lf 7305649320498383061004) (lf 16040943823) (lf 16040943823))) (node (node (lf 1140957193) (lf 102260219002891) (lf 1140957193) (lf 1140957193)) (node (lf 12953460881) (lf 1116994970223018042) (lf 12953460881) (lf 12953460881)) (node (lf 51132995625029) (lf 1103500667370799146) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577847487) (lf 882786896194338836) (lf 16577847487) (lf 16577847487))) (node (node (lf 6107389979) (lf 125351037141003) (lf 6107389979) (lf 6107389979)) (node (lf 105015911276715) (lf 1008916274136924232) (lf 105015911276715) (lf 105015911276715)) (node (lf 761947) (lf 891795194289242120) (lf 761947) (lf 761947)) (node (lf 3309867) (lf 7010510433512864399392) (lf 3309867) (lf 3309867))) (node (node (lf 11208532131) (lf 7084369473998944649260) (lf 11208532131) (lf 11208532131)) (node (lf 13356277955) (lf 8634103170363527299168) (lf 13356277955) (lf 13356277955)) (node (lf 1099004218327990436) (lf 882809985133166600) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3539285) (lf 8781695104366632828964) (lf 3539285) (lf 3539285)))) (node (node (node (lf 319495) (lf 94567060389932) (lf 1044943972181082182) (lf 319495)) (node (lf 97318390292645) (lf 981884780365381686) (lf 97318390292645) (lf 97318390292645)) (node (lf 129207314800843) (lf 134700509823002) (lf 129207314800843) (lf 129207314800843)) (node (lf 679987) (lf 7969903243938975268876) (lf 679987) (lf 679987))) (node (node (lf 5570207763) (lf 1053944574500093963) (lf 5570207763) (lf 5570207763)) (node (lf 20669939748) (lf 8634103149472806371386) (lf 20669939748) (lf 20669939748)) (node (lf 65426780905495) (lf 134705745166440) (lf 65426780905495) (lf 65426780905495)) (node (lf 3449251) (lf 6493992586751244533782) (lf 3449251) (lf 3449251))) (node (node (lf 6241394709) (lf 6845808651) (lf 6241394709) (lf 6241394709)) (node (lf 34638576148511) (lf 9150611991234194735176) (lf 34638576148511) (lf 34638576148511)) (node (lf 15101321423) (lf 891800691847462920) (lf 15101321423) (lf 15101321423)) (node (lf 3424567) (lf 882793493264105504) (lf 3424567) (lf 3424567))) (node (node (lf 6778363941) (lf 8412580083304722071596) (lf 6778363941) (lf 6778363941)) (node (lf 11953940559313576148996) (lf 134701314785288) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7047274597) (lf 122052099571720) (lf 7047274597) (lf 7047274597)) (node (lf 3408225) (lf 8560145025396877279270) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1155085) (lf 864791193073483830) (lf 1155085) (lf 1155085)) (node (lf 3288719403) (lf 1008906378935009334) (lf 3288719403) (lf 3288719403)) (node (lf 7449747535) (lf 1103473179177041956) (lf 7449747535) (lf 7449747535)) (node (lf 8121147495) (lf 6051252713483388846100) (lf 8121147495) (lf 8121147495))) (node (node (lf 10000416900) (lf 105559961894923) (lf 10000416900) (lf 10000416900)) (node (lf 105015777091735) (lf 1026926274868314176) (lf 105015777091735) (lf 105015777091735)) (node (lf 136904298930377) (lf 134703731048522) (lf 136904298930377) (lf 136904298930377)) (node (lf 3244303) (lf 7969714100451206758426) (lf 3244303) (lf 3244303))) (node (node (lf 10805829787) (lf 1117012563684425818) (lf 10805829787) (lf 10805829787)) (node (lf 12819325111) (lf 1053965465221333076) (lf 12819325111) (lf 12819325111)) (node (lf 123710025179297) (lf 1071946878649925640) (lf 123710025179297) (lf 123710025179297)) (node (lf 3440961) (lf 7969741127546529169444) (lf 3440961) (lf 3440961))) (node (node (lf 819750800901554310) (lf 94564845781036) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 98531217821735768226848774) (lf 1103469879031496716) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 59930565173291) (lf 7231790286609372577804) (lf 59930565173291) (lf 59930565173291)) (node (lf 3359083) (lf 1044936280431722544) (lf 3359083) (lf 3359083)))))) (node (node (node (node (node (lf 90117) (lf 3285391) (lf 7969885249331675054128) (lf 90117)) (node (lf 7046832167) (lf 94564845797420) (lf 7046832167) (lf 7046832167)) (node (lf 1646665) (lf 1103489670241091596) (lf 1646665) (lf 1646665)) (node (lf 109412288176133265261609002) (lf 8191020978444014092300) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 11610988677) (lf 100061195714571) (lf 11610988677) (lf 11610988677)) (node (lf 4228243499) (lf 9150611981338590085174) (lf 4228243499) (lf 4228243499)) (node (lf 7449731143) (lf 1103486373316771876) (lf 7449731143) (lf 7449731143)) (node (lf 7986667575) (lf 7305631310497920057364) (lf 7986667575) (lf 7986667575))) (node (node (lf 10256777031044682629126) (lf 109956800512007) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 105015642841239) (lf 1026926274868330560) (lf 105015642841239) (lf 105015642841239)) (node (lf 1794139) (lf 666609712007053320) (lf 1794139) (lf 1794139)) (node (lf 3211543) (lf 828752501724708890) (lf 3211543) (lf 3211543))) (node (node (lf 12819095707) (lf 123154631278688) (lf 12819095707) (lf 12819095707)) (node (lf 7084410014100092207262) (lf 128649974825044) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 123709958062240) (lf 882796790993436680) (lf 123709958062240) (lf 123709958062240)) (node (lf 3195205) (lf 828755800930730020) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1335431) (lf 3506553) (lf 1071965575314260038) (lf 1335431)) (node (lf 90068884532267569981440010) (lf 7084387493895012302902) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 57729259970569) (lf 1103490770289606676) (lf 57729259970569) (lf 57729259970569)) (node (lf 1957999) (lf 6051252709085342334988) (lf 1957999) (lf 1957999))) (node (node (lf 1302667) (lf 1053942377423388726) (lf 1302667) (lf 1302667)) (node (lf 3288719405) (lf 8265042167208377647162) (lf 3288719405) (lf 3288719405)) (node (lf 1728595) (lf 891803993939427366) (lf 1728595) (lf 1728595)) (node (lf 1007707) (lf 7231871355800711905300) (lf 1007707) (lf 1007707))) (node (node (lf 14563942549) (lf 1053952273028038728) (lf 14563942549) (lf 14563942549)) (node (lf 34638576050203) (lf 1053947873035337792) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610245066955) (lf 891794094777597960) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244321) (lf 1044919782925271066) (lf 3244321) (lf 3244321))) (node (node (lf 12953329809) (lf 1117018061242564708) (lf 12953329809) (lf 12953329809)) (node (lf 869299194305118368) (lf 136347495743574) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 13134568226422340206660) (lf 972874282441244680) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3211601) (lf 1044936279626416164) (lf 3211601) (lf 3211601)))) (node (node (node (lf 4630683653) (lf 9060532235) (lf 1044939574134571070) (lf 4630683653)) (node (lf 26941055131661) (lf 8633941017687197483062) (lf 26941055131661) (lf 26941055131661)) (node (lf 1663051) (lf 134700241387542) (lf 1663051) (lf 1663051)) (node (lf 15973810352) (lf 7305658327697637818380) (lf 15973810352) (lf 15973810352))) (node (node (lf 3288473609) (lf 1008908577555300359) (lf 3288473609) (lf 3288473609)) (node (lf 417827) (lf 1116994970223034426) (lf 417827) (lf 417827)) (node (lf 12544200349672429731860) (lf 134701986218032) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 16510599358) (lf 8781541973183208931348) (lf 16510599358) (lf 16510599358))) (node (node (lf 837756402512576650) (lf 128649974677515) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 855787295844155546) (lf 8265123239698251857992) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1810651) (lf 738675003700232200) (lf 1810651) (lf 1810651)) (node (lf 3457325) (lf 8560036935707285307424) (lf 3457325) (lf 3457325))) (node (node (lf 12013854883) (lf 819749697026965548) (lf 12013854883) (lf 12013854883)) (node (lf 14161600707) (lf 1117018059967348836) (lf 14161600707) (lf 14161600707)) (node (lf 57731273252903) (lf 891820483057057800) (lf 57731273252903) (lf 57731273252903)) (node (lf 3277145) (lf 7969786164642314584102) (lf 3277145) (lf 3277145)))) (node (node (node (lf 4899086345) (lf 1008900880973791243) (lf 1044957166320730192) (lf 4899086345)) (node (lf 103915460059277) (lf 1116992771199762486) (lf 103915460059277) (lf 103915460059277)) (node (lf 14832672909) (lf 1103475377931894816) (lf 14832672909) (lf 14832672909)) (node (lf 2007219) (lf 7305586274501646270484) (lf 2007219) (lf 2007219))) (node (node (lf 14161191059) (lf 900825487650652224) (lf 14161191059) (lf 14161191059)) (node (lf 34638307680295) (lf 900825484228100160) (lf 34638307680295) (lf 34638307680295)) (node (lf 53332287348821) (lf 1103509464806129726) (lf 53332287348821) (lf 53332287348821)) (node (lf 3211529) (lf 828755799991205910) (lf 3211529) (lf 3211529))) (node (node (lf 1302559) (lf 136348770959446) (lf 1302559) (lf 1302559)) (node (lf 106115691405495) (lf 125351037157460) (lf 106115691405495) (lf 106115691405495)) (node (lf 1843297) (lf 747687700647411720) (lf 1843297) (lf 1843297)) (node (lf 3473723) (lf 8560181050895361425440) (lf 3473723) (lf 3473723))) (node (node (lf 1026915284114751620) (lf 900814489246040108) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13490495621) (lf 134703328296968) (lf 13490495621) (lf 13490495621)) (node (lf 8121032805) (lf 1044957166320730120) (lf 8121032805) (lf 8121032805)) (node (lf 3375461) (lf 8560181054193896308774) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 286731) (lf 3359091) (lf 891817192172601406) (lf 286731)) (node (lf 7046733833) (lf 8412697176895033917484) (lf 7046733833) (lf 7046733833)) (node (lf 40136939708425) (lf 1103503963892465676) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407411962059) (lf 6124994649384040972300) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 253963) (lf 100064886964278) (lf 253963) (lf 253963)) (node (lf 7449600047) (lf 7379562422871689527354) (lf 7449600047) (lf 7449600047)) (node (lf 16040714443) (lf 134701180911652) (lf 16040714443) (lf 16040714443)) (node (lf 2039929) (lf 8560009907512451268628) (lf 2039929) (lf 2039929))) (node (node (lf 10671546515) (lf 109960223178824) (lf 10671546515) (lf 10671546515)) (node (lf 7010591510958326464662) (lf 8265123235300205346880) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52232909840411) (lf 747674506507681800) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326231) (lf 828753601236353050) (lf 3326231) (lf 3326231))) (node (node (lf 14966841503) (lf 1117015861950873696) (lf 14966841503) (lf 14966841503)) (node (lf 175926223028256) (lf 1026940568519524438) (lf 175926223028256) (lf 175926223028256)) (node (lf 7181475939) (lf 972868784883023880) (lf 7181475939) (lf 7181475939)) (node (lf 3211591) (lf 7305703376888051138596) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1597579) (lf 3375485) (lf 130854232637520) (lf 1597579)) (node (lf 102815948431523) (lf 8264979114614571089974) (lf 102815948431523) (lf 102815948431523)) (node (lf 57730333745161) (lf 1103509461987557396) (lf 57730333745161) (lf 57730333745161)) (node (lf 1648378493358686254) (lf 7010483400919983849484) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 1433735) (lf 1116992772475125814) (lf 1433735) (lf 1433735)) (node (lf 4362477585) (lf 9150485882748046737466) (lf 4362477585) (lf 4362477585)) (node (lf 5839151171) (lf 972868787232243750) (lf 5839151171) (lf 5839151171)) (node (lf 893021) (lf 7969741118750436147220) (lf 893021) (lf 893021))) (node (node (lf 118757994446996) (lf 5772050443) (lf 118757994446996) (lf 118757994446996)) (node (lf 11585104749883086422042) (lf 981894675970031688) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 999920078253867162) (lf 999880487445102600) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3408169) (lf 6493992592248802672672) (lf 3408169) (lf 3408169))) (node (node (lf 1008911880453079184) (lf 136347495743495) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1597507) (lf 9150593986731289870426) (lf 1597507) (lf 1597507)) (node (lf 13134568226422339960868) (lf 107764488110088) (lf 13134568226422339960868) (lf 13134568226422339960868)) (node (lf 3342673) (lf 891802891542118436) (lf 3342673) (lf 3342673)))) (node (node (node (lf 13221601413) (lf 837764097751072812) (lf 972885277557784644) (lf 13221601413)) (node (lf 59926672416781) (lf 8043681236124437119030) (lf 59926672416781) (lf 59926672416781)) (node (lf 99740291233317385788735498) (lf 1103512760656707606) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 974931) (lf 7010555458514021908492) (lf 974931) (lf 974931))) (node (node (lf 5436219409) (lf 1026922978682372154) (lf 5436219409) (lf 5436219409)) (node (lf 12550856883) (lf 8634058113476532584506) (lf 12550856883) (lf 12550856883)) (node (lf 48934106587159) (lf 134702926594110) (lf 48934106587159) (lf 48934106587159)) (node (lf 3195139) (lf 1071938082557263892) (lf 3195139) (lf 3195139))) (node (node (lf 8043618172539877081226) (lf 136348770959444) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12685107373) (lf 9150566955237920948296) (lf 12685107373) (lf 12685107373)) (node (lf 53332690001999) (lf 101165404733448) (lf 53332690001999) (lf 53332690001999)) (node (lf 3391797) (lf 882806692772347936) (lf 3391797) (lf 3391797))) (node (node (lf 8338730055520019054755) (lf 837764094328520748) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8338874188302428700867) (lf 134699569741832) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108203214782563847118798886) (lf 1044942872669356040) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3473755) (lf 891813892429758502) (lf 3473755) (lf 3473755)))) (node (node (node (lf 221195) (lf 94564845453323) (lf 221195) (lf 221195)) (node (lf 103915460010125) (lf 1053942375477067830) (lf 103915460010125) (lf 103915460010125)) (node (lf 14765605004) (lf 1103489671583268896) (lf 14765605004) (lf 14765605004)) (node (lf 1859795) (lf 6125012668180596998164) (lf 1859795) (lf 1859795))) (node (node (lf 12013756563) (lf 105562176667712) (lf 12013756563) (lf 12013756563)) (node (lf 11437512784544503578662) (lf 8412616123096857378880) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526963769431) (lf 1103509465208782916) (lf 66526963769431) (lf 66526963769431)) (node (lf 3178765) (lf 6125039693076896153626) (lf 3178765) (lf 3178765))) (node (node (lf 6375612447) (lf 1026940568519524363) (lf 6375612447) (lf 6375612447)) (node (lf 106115691372719) (lf 1008926169741606996) (lf 106115691372719) (lf 106115691372719)) (node (lf 53332555800657) (lf 882795691481792520) (lf 53332555800657) (lf 53332555800657)) (node (lf 3244351) (lf 8560289137286418513952) (lf 3244351) (lf 3244351))) (node (node (lf 6912598055) (lf 900814490319781932) (lf 6912598055) (lf 6912598055)) (node (lf 1630279) (lf 134704670638088) (lf 1630279) (lf 1630279)) (node (lf 15638241481) (lf 5903624713299868942348) (lf 15638241481) (lf 15638241481)) (node (lf 3506533) (lf 8560289140584953397286) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506547) (lf 107764488208452) (lf 77978150488493595035746308)) (node (lf 1333122666856742920) (lf 1008900881376870444) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 57730333745223) (lf 1103466581033435156) (lf 57730333745223) (lf 57730333745223)) (node (lf 130857656139978) (lf 6272586616372495335436) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 647199) (lf 1008906381149601846) (lf 647199) (lf 647199)) (node (lf 16040468655) (lf 8265006138411358617658) (lf 16040468655) (lf 16040468655)) (node (lf 53331750412361) (lf 1103512761596231716) (lf 53331750412361) (lf 53331750412361)) (node (lf 206716307046488) (lf 7231862348601457147924) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 819742003734659206) (lf 981894679258415176) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9076653869361651826838) (lf 9150566950839874437184) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 104576584825608357357895706) (lf 693635708220506120) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3326235) (lf 6494019610548032061466) (lf 3326235) (lf 3326235))) (node (node (lf 53330676293663) (lf 125351171489803) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115691389105) (lf 1026943867054456918) (lf 106115691389105) (lf 106115691389105)) (node (lf 15369789635) (lf 792726996127137800) (lf 15369789635) (lf 15369789635)) (node (lf 3342663) (lf 8560081973902582349860) (lf 3342663) (lf 3342663)))) (node (node (node (lf 7158066364012550996100) (lf 3473789) (lf 1044957171689521246) (lf 7158066364012550996100)) (node (lf 129205167055019) (lf 9150422830154240180278) (lf 129205167055019) (lf 129205167055019)) (node (lf 128106595147973) (lf 1103472078725873686) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040943791) (lf 6272631652368769122316) (lf 16040943791) (lf 16040943791))) (node (node (lf 1695919) (lf 900822184887795723) (lf 1695919) (lf 1695919)) (node (lf 106114751766673) (lf 1026922976333430842) (lf 106114751766673) (lf 106114751766673)) (node (lf 119860928987282) (lf 1103512761730449446) (lf 119860928987282) (lf 119860928987282)) (node (lf 1810621) (lf 891813891221798932) (lf 1810621) (lf 1810621))) (node (node (lf 1269787) (lf 123154362794068) (lf 1269787) (lf 1269787)) (node (lf 103916399648939) (lf 1053952271081701448) (lf 103916399648939) (lf 103916399648939)) (node (lf 1810525) (lf 747680004065902600) (lf 1810525) (lf 1810525)) (node (lf 3195179) (lf 6272640670563140157472) (lf 3195179) (lf 3195179))) (node (node (lf 2886000675) (lf 1117021358502264843) (lf 2886000675) (lf 2886000675)) (node (lf 6644342851) (lf 1117012562409209946) (lf 6644342851) (lf 6644342851)) (node (lf 128108474179749) (lf 118759604551688) (lf 128108474179749) (lf 128108474179749)) (node (lf 3424597) (lf 1044925280483409956) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1105927) (lf 94567060373548) (lf 8560262135479863541828) (lf 1105927)) (node (lf 11068532859376786292748) (lf 8633977046484216512566) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14698504387) (lf 1103486372645683226) (lf 14698504387) (lf 14698504387)) (node (lf 1007667) (lf 101164465651724) (lf 1007667) (lf 1007667))) (node (node (lf 96767761850508) (lf 102261426962443) (lf 96767761850508) (lf 96767761850508)) (node (lf 12550824083) (lf 8634085135074296856634) (lf 12550824083) (lf 12550824083)) (node (lf 52232641470487) (lf 16443179088) (lf 52232641470487) (lf 52232641470487)) (node (lf 3293443) (lf 7305631311597431685142) (lf 3293443) (lf 3293443))) (node (node (lf 1812111373) (lf 125353386082390) (lf 1812111373) (lf 1812111373)) (node (lf 35738356244535) (lf 9150593976835685220424) (lf 35738356244535) (lf 35738356244535)) (node (lf 123710025195727) (lf 792721498568917000) (lf 123710025195727) (lf 123710025195727)) (node (lf 3522869) (lf 1044936279357980704) (lf 3522869) (lf 3522869))) (node (node (lf 368677) (lf 9150422824656682041388) (lf 368677) (lf 368677)) (node (lf 46734143692805) (lf 134700509380616) (lf 46734143692805) (lf 46734143692805)) (node (lf 1908841) (lf 999907975236206600) (lf 1908841) (lf 1908841)) (node (lf 3211615) (lf 999900283486847014) (lf 3211615) (lf 3211615)))) (node (node (node (lf 1269899) (lf 837769595309211702) (lf 1269899) (lf 1269899)) (node (lf 846771849111306380) (lf 8634058111277509328950) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5436465227) (lf 1103503965234642976) (lf 5436465227) (lf 5436465227)) (node (lf 2040053) (lf 7305604288900155785236) (lf 2040053) (lf 2040053))) (node (node (lf 172051) (lf 1026926277217255488) (lf 172051) (lf 172051)) (node (lf 101717107957927) (lf 105558888316992) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526426865737) (lf 1103503967784779846) (lf 66526426865737) (lf 66526426865737)) (node (lf 3326221) (lf 7305631313796454940698) (lf 3326221) (lf 3326221))) (node (node (lf 4228112407) (lf 1053962168901124186) (lf 4228112407) (lf 4228112407)) (node (lf 12953575583) (lf 1117012562409111636) (lf 12953575583) (lf 12953575583)) (node (lf 12986944728738600452128) (lf 972867685371379720) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3350935) (lf 7305658340891777351716) (lf 3350935) (lf 3350935))) (node (node (lf 95668720124038) (lf 981879282807242796) (lf 95668720124038) (lf 95668720124038)) (node (lf 56630687948871) (lf 1103463281961631756) (lf 56630687948871) (lf 56630687948871)) (node (lf 1925227) (lf 6493920523659648335884) (lf 1925227) (lf 1925227)) (node (lf 3424615) (lf 891813893100847152) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 1335429) (lf 3408249) (lf 108863999836230) (lf 1335429)) (node (lf 58827831894059) (lf 9150611975841031946284) (lf 58827831894059) (lf 58827831894059)) (node (lf 57729796874309) (lf 1103475377126588436) (lf 57729796874309) (lf 57729796874309)) (node (lf 1071985919098699946) (lf 7305604284502109274124) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1187975) (lf 1026920777309929483) (lf 1187975) (lf 1187975)) (node (lf 12819226791) (lf 9150449853951027707962) (lf 12819226791) (lf 12819226791)) (node (lf 1513254010252492816) (lf 101166210834470) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 1121531563521933496) (lf 6272640663966070390804) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12416458903) (lf 1026930672914726923) (lf 12416458903) (lf 12416458903)) (node (lf 16711622839) (lf 9150593972437638709312) (lf 16711622839) (lf 16711622839)) (node (lf 122610379350219) (lf 792714901499052040) (lf 122610379350219) (lf 122610379350219)) (node (lf 3473693) (lf 891813891624452122) (lf 3473693) (lf 3473693))) (node (node (lf 10625756967207516225552) (lf 1053967666459263076) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 106115557171361) (lf 125351171489878) (lf 106115557171361) (lf 106115557171361)) (node (lf 1053967672365564066) (lf 882802288551657480) (lf 1053967672365564066) (lf 1053967672365564066)) (node (lf 3195211) (lf 909828290805055524) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4630585349) (lf 100064618266635) (lf 7969876249829001691198) (lf 4630585349)) (node (lf 8633913991695816810634) (lf 8043645207327418089526) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 118760746303684) (lf 134702523662358) (lf 118760746303684) (lf 118760746303684)) (node (lf 16040927409) (lf 6272640659568023879692) (lf 16040927409) (lf 16040927409))) (node (node (lf 2214731789) (lf 102263910203450) (lf 2214731789) (lf 2214731789)) (node (lf 864788446912544912) (lf 1008908577555529786) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 46734814781461) (lf 1103512761998884906) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577716415) (lf 7453376399873705295892) (lf 16577716415) (lf 16577716415))) (node (node (lf 85232590957989897410068490) (lf 125353654517844) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015911211163) (lf 1026930672914841672) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510321749) (lf 82468740972552) (lf 6510321749) (lf 6510321749)) (node (lf 3326251) (lf 7305658338692754096160) (lf 3326251) (lf 3326251))) (node (node (lf 11476967587) (lf 7379517379178834346028) (lf 11476967587) (lf 11476967587)) (node (lf 13624713411) (lf 9150612004428334268512) (lf 13624713411) (lf 13624713411)) (node (lf 1099005867796758692) (lf 891817184522125320) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3359063) (lf 828755801064947750) (lf 3359063) (lf 3359063)))) (node (node (node (lf 581639) (lf 94563771711499) (lf 8191327255104513048646) (lf 581639)) (node (lf 103915728511147) (lf 1008906378532257846) (lf 103915728511147) (lf 103915728511147)) (node (lf 8634058124478159274122) (lf 1103500666297057306) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13651140118577370775602) (lf 1044912086343876620) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 1812127763) (lf 1053944576715079738) (lf 1812127763) (lf 1812127763)) (node (lf 20669939732) (lf 9150611983537613340730) (lf 20669939732) (lf 20669939732)) (node (lf 103367511432038939215151174) (lf 134706147819630) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3514795) (lf 6494001593950499291158) (lf 3514795) (lf 3514795))) (node (node (lf 1279072873855795220) (lf 9328967766) (lf 1279072873855795220) (lf 1279072873855795220)) (node (lf 96111964126363120197550110) (lf 1053952271081848904) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15101321375) (lf 87966299193352) (lf 15101321375) (lf 15101321375)) (node (lf 3522871) (lf 7969876233336327274528) (lf 3522871) (lf 3522871))) (node (node (lf 125905692565667) (lf 864785693300752428) (lf 125905692565667) (lf 125905692565667)) (node (lf 13490495683) (lf 134701583253512) (lf 13490495683) (lf 13490495683)) (node (lf 66527500755017) (lf 127550328799240) (lf 66527500755017) (lf 66527500755017)) (node (lf 3440993) (lf 7305793449980110340134) (lf 3440993) (lf 3440993)))) (node (node (node (lf 3020038157) (lf 864791188308672523) (lf 3020038157) (lf 3020038157)) (node (lf 3288719399) (lf 8634085132875273601078) (lf 3288719399) (lf 3288719399)) (node (lf 5302214727) (lf 747687706351681572) (lf 5302214727) (lf 5302214727)) (node (lf 8121147479) (lf 6125039689778361270292) (lf 8121147479) (lf 8121147479))) (node (node (lf 1237015) (lf 105562445234240) (lf 1237015) (lf 1237015)) (node (lf 135802505339063) (lf 105559962058816) (lf 135802505339063) (lf 135802505339063)) (node (lf 15101272265) (lf 134704670638160) (lf 15101272265) (lf 15101272265)) (node (lf 3260687) (lf 8560009910810986151962) (lf 3260687) (lf 3260687))) (node (node (lf 10805829783) (lf 1026943869403299936) (lf 10805829783) (lf 10805829783)) (node (lf 12819325103) (lf 1117015860944044116) (lf 12819325103) (lf 12819325103)) (node (lf 123709890961569) (lf 765703198936973320) (lf 123709890961569) (lf 123709890961569)) (node (lf 3506497) (lf 8191102056431446442020) (lf 3506497) (lf 3506497))) (node (node (lf 3288653861) (lf 1053936877918912556) (lf 3288653861) (lf 3288653861)) (node (lf 927851487757353094) (lf 1103472078054785036) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 59930564976683) (lf 7305577262904345001996) (lf 59930564976683) (lf 59930564976683)) (node (lf 3391851) (lf 1071957878195994672) (lf 3391851) (lf 3391851)))))) (node (node (node (node (node (lf 155653) (lf 3309935) (lf 8560181059691454447664) (lf 155653)) (node (lf 7046750217) (lf 1053936877918928940) (lf 7046750217) (lf 7046750217)) (node (lf 44535120453701) (lf 1103490769752735756) (lf 44535120453701) (lf 44535120453701)) (node (lf 109412288176133265261412394) (lf 8559955859918876213260) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 774698310208405636) (lf 100064886947894) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7449468971) (lf 1053942375477198902) (lf 7449468971) (lf 7449468971)) (node (lf 7449862223) (lf 1103489671851704356) (lf 7449862223) (lf 7449862223)) (node (lf 2040055) (lf 720657309608706068) (lf 2040055) (lf 2040055))) (node (node (lf 10256777044238822162438) (lf 109960223162440) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 105015642742935) (lf 105559962075200) (lf 105015642742935) (lf 105015642742935)) (node (lf 51133398278219) (lf 675616911396012040) (lf 51133398278219) (lf 51133398278219)) (node (lf 3227927) (lf 7010501423015074758682) (lf 3227927) (lf 3227927))) (node (node (lf 14966579355) (lf 1053965467167572064) (lf 14966579355) (lf 14966579355)) (node (lf 1581121) (lf 136347495743572) (lf 1581121) (lf 1581121)) (node (lf 123709823844512) (lf 891803990382395400) (lf 123709823844512) (lf 123709823844512)) (node (lf 3227973) (lf 7010528450110397169700) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1597575) (lf 3539321) (lf 118759604551760) (lf 1597575)) (node (lf 96218878664867) (lf 7379535399074901999670) (lf 96218878664867) (lf 96218878664867)) (node (lf 57730333810761) (lf 1103492969312894996) (lf 57730333810761) (lf 57730333810761)) (node (lf 61030076833871) (lf 6125039685380314759180) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1433739) (lf 1053942377691824182) (lf 1433739) (lf 1433739)) (node (lf 4362477615) (lf 8412616119798322495546) (lf 4362477615) (lf 4362477615)) (node (lf 5839167571) (lf 134701315129382) (lf 5839167571) (lf 5839167571)) (node (lf 1007675) (lf 7305658332095684329492) (lf 1007675) (lf 1007675))) (node (node (lf 14564139157) (lf 1117002667811340360) (lf 14564139157) (lf 14564139157)) (node (lf 11585104751532957909034) (lf 1116998268758048832) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 122610245066907) (lf 909808493555515400) (lf 122610245066907) (lf 122610245066907)) (node (lf 3277089) (lf 8560289133987883630618) (lf 3277089) (lf 3277089))) (node (node (lf 15100813457) (lf 128651921014886) (lf 15100813457) (lf 15100813457)) (node (lf 869299194305052832) (lf 1117021358502264918) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 13134568226422340206628) (lf 1044931877552914440) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3244369) (lf 1071957877390688292) (lf 3244369) (lf 3244369)))) (node (node (node (lf 4630814725) (lf 819749699241558060) (lf 891820483728162884) (lf 4630814725)) (node (lf 24741897609229) (lf 9150449851752004452406) (lf 24741897609229) (lf 24741897609229)) (node (lf 12175256455500754599946) (lf 1103500666028621846) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1900720) (lf 7453232280287582666764) (lf 1900720) (lf 1900720))) (node (node (lf 5435957257) (lf 1008908580172857402) (lf 5435957257) (lf 5435957257)) (node (lf 417811) (lf 8265123232001670463546) (lf 417811) (lf 417811)) (node (lf 12544182333624451366932) (lf 1103500667773452336) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 15973728446) (lf 972858889278717972) (lf 15973728446) (lf 15973728446))) (node (node (lf 981871590588432522) (lf 128652189450324) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 846779546229620890) (lf 8412697192288196706376) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1843421) (lf 747682203089190920) (lf 1843421) (lf 1843421)) (node (lf 3506477) (lf 7305676353091263610912) (lf 3506477) (lf 3506477))) (node (node (lf 15235080355) (lf 8633895976193365557292) (lf 15235080355) (lf 15235080355)) (node (lf 15235342531) (lf 9150639028225121796196) (lf 15235342531) (lf 15235342531)) (node (lf 61029808365639) (lf 107757508788232) (lf 61029808365639) (lf 61029808365639)) (node (lf 3359067) (lf 8560081975002093977638) (lf 3359067) (lf 3359067)))) (node (node (node (lf 9740205138888510980100) (lf 1008900883859898412) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 103915728511141) (lf 1008906378532274230) (lf 103915728511141) (lf 103915728511141)) (node (lf 14765605060) (lf 134702523744288) (lf 14765605060) (lf 14765605060)) (node (lf 2023651) (lf 675621313334919188) (lf 2023651) (lf 2023651))) (node (node (lf 10403111059) (lf 105562176651328) (lf 10403111059) (lf 10403111059)) (node (lf 34638307680279) (lf 900825484362317888) (lf 34638307680279) (lf 34638307680279)) (node (lf 48934106603593) (lf 1103490773510832196) (lf 48934106603593) (lf 48934106603593)) (node (lf 3227913) (lf 1071957876451164182) (lf 3227913) (lf 3227913))) (node (node (lf 2214846491) (lf 1008926172358901850) (lf 2214846491) (lf 2214846491)) (node (lf 106115691405487) (lf 6845808724) (lf 106115691405487) (lf 106115691405487)) (node (lf 53332690018385) (lf 765702099425329160) (lf 53332690018385) (lf 53332690018385)) (node (lf 3506491) (lf 8560199065293870940192) (lf 3506491) (lf 3506491))) (node (node (lf 125355399856260) (lf 8043681230626878980140) (lf 125355399856260) (lf 125355399856260)) (node (lf 125907571875973) (lf 134703462531080) (lf 125907571875973) (lf 125907571875973)) (node (lf 7047258185) (lf 1071984262045827080) (lf 7047258185) (lf 7047258185)) (node (lf 3391845) (lf 972868784883367974) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 548875) (lf 3391859) (lf 972881985465417790) (lf 548875)) (node (lf 7046832137) (lf 8634058105779951190060) (lf 7046832137) (lf 7046832137)) (node (lf 48933703852103) (lf 1103509461450686476) (lf 48933703852103) (lf 48933703852103)) (node (lf 131407411962027) (lf 8559964867118130970636) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 385035) (lf 981884783385329718) (lf 385035) (lf 385035)) (node (lf 11879702699) (lf 864793388674187322) (lf 11879702699) (lf 11879702699)) (node (lf 14966972615) (lf 1103500666968145956) (lf 14966972615) (lf 14966972615)) (node (lf 1693419988264484952) (lf 6125057704176870785044) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 12282159251) (lf 109960491614280) (lf 12282159251) (lf 12282159251)) (node (lf 9076653869361651925158) (lf 8412697187890150195264) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 50033349713947) (lf 101164465094664) (lf 50033349713947) (lf 50033349713947)) (node (lf 3195163) (lf 7305658335394219212826) (lf 3195163) (lf 3195163))) (node (node (lf 8191210140627843104918) (lf 1117015860944044043) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 175926222913568) (lf 119853613269078) (lf 175926222913568) (lf 175926222913568)) (node (lf 7181492323) (lf 999890383049900040) (lf 7181492323) (lf 7181492323)) (node (lf 3227975) (lf 7453277329477995986980) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1335443) (lf 3391869) (lf 999917876880851032) (lf 1335443)) (node (lf 129204227498147) (lf 8412553067204515938358) (lf 129204227498147) (lf 129204227498147)) (node (lf 99135754527527676485877828) (lf 1103512760522489876) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 13503516619794991923246) (lf 7305631306099873546252) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1695879) (lf 864793392096739386) (lf 1695879) (lf 1695879)) (node (lf 106114751783085) (lf 102260353433658) (lf 106114751783085) (lf 106114751783085)) (node (lf 102157552558725185994768402) (lf 1103503965637296166) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 208915397443676) (lf 8560036929110215540756) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 118759605059732) (lf 9328836692) (lf 118759605059732) (lf 118759605059732)) (node (lf 105016045559987) (lf 1008916274136907848) (lf 105016045559987) (lf 105016045559987)) (node (lf 999920078253801626) (lf 1044916484389896200) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3457321) (lf 828752502127362080) (lf 3457321) (lf 3457321))) (node (node (lf 1335331) (lf 136348502524006) (lf 1335331) (lf 1335331)) (node (lf 4765294659) (lf 1026940568653824090) (lf 4765294659) (lf 4765294659)) (node (lf 128108474425541) (lf 108863999754248) (lf 128108474425541) (lf 128108474425541)) (node (lf 3277139) (lf 7969885242734605287460) (lf 3277139) (lf 3277139)))) (node (node (node (lf 11074183301) (lf 837764098019508268) (lf 999906875724660804) (lf 11074183301)) (node (lf 59926403915789) (lf 8265042165009354391606) (lf 59926403915789) (lf 59926403915789)) (node (lf 13893198019) (lf 1103469879971020826) (lf 13893198019) (lf 13893198019)) (node (lf 974899) (lf 7305703363693911605260) (lf 974899) (lf 974899))) (node (node (lf 10805715085) (lf 1026922976333217803) (lf 10805715085) (lf 10805715085)) (node (lf 12282388643) (lf 9150566947541339553850) (lf 12282388643) (lf 12282388643)) (node (lf 52232775721031) (lf 134703329247300) (lf 52232775721031) (lf 52232775721031)) (node (lf 3227907) (lf 8560289130689348747284) (lf 3227907) (lf 3227907))) (node (node (lf 2214813717) (lf 123154362794070) (lf 2214813717) (lf 2214813717)) (node (lf 12953559213) (lf 8412724213885960978504) (lf 12953559213) (lf 12953559213)) (node (lf 53332690001951) (lf 891797393312530440) (lf 53332690001951) (lf 53332690001951)) (node (lf 3424565) (lf 891813892027105312) (lf 3424565) (lf 3424565))) (node (node (lf 1351717) (lf 837764094462738476) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 134700106678280) (lf 1613893) (lf 1613893)) (node (lf 108203214755541699262988326) (lf 909835981346619400) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3490139) (lf 909828290939273254) (lf 3490139) (lf 3490139)))) (node (node (node (lf 352267) (lf 1053936880133685292) (lf 352267) (lf 352267)) (node (lf 846773498580123812) (lf 1116992771199778870) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 120959836651660) (lf 1103490771094913056) (lf 120959836651660) (lf 120959836651660)) (node (lf 1859763) (lf 6272586620770541846548) (lf 1859763) (lf 1859763))) (node (node (lf 14161240211) (lf 981890277923356683) (lf 14161240211) (lf 14161240211)) (node (lf 11437512784544503578646) (lf 900825485436059712) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526426882121) (lf 1103492972668338246) (lf 66526426882121) (lf 66526426882121)) (node (lf 3195149) (lf 6272613645666841002010) (lf 3195149) (lf 3195149))) (node (node (lf 2080595991) (lf 119855827959898) (lf 2080595991) (lf 2080595991)) (node (lf 106115691372703) (lf 1026940568519524436) (lf 106115691372703) (lf 106115691372703)) (node (lf 53332287299617) (lf 891802890870751240) (lf 53332287299617) (lf 53332287299617)) (node (lf 3277119) (lf 6272640672762163413028) (lf 3277119) (lf 3277119))) (node (node (lf 6912663591) (lf 8633977040986658373676) (lf 6912663591) (lf 6912663591)) (node (lf 56630151028807) (lf 134705073340424) (lf 56630151028807) (lf 56630151028807)) (node (lf 136904835899593) (lf 6051198665889813790732) (lf 136904835899593) (lf 136904835899593)) (node (lf 3539301) (lf 828759099868315690) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 1106053) (lf 3539315) (lf 1044942878038360132) (lf 1106053)) (node (lf 1333122667527831560) (lf 8634085127377715462188) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 48933166964745) (lf 1103469879568367636) (lf 48933166964745) (lf 48933166964745)) (node (lf 130857656139946) (lf 6493947545257412608012) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 647215) (lf 1008906378532012043) (lf 647215) (lf 647215)) (node (lf 11745452199) (lf 8412580091001303466042) (lf 11745452199) (lf 11745452199)) (node (lf 53331750363153) (lf 1103475378334548006) (lf 53331750363153) (lf 53331750363153)) (node (lf 136905775456473) (lf 7305649324896429572116) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10805764245) (lf 1008916276754251848) (lf 10805764245) (lf 10805764245)) (node (lf 9076653868811560468630) (lf 8412724209487914467392) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584816600607743361050) (lf 720657306387382280) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3375389) (lf 828755800259641370) (lf 3375389) (lf 3375389))) (node (node (lf 6509830161) (lf 125353654534244) (lf 6509830161) (lf 6509830161)) (node (lf 106115691389089) (lf 123152148201558) (lf 106115691389089) (lf 106115691389089)) (node (lf 15369789603) (lf 101166478606344) (lf 15369789603) (lf 15369789603)) (node (lf 3408201) (lf 8781442902787499622436) (lf 3408201) (lf 3408201)))) (node (node (node (lf 872488965) (lf 3506557) (lf 1071978769453793374) (lf 872488965)) (node (lf 129205167022243) (lf 7379562420672666271798) (lf 129205167022243) (lf 129205167022243)) (node (lf 128107668906183) (lf 1103473178237517846) (lf 128107668906183) (lf 128107668906183)) (node (lf 1958095) (lf 828752500785184780) (lf 1958095) (lf 1958095))) (node (node (lf 7600842271574581133446) (lf 900822189384204346) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12953460909) (lf 102261427175482) (lf 12953460909) (lf 12953460909)) (node (lf 48933972369477) (lf 1071947979034574886) (lf 48933972369477) (lf 48933972369477)) (node (lf 16376365244) (lf 101165002522644) (lf 16376365244) (lf 16376365244))) (node (node (lf 3959676955) (lf 123154631229524) (lf 3959676955) (lf 3959676955)) (node (lf 103916399648923) (lf 1117002666804412488) (lf 103916399648923) (lf 103916399648923)) (node (lf 6510321755) (lf 792716001010696200) (lf 6510321755) (lf 6510321755)) (node (lf 3244331) (lf 6494001599448057430048) (lf 3244331) (lf 3244331))) (node (node (lf 3422871587) (lf 1117021359777448042) (lf 3422871587) (lf 3422871587)) (node (lf 5033746499) (lf 9150639022727563657306) (lf 5033746499) (lf 5033746499)) (node (lf 1099005867797004484) (lf 127555697704968) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3473749) (lf 8560262117887677497380) (lf 3473749) (lf 3473749)))) (node (node (node (lf 73735) (lf 94563637493771) (lf 972886377069412422) (lf 73735)) (node (lf 11068532857727317475340) (lf 9150485880549023481910) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 15772246211) (lf 1103489671180615706) (lf 15772246211) (lf 15772246211)) (node (lf 811091) (lf 8560145011103226118156) (lf 811091) (lf 811091))) (node (node (lf 1204243) (lf 102263910350906) (lf 1204243) (lf 1204243)) (node (lf 837769598262853778) (lf 9150593969139103825978) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 47834326425623) (lf 134704671424600) (lf 47834326425623) (lf 47834326425623)) (node (lf 3326211) (lf 6125057705276382412822) (lf 3326211) (lf 3326211))) (node (node (lf 6241345549) (lf 125353654517846) (lf 6241345549) (lf 6241345549)) (node (lf 35738356211759) (lf 1026930673049174088) (lf 35738356211759) (lf 35738356211759)) (node (lf 15101321435) (lf 101165807435784) (lf 15101321435) (lf 15101321435)) (node (lf 3359031) (lf 7305766425083811184672) (lf 3359031) (lf 3359031))) (node (node (lf 6778363941) (lf 864785692092792876) (lf 6778363941) (lf 6778363941)) (node (lf 55531042021381) (lf 134700912082952) (lf 55531042021381) (lf 55531042021381)) (node (lf 66527500755045) (lf 1044943972181000200) (lf 66527500755045) (lf 66527500755045)) (node (lf 3318163) (lf 1044936279760633894) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1400971) (lf 837769590141796363) (lf 1400971) (lf 1400971)) (node (lf 846773498580074636) (lf 9150566945342316298294) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5436465223) (lf 1103509462792863776) (lf 5436465223) (lf 5436465223)) (node (lf 2007269) (lf 693635711844433940) (lf 2007269) (lf 2007269))) (node (node (lf 172037) (lf 1026926274868150283) (lf 172037) (lf 172037)) (node (lf 101717107957911) (lf 981890277923520576) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526963769417) (lf 1103509465343000646) (lf 66526963769417) (lf 66526963769417)) (node (lf 3162383) (lf 7453205266386399789082) (lf 3162383) (lf 3162383))) (node (node (lf 6375596055) (lf 1117012563415990362) (lf 6375596055) (lf 6375596055)) (node (lf 105015911309487) (lf 1026943867054456916) (lf 105015911309487) (lf 105015911309487)) (node (lf 12986944727638820388896) (lf 999889283538255880) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3375425) (lf 7453232293481722200100) (lf 3375425) (lf 3375425))) (node (node (lf 100066766635142) (lf 1008900880974118956) (lf 100066766635142) (lf 100066766635142)) (node (lf 98530627489893313900199942) (lf 1103464381473275916) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 61030211084363) (lf 828743704692031500) (lf 61030211084363) (lf 61030211084363)) (node (lf 3457383) (lf 909828291610361904) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 1597573) (lf 3424633) (lf 972886383511928902) (lf 1597573)) (node (lf 58827831861283) (lf 1053936877919060012) (lf 58827831861283) (lf 58827831861283)) (node (lf 44535120437257) (lf 134702523645972) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315742821) (lf 693631313797922828) (lf 7315742821) (lf 7315742821))) (node (node (lf 1302673) (lf 1026920779927552054) (lf 1302673) (lf 1302673)) (node (lf 16040452263) (lf 900822185693216826) (lf 16040452263) (lf 16040452263)) (node (lf 1513262256791076880) (lf 1103486373450989606) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 1121531563521802424) (lf 6494001592850987663380) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14563942551) (lf 1026930675532202056) (lf 14563942551) (lf 14563942551)) (node (lf 16711688377) (lf 1026926275002662976) (lf 16711688377) (lf 16711688377)) (node (lf 122610379350171) (lf 101165002031112) (lf 122610379350171) (lf 122610379350171)) (node (lf 3490077) (lf 101165405175834) (lf 3490077) (lf 3490077))) (node (node (lf 12953329823) (lf 1117018059967332359) (lf 12953329823) (lf 12953329823)) (node (lf 106115557105825) (lf 1053967664244621398) (lf 106115557105825) (lf 106115557105825)) (node (lf 1876069) (lf 891809487940616200) (lf 1876069) (lf 1876069)) (node (lf 3244363) (lf 101166076264484) (lf 3244363) (lf 3244363)))) (node (node (node (lf 2483134469) (lf 109960223064075) (lf 891817185193279550) (lf 2483134469)) (node (lf 8633913991695749628042) (lf 8265006136212335362102) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 127556839325892) (lf 1103486372377247766) (lf 127556839325892) (lf 127556839325892)) (node (lf 1949928) (lf 6494001588452941152268) (lf 1949928) (lf 1949928))) (node (node (lf 3288473613) (lf 102260353220619) (lf 3288473613) (lf 3288473613)) (node (lf 1466419) (lf 1026922976333447226) (lf 1466419) (lf 1466419)) (node (lf 51133264076821) (lf 134702523875376) (lf 51133264076821) (lf 51133264076821)) (node (lf 16040845503) (lf 891794095449096212) (lf 16040845503) (lf 16040845503))) (node (node (lf 120407194820755) (lf 9060532308) (lf 120407194820755) (lf 120407194820755)) (node (lf 102816351084699) (lf 109958008586312) (lf 102816351084699) (lf 102816351084699)) (node (lf 794717) (lf 972859988789870600) (lf 794717) (lf 794717)) (node (lf 3375405) (lf 7453232291282698944544) (lf 3375405) (lf 3375405))) (node (node (lf 12013838499) (lf 819749695819005996) (lf 12013838499) (lf 12013838499)) (node (lf 14161584323) (lf 1053965465221382240) (lf 14161584323) (lf 14161584323)) (node (lf 57731273482311) (lf 104458973855752) (lf 57731273482311) (lf 57731273482311)) (node (lf 3408215) (lf 8560054953404329705510) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1237127) (lf 94567328825388) (lf 8560262136579375169606) (lf 1237127)) (node (lf 97318390292621) (lf 1026920777310175286) (lf 97318390292621) (lf 97318390292621)) (node (lf 14832722117) (lf 1103472079396962336) (lf 14832722117) (lf 14832722117)) (node (lf 2023669) (lf 8560289126291302236172) (lf 2023669) (lf 2023669))) (node (node (lf 10134659219) (lf 1116994971229945914) (lf 10134659219) (lf 10134659219)) (node (lf 169328146415636) (lf 1053944574500454458) (lf 169328146415636) (lf 169328146415636)) (node (lf 103367511432038939215151126) (lf 1103490773108179006) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3547567) (lf 828753600967917590) (lf 3547567) (lf 3547567))) (node (node (lf 1279072873855795212) (lf 128652189450326) (lf 1279072873855795212) (lf 1279072873855795212)) (node (lf 11732417495893935505438) (lf 1117002666804559944) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 14967070927) (lf 972865486348091400) (lf 14967070927) (lf 14967070927)) (node (lf 3359035) (lf 8191237162221244547104) (lf 3359035) (lf 3359035))) (node (node (lf 125905692565637) (lf 8633941012189639344172) (lf 125905692565637) (lf 125905692565637)) (node (lf 125907571876035) (lf 134701985955848) (lf 125907571876035) (lf 125907571876035)) (node (lf 8121032807) (lf 999917870841004040) (lf 8121032807) (lf 8121032807)) (node (lf 3490145) (lf 7969876236634862157862) (lf 3490145) (lf 3490145)))) (node (node (node (lf 9887652990688889487364) (lf 900819990092513334) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 4228259887) (lf 9150593966940080570422) (lf 4228259887) (lf 4228259887)) (node (lf 6375989323) (lf 1103475378200330276) (lf 6375989323) (lf 6375989323)) (node (lf 8121147447) (lf 6272613642368306118676) (lf 8121147447) (lf 8121147447))) (node (node (lf 47832446984211) (lf 1053947874981527616) (lf 47832446984211) (lf 47832446984211)) (node (lf 101717107859607) (lf 1053947873035190336) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711950553) (lf 134705073340496) (lf 16711950553) (lf 16711950553)) (node (lf 3293455) (lf 6125057707475405668378) (lf 3293455) (lf 3293455))) (node (node (lf 12819112095) (lf 1026943869671735392) (lf 12819112095) (lf 12819112095)) (node (lf 12819325087) (lf 125351171489876) (lf 12819325087) (lf 12819325087)) (node (lf 123709958095064) (lf 792724797103849480) (lf 123709958095064) (lf 123709958095064)) (node (lf 3522881) (lf 8560036937906308562980) (lf 3522881) (lf 3522881))) (node (node (lf 2617548809) (lf 1116987273641623596) (lf 2617548809) (lf 2617548809)) (node (lf 109964519030918) (lf 1103473177566429196) (lf 109964519030918) (lf 109964519030918)) (node (lf 61030076604459) (lf 7453151215494289850380) (lf 61030076604459) (lf 61030076604459)) (node (lf 3441003) (lf 7305793455477668479024) (lf 3441003) (lf 3441003)))))) (node (node (node (node (node (lf 548869) (lf 3342703) (lf 8560262124484747264048) (lf 548869)) (node (lf 3288637449) (lf 1116987273641639980) (lf 3288637449) (lf 3288637449)) (node (lf 48933166964805) (lf 134699570298892) (lf 48933166964805) (lf 48933166964805)) (node (lf 109412288167125515646877738) (lf 8781316788803793485836) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 139275) (lf 100064618528822) (lf 139275) (lf 139275)) (node (lf 4228243495) (lf 1116992771199909942) (lf 4228243495) (lf 4228243495)) (node (lf 13893198023) (lf 1103490771363348516) (lf 13893198023) (lf 13893198023)) (node (lf 16712130743) (lf 7969714097152671875092) (lf 16712130743) (lf 16712130743))) (node (node (lf 10256777044239291965446) (lf 109956800512011) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 135802505322663) (lf 1053947873035206720) (lf 135802505322663) (lf 135802505322663)) (node (lf 51133398278171) (lf 693631310173929480) (lf 51133398278171) (lf 51133398278171)) (node (lf 3277079) (lf 8560027925209495666714) (lf 3277079) (lf 3277079))) (node (node (lf 12819095703) (lf 1053965465221333003) (lf 12819095703) (lf 12819095703)) (node (lf 35738356162593) (lf 1117021358502264916) (lf 35738356162593) (lf 35738356162593)) (node (lf 1859683) (lf 909818389160312840) (lf 1859683) (lf 1859683)) (node (lf 3342661) (lf 828759099465662500) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1204363) (lf 3187075) (lf 122058139484240) (lf 1204363)) (node (lf 102816082665643) (lf 837769591886659638) (lf 102816082665643) (lf 102816082665643)) (node (lf 48933703852041) (lf 134700107169812) (lf 48933703852041) (lf 48933703852041)) (node (lf 13503516619794991923246) (lf 6272613637970259607564) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1695883) (lf 1116992772206690358) (lf 1695883) (lf 1695883)) (node (lf 4362477613) (lf 900822186901176378) (lf 4362477613) (lf 4362477613)) (node (lf 6107603027) (lf 91267720151078) (lf 6107603027) (lf 6107603027)) (node (lf 1007725) (lf 7453232284685629177876) (lf 1007725) (lf 1007725))) (node (node (lf 14564139169) (lf 1117002668079775816) (lf 14564139169) (lf 14564139169)) (node (lf 11585104751532957909018) (lf 9150639008433912496192) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 122610245001371) (lf 81369229328392) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227943) (lf 6125057710773940551712) (lf 3227943) (lf 3227943))) (node (node (lf 15101075617) (lf 128649974824971) (lf 15101075617) (lf 15101075617)) (node (lf 869299194036617376) (lf 8412724223781565628506) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 13134550210374361710628) (lf 1071953475719790600) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3260753) (lf 8560145024297365651492) (lf 3260753) (lf 3260753)))) (node (node (node (lf 10000375941) (lf 819749693805658123) (lf 7969885260326791331908) (lf 10000375941)) (node (lf 26941055082509) (lf 900819986669961270) (lf 26941055082509) (lf 26941055082509)) (node (lf 12175328513094792527882) (lf 1103503964563554326) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1007735) (lf 828755799320117260) (lf 1007735) (lf 1007735))) (node (node (lf 3288604689) (lf 1008908577555300363) (lf 3288604689) (lf 3288604689)) (node (lf 3959873587) (lf 8412697184591615311930) (lf 3959873587) (lf 3959873587)) (node (lf 12544200348022960848916) (lf 1103503966308384816) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 3162371) (lf 999880487445594132) (lf 3162371) (lf 3162371))) (node (node (lf 981886983952621706) (lf 136348502523988) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 855786745484361882) (lf 981894676775387208) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1826911) (lf 765696601867108360) (lf 1826911) (lf 1826911)) (node (lf 3522861) (lf 7305703374689027883040) (lf 3522861) (lf 3522861))) (node (node (lf 12013887651) (lf 9150404810258172526636) (lf 12013887651) (lf 12013887651)) (node (lf 14161633475) (lf 1117021358502264934) (lf 14161633475) (lf 14161633475)) (node (lf 61029808136231) (lf 972885277557686280) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391835) (lf 855785095410728998) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1138699) (lf 1026915279751708683) (lf 1138699) (lf 1138699)) (node (lf 97318390243469) (lf 1026920777310191670) (lf 97318390243469) (lf 97318390243469)) (node (lf 120959836651660) (lf 101165808181280) (lf 120959836651660) (lf 120959836651660)) (node (lf 2023635) (lf 8559964871516177481748) (lf 2023635) (lf 2023635))) (node (node (lf 12013723795) (lf 105558753935371) (lf 12013723795) (lf 12013723795)) (node (lf 34638307581975) (lf 8043681241621995257920) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426882133) (lf 134703328395332) (lf 66526426882133) (lf 66526426882133)) (node (lf 3260681) (lf 891795194960723990) (lf 3260681) (lf 3260681))) (node (node (lf 2214846487) (lf 1008926169741606923) (lf 2214846487) (lf 2214846487)) (node (lf 106115691405471) (lf 128649974693972) (lf 106115691405471) (lf 106115691405471)) (node (lf 53332690018337) (lf 792723697592205320) (lf 53332690018337) (lf 53332690018337)) (node (lf 3522875) (lf 972865486348484640) (lf 3522875) (lf 3522875))) (node (node (lf 1026915284114751620) (lf 8265042159511796252716) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15369543813) (lf 134703730999304) (lf 15369543813) (lf 15369543813)) (node (lf 8121032777) (lf 5534689831825006821388) (lf 8121032777) (lf 8121032777)) (node (lf 3424613) (lf 1044926379995037734) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 286739) (lf 3424627) (lf 1044939579503476798) (lf 286739)) (node (lf 1333091880531165192) (lf 9150566939844758159404) (lf 1333091880531165192) (lf 1333091880531165192)) (node (lf 57729796874311) (lf 1103512759985618956) (lf 57729796874311) (lf 57729796874311)) (node (lf 131407411765419) (lf 6051225687487578062860) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 647179) (lf 981884780365135883) (lf 647179) (lf 647179)) (node (lf 11879702695) (lf 864793388808405050) (lf 11879702695) (lf 11879702695)) (node (lf 16040714439) (lf 1103503965503078436) (lf 16040714439) (lf 16040714439)) (node (lf 206716307161192) (lf 6493992585651732906004) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 12282224791) (lf 981894675969933319) (lf 12282224791) (lf 12282224791)) (node (lf 9076653869361651925142) (lf 981890278728876096) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 104576584825608357357961290) (lf 891789696731021320) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3244315) (lf 7453232287984164061210) (lf 3244315) (lf 3244315))) (node (node (lf 1318945) (lf 1117015862219309152) (lf 1318945) (lf 1318945)) (node (lf 106115691421881) (lf 1053962166686400598) (lf 106115691421881) (lf 106115691421881)) (node (lf 6913024035) (lf 1044926379994693640) (lf 6913024035) (lf 6913024035)) (node (lf 3260743) (lf 792723699739787300) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1597587) (lf 3416479) (lf 1044953873154637912) (lf 1597587)) (node (lf 129205167038635) (lf 837769593094619190) (lf 129205167038635) (lf 129205167038635)) (node (lf 99135754527523827993837576) (lf 1103466581167652886) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1958123) (lf 720652911562194956) (lf 1958123) (lf 1958123))) (node (node (lf 1433759) (lf 864793387331960843) (lf 1433759) (lf 1433759)) (node (lf 11879702701) (lf 981886979388637242) (lf 11879702701) (lf 11879702701)) (node (lf 14698569923) (lf 999890384996515878) (lf 14698569923) (lf 14698569923)) (node (lf 2007261) (lf 7305703368091958116372) (lf 2007261) (lf 2007261))) (node (node (lf 118759605141654) (lf 119855827861588) (lf 118759605141654) (lf 118759605141654)) (node (lf 105016045559979) (lf 1026930672914825288) (lf 105016045559979) (lf 105016045559979)) (node (lf 990912328639266970) (lf 1071938082556772360) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3522857) (lf 7305649331493499338784) (lf 3522857) (lf 3522857))) (node (node (lf 2617548835) (lf 136347495743499) (lf 2617548835) (lf 2617548835)) (node (lf 5033730115) (lf 8634103167064992415834) (lf 5033730115) (lf 5033730115)) (node (lf 128108474425509) (lf 111063023042568) (lf 128108474425509) (lf 128108474425509)) (node (lf 3375445) (lf 8560181053094384680996) (lf 3375445) (lf 3375445)))) (node (node (node (lf 13221666949) (lf 864785690750451723) (lf 1044942872669454404) (lf 13221666949)) (node (lf 11068262641749675245580) (lf 8412616117599299239990) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14698537163) (lf 1103472078994309146) (lf 14698537163) (lf 14698537163)) (node (lf 1007715) (lf 855785093665898508) (lf 1007715) (lf 1007715))) (node (node (lf 11879456909) (lf 1026922978950807610) (lf 11879456909) (lf 11879456909)) (node (lf 12282388627) (lf 8412724206189379584058) (lf 12282388627) (lf 12282388627)) (node (lf 52232775720983) (lf 134703463465030) (lf 52232775720983) (lf 52232775720983)) (node (lf 3260675) (lf 5903651740395191353366) (lf 3260675) (lf 3260675))) (node (node (lf 2214813709) (lf 123151745466379) (lf 2214813709) (lf 2214813709)) (node (lf 105565801365676) (lf 1008916274539659336) (lf 105565801365676) (lf 105565801365676)) (node (lf 105784551419033653416149022) (lf 738678302235164680) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3473717) (lf 101165807829024) (lf 3473717) (lf 3473717))) (node (node (lf 303139) (lf 8264979109117012951084) (lf 303139) (lf 303139)) (node (lf 46734143692867) (lf 134700240912392) (lf 46734143692867) (lf 46734143692867)) (node (lf 108203214782563847118569510) (lf 108857020432392) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3539291) (lf 101166210482214) (lf 3539291) (lf 3539291)))) (node (node (node (lf 614411) (lf 1116987273641295883) (lf 614411) (lf 614411)) (node (lf 792728653582860428) (lf 8265123229802647207990) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14765555852) (lf 134700912476192) (lf 14765555852) (lf 14765555852)) (node (lf 1728691) (lf 828747003763834900) (lf 1728691) (lf 1728691))) (node (node (lf 7748434236364146507923) (lf 1008911878707740736) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11437512780695877238806) (lf 8633977051981774651456) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 53332287332425) (lf 134703462613062) (lf 53332287332425) (lf 53332287332425)) (node (lf 3244301) (lf 828750302701420570) (lf 3244301) (lf 3244301))) (node (node (lf 4228112411) (lf 119853613269003) (lf 4228112411) (lf 4228112411)) (node (lf 12953575607) (lf 119853613269076) (lf 12953575607) (lf 12953575607)) (node (lf 12986944728738600517712) (lf 909817289648668680) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3309887) (lf 6494001601647080685604) (lf 3309887) (lf 3309887))) (node (node (lf 88859811120685952352403462) (lf 9150485875051465343020) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 56630687899719) (lf 134705744510984) (lf 56630687899719) (lf 56630687899719)) (node (lf 16712016073) (lf 6124985642184786214924) (lf 16712016073) (lf 16712016073)) (node (lf 3359079) (lf 909828291207708714) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 1138821) (lf 3252619) (lf 1071964475802632260) (lf 1138821)) (node (lf 1400875) (lf 9150593961442522431532) (lf 1400875) (lf 1400875)) (node (lf 57729259986953) (lf 1103472078591655956) (lf 57729259986953) (lf 57729259986953)) (node (lf 130857655943338) (lf 828747003226963980) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 81605370723245044590002182) (lf 1008906381418037302) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819226795) (lf 864793389882146874) (lf 12819226795) (lf 12819226795)) (node (lf 1513262256791076936) (lf 1103478676869480486) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 136904835801273) (lf 738671708118220820) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 12416376981) (lf 1026930672914726919) (lf 12416376981) (lf 12416376981)) (node (lf 12953526455) (lf 1008911876493148224) (lf 12953526455) (lf 12953526455)) (node (lf 104576584825607806998102042) (lf 738671705165299720) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3391773) (lf 7305703371390492999706) (lf 3391773) (lf 3391773))) (node (node (lf 6510092321) (lf 1053967666190827620) (lf 6510092321) (lf 6510092321)) (node (lf 106115691323553) (lf 1053965465221333078) (lf 106115691323553) (lf 106115691323553)) (node (lf 15772442819) (lf 891806189405683720) (lf 15772442819) (lf 15772442819)) (node (lf 3490121) (lf 882806693040783396) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1409359877) (lf 3539325) (lf 1071984267011932264) (lf 1409359877)) (node (lf 6862972516324592599178) (lf 864791189650931766) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 128107668906181) (lf 1103475377260806166) (lf 128107668906181) (lf 128107668906181)) (node (lf 1958063) (lf 7010501415318493364236) (lf 1958063) (lf 1958063))) (node (node (lf 1187857) (lf 102263641767994) (lf 1187857) (lf 1187857)) (node (lf 11879686289) (lf 1053944574500307002) (lf 11879686289) (lf 11879686289)) (node (lf 48933972369429) (lf 134702523826218) (lf 48933972369429) (lf 48933972369429)) (node (lf 16577847519) (lf 7305793440084505690132) (lf 16577847519) (lf 16577847519))) (node (node (lf 3959644179) (lf 125353386082388) (lf 3959644179) (lf 3959644179)) (node (lf 103916399583387) (lf 981894675970048072) (lf 103916399583387) (lf 103916399583387)) (node (lf 6241869909) (lf 101165136265224) (lf 6241869909) (lf 6241869909)) (node (lf 3260715) (lf 828753601639006240) (lf 3260715) (lf 3260715))) (node (node (lf 6644097059) (lf 6863008545114027376684) (lf 6644097059) (lf 6644097059)) (node (lf 6644359235) (lf 1026943867188707424) (lf 6644359235) (lf 6644359235)) (node (lf 1099005867797004452) (lf 130854232637448) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3490133) (lf 8560289139485441769508) (lf 3490133) (lf 3490133)))) (node (node (node (lf 188423) (lf 94567328809004) (lf 999907975236288582) (lf 188423)) (node (lf 11068532859376786243596) (lf 100061330178102) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 15772377291) (lf 1103490770692259866) (lf 15772377291) (lf 15772377291)) (node (lf 811059) (lf 891789697402585100) (lf 811059) (lf 811059))) (node (node (lf 1543675923) (lf 1053944576446644282) (lf 1543675923) (lf 1543675923)) (node (lf 3422855189) (lf 1026922976467779642) (lf 3422855189) (lf 3422855189)) (node (lf 52232641372183) (lf 134705074077790) (lf 52232641372183) (lf 52232641372183)) (node (lf 3350935) (lf 6272631657866327261206) (lf 3350935) (lf 3350935))) (node (node (lf 2214764557) (lf 9060532310) (lf 2214764557) (lf 2214764557)) (node (lf 34638576148527) (lf 8634103157169387765832) (lf 34638576148527) (lf 34638576148527)) (node (lf 123710025195679) (lf 882793492458504200) (lf 123710025195679) (lf 123710025195679)) (node (lf 3408183) (lf 7305793446681575456800) (lf 3408183) (lf 3408183))) (node (node (lf 827429) (lf 864785692227010604) (lf 827429) (lf 827429)) (node (lf 11953868501719538221060) (lf 134701180551176) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 57731273498697) (lf 118753162035208) (lf 57731273498697) (lf 57731273498697)) (node (lf 3375457) (lf 1071957877524906022) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1663115) (lf 837769595577647158) (lf 1663115) (lf 1663115)) (node (lf 1433647) (lf 8412724203990356328502) (lf 1433647) (lf 1433647)) (node (lf 6376005711) (lf 1103512761327796256) (lf 6376005711) (lf 6376005711)) (node (lf 2023543) (lf 7969687075554907602964) (lf 2023543) (lf 2023543))) (node (node (lf 696341) (lf 105562176798784) (lf 696341) (lf 696341)) (node (lf 105015777091751) (lf 1008911876090396736) (lf 105015777091751) (lf 105015777091751)) (node (lf 12691792317210438565960) (lf 1103512763877933126) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3211535) (lf 720660608143589402) (lf 3211535) (lf 3211535))) (node (node (lf 6375858207) (lf 1117012562409111563) (lf 6375858207) (lf 6375858207)) (node (lf 105015911309471) (lf 123152148201556) (lf 105015911309471) (lf 105015911309471)) (node (lf 123710025212065) (lf 1044925280483049480) (lf 123710025212065) (lf 123710025212065)) (node (lf 3408193) (lf 747687703466000420) (lf 3408193) (lf 3408193))) (node (node (lf 100067236438150) (lf 1026915279752036396) (lf 100067236438150) (lf 100067236438150)) (node (lf 98531217785703672605851654) (lf 1103466580496564236) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 59930565173323) (lf 7010429357724455305228) (lf 59930565173323) (lf 59930565173323)) (node (lf 3539303) (lf 972878686393663536) (lf 3539303) (lf 3539303))))) (node (node (node (node (lf 1138823) (lf 3449251) (lf 999907981276201030) (lf 1138823)) (node (lf 90067113590792198824411146) (lf 1116987273641771052) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 57730333745221) (lf 1103486372243030036) (lf 57730333745221) (lf 57730333745221)) (node (lf 7315742765) (lf 7969687071156861091852) (lf 7315742765) (lf 7315742765))) (node (node (lf 1433745) (lf 100064618659894) (lf 1433745) (lf 1433745)) (node (lf 16040583343) (lf 900822185827434554) (lf 16040583343) (lf 16040583343)) (node (lf 12396644407632502259728) (lf 855775196920397862) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1121530463204868280) (lf 828753600833699860) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 14564139159) (lf 109960223309896) (lf 14564139159) (lf 14564139159)) (node (lf 136352328261814) (lf 8634103152771341254720) (lf 136352328261814) (lf 136352328261814)) (node (lf 121510733439131) (lf 855765297221763080) (lf 121510733439131) (lf 121510733439131)) (node (lf 3522845) (lf 1071957876719599642) (lf 3522845) (lf 3522845))) (node (node (lf 15100813471) (lf 1117018060974129252) (lf 15100813471) (lf 15100813471)) (node (lf 106115288670369) (lf 1117018059967332438) (lf 106115288670369) (lf 106115288670369)) (node (lf 57731139018789) (lf 909823886718533640) (lf 57731139018789) (lf 57731139018789)) (node (lf 3342667) (lf 972878685588357156) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4630618117) (lf 9060401163) (lf 7969885257028256448574) (lf 4630618117)) (node (lf 1417261) (lf 8412580088802280210486) (lf 1417261) (lf 1417261)) (node (lf 127557845983430) (lf 1103489670912180246) (lf 127557845983430) (lf 127557845983430)) (node (lf 15973810352) (lf 828753600296828940) (lf 15973810352) (lf 15973810352))) (node (node (lf 5435957261) (lf 102263910219834) (lf 5435957261) (lf 5435957261)) (node (lf 450611) (lf 102261427191866) (lf 450611) (lf 450611)) (node (lf 48933972254741) (lf 1103486374122078256) (lf 48933972254741) (lf 48933972254741)) (node (lf 16510730462) (lf 7969885233938512265236) (lf 16510730462) (lf 16510730462))) (node (node (lf 120409073901723) (lf 6845792267) (lf 120409073901723) (lf 120409073901723)) (node (lf 855787295844221098) (lf 1053952271081717832) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 761941) (lf 1044917583901540360) (lf 761941) (lf 761941)) (node (lf 3391789) (lf 747685504442744864) (lf 3391789) (lf 3391789))) (node (node (lf 15235063971) (lf 819749695953223724) (lf 15235063971) (lf 15235063971)) (node (lf 15235326147) (lf 1117015860944093280) (lf 15235326147) (lf 15235326147)) (node (lf 61029942616135) (lf 972881979022753800) (lf 61029942616135) (lf 61029942616135)) (node (lf 3424599) (lf 828759099599880230) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1368199) (lf 981879286095626284) (lf 8560289158177139441734) (lf 1368199)) (node (lf 103915460059301) (lf 100062403919926) (lf 103915460059301) (lf 103915460059301)) (node (lf 13624713357) (lf 1103473178908606496) (lf 13624713357) (lf 13624713357)) (node (lf 2007267) (lf 5682272796012252938260) (lf 2007267) (lf 2007267))) (node (node (lf 10403094675) (lf 1116994970222805003) (lf 10403094675) (lf 10403094675)) (node (lf 20669825044) (lf 1116994970223165498) (lf 20669825044) (lf 20669825044)) (node (lf 103367511405016791359471638) (lf 1103500668712976446) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3383707) (lf 747680006884605974) (lf 3383707) (lf 3383707))) (node (node (lf 1279072873453092876) (lf 136348502523990) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 11732417495893667069982) (lf 9150639012831959007304) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 14967070879) (lf 999887084514967560) (lf 14967070879) (lf 14967070879)) (node (lf 3391803) (lf 891800692518862880) (lf 3391803) (lf 3391803))) (node (node (lf 94569074278532) (lf 9150449846254446313516) (lf 94569074278532) (lf 94569074278532)) (node (lf 15369543875) (lf 16443179016) (lf 15369543875) (lf 15369543875)) (node (lf 7047274569) (lf 1044953867785797640) (lf 7047274569) (lf 7047274569)) (node (lf 3514795) (lf 891803991053746214) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9731940485) (lf 100061195714567) (lf 9731940485) (lf 9731940485)) (node (lf 7449485359) (lf 1026920777444524086) (lf 7449485359) (lf 7449485359)) (node (lf 7449731147) (lf 1103478676735262756) (lf 7449731147) (lf 7449731147)) (node (lf 7986798679) (lf 828750302298767380) (lf 7986798679) (lf 7986798679))) (node (node (lf 47832447049751) (lf 1116998269764829248) (lf 47832447049751) (lf 47832447049751)) (node (lf 135802102669479) (lf 1116998268757901376) (lf 135802102669479) (lf 135802102669479)) (node (lf 16711885001) (lf 134705744511056) (lf 16711885001) (lf 16711885001)) (node (lf 3326223) (lf 6272631660065350516762) (lf 3326223) (lf 3326223))) (node (node (lf 14966595743) (lf 123154362843232) (lf 14966595743) (lf 14966595743)) (node (lf 12819292335) (lf 1053967664244621396) (lf 12819292335) (lf 12819292335)) (node (lf 1013431976714764448) (lf 101166210138120) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3547567) (lf 8781397866791225835556) (lf 3547567) (lf 3547567))) (node (node (lf 7046750245) (lf 1008900880974135340) (lf 7046750245) (lf 7046750245)) (node (lf 113263121064070) (lf 1103475376589717516) (lf 113263121064070) (lf 113263121064070)) (node (lf 58830516477995) (lf 666609716033650700) (lf 58830516477995) (lf 58830516477995)) (node (lf 3457387) (lf 7969876242132420296752) (lf 3457387) (lf 3457387)))))))
set_option maxRecDepth 524288 in
private def p38851 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x50e0398142829301cc0a443fd80c20ff21ffc06107fd428e1e090a2a0d7017c83551db8b2e00ca8ecc25523af1d3c3a1c8090e8545ee1a6826c8e0b1cd440b870502de0164173917a9e7b1e8424e4ea7829e054c79e81211d4d100603084008ed744e43b551d58c5e1b123b7c7d50edd474e35983a08f3f1dcc3cf51d181ae04028e7c56d093147360eb907ea39705ec05a51c9821a03ba841c7330445143603a90828a13143428490848df7158c0cd40978df6025a8e3c4fb0b09450e8a1807ca38b01b48a951c3a2621b8236bc05500de1b5c8d051c180e201dc235519b876a466a8dfc7a1093d46f63c5879b90521e6a8ddc075051a02d28dcc2b7016944de8a3846a8f1b01548dc46f9812e44dc08146f5812e1bd437c8827102e1b843c691b980ca001c1fa445b80ee116a8dbc05f051e02d28dac41d09311c8e391819aa36705bc03591b2a33f01548cf51b381b60b9c8a951b18822126a8d7c03500f946b62e3862aa3570c5408d830c8dfb025c37e91a98faa201431551a7851e19028d2c28d0c8146862398055076a46828d1c055234310441fb46c9812e1b2437a519f800e019237fc6ff012d467602a8102a33717f422551998ad242223c4c6c90f11465e37287a4a32b1bd404b480d905e203432d51938ac6127a8c8c2b50749463e02a803b084601928c6c569093d1db6401876ca24f025c893819aa31708fc15d512f8026025c89786ca8e731f5439c513380ea44ca3c2c8170f091e4e3b98792a287450c04b5189809209848c3c1bb03bd1bde37b8096a113025c24f90890de94616149863ca30745ac1c65181819e0aea8bfc2b504e145f637286eea2f7036c080421f8646087a8bcc53509521524288512380be448a8bbc06d043d45d6153838ca2e703c4270812a8ebf20bc3af457f89c215fa8b8c7ab0ee61bca8b7c0cf04ce0aea8a3c071019e099c8a3516d834e16128b5c81d0ef107c614781f0a2d31a3c8b3c6ad103620bc41651658e9e1cb6404872c8db71b6c3db5123851e448a8b1d0c30ae11f1e41787c6a2c319f434782eb04060e228afc6230c7d207640f881ca2bb1bf404b47b1905e1ec23aec2c105b51b7e1c486df0eb9456e16082d8a2b316248abc5d520fd455616083270eba20e440c868ea2a30b048a84733812e44bc3994731904e1cc2393c8170e4d1c8e39186e5902e1b928a9c057012e44dc084515185b243dc193514f90721d728a6c2d92297445c34746ed90521bb2842c65b0d5a421440551498b4a44a632d91290fc5451e0248084a28b20a439951438dea209c37546d78f26025c36b86fea2831be404b513f902e1e3289ec0db0da144ee89b80968da31b4404b5139902e1c1289bc705102e1be2368c6d10df5449603891248e03209c380471190061c42383c1d717251b463688707020144d60b681008e1b20a43865133837608f2898c8270f1144be41486f6a24f449c390414780e6051a896c09d05751ca638388030e5144ae38088270dc144a641c880a83d301d40f450a180ee42823fdc82f0ff507a614b823a83c3078400d81e8a24f209c37a5125808e0212891c1b903e1448603083b907f920ae00e803103bd1d6e41586ac829701cc0a546dd8dba1d6a88fc1ff05d543de87b875ca23b070c0e28670a23719cc18e869c8db71b6c41151198272056a88bc81b0e9720bc3a546d9903a1b643bc8388a22b1904889c2a107111b2636487a10935444633f83ef09b5443e343910d8ce60c6c34e510b8d0e19cc18c869ca2131dec1c55107a14a00ca36fc6df0ee944162b884a50fb6440e3d984c2a2031dd43aac8390ea943fe27f90e0a1fb17bc31e50fb8f6220bc3ec50f9832e0e2a3a6c74d07161b643bc50f790721d2287ac2db214f1ab4853874ca1e7150c35a50f1857e43be0f682ea901f203c32d50ed8e321ece40f87b28f8b1f1441c8714a1d71a1436050e98f9a1f7c3b250e78f5e439641c87c4a1c7034415d50e18ce617bc34c50df8a22196c3e4881f101d437626d90db8f5e1eee41c87baa1b30d041a182d10471435e8668670a1ab1c64869c81f0e9943461d290cf85720ac405a50cd805a00bc2cd50cb83920a6411c50c9852e08da863c29504711e061eb80130f02209c36350c58a86115c23250c3903a207c3ed45b58cea16d2860c4e5217f129426050bd837a06ec1a250bb86d20d0285cc077090e0f0422d44138826375c2078dd0882742bc6ed84131b9d42de1a58344a16b02740508560a16712340c48560a1630d3435a50af884a10346ea43fb80c20fea000c007000a000423a840d09a20fd408190ad8f1e42ae4018706a1531ab43f390a7903e20c2852c1bd037e19c2851c061090e0fea850c48908b5427e31e86450526427624880b4a1371514235509982fe158284bca0706962b0a84ac47309391f4641387d0a12715142375091813602a40d5469f8ce61a7a847c6730d0a1a72846c0af0355422e24c87892113209c3d050878d5a0e24416882f0eed421641c882aa1070a6411d5081838208da83fc68f0b4a41f640d87e5905e1f9283dc5450d6941e629a8510a0ef03b40a250758bce13d434950738cfa1a42838c69120df193416c506d8d4a0b1c1a98324a0d7070414a81f8a0d314d435185490952143a833d06709d613b4574506795ca13d4580506583da0842216c3ef0859) (ReplayFast.packedGroup 6 0x1b494a88d3253a264c30e8621134e21ac31786bf0d82151c1a883290eca1c743e692730a2623e44b790b108ae197c309529da52a234c30286ab00d601b433a928710d642c447c82c124e60cac94cd14f0e294a1e30286ab24da01ac037806d0c3e269c2c8862f0c261afc94386c0a52b18149369295132619d435a834b10d6187c4d385910c5e185419786c0a52b181430e8621134e21ac317834b045e1ad432f8614a51b08bc30a52878a8e0d4422b832912de1d943e685128c0b14f494389a70d4249b4037806d0d5a1d6c38f87670ff2181431186c1252249d447c5287a51a4a1c47c929511a64a6435a8673127e26bc27892730e321c7c40e929b8d5a191c348529980d201b493a834b0e3621ac3a181d304a94a5e2c885b6a52b1a94035806d0eb60b048a7832aa527459c346529180d601b41a8832906d2234a947c22f067d4a3694388f924e61c7c2a1896f0d461ab2943d26d250e234c945c36925054a2615a8640a50f1a94936806b00da47c4194928586a24a0e31786c0a5030b04195527f837608e293ec06f00da49a293dc81d0ff949e68b38690a4ef063c1d2526d92b21a144d784eb0d12228493688f920e6206c38b92758a7a49ce035806924e3065c0ae526d92b21a144d784eb0d1219dc32e88a112b249b446983490d6a14cc49f84a524df1a4440d87b101ee130a936c06b00da0b1c195876124d72074348526780de01b4311862f24cd49a62c58606a4cf18144d35265894e1452931c071019a02d2930c01903bd497e3598464a4bb150c297525b877210c41fd52598b961eb63fa87aca4af0c8c1b0525588b60eec8495253809a0792928c67503c9470e01d840b07ee3ffe8e180649ffb3ffc80184211ff93ffe20584151ffd493e03985590aaa02d4926c0210289492e0c080e5028549262929076a48f13ec2c152458ce24294019859303cd490e0b982e70201490606f923f82f2050a91ec0bf007e01f291dc143028e03b429451db8b32476a91cc5030ac148de0178400878b1a2435f43c3878a0f0c338508380da0a0c1919082a46b15142325233a3d60c92918c39d0d6948be31a86bea45b0a440688397057548ae253850ea45311dc3cc522787321ad2912c42700ca488e37487ab093d48868808388a43f18e435f521d8b2216d290dc18705220e4c17c8382a43318bc30b52178a6a204290ac2930575472e02e91ca8de31ce43788814a42711e43cc521183160e0a907c2690d690d9e1b380b4a13b062c84e520d875a0fd2905c6310169482606e8112a40f0ef41f45205891a100284ec29f2139480e24683fea403164430c51ff891a0fea8fec2c1064947ee01881e4a3f30b643a591f78eee0e228fac43307f547ce13586b4a3e3453c3ad51ef8ce61ad28f6c4d7021147ae3b3865aa3d31f5431451b5a36a0e0a8f3c3b90801479685281e6a3c7123c8f0c3b907f5477e0618427215d474636a8748a36b0a7c35f51b3891e02d20dfc1df037e18628d8c3b908660fa28d7c049019a09ac04251a38b660fa28cec4db0f831f04405519b884e46562b684a0a31b0ee41f451558d5a1df41c543bf8a8a06aa1dec3bf077a19c28a8c1710f31450e8959134a15f11e424d50798eaa1d223b4d1450ed10c2e1858669062520e60349142906f19f48aa4835819646c236bc47b0dad087e036821e906703148da483188ee4632417c06f233520a614391b28827174c209482782ce474240fc1672339205e23a91a2902b01a48d7480f8d4a4542404c04d03bd201e21390ae80cb015403246098d421822302c6a10c09181e35086068c071a8430146018d42180228bc6a30a2d144e35185128a1f1a8c287407d80d201f2110c06d044104ee035813a87ef016c1fb444780de111a1fac05b07e90fe602d83f883df01640f7410980ae0422081c0570205041602b8104820f015c083410180ae0402222c06f088911260378448844701b4111444b80de112a192c6a50649145635185148a231a8c28848058d4641e2195c6a506550ca63528328864f1a941934803903e203a3f9c81f0fe51efe40f87be8eb3207c3ac47e7903e1f9a3efc82f10291cfe417873e8e2f20bc38b46cd902e1b323ccc82723291b1e41386c68eff209c3cc477d8efe1df23b3c77f0ecd1d4e3bf87528e8f1dfc3a3472f8efe1cba38fc77f0e3d1f763ef87dc8f9b1f7c3e647c18fbe1f023dbc7df0f6d1e5e3ef87968e3b1f7c38e47ff90121ffa3fac8090fe91fa640487e88dab20e436a47f990721fe23f7c8390fdd1dce3b988068f571dcc3d547878ee61e1a3eac7d5100912b640184ac8f87200c3e1472590061c92365c8290d951e0e41487828d5b20dc356482d906a1ab240ac82d0d59204e41986ac902320c4356465b902a196a405c8130cb51eb6408865a8dab202c32d44ad8f5a12b2009c6d500251b4e36980128d9f1b3c00946cd8d9a004a365c6cb00251b1e3638012a3bb0a5c3178369047944d606d8057226907c602f81f0a2f31a8c8bc50cb80ea432a863c075218d432603a90c88b6f19d42db41f980be07e20fac05f03e907ce02f81f283ef017c0fb423d80ea08f211bc075046d08e603a8238847701d411d508180ea420234cc6730d31044e02e8112810b01c404245bb8cea16ea2dcc6750b711a6e339869a8d3b19cc34e507780e641da0a2c0730289)) (q (ReplayFast.packedGroup 6 0x3ca2626c077002e01d401480730d6a198432f931b24a214bc30c8c4d12e6074c10c8c7c989b01c4039813917ee304c0ab8c4c9daf3e1476b82e71ed94d0625384c2a6674cc447088ab266604e44bc93410a6615044c7894b058e03dc16d87510f6e4acc4b1534191c24cc4999813912f222ac163807700e614b44b1894b0a7e03dc16d87510f6e4acc2aa898ea67f130c99ec2db26771d4c3dc53399c26091c789533780e201d40398e0f1dfe090c7805333a66e4ccc0e9880ea66f4ccc45580a5005201cc99b81f903a63b3a99bc23f266b005c01481dea66721c48bfd17f26553b46038807504e53b3e77e82e71da1397e99682e71cbe3b3c0ab8e08a663028c0138112a65f151c288532d80e201cc7758e6b02ae38428f8c6a523e20caa995c34d00e2005c03a80292162494413953298ffe1d8a776c8130fd2168a736c07100ea01cc7098eed02ae39b2993c273264b005c01481e4a23f447c3015323a63e1a3a8bfc6b300e201d48bf5309827225ca7a4c07700ea486278cc6a52611393e7278f189ce301c40398e2b9c5639c2740c67d264538ae7a48e8102a638aa778c75f0ead39c67388ef0a6470bb4990c691263f1b74412531980ee01d430f86212632229298ec2c121e94c6e013801701f145f601a806522fa205298cd20111394c5e36d84c29c3b055c0a68e1ca207440c4085315a54a1302989c62f0c814c46346881b0fca1f7c32785a49ce339c40ab8e189e9305340a78df69c63054c7184e4f9c9e053c7a4530f852a07040f9530d851e4c02985c6490caa136a126c74b0fbe093416f53098c3e08643ad9307a29e0c92982c1c7039219c2981d06909d615243e387d90ae14c060dc81f28d8f01640d786c6a3eb0ee48fa52ff81a20e7c15d52fd8b8e0fe297dc0db0df14be6037847d0f3141461068fd49f1f159c2b68dd89ebb030c0628f8e9eb73d6c2b2856d1eb93d6e82885691eb54bde0c1833b02854bd606892f382fa02d2978c0d102fe02d2977d2ed1f5610a47d752ed891e0ffa975c28d0c2608e2974c28d04b24b9e0dd8236a5cb05f41488397070541c63bb87790e96207483852e3a0fa1a3a970c58b0b514b7e96880b500e60d127ffcfff07e94b763cf8012a5b70a441c152d985220aea96bd19709354b563ee882ca5a717f431452d180ea0a5c05a52cf853607e2966c0d701b637a2965c57703554b2636586e28df3015c37c52c78b660792962c05100654b0e159834d2583020413852bf83020394089513b82ce44ec08352bd83060cec14b8382a577434c3bc52b986c60b2c19f52b78fd24ad62c485a4a567129427184c2a5631fbc3f151498b124522957c6870bd21a6a956c7e70ff94aae34c86650b6d4aa63dc92a7857e1d4c16c52a58f6e20b2951c5350ae149f630e927ca4cf17ac2da51b981a215f40bf909e935f204c3ff86068e7b1fe439e49a78ec2434c3ae4981845e42da4b7c5470a552566270857c8c0b139c30284c291f3164430948d38a86115c29448a18e3a20b2435c7d90add1f2e2ca80328c0b1edc41186908aff49942538517a2061f22289c81b0d210ca62ca85930065094e2bf89a70a262604129896f0a82155428b87cf0ece01ac036860524ce14ac35f86c50cba0d4435a832911f115fe289898104a625bc2a085550a2e1f3c3b3806b00da18148ea862f0a560d4435f83290cca234c19d861484a7144c4c082530c5e269c2a2926684a7144c4c0857f12b215642ad85170f961d0c421806700d201b431e8641054222844c9825310d5264e15791b89143210c03385170f92207445089af0bd243ac4c982910c4202d415b886a9143174c33d868e8aff144c4c085450afe18bc93389a68aff145c3e7871f0f922074289898100d601a435f86890d0a22844d7853902ba41cc0c7857ea4cf145c3e587ff0f9e1d9c035806f00da188c93386090c3e187432b886b13260cac33a88d3106f0d2c35a46058a2e1f2c3ff87cf0ece01ac03686610cce1ad436186bf06a218bc9338329134e187c469834b10d5145e28989810a2e20dc33386bf0c6a18dc36186051086019c2c092a182fa069405a52658a6e499249fc637016920de28989810c0a145c49f853f00d601a42c0857d031e1384950815d106e1c64361881d0d121a144509073135d4a8628989810a2e01ac034865d0cea1afc4c9862f02ba269c38d861d0ffe49f241bc3510a2626043028517127e14fc41b896f0a5601ac034806d0d6a0574198871511a6453c194529f8cf61a4494ed16b07154a560c785808a2f01ac03785470aaa25bc4ac84a90a2d4a4607b815ea50f0cc435a527389ce49e288fc7ff102523e619888d2906f01ac037929e8c0b01ac03785330a824a82289c6050d564a5494887650f9a01a438e806b02ba063c93988f90ec21d64869929d13261acc353851306a20da41b788d311424a1c163886b056a0ea418e89af106e0b6433e911ea54325bc94fd265127d4a4630286ab252223e4939871d0ef61c5487281970a2649b61a8838a8a274a5430286ab24da01ac03786c30a8e144a948d2950c0a1aac936806b00de4a443618547253e1c5487285138a26150c4b7529f8d5601ac034815f01ee24fa94ed2950c0a1aac936806b00de18744d385430c5e25bc49f86c124ca1f3c38f876724e64a4447c52958c0a1aac936806b00de) (q (ReplayFast.packedGroup 6 0x21ae43581ed10fa224c443933711014d260fe8dda90d725fc49e889f11ee14ec15f856f0fb21f6c3f0874b0f7e1df416c81fb0712255c252868305ce1372189d3490d0a1a6c2f4933f004a00541f4934d0626247c49e899107a236ac0fe8f968627009400a83e903da21ac189534d80c2222e6d681fd1f3121ae2e3888a8627017c02e886b062621f2445c06100be017444583ef0d7a0c4c443486b80be01744858905122a247c48c867f094a14ec0f6858910fa0de418888b1057a1a94406886aa693017c7e7533f802a008c0f247c18cfe1f0488853378a761294888856f0f761f5a999c5e903c94cc602f805d06de0c2a3c6c6e70f1e10443c641cb8cd619bc0e5531985964c461a58340a6130eb420383f4a5ab123c1fd52b98d121b028f8c50b0275437e0668084a02f0f243384fef850207ba7d3c0e902251cee110873b0ee6189a719ce330c4d3db694e86929e531ecc3bc4f1583521602789c8131e0f1ffc3004ee3a4aa426a73fc7f90e9139be1a492b89cdb206c3f285a29cab14e435182c70272437a0aec7c502b9391e1a486b49c6f19e4346499b87a226262c585a292fb192c326933e91b71a241b786c2919f193434745a982fa4b4225dc655097616a21f2c45708d90f761ee83e5006522fe31081d511770a9c12b488ba02e36dc20590228e5f1fb4397821090ef3eec7e685fd1fad21b60f68fd4909b45fc03d438f9022434c16c407b80f60e3c4708877109a38dc4ae88c9117e21b440d87df0d423d2446d486d8a7622ea424c4f50a7a49e21c7c07b109a21dc1c780170052222c342869b11aa17a446781e303aa07b47b8407b92ba01ea0dfc6810b1a421203dc07b1092252c4c7853b10e206fc03b807108d6150c4bc813910da3d244da48498d0a0e3c424869b00ee01c401580170bd2225e1f4846891170294442c02903f1119e2a1807700e2221421b8466910b01dc038802b002e17a41f4846c909317bc34d41bf8d4a212498c81bf112e221429d882d0f6e222c07b92b291234b542b841bf80f622ac1c78891027206fc4244891871e01dc03988910a8214bc33385f789fa1a7203dc07b0bee225c4aec545238106fe03b8071002e01d40398f151c2e086412288a5037e3c0a2fbd1c10bee01ec2a28533058e19f4352807700ea24d42a18969094e04e44368989240218644be85870c424212436c2c70c3e3ca2432c80b10af1edc26045738f6e202a03dc857110a215c29e85f70d4a0e3c998807b0c421f7c40d907309d624b21acc5610d8901ee33e853d0d4a01dc038806700ea01cc432882d0fbe1f7440d869109d601ec4ae920112a901ee163853d04323c6478a8ee31c8e3fbc1ac835700f6053c97d847308fa15ca432c07700ea187c43292011289215e2fb838f10ad21967a4899a90af14f427888570f6e1a940388027002e03dc07c84c30c961a446fa824d1035217e31183510d81215e3528823105a41cc98c45f7871e212442b853f058e19f43528071004e005c03985f710ca03e407b81a710bb39fc737814f1be917e62a08e6c8bef01dc03a84f10d22206c3ef885d101a161c30c886d0bee17e47f7485d80ee01cc25184a724ba217a1c7c31d26660e3c72a917f10920b1c33e88571e0e139c42e4f0781ee3c1616d8eff8ea620943484ed78c461b02767c071002e01d401481e504e539c6038807504e139862d28e5f8fd21d3a72ac38f22fe2132404c2bf05b50e3e18e933326620294014880910ee07e471b867d00ee01d41c788c90a7a22fc40d87df0d42236c90088bb119e13c42f181d5262122fe83984eb117d38de03b80750c3e188446d9201119d0e3e98d88bb071e38da725c5410d6938de83d8017005249440e980f7182d0e3e11f801700520e3c1cd81df1ce2074c07b8e6105ce3a32719c7d522b93866869915a9a8f39e40a78dec989b076483f4809901200a411f801703be074c052802903f208fc03a8f6d189a3e041008d64989b01cc03a8eff014a4bfc719489d85421902404cc4d26620c7499980a5005207e411f807700e2005c03a821910120e4c97f8d472402185c0f1863b113a0c8c70c8e278bba178c4ca4e199caa09147d3489d847e00a400b81e3014a07e403880731c3222742f181d51e0d386670482451d9e3c12704ce091c220b9c70c4d47914a389c98d807100e6397c738480984323134052802903f208fc03b801700ea351c71b91f1266e078c4049201114a4cb40f689a89c6f08647a48e278a864c226a3c23f00e2005c01483951a8e0c8c72581df1c6d351e11f80170052389a626d331002e00a4626839f1dae351c8f8933724a24d226a3c0a5005207e403a80731e123c4c1008d469daf069c76b534b83fa07ec6c94e4b848a0904725534987361ad276bc395073e029401481f9047e01c400b81df26923b5c19181d31c6d4d263528897263214f40e99347a14e456a76bc23f002e00a40ef807503a63b5a9a2c6750d694d0e40d93398e96456a713d1f103be4cda626cc4d00e201d403983992686389c99c91f180e201cc12282411c29389e1c7931b23e2389a9a1c38f073208fc00b802903be4cdc719931b23e30c8c7384e379c6e090c7c44f29843247c273ec58b0b4939b603b80730aaa14b2713c0751cda389c0a781531cf9389e736807100ea37c40a68e269c6701c403a8e33029e) (ReplayFast.packedGroup 6 0x59c0c98dc110871af431e419380a60b9c14386d103260fbc42146fd81fa1bf42028411081a371c20185009a270ed422246fd880603f428086fc9a1305b497d4d078152493237ec025002a100c1f485b30822103c2068493092a03f46ee8d7300be362c02e8d3d1a0e342435e935f127a210c4d686fd0d26059c41187dd25dd342602f8d8b0d8218ec0fd8da28dfb017c6c580531bc24d7c14486fc9a0f017c6c5805d1a7a1a2435b86bb26be4df46df49a5903621663a582d8907b075c8ad46958b563454681814f1a2516ae2d58d0902a635022d5c157029a341a1f8c1d90c4216aa0e7d0910251064e41f86f881fb064c9aa81cf0d2e03f42018061004a00541f893871b590fc62018025002a10442029382841f4dfc6d64199894a3b8488840fda6aa06644d281cf0bde242c3418905094a138448a869721b620f40c9806100be01740298025002a17a442c891907d207b42c48fcb1afe3b7464d8fc907e2031407e880b00760b2496480648333073c2f7805d26aa073c34b869500be0c4415e830b06a2066427088e3122a241448590db0ea21dec02e82db041e0e2a977c53b0ae134fe030805d1a7e103c69c52b780c235842078d58839f06640e7936706364adc43c88eb25de23da95bc193039e4da405680a926aa15849b3831b024e04940cc92b7129a25fc9ac934ea5df07b49a752b78a8619cc35a80ab01364adc15d8644871f0afc0e9861f071d4ade05580a906960e0c875864500420d2c054814300c2099413492b7081e10a46a68d0f02a6348a95bd2b7032e358295bc40300c2017c20892ef03fa3f8a8c7c2bf0c3e06fa0e7c1cf26cd436e29d805d0f6e1f749598571041f03c40c78128839f06649aa84e1032613fc18d88e3122a241443e890b0a760afc25281cf266e0b643a887b70fba13042b8874901920afc16c874f0e5a1a0c41e80530eaa1eec26d84dd08ea03fc48f81ed05d60d541c3879920ca083c370918e839f24142528683057e14ec41e84e100a60f3426087af0f721ec442c87550f761d4c3ec81ed09b6137416c82db0ae20bac23a83f101fe03f402081cf01920d548974199863a06649b349a589fe21f242cc4ff123d06662f4819890a700ec03283d90f061b8a0ccd355033203c427f90db09c2214c48c899112a64e0449b485383324d5409180f109fe436c2e984e110a62414485891f0a76372425284c310a21ed431081d5256d214e0cc9355024603c40c984ff21b6009400a83e90ba601840118859127a24a41f78dc903c6214c0ea8fa9083a35b242cd35509c214ec1e884c90f6a1ebc3f487bb1b9226942c485a30c422164882c4a5222126964ab88690c4226926e4c34d056a0ea24d2d35509c2129488883d1032602b405485a313364c2c4d28411218a15846e450dba6aa138448a893312f60f444a6897f094a444486d84c483334d5427f81990326009400a910526f234829c0c53b094a444486d92b2a20b06649aa84e100ba245448281290a76242c0c7910483334d549c0938909fe064c0308025002a4cc42f483e926fe06629c4d35509fe064c030805f1f9610449c25387882210742f483e920214e069aa84ff27024e1607b8904a703009400a938127074de46d55381832601842028dac9a4301846908411083a3ada690c0611a461014690537f88221074808537d85ce227a9bdc68706321a6a9b4c06120b6417c2148dd2a6cf1a1434d505b8822103c6f14ddd80c23774208905aa6ab4d540c9908f0d0a0c6c34c806100be0054011936926ce10447f085e903fa07947d6536780be00540118d8b0bd207949b38d72a6d317a402f8015004607949b48f7921c2075c48c5373863a423a9aad10f00c24dac9aa51f9857e47e29aad35503260184012801526e60664206842708320fa46e1537380c217a44038198a6ab4dcc9aa53798bd20fa29bbc4d11da9470e1d691c2a6eb075c479535580c24d549b5c5ef087d4d86030805f1b0a4d5e7b982071f814d560c989051dbf018402f840d084e36120c9c19326ae1a1418d936126d61a14870806100be01746c48edf26aa3f7a9b8d37126e94dce9b7937326eb2454272894ca6e74dbc9b8c4e309de242a9b7c68521c14db68e882d8a6d74da49ac84e926a54da68708198a6cf075c44cc89903da26429b0c19326c14d960fd81fd1b454d8e72f82d8a6c3017c7f2801500461a1434c85e903ca3ec40fe8dd6a6bf01846f085c71ba14d761a88314a6b724f40f68880a6b3224c0f6897ea6af064c8475355882a1344485535392ae07b4443410983de1ca40844f6b8a661ad26d2c1fb1b493d061a890ea9abf3d046af82051ed54d4612c82baa69b0da41a483a4a04f4cec3ae4f7780be01741bc82cb06293b8686d84c09d5b3ddc1028d7090d7017c6bf8fbf040e3dc2189c20103fa3e1a0ccc87d03da247a0c9c4e109fe064c1899026832713fc2708697063a0c6c092812710d6017c0c9891f12fe24f44ab889f0a761294341856f0fb21f6c3d887bf0982136c204840b1b1d064e030805f00ba4d34485894d107e24a444388eb0bbe14ec34082bf1e863b847f18ead0ade06640c980d707da1f6c37c875906aa0baa9a6d34f122a241429d934d0add4d3e030805f0bbe0fbc7f1534d894a1f643ed874b0f621efc2609111079a21f415f82d9266f07340eb85bb1231)))) (q (q (ReplayFast.packedGroup 6 0x6dc3cb8dd1099e13b46e985450b0a20fc6928dbb1a5a353468381430a4e0d2c042909a9a5b018402e8d3901ae017c6c292430e064514143809b002a054c68791af010a098c6b6823f1b2e06bc10f4d258736018405580a91082353469283830aaa0c6c4ba813911b93496030809b002a0d2c04281531a1d210605480211081348e030805d1a7202a4010817302da36ec6a688418662050a41fc06117ca41ea3cbc19300c236b40db812700c235645f285450d6a055c68780a9013601840108015029a4e240424495802a008c8f981de836f01846e781931b5a017469c81b71ba2049c6ac84950ad211dc064816701ae017c6c2884100a625fc9ac82e103d61b4224ac06100ba34e40db8494885f1a343cb842e836f133c27484ed01fa262a0c9c1b70326018441f8d3f1b5920fe0c981b7107d34866ab8d5b080a356241fcd3d107d124e13d84928813103c204483f9a42349a249c2811b2506de41f841d036e124c030901b024a3af2688c24700f920fe0308193036e404424981251d6d06de208819300c24adc2498193081610440928eb8832720fc2498125036e064c6918481107e100c9be849300be017469384171d92399475481751a2237fc2318d1504023ac268ac0ab0136489c90782ba9a23100c9be8035017234447588d15244e017c75480ab0136014c15d863b047e3b2c14488389a2b02a40108543024e0514742814f1ce9344602f82011d5106de6918411107e103c24981930902398c69681b700ba34440ba8053024e3454064849d0f424be43cc8d2500d2117c6814e63892620fc6918411032615a40938d149a4720fc249819300c23acc75e8d230ad2049c7414d2380c2348c2148ec11d4a0174731817508ee03140298eb526d13a9602f80611d4a09ec1448eaf0c763b0a75ac06100d201bc6fd845f1d753ace41f8d3d824a124a69bc75305bd259668e8eb308223ad241fc40300be259441f8db11f9e105c81491a303fa3e7241fc19312ca20fc2498547082234740918d550ad2160402e93931a6d2596030924d1d6520fe249819300c215142a1845d1a0e34f441f8eb32036406478d850b024625942b48f4c9a7b150c683845d0a8a36c468e8daf1a96142c09189650ad2355241fc0150042104407c8eb48b0719ec34844938326151c0308023204a124c2c181211a7a3e3c37e84c51dce415420e883f208d3b9e201806100ba4dc42138ee7099e24a269ec5470b0604842018d3d26e213344944d3da722017c0118d3d081610449af45838242160a9cbc20120014e2e3478ec5a22e0b6a75fcea502423cea249c06109263b1475f84271d793b1620a84111d89124e03084931a451b6e36d86fca04b01849c59397082a10448125397a03a109c80d539180c24e3c2099391081a376a9caccef083a33929c7c415271d34f602e8d5d1bae34f42b4939389ae25327c7c54700c201746ac8dd11f1e34e4267894ca72301842098ddea71f104420b9060a71b0a841009360a71701846d68db3081a36c29c4cd4d270f0d2c0a153838d0a1a629c0d14b10114df601280150cea0fa29b4c7991e793dde3448f76a6834c2c2e453378a6e4d020c9d24d03253bfe77f875c9dbf3d3c2088f4c9a833d5c2088f589a7f36ac2028db09a5f10448254d2b9ba2411c20e90549a53206c68fc74b101120fe9b486db83fa1b6a37ec06100be3f8476f8fde8db73eb42138faa898b1314213842920b9131682a842b20b1064e0c980611a463af42148ec11a42017c7528403234607f474a41938326104420b8ec90326102c2088eb9266e1bf474b41b780be3464144827b1a5e18ec68d41b5836e06d436a41939a3a064c68a8127092734a42068d268327017c68c8d2b00ba34440c7812b09c2064c27e8d27081e10142628d2f0b8e124a262c05d031e04ac69380c9080a103c23a84fd09c2344426283ef0925131602f8d1900ba3444029883f1a821af468f4493935a24f44ab84d509b2131436d868c8327064c4a683ef12fd064e2b18193092634fc69353798f1e44fc85591410012040a69fc5631a7d4d563a7872d042510262048dc4a69f162c30e85a49a7f124c69f4da59b4a363a3cbc79710454b260cb88fe9a7f064c07e92c91a7e375a964c193024a36c2249d2c9269e0494249534fa6aa1054205934f2592064c02f802326bf412c9af93698b66494a9afcfb103fa3f929aac0fd1a7e064c9af534fa592124c0c9934f26aa0494215935f80c241529aac0fd1a7e0184092905ca69f105424992c9024a105c0c99060a593064c964934f082e3b229a7d2c900c2017c75282051d814b260c980611d7a064c964533780be07f475452c98806102c75c805f1d52468c0fe8e968927064c75a84930246064c81280fd1a7d124e02e8493025d4ade80d90138816404a8d1c025002a468a926c021002a03e286dc05f1f9607f47cc86fd8b664cfa0c9c40301fa064c37e850121b53bce29481449c37386c77981531c59386e0ab814d1c35436e20e8429084e100c030805f004a005482e90471fc20fa42d981fd1f593b86231920e9bc3115c3094ddd84d20aea6a0c2e7050e44ea37ec0fd0dfa34fe27a84e912bd1bf60c98061092b100c07e85011ba1124e20180fd0a01064e208840f0926125437e93691b6a103c02f84111b1e34fc2068ddf024a049c69692b701ae) (q (ReplayFast.packedGroup 6 0x69c2c0518b8a86113c8c5912b0b0205e40a1802d004208f48dd8ec6a6af05e405a5329a1a6202297fc6a1209a20444d78b7521a6195c97ec0f705b54bee2ed8bb6a277015c89d49af8d4226ba97ac4f109c6257a970c4c926760b7a965c19312094ade07b916721da13228b3c19702b544668c5912b22ce4462959cb6309d22cba92bc2990c7d493e07b81971829483e0e082950479459e00d8019047a02bc0a1512b813e027411e802d028544668b3854308de462c227912b0cea0f8435a834d2231482634286c2a3e3037c07c51a789de13c42718b40a23301dc88c924b0d8a1b0c34282990d1208f4280802d01f20c7c096512b80ee113c88c91670a8611bc8c5924b08a60fa4895834d04b6468c3628299047a00b432280f9086e04aa8d1c1790355462e2a1834b06763d628b3c543089e02048b35173a65218228b3c263225701dc88c8f599eb21ad2638cc710aca15b46395119852e4bdc0c180210169436e9a28936a09b1a8430e904ca197130c863c65905b541362c589ae9eb7459c3494f598cba1b0a763c2990c813a262708ec70aca15b47ad84bf1d113b1e763904d0ace3d62638cc710ad2340285dc31f19a93b1e25f8ec70ace3a12841c16f21053abe0628eae9b2f17546cb478d818a1e32436c5dd10d942061419256a0ab06149274ed3891e48da41ac47910691b5e06286d69d8719b47694e3181a23b0a688c67b1c6100f601e8d108813105c204504982e247c24cdc61d13350f962a183e4a08f120c97e502982fe4b2a812c29125e9087e141821e90630324418482f88f620ba764c1c31d913aa60288ea89cdb11cc7365019830a348a70fc0cf1c3d404630e92e0a00714ec959482780ae209a40ac0b9102940061a490ba9fdf06149244f8f8c1a432a7c6c29521013d5e035806d2501367e2488299016935be6cf8d6f04023e326cfc1fb03fa367a7aac48d24b53d1e334833e84ab076412a4f45903a1a3a79dc2cb06193cbe1b792b89e430d4495c4f178bb2075431092b49df30a3c0fb4ee7805a00640f246f58dea000c0068ffe9da70d041a3834b21953b2e0fb829d234d3b2617981f49d870e7c0d54ebd837207d275dc66f06213ae689580649d6f48240984eb583663fba759c04d01f138c627384a509bd1dbe3b78e311df1131620886da882713142094807898a376c4038dde9d6303dc59744c5a71e1312757c427239d3aa612c85b303c706ec0f14ea58a724462736c3af088939960e090c689274d5c10084929cc7011420d859f07b10f161e283829caf165c22a86129c9b393457b84e71635393627184eb15fd38e6117826c9c5b0a3c0f94e1f84ba377602580849b9b01ac06d816d225d365e33c85891cda1a3a6c9cd93126613ac4944d9389e2139c4a64d57857e42126a6c5890baa1a3c40d87e5101a1a9c2d14d3f8a6e129c2604d3d8f621f642ba4d2d8db21a4a691c527028934560ef85b8836f19cc2804193832606dc07b892907de24f2420c4b30ce11dbe0ab814d1c3d1c262a285848dfb199c3378314877f0174096435b82ea135c08141b780c206dc1ad83bf26fe406a1dfc1b700c20d6c1df90210852406a378ce4702850efe030835b21b606da1adc35b036e01841df86f10dfa400c21390008dfb1bc40db82010df91bc6093835a892b05d408043bf8806018424a83be8db71b6c20e842320b11b6e822842920910efe1cf806101560efc35a92ff04ca049c36d43bf8152026c1df4495a6fa4e521adc1b70326018424a8f4d10823d1c1ad806118da34542318f57083a3d7a1adc0611c5a017476980d700be3cec05580a90136008470d81430642348c7aa8173050e0b9c921870903fa1dbc797835b070a0aec11f82590de23d12691c0210152050c19080ab013601841c992f71e8a462c378c05f00c23cec0d9828101721bc48bb4841836e1254030805f04023cea24ac1b70326018402f8157092a3f7c72b8841228e07f47d5484180c2017c9cb8fde907f118c35a4495832602a401081b7083a20fc0a28157092a01844208c0521e5315e2a1846a908312540db8841015200840a2854300c2117c9ca86b4908302a401081450a86100c232937d0d6920fe0a6806100be315c70d8f0d1e363c842318d1504023c5a24acd2d1a46064c0308e1b0d661ac40db8495107e489c4204d23836e018402f8d0f1a46390c69e82011c9934f602f80611c861acc35880ab0136489c15d81fd04ca38e2696c19301e2349602e81289a47055c0c94d0f8152026c0108015270e0212683d33b21812106055809b1bb920fe9c6806126c2124e0fe8f8a86c3018400a802324a2321a0dbc061032636b40db83611ab2055c687806101360054042823f107e124c6cb483f80c2017469c816701ae040c381914500be36140548021050206cc8bb8321028605346a6449381360054042805f00c23614249825d1ada1e5e0fd8d9c8927026c00a826101090d860308361024e37421b0c0610152026c49484ef097e13cc6e1849306c215140d5831d1315124e02e917286c301845f286b500c2017469c80d700be361405480211a46040c384876f092635340a18841064236ec14382e706c1124e030805d1a72005402f8d85013601ac0a98d0f08be02146e68dcf04c609a42398d9d0926032c97d41b78326018402e8d391b5a02a404d8021002a) (ReplayFast.packedGroup 6 0x4f3c7898937133e48cc4a9524fa1224f947898937249e25ea789c6a10b161874789524fa49e23ca9f2d091128223f49278984a583264c96080b4a73701ac034897112864e6c93253e380d601a4129930f0b8e38429ebc09d27ad4f868769002a7bf096c32053dda22e1a4a9edcb1121f22ea2861c57121861a329ecc17903564f5e0a280a1005e116a9eac34d23dd4f4e3fe87e713114f460c9892491c7064c47153cf8326248a873c0f721cd4f361a58227278648bc361845b06720df41e383c9077619c496f86af010211ba9e1c02527854f2e150838ca307460c34853c989d62d8a934c61d24d14f1e2718b9ea78702b422d425f932619020c6c25f031a4f0a9e2c6a10b1a19e440691dca63b1a9498e535f8a8a4d7a9e1d3b90d8a0a5c11e803108b602c494483c4a773122c14c93b8a783116c1e483bb0b694efe0e481bb0b6d4ef618b830ca7770d3415a831707414ee611e803108b54ede27384f3167d4ed627893b389ce2e5a9d8c2bf23a220229d7c4a70d22206c41287b10f8e1df42619265029a0e2a9d4c30f274b06040728144a73f1a44865c81b0e961ec486553998cb2130a9c9d33b0985439e83490e720054e464d28692a4d71d3440451dd90361a3a7a2cf450ff947369c884f1273e1a42826c19702c12c0e95284c6900f1d2416c418d84be110c8ee818d0916201c2a2845d0c8218f412c85d326062c0a745c4eb09ea2ca2581c2a1042e48bc36286650cee1a241a885b924d62c0c8268e8b239a2eec9198b92a39b4e4c25280f7032e18148e68a82a727299c97fc0f725fd2c0e58193aea4d749ac9c983890ef22074347939117814e4e58c8b27160e12949c953038d0a48ba403c34b0afd104e20988068aff47ac917418d84be01dc22d80250afe06344c9837d27314bfe0cb91cd90124aec1c64b03a5fe41345868a3f160603dc40493ad20d106362bf825f08b60f241e3818d0cea19048e686690d724c420c6c22b04be116c00e81e50319473633883390d8516a61be8f58831b097c22d80250afe0d2c13a846100ee089c04080b5069609d4040818d0b523d620c6d1cd06fa063295bc0cb0d9147361a581871eb115fe12f845b005e0eec1e483c723ba110c099833d067605140bc93a904ba096492a92090b72085c23786af0ce24adc2bf93af209a3a2e5ba8b6d1702065c9818b628aff4adc017801d01f215fa744c61d0b16178c8e6457f8cee085c3628689261e18ec18f857f209a3a2c5db8a7710da2eea2bfd2ff1d1215fa95bc677054200bc00e80f9256e2e1c57e8b7916fe065c2f1916b871a45ac34752b78cee1b143448ef90c760c7c9d892b71d173a2474552b7977a29ec4368bc09d1703dc0cb92b722ce39e4745859f27494ec65938b2310da290a9d7cafd209a2be29d4c25f08b600bc0a2817903020cf400e80f907760f241e391dd04560d2c9d48275275e19d42da85e90ce21a249d15233894a48ca97fd2ff0c3a2c522bfc0f7209a15fc58653afa756116a9d6d0d30f914eae00e81e4a7530cec1a584611eb14e9638c8715103a43949328ba717623a2434853a3863e04a29cdc7c5252147ae32e86b4a3bb08ac1a582b52232116c01791eb0c8247749ccd3110cd21b0a8f5c33b028a05e41d251198916190255ec4a50c092ab675b812e952b4a0487b915a84bf150c88c852b09461984333866b27322a542a1844f08a6110c858920f042e1ad436186bf0802096c12f8351052e188c11e802327364e948268abd0b7216dc1e683e10ba617a455691eb274647f43b1875f0ffe1ddc304858d21f22dda9d1cab1156a2a7455c867f09ea0fbc249842ea3d71a845468aff15f60b048fe867b23d52ab63508aad16d22d9416091fd0cf247ae2c691ea957b1a845598abd27462df29d3c3ef0b914e9655b8b6717061a9416091fd0cfe1d8493588030b122dfc83ac5e90b6d2a5688c8a9520e945ce0dd85b8952b4e642a1852b0cd6199c33084a3089e110c85882170d6a1b0c35f825f06a20a5c311823d00464e6c54a4f2981ee400a54aca950b7216dc1e683e10ba617a4794917309c6139c2728b52a2e713043da87af0f6e1ffc8a788230c1247f4324858d0d1a2b7a794cf2901ee131a794c7b50f5e1ffc8a7860923fa163455f4a95a09a2a5455e8f290d422b3c9d18bb6957b2af45cd91fd0b1a45ca54ac6a116062a5458e93a3858247f42c6867f23d54e862f78644a0eb44649cc854320ea14aa69ec4e301ee065c69e9002a0eb19ac33386610946150c22790750d860a5c11e802327354c1e27c857ca46703dc30250758a8642c410b86b50d86097c1a892330b7216dc1f085e9079a41d407b8605098e2b843d782c1260d41d65838b97167e2e9483a939fa2d643e2919d39f27423ca45698bbd24662ee29d0cb9d158203dc35282c1064a1d843b390d30f661ab416e85a1098d4e7e54c8b07163e2c8c919c6a5058219fc2c49232a73b0f842dc539b8b0206942d453998a8614ac33088368c0b19ec302539789de138c59f526b96f22bf45c38b6721f219ec275926b0ef14e4e27880f709861ee43be875321f220245215391964e2e94794c19701ee0e2c79490029a5334a4839538f8f721d4c4044ec5857e03dc7629072a71b4a74839538987ce07742dc518b8bd60f8421e5119a31644629c3d0d305b54dc640187fca6bf))) (q (ReplayFast.packedGroup 6 0x29840ec9427231f514c3a7473d8a864a1c31193ed08861a849da920923de0cc429584a327e60afca1a861f0e7a2df42c6918ea88b1a1487f54358d4227dc4fc861d0b16463e340918ea7e7110c4de873d14b94ed6221860524f628fa9c9c13f06fa14ac970c6670d8549ee30f873d16fa49ec5c0473d8c3e162c0ec8601255a1cf293dc6a10b1a18043fe87ff103a204c83993f30a7a13842be8b74947f27dc4fe89f90c3a162c9f9927b0c01181653189bd14ba297c2ea861f0b16076433c907e8483150c9fe8f4500ee0904922860527da28fc07b853f276a2a245af92e117494c1e27284a527254b86272944e92b3256434846058a864a1c31193ed088628fc302861f01ee14fc35086ad1022204c3a987b30ffe202430086550b1a130c53484e7150d28fe07b853f0cea1ad42f4920927060cc4270852b0cd616dc2da81cd079a4b82302c0f70a7e28fc40487510ea61edc4129307094a181426184e513dd4c1e503943513c528fe07b853f138e26ec279939e92b320843fa85c884833d142218521048203dc29f854327da28fc4ac868b241247bc198852b0946517ca228b070c42076416f875127de1edc1e8900315de4c1c58c545fa4120d4407b853f28be51840ec946328cb0a9c8fc546394d60b7c3a893ef0f6e0f448018a53260e29eaa30c0f70a7e271450288090ea24fbc3db83d1200627b49838a14a8bf1a9c310945d943a2714a20c589287f1a049d854378b12455e33c915692b303dc29f854312b218840ec93b5178e2a24404874f0ea21d4c9f787e90f6e1ab41e683d1256a19445af85d309861384220495994422564a204a3f81ee150c9f6943f163e2a045e2880924121d2c1a887770716063c0cb85811771090629f8543250e188c9f69437241247bc19683310a56128c1208a3ea31f4dc43004a3f8d423c4c4ec8b1d231e28fa120d3ed01ee14fc7898241285b1a84a168a1913821d242c6943b857e1a0436a4f0797862a0c2c68f07101150de29f8f13286d4a1e36286bf0cce1974943852aa86f1a8407b853f2876286ca1b8a82a8b7409432054598bce2cb23e5c5bb0b6e0f9c3e5545786a2444aa2ac5d30c894f2e9e58640a8a71fa478b53c9a7922dd2a28ce5f05bd46168c28644a48b150c922538fa71e400aa27c4a5289b4e4c404544b86364abaa24c4e709e62ce2922c3e10bd616d4336918b00c219d41f085eb08de16d42dd866b0cca012492254478d0e50ca4d2c9a520e51cf62c5861d202216941e685d308de18f432280790c460a84300873d04ad5116510941f13b950f60ec943ca887399479d5441a81628529ccd0d30f664e6416e543f81ee14fc2a1939f09c213c42be8bb8a87b03dc29f82df25c21d441e6871d08de01e40b049afa19e49da120c6a10a7e187c356871f1022434c07b82df05b6195c4d78217048a0904948908702660d441a3543b81ee14fc4ac94388b3f0b7c16d86590c9a131c2cf868e92b325649cf54398d4203dc29f939f09e229dc50894379012187c853543589e641caa19c31b0d3550c634286bea8531a8478988110c46434c35f868514c650a44fe542f8d0217548b453b581ee14fc9da939f0a822562783cf070e9d50b640489c08a430d2429053f38cf24fcaa15c6230c8150a60ec9427857e0b62a12c4a50985405e1e390169a6f34dc356542389ce2812a10c5e90c79507e1a491eea83b1a6c2f78b54a837139c2788b92a833076416f4d158062007468a541181660284a0854178cc21ad2953d2a70d5950563a982dca8270d2416583630681504615d91189a2b0f241dd8d14a81f13c49fbc0f7273d3d16221834b031a1aac29991ef27da3d642d488370cc2197433a852b0d7e0cec31193f70a7e24dc4a08947110224f42c5867d0baa3d143005401857e5002a06c19722a950263f587ed0ea61edca0482dca76b4ed49cf540b89e24e7a71bc5d51c6d39367268b00a73f25f49cf54098cb2131aa03c5d30c794ffe07b93ff071229ec68f8776a80b19e42ee9380a8070d441c453ff81ee13c44be93fea803073416c53ff89e2065c8c153fd8962050429553fb83ae4ad2290c3691eb21b0c29093f98cd240029fac07904e94fce2ea868ea7df1d443a987b70d5a194426353ed86f24f9634486c2a18f431c26352a5a54a13229ecc0f722054f1e2529102a49f4f1c5dd418d8696063492793ed27ea4fbc2a2846108ba09cc0ee93d927ca02c49f893f3030e116c01783c901f216d42f493a2a7cb06341a5924f27da4fd49f7854508ba1184138827303ba4f640ed82b7278601dc9f293f70356113431e80330bd20b4c85b91f101ca0de49d153d9867e0d0c33682cb05a64f648f885b5028a17a40c093a2a7ef01dc245829f25814fd60c6924f27860d2c03b93ef08c209cc773834b1e8e0df49f28145245e19a41a24f479e8e1b0a9f9c17902fa0d0a9f8c2cb06ee0cfa9f7d3ef069606349f8818327e54fc61a593f1067d4fbe1a5818d27de4fce1a293f18cc620da9f7c34b249e0514017857f08b54fb61a582b504da09c488c846123e6116c331802f216e0cfc0c18144a49f150c9278675106d4fae35093e98b1618749f3d0a90b49269615f89a4a7cb264c960829f0c81493e1a5854323de113c0c68077088616a47ac837b106e0da4330865d0a561afc31192c1002a47c4927857d09f6) (q (ReplayFast.packedGroup 6 0xb4419f5449a8f65124a3c547b96c22dec2768b2ca8f32d4c2728b98a8ef2da42748b34a8eb12242459430a8e70d041a1807505a151c60398075068551be248909885a30b441698032a8cb0d0c1a080750cd251929fcd3f928b951b61b483a2a8d71a8c3508bb4a537209494d5469851a08e2a33c4a914c951961b490d90686518e14c86c0a8c302cc2b0545f867e3e3e7c78670a8bb0da4361469f863a1a7a89ec057227951460e982d8a88742940ef543d8e9a509aa1cc2cb06f20d02a1ac2cb06f20cfaa17c7df285b1ddc1c65429832e4e1c0b054119cde0d8ca2153ff848e0b7a9e6c4db0f7e1f22302c6050c8e194c782507fa0fe206c32b8858a78719349b153b583ae509a9d7c3510db14e6e0eb82dea70f1c6438f90d30d5a194c16d52e39cbe4ad28b3c53d22cd4a9e27584f5167d4a1e254850ea4f7033c04251cd89522e8a8b5c53d0a722eaa8acce65067d44261a28341052e08e2873c4f5167540460cb916a9e8b19b419f4f13a2c61a425d4d07d0d19256634486708f1714f458d4605a4f2204432693868b5301e4849457f8c4614862c6895887ab514480842418e3a44220c6c78b048245640c643c989d62d9a0c6c3d50b5209045b886a316fe15fc29c818d13f6076431083c90a4218121e4cb710d46504422d83c707922ea4302457f87aa16a45bf857f13f618849f68f448c0b4a9c53045a98482181487394610f16439c30283d504824ed46ab84430b52188c90483510d423c4c57c89f70c3e45ce15390868b5350442d450e7a8be1812783cb751e2e27d25d4c67305961a1c33846058f1618125cbd173047128fe25489f08c0b0f54120860515fe45641ea93ed146e2bec2c6867d15f218742ea857f189a2752302c24122b20f54120857f27da181451f85450b024a1c245922f22321b1433b82a106a22e5c8fc8b8103b227f251fd3ed088628fc5b98b8116f6187429a9428947f4fb430284430cfa2e5c311848b0c6e28fc22d861f006208e45d4927a9aaf14e429e8b6a97531a8435985331e8e1f7c78983510eee43e45ba4b978d8a16a41a8848b22322c7e31e82a10ba61b6636c868e96330b2c1a34b118c3a4b8c4c449dd89522da21eac2410f164564783878b27da090485c844313ba482498193c306a2116ca318031005e00741d583bb0afe4e6c0f380f9163e0f5458c8b1121ce2c1a1ead463172e1a8c25380f707aa51725cbca0d14e60764a324b1f975e2ee48738b9c93bb3c1c3c582410afe2e5c2a285810afa063c94384e1091648bc88c863d0cee0a842e98ba913ba50f458f4ba9a2d62884a1e8bc4972f15fc783878b0482518c5cb8b271632277458f8b23162213c431086790d4649e25cbc24127da3c1c2bf9463285a2e5c5e38a89176a28842c486810d46129c3108d56972f09043c58f070afe4f3435993ed08864ffc22d85a9006218dc11c8f4706a250bca3191cd172e2ea427393aea7ff518c9ff53cd84821e2c783857f279a50be33c867b17414f36a16942f08b60eec2d48637006208e400e93ed08de021406793d70c8a174c34788250efa4f341a886c327b719a41a353cda8c647349ed8bbd142a4f3453d542fa8c64fb49ffc48b22321b14150835127fd50b6a318bc5281e2ee29e6c6a30c4250ba783c78b1e0d4f0e12093c30f1709042bf878a9e0f090478393c38a8a15fca33485790ae26224cdc3d11336215e42b87eaa58312945c84f0784823c1c96091598afe4562960c6751c8e14cc120818d0f153c1e9f684430afe3c1c34286bf0c4614fc789853f0d4203dc960861f0eb61ab43fc87530c0220242c68a7ea58303dc50084a528593c1e120857f0f1650449f684430b52188c29f8f1301ee50e4783861f143516a622d83bb00624f0c03b86c50d7e0dec1be8669047202d49eb8641068a033c359846e8aff09049e18077069650d441b857f1eb216a432e837b279a4b023c5c34906d21b147a3848b0c6e1e2c22d50a9a1522622a33c58128224a1a8b9c59522e5518e29b853b1751518668a845b09165082a2fc673106e50d6299818ca613151441b528788b64a1c92a4e998fce1de274bc05107d13a5633c92789d270afc40685128f1700c411c43d58c4207644088e971d2a3a4c74c90d30f6611dc02d83d505ba196416282c309861b2c266878b261150262788a76a76b50449da53f383b24faa9dac54508b649549438580a67b122c31e5287803a437a922c5450af9456668a941108b53d164fd8b7f170629845c381d90d0245624a0d33d0991212625286d48e7b03dc29f9409202114861658e6f06c61a1c18c8e650619090603b8f4508a6113c2a193fd27da148494386230c6e09049c9873d248a21244fd894115fa2e0c5308b3316ce0afc9da9461170d4ed62ed84ed03a64e42424d3ed08864fcc42489d515f62b8c579861f0b1a1a049da4849a7da4fcc35090a300ee4b2c05a94350c3e517c42494618bd248243e5864506a2073415091f890932cc45c2867d10922ddc0d28580a8bf187c221858d0c021ff4a29d0d3289f074ca135435a59619d435a89f913e227842c6868107de25644fe85e924121f2c3228331204a3acc8a385811c363a0c0cb89f492b30fbc2ed84ed12b14fce22189bd14be295c523861f0b1a19fc9dac3ef0c021ff43f985df0b911cf612093ed1e8a1cf44fd8b7f1706) (ReplayFast.packedGroup 6 0x24cc2f5897b10c253ec4bf86790d1e206c3a58985069620f446249858c4655d43178984a3bb24cc8ee862310c20d3415a897f032624542f5897b0b1219e4a7d862f130a55d43f885cb26b20c5c99855758c3a1f943fd92b5189b31349dc51dda5122182626c1cd042e09b2430c97f0326245449985eb12f6162433c94fb10c21884626493392fe19e4a7d893323b9500e15a86449b2f18bc47c494da8064ae2499c193122a24ccab9897a926725344bf868b1b2e4ffc4994d9783262454030843c92671ec41e68d970d5642fc499557380c2462a947c34b251d4d8615081cd03f64d82a5ec6e500c94ffe6c9894709c6262a3c6c4750f1942060b790808c03187430053b98c3a52f26abc53f1aad38e630793b8931318744c440bd869638e201ec0bd007940a606690288bef1a1c18d85f6837f1a840df45098d461422368c0570da14de602b93789fff107401d8064903f1e3420890ab103e00440028ffe9a1301ac684424da7fe092e353824b049a50b29ffc7df10221ddc86993ff0719558e15982ad0169557e2a09562a9d315142c0545b86d20e94159946494e71a1435f829f2411229607b875c8a27229453594e90a8a16042c2855509fa29cc5308a89095219eca2d8512a9d329ac530955f09ca2a24a228a52a8b722943d887c70a8a16042a3855514e614dc69f94990a1d4a862ad8580a1ab43543ae48a5aae62294451945b0d7e1b0c917829f2541516e2ac9573114a228ca74945b0d8153a62a285550ab2156c451863724c653a2ab9c6851512069c5218677031e557c8c182a10c822294451819f2ae3069449f529da53a1a3a49fc635127d55be2278528aadb1564917556b874255a614992f0aacf0dcc1b880b4aacb06a41d255638aaa1602a36c34928d955860cb853d0ae1557e53084e714d55576038807708d9556e03980770a5d55662858d12aaaf04341885449894e131a833d44920cd55562ca81db0b6d4efe9df823ca6bb4d7436c4fb59f6a377c0fe8fe8aaa709cc13a82af0479554631995430c81094610c8250aa9f177457654e78bba2cf273fd4e709ce13cc57246038432546c73f8602aa9b01cc03a8344aa9754f4320553980ee54e2aa4c18b0681551e04c80a505755516146823aaa7b02cca9e5543851a0a4c30a554184320c92a8bc5910b6e545ca9fc0510b6944b6057912caa7b028415d549f8cda06f4a4f553b84322a52930c02d24c154e61dd8032aa3b5474551953789e62ac2a8ec4f12a3954d60f68b768ee30d7431487730ee154ce06b8102aa630ad413a5467a8ce29baa92c2d302255126a2484f52a491d363a682d8879719bc33683caaa5f0c34a96c11f062954ae14d81f2aa53135c68452c188a6119276fcedf1aa927764ee92c116e5549e2e391c2aa4b291c52684f114a9548e01b80649b333664a71552183a60a9c127551f83a60842a8ec4f51539546e0e9915aa0c7129430f9314a0bf417c82d9062aa3318643198236aa2f164430c91870b6d544e1669512aa2b0624097550d863e04340954d99aa1a3662a89c2cf0065544614e81f2aa1f3f447cf81fd1b65543610381fb1afd542e6da8ff99ff208047ea547d821e04aa833d47d14c540368338af115fe13bc58d4f51a01a3fdc1c38f509b333efc1898d98aa130b541de46f580b61bd2a83c6bd03120c2a071c0e101c619c2a82c4ff0d31540e0748314aa0353bc7df82051b3153fe18d830ca9fb0b0415f8a2aa9f717744bf54f991fe53de2ee88f6a9eb05fc93154f38366420aa78c4b10a5547e61a991f8a9df080c1068d7ea9db459483243678d7219c21b2c36506cd53ae246843ea9bf537c84d54e9a9be11aa9dbd3b7166613b45b354e795c613b457954e583b2287a1e5c3cb05a13e0e7c18fa50bfa3e6a300c58b0c01538e6b48f7129c308047c35497854219123add4970eb552e6a5c8256a9bf122492a54dd89fa446a94ac5472529536e1bd94d98c6e1b02a6bc5590d8928fe2538a3e93bb129c4ee546386f6518c19f54d5a19e0ea2a69c479050a025a9e1d3c30b49534627584f113e145661bc868922b1533e310861d144153368728804a7a74f4ca5e4e938cfa3a4aa65c47f088941f6310861d13f539f6346907d1cf922fe03c88bea9931eec40c54c7a676131aa62d4970e91456616591591e754db615f936ca9874824a568560a9830afc34188028d3f17bc34f54bf83b20a9c12854bd8b16180aa5dc1d7296942a635090a8a9731d1c3f654b789de0f4469f54b5a84e397c73e54b383b24d8e9b18e7ca9631a8c3508baea95f07b42e554ada1d6124490454ab89121582a54c48b202e116a8d9c0612365529e2eb92b4a4db151c9369208a94b4fcc4ea54a3a1ca1f8aa50c3c30801527e2da805103bd17b627f85ed2705527631185472861526e059829906b13d063118f40a933110c1e68464a92f4394288469f89fe1a7aa4ac54701f9524e17b833ea92300b401884b2a8cb0da4a32548f8c6a18f2a46c2bf21e951a60dd9468a4e719ec939548b8a8e1b0aa44c6690d81521e1e685ba900b129c40254858c6a158294dd29b0ea60b64329864d24f152062ee9480919f233c16c548387be16e2a40c5e7166151fe35186a116e151f653e84ef14a951ee15f867d05d551de1538388a893296c2798a4ca34f1a2418f4e8ba892469c7459476a8f3))))) (q (q (q (ReplayFast.packedGroup 6 0x3fe41b792b9074e068c49f557b8d6609c286ed0bf094a4372abbc22f06860cfc33680eb2032186270bd57b2aee385aabdc1571c2d55e60ab814d1c21402e80585c31f8d3a1e14c823c918b1a040f688c48dbf41b41a986de9d07559c3614e778a7e1f7a735ce6b1bf538a67148dee9ce7380473b814f1d0d39ae741814f1ce538a6735814f1cf5385e714814d1c2d55de0a98eeeaaeb075c0e989c0910b221405a550980720192a45c0db02053b3698282369d833b3426b8ec0a8174c14864512784fa449a9f9c03500c90c9e1638326a78706140a14e1380da01ac709535b806200bca8446f38f0e1bca9a9cbb716fa13c45e15317890e0f0420051cf881a473a2b7c48508f215ba964c4850c594a8e02b805905dd49de22b925ca4db15042aa852aa3db0a740fb507f8aa615f2324d07f0c924f0a83fd07f0d1d469e07b853f273d46462a492a2a23311cc24d41e780a2079a856d079284d224629e88908f5b1eb42e45091a23218c43094ff9833a0db41d34f6b8ea6456a626c58b0fd21ffc62685a49e270d348c84f1180a254e2782d38309c21f7c448877724d93b260e682749c1b54047fc4e0b8b8e17048104e09a23a07d26e6cec90802528401882ff03e934160ba84cf2a6525ee23d83b507e908ee11d82370392184a4b6c0e5203124f60b68102914705d48f6489f875a101c25f83d69133383468282051c151bc62c886148ba3174437882ee911b18bc31f43b7876e1dda439c62f0c29173e0f685ce90d31d74425d33b200521161a8948a8fb7030441380371d711bc626a86d489bb1e3c8558102836b14eca0540538d0a06d402984e100ba42448d3812e80a706d4054809b00a61bc442281ab01fa19dc43085ff0d12229c4a3805f2592129497787d90fb61f843a587bf0efa509c26e838d07160b9c1038d50908b014c37880fd12bd1bc602986f10d0a257a378c68500a61a240da89ad063e229c43080610de24b248488f4c8de3017c02e84d703da3b722ffc68511fd014e0da80530cee1a2443c82bf1e0a03dc47244df86a61532029c861032e137c430853d0cee218434888250efa0e3441187dd0aea032c029838b04fa05dc23b881b0e2e49d40c986c889bf1a2443086770d22208c3ee95610bfe21840da867711ca1a2c348881b0f620174801897b01e2137a2ffc861036a1a2433b869110461f74345805d110e0afc78280f112524bbc26fc18f27450ede3af854c836b0edc98b865d10c202b40548d93036a158435d84df0cd2400433b86890d22208c3ee881b0e961974333809b002a49742a184572162021429e85710de21f7c2ff88a30c3e21122ffc5ff10111bc635286a111ad137e28e86f0836b4c5c4308d93076e137c0da8667015200840a182ed8a8614aa0dac6770d121a4440d87c701360054176834d010a06d4443888d10e6186e09c9178836b19dc34888230fba14f42b880a90042052c15f8f05036a0d442ffc05f00ba05340ab8e08836b19dc344869110321d5441187dd1036226429a856f019206d2176c6770d121a4441187dd10321d5440d884b06a21ae4434856f0ae2032444c81b50d461f1c3af86770cca221c43984a920d20b048fe880d088617fc10b861b114506d635187bb0eaa1f1c3af874b00a60afc17582ed03da255c46884a920d245e43ae915b23fa136c0da83b508f601041408dcc91332234878896c90d319747b5484b8cba3dac44c80a90042052c36286770d22208c3ee8571031e0e9433b86890d22206c3d8874b0cca0054011863b03be18bc2db886911a2235c42588cb0bba4fca44cc6770d22208c3ee865d113e42c2434c6770cca1a943ae915b24f2073449e8869079a16842dc8898927b017c0a68f10913f14cc2b882b524ed21a69a990bf26b5137e054802109a74fe40a2854310d10ede430931709be0edc33b84eb0d22206c3a584d30d12227c49e8bd181ee2022269c1930cee1a24275869110421fd440d874b09a6135c2a3866500c2017c7898bd1120a220445b82bf0d4a456c40681cd0b1224dc9ad85b90b6e10dc7f04bd186d21b1431186890cee4d6c2ee85ce90d3197472343b78d12218433b8887057e364c348881b104220643d887f50eaa24a429d8193110e255c0ba854726a6177417583510d8a188c2e785cb090219541db84c307ea42b4a99454d85820c9a26fd3170cee1a2426f888712ae0afc9a985dd26460bba26fc68910c24c5c33b84eb0a9a152caba889f057e160c740881b10321d2c3aa82ef09be129449e44df870a2f4414387bb0326017426f86d5076e0fdc3c7876d06ba456ca8d81fd03f621a415a8d3497a301745e8557590c24c5c27586770d2220643aa9575057e07b417755758cee13ac348881b0f6255d25e8cbd103fa0b62abac6891e522202a7dc2c705d54d661e6843aa62f1a144af88610d124776453894720cb0afc79487b90ea64bf2789c7b11e51262e205904e92ff13447bc46f181520084378497b8a7613c4789494d8a7e1322499c06100be3f2c26b8fd2922b1a9416086d491df35fc2e38dac90c321844c58193122a17bca8288610d0a262a449d3170d1921864bf867929f6064c48a89330bd625ec8ee88ef0d1e20843968861054218ec4a6889303ae41924a6c6790d1e20943be894c90c32184320498589ae207a462c2c706a60baa430c193122a) (ReplayFast.packedGroup 6 0x35946b1874b0646080c8fb44ddab26029401481f900ee01d426e87d31b0e57246c885bf243226a226ec4dd0fa7170c4ca89b10ba64e0c2e187d289bb174c26e899513624e0c3e9c4ff0bca248226ec0270146029401481f909ba044c69944dd814a00a40fc80771b0e11ec0388d0b00e6351403a8d7b00b6029c051806701b605b42a88d8d0d7a3604141832309ba13446c587d30ac2140c09d8711012e02fc6c447d38af2053c6a844dd80e635140b680db00ee361c3e9840309ba25ea3e9c90d0bae25522a8c0731a8a05b403b8d87076a11ec26b850b0aa2227c3e955c99af617f46c855c38ba650caadec84d2b6701d403995b2ab7701d4039834b068556ce1a48342ab6313fc9c155a78bb2268aacbc5d326cd564e0528017005207cc6c281ff03ca35b29aad35505b9564635983e10bd611bc2dd91470c894f7e31793df10e5563e851846aab1b00c401782d4a9771874a5d55698a7a14fc55854d9805e12bc9e1d25d278614a2682c53d15ed2ea65d4898899c71aac664c5e32ad1316629c853f155d30e629e8539161530be1a5893d045651e249ec033028251ca467c07500ee4802162c2c501e60b6a42cc53d0fbd1f0e33a95c2897b2fbc25e8cfe8caf104464344bf88a2184a25ec41119e90b5e08e830e855b1044678422dab1e138407882ad025a56f4116839f0542063cacb867305ae2da4add8af3071a1ddc3bc874b103a233a16bd5bd045a0e7c150818f2b2e19d433984bf05ae13c45cf8b0903ae0e343bb87e5096f216432b85a685af5724ac8422d845a565c3e184bd0cea19cc16b8b9f03ae19d43398b9f0cbe4fac8488ba485af12dc25f95c92b2e19d4278941b05ae2e523e1c6750cbe19cc5b48b632b76192430e909116cd08b6ade865d045a05fc27bc17d0d8508b63e18ce3045a13dc21986af262e119227bc4f7006e32fc03286e90f561b8438091310e620ab449e8c59188211d4320849f1872159461786bd188d3166ae495bd0ce6035c68295b3020a0b8418f81a3072a5364670493d89ee0ab4ae495bd19de310c4bd80d706b624f467c8cfd18b2327629390988ad71abc237422d8d5e2f745f480cb193a11bc5f495c92b222f74ae495bd2b2e19d4358856b0aca2fb4a6c95a7034613c4ac68b632b760a9c5eb93eb13e201440f28b67045a09c264ecbe9055a2f3c67184f72b9256f427080f1019a498c13b8c9d08662f9423a8d0917a6468ca6c95910aca564a64ec4e10cea10ec5f184bf2b762f5c02481e518a700c42004c2fab7a197433186b1062a0a7498781f32602498c19f802d035a050c62995b3186e30cc5fa8c2f048a087a629cc3d18a6035c49e4c39ab7a19cc18f91ed072a30e464e4cbf818a030c6614c398dc21c04ad98c35040230e264eccbf040232723e1d5bd09ee0ab4acb867317de3124664803701ae030c3e14ce3ab9257423e1c0650dc21c04ad9810519c60b841ca831e89ef572433984f6855b572433982ad09ef100c74542adab7a573c0d1811b17be00dc0bd805d2b92138433a8cd3018a019437387c32b620f3425f84f70aca335cae8843b091a24b4add80b519020ab40f055d18ce63a2aad8d5bd02362f7c01b8cd3018a019437487ab2b92565cad842ad8d620ab41d08cbd0536080464c55cfab9219cc74584032b7a046c5ef803702f6565c33a8cd3018a019437186e90dda1eacad884bf16d22d8cadd81ab0c920334310923d180156c666986731d16100cad88ccf2b9b11d424d55cb83ae2e02ae4c0f72b7a569c270958f034a067cacb86750cbe2d8c49695bb0c9218745b392452aa202d424484910c25571e33e914b284d47ee02891fb07d157160eb81d3142156f607b95bcab87099c0f055c18cae0b62adec4e101e204ac09895972b82295cadd95bcab8319cc5b495970cfa1a3c40d874b2b76509aadfc6dd0fed56f633a8b630ce62da417c92b90c9218743178b66ab7719d40eb8b62aaff1abc2c251298cea075c5ba4d4d8c4255fa16bc5890cf21a3c6a6881b05ae1f942d345a3a252168aadcc421084e339aadbc0f7165956d60408274a1671abc33090b3257e4c5c29755b382e654caad8ccd908663332ad7c0c51ffd56b633995ab81ee2cd2ad4c18d0a5142a630e90a8ab4f19ccad2c0f716d1568e33e929cab4303dc5bd559f9b26257a8c6c6752319567635791b8ab37552431e559781ee565aaccc5d309c21abc33a84f10bc62e4c4aa8953237319148dc8584ab2f19cc5b486750bc62d8aacac1a50b09564e0968bed072a38c46708cc702e6030c37a54d98cba05fc0d5959306e25362ac9c17f03565654ac7865d016a1244ac986c0913f1e6c22240438086227aacac6af0cc2029caadd55b0ac1564e1cb8640ab2303dc5b0558f81ee24a2ac6c0f715e533ce26884cf19e50cae1608219065552be34094aeab1718bc31e5589a3da3be431f5165a2ca547aac3c17f02f24fe2a36c369295a4824875834928d955ae19e8fef28bd51b6ab5946ca1eb14fc87a55858d4a421aac1c1d5269d0f1e1e3852308b556061a88324aaff07643244fab9ae210547d5556983ae1922aa4c4912ad153ee0c295489f8b150c2944f9383da53ea7bec9db1646086454b4da59efa36946bb4f7d9efa08040fe8f929efb3df41038fc49a73015402b805b1a7155f610481fb1b1d494e0dc92529ff3)) (q (ReplayFast.packedGroup 6 0x1b843808cff217633bc1ad8cfd091233e40f9806f076a1b1c65250bb891e10d431e4cff8cea19cc10585f119fd42b624b86750ce6542482bc4030be233aa805c40b19dd3cce06280c118de049c6694ebf9d7e125c33a8ee701aa0ad464680391e660b84086812d188a3e8c08090ab0dce33a403280c519f533a624b802f003219d420183e919d2107467d4fa382e607f466f82f719513cce33990ba9d7f125c15b82af056a138433a8ee70042009c3578ebf0ac616142be92f1091a11c4799811b1f0e305c61380391edd3e1e01b822d1ede33bc2688c429edf03149124f3389c219d4773802d025a04340fc8f0f99023c360fe8c989d7f3afc33a8ee70cc619848d180ef0236320460e8f099dd208b275fc4e10cea3b9c3398ebf1dd254346404ee98cea19cc774912909ce075c5dd4ee98cea19cc27184eb2b953afe33a822d182e309c60a87078ada1c1a753c67316c256645cc4e9b891e1002735c0e518a231940a68c1c897b12f42e085c319ed12f665985bf1941125e24b8be88943139c59d4497856a006473c810d179e00bc01686750cba198c15784a11d360fa424b91b1086e2f940f98beb06221344090822d1799125e33a8e9b003200bc1f484bd09420ad415b8e79021a2f3c17080d50042009c31e954917da11dc0ba81010e161eac24b856517d6048c7354e9b89420ad433a8ee717ae00b41578e9b17de18f40ff951117b13a6e73c810d179e0084013802d0cba198c5f381f3062a0c448128127024210ec5f58bcd091a08b42678bec97cf19d433985f0897b19d433984bc894319d433984a1097b100c2f884bc89432f5415a8e7905c203545f380dd01be2f3c5e9816d02021c2c3d584a09cf319cc18f8bde89430324250856d17d604945ef4be797aa032433a8ee717ae0ad415b82af1d3639e431d8bf108f22f9c3d1849a97cf2fc45e6802f0042009c32f86630cc208fc8a281571796097430a8bdb050a06c411085fd17ce122485080b50a4e042c0774e9b979a2f54357858117da20c42b487a522722f7c33a8ee70ce60c7c170810d104e30cc07b91289cf3008401386630cc2427c0c4818501dd39ae01080270cc61984735817b02f203ba739d171093539ae0d584fb2b3939a6087831499d712f46758cff19de105c5f44e43a61e4c341394ceb99d612f4201863d23c6339a675c4bd19d6108c67f4ceb97d212f625e841b083a2fba25ec4031c8612f46758e458096463225ec4bd081e10a45f24e438c7a100c35786750cc61ac415b82af19d6390423582730c1e4df41dd848b23760fa400d823d29f60632675cceb08522f8a720c6af0cea014423583bb07d138f614292d29c771be49bc8e2780220fd26dace251f463f540fe8db49c4b389410281ff1ad138967b8820b1afd388e23b89849c3742dc0c1833e9c335404a854e11830a14740a34da5a93e07826becf27040a353a6b3c20b03fe354228bc4a70a2e143a6b1c0eb028508766d28d7d043a358c6d28d7d043a359a6becda50412082c0ff8d7c9ac7080c6b14dd9882210146e541e787d200c40f34d0b9bb2105c82b492189fa1a6200fc01f0bce384468589a9124138462ee801e9c1b065c75249518cfa4db22cfc0f70b3d24b649684e709e22542496c92d09d624d26c8c07700e2315a6c3c4a509ce130a6b2c07700ea01cc1a183470d6619bc2974d4781ee43d23b7c76f1ce5351629f853d12ba24d2685ce27003d029e2a388da803f007c053802b080126a603b807107c211a24cac2830da123561a4954c8db743a428a42458a7a503209bc5d3082e1b6a00fc245003e04da442cd471cd117ee7118ee902a639e200fc01f0d0e570a00fc5d327060814acb801f0146029c04c80a5110a01c40398125024e265210ec205041a082c7b74137848a082c1068205014a026400b8075005201cc09b88e1043a17ec58c89a90576077c7b782f71f0d17ee122813711c2087405380a50146007c04c85d3110a0c7c70688d5057508761b495b2826f08744da8245041a0814052802903e604da128c61f04a238643a04391832e50ba10ec8cf134617644d84137848a04dc1c885fb043a01c403a80731e1238ec0a781531e66048474d45fb80ee01c40398e451d4e3c3a1c8c07100e6390c786814f02a63afa10ec5fb048a04dc0388073082e087471e8e11064639041c98901129614fcac2421d8432086e05c917c826f015403b807100ce01d40398fcd1c7e3c2c7e58fbb017200d409a813708f60ed410d821d225d09161c885d3288e09124d4c07500e60b2c85b4245848a26c42ef918b124d26569968e29029a23ee0a98e248723515412285d311f6029404c801700ea00a403982bb2b7a21341c8834503be19b42db48fb91f621341b495ba91f72354342807100e6174c34c869b024a049c34a48d580e201d445589b1063e1a040f688d5057e56ec1a5835104e60bac0e690ac91ab02940518383005207e4455890111c226c41a9900a8fa7386c7354769814a028c03d838289bb01d40398550848b01d403984dd048a15461bc8b18848b1374ac987d32b4e16fc2e182e1014a01c400b8075005201cc2e9936703e607946b18d7b1a8a342c6c881b1048a15446c090810ed2087a2a8c2f90d7a34cc2a88d8c8fa7029400b8075005201cc2e98995136223549bd88fb03e607940eb915b1a86) (q (ReplayFast.packedGroup 6 0x306c6088657182648fc399833e8caf06c417091350e06451410f89328ad7126c33982b50236049c090831f05c20d8412e810b056e08fc2b58c291836304477481b10cad24ce60f873385ee1cc60fe8c188caf38c48d1816302fa304c0838c1f0e06451410f456b893619cc15a811b024e0c7c170836104ba042c15b823f1e1232e462281b101ae3e8c0808703228a38c48d1817d18b6087c66f42ad855a33ea24dc49b06c201c40858039056e0abc15a856b023a472c0bd8cd508e2388c0d5456b820a0d8424d8ebf04ba32dc038810b056e0ad460e8c3b025a06c40368055047e334c799856b0356468c0b1817f02fa314466b8ccb08ee0a0c399821e8ad701542b1857919ae11dc79e8cd702ea035c03687010f3254cc1ad828305020a144998ccf1996336c247902489373194060810b06c2097465b81b100aa082c0fe8cd9193218ec02f8cd319b611e42b586e12a123ffc2018411093633322b5c28500da08fc39887990442058c0b585fd092e335c2448cd0893739146674361821600e40e681050d620adc15a82730cae126c06280650dc21c045fe8c010ce60c7c2b582e117e60d84093811f17f2209c5fa43618ad62fcc3578c09045a3ba42c28673063e0b8408d836117ea44d45fb456b8ce60c7c17086af024a045c0908c0917ea16142b58bf897fb126c06286571e1915ae7748167020d0d8603a92f702f2468c1b081448937195c64443618d5e19743318673063e049c08d831520fe46da085c56b18d6315472080c50ad631ac33a932502160abc7358bfd18063ffc37487ab093611c423b847518160d849784bfd8ad631ac7208e6b018a19d402881e503722ff46068c0f0c7a11e48d8849b180a1e942e3913f0dca42b68cf8816981b15ac635867500a207940dc8bfd0c7608146064e6b9c8208fc062917c9c8339ac7204f0d847e45f2735cc6b0ad63152720c56b1913301c11f821a98d715ac11f8bfb017245f432bc6750ce6415a2b5c2670cae31ac2b58403083a3914642456b810631ac03086570ad6099c12e8c7d00da042c02a86af0cea0abc6448c910c7646c4649846508f20a1424386c902c6498a644cc6b00c2195c2b5826700e2042c08285d3191218f423b9549191d31ae32b856b04ce0414643841118d618ec6488e41087a39ac60b8ebf808e03e2735c6752b5a178c7584e41882211d4133804b1913126c07c87a5182e1b94a914c6b8cae099c643841108ea15ac12e8c7d192631ac22f8c890bfa0ed467fcce9093531ae133825d18fa324c32b8c87082211d42b5807102160abc64283ad19fe3224635805f2a4e31e2635cc6b09124bc267fd1190bfa33a63d1879b088d31ae32e86be8caf099c645456b84ce0314645410b855e0ad408580c1017231748b78bf88217042c2b5840318d6099c6428c8b1c8a195a635c4030d5e3154645841108d6428c6434c5588061abc720846e8ad70abc15a823f0ad6322c8b7917d180d15ae08581050ad631546748c6b1806055c7598c2099d308fc674917d17f133a633a805103ca008c082823f1d6645f45f9803700ca1ba43d58ce9029a2fda674c8310936302c2388185092d315662e8c8517f6055c60b8c4f809e03e22b5c10b04ce321422f810b04ce32140258105191215ac032803701f2305a2b5c47325ad042e15782b5047e00ec085856b04ce322c20e80650dca1ba43d28c4f22323222627c267191604143d58831191e020c07c9019182e053462746c78b8631e22b5c3cd0ad5042e01d8c5d18de45bc20e8bf9021648f224bc6750d620adc4c991bb00e24c9a085d4bd0ddd041633a8673056a3b9c24b810b01ba037c363831f024204941708105191a30cc6278c5d226a1c2c3d58c8b0182466a082c10b0d8e048424b8e6b0cea315400c802f07d21abc0858673056a1b1c09281210b0a100c18f82e101ba125c06a8ce92a123ba437086e90e021eac0828c31232a310a62ac497056a19cc363831f05c2042c09080df01ba39ac6748cff18aa30fc89a90ab0dce56e4a844e6b818a03046374cff856a19cc363831f05c2042c092812101ba125c06a86af19d21084a8486e10dd21c043d585851dd204146188cff1893082c6244cff8c76310c62584791d5d33a615a86730d8e0c7c170810b024a037c06e849718b633a462291432a111b1e24b86c7018a334a363c10b01ba125c15a82b70cea3b9c64080390d8e008401389931cd611c401780190ce604bc66990ad07d2333467f841d217539ae238812303563354711c5631ede334a363c0b10216037461d86751dce320424b8021004e00b415786c70316409466b8c65025e388c7358ccc9c47030401780190cea0fa42188ccf1c46334a735c4970042009c157802d0216037433a8ee719021b1c8128c65018230ec06a802f19fe1b84380835b0802333a67fcfff19a51b1e32e8663061e07e4786410b855e00b436386630cc2042c07781830cba0ad4339817902520c7c0f983148d8f3afc363811d023e39aa363c6751dce125c75f8021004e264c7998471005e00643638c8b182e00dc67f84710cea19cc1f48c85083a42ec7ff46c7892e3afc010802713263ccc238867300721b1c8568be719d6019485dc6e90f56464c28050ad892e00e42388cff880633e696b80648d8f125c01c80d51d7e0abc010802713263ccc0168c43215a) (ReplayFast.packedGroup 6 0x62c0c283c11bce37dc6f482e71a0644d410290ab1c0a1b9c4998fff1bf106066818dff19b607bc6f7882900d6000c0048de90302060c6f38df71d72490a414c1ef1bde31544144d2f8dd21eac4184c559a5e381c0f78def04023152697cdff19b605ec6fd81ef1bde01640b180b1051245043728fff23ea37e2675cdf319bf308c7024cdb818a340a414c2051c0905ee6ff81ef1bde01640b188291bce061c0c0818902f637dc6f48e031bd60a1c03580c91a0610446314cd980ca001c1fb4cd1880a4832414cdff08ea07bc6f78163105237ac0648cd909ae380c0c581851bee37a4966828705ce33421fcd08b07f133666ff88291bd611d40648ccf903e340a414cdff08ea07bc6f7817902fe05f46818de91c0637dc06284d7105132de92d8df8986b4c1411e4c2d8186340a0f7c163015e340c980930f03ee37b40f78df105c230b4703806d050a379c6fa82f7196e37fc6f58c35018a05e496686d0997311d46ff41ef9bda082c10381ee996f02bc65b82e103ed32de65c8e051a0603046fb80b117e632dc6f682071be637d431d8e07199e37346fd4ccf82c60a2c2418ccf09ae380c0c28de9259a334603586d0999f44ec0368be89973340c65c820b19774c346f64cb99a0608346f94cb7815e4c02659c2e103f10f1e30a83c69963061c0894ca589a204047008167024e37aa64ac28f261a07dc6168dec991303448e54c7788e60ebc2234c75803607ca62ac63b1be507be62a8df282130c8c09d400f82e6015c173800b2282454c393800f03dd002e004800b021131ae5fa8dee98d31af47014c6388ee466262fc4791bfd316e2f9823c98ab18ec7024c5382d209f43cc4c4b80da0a0c8a04c49823637d261ec11f1be930de6ff8c3588ea11cc6fd93171bf930b60fe8c2b9bea0bf46f74c25877a4b12611c63b1c0d308691c8e6c98330e4c6fa4c138226379a607c48f0c7930361cf8df49817032c24f4c098822340a601c2fd1be91cee142873a97fb12241e34bf985ee37d25fbc2e11be24af46f44bf58402340a5f8c5f30c4d2fa69878df097b737d45e9c11f1a0610547004bcb823637ac0b292bf1bd12b2e4d3854c932b42742be493388664b5242ed47725765142413c93f0c811cce3998d2f1b8d1cce202840b1bad042e350810a8e63385c42e47078696386a24bc0f715fd042e35186a51595041e0838f8104fa3e12083c27905063e22082c10b020a2f5424b8121024e046c5e68beb179e08b426884cf17ca2fb40308106892f042c5ef43618be218f2083c17f091a125a082c10b056a04141708e78820b063c08582b5047e041c02f83611cf22fa45e780c902ce04140948bcd05ee055c06b882717c22f2c381825d04ce45145ed8bd7036224cc10f847108ee2f4c24b818517d9041608381050d623afc721436186c2042c24d43618e0e063c1b0812e8e0f041c0c7810b0d5e19d433982b5063e0bf45f5812b24a62f5c2c28be91dd21c1a32bc48f18a65442083c10b17b2042c08383610937047c5ef43618216063c5f5957f17be045c5e681571e122f2c1338bd6844330140ab8c22820f0d84110810b0cba198c15a8e79179e2f945e5831102ce02ec0ab8bcd024a2fac26881070e161eac5f48475239d0d861108059031e042c357865d0cc619cc15b82b500c20d8418f8315179e2f2c0b380690176055c5e6931b024a2fac2c28be90ada126c31d8bf1051211e49b4449b97d618f45f7909d09362fb22b5cc0702ae309a24dc4cf1d4d0886110826702162fbc0ff8bd68443099c085836104422f5a1b0c10b0cba198c15a83111cf10886110825d0c762654085818f0d5e2f3c5ed8be906c201b40648479024a44ec3998bea86c32f3c5ed8be9179a059c03680c908f2035c36842218c762fc4085c1050ce60ad4085836104ba126c18f82e104420bdc17c856b0e6218ec0fe8656932b0a041448cba8caf030402a8c95186a195c6528cb300da059c85594d28e6315ac060849b056a19cc18f822105f20bdc17083610216041467595090dc21c040fe8657986a209c75f8c188ad7126c15a8673063e088417b856b021607f462f42218ad6042c1108657041631d232bc56b093619cc15a8657023e08846188125182a035c6348173132a0c7c170863b18de3ccc63b8479126508864ca806d0936195c08f8361021600e402a80c1044230f40b482830e6218ec6218c4b08f2450437280651ffe100c2088c3f1c8a3102398c49b0cae047c1108c4902150886060810b132a06c424d8657024a0d8411f81670e62307c1418221041630aa110c06d00aa18ec6138c2d08f21bdc8a091450dca08847ff85fd1842117c61247318182042c15a867309360c7c17080390cea1cc44134995856a19cc24d831f0cae047c092856b05c20d8412e810b007219d461b8c1b18c6209c0608731a1561b9c82b80648caf15ac15a867309360c7c1b0810b020a195c3988ebf02551cce2c28ee88e63045c17e87308caf15ac15a867309360c7c08586af01e204ac17e86570b0a3c2232bc1fd195115ae15a867309360c7c170836104ba01c408581050d5e197433182b7047e0484093811b0ad6158c0cf86570e660c548db84710afa12347c38c451f46337c67d80d7018a32e4499c06d13291cce2b182f70072082c0fe8cb1195218ec6528cb308f23dba32bc6630d62)))) (q (q (ReplayFast.packedGroup 6 0x37a4017802d00da01bc6f88dfd0916183c11e814108b50b8e02c8de7011205d41118dfb09ae035437c40e98892381c0748def00b2379c0b6806b044637ec04480d518b637fc23a95290da20b8c701444998b601646f380e91bde088c6fd848302da0224035805722ba1f548d640e9805a03a46168e2d1be503a6225802d01d21122225c2231971112602c8de700d605b4191c0d501121b42171c2e70d7a37da111c02f080201646f3808901aa11c424684871c0637f46ff817500de336c37c8dff19b601646f3805708e2123470181750112121c6fe806f0f321b8401784cf07fa38042188df91ffe340a0b8c7291d6904ee8a980e985c207d202cc0e900b2381c1498df3053a31aa02cc13b01d20b8c6f9828f1bde01640728de902e201ac0448c5f0dee37d468180c1105104ee0728de901d20b8c6f982911bee0a346f88323051e37bc0d981710166022406a802f228a1c34111813b0be617f4281845b1bf90b8e5fa8def1bea00b417e81f482e303a405980e51bd20084013816502de37ac6fb902502130a6c6818df3040237ba074c0e91bf60b8c91b40e9804e00840bd82e3016a02dc0848df70e1e37bc02c80e51bd201ac04480d5005e03a470385c717ea120c6f990251a0637ac6ff81651bea025c8ae86d724361c443ea8dfd064204ec281862d0be6116a074c02f01ca039c07482e3004e00840bd80b517e61c3c6f78ea7016e04246fb80591bd201ac04486b90ce21af470181710dfe1e7caac8dfd0c160bb21fbc2f91be90b8e0848df70e1e37bc07280e70142316c1718bf51be637d490d8393216e0aea174c4891bf90b8e0848df705c637d417c8bca85c711c43878def00b203946f4806b0112025c8ae86ff0e221f543cf82e31c0e0ba424384891bf6171c5f8802d031a08f2174c0e51bd201ac04484710e1e37bc02c80970e221bfc3cf82e31c0e450489f80d5005a37f4174823d06424124701848d1bf6171c1da8bdb07ed0ba66fe8e0708e201ac04480590dfe1e7c8ae87d50be60ba42858e03091a37ec2e3862685d311c422442e388e20354016848f0922122c6fd8e031bfa142c82483b50e2504263878def00b203946f4806b01ce022406a802d06a205bc39b8c5b19b21c440848471091e124424586ff1bf6380c6fe879f0a1641241da832317a6112a084ccd90e221cdc62d80e51bd205bc1a8870f1bde039c06a802f005a3a9c75c82e31bfa3ccc4c290a11be2140c08442e3805e1cdc75c8c5b01ca37a4035808902de1c3c6f7805901ce03a4753915d0e7233643b6871106a203540168bf30c1a26146f886b703660c8c840821f0ce2420c09d82e905c6161c30f85088c1b01645f985f30d6e19c43068f0c9d731cdc62d80e51bd201ac044816f0e1e37bc02c802f01ce03a475386ff0f3e3364388835101aa00b47018f3d1bfa142c82483231be226142f9844b076a3ae279ecde91e660bb6176845a9e6701642f9860f1e1b53cc6f84eb99d3637ea753ce9b197332e46fd4cd998b603946f4816f0e1e37bc02c806b011230dc04b4c698d6e19c239bc73718b7336c6ff4bd38be626146f847379c0e03946f4806b011205bc3878def00b2317c37f879f22ba1f540178bd31c061cdc2e385c11bf6381498b83fd1bfa10cc6ff850b1cda37e239bc089259217cc39b4bd398be00bc9028dfb1bea1c3c6f785c700b203946f4806b011205bc8a086e5227e2f4c66c8d028e6f03946f4816f06a21c3c6f7805901ce00b44c28df103660c8c39b821f047e340c0fe92611bd91cde035808901aa1cdc8a287110dee04ec241847f0a0637ec85c8dfc930b08f498882388e1f300c387471388960c8462d470f805a07e2044c277011206be01681f281234c447328346811309dc0108027005a05ec6f7827b050237cc6f880910112264c11c40899bde0a1c6fb82891c0e31a46f782811be20a24703860f1bfa17cc1438df701120cec6f48321012a035428590490e261e7c22440899bde09ec6f9817b004e09dc0488d03050e37dc01090251bd602d46ff82811be20a247038095011200bc0168bf3047a43241598383059e1af47538e0301d23a6c6f389851bf502466f782891c0e122c6fe848f1bf60ed42488e03050237c413d8df3050e37dc048808d04ee03540168639047208f412c8321067637b46f481af20921c3c36680391a053a9e35c860d0ce139ae35f86650c2539060bb8bcb05f237da711c17502d6379c6248dea99d301542b2847719b61e643d088328f2711e46fe87930bfa0ebc6744e1b840a340a70bc16b18c537362fe8df0997705cc02b8cdb1976373437086e50e0204040048cb71c0e195c6fd847517d3312c5f44dcd99b62fcc7ff8df9077a0194201841107fa37ea65dc039197532de23c828b2281325602c8df100da1b843cc8df518ab37dc0b98de702d220a608d8dea8f27336c6fe83f988e61262182c0c100c907be0f7817702ea05ac6fb8de71bd61044241830519b6047470084cd0aca0fe2182c5c71bde0c1477c41ef8822336c241805b050a01b404b86ff21561e4c0f785c71bde3be41708c951bce135c71388a283df01b4142848300b6336c37f87930f321b8420890ac83034de41fa417b9a0606046ff817b1bf602c4213841d196e38020c0cdff19b605ec6fd81ef1bde060423c847708e6381c7018dfd0312) (q (ReplayFast.packedGroup 6 0x16404b829d1139025e02c8d0301274c041038dec80b3340c6f982e31bfe37cc04b806102f60c8c02c847908e6381c6fe829300ee02d202ccdf305fe38146118df300b203b46f882811bfe336c6818055012601b48a087271d6a0b84191809700c2002c0bd81ef1bfa01dc05a829105d237da0f7cdf300b203b46f882811bfe336c681805503de024e19180ed1be206cc6fa8df3012e018402c82ff1c0a05ec0498c5505220e4c05a863b057601dc703823f1bfa17f439d432381da37c41408d031bea37fc66d8df3012e016402a8471091a121c2478e031bfa381c0f78e4102ea379a0f7c5fd00da38ca076cd031bea07f46f68dff19b637cc04b806105fe381402a817b237603b4754848d090e123c1cf83931bf2380c6fe8e071bd637dc20e806f051205a463140979bf601646818dff19b6104423a809703de37f2174c2e7182506c662587271d69025e04b817b00ee46dc6f78dfb1a060bfc7028dff03fa37b45f981b10d6a09940f085b308dd06c6681847519b6016422e91c31bf103b61469350812f37ec02c82ff1c0a025c35980ed0c76381c6ff81b11c8637ba0f7c789234106c611f84711a0607f46f682591be207bc0d982e881db0bfc02c8e050c76381c6818dff0822336ca9e847100aa06c46f7930d1bda37d41cf83931bd637dc076816920d637c4a8486e5189506c6681841108e20a246fa839f072637ac6fb81690dae37f42448e03106246a43d440979bf62fcc0d880972a7906c611f82ff00b211c47028d0317e618ec7038dff0d6a096c1328df11bda06c40f782e98e76380c2fe82e8812f489c6fa40599bfe01640848def1a06025c14682bb04b207f46f6409799b60bfc702863b1c0e04246f785c71bf60c8c8518dfd1a0637c404b91211bf1025e23f8096864704246f782ff1c0a18ec7038289086637fc6fc832302f601848dd8df1262e37fc23c8cdb1a0637f404bc3af0bfa111c3ce86e51ffd01660848def05fe3814681817b0c760ac415a8e071bfe0a242e38dfb00c2025c2018435086638046fc803b064646ec05a8df100b201dc3c983970ada37aa191c48d090e380c6fe806f0891025e66d817b18be0e1468180550646428c2468dfd1c0601bc60c8df702ee025c37f876d0ee60d743148e3d064217ccaa28df080b3340c2018dff19b611e464a830500b111262198df9086a38046818e2319d10c8e03080b500560fea17fcd0305fe0b8a084c1091a050bfe17f801f02f617042e18e071bf60a4c8d942ff9a060bfc02f82051bdd0bfe00f8d03001605ec5f98205041637bc6f68df5236e448c0dc82ff08e20bcc62d8c251bf20c8c8e18dfa8647121c23442e3821237ba111d11d03e506be13f9140827711d40b3840d09a204ec0068e3a827710340b384d10301042677c8dff01ff37d4076c2e105fa0bdc17f82f31bce32ec6fb40e98b2216e2044c3b9126501666068dea801f05ac97c400b97e600bc1118dfb01d237a407580ed001611c4241848108f6381c7018dfd0a4e116c3058c688017003c703813b1bde002c7018021004e01646f5954905290166084800f1c0e112462d80ff00b2379c04480d502ce1be2007cc5b01fe088c6fd80591bce37fc0078ccf1bd5003e084800b1c0600840d78df31bfe03fc02c8de7027637bc62d8089044637ec2e3800f1bee009c97883971812340c244953d208e07f46fe87911bda1f5412c8dcd0c4d06be09d8c6a821303fc09d8def044637ec02c8de70112316c0d78e070b8e003c6fb8291021106be07f813b1bde01646f3808901aa0a7c14c8df71be205cc17391c481ff316c1118dfb00b2379c2688e01027637bc0058e0301d237a406a81af02ce05cc07f8deb1bee15e435e8d0302e2381c6fe85c7076a37fc40b878f215632946fa41af827637bc1718df7035e0a4414acbf51be506be0d78449052a381a0d7c0591bce04ec6f781af05c637dc0058e0300ae022437f877303da1af43158e06835f01646f3808901aa06ba171c0591bce04ec6f7808901aa0b9c0d7c1af05c6381c22486d085c701646f3808901aa1b4414ac2231bf604ec14a8dee835f04ec6f782231bf606bc0368df10532381c14ac5c704a506be02c83231bcd04ee0058e03035e0a546f8829d1c0e01b4044828f1be630b402c8de700ae0a6c6fb81730dfe1e7c17187990e4202cc0bd813b1bd60e1c0b986fb0ac10b8e0748de9044637ec2818527105e37f209dc1af052a37c40368089051e37cc61680591bce015c14d8df702e61bfc3cf829d1c0e02cc0058e0301d237a41118dfb02761344700857902e242646fe8503105d04ee0d7828f1be630b402c8de7053637dc0b982951be201b404480d5005a04ea0b8c4891939002e016800b1bde05c414d8cb3001637bc0b8829b00b2379c0ba82231bf6135c0748de901da03ac04480d5005a2fcc62d915300da01bc6f88dfd0676483c0fc8611060e19c20b8cdf7044637ec06a80591bce05c44519139001637bc0ba805718b62fa20b8c00b1bde0b8401681f480172fd46f982231bf6112c70385c702e201646f3817509ae03a46f4808902f60b8c0368087001637c400782e11bee37d41c9833b070505c61118dfb00b2379c06a828d052237c46fb82e702e2228a171cc5b05c5112e5fa8df300b2379c0ba82231bf6135c04480d50526316c37c844981d2) (ReplayFast.packedGroup 6 0x16ea75dc139298a1d7275cc68b063d3ad6030843f11c5145e07b85169d5b03dc5134ea981ee20e2753c0f9025920e68139336817702ec41c4e7d8a7e03dc9c3815a9ac7358c86b81429cbf0b040eb8de29a0b14fc6824e43aa220c52720c61d166538f65ba861d16f138e61e882889c4743540ad4e1b832e03dc9354e1381ee2ada703d3290e310a0e14382831f75381699d82dc92df04cc4b74e0395662b3c6818ada9c0319a4331866f186937fe0738cb09bfb19ec25485490d1a532426d4dfba8e2436209dc0c90275145e29b85169bb3103c6ec4df988a653626fbc34b2aed37d6103957c9afb02bc6be4df38a7e4a426f8c53d24e137be10090509a2711ec6894cb98cbe32e2668c47519a137b605c93f29bd70ad48bd4de98a8a3c526f3c0691c25378e30e936290af187442b4d3d8a7e34f26e6c61f2965363630e94b484ab188412a4d7d86e2526a6bac5432581359e1a695309aa715148e34d518c3a4f4a6a7c34928c934ae2af93929a0714fca074ceb8be6063217fc52705fd33a6026910699bf05b4a454cdb833a0e9a076c18501be03b266cc5272141333e14c860f24fd32ee3338eba8e6732ec3998415081a101c6e24cbb9a5632ec21084191b9d32ee82284271b85083e107901a9973199433686f885370a6c0fb4cb38cce3f122e7c5df0b9d32961a4945a993b1a047c94c958bd24dea635c5eb0c89318e18e946c98bf19e42ea86212525316e8b1858298ab157491744418882479c21f4c4b9e2e3a648ba45cf8d060fbc2e74c498d1250e4165837927511d6e29c81390eb530f62c494ae864f0d4c193814d271930dea74819f034a24fc35f86c50c8219743448291070653a42a28837031a48d42358c2d8096437a615c5890bae1722611c08129bd30662ef81ed1fc5304e2aa943085d30d34174494d81ee25320adc0f70a7e056a606c3e90096426a604c5a51cbe2f6a601c55f1cd52fe605a855d0c7239aa5fbc55d243d2fd613a826f06963a1a5f9c3e124cd2fc6acd864497d3013c1f44bdb85820b722b9c57320052f4e18783110536088a39bc7370d852f2e88082ea92674474a8848a38cfa45a2417c3690e6e5172414c68105d5207e0eb87d488e30d4423848178d4a0b1c40647d590261ab43f487530fa91fbe31081d90fca1d2c3ead5c10b491e7e0d8866b24ed1e4e2758e7c8f2313ac2c1478fa3b618623c4c4a50cf6224a32dc475103d0f962c4867f0cb506be2c881b101d20f940dd804904c206ba3b9c3e10b751db62ea867922991cee33f87bb0fde4d0239bc3a307425524360432b89120caa394c02d00621f2c1f44727809e481a390c4571bc2431462b866d0e27012c903471188de150c22d84688e1f16d402891868e0b18bc797421fa36a1b0a0d9c1b30e0a087a386c17d0356027c1c146ff9f2656fca5746fb81be05e40a246f987860ff236bc61908be09ca224c1d708920b7a319c6850be118b622b92188c5718bc22b8e6a8c5313c494945998b3206c2313c6270c52354c0fe8f348c53081c0fd8d508c4f3cac6a782011e4d1846a5c85a48c1b1a9493c4509845e0d2c139448783ae0b048a641ff890e07fc6be85090ad23ab2284cf7b040a35d20ffcd67041607fc6c685691b11121e2438f311f6e15a47d94487890e13240fe8f430ad23faa264cd610ad2378a243d3491fcd11fe319920a88e3085c192444b8cf619e45c644499cbe169a1fbc26f04ea1acc1a58e3908d50d76237846b06570eec22d432386920e8a180c6b307450bfe0c294aa85eb199c337830e85d30ad41d042e38692050a14fd56d2b2a02d214ac2c10c3a0764195821904aa054c16e42898a7e03dc81384c88503093c8eb82d884f7429ca2741ef845e18620d8c4570c3106be042809f218a08e20bdc53f0a7a2dea0b8c66d0cca0c32084c47702ee1e62080c29f25e5025e06f81448127031c0d74059819248a2005c04b2a71002618f86970255001600280091bde09ec1448e1b19d5002600280091bee09f40844005986e024c0028def00132fe402c809f03ed0016049800b1bce016405b80a11a0601541008e1b03fa37cc7028ded1bea03441c98dff1bd6059c004879922821b8489f8fff020237e400380050da207b440b80968013002c6f3805901a237ac0b3806d00d62fdc004410180b202dc0508d031ffe01946fc84270822380492d8dfa8127002c6f38059016e028468180551bee05cc0498df31bfe05c46f782e7040a07f470281011bd905c60498109821237ca049c0931a06081c10081711bda06e46f7417180b2027c681820103f237ba049c17b012637ba07fc57902e1024e02c809f1a0637fc07f80931be503fe07f8d0282f70b840058de71bee05cc02c80b70142340c02a81fd040a08046f68e051be637fc080c0090f321b4437080051ffe01946fc8411012f47d46fd400980b237fc0058de7016e340c03680091be2040475490ab1bf21b9c7ff400b801605ec0898c2b052a002c0bd8113012e0fdc6fb4097812e37ec005817b022630dc17081ef1bde06c42e385c319bd06c602c80b71a0607f46f680d11bd605a402a91c3040a37e47028ea9036237c20f7c00b02f6300c0894097987a07bc04b8df283df002c0bd811300b202845f980d102620c0417a94a0812f01641508c4901a5016602c809718d503b628e8144812f))) (q (ReplayFast.packedGroup 6 0x1d4c410883d1e862372424c2ab0156073c188831b00c210fc21d85d3079a0bec424899f1fd63ddc3f688dd0ea620f2424c0ab00c210ec1e683111aa6063c15584f91e8620943be838b06a23d0c40d805f00ba1a2418a82bd0e961f947f582db01ee24da17dc2ab039e0c4418d8991135a19ec3478f7710363cc446842f18d42421a155d57301570c440e7831b27a2064c424887d0ba613e402f891f0cf20aac17880ab0db2081c0fd8d808157073c0c9831105560b2c178866906364f4448f8f4310421fd433c884910fa174c0e98851039a02ac02e802325724a0c311863b17ea4f3c11e858d04da172c68781fb03fa4d2c6a481b31a690aae188805f00ba0aac1a8868906290aae0e7831106364f440c984f9123e3d0c412877d10421fd440d875f0cf2212443e85d303ae246433a805f00ba1b641c582ab054a081c9b081fb1a6636040b382fb11fe19c425181931eee22c41608325278a085c439892291ff0b840c985870b96120c8748f770a9a22c243ec19303ae24640e684f900be01746fa85b70cda199448f83150bba19e49d74849839e0c4418d819327a2247c7a1881b0e96456c7bb88b0877f017c02e82bd0c9a4d72188c3bf03260c44492887d09f2017c47f8905043a0a8442481d712324aac27e92cb25fe2182424c193077e21f4188892511fe242c34182bf284e1d24ac5891f279e4b2c350858d109124160c9887d11fe0afc0e694270e92247c3aa868103da0bac1a8868524122484a4a48ff83260054011890b2666073c34b819300c2017c02e85e91232247c0eb81ed1ee625fc76a48f78b1211220dfc61f037d238e07c812a877f073c030831f09fe4daa188ceb9039f073c27c83bf11c62184494879110361d2c33d8d9300ba0c4409480f11dfe202445b8f7711010c460c7886112521e44412877d1b26017c1c6805305420c4444089a5039a3662471c05d11ee13ec75343bf839e238c4a3431180be0174185831106a20af43a68f6d039a38920e7c8f711fe0efc02e80f1039d0efe07884fb077d23fe47188f711fe017475348ff89c223fc9cf853b09f6218247fc95f09f6218480188690f7223743a98f771012229a47bc8f711fb493469248f780ba017c47b830b06a2063c27c88e327a2064c48588eb253d23de0c788e327a2064c27c887d11d641cc412877d134a0e340e682a10bfd23ce3a5939a91d723ac27984ed125123ae48584e7120923969c2886890f321e47cc48e3a11e02a404d805d09fa4934436c1ab025121ae2f793668bff017c6cc44f991ee13e4030805f10d621b42ff88ad9f323dc443cc5c71f4917fe47185ff0bd64dd2436c0150046238c8a185ff8bfe1a2ca7c84f910d6018402f8e0a90d717fc435887910da3ddc31788ad11fa0b0447593c5094a2392436d4f70bfd21ae47185ff09f2017c43681ed0bd618ec99f886a8bff17fc47144f989f22184471915100a6438447f88f700be17747a1831f10363ddc3a588ad22b607349ba85eb11ca13c47da44f9a2a2238c47b84f91d6a23fc2f588f3063e4dd47bb876d058222b28a8c8e30bfe13848d388e48bff23fc2ff90fea0b3081c6c544f991c617bc27c8eb4852b1f8c3f6914f0e8e1d4c14a4ecd8ce20cf4766482f86920da4a38882e910f19ec33e88869c03559c39b498b93162f0c2f28b5c9317177c2ec8b58898b13146ed898b20b1376614b8e00898b13146ec8dd4a29b4c3c79d4b03a7de0b6c3298659160541e683c82ee837316540dc85b69f270d4c7c9931f1e8544f6160874b22b620340e685870b6d27fea6889ff09ce27d2742c989110b4ab430045fb8bf62212717ce2f02a6053c7424e2f800a05347174ff58bfa3fd2707c07326ad17ee2fd8157029a383a89dc6af0af938ee4a680f71c09060689d849c801b38ec0068180a1d301ac89e414ba1d2052a007c569001d45161a5833ea28717ac0f2513ba2e201f23c9c67b0f2544e63388e2d896212bc01946439c5a5444321512988f2127a891c58502fe15f2883ceb3189e16e2880c1d7282a0f921e2c3c50d8943de1a5822f04e143d629f80f71a6d43a60a283469b3f01d46cf50d980d6454286ac4cf19bd003e23980c9001e46fa1d4ca4d14f20fbc53241018d66474c1d481a302013fae2c481d71fd542ee2f7958aa1734d0c34650ad86d240de1a4833e9c1740dc7058fd48aa715042a9852ca14f1b04aa486c287b70f6c6ba508b80da09e48a050839a2646f44bd50818a8a191423580cf20913c362f58f0d2aaa0f7283fc22f0de122868b3853d1141415e31082a703aa1842824c46b1bba1192823d4cf1436187c5e2504583ae20f42ec92e2a04f1acc35891f304ca11bc2d98644a03709943224fff8d6613ec8dc4feb8bb2169a3e0c4e9095215243e04fc5859e47227dbc62f0d7d2f2e5e5838a9f4704e478a88a50ace53343a44f89a6764cda7c3c4df1de223121aec6b306b93e160c28146900b1d843b287b30e3a1f3499b815b0ace2012706d0d51c193e0640490f709bd0fde1fb86409ef71b0c3ee85472ac109061208ea49e8719e42ee868e865711bc195846a876f0edc1c54f3d8b1a52ba79ac353058e0b6c3a487530e961d54412877722c13cce0be821e9e1b3c342da4f3183ae4ce2795c02f003a03e2753c01500423a9a793c44b27153c5609c8e2381ee388a786c32903ba) (q (ReplayFast.packedGroup 6 0x2b9c488890f10e6190483592f103da32d46518c61193e329c241819105164da207ec6a3062202b457386851696191c07e43958d461a845a480610622199494680ad01420aec84843118d4602b457386a11692018432986470c5e4a0c1a88379168e292c0f6864105d60a8491040fd86a22c7c32040ad80c21a843518369015a03f42aa8b492506005405680fd0aaa1a8c3508b490ab2156c03083692b660d2433490ad046602d40d490d081fb1a8c07e86a1169202b403083110cd2199435b900106bf0bfc30943118d4603f43508b492516018207ec06106d20c4431780fd25050c4600a8311015a157c2ae854700c20da4ad983490d521a843238b5106be2d7c95389af21850d7e00a806106d256cc6314311802a01841b495b318c600542e980ad0abe157403083692b661a841888b5f219e2232188c0150ba602b42af855d0a8e01841b495b30692433c1d2818f111a1aa43508b51167e4a9c62d40ad80c20da4056806127f204fc00a806106d21b14ad98349127e0ae40d183a4815b1a8435191d51691018635286a31542018455180ad031e557a030c6a506222aac55385dd0d4a1a84554806115160c445558a9f09d62a9c3828a25015a1aa432986470c9e1a34410881910461fd43aa87dd03da52bc175828b0ade05a43b843118d4a018454586a115521c14512862f0d0a562c8758311154e0dc40f681f719561a5c64d431189c2446a056c0150d461a94550806115161a8455480ad15561a145fb88b50c5e4a0cab3819385721902056c6a50d422aa43518aa10c5e02b407ec6651bc102b600a86a50d422aa40308a8b0d462a8454f862f116a4a0c62a86bf06e6433c05685d3111902b635186a515421aa432385470aaa2a8c27590c281531f64ab040618d4a2a7432980610e964bf2030c6a500c22aac3508aa90eee18bc87583512229018603086a5015202ae6818aa281531a943508aa90d462a842aa80a90cce3eda054c6a50d422aa435188d31541026e55e8a9e80c31a9454e405f8a821554029c4fd0af900560558015063a02ac00a83bf10c203f42a3805303261a74904836909fe4b2c48588e5116101763238651112500960d383a2804740747e880218b8e40c200ac01527a2005447591a72595005602e8543062201744308021128e25d400a87510f6e03dc4a384a70a664bd42614015804200540558317114e2f444a34021802a02ac18b831110c2009401180211a0624ba012cd031101008e030867d20e61a3c27885e3231624da010c31100ba1abc00a80ab062e014c3598861004a008c4438020804b02ac05680a90ac25172011cd03116d008640d874b01560c5c029802100460c84160951b22b60b540e6881b0ebe206435180ab015a02a401280210ac212cc361867106a20e4c2c383250daa085c1368a3e802b017418880ab266200544af88a70ed601742998947094a03dca26401581564cc4029853310c2017c4438d930d22208c3ee88fd031e00542b88e190a8e0e5c3614015815614cc00a8023031e15c42a386c3072e450c2ff405d862202a402f876b06be026c02e820d040a0e5471881271f850e5602f9501193223fa02ec09b015601741ca831707350176468809b0156017c02e85ff072e0c2c1cdc31101360e6c0c7876b10c2014c36185470a7a1b444af888721850e6e055805f002a008c1a6839b073a232a04dc35f015602a404d805f0042005447e88dd024a234443e834d05c60e64042884911ae189a43ec31110c223f405583170ed614f4368895f27ee24a2368d1dd0da222044d281d721b51b4629e93f68b573cb47d085691f390d7e46888e310fa02ac4828317024a24641af80c900be1b4442485ab0d6a2f5c5ee883b83f62f622d5c0ab0152026c0108015069a0b8c2d546d18156018402f805d244e0e4c5f08bcd17b22f3c5f28173050e0b9c06b847510761b422d5c0850b552466055805f17aa489c313490591fa238e43e812711c523fe91880aa91c702ac02f8bdf11a248c46cc487d86221dac054805d11ba23447538d731c6221f23b5d3ff2b3d0d7e010801501f2063c02f805d025223446c480ab070a01746938d3b1ae2059c06b81fb1b420e4c6de828705ce490c3b5835e91bb0174010801511c5235e0ab814d2af2080470a48d1802a008c46881de90fb21f46d1484980be212446b8d1903f6346a46bc1fd040e3a72468c0ab069a005401192510d69232e0ef8d989093017c27cce8d1a2e0804747447188163d7a1dfc4fd015601740d3812e862302ac17dc1a71aa50aae221846a839f07f476d40ab90920aac0e78311063602ac4c889ad05f6255a055c1cf06220c6c1558f770156267c4af894711ba1624252867f0d4a20f416091d081570c4415580ab09f63ddc02985dd1e8619e440d88190ebe0efc4a989371196129435282c10daa4f142c3899710e611c494143bf8cf20c4405584f909f63ddc2ee80531992075c243861d0eda235c1df88518c5e2272424c8490556254c428895710930aac0e78311063621244c889ad05f7178c17d48498556073c188831b109217742ec899e90fb017c43e48498cfe0c440e788491eee13e443082ab0636017c02e8851133e232c3c884eb104a3bfc85c877d01e204ac0c7838d10fb081c0fd8d8a90a30c4405581cf1eee0c6c030885126b23faa428c7ed0fd2) (ReplayFast.packedGroup 6 0x2d344438b5716aa23462c6867f0ae712940298eb1058215ca443c09b04be017c5a684e3094a2bac29f88d10a8e55843ec87b11d62130a1f2cb39094a0f9212fc25f165e026c0c88b330c3a2cd446b8b2d0a7a221a46ec0f710d1097e04d819111ae14fc0298e8b0c16097c5a08b5f094a1874ad5910284bf14fc401861d1a0622c20c8c0150c5e3d2422b8191052e300c12f460b8a7e182a46bc0150aaa17e4a7481a5033e24fc1b042978c5e115c3168de10476199414b928281fb00542aa85f901f9221e74588868323005405980a101620642468c62f23aa1afc33386650d1214ac95e88728c172d6459d8eb1157912ee310805310224c5495287e703b212ea1cec62f0aaa0e7430591d50cce1a2443992bd24d922d679489e2916314fc0298b39114f03dc9e348579d82399a3add23b0a59054626f835302a20e2a390d3150c9649e2314c31d26cd02ae5528aa70bb22a94055809b154e16243398685153a18a4551853b0eb61874554862f0e411d6e02988130fd218ae0eb85a48c5300542a1868518aa15541df8a73241218aca7484e1155205f454f9263094a14fc84983cd10ad154e00a85430d0a15549048de906e63a0ca3a923b0aa502ae54e8aa50136014c55580ab058e2a8ca8e853b1d8a28943828aa90c3a2a9c2ea86790c510b1e2aa935e81572aac54e80ab002a22d42aa80fd8c5630da04dc05301361d6c46b88a711622cac5978a47166203f416348b1914e026c3ad88d711622342453c8a71539235e00a870526f60c641b788db1e5e52b431b863b07420e9ca7a835c916322c45258b4703ae03dc2c485d9181252ec3108b4911962792458c8b71162129c02982c7169e03dc7d188389163294418e88b091a32d1475888b710723e8c5a648b78d0a5372458ca4d116e29244dd861b29463c5a453c01501361d6c02988b5154a2a842538aa7100e28949bd83191e5e21f631d8ff8900f075c2c482bf2876201a3adc09b0d0a1d6c5958a9d165e2cc409c82c103ae17646f1880f250a2cca3adc09b0eb6355c43e88a7168603dc4348b36914f014c25388a715d603dc1608aed22022b92453c8b1114e129c1f248b1969a229e09c81971c4521f63428aa515162a8c0cb80f7154e075c2ec82df27d61d2c554877710f90b1e2c482c70d0207b42ec8e55293a496243ed28507151d6e00a809b0d0a19cc2a286b52ada0d3c368943114e64824a74860d0c5e0e04931835c8da300544ae855b132619043178c23127d183634292091e6653a21f2c2c100a62d3c59c883d0ea60f92053d18f1079026e053809b153a2cbc4588b348137026c3068e8b09c215148b6460d814e18343688b45169627940ec853f01ee2f6c3a887b71b0e2cda368c0a71d5218365528aab13920e6e3108cc8814f026c46588a707362ccc5958a9d165e2cd430e8539014e192c306439b8136229c46580530da23aa45a28b4b169214fc30e8811103a21f2053c0530736029c3ad48cb856a4c4a1cdc0531022207471b8a5116b6162c1cd48b7802a45fc15a82e91b920dcc0d188268da3026c5508aab18b21b443b8951c8da32a9415a86d10c3a4c4c55446d1894e014c9ec409b81362a745978b350da222c64f082c103b21db459846d181361b44453c7711d15221e0298811103a1dae71b8b308da32cac29c8b35165e014c3c78b330c3a3a54598409b8da2026c3b588871696340c5a148879d1614dc443861d11271e3c401488d847a3a1c14b86c0910f014c1608d4690fb38dc5a3476b96b2340c5a646d181361b443c788870a8a0d3c3b5907b09c221f489d486190c20212443c053168a2d644f48b570a6e187c9398b3a91031514922887d8b0a537c06690df2092218600e90a09093188430e89ec8da3151404d86d10ee21e3c3b5c53f00a6200c30e876b1696112c93c4803a7ee2d7a3c7c62f06c11dc600a895d0a8a138492291230b0a15644c995710c811dae253813901ee4cdc3d787b921ca1c7c28892951d491b462a2809b168a2d6429b8eb11e2a4e7c0c784e10b09026e5558aa10a6e03dc04d4459802a55b412f439b858e19f440140fd89522ca2056c01524ee0504469845706761e3c30b909d00fe315a030c22f1e8a07ba029c6a1015a03f422c86d115de2ccc02992090a8e15545a893970735014e35080ad0da22bbc1a8805316a2018459983791c36294a029c0fd0aaa014a3acc543106d014e22c80fd0a82014a368c06108b21a1433980fd0c0b18bc368439b8d52194407b839a88b31a843028b5f276e1a843028b3301ee1162323c62f1bc118163028e8b0c0a1404030862f179203f432386650da30e5494146478c5e378407e460581fa1814305c5410aaa19ac33285290c160e72302c0fd00c215042aa862f0d8a21cc1ce832f23d517fe2d686708adf164443944598d521a84353860516bd0efe2aa857c873b155435f439b898643ecab043958a86115c30b832f0d690a2e0d58aac832311645fc40fd83220a2c3bc889d01f90a2e14585d30d46064403086530c8e20743ac868f169643ac1a88379168e43bc52540fd8d4603f45a180ad15ce0c460cb838c851718f40c8c6a30d4218bc5a440fd8d461a845a4862f0622199435186a11692018407e82330c2903f600a83950d46244c07e86c50ab602d405b831107fe1a845a48665168e1a245258563015a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x241e1658189030a024418a4903a74a0c52448c549112122fe2b0821e916b18bc3689430916318bc94191d50cd219941af834090930754a1b47f9857e1db23c7c68911b60c5c62a855f07ca23f23b8d1230ee11de62ee8b548ee3536c14f476b869e1ad2368c5590da105760ae85148ed308649dc47478d120c5c39b47298fc61fe49dc454bab2a02d225dc09f211912d61b7876911ad0aae2ad86c281531b0ca3786c080bf02a402f83692b660aac233c31d12390fc60288710872b156c0ad956511a10aae02f80a906d20d242f882ab033a3c4c0f0839529f6061433492831a9d0e5604e80af06d256cc1a491d51e8e063411c801b0e52021423442ab86920da4ad982ab05720ad41f288d10d821b1433486650aba122481b9001028a00b497542ab874a068c12fc8d10c7d056e15c83e511a2535a0a1c36908ce5172055cfef028a0b4ca2f40a980be02a45978ae3015613840ad93830ba62cc40a18b2d03ae14f40cb93eb18962ccc2cf89e08287050c0adc0a9165e02ac7458b3509c224242a28771248a16144f089130ba63532055c0a915c62cbc02f80ab0ce6056c5968b310a7a065c12f85d303ae312c9f589e116660d2c879854a84bf014cac58e411e09056e05581438ce602a45718b2f00be15141f888371652151c2aa8b3113c22cac2c48f170bb214e43f1905721ca01e41559286815702a45718b2f1206241c59a876b104620943ee877d01562cb429e81972ac243e41c6857508ee05dc13e92b6815702a45978b350ed6206c484805301562cac29c87df0c3a1e3c59940ab8aaa0e7448c40a981561a14339825f01522ba429d8aeb00be014c57681d70bb24fac577862f25060e541bc8ae7146a129c40340ab84be02a45748d0315e102a612f80a90286017c27093830ba6423c055815b09c6014c59e831b01ee16245248449096a201a0adc53f00a62d3c2c4881f01ee026c30e844913ce2d4425a834b045e50fca1a8a4c815714fc5a68b551d62065c18d80ab149e1c643bc82bf25fe07b40b09175054201e410d89e926aa0d2c7644143815219cc02f825f0d0a056c0a18543106e12ec30288488977150c29f805310221ab43d98747116222d425d83cd117e11ba0a1c54b0286187459f8b51169203dc0cb85532005050e29f805310221ecc48b80f70285245e5a195b7266d152e342862f1e92167c941943106fa251a0adc91712362d3459d8eb11a7a065c80187b90f621df438f87d9071a0e2c0ad9561019609f40b7854b0d91251e2b080a12a7a209a00ac0151b3d24fe00a8e0e927b00547004937802a44e2497c0151c5920be00a882e820300540804929802a33a2492c015214d248e00a8f0c923f00547ff491d802a51b239bc0150e6d246600a8c36922700545f84729802a1ca214fc015053d11fe00a847e801700540054911802a3092487c0151e21242e00a8994904f00544134905802a30ba47fc01512790ca600a832891fb00547fc48eb802a3a0a472c01528f1238e00a956291af0054ab348d1802a24fa453c0152a910f2e00a83ca86cb00541b248a1802a544a449c01529a90b4600a82d0910f0054a3947cb802a1f2a1eec01507b921f600a92f0905b00549684803802a4b7a39ec0152049182e00a89928bf300549314573802a42721f2c015219d0efe00a909e816b005405a4033802a00ca0a1c1970a76014c40888a121a604cc40481428153097c02f860b015214ec6718b52815302a45a08d03167102a674584a5077e2d4cad5900307ca1ec42a380a8877f19ec2b986210c3a200c1df859f8c5e4a34117866d0cca486485b82ff0d7d15ce02992788aa743ec8c84467a90a1b0212fc01500be097c34294db09fa15144ae9123053d0fc600a86852ada536ca18920929d20df43179263031a426a12fc05f0c16097c29f95ab168212941f285470aaa15645a586d113de076423383cd098e1cf43da8b5f0fd218bca0383f088cf151429f92352126110c03c850f0a2e1f3c270871f0b0a063c0b043e580a64fb45ae944114a9097e29f860b04be188430e83bf0ee2224a1dfd23313c5097e02987df1022206c86987b30b3d026e310809a8287014c416871d02c201e43db8891254a440c99b8547079a128c9f684691496115c227845305d902ae3d990031675026e0ec90f480bf026c2a1825f00be050c59780ab077e18849ea89e0877f411459842958b12075c2d28f6b0fd9050e04d85430286097c02f80ab01360efc2b993d5052a0f9446e8a49167e2cf42ec94ba87cb00549bd831922163cbc233887c852b2d445a789e7052a3c5a1dfc5f90aa5050e59d891d00be026c12f86850156050c5ab8553169a0c74468941c8287097c055809b0c5e304c5a68eb110d1017e04d854300be2cbc055825f0136014c0c88b3302861874596853d1022434c41e405f8136150c02f80ab0136097c2b981430a7e0f941df8b3f167a1764306c1d727d50efe1df84a500a618745ad82c101ee44021dfc05309c6229a0a1c0150d0a315433985550bf20efc3618a73028649b425794e90c1a0474812817d0c8a498c34b846f197631d41f441438306050c2588d628ae7064404d405f9676097c5aa809b0156017c5a6867f110e2d5c2c68572910f097c4438b550cfe026c055805f169a18bca18851b0c26161c2b948879676026c055825f00be) (ReplayFast.packedGroup 6 0x2034162853907621b3c00984ad0f0e13b41eb4dff83b616e26fed3b516fd35d61ef8d749bf319f4a1386d903f651ea6f4d0a10319379e2c681ed07de17323b9c5eb0ee51ce62c688168da7571429e8f5a8a0f19f4346881b0fca075c9a745058c3a41cc40c86a10cfa0afc25c9278850b011493e858b0d4219f415f880903a23a4c95183b101b21b4c3678739095a1414283860124d2137c142917690b3187c42c498b87de13aa483c3ef204123f618b88fc86ef0ddc48344b586d212d2368c5550da11de63bc898a9bb3032c8944dcf8cf23e4a275c4eb1bf90f1e24483c68cb7030432d4061869601826e4c5431bf130de2c98c369b870ce46ec4303860637fa629c33b2ad51bfe350911e8c231a0437f45e38c421842243c5e3090d031e0638c5280b305ac02c48ff9aca23fa6d1c6a5268d367e31094be9b274f8c6f34905ab762412472d47111c9360615f8dcc8973162c58884b90da935c629e8b789aa714fc29c8a589a9339dc579480386fa0dec4014d3d8d4a1a845184d3b834604a2695c753289d257e695895f14b534ae27884eb14ad349e29f853d16ed343e15f8cba99d304c406e812e97e306747894b578cd619b433280ef169b06240c386c2969319f433c8a7e879313c41e4495f89ce29922abc55712be02740508ae692bf257c2e9948e95af04fc56b852d0cde53ea56bc13f0a5d257e5ab85d315ae155c12f8b5717e2257c2ad819f248d2d1e082907a965f0634296425f803e174c305825e92bf174c5a48b2f168e257c33c8b4c92bf2cbc2f1895e91f738a4abc88fb1dd5155e2e98b570aae319ea478ad78ee60f845f98645228e164c388494da8364f22430c5431a551c868d38d1a8aaf155c39043958d7a0e522abc01f0ba615146748645291e0ae41f2855710c11c862e98645054246140868b2f0a7a2d243458721168e0c7c871894d071a460c63387770cfa27043ef494d832e2d1a390cad70ba62d5ca4786450c7a2cbc29e8b49021a007c6a782b907ca061409f818d1826349c3488085103611a43d883cd0e42253468d47218d22206c3d892790e4251fa56bcad7165e14f45a4810d1a7619f44e08d0e9a771a94348927910361d2c4528d1a982719e46094d27803a3a6c1f1843c95af178c2ee8ad6968f178c5a34d2594f213c452f4b498bc61a2c5a44b2f8bc62cba540c53f0a7a296a2abc1a10aad270654089c10c3a2712540c61f0c422a02430d0810342495443094e886cb0d241b24d1ba0fa27dc30f8b7e9a2f14f429f8b749a1f0434aba929a99d318f431b864521c60aeca74955f13d132ae35286a115b9304e33d867d14d12d5ea408c1316ae469a609ccab182532ee29f80f7128132d625381be9957176c65584e109e613d44f28b769957469ca404c1392a617746094409a64251ea055c185015504de09b84091b86106c6e74ca78cea41ea390c7210ca2130264fc113025131d627684f316c5224e0d1889298c702bca304c5b9d36481435f4c3787be16d2601d30f18b52fe6040846a96ab1a249de49938a9615642be410d96aa300c1f0810d16aa2fe44c94c0396aa300c0864993803e2d5461b81cd0d1219d434585d3180616c4028912107be22843388c6306a20e04322863d0542234435e80d129d2140420989932a9d318e5ac86890ba64ae43618bfd18c612cc01686432a05318e00f85d30abe234432280cf18ad300e5ac85d30b6a164ca478c6297f32d6434489ad06de007c2e98bf900a20f7c450831718052fe62e985b50b26318a086cb550ba61dcc00f85d318c22d64344810d055655b405a864501a2033caaf8ee2821b2d542e985bb224216dc5fc810d0d16140400f8b55186e52042e985950c8619b434483150702191431e88d101a204ac20980f112a64e7a54cc6a50d422a62631c5d30c8a451c3884c6186fe18dc95c43dd806200bc00e83dc98b707cc147826c98b316445f94c4da46216022abc5570b0130dea4085e709ce539a617c239051a495a1eec01f0ba60f7419485b49807300c0dc830c86db0c5c1b6810f821e0c2a612ce9b0c79308e8c58049262e11a2609cb4f281e2cc25fbc66d17ed300e18681f32a220ac431f4bf9803e174c3e5c5bb07be1f2a5fbd49f0b6d2fc62e9940297c3028405881aa85571a241c082aa97b3178497d4bd58c464ae25acc5d32b15160e2c18823104a1f743be8b58969b065c5a64bc989e22d925acd561108a43e25abc4e113c92d563bc8b550bc62cbc2ee895e96ab13ec4f24b4da92e460a5a4c5dd26a52d1e2ee8b1c968b4c3c980826c966f069c8e349918d4a264217ac2f504452cbe2ee8bb68ef3178c2f38778847708ec30b4b1f87ca1912430c86121012bae09582f902612b9e00f85d3157b182c3224aa586fe02d2550c37506ee02d2545c54318ae14a403f892e8e271194389846a949f041489649e98c8a033ca6f49e5803e174c4f249e7a1c616124f2d24512261c224e4c11d0b0126be0c580b4935b236c2488f2e933f14e475d454b89f6448c2a5432386c60c8a4cbc53f2465265616795568e8f0dbc3a34993a0e20e224c8c6a115b125fe1b680b492eb129407b8e050985257e6818b7c86cb0d9447249578a6e129ca63875c92a714fc29e8b2c8943128459749478c3a313248dc2171bd5245e07b938a92130da4941945d028642640c28f131a9d)) (q (ReplayFast.packedGroup 6 0x2e1a590cbbb032e2c8270ac4e314c507160fa906b038a21ca707c3ef183122460cb889098cf17ac6334e058bb22f1a1aac53d06a9380e29f8b869c0314f450b4dfd8abe04f4a784df99722400c5d54df185424fd26edd4eb0881362e1f78d8a9baf2da45c283ef1669370e3178dc32505374e5cf8b8120062eea4c9c4fb132536566ca8bc495231a8c3528a909b972e8c5c284e3177d1b360fc92cf0d99371e1a989d28a1b1a943508ae083d314340f486c09b8b051c0c181850d85370e90886be90830ef44204dc180ee02648244dbf8b12172a6dcc53f0a7227ca25cc4b908c9143e2879287094e2d8a692c6790cfa34926a0c589102d34861a28daf012d11c66908d41083a11c26d8c0af047236be19f81830689360e976863c931f428c6c18031131d36ae27d86b32b29252e6d78dab129536be81c8db9082a40ea556d515155936ae21084071b75365656d82191435362e2c485c92562169207dc8a301f5263e2cb898e9a17342c214905b1ba536266e0904308224102298c53f0a722dca176c531267a0bb26c1c3fb25aa428c059823a8e571cac6aa498faa32184a4a5cdbf081640fa496c6a30d4a2b3230cc92d1296263c271896288ab115430c4d8184363972675d1e30825128606684688857128443b44258b6617c220fcf6908223d8a20dcceb083610ac20f84251b8933ae20d8ceb084210646ed4ceb9b96109c8274423805e0fa220dcceb0846106c20e8dde8847375c21190609ae716542dc4d71a0d647b43784d1f9a3e35fa6a4cd85080e360a6a3cd470b82170c8114d479f9616fc7eb4d1f9f9610447e74ceba0a6412c2148dc6996732cc9b28d7304023e42659cfc320b23de263acd731f6210447d64ba9835223425c9cf9908223e72395c72b1e9d079e2d981e689432e4c10084a097273fb47fa8ffa96232c446c4840d1b092c4620a84271fbd25be4b78d8a942b362c7f084111fc927a69db8ba5170e13945af499798264a4a4b7cfdd08163f82442c25928d11316442934e800b00dc01a8004833703040cd4137826e131239ac4e1084210547fe82071f51083e1078735202636c243fd20325da50c239ad37f080a36aa395c41d1e95085639582148e431d5c64e46018da2160214fc54505561a244ae8c61053d15fe3f287fb1312526430045218a7e14e45b641d18596372445040d98cf61482009c01301b2144c00980d902ef29ec6818a6081b305dc00980d901fa354a06cc55700261a842bf861f03a203640bb46cd853a1b022bfd1690cf619346a38a5682ef05dc0098a8082ef004c2ab817714b6265c53241d1937a265c4df417782ee340c52b417783a2257c34988250efa208c3ee899702ed15d62a1934482ef19ec4af887f1106065c87c9561202215d41a8827d02ee151c23b8a5f01961b142bf86c883a3340c51b40fba8122972009c5570cfa1cd436687210d1e20943be801303a203ea49dc53f1ae1004e00987350cfa155c347881b0e96513c48bca151a0627ea45dcbd113f51cd6009867d0aae0afc39086750d9a4e2c39a8545117620dc70948bb8cfa1a3c40c875510361d2c4f447358cfa004c2ab86cd0d1e20943be881b0e2e571c0e682bf27161c8407b8b7921f240441a8835305422adc1a5827500f2020c6f881332622221c33694828d9b004c15f867d0aae1b32390c013057e19f42ab868f2716206c3a580f71bf91b3648b8afc8bfb1d2c9da44c78caa131a2c1c1cd2b8d14163348e871b861b021aac539174d011630f88ba80270d54009867d008a155c34788250efa14140e8c4e10e1225740c7819f03a11416ae381cd0d161dcc745435580260d5406c80fb92ba155c33e868f10361d2c40480f1057e1a2c6538919069e156c2aa888129be15e49d180fb257e044c740802d00320b4c1a88085068e027c4c244a19b5e36dc2fe8d94881303140324355802601142ab868b2b8e07343b98501063e0d5433e84091fa20d4477c81f709763d421aad1a70cfa571ca9a81fb20210a16ab0896f22cd0106254943a802701142ab804109c219f4347881b0e96004c4a68bd10cfa1a3c412877d0a8a24ec2c29123031e07460d288d12795054663a84a0808301142c180410e4203664ae80d88083155c020867d0d4249e429f8d450a7224642aa8b6c808319f4347881b0e962024ae3804110321d5415f92a3104a1df43fd875f0d4218742c58ba924fa36040e8850524f23a4c162853902b20a1425581511eda1b341aa87350f3a45dc9dc94cb24d1160e33e80450aae1a3c412877d10461f7458891a70d162dd45b190f92ac20d4c2a385490b06380c6758cb316d92c4633e8e8893d30d4c6fc44df86a6137c0a695a289db13b48738b9289db13b402f47818fea1732283d12d21c62ab2022c557008a19f4347881b0e962f4441087f510361d2c33e8af3284e07343b989e889734c5c21d40458aae011206cc6d11231011633e868f10361d2c06c80451cfe141a06ccbd115f10116201867d0d1e206c68f867d16221a3c40d87e5269e01143fd927d0b16187440c87550d420afc0e888a3254620346a484b901b212ac3c049e993d22b8a42cc6a110b127a66f38afa8f0f18748b446cf93d20efa256c01902250f5e1e690a8802719f4347881b0e962024ae3804110321d5415f92a30ff61a8430e858b24fa2c440e88e771146) (q (ReplayFast.packedGroup 6 0x400602a805b1b593e5e90192ed0d7d3dde7bb8f96859f0b3c86b4ef78886131271dce3b126939d61ff92ed2a9538be33f90dc9c3b38bc77b8e2f1c3a39d27ffd52b2a2243aa7fec5f904e93fee987952b067d37feaaa803303ba1f2a2cac5951bfd3fe62a193d49feb52a435f4fed96ba13945c24fe5855626b41f288fc98470f843b98bf324c2308c19448918d462242291c6750d1218bc941856f0d7e23e41c083792816122429185609fbf1a24941856f06f24322685cd0b20bd3f7633d867917293f0e2c88de0997332e489085b49f6313bc9594fad83e652441114f3b87be0f9c45047378e6e1acc59b4f21869650e2747c47f0c793a16ac182190fc61ca48a786231e4247f272ac6b11fde4472712c0f7170d388e07b8b849c3f03dc4fe4d8b8102034a6a8c34d0e6d349629e853f13e91aa659c8aa30d522cb217ac6870ce60bd41854c39935a158446d4c2b81421144824499b83b2266a3dac3d10f69266e2eb8d8a864714dc25284e513350b5e165836305ae0c8a4ffc5f904e11ed61f7867f217e43743da85470fea27fc35f4ac5894a19fc4324805827220142a649038d12240a549c2cb06f24a3a548c14d22f12966228823a93ff188c615495f89f6151425c402b88860f347424017802e00ac1f4955c821f0e04087490386f23cea1e4c3c91c4521462ae956e9017123424786c48f9b00c49d544bf88fe12fa0bbc34d12bd010602085d302ee1426ac5801283230d2c11785090106020422a807105a223946d7880308fe114430b404182ee004c0c88f4900820d2c1178df724320df42288e8e808305dc009819112061f340bb8013015a304c317804110a240423e6c177002602b44818c130c5e0104347881b0f8e1d2c9da8e25147501066098177002653f43e6868f2716206c40c875f1016137c5628abb15a21a8c020480b945629e4a33858912291f365488c39152628f45858b17160204e42c484a9101639543e685470a2a110c73549038b2e1b448ea92e5262506464818a5902ee240c00980ad1a9a355c40d874b13fe4ed47d640ad9e9218bc0c88de10cd619940569282920705dc009862f0c823d242ce8d2509f654f42a289029a4b18bc62f863c92071c24481873d0cca1b0262fc68b0be105de0bb8bf996b2155a48bc3cd1aa1089e6f582271acd0e561a4836928e241ec32e945d072a1b022bfc6230afd05de0bb88bb8c3a33220bbc8bb1196245c52c8177103529663498d250d1d05de45d88cb122e1d2c9da8176922f245c2894a3f8a8a4cac2cb8ba92511272e17d805e92bf150c22b90f30cc2197c294925d1bc206145fc847e922f075cae341a98692151435a865d0cc60da480090ad28c6517436090550c1e06a484d84651c3e0e9245dc8bb12be3b6c48b495f9396144c4af89fb0a7e508c4be495f8cfa15143f7881b12bd272e4ae81a092bf1a34270916c917722ec4af89179a9a245a4afc59d12be19f40c88d571a9a27fc4be868d139628fc40d495f9502064452c86a312be25f47d68c5f14bd22ee2a2916d09c23ec4289867d0d1a206c3a587ef11753ec603d81a19f624c4c0d0839702b53ec6a7485450c5e4c4c950855903260ac405a4f91869a0ad47c8406188ae07bc030866b0159282629c853d14113eb64be89bc94b329646818a6e9f5300bc0a240bd859602f222cc689055618bc7a48458817b4a3ca2b80bc9e6703dc16f85a1218d30f61bc8f328083162402046a9858225d2300c5d91879165e2a286008a0b071c282405d8d520172088c2cf02210f1e33583c688ab165c22a491992ba2462629c33718a52a2e04c8a8a82bb14e40ae47c18d461f023c9c61d0f25385e0648e1684971aac1254b5586de2d524bac53f12e93e8e0b690e8900b03dc4024fa183460e9a07dc0fb1eb513ce279897c9bef08bc6fb8f46844f0da41138f132b0e17e47cfc63525113e769918c9c998b2fac662820719193e4e18b836305d13e4694489478c46251a7bcc317064534ae69587ec9eef35a42058f988ff3075c3fc4f6bab1a405a7b4c07300ee14b27a8d0b5002931261b28eb518913d3e344834b06f24534a1a4f4b8d4a1a8455b4f45894a2452799c62f25713cc624987971ad93c467379413261e3c4278cc0e3220d3c469d2830a9e1b0d241b183a09e0b17ac745473786de1a2439b4585886e16124bec0f712fa432c3464eff886e04c46748c4e9dd703dca638bd09db70d241b488b09dab513c88b8f429d9316348e84ec59f3e36cc1038ff6975306845d44ec1a7ba2f420c0c0bf03011b5e1a5822f0dad3aee35982749d73067c0d2847e93cf074cae34903aa86279a1b2c903262108c611883649d6b4c3ca494eb1a61e3662754c5d3252e155a753c5410a553a961028fc282231a240884e95826e10f402f4e819d0238a2749d49122393a3e30593129d13099c04088269d0742d435f4aa587022a92088c38102220c523cbc4930f2e3612740d3eb1c351ca6394934e9cff1c1c0a24e67876a4b746894e5d95aa2ae42718ac29c0b086478c885f0dfd35067028bc4947f27dc4f989f9147e350271bce371eb53906982888c9c6f34948b44e3188864802716c1d527cd132e26582ee9c53493c5c04e259472186c511493d927a29b433f8a86927b1a043418ba291271cdc1b98c55112624f2711d3b316f1386e5d28bc109c6) (ReplayFast.packedGroup 6 0xd2c1e2862f0d7a4fb45e38a8701ee1a84a46861d02ed11f61e28b8515be26c423e88a50e92453c2a68139176615048e384fb034a242a1e2cb85078a2d741ab80f708fa2b7c98486751996307c795812517d24b544a5447d81ee14fc45287510f6e2e8c7f69424878b2e141e28bc306ae11f42e981d701ee0b7c3a787e9269e18bc5e3447d8c8a041483d89b1123d0f164d885eb123e329a1abc641055e0d5c56f8025164a26c41e2860b0556156c54386c50d7e060c3338ea7176604e47118f80878b02c42ac83c486af0d2c5a3864082ef329c5e14025804a2b7c1b481771e260ad44d8819d0433068c4134025970a05dc2638675069a03dc0128bb31c962efc01fc869174500960128a8702ee131c5e887510e3a1d248a790e501ee19d41a68219047e26ac09c8f15094e255c93285110a9a057c0b5847d06ae00fa263c17711962f0c5e381d702ee0ad430e858b0c8a388c2e98c0886c702b45e34177970a05dc50f8025150e0afc5d18dcb02a90c2e3db84c6836309e470b4177943e2e8c0128a87057e2e1417d8fed02ab074c4ba4025804a2b7c0aa8bb3170a388c2538f151072267c27085670a8e49145df4155836205544d881768363009456f82c106162f0c0aa8a1f29ca18848ad8749229e06c410b8f8d152a0c94099813906a22ecc93b86670cde4ef20d8c155004a2b7c1b18bb30b321e7c0d884570266492c33686650c2e203c1a88e4286c7009456f85391b450c2e0aa802515be19d4185834d04322e8c1b183cd07c22e147f6828886c703a40d781cd1766456c09c84a90e922a5487282171c621452185c02502aa287c56f89b103a6546c3a4914f0616085c9878a9523fa04cc09c8bb3035e49dc79d866706a24ef2185ca1f2a361d248728591240206c42218bb30a7204e48e6851482ab0dbc0aa42198a7a14e45df8e4b176505565e381552776287a0aac02515be187c10c81d31b462a548ad815523b102ee9078c610a0a26b446d888d03d20c540c481bb1e2617e46b34025862e3de409f8e6f261e3c34442834906c60094185811d1b96543a01fc03f0175106e675841a853b0a74980493f81ee2caa46ac0f714c5073e0e78cb2883f161c2da40ef8cd619b4077440f881e107a318c63111aa356c2068d5c91ab104420a8f668c633d7c6ac84271ec1103e3188417081e356a318cf5f085235620b8cb11142904fea098e6f046604fc30781710c820ae449f8f7882e3114409fc3491cde08d41658ffb06c604fc18b8170827f0d2473782cb04662354a0983630c2618c459f813f07ca0e942fc8c56967f0d8c18b8f10967b01442344b3b83c2324459cc1d71653074c50d402f805e00c46d84ae5a53237ca16bc68706320b5c88546d78b221b5c0744a9f857e07b483c944e949307b44f1d44f054e4592490c7b10e9639dc29f8f328b072484572858314923cbc311836f0d122cf43828b3f0b1a2ca4174882f13c6180c54f4b2992422b942c183171491180e30f86028b072ca45a0858313c63b5459e4b299ada2cec4908ae5121b17a4314458392422b94465892115ca24345a08583153e2cf42ab8e7b1e26069c59c8d03165139ee34083511f3924364908ae51ada2cec15a85e90c89160e6b68b3b121a174c2f48b410b06279c4f145839ada2cec48685e91682174c4908ae50b06089a486c92115ca500c6b68b3b12422b941b48b3d121a278c0f6944f0e9e1cb432282a10572547c2ee8b4128424824ac588d1030a353a490cb291f82278c7c583851ada2cec48680f70a7e39ec59c89210d120aacab6860b0c8a17a45a0939f053f138414f49219ada2cec0098b410d0a17a44904e7b9f82278c6b68b3b01ee2cf40cb8d0316821a14a1085e90c6e1a6c9c1955503e6511c09281271cf607b45244fdf854e35827e0cf8b167e187c0298b291f57074c87a4f8b8c5e35b459d86f1042e2cf4a108b411f162a7c1608f431b9e206c524875f2b024ae27c5cd6d167650845a086f1167a41fc11a89e31fbe3b545244d6d8b3a017a6b0c1d304a131d663a8fab084e10346b6490583ba2412101c3ef0405125606b8494800b0014032441f883e35826d4cda91f8e08148074da585a20d1a6cec34f1b4a0d1a6c2d2e90c7d080e6ce8f3f1baa080c6c24f3f841a08047f14d9da00a36741028fc09db3032424f4e2780b601bc23d91409b5b1a5c3224d338f5610124ecc1d703a62762698ca11032e27624fbc1d313ed2f6e5d981ed14e91e5e07b813917b64eb493244558d661e5c5438a550bbe29b41f7834d063e40842f8845504ca3af47f98fcb040236b222ad59114aa29b41a6831f0d662a1c1f784550f2f428c890846488ab3e6422a8ecb1f9511560fe8dac86cf0d2c33a80610b2241fc117938908aa239416889810e0e41dc1b3457f8a8a191432085d30afd12062398832880b1014ae6435b8e0244c426b84811c4e0d6a249c03b00ca56bc0608f3e839f073c2498d3103f61e5c2688d329a6335b42688d308927124c103820126ed34d60be817f24110f0e1e18c5a839f3e2c2688ed9039e34d24e6c3531399366e39a8f8b080e366a6ddc429081e36ea809d06b1df209ba211c019084536c66d881452211404614890ea9b4310346d04f8b8f2e3e2a78ec29b23da43aa78dc6951c3a10443e94e539a963c742088f1a9ca3394468684111ca5)))) (q (q (ReplayFast.packedGroup 6 0x111607287a4876b10d4901400f9f9e02847e9800f0ad2159479b8fd101a235fc7df83b51f9637bc21a83fe876b3f4c1da8fcd013a027c0508fcf0ad23cdc2fc8e3f1afe03447df8477088a08fc12382431ee23eec667927f1fae17cc13f883523d21ea2222c09d013e02847e785691e6e17e471f8d7f08ee106405b8e7310290ed67e785691e6e03447df809d013e02842fc8e3f1afe11dc20c83b50f0a205437786eb227e1dfc4bd854908891e167e78419016e027c11f824704863dc47dd927f0be633fa007cfd3001e254c71f40e588321b946f6400f81ca3f2c02d8fd308323f3c06780cd1f7e3cdc4978fcd00de003c7eb827f1c2d003e7e683b5019a3cdc0678fbf1afe016c7e78fd30832188c00789571f91003e01d84810f4a1e8c00794ef040e1e143cd827907b21ca463b49579f9a01bc0668f37019e3efc02d8fcf0832255c0d88fba92af012c067809f1b32098493f81e30b66545a497cfcf08ee106405b849f019a3cdc6bf8fcf083202dc4d5873881cb3f4c072892f1f9a255c71f89ab819e3efc13f82791fae3eec0408ccf1b31255e7e989539afe3f3c23b8419016e488c20c8dec925f3f3c23b841902121e943d186e50f0a1e6c4978fbf019e1e7e3cf8e3e925f09fc13c8d7f20a23f5c20c8fcf0ba602247e4803b075e31dc1ec82070e51042620c8fcf016e1262072cfcf1fa611dc0728e3f019e03347df81091afe3cdc7e78419016e1ce602a87a50f421b9402c800300c9042620c8c0b1f9d03967e78fd308ee106405b806901ca3b7402b8175211103960348fcf1fa611dc05b80a1013e02644a98f37191235fc02a892f21b204247858fc701ca35fc01a8fbf083202dc6f686e30dda1ce24a9c0691f9e3f4c23b892f00b201546bf492f88323f3c05b91be88333f3c0508403125e3f4420c840d1f9247847e5494b9d3e24ee4588fcc925f347c050892f24b63f22497cfcf121710746bf48b1829e3c2c06f8d22807b086c01e823f04863dc46678fba8fc31af47e3479f9bda35fa39cc07d04864bdc7dd45e38d0a50c490886c08b4b1e8475745999d323c5a217c2a703a61aac40d88250e7e1d2c2d28256852b1aac324417b8d0e53fa0acc53302f6345c9a28d272b22254c0ac8a8103da177c14a834b069234944f18d04852b05ec68b8d270a66355c9a2959112a6177c0ac8a8103da02b449d858d0d0255a42cc83ef0b9a1fc43fb874b0dba513c4628d25069a34120bdc159008205ec693853323de1aac14a8d2506964114ab4429582b22a0415f8d271aae02b449d85d91b99056614a8d170a6605648f78ce302f50a56299934502b305642e9810d288e05ea0acc73902b2349c2f18d250b3219fc1a5956905821aac14a8d172b22254c1f7944b02f63a2c9c88207085d1ce669385e31a4a166433f834b2ad2355c1e687391a2e56440d7895312760fbc2c6879f22b61d3c3a987f5104a17247a18623284205ea3cfcd27079a355c39c8d17035e24ec2c685992b22254c1f781590cfe07eca2585cd02f61fd44108f428e73349c2f18d25069655a435582948b3314fc29e8b6082b3178c692834b2ad216643f0875d0e721df40ac838c8e731ce40eb8d170f3e349a3f0c73903ae345c69387530f3d1ce62f18d25069655a42cc8d271aae1aac8ad874f0ea61d2c3f488250eee1a2495a8f430712345c0bd8351295a1b0c2af8d450bd22af22f1c5991a4e0a9c0e987391a2e16242ec8f170bc61fb43a985a58b4a0b7a39ccd270fc2206c39c47e19a4e16640e982a70d561cfc3a5825705be16943cfc8250e733d0ca25817a8b4b1df40ab91748b3334141a683492ad20b046928d2728a21d3c3a987e9104a3c5c7a18d17192a05ea2b3c4e5220915060378e668a2f145c3de91110739145e3d884c1170e298c39c8ab88a234974263c1cb125d0e765b48289158505de228846a82df05a40b78eee8137004c5938a8906a62b8201fc4a701ee4ec2012c177013600fc56f802506c708bc2b740259c4600945928161177e065c04d8177170a14fc01f8adf06960d8c0e681dd05be1d443a5871d0eee41348b3838d071601e409982a106a209c498c8887261e0c7c7958e9f040234721b1ce23004a2c940b08bbf032e026c0bb8b850a7e00fc56f834b0ee62d7427783630f721f8499b84c325de2ecc25185470a8656a21b1c1970efa1c7c1c68df1209905de04d817717860d5e5df8b850a7e026c0128b25007e2b7c7118357178e2a4c5438bd125fe1d44150871d21ee01e482643579c4600945928bbf032e2e1429f809b007e2b7c350861d048a523473e8351150e04cc98c416182ee026e1ab8a1f004a2c947118363013609340b087190e3a4e1c869877b05be09241c6409b943e2e141b1809b178e187c7d5409b804a2c940cb8bbf031e287c5c2836301362f0ca74839d0e12151c5d984e10a2e110c6cb439d804a2c940cb839d177d0d8e35186a106c62eca23ec66d11620ce443943c5857e0baa1abc53f170900fe1ab8177177e2e14711803e86af0d5c5e194e522b61d3c3a187e9143e18840128b251fbe367c5e3821710e6161c5ac85a486af287c1608025164a3f7ca288bc70e9218bc2b7914f042e47f4836835125722a1a0bbc357069605dc1a885450da23d621abc17706a200945928adf06a62a1c36893e482ef0d5c5c2853f08fa) (q (ReplayFast.packedGroup 6 0x36e06284770aca46fa04acfcf00763f442b280c1080635fc418816b01921e943d387390dca1c946f69509033638fc1528f71228e3efa02cc03b1fa23f3c02c8fd30aca11dc6bf8093ab5e1ba43d5883280b3030401d83cd08763cac902403b9f9e030420184e10246046479b8d7f1dba024c7e58431086a3f247ea95af0dc21dfc04a8fd300b23c2c01d8e18812b56bc37487ab0ad211dc4194059891a0bfc0c28c211f9900eead786e30f061b84380801f00763f2c0b380550192000c64d806b01b6337c89a8683012a01643cc8fd308f211cc7eb8fcd0ae63b4c1e08fc705ca03b436581ad006601347318f7081db0ec41d9919c812b56bc37487ab000609dc04a80ed1f8e3b642b48fd3091a26ba076c0030506053c71f825d2249024e0918f3702323b740b38d7f00aa3f3c06480c1080611d432d84d71fa603b421b8fd5003e0424785806b026245040498fbf0276053c71f40938006024c13e8fd70ae63f1a09dc0c101da10dc0734131826235fa084cfd51afe030420182ff030a3f3408481318dca37b471f80e71c31042600f80030f4a389c13b80b5092242bc7eb40ed82323b740918f371f9e35fc32d84d71fa611d41f580c90182326c7e4843d007656bc1d691c30ba61b8437186e50e02042478580ed05fe1192084c65b09aa13640b38055019201ac06d91350d960b242c7880d24b21d5c65b82ea81cf451c6da40c1821203040918f36818335fc0738fc91f9e242c7e48fcf2b5e1ba43d580c12b9a3f2c85186ea81cf039c084cfd1211e3a2a073d1211a3e017c28080e58bd24d9a04cc4cf23fe3f4a03ec78d026242ac79b8cdf0df63c2a028c4770aca3dba005c47908ee3f5c4538fd28007078c71f8d7f019e3efc0058fd300a23cdc7e7841900fa3eec00182611b3101f602a806d0361000e0f18e3f1afe01540678fbf00163f4c0288f3702d63f3c2b48477000619b4334866f016e027c64c81c7046e3b3419c8f0b1f8e01ac1c3912680a3028404e809f0bf2034471f8fbf00a23a7c03e816502a63c2a03ec0990dde027404f80a10bf238fc6bf8035016e01f204cc09d013e02842fc8e3f01ca35fa028c09d013e02842fc8e3f1afe00d406880030cd219bc20c8fcf01323264070805101ce06f449483ab1c3207940ef859d0b6608fc7e4923d0de60f62073c0d11b310146068804d1b31002e0738e3f00a23cdc0058f0b029a3a7c00180e11d7d002e0058fc9083201446bf84930dc21dfc0018fcf013a03ac0a290190485039e0058fc9083201446bf84930dc21dfc79b80031f9e02740a782cd1e163f3407581450a0639b2005cd7f00a23cdc7e780a1013a039c76e800b1fa215b40988fcb07720fec219813b0dd21eac0848fcd059a117c71f42cd82ae24ba084cfcf08e60422098c4d10cb5002e0288f3701ce3b740b3805500063f3c05b8f551f9611d43ce80cf00963efc16686e521163eec0e3813100de01ac7e68f0b01d6002a098c0511e6e3d547e5879d019e3efc02a80e71dba059c7e7847500960b3437281310f510b360018d99027606f4963413180a23cdc7aa8fcb0f3a033c7df8fcf08ea015420c80c70dc2366409d84370b66017a073c05500a23cdc00184191f9e02dc04e830301ce044c7e382cd06123a7c09880371eaa01947e586e108ea1e74067800b1f7e3f3403780c68613000c0738c4e80a30c247e480990142027c43e8fbf013a17e40288e3e86130264050809f10fa3efc04e85f91c7e35fc00186690cde106405b8c9906123c2c10d8153047e091c74f8f7101c2013449491e5075616744294309813a027c05085f91c7e026443e8fbf1afe10640b2821a8487140c1844165800619b4334866f013e326411f824302c90c267368fcc82cb3b347dd413b9afe10646f68784801f15b43918304800712047e483b51fa235fc0f18e3f019a3cdc7e7856d019e3efc02a800f083202dc04e8099193220547e584750fc23f5c13f8dd902763dbc3d08edd000600dc01c80c70f323adc74f8f711f8e059406e83091e160ef44948525012d1f867e788151f9611d40f18e3f076a3f446bf80cd1e6e033c7df800f083220d418280030fc2169602a80c70b4920d67e78835102b12047e481e31c7e033c05083b907f610cc70c4481876a3f446bf81e31c7e033479b8fcf0ada003c20c881509261ba43d584811f9a0f0490241e383c63f2404c80a1001e027c49d8f3710fa3efc6bf83b51fa210647e78ded04361b84374823f048e090c3bf87ab1ee23eec8ef927f1fae17cc3078c771f99078e04c80a1001e027c49d8f3710fa3efc028cd7f0832086c11f824704863dc47dd805103c616cc6f7493b9afe00d41da8fd1001e10647e7856d060a1ba43d584191f9e02dc04e815709323a7c239893a925f22c474f43b583ce38fc1da8fcb1afe3f3c23a8419016e4b5c6f6479d9c7e35fc7e78475083202dc072879d0f4a12642b190b50a0602740ab8d131295079e1da800f019e35fc7df88151f92012c6cc820d1faa10dc04081e6906b3f2c23a8419016e4b5a40acd7f1f96106405b803b00ca1b8437486e50f563f3c0668f37019e3efc23a805b083202dc88c849f1f9a158c17f8f0b00d6059406387a981263f1c35e8fd6888b34cc37443b5801e0ed422287859c7e033c70c444588323f3c05b8d7f088a4c5c375d1191f99) (ReplayFast.packedGroup 6 0x1f416b831915620e841a8880f02723fe45b5407d94b654d475e807d00a32dec0288a5b0cfa01944fa80bf16ea19d405d8ab10182571c9c0868f039a206c3af84df15ee42c42a18b6b0272246c94040c18ba6155c90e83e128b102fe5bd8051008102ee0288a5b16f602ec0e695c70bba2dda05dc05116f601944fa86d7044e004a05ccf1303460674468928881334cbc5b5405180a2026457b8b7b021a4ae45bb83510cf2227436c405181722de43508b7b021a0564311805116f238f45bb8c67165a03645b040b98c5e2dec05c8ab101762dd45bb8679090d02ee34488f908861bc410b85910cea01944fa893502b23f0c72b938916d6228409c86712502128c36d40b980ca2a4c4fa409981322ac40328f9313e9026603289f50642024e15a834d06de26b446d868918c21c14789817f017627fa03ec31d000101960328af7047e24d403e8edb0c5e2ac4049942116ee2dec33c85dd03a642e46118e8a8127019457b807d0e0a296c11f8b771a563c1a03ecb7900fa2dec2ab81d301260b046b08de305422dd45bb86790b1a42e430186231e0a18fa049c07d16f6155c5bc86a100ca2bdc49a8ab106922ddc2c680930e8e296a049cb7b16ee19e40e9944f2a6a2a7c4a8874f16c21fd426a85cc80fb2de40328af7047e1a140e9807d0ba617a45ba94bb14b60c64a088e85156101f6032862915ed0196049806514b601f455883530d4a05648b940958bd2562a049c61f16f218845ba807d00ca0a9c52d8ab10dbe085c2b7407d80fa2dec0328a5b1daa2dda03ec07d0126187cac58b7880fb01f40328a5b02b209ea049c2a700ca296c11f85d30bd22dd45bb953503aa1cbc783407d8ce61a8c3508b6b16f21a14302406580fa2ac40328c3d16f101f60328b79047e01f416094510e9e1fa4ac585e91e0e2dda03ecb7b021a2ddc33c868f10361d2ca8d40658be61a8430f80650d0e056418d92af0d362ddc5ba85d30b1a38b2032c15916f6155c028d1690cf22dda021cb1b1782285c7ef8ad4807b350c77e82011e01009e0138697196500ee59c81d71299009e10e8933004e00ec6f282071f7100ee10682091af1009e8048da704163e52008c1b31c41002e051818501de00ca000cd7f000e100c0008e9f006e3f3c06280650dd21eac00186ea800f3f3c0018fcd000e3f241d78d7f018a10746b68852800f44846bf8d1f00023a7c01b80031f9a3f2c23d8fcf018a33e2002c4452b5d000e7e78003262e3f2a001c0031f9235fcad786e90f56031400184051f91000e00380011d3e117c71f80031f963f3c05f815702a63cdc7858d7f1a3e0014370811d1dba0d6c07f8fd2800f000474f80071c7e3f4422f84611f9e3f246bf95af0dc61e0c0218fcb0972428a003c0071fa600040058f0b12da04b2005c00102a63a7a003cfd100023a7c6bf803700a23f3a001c431214500067e78d7f000e00047e580031f9201f423c8ed31fad001e7e78d7f000e3afc71f4001800238fc00580111db9002e0498fd100063f2420383eb09a210ec2c14001800216a4001cfcf00063f2c0498fd1081a009c3d286e500163f3422f879e804f000c7e580931fa2103423a80010ac635fc06284988017024c7e8840d0002158c89f86e512f613342688fd31dba35fc08a8ded1e6e036c71f40039afe3f3c0018e3f004e001e0498fd1084e37b437487ab0dc61bb405c80010ac6126423b847908e63f4c7eb8fcd203201dc01e8f0b1f7e053c0058f368007024c7e88003224a117c7e78fcd08e635fc062842700761e943d186e50f3654240328f71000e451c13084471c32022421540278772024c7e880d501ba037c76e8f0b02da009c71f80950132040c38587ab1afe00ee7e780931fa200042b180c5084e00ea04ac4331faa039ca80402781ba3b7406f8f0b02da01ac02b80270772024c7e88003012a100c6bf8fcf017237b4370814f0e023cdc86a8fd302fe123476980b51fae09dc909409581ba3b7406f8f0b02da03540498fd10132040c85586e71afe37b42138fce812700042a28093012a119427d90a2812b024c21891208127000c0008d7f0ac63f2c0498fcf1a3e11d4062807d1f9212643d286e5026237b4a848e3f1ee244942a285b304d647bc2f8409389f6000203ec0010ac6024a01dc45f01d9004606e8ebe80033f3c01d8fd1000215b479b81151dba3f3c01d8fd1012a3f4c060840300223f2c2688d7f00fa1e3428190ab19be3c2c29390831f99016624880b4802301647e4809500223f4a000c0591f923f3c06080c9022a3b74000847508e63f2c7e6843300ee002c70c4001812a3f4c02c8fc900763f4400084d11f9600461dc92048003032402c8fc9009e00447e5800102da47c47854011812a3f4c0bf80591f92013c7e780c100060ee4219848d1faa35fc00f80c5016a09dc6848f0b01be49048d182310065000601d8fd11f9e0304201800100221b842048d7e802344c438083f50022040a064cfcf1e6e032404a8fd300b23f2401d8fd10182100c6bf80db1c7e37b409786e903121eac45880ed87f23f3206dc0c9000601c4892845f1f9a01bc23984990f4a1e8c372879b060a54240038f71088e451c13088771f7e15cc2d28fc6812b3f3c23b803b1fa2159406080951e6e045476e80ed1afe100c06d40ed899e05d438087d121aa153c78585030df5))) (q (ReplayFast.packedGroup 6 0x47fc0278075000e41ac0fb829b014a369203ac1fd10f1013e8f6863b0626000201bc00f004e150c33a8e4700262cbc0258025063e1dcc00a8037238235d48ff8ecb009e16e41f38c2d05a2019462b8bfd18d1013e0238064809741d40239420806f150c00786751c8e009c18f80371aaa352c0a78d0c806f00dc6a540478d7a3b0a01bc00f1aaa150c3b9814d1a3a3afc9fe8ce90aaa1402013c543001e4d143b98015004e35d402383e7009611ac8248037019e1554a258e8b0a0232ca025c00f008e0f9c6ba8543238219d400a818d19b22ff416583790d121b047c78da4808f003c6ba854323824d1400a925f0b7235cc227818d19b219941bb8047013e08e42a84047954202d476191a5163100de7b493fd0a5a14a401983370395009e007930f0aa24fb433a8fef18c21a24111400f801e18b401b8453031a33645fe803b004e3b2c58c837501dd009e4308543001e18b401b818d08a6336401d8e4717fa113c00a804b008e01d40098b390aaa1a14ae2803d262e536c05a804f211e438402f863101a219040eb86231f62009a027c01316724c5c01e868519b243fc02f804f01a2049c6cc405b87d211ba027c47108be2fa478d4047801e18b401b818d08a633642a880470a86003c3168037031a114c66c803b1c8e0054025846f00b61af46d283e3009e03b448985fa81db03b418f8f031c6a054c74840ed811218ec02f8c750d2e366202dc543008e11bc007862d006e06342298cd90076391c43086b517fa113c00a804b0c8218f407680d100b61aec196867123ea03cc556843717d2433464f40f3863e43f434b8c7500bd03b605a92d927b6536a023c861001e18b401b818d08a6336400a8075008e03b432080cf095a0212076c6bd2a4a0d1a03ac037001e18b40c6845319b21542023c015001e18b401b88610a8606342298cd90076391c0258047019e4b641df863b00b752241a34047802a003c316803708be21842a1818d08a6336401d8e470096191432086bd1b4a01fc0238009035615e44af83fd18ea073c2c14009801204a201bc015006e012e2a18dc0808b2ce4640403dab8a065c4ec4037801e00542a19049013e00dc76581f3038650d41bc868927ca39541a34037802a003c316854308d6412406680cf269a1904aaf862308ca191404485d300960f3403c85030a2204cc0a080751fde1adc35e803d0d620cd41de86710066161c0d680370c4e3cc4022805b03ae112407a80f30a8235bc7ba40459a62074c07687190e8237cc07c8bb9008a2c5207cc19715f103b686982c50fe6016c0e9945105be193407a85cb0a8235ba01bc0370c4e03b458e8b23162e2c143c98357297605ec52040ed832e284c82b8bb680eb150c29481cb151500f635a8663067d00ee35886630689003e0078457031a157c01d86b1001e115c076818d17fa00f400a8453089e01d41468ec680eb01d411c801b005a4c1435b80f9016a150c320887d019e11bc1f484370d12044c095403b801e115c2a180ed031a2ff401e85d3002a47bc35a91eb24da353ca1c831f0076320207fc53f12f903b6293818c807b00540078457185e07240e3818d17fa18f435e86b706821ac4338400f98ae150c00a9049001e150c35a833724ba12c475f8015095e199c1998e4700ea033c066807f0c8a00cc23287130ba617bc0e08585007600f4313814d09f100ee59c95c513b200ec064400f801e315a073cbcd17ae3c245f5400f8cc249740a08ebf002a0cec2a1867300ea4124232809f016e033c066807f0c8a003c11a80ff0065003e35883a50c8a150c732823900620fa420184370b0a003c01bd5c513b2065c313400f9906305c62e8bd718fe322c646803702d20e1c00740158a860d2c07680e715ae1ad4082810304ea09b404080150c81040e073854306961ad49a280ed0206098462b4103820a198c1a58ecf04e2451404085730c8103fe1ed85f081df0c1c11140e781da0d2c2a18527089e03bc35a834b0cc60414a7d9311068a20b404080e681df03b4229844f0a4e01dc1a5802d00320b4c47f94fb068a20b4305808104ea150c9a28ee681db150c7b48061031a150c1a594170a51039e1a5827104ea11bc115890e81bf073439440dd815a29d206dc5df148103566c48dbb207a105c6de40c9832e3db434983511ef6208a062c1ed000102fe34390fe8177054417d894c80fb0f2470d406591de36da028c06516ea0144a25807c813311740f7406580ca51140284065965a17940eb859d00fa0144339806513ea056405d8af716ee02fc5bc8e3d1bc64d3c82286590fc62ac487288371e424fb4099851d013102fe03e81d700a21a1c03289f515264a0c558835122b61d2c3bb9113262502ee0eb805100fa01944fa834d06320ad405d8eb104d901f652d953500ca27d405f834d00a201f418e8001018341ac77c826c817f02fc5ba8a5b018217f43ab40c1817e2dd457b8a5b00ca27d45bb88c515620d2c2ec82bf03ae36340628b7906a211f494740bf95ee296c03289f501820734a1387490eaa2ddc05f88c506962ac2062cb772a6a20a2060c0510bd2296c83a85bb16ee56243329505165a44847078b60817f2bdc5bb805100ca27d452d86812a6a0afca13874f0e921fd43aa88c505d62ac41a890eb0c4618045ba85ed1bee2cb45bc85df1e7902ee028806513ea) (q (ReplayFast.packedGroup 6 0x14249b381c881d305bc2e985e9063e071c2ca81f50002072400988cf01d20734ae38a790cf21a3c40d874b05b20d9ca7e41c78bd617a41e685b31d9600040e381c994fa07b401241c780261b5c0288063051203dc8338f35201905bea0181c902de17a40128a7d0d0207b415f835105d61d5c3a581c397a201420b7d4030bd617a40e48a7d004a07b40e181c716a60ad47898127024205bc7558d191d3a10841038ea30b663a320e4d403039617ac2e9867900a2072407b93811499072ea0185eb169e174c0e4c15909e601420e3cebd20d637aa0e1c2e9053600020e0d5891b1d06ce18c8d508363056440841119246044455e41ad8c824ae41c0860a834b4a0ca2b9312833f2e4c6b4417b8cfe177c9d341778c5e15bc9a288f908ba4c4c97480e882d30de4165945f249250e20b2c5d3291e2b9a0b0c0e10cda441a06bc76910be550205fcc371bfd018e05f8ad102d2511403140bf80c6035c05f8ad481af2b4433c806301ae07343b981d7159d035e086868f10361d2c02880f705bd018e0b08ad52a3a2a8c56885db0cf21a3440c87bb10421fd4396881b0f6205940ac80511186231c55d8d8707de159c8608d11079e0f4c06b817500c6035c46188c7092a1c0c36582c32721018e1f781ed0b9e084c10885cd04fe1214031858f225d05865688aa30bbe05842f481651546511c55d8d8307de40846ea95891e7e0c6c51594ed284d05960288aa302ca139455d416582ca2a8c2ef8ad082cb014407b81cd02ee2b540b085e902c2521c0ac805102ca250418d94fc82ef056402881612a3a3aa44be41619546058456a9537159e058456a8aa30bc21a4c40d816f11e62b3a0b7c0f700a105865518acf02c22b44343831b0d3a2aec028815909c21ed20b6c1d7054e1fbc10a416982d22b542ee8a2b03da0c7c00995c70002075c6b88ace82d32b542ee8a2b02d2279c4e7416995aa28ac0f6867d0bba4c8ca3d8351119202e20b2cad11546405455d9121120d05860b085d915a1058651594bb15a6010456a8ad121762a8c2ef8a2b0d0207b4a7e81d70eda2b542fe87570fe20bac7a08dbe82b7271c77589fc82af271c6e389de81fb0b1c07e413b83ae2ec2098cbfd1fe904be1608a32825b028c61c884c8247000c6f441198c6a23442af88ea821304fc020403f8d0600fa081cead05bd03e69f68013269a0da431d86c481df03dc58140a5aa7e16da032c2cb06c9013e2ac855b07c9001e027800712ba53a42cb955f29be01947f28c610d124604a1580a480cb013c00394e90b2e557c077923507ce537c032862324f61902032c0651d96001c02794e90b2e557c2f480ef246a16cc2a292a112ba029435d86b70c82056c18f80011f4a07f46db40a5809e53a4003955f29be151495085590b2e257405286410d820f9406792d8814b001c02794e90b2e557c03285e901de48d41f385eb0e121514950895d0c6e1af405240ef9a2a4282052c5d309c2151c33a83cd07be16b407c82bd1e760b4405280f30a61029605286550c962774346881b10421d2c3d887f501de040c4be80ec820742fc9d380f481df160c85f84a91655029608580a518261a3440d88190e961ec440687bb01de130498580f507de163459940f99f5a13842a386712a5e128c83b9491130a0d1c0528c130d1a206c41088190e961ec43fa87bb01de136c07984c101ea0fbc5998f3d148d03d652f944f13f103ce6dc89e71aa503be076853f098103b652b944f13e102960b08531127a145c04f4065809e557c2a292a129d2257400386ce809f19d402780650b66151484991af0d69027e5558b5f13de01d62c6860280cb01948c286450af615e4027867500ea3134871407584ca4d12032c04f0cea49142bb89130c8a48c435a82652a8d013e02785e909fa4aaa027c1a7033e0694003804f013e18f42f59203014a4ae40098ecb063e0584000807500c902960d2819f009e027c32081a70da24b6204fc95d11a1013e0d380071231012e7288e5302a62592003c8cf000e012c75c8640809719d42a286b50b224f7c00385450cea48c42c8955121c5001e98985910cea151435a800704d2451c06785b907ce0212003c5912aa215144678177000e4a8405a40078a8a53a438490931eaa4c4c2c88bf30cea1ad405b82b7057215bc317958b284216cc987862f0be60d3c61e8337065e0c7c00390010e62393c08c816f050e012c4458d930906171c719404b850e40ac77290231e3e11d41738fa2808f08cc1a740378af615dc92240159b0a1bc2007cd471c15000e00a8543001e07849a280ad00060634597852906624b82001c543001e00540f093450006497c2d991370c89000e01b8543001e00540f093450cea391c056882b19b22ff402585af0bd2000c16589588007004c75e831f004a011c0f680028097009c4218d9c806f005400781e1015a20ac01b804b19b20632025c543015a15545974037a10216cc91a4027837630ba007c0ad0a86003c33a8e47268a0054013803702820cc4025818d25c214a2025c01300e61f2c2f48025063e1dcc2aa804703da3b2c00340478026291454489c714fa0a9c0cb8859285900de2a1800f0cea391c01380130ee62cbc025831f004a00dc027866b0cca164c0238e0923fe01d4000404f8a8619d47238013165e012c012831f0ee616dc2dc83df07ce) (ReplayFast.packedGroup 6 0xdac12a81c3126203dc40485f7111d06ce0e1806b00d206cc6f9893085b70504035806905b506ce035806f03660dae9328515095224aa0d9c2550bee1f24869830911064ed40d9430980d601a46f941c3828201ac034836b0386239c6f980f71c0d070e0e1825506d60c24339814100d601bc93a81970e321c74869877b284e2f441c6838b039a0a841a8920911720d2c41b82750a3a146c8148ef4838703f41b5806b00d2070c3a8871d1be601420e1c0fd03850dae18482550ce603f41ba8063112a0d2c1b54375861205041ba88af117249d407b87190f66400c45e437584aa19cc0a0834b106e0d5c43d888324ea03dc38c87b3200622221b5c83706af50e428e93ec86130c24035806901fa0dd40284309861249d438a914f1ead0c260a0806b00d23d5c3b2871d05b737cc47342559292095416d897684ab01ac03482550f9e1c7c18442558a7201ac037835682bb095495788f48283057445b81408367001c49c414182ba05040d94357875614520a0c141136649f44008357129105060a0886f02ba01a4036836b0692237c7ab87630e8609540d9436b828221bc1b5815d00d601bc0348e4b12ee0d944a4436b80d201b433a894913420d5c3a2825482830574034806d069a25241ab87651eae237c117836b1c9600ec5ff81411d7e03dc60d436b80d601bc034897706cb49943e7871f1be50d5e035806906d506ce00389a082bb06cc1ab836512ee01ac0378069075205741d5c4a912c10ea61ab81b306ca25dc037818f075241a44b043a983660d5c1b287c90f9e434c3b38f5711be0da47bc88a9289e3c4c43743a1934e3d5a1b2c06700d601a418e836512622474460837595ca3d5a1b5c71d1be50d96033831d26e613fc1ad87cf0ece3d5c48e835b0f921efc45c88bd116615242b3825286b701ac037926520d224aa1abc1b300d601bc4c68967129e12a41ab81590a2a507c3e780630ece3d5a1abc94f0952019c035806f0a6614543e787671eae119c03142db80d601a46f98715229e3d5c00188de83670d5c0d982da861337cc4a442db92c201ac034894901ee4f846f941b3836614f416d83091eae0b043b090d328a10c260358069117203dc6f990ed06110b6e342831d105d06ce29e806b00d20b6c0af81b30e310b6e342806701ee215418e834d112506ce3d990d326e61384033880905b61964261888303662152184c68526e60c7427f882f116622e418488bc86af26341ab8ff910c50d5e9b984e103a601ac034815900a203dc6f993990e310d1e1b5897e83f7150c858417198ea05c40fd81fd19663684798434191ca3ea41a1433b818a22aa19bc1690d810cd60f993011ae5027e04f802486670ae49894331983a1ad202cc17f00b106f682e8fe1040a37420ddc1bd037639fc85e432f8ce61a141e1432d87a209ea183c1d7060d0c2e1a683a104b240da184c4e528490c064b78d49084210547ed42f38e7a2492175c29f061602ec18482f309ce0c6433d82eb0aae1e1c184868b06010bce184868b053e0bcc180c2fb13d10bce185829f065e0c2414f81a705e60c2c17584e10aae0cb4020831706de0c048b6432d82a2255419688a314cd0cbe30e80ba853f004c14f8308865b0c5c39b42f386121a8c35080fd05e50c6607e947e8617001c184c309129a1a2c74584e107c22fcc2f584390b263092184c8bb07910c1e0e98a00860b1a241a5943906f250d49f681851ea21b02179cb8f09ce2dc2175cce305d60564003852085d703f40ac42e59352308a168d58b262610dc0679092859b156c27b92a08593234405a86c105221902163c29320210b160fd8d6a85871a1445f42a5a2b6018a14bcc370f990a36310899a85132a448c84287821a1a3a141c589276a075c2ec8e6084ff1664a3b427d8b3a075c0f08fae84f703dc13bc1d705be1124185875084cb1f940eb84b684934aa485f42479a6a06aa121cf89101108de75e9012846b1514615423387ba1f32118c0fd11690856001829681cb21ac07242118a6e48aa105c537289108262a1885083df304c49e40ab81563e120f2c0711d11078e273878883ab155c6a041cb85e63ad20e3c0f7094e04e44cf8845159505be29e8247049250a2072c0e500bd03a67738144801717b40b780e9038e0c7c6c181cb001603a45ca816f1306014425286852706482410f8125030607542dd85b503ba2d5c19441d580a2056453c83cd1dd5002e074816f038e0c7c6c181cb001601440ea867f0d0229920eac06303aa360c0e381e503c5005600a929683cb1a94a18862303ca195489e872083cb177c30841e380c6075453283a90bbe139482e811f024a03dc42b41d58d4a29342c18b4f0d0232743ab81d52279072e031800b01d2562c0e58a4d0b062d3c5a88681193a16343ab881703ab129402841cb82de03a40e3831f0016508435e80d4801705bc07481c7063e55540fa867506a207542dd85b5039a077433686650b261a64a8286f909c2047c09280512412151c00594c3120a018c354915b0e921eec0e58a7906a62c5a0e5c1cb220a0d4c53241d5879a0d440b780e9038e0c7c2f6958b270648240ac805109c2151c0ea8a79177a2e5415f86a10d0642fc25287b910ca1d4c2c39427039a41d20eacd0f03a9077e2c68ac483ab29941d48e2e839728f45748e0f1601071eaaa81f50002))))) (q (q (q (ReplayFast.packedGroup 6 0x1c421d7c6852ada165c3688231010e257469a8a73016908f661a949104790eae5e880f7260d068600086971fc501ae2ef8a4880cb01941d9805f075e42ec5d883c900d630f41d5406ba17606840ac8bab004a2b345b985891722277433f84e300d50f260d090bb004a1c1476d8a75125a277440341a19e9242ec0d080250756116461e8a0f014e2b321d5c1c507550ebe03283b300be0ed42e985ef1762075c5da861d004a01b43f6875322b62b34a3583c913ba201c1d78a74879318740ac881e876b01941d9805f288a0ed45d843c1ab0e4d321c8cbab07222c4a1dacbb528d60ed431e89dd0c4600945c8867f0c3a25e40eb85d9100e1ca48a48a75042e0b04566891f28690ed60128bb50c3a51ac0ac88130fd201b21d9c00707522d2c5a180e516560c6c5258583127e4e3a1d8c61f058238121d5c025063e031453a43758c6e0dd21d0d555277e3a1c1bac2af0c7d0a562f59555291e190c08841b5804a2e445668b7313ba19fc07b89150f5e37e2032c29500ca06d21a0cf93012506d61a081b480cb0a541d4834117f20dd4020868906de318438283a1069a0ad40498b4500c90e861cd8a090c1a28321bacba71a062db21a0c007139500563178014852b0a541d08bf906ea2b1c564867903ae0d021bac2c117f20dd41b581d70eda2dba1bacb6d06d703dc7934295852a0d2c1b58ca7075206d21b5c29506ea0dac009429587422fe41ba83ab03ae0a521d7c379257218d463084dd075b15142a54295852a35349f58a0c8757282c5868bad175e52c433c861f1e8610bc8b443758d1630f40e28041063e0dd21d0c3a10753316463343a1800e06d60da8b4286eb29c40628bac86d70d2c3448379286a4c3c03243418d1e206c3a5915b06822aba0dacb2b127e06d21b2c8251e850d6e78e80c4868303dc16f844b22950cf6307846886130c24100820d1fd10c26752900685ff075c5e242e3828a0b8c12a42efa84e1d3c3a987e90d5a4ad43508bc485b753f416c42558cba43ca129c02515064114519424f804a2f6c0e485490365084e42582de83670314536415da066170c80f41478282336c413414185723e82084c6c30d82124431d8cdb074e068c16440bd82321b02047cb811762090c541408d86921d1a045c147028a00641a0408781023b8a037c1d71a6d01b62ec93fa80d71a94160891510ca42143a485a122b501a61f683f30b050086010901c805f021c017881b0115019e0038062805f00bc0e6806903660644046402f805e01ac034874b011a021c033836700820bfa035c06915260232017c02f010e01ac3af874b1eae01b2035c06b050d01b6a13887480d71d2c837402f8ebe0234033806906123d5c45c8061005e0d9c49c402f810e0c24020810d00d220943be89310f8e1d2c043806b00de00bc0e682d90c9219643558514805f0234043802f042602f402040698e2e01ac034815d0e7e00bc034806d2a41023608480870aae023c046927c811f050440d808e82831f1c3af806b00de050400182da811b1ff440e808c8213021c01783850026023c40d88250ebe1fec3be825302120d441bc8141049e188c88a41098212094c047881b0ff6021c017838500261a242ab80072572188c175824f0192261a127c06f00da093a084c253011e206c3fd875f010e00bc1c2801300de01b44cc82ef0b1a0de45ea8608805f00bc043808b9e86094a017c08b103600bc12a87fb0ebe1c5c19e927d0212021c020875f0ff649f4382814086131c5c1844109810e01ac03481091be6250a19ec00305dd095612a881a85ff509c44d42558ff61f1c3af808704aa0bbc93e81410e0a0102177cf571199084e3e3875f00d601bc1778f5704250bbe3af8f5711710956043806b00de095493e810905b725c4932894284ab01ac037896b24ca24e2017c25505b6206c017874b0e2e0bbca0080870cea391c41087f51d52359c1298463251216e43118587295d0bbe03580691be6220a140cd15024500be043868b000e0d24037806d06d23b6c6a782eb18ce14040178f4705fe3fc2017c3490cea391c0038edb1a9e000c0378069067a35f40178b9702460a0216dc003167d0a062318e5884ab06cc40d424f8b1a1822109d265118106ce3af8f570e2e01ac0348df3117105766f9885482833d5c46c408f810e155c046c2eb0d25022e036806b01162a54457800311da0d94473408b811623c400381d711e9022e0438d0311cd021e04382db0282021c045887b0366213ca2987188117021c16d825506361c6c3a181410366021c427825500d201b40ae40878366093c043886324ea1c643d988551e52216a043c24f03660954043808f0116023400388670bee211c15f8253276a075c2ec81ed0d0216243a787490fd21cb43fa875527f63fac10985cd05de1a9c20586f509aa201a127c1d3054e0d6c035806900da093c3a2871d1be60a04441435b83a606cc1ad81e104aa1a1c0378069063643fc7cd8e352146117c7bb805e86b7512c12a4281857e01a403682a703a60a020e1c54920d212a433f83ef09d24f320d9c1b3038605041b5830506b603dc1b283a111810dae0d981c302820dac1adc93100a2239c1ad87c524e90dae03580691be60d9438c888f21a62f421b2c06b00de01a41b241b3838606cc29c853f126106ce035806f03661c6438a90d321ca) (q (ReplayFast.packedGroup 6 0x7042088fe681370c7c0d94053843a000c0038029037206f401083c7079a2fdc009814902b2026c342936727060cbcad8920921d607a409285470c46049c18481a100a634f406a8157029a289c4db90631451055e5358a53033229820a6c2c11fbe055a06aca2f13863f7c542405382b2014c655814d01aa0e3c1cc40d586a603520a6c9eb16b63f7c5534053857e08347078053029a0e640ef8a9c829b0d4c7c38f39029a3a82106c5830bbe01ac4e68fd8834306841f689db1efa2c8c54b8d611af608347de43ed857e2a641f68a8f13ae01d458343ed9c1e2bbc0ef8ae2834328d406d8a4114720fbc0d04309a1d6188c0ac830907d629044dc8a2300ea290a1f5c1ed057e2bb458289db15f6341ca284309a412151c0ac830907320fac5138a2f144a066451443eb8d4207b41c7c38f13a10e665548a311582383c56e4309a412151c0ac830907320a9c0e9951b0e921eec8fc8a53150a29ac2b38a60873327b45028a1d1c1e2712184c2c10d4a3f7c0ab81ed06a603544f54157937a270c0ef89be8137004c18f80251b52000404d815703da29147ef8a32829313849c1831f0292000210ec1bd0372001c18485b70cca1b043618637216a0aec10e4309804200a40de8013078e2fdc003867524c220ac2d88841001e202c20041bd8c520b940134149804a07240f6809f9c2a29b2013c3eb037200a401080071972160c7458501037a009c0298557004a27bc52a85c30b7a16fc0e9809e804f2fdc0dc80210cea377c7da902f0612009c930914707320e7c85690f302923acc3b743eb8c52100c65c80070806140420943c78b764cd42da926106520124a47882b07f50e06a4780b511a218fc14886c0825b07b404fc67f057e509c3a787490fea1d542e8404d94a22cc45a792ff15d900a6a2583ed0d1219d4096809f005216bc338882b24c212cc630930116aa0fcc1fc4029800e31841728e8b025a00a433a83eb009a001c63082e51d1604b40148689013e00841f981e9070219d41e38fad19650f1e33a83f887030e040508c61000e1a2401086750c760f948c086bf0ac235d462b8711078e17fa014c029266a07cc5aa9547196504b61728689000e027c1fa85b30cea19bca2180491056013474583f318c2088c096838101420fee010871087eb001c1728e8b07e619bc33686750d12318411183f5025b001c0398077266a4974659812d2a8d0e0663080b5104e26b4a9e404d8d12318433a80a307024f942af817f03123eb418a86fd07f60134a3e43fb8cda0fd679d85b8813f1a240dc8bf7013e0e761c08e68813f0b941f9863d0c4606e40038e8b00420e74930841b013e155c7da439d87e60fd45fb86890cea0e742da884107f30d3c879439d87f220ac1ce948f00420ca42d880490e210fe61ce87ca87eb523c58f839d83724cd41ce85b687e7001c344802109ba4fb41bc83772572234400190b4837306e432143ed800e0b9428043eb98c21a243c788db1e5e0c5c7d6950718710e763368b5507390f9e0dc8ffe801f1a140128689063e3af400780010d6e0f8e127815c87c31b0405483e0809b0134a2143e18c760e921b8ce8b2a1d00861b8862f0ade164400380211db60f842dc92e71f8635f21f0c0070c5e50841b88d9700423b6c00a85eb1d1615bc291906b0cea1094989845d244e543a1b8c62f2842001c62c85008043001c291862f28420c7c2b7906b0002365c98b8371004a003c2f58e8b00410dc631794210ade164400383711d164e742f5870e86e315bc003852320d61644345831f00020dc4aa1850686e33fdc1008db286b301444f889f913c2262c4f940b3815e02cc1b8863706b10f7e07f89fa850f0a1c0868693053e1c141754287850e19e433d810d0d262f247ee429f8d1255b4270829f0c5e3d2494186410e7a1c22063c6751e3100be01780c687bb00bc65b43d3805e1b221e4c02f0ded0e9e00385f0873b551c10e427d800e0d2c9a28357060906ce0d980248183281c003839d1586425c001802504fa0c1418f81b31d7a03021cec0071732281c012839d172209f4ad28e0d16110e7633a837303f62c221b9c0071732065c1b9838b0eee1d2c4528b6886e70d441a98a6d004a1a2495c93e52506188c5d28373173e075c2ec861d1bc61ca482282bd042e451456143738c6a258c00383730abe23443058c6b0006150c040846f079a3a2c1ce4373800e1a245c883051586071c5b4427d972209f41a8836f06d229b45618139193a3bc42a6427d92c602e213ac1d32a75084607b8f8905b9067e221821080e3167403881e103ae01c403285e506e6067c13a869718e909d613a827c86e70194201887e851b19fc14642759f6610446bb4219a6e636b41d3407180e20ad48bf86410c6a18dc13a8219079109d669a83731e2501c61d7868500e209d41e9862f2506062ca1843db9dbe1a5c31843d3875e056403283d307af0f442f2827a87a705640328b7116de175c30643cf8306061490440718b3a01c403b801f1e9225a476789730d6614f41eb846c84eb1674032840304ea18d431e80a1104e0ebc5f09303091a51d41e783d308d10f66359846a87a70194201859d0846313c0a28f1a879f19cc770873305871a5c1074275875e09d41e483af0d0a536c63082c28793182c6c580b484eb182c25d85f926260d7413a87cd1d2e) (ReplayFast.packedGroup 6 0x17ac0038013004a06e65ed81b1818a419c1088a6282ef0d2c01185e9012a0c7c2d985eb000e55341b3801302ee0d2caa680031d7a00040d894fb0a02093c745902c83633a2423441778006048c0c6844d02af53ec2b0402382ee0d2c36b85eb0bd20254003867503be16542dc8c030cda199413e81b107860c7c0dc80131d16055c011802483bf001c0bb834b0bd202542f5867504fa06c441f831f046e0dc20e5c2b72b6905de0bb81b90bd206c42f5800702ee3a2c04a831f046e543a0dcc5e9036217ac0038e8b012a0c7c04081b9015e07dca8741b9863e0a2a0d8c5eb0bd2001c28041778bd617a4003850102ee1acc0d885e9000e17ac74581b88393157c9f241b98d1231548e081ad0c7632cc762930f05ee09bc9f280810abe209a0d8c6b30bd2001c2f58e8b18c21a2433a8fad196618ec12d82690d7e15bc19541778bd2001c2f58e8b02b21a247cb8c61012a174c33a8ed121e605dc6e2823d04da09cc150863b1dc2020c95c85b90e660ca41a8866b0b0601947e280f1036234b40f180d883632bc45a98aab032e09020d0c025039207b40cb8a4482af18ec5fa413f89ea13bc5b940b9869a15d204ac67503f6001c33a88cb01660ad48bf86410c6a02e446b83690d7208f49614067839a03bc75e8067145e0b048ad8753104a001c53c8791004a17a40a4897514bd019e15f8ebd039a03bc0338a9722b61d4c4128007162e1e4401285e90292055a033c0ef039a509c3a4914f00ce47e483682170ade004c01285e9292d019e0e694270ea21edc3a48683057e019c01280951956001c2f495b102b22ad455390c1094a0f3420f86d4812b073403380950049019ea138753104a1e4403340ef81de2e6c5b2813f036203bc5cd8d0309de00942f68582827f03bc5cd81a116ca03dc09f8543171a20e41218abf04fa29a209fc0ef173606845b280f70a7e04fc5828675106e2afc3ae88390ea22e3438e87b70fba130c2518285036103be0dc80ef004a0a1c40d874b0342332441e861d157e2a4c5d041c181fa0eba077c1b90bee03ba0dcc1b901df03bc5ca41b9834203f402083af004906860d08b9b0372256c0e081cb0bee13f453494bb17421c24342956d05e64c4a0e5c13f160a280c0d08b9b03821fbc3bb82a706222e520e0c1b903422e6c2e985e52b62160a0dcc1a11736280c1cd80248343280c06d81a1004904fe0dc813e837b03dc121413f837a04fc5cd41bd837a06c20dfc341005106f60128d0316c904fe0128041050e206c3a587e5021a075c8ad934f157e04fc5d041b996ca22dc5ca869f0b0624345cd853b07a218a42e9827a81df2d940dc856302b21a140de80ef07a243fc2c141bd83721a142b186210c3a280c5d080ad2506167c5c68351100a2afa0dccd03004906cea2792bb22e906c60038b9483432d940038b9509e208fc0e989a5005229a20ccc6a3242d055e06c89751609053618d899481b32bec0d08af901b217b40a640d981b228dc0d08af915f62bfc18f80131ae2031206cc1a115f22bec4748029052a055c344819900a22bfc08681a115f22bcc5718afb07de13ac57a8c550a020a1c40d874b11d209f4546875d01e20364179947d0c15036657f8afb2626190457e862301b106860eb8afb0bb2068451b804115fe06c457e8afb217605ec57141b1a69e1f9c30e86a1033206c20d0cafb0b12068457e861d0366455c57f41b383422bf430e8afb00da1fb43a9915b151a06cc1a582cb0d0e2bec0ab8f4f06f243840e5952c83672bec0d08afd0bb206640ac94a483432bec0d089d51e2e1fb43a9951b187a2a320d0c1a115fe1a1c33981b306960b2c117898100064fc49d2907706362f4a0d9c19915f617642c48051151a456c3a787490fd243942d383cd15e6186c8628af483430a1c40d874b187a456c5464199800e2be40eb81a115fe06cc51b828710361f940038af915f617540cc934f08b22bf20d9c1a115fe001c57c87f915f5068627e81a115c617bc6ed92448343001c57c85f715f605ec51b4199800e2be44ea819915fe2bec78b87ed0ea6513c2fb8a3683332be44ea862110922bea0bdc5890bbe1a042fe87570fe243c47a094ae82af053457c81d715c61a1418d8af31f2e0fbc7cc87cd1d2e083a0a6cae30bd250841f3944725da28dc7078af281b717a4029409b857e16340df83b1094e2b32029c021005206f400981b9000e05240ab809b00a60d440108007037a0f1c1e68bf7037200a40ac80db0e961ec485f817b146e26f40a68a6082f707b4000831f065e56c4707944f13c1036e04d81570cfe014c1a88021005206f400983c7079a2fdc0dc87570eee1e543de817b21e206649b39383065e56c409381a1146a28dc06d83ef0ace10b42b48f6283430e24a3b82a1040626ea0ccc9c728ee29120bdc7f10eae026c0ab867f00a60d440108029037a004c00390f114f6163453e80072b622934a10862302f5055e04d805306a2008401481bd0026001c1e383cd0372056401293832b6213840ab87570eee06645209477138506660ac868303320fac1e24199871251dc6fa824913f1055e3a587b1217e03d204dc05306a200a40de809b160a29a450180d5857e217204dc1bd005206e40108013013656c45fb832f000e014c1a8815901aa28e44df8a6b029b0a9c30f82f081ab160c2ef81ed1832))) (q (ReplayFast.packedGroup 6 0x2162ab82eb0d1a206c3a580bc80f70bec027406780ce0da41a4804f009a01ec6a7808501160514016823905f635f2042c04d00ce01ec1758d4f0aae013c20180650d4605e40c288db29d201041aa8099132d01ee0d48eda80cf0da402682b52512089c7898395078218d484c81431dce134a027c04f18be500a027c085072a02140338c5f00f6028c02786448147019c03d808518be028c5d4863f25ca1b12051d4e9010b019c02084ed1692017c042869110361d2c40e85e7014601340208a710332270476d95750179028e033804100be13b404295c71a0627da042c04116922f645088a770d1a206c3a5944e80cf019c47e804d0146006c01889ad0e0a0ae422d8085112d028e7978067135a0f94a88836c80cf019c02680a31871019e62f806700ee4202033c8db009e317c322405d9ed6116a026c0670a860134001855d0abe02b40708dc10aae0bac02e80fd02b21e3c0208b49013249e2070c34d1d9e47ac05c88d10c6e4b0c89981ca817302e436040bda2b6269451640b98326235a033c0671f6e019c33388d280cf000c033854321623da4330865d041214ac36188d722564b0a04cc55713823b0468d406791b6000c020804d01fa0bac2ab806701fe346a033c5571322056407d404d809a17ac033804d0cea02641a483691aca391c12a86c30a3a02f40d18ca481330bac2e980fd02b2017405c80291826265c346881b10421d2c3fa80ff01da03d404c80db8c3e513c530409987be27846f389bc80d303fc028405d8d4a1a847a58e1300b9019e05c8020809b02e4029400b81b601342c880230cca1a6c00780672aaa190c34c800b024e07fa033c04d0b62164433a866d0cca019ca1094a900461914133846880cf19d4879804d004619942c8866b012a1acc1a580e11ed214ac05f813d2896087a026c0230b6e406c33a90f30132025401185b70b6a002c3458007047e512c2f691ef08c61174a108645230a47b415092e92402003c90486b907061c346e29121018e058c0c38d39009a103c03485df00cd01a60a78130809b001c2c1804d076615246af88fb0fa638740ca81eb00d20f4a060c67f1e89002e04c80072896002a04cc675106e02642c880a48133008c2da809901490046011955503ea025418f80010022004c0078023000e0094060824f206605742e08d83206a08cc74d40c1812a004c012867503da0ea422a90f280230254052831f0026003c0119555000e16dc01281f50cd619942c980010d86087c62d818305da0f8a007c00f0046001c0bb80e10ae9003e01180a52aaa190c1d080e1268a030404a80a30162157c0bf81850312062c0d793c100260444095800f0b6211a2007c0232aaa190c04a80070cea08fc2da91e7001e244407180108257008c1338644822355542dd84632aa5038601190270b6e199400386b30cd6523c32282b704d203842af835c81c3523caad83808183008c33685b7203603040708023291e062455e40e180460304489863d0d7a029428280e102c2008c33685b5291e479caaa837503e6001c33a823f025204ac280831b05aa03ac41f80119c56044447d81571132004472441578d2a3c6c10d41118d2a081447d40e1804655541ba81f3291e025408895b112462af418f80e102fe04a2060c023291e001c33a80a321e61582052c34b00460304052866d0cca5534a4781570d860df455e41578696001c0ab40a58182025413e80130046001c052837d02ee06340b24177a91e15820b2c0230b6a001c04a827d002603042db80a5291e479c1be83cd039a0dd4aaa81f9069608fc3228165056e182c8b7880300e60af40d581491c7604c40a78d5f081e3d9428583b4829f05dc0a78e5a82ef13242b48d0b1b0104c67928efb0ad23c8a052c0230b6a16dc04a8007014a1b14361863523ce003a052c34b28e2008c05285b7000e42d40978297110d04be0c283be818319d43ac4023825e030401185b302620964130833d0c8104c606080230b5e19d430a92010c761ad42308270825f008c2d986b304d611ba060c12f004616cc2d78675018205dc3448c61066a04c42a18dc918aa47cc3884131850e206c3a581cd02620af416c41318d1219c40d781e5026211a20d7c689073905de13e812e818304bc13e80950bd2008c012812f0b6616bc0ed81dd0bd6174c0038675047e05dc470806315562b8454d858d032e1a240608e8b07de06bc15e8937159a46442a481c311221f5c2fa873a835f2aac03187c1035e2b320bbc5e9025e025401185b30b5e076c0ee81cd047e456c3a490e502ee001c58d86750182186c0d78b1282ef17a401181cd22b61d24012812f0b6616bc0ed81dd000e19d40bb8bc10b1a0dcc33f81af122a12a45d541778bd2008c0e6915b0ea21f74160812f0b6616bc0ed81dd0bd619d40cb874d06a205dc0d7c5431b9255744508689126d05de003916b000e3a2c2b8854727c904be2f48095004607342f580070cea3af418f800102ee04bc009802503da115451982c121e606e2097c177025e02540338022825f02542f5802302ee04bc00381cd0ba619e4347881b0e960b6c0d795c70e96456c07f8a26835f13c427a80d9148e373c54e412f804616cc0d7809502ee3af42f4831f000207342f58007004a2f6c0d882bf025d05de1b18177057a000c0118ebd0bd2025418f8001039a) (q (ReplayFast.packedGroup 6 0x17c003809516a62bc409c8197076e0d44051800f27c9026e0458b4b0176295402f800716a614d4051802516be008404d8b34817708fc04fc02900bd022e001809f14aa022c3a48bd11669022e555808b042a2d7c0128b350b061634060409f80be00a4045c9270116150c02f8023002202fc3448dfd18aa2af2045c0a300bd01f603e859d0116017c0ac83d68117004c0458bc100fa004c7128ba503ae084a045c69f00c101f60308013170e0c74314807d14c20d6c5c1407d80262e1c18e894500420dbc08440618b3a004c010806100a203645c3819700fa0c6c072886b16ce3e5c5c183ef03ae312c7a68f9913f6091c5f087cd1d2e0204388407d80c229840098b870b3a008487f805f02f62e0a030c07d00c216740ea4087800651aa03ec0610042167487f85e500bd018603086a7002600840438bc1164e065c49087770fb20e2c1a886c30a8e01f4ab0408781ee16740ac802121fe017c1e8827680c30564030874f0ea61fa4356864f0c55018607b939a809f0d2c62440138026013c2ab82eb01fd004e016804f0aae004c010805101b20bac064404f802600b401080a3009e018402880d916fa065c2ee8679250a4a72030c0a30026013c0308d0301ee29dca028bb680c3004c61e80611a06018a030c28710361d2c452404f80260104143881b0e9630f40278051114a018a027c02d1a0603640208287104a1df401081a4807f18e452c401381fa00b4010803f00260434143881b104a1df4003804f01b206940308d1b06321f7a030cdb91a9a1482027c02d00260a7c08680fe80270084345801312ba00fc11a80478a8a18bc31e8641059a0b24179870905a20e9a01fc95d007e3184010956d08b20aac07e8087016900fe01080130c5e1b4435f40218d0a008400a86650c5e184c31e84512aa20e9c7a483ac80431a143448013004a011c05e801501fa51ac4ee80210cee19742a2804f106e14c407b803f2762144c519861d2639013e3428689002a008407e801313ba011c01280bd28d619dc823804f00be00fc1e885d70b460afc2898a6d064629d201fca83173e00fc5d8404f802a03f427d8880802700b40094047800e0052010c015000e005407e86850d12008401289dd14c6022c5c04021805a1a2400980150cca19742a2895d008241ec01084e102a2448c6d584bf08fe02d430a8229008d0086344802d0082004c52e80d90cee1a444d28d2910361d7c1938ab3016627da00ac6890cee013c030802d0026010401080510d22206c411874b0f8e1f7400a8a5d16c6202405d828916d9008634480610082013c0ac86770042129c937401580c21a24016801500250086344802d0026036c00ac021013e005206dc689005a004c05d8d03174d02ce3328669016502f62c4858d178902ee33286671bc21adc46940b3a51e1ae4946409995122e94712938e810b03745444061810a018404c80a38c5e008483f801481331a14012868914c607b433b8011170e27f4029858d289e174c2f5874f1bae1e02030c0850d0a009402786890cee018400a801100a6174c2f5809901462b0c5038ba5153e358413a807505460aa43128d0881470afc28684a50146274c5708ec9289d028e25281ed014627bc51083ef0b1a205c3f885cc81470afc0aa409994da026451940158042008c00a4099951200442c689c701821d24a8d4061810a1a24342809f0132271c53e8a6d03a6018204fc6890d0a167c00840998d0a013c001809920ca06f45c84099837a2eaa042c6850d1202145418bbb173e41945c04085810a1a14012808b13ba19442ec81d70b12199404c84a5297604b45c386231bc1026634280250bb21994a5d86471749022e40386a705050216342868914fa29b40eb806194c62354109404f8d0a3a2c344804f05d6010462c894c809f1a143448061013e00943328667010a01f443981c5042e031418f804f1db638a472e81d70d4a2a54403813324ee2772042c6851d161a242f980850bd6004402940858d421a1401281591c52075c2ec93e880c31a147458061177617ac344958900a602540a4406180a21a145cc84a50d1229f4012859d00c2133c268880703da075c7658c7b194632bc3e6920480c31674342868914fa009474584030c32056433b8807153e075c2ec86a30d4e1a9450b82ef00ca018403140699d261b3202ec2c3026d013e04a8020805b013c04a802c809b122c02e402d809e00a4027804d010a00b4609855701e60bac085800705ca01a43468f5b10361d2c68180db06b100b6042804f005a19d4026834906d251746a780ab0d810216010804e805b013c003802c80f702c425f402d809e008402680b30cd2013c03d834906d2353c856821d047200b4171958729f603e203dc6770aae0bac346881b0f8e1d2c02781590d121994026810b1c6e2fcc0348d0306b203b430f8b710c362ada033c6c309221b02027c04f0e0a0212027c06701160134020807b06aa0214027840300ca2d245fc862f066602cc11d8a59088612d48ea854701761a3440d87c70a1d022e465808580f6155c033804d009e100c03286a302b20214143809310361d2c04587df1a3613c407f408bab8a0a92042c07b0aae019c026804f0806019435180411692213404582eb010a028c04c86d281470d3494481cb0c6a234446b8bf08117019c0208b49039a) (ReplayFast.packedGroup 6 0x198c19f86af0cea198477393c30295015601a8640808b00ec0068403006a1ac4320829d1d964c3c136804517ae322c63f8c871eba31f4640805508ea09e417e82f71866320c0b983d2808b19d433980da807700d433a86411d36195c017c7cd00710036022800d00be00bc20a842719dd0036006802f8cea19cc3bc85f117dd0036022805f001a00bc20e900a805f015c02f400d801a33c433985010cea00142bc8c6d005e33b41dd845f17d20882017c0050af231b42b18cef006a190466080c300aa11cc84a87a1005e1af466e400d8cea017c002841119f600342bc803b181a027c0458c8a813f19d43e6408b806a081c661403b98de19d41dd845f17d215aa006c05f082206dc67d40058076003401a86450116027c65f80cb1886311421a84371882001461f40cb813e00d4322808b0806032c21b811f023a333466b8cd318ca34bcad740cb806a027c65f808b0806003467d8cd51a0211dc08d811718e230a424f91972a45027e01d800d179e126c5f5408b8076003401a86410d5e19cc976808b179e2fac4e485008117017c3578673055a14042c0811d18861044620405799ca339c2088be2807700d432086230c8a174c33a8057039a0784773808b002618bc3398675173e1abc3318661174a397c26287291586110c10b803b0e0e3bca045c0350c8219d402b87cd1d360a740458bed01c2331a045c4d7006a33045f282011941015e01a86410cea1ac4339805700724c3c32b826d01b6323c26b8c8680af00d432286730cea17c402b800d0c821ac401c930f0cae09b40458437013e2f5c6458c8f18fe31f46438c85197e05d423b908b227e334204fc675060d022e01a8cc4801b00d432086af0ce613842be808b1d16100c076809f1902323c63f803902ea133c765930f05ee195c0838c8b08ee032c0068c86813f138404586af0afa19cc01a86451d1619d405b85d30c821f3474d843b19e60f34077822d11ed022e01a809f011632fc0658bdc813f1abc270857d006a190433a8c4319fa027c613822d099a33bc24784011e121f34645409f822e334a045c6af09c215f4045809f17d9022e06880350c8a109c02f80dd0aca022c3d287a70dca1c94ad7952301c6039c0798121022e30c2079cc1502363042073c16b0335038e35786b118760cc466681151dfd037662386af09c215f406e8cd7006a331c18b8ecb01c3080465640dd89c219cc66b811b18e23932068c0350ce60e140688cc7188e335c18f811b05f231cc1c38ce081a31abc270857d006a19142e9856501161e94372809f084e01440ac86750ce65424ad7952305be09dc3a98bbb06ca4d4a04fc56500a22f3c5ef811701ee2f32045c56508ee127201cc03901162f5c1008c788117081c41d4039806a2f7463f81fd192d00d6082867503c2034401a8039008b428c357808b2b1d00e6022803500be19d433980dd19de10a42138cf519e21404082863b0ac6078467b8c87013e11e401c818081bb00d402f86750ce6104408281e101b6322a068c67301b62f5a04fc03500be1abc04f8c070822563c602409f806a1abc068809f019e00d402f8cef0816377467340d1819e00d402f841101a237749ca40d1806a1abc04fd0a3011739142324045808a00d45f34045847e0114009809e808b00d433a86730ef100d601a86af238100d635880350e8e022c02281f6811719d408281e101163c3c5ef408b806a022c31d865d07261b0205bc94d1c5101161588035811600d4147867301a2100c33a81050c76078406e82bb230202dc06d8c5d19022f5c6458bfb19260bf417b80551bda30cc64186e502ce0f7201ac67301a2022c201867501c2004c07181050c7603748c08b3919260b8462e8bd719162fec23c8045006a32342b68f6e81c719d408281e081c3034404585d30d5e19d432f865d0cc619cc1489543020a078406e830d2a5e0c548e3811702b2039c07180ed05d63a02068c0f301a20a4414780e101eb197433191aa81e70e7c5ef8397073e1abc33a86630d6203cc64087c303c23b9c1858eb3180248fc198815318a103ce0d38397073e197433180ed19aa047418781fd1df20002076c6750ce63ba40eb894d173d034608290e28117100c076801301e6034421f82b901c20b8408280458cea19cc0f08b39008a2f5c62e8125023e022a079c01301ea03e400980ed0cea19cc08281e11672321c07d80b101e619cc01295890d8d03ee32e838081f3004c0768673149e03d4082953d242a46dc25e802481eb041404f40f38d620c5c02282b311c60d1c0ce83a281db03cc07686af262e479c23240f380261abc33a865d0cc61ac433980f3020a0ae459b81e1208e2ce4a478747070212d431e86c32166320c32b94fb186631e4173825281e703cc06793170d5e11aa079cc0f149e197405a829105261b02076c0b101423a3a071cca903fa3232022c6750ce6078402240e1820a0376339831f0cea078464080db80262ce2064c0d10355027e33a86731675022e61987db182d017e045800b00bd022e009808a81370de49f682ab0d120cda045c09f00be026c13e808a813f027c045c08b00bd009e1a4800706d200841f080268117026c05d89ef01162d2c0038b530a6a2954051802516be2cd415f8cb481770d8c008409b813627bc05d805f017f028c00840bb813627bc555808b1696)))) (q (q (ReplayFast.packedGroup 6 0x456c3a787e900da0092027c013009e2f040cb809300c200940438a210052312c02a40878d120de49f2837705960d2c98880a500823fbc1ab80d30289013e049806106f20b2c34480fd009e004c049806106f2009400380550d12536c95c8623174a26d4510809b051a1acc4c9805e80c3004c0498a89170e38945e887510f6e01845e080fd001a4cdc27080fd005a2202030c0131c4a380c049819700c2288404380c080c3004c1c2856300c2015405d80938026024c07a8007178103d60098ae1170e38944348ba48127004c57080f51782004c07e800d01262e1a07ac01300aa0e142b1806081e7004c014904681db509c8ad8102816f420421b9234815355b407e803512ba0d741a780810591029e55281c90169023e0be873d1ff9015602a80fd001a02a456d8b8101ee00842a289a30ee2138427d9337011e1ebc9f682cb21ca151c0cf80a680ab01545dd8b8101ee000c5cf886915b50156006805517762c845c080f7173e02dc2a98dd2818303cc126942881532e04049c021038d015604987051506015450d8b2903c22e7c15f94510e921d543178683004a07140f690f1153e31ec7bf83512506199430993171ee613542e2943a812701545e29047173e03b456d8d95004a19fc2c682c114362674a288d6100ea09d43a7874905460aa4312813502721ffc48a83c90c0e12ac44f405580aa0ad40498369005a4d342a180210151024e465809315062b6c4d18bc5173e00942c68b810042030407a8749280103d66f582171ace0b04352888d0186089425194c10ec20c941a88f130d821b0c066805881e71aac125904d0e321c74869877b05be05bc1c640ed86920da400180630042019c484408989fa03b49b7910f00be4e0c8f6863b011203cc0b840eda70617bc0e080f3221e0224875805f1e3a1c249168170811303b49c1808907724814a1840eda70617bc43f80ec81e7070400581e081db1ccc21d805e8033006c00c801d004e0b542598038809b0c046598f311b361cd420382c4800b00140264069800a01a204dc0050135039e00290f281c7001411e40e1800a05a206ec0050785034e00282ce81a3001411140cb800a3eb2061c0051c8102ae0028840814f0014389409f800a02aa045c0051ac501de002872680e700149ad4071800a314a037c005240d01ae002922680cb001488e4063800a41ea02bc0050779015600290b0807700148524039800a19c201ac0050d6900be002876a804f006c00e859a801b00d40038027002600e45d885f709fa00bc15f8bad03da1a0403286851e3a55b420185df00d60ffc505800d04620fbca588baf1fc216342e687f10fee203436e84ca8073019403885e5002614c41968b72804f00e40098035004e2c4c2fb8a3b000e2c341418b0e807300d40138039007617dc27e805500ae18845868a710e12063c0d940578072015401d80711415015601c800b0077004c01a8a0f0c42015201cc035005a004c02b8acd058200ec5d88b910072009433f85890d4e017c1b085d707de188c4ee87ac80af0ebc01a4055800e2ec2020c005106d00ee0038035807600d40058041174e065c02a8a71057e002c3428065175a1a042ef81ed17960d4487592830c462ebc79e87f10e962f445b6405580162e9c5b6800d01ee084c43481d300ae0c14505404180e200d201dc0350016009c0388b0c806b009c01a8b0b1626009c68180d8806b00d40098baa8073100c03240358072028c01c8013006a2b348b5802728d62ed40528a0f0c3e00ea01cc01322d62ec401c946b176a18745b980f700dd00e60098bb1006a2b3401c859f141d00e6009916b004e188401c803b854e0e4201cc1d90c42194c03282d90e9e00943f494a6806b004c01d82c122d600e40cb8da317621d3430e835106a62ed401a92828077004c09d803986420094051803b176900d63448a74805b00149844027804e00b401a402780e2009c16b937309c2010434f805f00aa00e400688dd00af002c563405580a2018c0058e39174d01062fb8026806b010401a8093004d010601a8f93004d00d60138b3f004e2b3401a81bf176100d601280a7141d009e0138035008229d45d88b73057e01545d58065027e0f4465d4055806a2dcc07b8a75057e015402b8a0f0c42076416e874f0fd24ad40124057806a29d41a682b517a21d3c4658641128e2ed202ac2fb0bca017a020c027008229c45b6853f057e03dc9cf8d0306d613844f28ba6808b0a0c0124027805a00d404a800701460ea45da8027004a00ee2c681b4806b4dcc27e800b006a01c401c8b8b20ca29c201cc00b16d900d60ac869f00be29bc02883ab171100be0058a70801b002c5c54005800a00d432086bd00761abc3308039005e14bc00280350c82124400680450cc61ac433983a5238e15840d7805480771abc0178005006a1904248817f0c6e17e4235402f800a00d4320849100ee00bc31b86bd0abe02d401d8035008a19cc07a81a300ab39e418f8cbd0402000201dc035001a190400286bd00ee1244017855f0c6e02d4022803b0cba198c358867301a60e9422f843b2a5e39e418f8cbd0402079a017c005006a190424880450cea4c4c017845a8073001401a865d00e6061401c84890a4e4c4c9eb82c8807301543578039231211aa02ac00500aa1af40c280570073011401c40578d62) (q (ReplayFast.packedGroup 6 0x160028009006e1a140038046800b00dc3429373109a002c03085ef0d2e017c00280a1016248bca56848d104e4b94107807317d2108c64f4005806e1a14426806126e61a5c2f78009001602e431780050c76051c08088d708d6119403f806380e60fa2030c629006d016e866803880930194366403b90fe3a52004c5430012012405680370d0a315400591c100b6190431b8f1d03c2018408c809d007617e403f8219098e1af4045852a8077016c32080370d0a150c8e080610232027432293730d2e00ec6e4800b015a11bc5f48063011614ac35e814080c702747d38d3a80c300241a780e680b7150c8e080370d0a3154163805b0c7602e42f1405b806e150c34280e700121a6c035834e8077511401b4009806e511401b854327aa1a146e48049015a315400591c100b63c7431b80610c8a002405a821f010211ac237826f17fa3b9c01d890e8013150c9ea86851a6a0f3c5a6855f1bfa14ac004826f0106131a030c5432382017c073868518b63154179860b0c7609a41e786990d36049478d40099d66002202dc0372512190415785e2809f01743994049815a00dc34280c303d2223400d84af0016150c073825b04c64e8402d40479b86318c7db403f83b2456c3a787490ffe453c16080d6806f3b2c01b80bf000e009401b8049063e000408a8055007e174c0f6808d0182397c78a8084807f00dc024831f004a04340038001022a008402a8645291e0bcc2ec8f52806f001c01b80151e9218bc7db928303164c4c14892db007e02e201bc0450042001c01b809b00c202ec084938f009d00de012858d03a6187c01b808d00ea0944311889c806f0094340944f05061d3c3a480550fea1d5402990f10ba60d4476b94ae805b008401280c103da3e5c08385011d163f82008c0a30022009418f81d3018a0182003c089000e015401685d9004900b6031895d0a8a011c07e802d0c8a18f431a835d019e234401082cc805b03f40068037011201e40278047005a1384022800700aa02a405b83cd13121fac3db8d3f017502de05b895d0a8a001c84980cf0c6655b416682c8816f03f402384fb005902a607e8047005a00dc044800700aa01142c5857f0c821fc431180250cfe17241f7805f086e48d406d8ef680f302240038055008e011405481d90c3a0f54a0c83cd0e9e424c3f4874300f24d3c12b85d3292d02a60548089000e01540ec806312ba1514023804501fa0084ab682cd06ba0b2406786450222174c6c640a98112001c02a81d900c6257407e8047005a00dc022868918c20aacab680b506ba01fc06786450c82174c3118de3098a0af42219235016e01ba04fc09f0d8100de04485970da200dc047c0210d85011e7a48089004255b4023405183c2036c18f88ac805b491436888808027004c01680338696029476780031dce1f340dd81230066020c59e402d8026011405280550c3a0d2c0248003001a1a8c016808f006e09b413982a100f2014418f80a905a63afc181812881530d2c1a28d21274a04a2028c15906a20b2c1a286ad210e04cc38f80f902bd004e0c8834b0026023c016847d069631640018daf01d20d12009c08f002601542b780a48027017c001800d005a0d4402480cd008a00942eb8589015201440c881cd0b4e1fac3db94b70026082a028c04900a203640cb838b04ca1dda054c3510bae162405483d10b42014406c81970e9a0afc1bc80c081531674351815910223bb43d983d101520142066c02d06a217cc066408f809208bc0528055011e2214115802d006e0de418f81f1000204540eb8f2c819b000c00680f70092011435080a500aa187440890d30f6602a4028801307a2431a054c055296e091406c408f845e011410b802d014a015430e858b000603dca1586fe806f05f401b808f009200b4064408f806e0adc0be804925b61a24047800708b255b402a80450c16097c72f806c811f01240be80c9006d01660ac8058806f19140118055009205f404780a90c8a174c01b931306fe190402281ab17c2188c35e80cd01be09bc75d8217122e11ba06fc1cd22661314138957b08861d6c1ae401d803600741f88bf481530e0c31b8640811f00dc0be8049069639c425d81ab17c20334047827121ee073410b8045014a01542c5861d0d4205649f386ff0ba6457a01bc04902fa037c32093130d7200dc05440df806e0102024c0491196011202cc5d90fa9012604a8055069a0ad432286410ba6188c02492c301be072a024cf9f056a19048bf88d71e26012414c8059004223aa024c09500aa0d3415a86450ba645fc46b82e91f221d3c6f58271039a01243e688e5062e03b206fc21701bd004e00995a080ab004c02a40bd802602f2042c0130109045600981a08223004c46a410d80260cea085c01302b5010e00980428213004c70f402580260092083c0131bad04160098e008207004c4ee40ff8026143207dc0130f1503e6009849681ef004c8b540f58026258a069c013120103060098a628177004c4fe409b8026285a04cc01310e1024e00989d2811b004c519406d80262382030c013138d013e0098a06808b004c0228061178202645c340458026011402781bf164d01860038045802601540278b2705fe01b45e08045147e411a022c013009e2c9c4da806115c202340228a8880c3004c030406d802601542b1807c80c3) (ReplayFast.packedGroup 6 0x3a4408a810b01f2187c8aa4019802a0f3400380f7001e174c02a80192152011200cc025002e004c004862f003900560038019002a1afa00ec1c51cd64c5c028401980260014317818d0c5e003c00d86b90c6a001c0128013000a0df400b801900aa17ac8f6801f021a017c00082c9022a12843954019808a001c07b859d0012003c2e980188037001c00d80150d85006e00d801f002e00240078007003a17bc43f94c30d2e34d40f0805f004e31d200ec01700260c7a00dc00700360054941401b800e005400e8013000a1b04761801b169a05fc03480290046031c0944029801e18ec00b8009000e002c2f7887f01ca0784a718027ab8a27640cb83da8047002400785d3000e011407b80228037019c00d401d804e00740c28097274a005c00390b510d9009e003862f250619941af401d803e061401b86b70039007e00b801300160c7a00ec013002e43ac18f4017800e004c0028edb0012353c1b483490006008404f945c802700240078029004e00bc31d801306de17c49b98219023a005a009c00f003e00d4013800900520d3c2f893ed05960de40078027002600240148c610d12007434b890301223fbc068402f803e002495c8f2f06f200ba015d5c5048a2762013c013001200a400785d3000e17bc012804500aa036c01392b91e5e4fac1a8810504fe03ea013c00f001200a42f780db00aa004c022801f0d12174c31180350e52085c013834f06f24fb458c8377000600da013c013001e17bc0048029003e00d431d8689069200fc47e401f80260024014800f0ba614cc00f85ef008a008e00c8054803f1acc073800f001200a42f8868900261acc00f869722b23e5c02f8c61019637140a6804f08c6313c025401f801200a4007801d8d1244342f8401798c2003c34b82f4802700240148c610d12003c2e9862f187a1c147db823b069e110c01a853308ba146c00680130bde017c4c7804e80271a8c012805501b616249f3862101261e5c05d40098012005c00e803500263edc7a4862f262606b412d84892431007600480170e0a30f40098fb72506062c7a4862f001e008c2e980071c2202b49898e57216a15840648c5b08a201ec30b85870cda097423483cd003a17bc21b805515d603c4224401d80be01dc78d40178012001c2cf800480271a2405980048013001c00a8017000a0024020800f0046001c001801d0d821afc1be8013006e17bc320803306fa3e5c2b09475003e42dc12e8469084601bc01380aa803f0d2c19c804904e6020c1e5401d801e008c00b80050696000c00480410c4618ec019826d07ee072c10b84630106118401d83cb057a3e5c2f7805a802f00e400b801d18aa003c0118055010e007c2a1800f0ba6010c0d680810c4611bc015846a803b001c00b803901ee0034007802300aa174c023401780a6021c00785ef0046005c02b8c550062010c6e481ad0102007438881d100dd015e00785ef0046005c8f7831b18c2032c0878057010209a4413405788d651d41ae4053810e0c6c847800f0bde3e5c02f8c6100461acc07380e300ba0126359846323f609ca01cc087001e008c003807d15b22ee45bf88dd1739006e0038560801f1914ac58039001a006c00282a10092002c014800f012a523c0128045056e4f942c68351154a034c03680f5071212a433f89150ee90126ac5801b000a1a240038039286600340128055008a03dc2ec80478c3a1a8c40f40438d12315463080a6807f011402a8099007e01b200fc01f00da011472f80548073006c00286892b1631843228d910086157c1c080cf007203445fe851908d500e600d80050072562c0038029008e009407f80f300aa036c02c40478036001401c8029063601aa021c01b000a1a2462a86451b220bcc01c80292b16001c46d93e500860bdc023404383c21a6c02180db0b55011e322801b000a1a2462a8d91007200a4179958b00d60c6c00d80050052078400388db03fe010a01cc645003600146c88031856e1a2462a8aa50392182a00dc01b001218f432286350c160df4018855f011d00c600d80090c7a18d4322860b0072001c182837d056e188cac580a50696008401d82f300620af40978343042e097402d869b2b62049402f8f971e35006e010801a807318d4030401b80c6536c00d866f00921914023803921c644b48c0805305a63a540018145189e01ac18f95b11e36017a023c6452b160da46a7945d057256cc097403980a6078400390e30072036c18f8f2d022a000201cd5b11ce9006e06e94db2b16006c61790ad0c8a46040298e9500ae048c2cd803907b2011a01dc03129f62342018c6bf0d860df4468401b8062006ca6d806303ee014c032945d00d60c7c87f83e9007501ae0f08db480cb210c36080650062006c19f8071110d019632294db2b1600c409186b3069246042354063ab161a241bc93ed25720ddc07086b30c8a018c26e8c610d120de4033958b27da0ddc05a80cf0062048c23540638d120de403392b918c20b2c0f98903062a047c030c4410836017a023c035008e0d1428f803680b7011400686a3004a015405e81ef02064dc49dc404786fa02bc6fd81851e8d00de0a2907701d6016a00cc0db27d500267a480a506963b3a002c047006e1a140058009000a0064a2280630075011e01b86850012002c00280190bde017c43f8063009d))) (q (ReplayFast.packedGroup 4 0x7840b680190625008653f8a1901aa2c7200fca131386065ca1e401d80221a140098015001e17bc02f80090016078478e800500360df47cb80ef0032073c02684230225006600780110d0a006c00b8009000e18ec74192d8802b003c00885ef0d0a3e5c00886850016004c002801b06fa00543178037001e18d42f7805f06f6006434b801d0846313c65881290bf2012a00ec697041e017a00cc011001e17bc02f8733002a0f340088013003618bc00785ef00be002400581e106a200343518017000e31d4ae2957500560afc68d84ef19750056008800f0bde017c0058009002e001c00a803d10fe0f6c00886850026005c35f800500360df40038be10ac100560088685001e17bc7cb8011001e17bc004800b03c2004c78e88ad0d2e31d402f40118026001400d837b002e002400780150d7a006400e80a3050217ac00f8b97066a011402f80111f0620ac8ff820e803b006c0038013000a0dec00b80090536036c18f81e1000204546b48f2d21c6538200cc01b002a1af40128017002600240078019003a10cc14d8050803b006c00a800f0d7a17c400cc025002e004c00785eb003e16cc14d9121002222b200ac00701ee006c1a8800d0d46005c0098009001e00541e68019014617ac00f85ad0b66011414d802d0042031c0088001094e) (q (ReplayFast.packedGroup 1 0x2c00a8021003a00340eb800f0002007a007c1d709c2290415f821115f500060048013002e006c1a8801100160054010800f0ba6007434b8f1d0002) (ReplayFast.packedGroup 0 0x13000a000c00380090026005c00d83510022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38851 : (runProg 6 (evenMask 217) (s38851,get4 s38851 0) p38851).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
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
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 30] [60] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 34] [60] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6439 := (m.poolC false [18, 46] [60] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 54] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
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
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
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
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h14 h20 h26 h28 h30 h64 h68 h76 h78 h84 h90 h102 h104 h106 h107 h115 h120 h127 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u38 := (R u102 Z1924 102)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s38851 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3808,(R Z7713 u104 104),(R u1 Z3 1)⟩,⟨(R u20 Z976 20),(R Z5279 u107 107),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R (R Z1817 u107 107) u115 115),(R Z6062 u28 28),(R (R Z1817 u107 107) u115 115),(R (R Z1817 u107 107) u115 115)⟩,⟨Z2740,Z6897,Z2740,Z2740⟩⟩,⟨⟨(R u102 Z289 102),(R Z4330 u106 106),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u7 Z1141 7),Z5495,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1995 7),(R Z6362 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3033 57),Z7073,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z514 u12 12),Z4464,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1377,(R Z5618 u107 107),Z1377,Z1377⟩,⟨(R (R Z2289 u106 106) u107 107),Z6690,(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3422,Z7309,Z3422,Z3422⟩⟩,⟨⟨(R u71 Z742 71),(R Z4655 u115 115),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u127 Z1598 127),(R Z5777 u106 106),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R (R Z2504 u104 104) u128 128),(R Z6809 u68 68),(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3632,Z7501,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3862,(R Z7752 u28 28),(R u65 Z25 65)⟩,⟨Z1046,Z5308,Z1046,Z1046⟩,⟨Z1833,Z6138,Z1833,Z1833⟩,⟨(R u62 Z2790 62),Z6930,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4351 u115 115),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1182,Z5524,Z1182,Z1182⟩,⟨(R (R Z2056 u38 38) u56 56),Z6422,(R (R Z2056 u38 38) u56 56),(R (R Z2056 u38 38) u56 56)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7098,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u76 Z584 76),(R Z4496 u115 115),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1447,Z5641,Z1447,Z1447⟩,⟨Z2330,(R Z6740 u68 68),Z2330,Z2330⟩,⟨Z3469,Z7370,Z3469,Z3469⟩⟩,⟨⟨Z794,Z4687,Z794,Z794⟩,⟨(R Z1654 u128 128),(R (R Z5807 u107 107) u115 115),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2579,(R (R Z6834 u68 68) u104 104),Z2579,Z2579⟩,⟨Z3689,(R Z7528 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3947,Z7780,(R u1 Z43 1)⟩,⟨Z1077,(R Z5438 u115 115),Z1077,Z1077⟩,⟨(R (R Z1870 u68 68) u104 104),Z6206,(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),Z6962,(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u7 Z339 7),Z4391,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5555 u107 107),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R Z2157 u58 58),Z6506,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z7156,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨Z644,(R Z4574 u106 106),Z644,Z644⟩,⟨(R Z1496 u125 125),(R Z5678 u107 107),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u126 Z2377 126),(R Z6764 u68 68),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3530,Z7420,Z3530,Z3530⟩⟩,⟨⟨(R u65 Z849 65),Z5216,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1698 65),Z5848,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2620,(R Z6854 u68 68),Z2620,Z2620⟩,⟨Z3722,Z7581,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4226,(R Z7844 u104 104),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1108,(R Z5469 u106 106),Z1108,Z1108⟩,⟨(R u102 Z1959 102),Z6299,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u121 Z2952 121),Z7039,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4416,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1341,Z5582,Z1341,Z1341⟩,⟨Z2242,Z6590,Z2242,Z2242⟩,⟨Z3351,Z7225,Z3351,Z3351⟩⟩,⟨⟨(R (R u14 Z678 14) u30 30),(R Z4615 u107 107),(R (R u14 Z678 14) u30 30),(R (R u14 Z678 14) u30 30)⟩,⟨(R Z1579 u63 63),(R (R Z5754 u106 106) u107 107),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R Z2449 u107 107),(R Z6791 u68 68),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3593,Z7470,Z3593,Z3593⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5248 u106 106),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u102 Z1750 102),(R Z5994 u68 68),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2680,(R Z6880 u68 68),Z2680,Z2680⟩,⟨Z3764,Z7614,Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3830,Z7732,(R u1 Z12 1)⟩,⟨(R u20 Z983 20),Z5285,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1821,Z6086,Z1821,Z1821⟩,⟨Z2745,Z6901,Z2745,Z2745⟩⟩,⟨⟨(R u7 Z305 7),(R Z4335 u107 107),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1148 7),Z5504,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2018 71),Z6378,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7079,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨Z519,(R Z4476 u106 106),Z519,Z519⟩,⟨Z1386,(R Z5623 u107 107),Z1386,Z1386⟩,⟨Z2304,(R Z6716 u68 68),Z2304,Z2304⟩,⟨Z3428,Z7320,Z3428,Z3428⟩⟩,⟨⟨(R u71 Z749 71),Z4660,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5789 u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2509 57),(R (R Z6813 u68 68) u104 104),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3642,Z7513,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3868,(R (R Z7761 u28 28) u104 104),(R u65 Z29 65)⟩,⟨Z1053,(R Z5422 u107 107),Z1053,Z1053⟩,⟨Z1837,Z6154,Z1837,Z1837⟩,⟨(R (R Z2849 u56 56) u63 63),(R Z6936 u28 28),(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩⟩,⟨⟨(R u71 Z327 71),Z4363,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u20 Z1194 20),Z5528,(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨(R u57 Z2095 57),Z6434,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u62 Z3182 62),(R Z7102 u104 104),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u76 (R Z593 u68 68) 76),(R (R Z4554 u106 106) u107 107),(R u76 (R Z593 u68 68) 76),(R u76 (R Z593 u68 68) 76)⟩,⟨(R Z1471 u30 30),(R (R Z5663 u106 106) u107 107),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2342 u125 125),(R Z6744 u68 68),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3503,Z7399,Z3503,Z3503⟩⟩,⟨⟨Z804,(R Z4696 u115 115),Z804,Z804⟩,⟨(R Z1658 u128 128),Z5819,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R Z2585 u58 58),(R (R Z6839 u28 28) u68 68),(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3694,Z7539,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4196,Z7801,(R u65 Z67 65)⟩,⟨Z1089,(R Z5445 u107 107),Z1089,Z1089⟩,⟨(R Z1895 u38 38),Z6226,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u57 Z2939 57),Z6980,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z343 7),Z4396,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u57 Z1250 57),(R Z5561 u115 115),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2162 u58 58),Z6526,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨Z3318,(R Z7165 u104 104),Z3318,Z3318⟩⟩,⟨⟨(R Z650 u78 78),(R Z4583 u106 106),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u126 Z1530 126),Z5683,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2402,(R Z6768 u68 68),Z2402,Z2402⟩,⟨Z3563,(R Z7444 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R u65 Z856 65),Z5223,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1704 65),Z5939,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2634,(R Z6860 u68 68),Z2634,Z2634⟩,⟨Z3737,(R Z7589 u28 28),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4234 u115 115),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1116,(R (R Z5476 u107 107) u115 115),Z1116,Z1116⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),Z6314,(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨(R u121 Z2957 121),Z7054,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4432 u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1359,Z5591,Z1359,Z1359⟩,⟨Z2247,Z6614,Z2247,Z2247⟩,⟨Z3359,Z7293,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z713 7),Z4624,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u127 Z1583 127),(R (R Z5759 u106 106) u107 107),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2463,(R (R Z6796 u28 28) u68 68),Z2463,Z2463⟩,⟨Z3608,(R Z7481 u104 104),Z3608,Z3608⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5252,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1762 u106 106),(R (R Z6010 u68 68) u104 104),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u120 Z2703 120),Z6885,(R u120 Z2703 120),(R u120 Z2703 120)⟩,⟨Z3780,Z7628,Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3839,(R Z7741 u28 28),(R u1 Z16 1)⟩,⟨(R (R u20 Z992 20) u28 28),Z5292,(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z1825,Z6102,Z1825,Z1825⟩,⟨Z2764,Z6919,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z312 7),Z4340,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u71 Z1163 71),Z5513,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2023 71),Z6394,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7085 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z531,Z4483,Z531,Z531⟩,⟨Z1391,Z5628,Z1391,Z1391⟩,⟨Z2318,(R Z6731 u68 68),Z2318,Z2318⟩,⟨Z3446,Z7329,Z3446,Z3446⟩⟩,⟨⟨(R u14 Z761 14),(R Z4674 u115 115),(R u14 Z761 14),(R u14 Z761 14)⟩,⟨Z1634,(R Z5794 u107 107),Z1634,Z1634⟩,⟨(R u121 Z2538 121),(R Z6817 u68 68),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3649,Z7518,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3876,(R Z7765 u28 28),(R u65 Z33 65)⟩,⟨Z1060,Z5427,Z1060,Z1060⟩,⟨Z1846,Z6174,Z1846,Z1846⟩,⟨(R u120 Z2854 120),Z6942,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u71 Z331 71),Z4374,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u120 Z1217 120),(R Z5544 u106 106),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u121 Z2128 121),Z6442,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3206 126),(R Z7123 u104 104),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u76 (R Z598 u68 68) 76),(R Z4559 u106 106),(R u76 (R Z598 u68 68) 76),(R u76 (R Z598 u68 68) 76)⟩,⟨Z1476,(R (R Z5667 u106 106) u115 115),Z1476,Z1476⟩,⟨(R Z2347 u125 125),(R Z6750 u68 68),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3517,Z7409,Z3517,Z3517⟩⟩,⟨⟨(R u1 Z817 1),(R Z4704 u115 115),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1668 1),Z5826,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2596,(R (R (R Z6843 u28 28) u68 68) u104 104),Z2596,Z2596⟩,⟨Z3708,(R Z7557 u104 104),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4206,Z7812,(R u65 Z71 65)⟩,⟨(R Z1098 u30 30),(R Z5449 u115 115),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u102 Z1900 102),(R Z6254 u28 28),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u57 Z2943 57),(R Z6994 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4402 u115 115),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1279 121),(R Z5567 u115 115),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2198,(R Z6546 u28 28),Z2198,Z2198⟩,⟨Z3324,Z7174,Z3324,Z3324⟩⟩,⟨⟨(R u14 Z656 14),(R Z4596 u107 107),(R u14 Z656 14),(R u14 Z656 14)⟩,⟨Z1553,Z5689,Z1553,Z1553⟩,⟨(R Z2427 u63 63),(R Z6780 u68 68),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3569,(R Z7449 u28 28),Z3569,Z3569⟩⟩,⟨⟨(R u26 Z873 26),(R Z5230 u115 115),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1726,(R Z5963 u68 68),Z1726,Z1726⟩,⟨Z2639,(R Z6865 u68 68),Z2639,Z2639⟩,⟨Z3750,(R Z7593 u28 28),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4248,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1126 u118 118),Z5482,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1977,Z6334,Z1977,Z1977⟩,⟨(R (R u121 Z2964 121) u125 125),Z7059,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z440,Z4443,Z440,Z440⟩,⟨Z1368,Z5596,Z1368,Z1368⟩,⟨Z2254,Z6638,Z2254,Z2254⟩,⟨Z3378,Z7298,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z720 7),Z4635,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u127 Z1588 127),(R Z5764 u106 106),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R Z2477 u64 64),(R (R Z6801 u68 68) u104 104),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3612,(R Z7491 u28 28),Z3612,Z3612⟩⟩,⟨⟨(R Z964 u84 84),(R (R Z5268 u106 106) u107 107),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1779,(R Z6026 u68 68),Z1779,Z1779⟩,⟨(R (R Z2716 u84 84) u115 115),Z6889,(R (R Z2716 u84 84) u115 115),(R (R Z2716 u84 84) u115 115)⟩,⟨Z3786,Z7674,Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3858,(R Z7748 u28 28),(R u65 Z21 65)⟩,⟨Z1032,(R Z5298 u115 115),Z1032,Z1032⟩,⟨Z1829,Z6118,Z1829,Z1829⟩,⟨(R (R Z2770 u118 118) u125 125),Z6923,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z318 71),Z4346,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1171 71),Z5517,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2052 u38 38),(R Z6410 u28 28),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R Z3118 u128 128),Z7092,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u76 Z576 76),Z4490,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1427,Z5634,Z1427,Z1427⟩,⟨Z2322,(R Z6735 u68 68),Z2322,Z2322⟩,⟨Z3454,(R Z7353 u28 28),Z3454,Z3454⟩⟩,⟨⟨Z778,Z4679,Z778,Z778⟩,⟨Z1643,(R Z5800 u107 107),Z1643,Z1643⟩,⟨(R u121 Z2551 121),(R (R Z6829 u28 28) u68 68),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3661,(R Z7524 u28 28),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3881,Z7769,(R u1 Z38 1)⟩,⟨Z1072,(R Z5434 u107 107),Z1072,Z1072⟩,⟨(R Z1865 u104 104),Z6190,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u127 Z2865 127),Z6952,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4383 u106 106),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u120 Z1228 120),(R Z5549 u106 106),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2141,Z6478,Z2141,Z2141⟩,⟨(R u127 Z3255 127),(R Z7147 u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u14 Z609 14),(R Z4567 u106 106),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1484,(R Z5673 u107 107),Z1484,Z1484⟩,⟨(R u62 (R u14 Z2358 14) 62),(R Z6757 u68 68),(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3524,Z7414,Z3524,Z3524⟩⟩,⟨⟨(R u65 Z840 65),Z5209,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1689 65),Z5839,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2611 u118 118),(R Z6848 u68 68),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3715,Z7566,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4218 u107 107),(R Z7825 u104 104),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1103,(R Z5465 u106 106),Z1103,Z1103⟩,⟨Z1911,(R Z6274 u104 104),Z1911,Z1911⟩,⟨(R u57 Z2947 57),Z7023,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z396 1),Z4407,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z5573,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2209,(R Z6562 u28 28),Z2209,Z2209⟩,⟨Z3333,Z7204,Z3333,Z3333⟩⟩,⟨⟨(R u14 Z665 14),(R (R Z4603 u107 107) u115 115),(R u14 Z665 14),(R u14 Z665 14)⟩,⟨Z1565,Z5696,Z1565,Z1565⟩,⟨(R u127 Z2435 127),(R Z6786 u68 68),(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3575,(R Z7463 u104 104),Z3575,Z3575⟩⟩,⟨⟨(R u26 Z882 26),Z5241,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R Z1735 u38 38),(R Z5978 u68 68),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u20 Z2670 20),(R (R Z6875 u68 68) u104 104),(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3759,Z7603,Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z247,Z4318,Z247,Z247⟩,⟨(R u7 Z1132 7),(R Z5489 u115 115),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1987 7),Z6350,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3020 57),Z7068,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),(R Z4451 u115 115),(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨Z1373,(R Z5611 u106 106),Z1373,Z1373⟩,⟨Z2285,(R Z6654 u104 104),Z2285,Z2285⟩,⟨Z3385,Z7303,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z733 71),Z4644,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u127 Z1592 127),(R Z5770 u106 106),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2487,(R Z6805 u68 68),Z2487,Z2487⟩,⟨Z3616,Z7497,Z3616,Z3616⟩⟩,⟨⟨(R Z969 u115 115),(R (R Z5272 u106 106) u115 115),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z1790,Z6042,Z1790,Z1790⟩,⟨Z2726,Z6893,Z2726,Z2726⟩,⟨Z3801,(R Z7695 u28 28),Z3801,Z3801⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3823,Z7714,(R u1 Z4 1)⟩,⟨(R u20 Z977 20),(R (R Z5280 u107 107) u115 115),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1818,Z6070,Z1818,Z1818⟩,⟨Z2741,Z6898,Z2741,Z2741⟩⟩,⟨⟨(R u102 Z292 102),(R Z4331 u106 106),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u7 Z1143 7),Z5497,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1996 7),Z6366,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3034 57),Z7075,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4473 u106 106),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1379,(R Z5619 u107 107),Z1379,Z1379⟩,⟨Z2295,(R Z6713 u68 68),Z2295,Z2295⟩,⟨Z3424,(R Z7310 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u71 Z745 71),(R Z4656 u115 115),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1600,(R (R Z5779 u106 106) u115 115),Z1600,Z1600⟩,⟨(R (R Z2505 u104 104) u128 128),(R Z6810 u68 68),(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z3633,(R Z7502 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3863,(R Z7753 u28 28),(R u65 Z26 65)⟩,⟨Z1049,Z5418,Z1049,Z1049⟩,⟨Z1834,Z6142,Z1834,Z1834⟩,⟨Z2825,Z6932,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z324 71),Z4354,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u20 Z1183 20),Z5525,(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z2083,Z6423,Z2083,Z2083⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7099,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u76 Z585 76),Z4498,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1461,(R Z5643 u115 115),Z1461,Z1461⟩,⟨Z2332,(R Z6741 u68 68),Z2332,Z2332⟩,⟨Z3471,(R Z7390 u104 104),Z3471,Z3471⟩⟩,⟨⟨(R u76 Z801 76),Z4688,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R Z1655 u128 128),(R (R Z5809 u107 107) u115 115),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R Z2581 u58 58),(R Z6835 u68 68),(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3690,(R Z7529 u28 28),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3955 u115 115),(R Z7789 u104 104),(R u1 Z44 1)⟩,⟨Z1079,Z5439,Z1079,Z1079⟩,⟨Z1871,(R Z6214 u104 104),Z1871,Z1871⟩,⟨(R (R u120 (R Z2929 u104 104) 120) u128 128),Z6964,(R (R u120 (R Z2929 u104 104) 120) u128 128),(R (R u120 (R Z2929 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u7 Z340 7),Z4393,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R Z5557 u107 107),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R Z2159 u58 58),(R Z6514 u104 104),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z7157,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨(R Z646 u78 78),(R Z4575 u106 106),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R Z1497 u125 125),Z5680,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u126 (R u102 Z2382 102) 126),(R Z6765 u68 68),(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3531,Z7421,Z3531,Z3531⟩⟩,⟨⟨(R u65 Z851 65),(R Z5217 u115 115),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1700 65),(R Z5855 u115 115),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2623,(R Z6856 u68 68),Z2623,Z2623⟩,⟨Z3729,Z7584,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4227,(R Z7846 u104 104),(R u20 Z160 20)⟩,⟨Z1110,(R Z5471 u106 106),Z1110,Z1110⟩,⟨(R u102 Z1968 102),Z6302,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u121 Z2953 121),Z7046,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4422,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1352,(R Z5588 u106 106),Z1352,Z1352⟩,⟨Z2243,Z6594,Z2243,Z2243⟩,⟨Z3352,(R Z7228 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z705,(R Z4616 u107 107),Z705,Z705⟩,⟨Z1580,(R (R Z5755 u106 106) u107 107),Z1580,Z1580⟩,⟨Z2454,(R Z6793 u68 68),Z2454,Z2454⟩,⟨Z3594,Z7472,Z3594,Z3594⟩⟩,⟨⟨(R Z913 u84 84),(R Z5249 u107 107),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u102 Z1751 102),(R Z5998 u68 68),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u20 Z2681 20),(R Z6881 u68 68),(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3775,Z7616,Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3833,(R Z7734 u28 28),(R u1 Z13 1)⟩,⟨(R u20 Z986 20),Z5286,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1822,Z6090,Z1822,Z1822⟩,⟨Z2757,Z6904,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z308 7),(R Z4336 u107 107),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1149 7),Z5509,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2019 71),(R Z6382 u104 104),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3071,Z7080,Z3071,Z3071⟩⟩,⟨⟨(R u76 Z520 76),(R Z4478 u107 107),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1388,Z5625,Z1388,Z1388⟩,⟨Z2310,(R Z6718 u68 68),Z2310,Z2310⟩,⟨Z3430,(R Z7322 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u71 Z751 71),Z4666,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5790 u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2512 57),(R Z6814 u68 68),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3644,Z7515,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3873,(R (R Z7762 u28 28) u104 104),(R u65 Z30 65)⟩,⟨Z1054,Z5424,Z1054,Z1054⟩,⟨Z1838,Z6162,Z1838,Z1838⟩,⟨(R (R Z2850 u56 56) u63 63),Z6937,(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨(R u71 Z328 71),Z4364,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u20 Z1199 20),Z5530,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u57 Z2097 57),Z6435,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u62 Z3191 62),Z7103,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u76 (R Z594 u68 68) 76),(R (R Z4555 u106 106) u107 107),(R u76 (R Z594 u68 68) 76),(R u76 (R Z594 u68 68) 76)⟩,⟨(R Z1472 u30 30),(R Z5664 u106 106),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2344 u125 125),(R Z6745 u68 68),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3509,Z7400,Z3509,Z3509⟩⟩,⟨⟨(R Z808 u78 78),(R Z4701 u115 115),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1659,Z5821,Z1659,Z1659⟩,⟨(R Z2586 u58 58),(R (R Z6840 u28 28) u68 68),(R Z2586 u58 58),(R Z2586 u58 58)⟩,⟨Z3696,(R Z7547 u104 104),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4198,(R Z7808 u104 104),(R u65 Z68 65)⟩,⟨Z1092,Z5446,Z1092,Z1092⟩,⟨Z1897,Z6230,Z1897,Z1897⟩,⟨(R u57 Z2940 57),Z6983,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z344 7),Z4398,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1274 121),Z5562,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2193,(R Z6534 u28 28),Z2193,Z2193⟩,⟨Z3319,(R Z7166 u104 104),Z3319,Z3319⟩⟩,⟨⟨Z651,(R Z4584 u106 106),Z651,Z651⟩,⟨(R u126 Z1535 126),Z5685,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2406,(R (R Z6769 u28 28) u68 68),Z2406,Z2406⟩,⟨Z3564,(R Z7445 u28 28),Z3564,Z3564⟩⟩,⟨⟨Z859,(R Z5225 u106 106),Z859,Z859⟩,⟨Z1706,(R Z5954 u68 68),Z1706,Z1706⟩,⟨Z2635,(R Z6861 u68 68),Z2635,Z2635⟩,⟨Z3738,(R Z7590 u28 28),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4235 u115 115),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1119,(R Z5477 u107 107),Z1119,Z1119⟩,⟨(R (R (R u102 Z1974 102) u104 104) u118 118),Z6318,(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R (R u102 Z1974 102) u104 104) u118 118)⟩,⟨(R u121 Z2961 121),Z7055,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4434 u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1363 u28 28),Z5592,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2248,Z6622,Z2248,Z2248⟩,⟨Z3372,Z7294,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z714 7),Z4627,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1584,(R Z5761 u106 106),Z1584,Z1584⟩,⟨Z2465,(R Z6798 u68 68),Z2465,Z2465⟩,⟨Z3609,Z7486,Z3609,Z3609⟩⟩,⟨⟨(R u20 Z924 20),(R Z5253 u115 115),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1765,(R Z6014 u68 68),Z1765,Z1765⟩,⟨(R u120 Z2704 120),Z6886,(R u120 Z2704 120),(R u120 Z2704 120)⟩,⟨Z3782,Z7630,Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3840,(R (R Z7743 u28 28) u104 104),(R u1 Z18 1)⟩,⟨(R (R u20 Z994 20) u28 28),(R Z5293 u115 115),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨Z1826,Z6106,Z1826,Z1826⟩,⟨(R (R Z2766 u118 118) u125 125),Z6920,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z315 7),Z4342,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1165 71),Z5514,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2035,Z6398,Z2035,Z2035⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z7087,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z545 u107 107),Z4484,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1392,Z5630,Z1392,Z1392⟩,⟨Z2319,(R Z6732 u68 68),Z2319,Z2319⟩,⟨Z3449,Z7332,Z3449,Z3449⟩⟩,⟨⟨Z768,(R Z4675 u115 115),Z768,Z768⟩,⟨Z1637,(R Z5796 u107 107),Z1637,Z1637⟩,⟨(R u121 Z2541 121),(R Z6818 u68 68),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3651,Z7520,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3877,(R Z7766 u28 28),(R u65 Z34 65)⟩,⟨Z1064,Z5429,Z1064,Z1064⟩,⟨Z1847,Z6178,Z1847,Z1847⟩,⟨(R u120 Z2855 120),Z6947,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u71 Z332 71),Z4375,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1222,(R Z5545 u106 106),Z1222,Z1222⟩,⟨(R (R Z2131 u106 106) u107 107),Z6446,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u126 Z3209 126),(R Z7130 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z599,(R Z4562 u106 106),Z599,Z599⟩,⟨Z1478,(R Z5668 u106 106),Z1478,Z1478⟩,⟨Z2348,(R Z6751 u68 68),Z2348,Z2348⟩,⟨Z3519,Z7411,Z3519,Z3519⟩⟩,⟨⟨(R u1 Z823 1),Z4715,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1669 1),(R Z5830 u115 115),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2602,(R (R Z6844 u28 28) u68 68),Z2602,Z2602⟩,⟨Z3710,(R Z7559 u104 104),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z88,(R Z4214 u106 106),Z7813,Z88⟩,⟨(R Z1100 u30 30),Z5450,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u102 Z1902 102),Z6258,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u57 Z2944 57),(R (R Z6996 u28 28) u104 104),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R (R Z386 u68 68) u104 104),(R Z4403 u115 115),(R (R Z386 u68 68) u104 104),(R (R Z386 u68 68) u104 104)⟩,⟨(R u121 Z1280 121),Z5568,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2202,(R (R Z6550 u28 28) u104 104),Z2202,Z2202⟩,⟨Z3325,Z7195,Z3325,Z3325⟩⟩,⟨⟨(R u14 Z657 14),(R Z4598 u107 107),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1554,Z5691,Z1554,Z1554⟩,⟨Z2429,(R Z6782 u68 68),Z2429,Z2429⟩,⟨Z3570,(R Z7451 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R u26 (R u20 Z875 20) 26),Z5233,(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨Z1727,(R Z5966 u68 68),Z1727,Z1727⟩,⟨Z2666,(R Z6866 u68 68),Z2666,Z2666⟩,⟨Z3752,(R Z7594 u28 28),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4314,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1127 u118 118),Z5484,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u7 Z1981 7),Z6338,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7061,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u26 (R u14 Z446 14) 26),Z4446,(R u26 (R u14 Z446 14) 26),(R u26 (R u14 Z446 14) 26)⟩,⟨Z1369,(R (R Z5608 u106 106) u107 107),Z1369,Z1369⟩,⟨Z2256,Z6642,Z2256,Z2256⟩,⟨Z3380,Z7300,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z722 7),Z4636,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u127 Z1589 127),(R Z5766 u106 106),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R Z2478 u64 64),(R Z6802 u68 68),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3613,Z7494,Z3613,Z3613⟩⟩,⟨⟨(R (R Z966 u84 84) u115 115),(R Z5269 u106 106),(R (R Z966 u84 84) u115 115),(R (R Z966 u84 84) u115 115)⟩,⟨Z1782,Z6030,Z1782,Z1782⟩,⟨Z2719,Z6890,Z2719,Z2719⟩,⟨Z3787,(R Z7690 u28 28),Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3859,(R (R Z7749 u28 28) u104 104),(R u65 Z22 65)⟩,⟨Z1038,Z5301,Z1038,Z1038⟩,⟨Z1830,Z6122,Z1830,Z1830⟩,⟨(R Z2771 u125 125),Z6925,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z319 71),Z4347,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1172 71),Z5519,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2053 u38 38) u56 56),(R Z6411 u28 28),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R Z3119 u128 128),Z7095,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u76 Z578 76),Z4491,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u76 Z1430 76),Z5636,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2323,(R Z6737 u68 68),Z2323,Z2323⟩,⟨Z3455,(R Z7355 u28 28),Z3455,Z3455⟩⟩,⟨⟨(R Z783 u12 12),Z4680,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1644,(R (R Z5802 u107 107) u115 115),Z1644,Z1644⟩,⟨(R Z2556 u115 115),(R Z6831 u68 68),(R Z2556 u115 115),(R Z2556 u115 115)⟩,⟨Z3663,(R Z7525 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3915,Z7772,(R u1 Z39 1)⟩,⟨Z1073,Z5435,Z1073,Z1073⟩,⟨(R (R Z1866 u68 68) u104 104),(R Z6194 u28 28),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u120 Z2911 120),Z6959,(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4384 u106 106),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1229 u84 84),(R Z5552 u107 107),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2145,Z6490,Z2145,Z2145⟩,⟨(R u127 Z3256 127),Z7152,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z625,(R Z4568 u106 106),Z625,Z625⟩,⟨Z1487,(R Z5674 u107 107),Z1487,Z1487⟩,⟨(R u62 Z2360 62),(R (R Z6759 u68 68) u104 104),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3525,Z7416,Z3525,Z3525⟩⟩,⟨⟨(R u65 Z843 65),Z5210,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1692 65),Z5841,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2612 u118 118),(R Z6849 u68 68),(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3716,(R Z7568 u28 28),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4219 u107 107),Z7827,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1104,(R Z5466 u106 106),Z1104,Z1104⟩,⟨Z1923,Z6278,Z1923,Z1923⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z7029 u104 104),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u1 Z398 1),Z4408,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z5575,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2210,(R Z6566 u28 28),Z2210,Z2210⟩,⟨Z3337,Z7216,Z3337,Z3337⟩⟩,⟨⟨(R (R u14 Z675 14) u30 30),(R (R Z4604 u107 107) u115 115),(R (R u14 Z675 14) u30 30),(R (R u14 Z675 14) u30 30)⟩,⟨Z1574,(R Z5698 u115 115),Z1574,Z1574⟩,⟨(R u127 Z2437 127),(R (R Z6788 u68 68) u104 104),(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3579,Z7464,Z3579,Z3579⟩⟩,⟨⟨Z897,(R Z5242 u115 115),Z897,Z897⟩,⟨(R u102 Z1739 102),(R Z5982 u68 68),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2674,(R (R Z6876 u68 68) u104 104),Z2674,Z2674⟩,⟨Z3760,Z7605,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u14 Z261 14),Z4319,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u7 Z1135 7),Z5490,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1990 7),Z6351,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3021 57),Z7069,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z493,(R Z4452 u115 115),Z493,Z493⟩,⟨Z1374,(R (R Z5612 u106 106) u115 115),Z1374,Z1374⟩,⟨(R u76 Z2286 76),(R Z6674 u104 104),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3386,Z7305,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z736 71),Z4650,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u127 Z1594 127),(R Z5772 u106 106),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2493,(R Z6806 u68 68),Z2493,Z2493⟩,⟨Z3618,Z7498,Z3618,Z3618⟩⟩,⟨⟨(R u20 Z971 20),(R Z5273 u106 106),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R Z1813 u107 107),Z6046,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2729,Z6894,Z2729,Z2729⟩,⟨Z3803,(R Z7696 u28 28),Z3803,Z3803⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3824,Z7716,(R u1 Z5 1)⟩,⟨(R u20 Z980 20),(R Z5281 u107 107),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1819,Z6074,Z1819,Z1819⟩,⟨Z2743,Z6899,Z2743,Z2743⟩⟩,⟨⟨(R Z294 u78 78),(R Z4332 u106 106),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u7 Z1145 7),(R Z5499 u115 115),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1997 7),Z6370,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z7077 u104 104),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R Z517 u12 12),(R Z4474 u106 106),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1384,(R (R Z5620 u107 107) u115 115),Z1384,Z1384⟩,⟨Z2300,(R Z6714 u68 68),Z2300,Z2300⟩,⟨Z3425,Z7311,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z746 71),Z4658,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1606,(R (R Z5781 u106 106) u115 115),Z1606,Z1606⟩,⟨(R (R Z2506 u104 104) u128 128),(R Z6811 u68 68),(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,⟨Z3635,Z7503,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3864,(R (R Z7759 u28 28) u104 104),(R u65 Z27 65)⟩,⟨Z1050,Z5419,Z1050,Z1050⟩,⟨Z1835,Z6146,Z1835,Z1835⟩,⟨Z2837,Z6933,Z2837,Z2837⟩⟩,⟨⟨(R u71 Z325 71),Z4356,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u20 Z1187 20),Z5526,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u57 Z2086 57),(R Z6430 u104 104),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7100,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u76 Z588 76),Z4506,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R Z1469 u30 30),(R Z5645 u115 115),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2334,(R Z6742 u68 68),Z2334,Z2334⟩,⟨Z3472,Z7395,Z3472,Z3472⟩⟩,⟨⟨(R u76 Z802 76),(R Z4694 u115 115),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R Z1656 u128 128),(R Z5812 u107 107),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R Z2582 u58 58),(R Z6837 u68 68),(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3691,(R Z7530 u28 28),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4194,(R Z7798 u104 104),(R u1 Z45 1)⟩,⟨Z1082,Z5441,Z1082,Z1082⟩,⟨(R Z1893 u38 38),Z6218,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),Z6965,(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u7 Z341 7),Z4394,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z5559,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R Z2160 u58 58),Z6518,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),(R Z7163 u104 104),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨(R Z647 u78 78),(R Z4576 u106 106),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R Z1498 u125 125),Z5681,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u126 (R u102 Z2388 102) 126),(R Z6766 u68 68),(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,⟨Z3533,Z7427,Z3533,Z3533⟩⟩,⟨⟨(R u65 Z853 65),Z5218,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1701 65),Z5858,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2625,(R (R Z6858 u68 68) u104 104),Z2625,Z2625⟩,⟨Z3733,Z7586,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4228,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1113,(R Z5474 u107 107),Z1113,Z1113⟩,⟨(R (R (R u102 Z1971 102) u104 104) u118 118),(R Z6310 u28 28),(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R (R u102 Z1971 102) u104 104) u118 118)⟩,⟨(R u121 Z2955 121),(R Z7048 u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4430 u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1353,(R Z5589 u107 107),Z1353,Z1353⟩,⟨Z2244,Z6602,Z2244,Z2244⟩,⟨Z3353,(R Z7256 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z707 7),Z4622,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1581,(R (R (R Z5756 u106 106) u107 107) u115 115),Z1581,Z1581⟩,⟨Z2459,(R Z6794 u68 68),Z2459,Z2459⟩,⟨Z3595,Z7477,Z3595,Z3595⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5250,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1754,(R Z6002 u68 68),Z1754,Z1754⟩,⟨(R u20 Z2682 20),(R Z6883 u68 68),(R u20 Z2682 20),(R u20 Z2682 20)⟩,⟨Z3776,(R Z7623 u104 104),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3835,(R Z7737 u28 28),(R u1 Z14 1)⟩,⟨(R u20 Z989 20),Z5288,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1823,Z6094,Z1823,Z1823⟩,⟨Z2758,Z6915,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z309 7),Z4338,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1158 71),(R Z5511 u106 106),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2021 71),Z6386,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z3092 u58 58) u64 64),Z7082,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4480 u107 107),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1389,Z5626,Z1389,Z1389⟩,⟨Z2313,(R (R Z6721 u28 28) u68 68),Z2313,Z2313⟩,⟨Z3443,Z7325,Z3443,Z3443⟩⟩,⟨⟨Z754,Z4667,Z754,Z754⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5791 u107 107) u115 115),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2518 57),(R Z6815 u68 68),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3645,Z7516,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3874,(R Z7763 u28 28),(R u65 Z31 65)⟩,⟨Z1056,Z5425,Z1056,Z1056⟩,⟨Z1839,Z6166,Z1839,Z1839⟩,⟨(R Z2851 u63 63),Z6939,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u71 Z329 71),Z4370,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1210,(R (R Z5542 u106 106) u107 107),Z1210,Z1210⟩,⟨Z2105,Z6438,Z2105,Z2105⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z7105,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u76 (R Z596 u68 68) 76),(R (R Z4556 u106 106) u107 107),(R u76 (R Z596 u68 68) 76),(R u76 (R Z596 u68 68) 76)⟩,⟨Z1474,(R Z5665 u106 106),Z1474,Z1474⟩,⟨(R Z2345 u125 125),(R Z6746 u68 68),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3512,(R Z7401 u28 28),Z3512,Z3512⟩⟩,⟨⟨Z811,(R Z4702 u115 115),Z811,Z811⟩,⟨(R u1 Z1663 1),(R Z5823 u115 115),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2589,(R (R Z6841 u28 28) u68 68),Z2589,Z2589⟩,⟨Z3703,Z7548,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4200,(R Z7809 u104 104),(R u65 Z69 65)⟩,⟨Z1095,Z5447,Z1095,Z1095⟩,⟨(R u102 Z1898 102),Z6234,(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨(R u57 Z2941 57),Z6985,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z362 71),Z4399,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1276 121),Z5564,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2194,(R Z6538 u28 28),Z2194,Z2194⟩,⟨Z3321,Z7170,Z3321,Z3321⟩⟩,⟨⟨(R u14 Z653 14),(R Z4594 u107 107),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R u126 Z1541 126),Z5687,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2408,(R Z6772 u68 68),Z2408,Z2408⟩,⟨Z3566,(R Z7446 u28 28),Z3566,Z3566⟩⟩,⟨⟨Z864,(R Z5226 u107 107),Z864,Z864⟩,⟨Z1712,(R Z5958 u68 68),Z1712,Z1712⟩,⟨Z2637,(R Z6863 u68 68),Z2637,Z2637⟩,⟨Z3739,(R Z7591 u28 28),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4240,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1124 u118 118),(R Z5479 u107 107),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R (R u102 Z1975 102) u118 118),Z6322,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u121 Z2962 121),Z7056,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4439,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1364 u28 28),(R Z5593 u115 115),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2250,Z6630,Z2250,Z2250⟩,⟨Z3373,Z7295,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z716 7),(R Z4630 u115 115),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1585,(R Z5762 u106 106),Z1585,Z1585⟩,⟨Z2472,(R Z6799 u68 68),Z2472,Z2472⟩,⟨Z3610,Z7489,Z3610,Z3610⟩⟩,⟨⟨(R u20 Z926 20),Z5254,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1771,(R Z6018 u68 68),Z1771,Z1771⟩,⟨Z2706,Z6887,Z2706,Z2706⟩,⟨Z3783,(R Z7633 u28 28),Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3841,(R Z7746 u28 28),(R u65 Z19 65)⟩,⟨(R (R u20 Z996 20) u28 28),Z5294,(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨Z1827,Z6110,Z1827,Z1827⟩,⟨(R (R Z2767 u118 118) u125 125),Z6921,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z316 7),Z4343,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1167 71),Z5515,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2048,Z6402,Z2048,Z2048⟩,⟨Z3105,Z7088,Z3105,Z3105⟩⟩,⟨⟨(R u76 Z573 76),Z4486,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1393,Z5632,Z1393,Z1393⟩,⟨Z2320,(R Z6733 u68 68),Z2320,Z2320⟩,⟨Z3451,(R Z7333 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R u14 Z773 14),(R Z4676 u115 115),(R u14 Z773 14),(R u14 Z773 14)⟩,⟨Z1638,(R (R Z5797 u107 107) u115 115),Z1638,Z1638⟩,⟨(R u121 Z2542 121),(R (R Z6819 u28 28) u68 68),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3653,Z7521,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3878,(R Z7767 u28 28),(R u1 Z36 1)⟩,⟨Z1067,Z5431,Z1067,Z1067⟩,⟨Z1852,Z6182,Z1852,Z1852⟩,⟨(R u127 (R u120 Z2859 120) 127),(R Z6949 u28 28),(R u127 (R u120 Z2859 120) 127),(R u127 (R u120 Z2859 120) 127)⟩⟩,⟨⟨(R u71 Z333 71),Z4376,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u120 Z1223 120),(R (R Z5546 u106 106) u115 115),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2138,Z6447,Z2138,Z2138⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R Z7132 u28 28) u104 104),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u14 Z602 14),(R Z4564 u106 106),(R u14 Z602 14),(R u14 Z602 14)⟩,⟨Z1479,(R Z5670 u106 106),Z1479,Z1479⟩,⟨(R u62 Z2351 62),(R Z6753 u68 68),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3521,Z7412,Z3521,Z3521⟩⟩,⟨⟨(R u1 Z825 1),Z4716,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u1 Z1672 1),Z5833,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2607 u118 118),(R (R Z6846 u28 28) u68 68),(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3712,Z7562,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4215 u106 106),(R Z7823 u104 104),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1101 u30 30),Z5452,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u102 Z1903 102),Z6262,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u57 Z2945 57),Z7007,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z387,(R Z4404 u115 115),Z387,Z387⟩,⟨(R Z1282 u90 90),Z5570,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2204,(R Z6554 u28 28),Z2204,Z2204⟩,⟨Z3327,Z7202,Z3327,Z3327⟩⟩,⟨⟨(R u14 Z661 14),(R Z4600 u107 107),(R u14 Z661 14),(R u14 Z661 14)⟩,⟨Z1558,(R Z5693 u115 115),Z1558,Z1558⟩,⟨(R u127 Z2430 127),(R (R Z6783 u28 28) u68 68),(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3572,Z7454,Z3572,Z3572⟩⟩,⟨⟨(R u20 Z877 20),(R Z5237 u106 106),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1732,(R Z5970 u68 68),Z1732,Z1732⟩,⟨Z2668,(R Z6867 u68 68),Z2668,Z2668⟩,⟨Z3756,(R Z7595 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4315,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1128 u118 118),Z5486,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u7 Z1984 7),Z6342,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7063 u104 104),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u26 (R u14 Z457 14) 26),Z4447,(R u26 (R u14 Z457 14) 26),(R u26 (R u14 Z457 14) 26)⟩,⟨Z1370,(R Z5609 u106 106),Z1370,Z1370⟩,⟨Z2259,Z6646,Z2259,Z2259⟩,⟨Z3382,Z7301,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z723 7),Z4642,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1590,(R Z5768 u106 106),Z1590,Z1590⟩,⟨(R Z2480 u64 64),(R Z6803 u68 68),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3614,Z7495,Z3614,Z3614⟩⟩,⟨⟨(R (R Z967 u84 84) u115 115),(R Z5270 u106 106),(R (R Z967 u84 84) u115 115),(R (R Z967 u84 84) u115 115)⟩,⟨Z1787,Z6034,Z1787,Z1787⟩,⟨Z2722,(R Z6891 u28 28),Z2722,Z2722⟩,⟨Z3789,(R Z7691 u28 28),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3860,(R Z7750 u28 28),(R u65 Z23 65)⟩,⟨Z1041,(R Z5303 u115 115),Z1041,Z1041⟩,⟨Z1831,(R Z6130 u28 28),Z1831,Z1831⟩,⟨(R u62 Z2777 62),(R Z6927 u104 104),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z320 71),Z4348,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1174 71),(R Z5522 u106 106),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2054 u38 38) u56 56),Z6414,(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨(R Z3120 u128 128),Z7096,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u76 Z579 76),Z4492,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u76 Z1439 76),(R Z5638 u115 115),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2325,(R (R Z6738 u28 28) u68 68),Z2325,Z2325⟩,⟨Z3456,(R (R Z7357 u28 28) u104 104),Z3456,Z3456⟩⟩,⟨⟨(R u76 Z790 76),Z4685,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1646,(R Z5803 u107 107),Z1646,Z1646⟩,⟨Z2560,(R Z6832 u68 68),Z2560,Z2560⟩,⟨Z3665,(R (R Z7526 u28 28) u104 104),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3927,(R Z7777 u104 104),(R u1 Z41 1)⟩,⟨Z1075,Z5436,Z1075,Z1075⟩,⟨(R (R Z1867 u68 68) u104 104),Z6198,(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),Z6960,(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4387 u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1235,(R Z5553 u107 107),Z1235,Z1235⟩,⟨Z2149,(R Z6494 u28 28),Z2149,Z2149⟩,⟨(R u127 Z3257 127),(R Z7153 u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z638,(R (R Z4570 u106 106) u115 115),Z638,Z638⟩,⟨Z1490,(R (R Z5675 u107 107) u115 115),Z1490,Z1490⟩,⟨(R u62 (R u14 Z2364 14) 62),(R Z6760 u68 68),(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3527,Z7417,Z3527,Z3527⟩⟩,⟨⟨(R u65 Z845 65),(R Z5212 u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1694 65),(R Z5843 u115 115),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2616,(R (R Z6851 u68 68) u104 104),Z2616,Z2616⟩,⟨Z3718,Z7576,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4220 u107 107),Z7828,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1105,(R Z5467 u106 106),Z1105,Z1105⟩,⟨(R u102 Z1955 102),Z6294,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u121 Z2949 121),Z7034,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4414,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5577 u115 115),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2212,Z6574,Z2212,Z2212⟩,⟨Z3339,(R Z7217 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R (R u14 Z676 14) u30 30),(R Z4608 u107 107),(R (R u14 Z676 14) u30 30),(R (R u14 Z676 14) u30 30)⟩,⟨(R Z1577 u63 63),(R Z5700 u115 115),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u127 Z2441 127),(R Z6789 u68 68),(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3589,Z7465,Z3589,Z3589⟩⟩,⟨⟨Z909,Z5243,Z909,Z909⟩,⟨Z1741,(R Z5986 u68 68),Z1741,Z1741⟩,⟨(R u20 Z2675 20),(R Z6878 u68 68),(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3762,Z7608,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R Z270 u38 38),Z4322,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u7 Z1137 7),Z5492,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1992 7),Z6354,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3022 57),Z7070,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z509,Z4454,Z509,Z509⟩,⟨Z1375,(R Z5613 u106 106),Z1375,Z1375⟩,⟨(R u76 Z2287 76),(R Z6678 u104 104),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3388,Z7307,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z739 71),Z4652,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u127 Z1595 127),(R (R Z5774 u106 106) u115 115),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R (R Z2501 u104 104) u128 128),(R Z6807 u68 68),(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3619,Z7499,Z3619,Z3619⟩⟩,⟨⟨(R u20 Z973 20),(R Z5275 u106 106),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R (R Z1815 u107 107) u115 115),Z6050,(R (R Z1815 u107 107) u115 115),(R (R Z1815 u107 107) u115 115)⟩,⟨Z2735,Z6895,Z2735,Z2735⟩,⟨Z3805,Z7705,Z3805,Z3805⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3825,Z7728,(R u1 Z7 1)⟩,⟨(R u20 Z982 20),(R Z5283 u107 107),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1820,(R Z6082 u104 104),Z1820,Z1820⟩,⟨Z2744,Z6900,Z2744,Z2744⟩⟩,⟨⟨(R u7 Z302 7),(R Z4334 u107 107),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1146 7),(R Z5501 u115 115),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2016 71),Z6374,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3048 121),Z7078,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4475 u106 106),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1385,(R Z5621 u107 107),Z1385,Z1385⟩,⟨Z2302,(R Z6715 u68 68),Z2302,Z2302⟩,⟨Z3427,Z7318,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z748 71),Z4659,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1614,(R Z5784 u106 106),Z1614,Z1614⟩,⟨Z2507,(R Z6812 u68 68),Z2507,Z2507⟩,⟨Z3641,(R Z7512 u28 28),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3866,(R (R Z7760 u28 28) u104 104),(R u65 Z28 65)⟩,⟨Z1051,(R Z5421 u106 106),Z1051,Z1051⟩,⟨Z1836,(R Z6150 u104 104),Z1836,Z1836⟩,⟨(R Z2848 u56 56),Z6934,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z326 71),Z4362,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u20 Z1193 20),(R Z5527 u115 115),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u57 Z2089 57),(R Z6431 u104 104),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 Z3181 62),Z7101,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u76 Z591 76),Z4508,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R Z1470 u30 30),Z5648,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2336,(R (R Z6743 u68 68) u104 104),Z2336,Z2336⟩,⟨Z3501,Z7398,Z3501,Z3501⟩⟩,⟨⟨(R u76 Z803 76),(R Z4695 u115 115),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R Z1657 u128 128),Z5817,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R Z2584 u58 58),(R Z6838 u68 68),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3692,Z7537,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4195,Z7799,(R u65 Z66 65)⟩,⟨Z1088,(R Z5444 u106 106),Z1088,Z1088⟩,⟨(R Z1894 u38 38),Z6222,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u57 Z2938 57),(R Z6972 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4395,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1248 57),Z5560,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2161 u58 58),Z6522,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨Z3317,(R Z7164 u104 104),Z3317,Z3317⟩⟩,⟨⟨(R Z649 u78 78),(R Z4582 u106 106),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R Z1499 u125 125),(R Z5682 u115 115),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2401,(R Z6767 u68 68),Z2401,Z2401⟩,⟨Z3534,Z7437,Z3534,Z3534⟩⟩,⟨⟨(R u65 Z854 65),Z5220,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1703 65),(R Z5864 u115 115),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2632,(R Z6859 u68 68),Z2632,Z2632⟩,⟨Z3735,(R Z7588 u28 28),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z194,Z4231,Z194,Z194⟩,⟨Z1114,(R Z5475 u107 107),Z1114,Z1114⟩,⟨(R (R u102 Z1972 102) u104 104),(R Z6311 u28 28),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u121 Z2956 121),Z7051,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4431 u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1358,Z5590,Z1358,Z1358⟩,⟨Z2245,(R Z6610 u104 104),Z2245,Z2245⟩,⟨Z3355,(R Z7273 u104 104),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z710 7),Z4623,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1582,(R (R Z5757 u106 106) u107 107),Z1582,Z1582⟩,⟨Z2461,(R Z6795 u68 68),Z2461,Z2461⟩,⟨Z3596,(R Z7479 u104 104),Z3596,Z3596⟩⟩,⟨⟨(R Z915 u90 90),Z5251,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u102 Z1757 102),(R Z6006 u68 68),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u20 Z2686 20),Z6884,(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z3778,(R Z7625 u104 104),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3837,(R Z7739 u28 28),(R u1 Z15 1)⟩,⟨(R (R u20 Z991 20) u28 28),Z5290,(R (R u20 Z991 20) u28 28),(R (R u20 Z991 20) u28 28)⟩,⟨Z1824,Z6098,Z1824,Z1824⟩,⟨Z2761,Z6918,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z310 7),Z4339,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u71 Z1161 71),(R Z5512 u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2022 71),Z6390,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7084,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z525 76),Z4481,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1390,(R Z5627 u115 115),Z1390,Z1390⟩,⟨Z2316,(R Z6724 u68 68),Z2316,Z2316⟩,⟨Z3445,Z7326,Z3445,Z3445⟩⟩,⟨⟨Z758,Z4668,Z758,Z758⟩,⟨Z1633,(R Z5792 u107 107),Z1633,Z1633⟩,⟨(R u57 Z2522 57),(R Z6816 u68 68),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3647,(R Z7517 u104 104),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3875,(R Z7764 u28 28),(R u65 Z32 65)⟩,⟨Z1058,(R Z5426 u115 115),Z1058,Z1058⟩,⟨Z1842,Z6170,Z1842,Z1842⟩,⟨(R u127 (R u120 Z2853 120) 127),(R Z6941 u104 104),(R u127 (R u120 Z2853 120) 127),(R u127 (R u120 Z2853 120) 127)⟩⟩,⟨⟨(R u71 Z330 71),Z4371,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u120 Z1212 120),(R Z5543 u106 106),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u121 Z2126 121),Z6439,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3205 126),Z7121,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u76 (R Z597 u68 68) 76),(R Z4558 u106 106),(R u76 (R Z597 u68 68) 76),(R u76 (R Z597 u68 68) 76)⟩,⟨Z1475,(R Z5666 u106 106),Z1475,Z1475⟩,⟨(R Z2346 u125 125),(R Z6747 u68 68),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3515,Z7404,Z3515,Z3515⟩⟩,⟨⟨(R u1 Z814 1),(R Z4703 u115 115),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1666 1),Z5824,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2590,(R (R Z6842 u28 28) u68 68),Z2590,Z2590⟩,⟨Z3707,Z7550,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4203,(R Z7810 u104 104),(R u65 Z70 65)⟩,⟨(R Z1097 u30 30),Z5448,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u102 Z1899 102),Z6238,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u57 Z2942 57),(R Z6992 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4400,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1277 121),Z5566,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2196,(R Z6542 u28 28),Z2196,Z2196⟩,⟨Z3323,Z7173,Z3323,Z3323⟩⟩,⟨⟨(R u14 Z654 14),(R Z4595 u107 107),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R (R Z1547 u78 78) u90 90),(R Z5688 u115 115),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨Z2423,(R Z6779 u68 68),Z2423,Z2423⟩,⟨Z3568,(R (R Z7448 u28 28) u104 104),Z3568,Z3568⟩⟩,⟨⟨(R u26 (R u20 Z866 20) 26),Z5228,(R u26 (R u20 Z866 20) 26),(R u26 (R u20 Z866 20) 26)⟩,⟨Z1714,(R Z5962 u68 68),Z1714,Z1714⟩,⟨Z2638,(R (R Z6864 u68 68) u104 104),Z2638,Z2638⟩,⟨Z3741,(R (R Z7592 u28 28) u104 104),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4247,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1125 u118 118),Z5481,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R (R (R u102 Z1976 102) u104 104) u118 118),(R Z6330 u104 104),(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118)⟩,⟨(R u121 Z2963 121),(R Z7058 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z436,Z4442,Z436,Z436⟩,⟨(R Z1365 u28 28),Z5594,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2253,(R Z6634 u104 104),Z2253,Z2253⟩,⟨Z3375,(R Z7297 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z719 7),(R Z4631 u115 115),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u127 Z1586 127),(R (R Z5763 u106 106) u115 115),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R Z2475 u64 64),(R Z6800 u68 68),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3611,Z7490,Z3611,Z3611⟩⟩,⟨⟨Z943,Z5256,Z943,Z943⟩,⟨Z1773,(R Z6022 u68 68),Z1773,Z1773⟩,⟨(R u120 Z2709 120),Z6888,(R u120 Z2709 120),(R u120 Z2709 120)⟩,⟨Z3784,(R Z7646 u28 28),Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3854,(R Z7747 u28 28),(R u65 Z20 65)⟩,⟨Z1023,Z5296,Z1023,Z1023⟩,⟨Z1828,Z6114,Z1828,Z1828⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z6922 u28 28),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z317 7),Z4344,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1169 71),(R Z5516 u115 115),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2051 u38 38) u56 56),Z6406,(R (R Z2051 u38 38) u56 56),(R (R Z2051 u38 38) u56 56)⟩,⟨Z3117,(R Z7090 u104 104),Z3117,Z3117⟩⟩,⟨⟨(R u76 Z575 76),Z4489,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u76 Z1426 76),(R Z5633 u115 115),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2321,(R Z6734 u68 68),Z2321,Z2321⟩,⟨Z3452,Z7346,Z3452,Z3452⟩⟩,⟨⟨(R u14 Z774 14),Z4678,(R u14 Z774 14),(R u14 Z774 14)⟩,⟨Z1640,(R Z5798 u107 107),Z1640,Z1640⟩,⟨(R u121 Z2550 121),(R Z6822 u68 68),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3658,(R Z7523 u28 28),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3879,(R Z7768 u28 28),(R u1 Z37 1)⟩,⟨Z1070,(R Z5433 u106 106),Z1070,Z1070⟩,⟨Z1858,Z6186,Z1858,Z1858⟩,⟨(R u127 (R u120 Z2860 120) 127),Z6950,(R u127 (R u120 Z2860 120) 127),(R u127 (R u120 Z2860 120) 127)⟩⟩,⟨⟨Z334,(R Z4382 u106 106),Z334,Z334⟩,⟨(R u120 Z1224 120),(R Z5547 u106 106),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2140,(R Z6454 u28 28),Z2140,Z2140⟩,⟨(R u127 Z3254 127),Z7145,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u14 Z605 14),(R Z4566 u106 106),(R u14 Z605 14),(R u14 Z605 14)⟩,⟨Z1481,(R Z5672 u107 107),Z1481,Z1481⟩,⟨(R u62 Z2354 62),(R (R Z6754 u28 28) u68 68),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3522,(R Z7413 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R u1 Z827 1),Z5208,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u1 Z1675 1),(R Z5838 u115 115),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2608 u118 118),(R (R Z6847 u28 28) u68 68),(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3713,Z7564,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4216 u106 106),(R Z7824 u104 104),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1102 u30 30),(R (R Z5464 u106 106) u107 107),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u102 Z1905 102),Z6266,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u57 Z2946 57),(R Z7017 u104 104),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4406,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u26 Z1296 26),(R Z5572 u115 115),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2207,(R Z6558 u28 28),Z2207,Z2207⟩,⟨Z3328,Z7203,Z3328,Z3328⟩⟩,⟨⟨(R u14 Z663 14),(R (R Z4602 u107 107) u115 115),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1564,Z5694,Z1564,Z1564⟩,⟨Z2431,(R Z6785 u68 68),Z2431,Z2431⟩,⟨Z3574,Z7461,Z3574,Z3574⟩⟩,⟨⟨(R u26 (R u20 Z879 20) 26),(R Z5238 u107 107),(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨(R Z1734 u38 38),(R Z5974 u68 68),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2669,(R (R Z6874 u68 68) u104 104),Z2669,Z2669⟩,⟨Z3758,(R Z7596 u28 28),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4316,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1129,Z5488,Z1129,Z1129⟩,⟨(R u7 Z1986 7),Z6346,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3018,Z7064,Z3018,Z3018⟩⟩,⟨⟨(R u26 (R u14 Z459 14) 26),(R Z4450 u115 115),(R u26 (R u14 Z459 14) 26),(R u26 (R u14 Z459 14) 26)⟩,⟨Z1372,(R Z5610 u106 106),Z1372,Z1372⟩,⟨(R Z2264 u12 12),Z6650,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3384,(R Z7302 u104 104),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z725 7),Z4643,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1591,(R (R Z5769 u106 106) u115 115),Z1591,Z1591⟩,⟨Z2484,(R Z6804 u68 68),Z2484,Z2484⟩,⟨Z3615,(R Z7496 u104 104),Z3615,Z3615⟩⟩,⟨⟨(R (R Z968 u84 84) u115 115),(R Z5271 u106 106),(R (R Z968 u84 84) u115 115),(R (R Z968 u84 84) u115 115)⟩,⟨Z1788,Z6038,Z1788,Z1788⟩,⟨Z2725,Z6892,Z2725,Z2725⟩,⟨Z3792,(R Z7693 u28 28),Z3792,Z3792⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3861,(R Z7751 u28 28),(R u65 Z24 65)⟩,⟨Z1044,(R Z5305 u115 115),Z1044,Z1044⟩,⟨Z1832,Z6134,Z1832,Z1832⟩,⟨(R u62 Z2781 62),Z6928,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4350 u115 115),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1175 71),(R Z5523 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2055 u56 56),Z6415,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R Z3123 u128 128),(R Z7097 u28 28),(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨(R u76 Z582 76),(R Z4494 u115 115),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5639,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2328,(R Z6739 u68 68),Z2328,Z2328⟩,⟨Z3458,(R Z7361 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u76 Z791 76),Z4686,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1649,(R Z5805 u107 107),Z1649,Z1649⟩,⟨Z2576,(R Z6833 u68 68),Z2576,Z2576⟩,⟨Z3670,(R Z7527 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3939 u107 107),Z7778,(R u1 Z42 1)⟩,⟨Z1076,Z5437,Z1076,Z1076⟩,⟨(R (R Z1869 u68 68) u104 104),Z6202,(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨(R (R u120 (R Z2926 u118 118) 120) u128 128),(R Z6961 u28 28),(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R u120 (R Z2926 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4388 u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R Z5554 u107 107) u115 115),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2151,Z6498,Z2151,Z2151⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z7154,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨Z641,(R (R Z4571 u106 106) u115 115),Z641,Z641⟩,⟨(R Z1495 u125 125),(R Z5676 u107 107),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u62 (R u14 Z2367 14) 62),(R Z6762 u68 68),(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3528,(R Z7418 u104 104),Z3528,Z3528⟩⟩,⟨⟨(R u65 Z847 65),(R Z5213 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1695 65),(R Z5845 u115 115),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2619,(R Z6852 u68 68),Z2619,Z2619⟩,⟨Z3719,(R Z7578 u28 28),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4224,Z7830,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1107,(R (R Z5468 u106 106) u115 115),Z1107,Z1107⟩,⟨(R u102 Z1957 102),Z6298,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u121 Z2951 121),Z7037,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4415,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z5579 u115 115),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2213,Z6586,Z2213,Z2213⟩,⟨Z3341,(R Z7222 u104 104),Z3341,Z3341⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),(R Z4614 u107 107),(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨(R Z1578 u63 63),Z5703,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u127 Z2443 127),(R Z6790 u68 68),(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3591,(R Z7469 u104 104),Z3591,Z3591⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5245,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u102 Z1744 102),(R (R Z5990 u28 28) u68 68),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u20 Z2676 20),(R Z6879 u68 68),(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3763,(R Z7613 u104 104),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u102 Z286 102),(R Z4329 u106 106),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u7 Z1139 7),(R Z5494 u115 115),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1993 7),Z6358,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3032 57),(R Z7072 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z512,Z4462,Z512,Z512⟩,⟨Z1376,(R Z5615 u106 106),Z1376,Z1376⟩,⟨(R u76 Z2288 76),(R Z6682 u104 104),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3390,Z7308,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z740 71),(R Z4654 u115 115),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u127 Z1597 127),(R Z5775 u106 106),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R Z2503 u128 128),(R (R Z6808 u28 28) u68 68),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3620,Z7500,Z3620,Z3620⟩⟩,⟨⟨(R u20 Z974 20),(R Z5278 u107 107),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R (R Z1816 u107 107) u115 115),Z6054,(R (R Z1816 u107 107) u115 115),(R (R Z1816 u107 107) u115 115)⟩,⟨Z2738,(R Z6896 u104 104),Z2738,Z2738⟩,⟨Z3806,Z7708,Z3806,Z3806⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38851 ok38851)
