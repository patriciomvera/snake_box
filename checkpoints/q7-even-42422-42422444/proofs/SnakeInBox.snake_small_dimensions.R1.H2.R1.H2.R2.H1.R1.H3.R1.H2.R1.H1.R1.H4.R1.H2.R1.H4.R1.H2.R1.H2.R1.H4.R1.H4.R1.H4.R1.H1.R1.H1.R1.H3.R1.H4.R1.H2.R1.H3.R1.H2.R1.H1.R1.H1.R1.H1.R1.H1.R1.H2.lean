import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s32208 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1053947874981527616) (lf 107756703318048) (lf 90117)) (node (lf 169328347742228) (lf 9150611981338590085174) (lf 169328347742228) (lf 169328347742228)) (node (lf 1794139) (lf 138001461116940) (lf 1794139) (lf 1794139)) (node (lf 3219847) (lf 999889283538255880) (lf 3219847) (lf 3219847))) (node (node (lf 1187981) (lf 1035926880543096884) (lf 7453376409769309945894) (lf 1187981)) (node (lf 21475368992) (lf 1035933474257174592) (lf 21475368992) (lf 21475368992)) (node (lf 7181459523) (lf 134705073340448) (lf 7181459523) (lf 7181459523)) (node (lf 3522861) (lf 6272559594774731063308) (lf 3522861) (lf 3522861))) (node (node (lf 10404368998033136959498) (lf 1080989265095950436) (lf 936856487383924804) (lf 10404368998033136959498)) (node (lf 48933703852041) (lf 1080989262411497544) (lf 48933703852041) (lf 48933703852041)) (node (lf 9224444023324234301610) (lf 134705073340464) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3424613) (lf 936830091722489876) (lf 3424613) (lf 3424613))) (node (node (lf 10847144912193109417990) (lf 8634085131775761973300) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 16174948497) (lf 8634103170363527299168) (lf 16174948497) (lf 16174948497)) (node (lf 2056403) (lf 104462999977992) (lf 2056403) (lf 2056403)) (node (lf 128653061865479) (lf 882795691481792534) (lf 128653061865479) (lf 128653061865479)))) (node (node (node (lf 1597573) (lf 126452897726548) (lf 999906875724562464) (lf 1597573)) (node (lf 11437512780695877238806) (lf 1116998268757737530) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 53332690034775) (lf 134701180551190) (lf 53332690034775) (lf 53332690034775)) (node (lf 3227913) (lf 909820588183601160) (lf 3227913) (lf 3227913))) (node (node (lf 1433735) (lf 119856968712250) (lf 891817191233077290) (lf 1433735)) (node (lf 6644359235) (lf 8634040102376557953088) (lf 6644359235) (lf 6644359235)) (node (lf 15906676963) (lf 1103496268921569316) (lf 15906676963) (lf 15906676963)) (node (lf 3440955) (lf 891789696731103244) (lf 3440955) (lf 3440955))) (node (node (lf 2214846487) (lf 98960878813236) (lf 8191291225207982391364) (lf 2214846487)) (node (lf 129207314768067) (lf 1053962166686400596) (lf 129207314768067) (lf 129207314768067)) (node (lf 7449960551) (lf 134703329296452) (lf 7449960551) (lf 7449960551)) (node (lf 3441009) (lf 765693303735009300) (lf 3441009) (lf 3441009))) (node (node (lf 95668988559498) (lf 1080963973643714614) (lf 95668988559498) (lf 95668988559498)) (node (lf 46734814781461) (lf 9150639029324633423974) (lf 46734814781461) (lf 46734814781461)) (node (lf 974903) (lf 104463536914440) (lf 974903) (lf 974903)) (node (lf 1008905281637974068) (lf 108856349163542) (lf 1008905281637974068) (lf 1008905281637974068)))) (node (node (node (lf 2483134469) (lf 1080983766396960858) (lf 936849888569327652) (lf 2483134469)) (node (lf 136902151184567) (lf 131948912214074) (lf 136902151184567) (lf 136902151184567)) (node (lf 1008928926708973774) (lf 138002668584982) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3227925) (lf 114361557975048) (lf 3227925) (lf 3227925))) (node (node (lf 10403094675) (lf 117657945423944) (lf 936857579513495600) (lf 10403094675)) (node (lf 55531042021381) (lf 8855464081656258527296) (lf 55531042021381) (lf 55531042021381)) (node (lf 16577847527) (lf 1130512369261789222) (lf 16577847527) (lf 16577847527)) (node (lf 3342663) (lf 891789696731316236) (lf 3342663) (lf 3342663))) (node (node (lf 3422855203) (lf 9150449850652492824628) (lf 3422855203) (lf 3422855203)) (node (lf 5436465227) (lf 1117021358502264916) (lf 5436465227) (lf 5436465227)) (node (lf 1076488969238724782) (lf 1130525565414785092) (lf 1076488969238724782) (lf 1076488969238724782)) (node (lf 3416479) (lf 1071957876316946452) (lf 3416479) (lf 3416479))) (node (node (lf 3154468903) (lf 1026920777310076982) (lf 3154468903) (lf 3154468903)) (node (lf 119311441748167) (lf 138000118136840) (lf 119311441748167) (lf 119311441748167)) (node (lf 16712130777) (lf 107756703105032) (lf 16712130777) (lf 16712130777)) (node (lf 1008906378532012043) (lf 936856480001851414) (lf 1008906378532012043) (lf 1008906378532012043)))) (node (node (node (lf 1368199) (lf 1080990361923141643) (lf 101166210220070) (lf 1368199)) (node (lf 172627285327898) (lf 1117015860944044090) (lf 172627285327898) (lf 172627285327898)) (node (lf 12986944728738332016672) (lf 1130534358689366042) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3244321) (lf 909835981346619400) (lf 3244321) (lf 3244321))) (node (node (lf 810731505810817156) (lf 981902376712224854) (lf 972885284000301124) (lf 810731505810817156)) (node (lf 98531217821735768159698950) (lf 1026938369496236104) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1974501) (lf 1130517867088445482) (lf 1974501) (lf 1974501)) (node (lf 3391829) (lf 8191327223218675843084) (lf 3391829) (lf 3391829))) (node (node (lf 6778429477) (lf 1080962874132299828) (lf 6778429477) (lf 6778429477)) (node (lf 16040714443) (lf 8855473100950141190230) (lf 16040714443) (lf 16040714443)) (node (lf 974947) (lf 1130525565817438282) (lf 974947) (lf 974947)) (node (lf 126452897726475) (lf 8781559987581718446100) (lf 126452897726475) (lf 126452897726475))) (node (node (lf 3959857203) (lf 8634040096878999814198) (lf 3959857203) (lf 3959857203)) (node (lf 66526963769431) (lf 134705073340424) (lf 66526963769431) (lf 66526963769431)) (node (lf 1941693) (lf 107756703186952) (lf 1941693) (lf 1941693)) (node (lf 131948912001031) (lf 104465953931290) (lf 131948912001031) (lf 131948912001031))))) (node (node (node (node (lf 548871) (lf 117656804573256) (lf 12752191520) (lf 548871)) (node (lf 103916265447573) (lf 8855491097756464660534) (lf 103916265447573) (lf 103916265447573)) (node (lf 52232909840411) (lf 1103492968776024076) (lf 52232909840411) (lf 52232909840411)) (node (lf 3285391) (lf 104464745021448) (lf 3285391) (lf 3285391))) (node (node (lf 647199) (lf 864791194214334518) (lf 8781541983078813581350) (lf 647199)) (node (lf 106115624304824) (lf 963875879145603136) (lf 106115624304824) (lf 106115624304824)) (node (lf 15772475619) (lf 1130494776941264932) (lf 15772475619) (lf 15772475619)) (node (lf 3309873) (lf 7231790286609372577804) (lf 3309873) (lf 3309873))) (node (node (lf 981871590588432522) (lf 1117019161626607718) (lf 972886383914582086) (lf 981871590588432522)) (node (lf 12101460473106039078920) (lf 1117019159478976584) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 15906726117) (lf 16845881528) (lf 15906726117) (lf 15906726117)) (node (lf 3424615) (lf 828752501322055700) (lf 3424615) (lf 3424615))) (node (node (lf 8486322024707295297670) (lf 8634103146174271488052) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5839167571) (lf 8855473106447699329120) (lf 5839167571) (lf 5839167571)) (node (lf 1728691) (lf 936825693675814920) (lf 1728691) (lf 1728691)) (node (lf 136349643497592) (lf 999889283538255894) (lf 136349643497592) (lf 136349643497592)))) (node (node (node (lf 1204363) (lf 131948912214027) (lf 972886377069330464) (lf 1204363)) (node (lf 105015642841255) (lf 123151745351738) (lf 105015642841255) (lf 105015642841255)) (node (lf 52232909938719) (lf 138000118136854) (lf 52232909938719) (lf 52232909938719)) (node (lf 3178765) (lf 12348424200) (lf 3178765) (lf 3178765))) (node (node (lf 1695919) (lf 128653061865530) (lf 7969885246033140170794) (lf 1695919)) (node (lf 15235326147) (lf 8412697187890150195264) (lf 15235326147) (lf 15235326147)) (node (lf 9003074083391570215076) (lf 1130525563267301412) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3375425) (lf 738667307118886924) (lf 3375425) (lf 3375425))) (node (node (lf 6375596055) (lf 1026919677798334516) (lf 8191327255104513048646) (lf 6375596055)) (node (lf 14027415693) (lf 1035951066443415636) (lf 14027415693) (lf 14027415693)) (node (lf 7449927727) (lf 138002266832970) (lf 7449927727) (lf 7449927727)) (node (lf 3391859) (lf 7674611227969055965204) (lf 3391859) (lf 3391859))) (node (node (lf 1053937981793255562) (lf 7896071254737473241142) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 5704818709) (lf 137998104625160) (lf 5704818709) (lf 5704818709)) (node (lf 16712130791) (lf 936830091722391560) (lf 16712130791) (lf 16712130791)) (node (lf 1053941275965161479) (lf 107764488110102) (lf 1053941275965161479) (lf 1053941275965161479)))) (node (node (node (lf 4630814725) (lf 1035951068658057312) (lf 972881984123240484) (lf 4630814725)) (node (lf 12953526453) (lf 1026938369496236090) (lf 12953526453) (lf 12953526453)) (node (lf 1008928926440472734) (lf 138004682096662) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3227927) (lf 107764890763272) (lf 3227927) (lf 3227927))) (node (node (lf 14161240211) (lf 126454038577224) (lf 972891874627551280) (lf 14161240211)) (node (lf 15369543813) (lf 9150620994035402981440) (lf 15369543813) (lf 15369543813)) (node (lf 15503777959) (lf 1103500667102363686) (lf 15503777959) (lf 15503777959)) (node (lf 3490121) (lf 891813890684928012) (lf 3490121) (lf 3490121))) (node (node (lf 6644097059) (lf 1008905279020531764) (lf 6644097059) (lf 6644097059)) (node (lf 5302214727) (lf 8634058128869695373398) (lf 5302214727) (lf 5302214727)) (node (lf 202317723713584) (lf 1130514570432561222) (lf 202317723713584) (lf 202317723713584)) (node (lf 3441023) (lf 7453367392674450538516) (lf 3441023) (lf 3441023))) (node (node (lf 12819226795) (lf 1116992771199664182) (lf 12819226795) (lf 12819226795)) (node (lf 122609976631495) (lf 16845832200) (lf 122609976631495) (lf 122609976631495)) (node (lf 16711884985) (lf 118753161560072) (lf 16711884985) (lf 16711884985)) (node (lf 105562176487482) (lf 909835981346619414) (lf 105562176487482) (lf 105562176487482)))) (node (node (node (lf 1188989884648439812) (lf 1080992562489983082) (lf 104465954029606) (lf 1188989884648439812)) (node (lf 1581245) (lf 1117018059967332410) (lf 1581245) (lf 1581245)) (node (lf 141302345441489) (lf 137999849668640) (lf 141302345441489) (lf 141302345441489)) (node (lf 3162407) (lf 936859778536783880) (lf 3162407) (lf 3162407))) (node (node (lf 10256777044238822162438) (lf 1080981568514555990) (lf 936857586492899398) (lf 10256777044238822162438)) (node (lf 1035945575395639430) (lf 1117010363385823304) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1925227) (lf 1130534359763107882) (lf 1925227) (lf 1925227)) (node (lf 3424599) (lf 882786895388655636) (lf 3424599) (lf 3424599))) (node (node (lf 125906229436579) (lf 8486466143189543338036) (lf 125906229436579) (lf 125906229436579)) (node (lf 1712209) (lf 8634085152666482901082) (lf 1712209) (lf 1712209)) (node (lf 811059) (lf 1130525566220091472) (lf 811059) (lf 811059)) (node (lf 98966248153140) (lf 101165404733462) (lf 98966248153140) (lf 98966248153140))) (node (node (lf 3959840787) (lf 8412697182392592056374) (lf 3959840787) (lf 3959840787)) (node (lf 66526426865737) (lf 1103463281961631756) (lf 66526426865737) (lf 66526426865737)) (node (lf 25636552798) (lf 118753161641992) (lf 25636552798) (lf 25636552798)) (node (lf 136348502523962) (lf 7969885237237047148570) (lf 136348502523962) (lf 136348502523962))))) (node (node (node (node (lf 286739) (lf 128651921014856) (lf 118759604551712) (lf 286739)) (node (lf 9002857884217955877012) (lf 105558753935418) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1126021967331868874) (lf 1103512759985618956) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3350935) (lf 936839987327189000) (lf 3350935) (lf 3350935))) (node (node (lf 1187975) (lf 1026920780799967286) (lf 8781623047872106397734) (lf 1187975)) (node (lf 140750441906360) (lf 1035933474257272896) (lf 140750441906360) (lf 140750441906360)) (node (lf 15772442787) (lf 134702523777060) (lf 15772442787) (lf 15772442787)) (node (lf 3424565) (lf 7969660049559096819724) (lf 3424565) (lf 3424565))) (node (node (lf 12684796045) (lf 819754093060210740) (lf 972891881472720976) (lf 12684796045)) (node (lf 12175328519692063694858) (lf 1008923970718318676) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 1941733) (lf 134703731900490) (lf 1941733) (lf 1941733)) (node (lf 3441003) (lf 6272640663966070390804) (lf 3441003) (lf 3441003))) (node (node (lf 1515685) (lf 8855473082258443518004) (lf 1515685) (lf 1515685)) (node (lf 14698602707) (lf 9150666047623862812768) (lf 14698602707) (lf 14698602707)) (node (lf 2007221) (lf 81365337014280) (lf 2007221) (lf 2007221)) (node (lf 864790093561856052) (lf 936839987327189014) (lf 864790093561856052) (lf 864790093561856052)))) (node (node (node (lf 1597587) (lf 1008923970718318603) (lf 999913472794427424) (lf 1597587)) (node (lf 1107986675685277862) (lf 131948912115770) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 6376054815) (lf 16845832214) (lf 6376054815) (lf 6376054815)) (node (lf 3326221) (lf 111055640854536) (lf 3326221) (lf 3326221))) (node (node (lf 1204243) (lf 105563317502016) (lf 118759604551728) (lf 1204243)) (node (lf 14161633475) (lf 9150566950839874437184) (lf 14161633475) (lf 14161633475)) (node (lf 65428391780423) (lf 137999849750566) (lf 65428391780423) (lf 65428391780423)) (node (lf 3522881) (lf 909804095509102604) (lf 3522881) (lf 3522881))) (node (node (lf 122058542669978) (lf 864790089333997620) (lf 8191327260602071187536) (lf 122058542669978)) (node (lf 14027366541) (lf 1035953265466703956) (lf 14027366541) (lf 14027366541)) (node (lf 132507192090799) (lf 138003206357080) (lf 132507192090799) (lf 132507192090799)) (node (lf 3408249) (lf 909808493555744788) (lf 3408249) (lf 3408249))) (node (node (lf 3288637453) (lf 8486367065097252634678) (lf 3288637453) (lf 3288637453)) (node (lf 52232775720983) (lf 16844505096) (lf 52232775720983) (lf 52232775720983)) (node (lf 16577781943) (lf 84664140349448) (lf 16577781943) (lf 16577781943)) (node (lf 1080962874132037639) (lf 118759604551702) (lf 1080962874132037639) (lf 1080962874132037639)))) (node (node (node (lf 13221666949) (lf 1035953265466703883) (lf 8191237164420267802660) (lf 13221666949)) (node (lf 16711622837) (lf 1026940568519524410) (lf 16711622837) (lf 16711622837)) (node (lf 6510338129) (lf 1130496975293464602) (lf 6510338129) (lf 6510338129)) (node (lf 3162395) (lf 118760007204872) (lf 3162395) (lf 3162395))) (node (node (lf 46732801122309) (lf 117657945423956) (lf 108864403341382) (lf 46732801122309)) (node (lf 56629748359235) (lf 117653516222536) (lf 56629748359235) (lf 56629748359235)) (node (lf 9076870067985174806694) (lf 1103512761730449446) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3260747) (lf 891817189219811340) (lf 3260747) (lf 3260747))) (node (node (lf 11476983971) (lf 1080962874132201524) (lf 11476983971) (lf 11476983971)) (node (lf 7449731143) (lf 8634085150467459645526) (lf 7449731143) (lf 7449731143)) (node (lf 16175194349) (lf 1103503967784779846) (lf 16175194349) (lf 16175194349)) (node (lf 10201653259) (lf 8781532965983954173972) (lf 10201653259) (lf 10201653259))) (node (node (lf 16040583343) (lf 1026920777310175286) (lf 16040583343) (lf 16040583343)) (node (lf 1108004270019068102) (lf 134703462531080) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 2105595) (lf 104463939616776) (lf 2105595) (lf 2105595)) (node (lf 5637619723) (lf 936859778536783894) (lf 5637619723) (lf 5637619723)))) (node (node (node (lf 352267) (lf 1117024657037197323) (lf 936849888703545382) (lf 352267)) (node (lf 864796144030826654) (lf 1080992560946430010) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 140752589668560) (lf 16443179040) (lf 140752589668560) (lf 140752589668560)) (node (lf 3309863) (lf 999913472794427400) (lf 3309863) (lf 3309863))) (node (node (lf 12349284500) (lf 1053962169773539418) (lf 936859785516154954) (lf 12349284500)) (node (lf 48933166964805) (lf 1080983764853276744) (lf 48933166964805) (lf 48933166964805)) (node (lf 1630363545429098538) (lf 16845881392) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3277151) (lf 972858889278242836) (lf 3277151) (lf 3277151))) (node (node (lf 125906229436549) (lf 8265123228703135580212) (lf 125906229436549) (lf 125906229436549)) (node (lf 1513262256791076936) (lf 9150612001129799385178) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 2007267) (lf 666609712007053320) (lf 2007267) (lf 2007267)) (node (lf 10201653320) (lf 91262015504406) (lf 10201653320) (lf 10201653320))) (node (node (lf 12282388643) (lf 8412724203990356328502) (lf 12282388643) (lf 12282388643)) (node (lf 136903762043033) (lf 134699569905676) (lf 136903762043033) (lf 136903762043033)) (node (lf 17249018049) (lf 765702099425329160) (lf 17249018049) (lf 17249018049)) (node (lf 105558753935371) (lf 936838887815544864) (lf 105558753935371) (lf 105558753935371))))) (node (node (node (node (lf 1106053) (lf 117653516222475) (lf 891820483057057824) (lf 1106053)) (node (lf 65424633159703) (lf 1026926274868150330) (lf 65424633159703) (lf 65424633159703)) (node (lf 794715) (lf 138001461182484) (lf 794715) (lf 794715)) (node (lf 3547567) (lf 93461709930504) (lf 3547567) (lf 3547567))) (node (node (lf 1302667) (lf 105563317338170) (lf 891813892698193962) (lf 1302667)) (node (lf 5570601027) (lf 8043744292016778559552) (lf 5570601027) (lf 5570601027)) (node (lf 195719848542244) (lf 1130511269615927332) (lf 195719848542244) (lf 195719848542244)) (node (lf 3424567) (lf 738667307118805004) (lf 3424567) (lf 3424567))) (node (node (lf 103364428988556) (lf 8412535051706494795828) (lf 1071975471321563224) (lf 103364428988556)) (node (lf 14698504387) (lf 1080981565829988436) (lf 14698504387) (lf 14698504387)) (node (lf 7584211047) (lf 134705074077790) (lf 7584211047) (lf 7584211047)) (node (lf 3285391) (lf 7305658332095684329492) (lf 3285391) (lf 3285391))) (node (node (lf 7181131819) (lf 9150666023434607001652) (lf 7181131819) (lf 7181131819)) (node (lf 14698569875) (lf 8855491123045232099428) (lf 14698569875) (lf 14698569875)) (node (lf 8121147479) (lf 747678904554258440) (lf 8121147479) (lf 8121147479)) (node (lf 98961684070411) (lf 882798990016725014) (lf 98961684070411) (lf 98961684070411)))) (node (node (node (lf 1409359877) (lf 1117010364392734806) (lf 7305676355290286866468) (lf 1409359877)) (node (lf 101717107974297) (lf 123151745450042) (lf 101717107974297) (lf 101717107974297)) (node (lf 123710025195679) (lf 134703462531094) (lf 123710025195679) (lf 123710025195679)) (node (lf 3260687) (lf 12752191496) (lf 3260687) (lf 3260687))) (node (node (lf 5570207763) (lf 1053947876122378304) (lf 936856480001851440) (lf 5570207763)) (node (lf 46734143692867) (lf 8855446067257749012544) (lf 46734143692867) (lf 46734143692867)) (node (lf 13208400242012121219110) (lf 138001461329958) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3211591) (lf 828753600296828940) (lf 3211591) (lf 3211591))) (node (node (lf 158336117375009) (lf 8265006135112823734324) (lf 158336117375009) (lf 158336117375009)) (node (lf 129756332376204) (lf 1053968763756265556) (lf 129756332376204) (lf 129756332376204)) (node (lf 1080995317913796782) (lf 1103496271069052996) (lf 1080995317913796782) (lf 1080995317913796782)) (node (lf 3506553) (lf 882806691967041556) (lf 3506553) (lf 3506553))) (node (node (lf 1433647) (lf 100061195862070) (lf 1433647) (lf 1433647)) (node (lf 65426780905495) (lf 137999715434504) (lf 65426780905495) (lf 65426780905495)) (node (lf 206716307161176) (lf 93461307113480) (lf 206716307161176) (lf 206716307161176)) (node (lf 1116991671687872523) (lf 114361960628246) (lf 1116991671687872523) (lf 1116991671687872523)))) (node (node (node (lf 73735) (lf 1117018059967332363) (lf 7969930278730879074340) (lf 73735)) (node (lf 16711622809) (lf 1026943867054456890) (lf 16711622809) (lf 16711622809)) (node (lf 53332689952801) (lf 1103489671180615706) (lf 53332689952801) (lf 53332689952801)) (node (lf 3293467) (lf 909834881834975240) (lf 3293467) (lf 3293467))) (node (node (lf 12147925139) (lf 126454038577236) (lf 122058542874718) (lf 12147925139)) (node (lf 98530627489893313900199942) (lf 128649974677576) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16712081639) (lf 138001461362730) (lf 16712081639) (lf 16712081639)) (node (lf 3211601) (lf 7969876222341210996748) (lf 3211601) (lf 3211601))) (node (node (lf 1351717) (lf 1008905279020630068) (lf 1351717) (lf 1351717)) (node (lf 14966989007) (lf 8634103164865969160278) (lf 14966989007) (lf 14966989007)) (node (lf 141303419363537) (lf 1103496271471706186) (lf 141303419363537) (lf 141303419363537)) (node (lf 117656804573195) (lf 8191246162823429537812) (lf 117656804573195) (lf 117656804573195))) (node (node (lf 7583834161) (lf 1116992771199762486) (lf 7583834161) (lf 7583834161)) (node (lf 53332287348821) (lf 134704133701640) (lf 53332287348821) (lf 53332287348821)) (node (lf 2105581) (lf 91262015504392) (lf 2105581) (lf 2105581)) (node (lf 126452897726522) (lf 1071975465952673814) (lf 126452897726522) (lf 126452897726522)))) (node (node (node (lf 1400971) (lf 963869286505037876) (lf 7305793449980110340134) (lf 1400971)) (node (lf 864796144030826654) (lf 963875879145504832) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7181475939) (lf 138001997414432) (lf 7181475939) (lf 7181475939)) (node (lf 3375405) (lf 5682263784414951669772) (lf 3375405) (lf 3375405))) (node (node (lf 14497022105) (lf 1053965468308422752) (lf 1071971072872398928) (lf 14497022105)) (node (lf 48933166964745) (lf 1080987063388209224) (lf 48933166964745) (lf 48933166964745)) (node (lf 131407411962027) (lf 138002265882672) (lf 131407411962027) (lf 131407411962027)) (node (lf 3490145) (lf 8191048004439824875540) (lf 3490145) (lf 3490145))) (node (node (lf 56628540203047) (lf 8855419039062914973748) (lf 56628540203047) (lf 56628540203047)) (node (lf 15101206735) (lf 8855491117547673960538) (lf 15101206735) (lf 15101206735)) (node (lf 2023651) (lf 747674506507681800) (lf 2023651) (lf 2023651)) (node (lf 123155503964256) (lf 107756703186966) (lf 123155503964256) (lf 123155503964256))) (node (node (lf 29140480991253) (lf 9150593966940080570422) (lf 29140480991253) (lf 29140480991253)) (node (lf 1117015867454570648) (lf 1130496974353940492) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 1157561459784024256) (lf 882795691481792520) (lf 1157561459784024256) (lf 1157561459784024256)) (node (lf 1026926274868150279) (lf 891803990382395424) (lf 1026926274868150279) (lf 1026926274868150279)))))) (node (node (node (node (node (lf 155653) (lf 1116998269764829248) (lf 108856349163552) (lf 155653)) (node (lf 101716973740181) (lf 8634112154473037873206) (lf 101716973740181) (lf 101716973740181)) (node (lf 6376087579) (lf 1103489670241091596) (lf 6376087579) (lf 6376087579)) (node (lf 3227907) (lf 1071946878649925640) (lf 3227907) (lf 3227907))) (node (node (lf 1155205) (lf 1053941279052611636) (lf 7674737338654227218470) (lf 1155205)) (node (lf 175926222913568) (lf 1053947873035092032) (lf 175926222913568) (lf 175926222913568)) (node (lf 15772459235) (lf 138003608223776) (lf 15772459235) (lf 15772459235)) (node (lf 3178801) (lf 666609713886167052) (lf 3178801) (lf 3178801))) (node (node (lf 10404369013426501148682) (lf 1117018062114979940) (lf 972885284402954308) (lf 10404369013426501148682)) (node (lf 12101460473106039095364) (lf 1117018059967332424) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 9224435015574619766954) (lf 138003608223792) (lf 9224435015574619766954) (lf 9224435015574619766954)) (node (lf 3457381) (lf 1071938082556870676) (lf 3457381) (lf 3457381))) (node (node (lf 12282290339) (lf 8855446060660679245876) (lf 12282290339) (lf 12282290339)) (node (lf 132506252353681) (lf 8855464099248444571744) (lf 132506252353681) (lf 132506252353681)) (node (lf 2056371) (lf 882782497342062600) (lf 2056371) (lf 2056371)) (node (lf 128653061865483) (lf 891802890870751254) (lf 128653061865483) (lf 128653061865483)))) (node (node (node (lf 1204359) (lf 126450682986507) (lf 1071964470836232224) (lf 1204359)) (node (lf 1396180759362191382) (lf 5637734458) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 6510338139) (lf 137999715434518) (lf 6510338139) (lf 6510338139)) (node (lf 3260681) (lf 936842186350477320) (lf 3260681) (lf 3260681))) (node (node (lf 1695879) (lf 123155503644730) (lf 972881984525893674) (lf 1695879)) (node (lf 13356277955) (lf 8855401031261475225664) (lf 13356277955) (lf 13356277955)) (node (lf 15369789637) (lf 1130517866685792292) (lf 15369789637) (lf 15369789637)) (node (lf 3473723) (lf 936825693675896844) (lf 3473723) (lf 3473723))) (node (node (lf 6375612447) (lf 98961684119604) (lf 8191327254005001420868) (lf 6375612447)) (node (lf 8634058124478159274122) (lf 1080983764853276756) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 61030076833871) (lf 138001864179780) (lf 61030076833871) (lf 61030076833871)) (node (lf 3457393) (lf 828755799856988180) (lf 3457393) (lf 3457393))) (node (node (lf 1053937981793255562) (lf 1116992771199549494) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 5973385285) (lf 9150666050922397696102) (lf 5973385285) (lf 5973385285)) (node (lf 7986798679) (lf 882786895388639240) (lf 7986798679) (lf 7986798679)) (node (lf 1026919677798285319) (lf 114354578391062) (lf 1026919677798285319) (lf 1026919677798285319)))) (node (node (node (lf 4630618117) (lf 1080983764853276683) (lf 972878685588357156) (lf 4630618117)) (node (lf 12416639129) (lf 136347495596090) (lf 12416639129) (lf 12416639129)) (node (lf 8265145767599913156766) (lf 134704670638102) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3277077) (lf 118759604551688) (lf 3277077) (lf 3277077))) (node (node (lf 12013707411) (lf 119856968712264) (lf 972886377069330480) (lf 12013707411)) (node (lf 11953868501719538221060) (lf 9150611986836148224064) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16040911047) (lf 1130514568285077542) (lf 16040911047) (lf 16040911047)) (node (lf 3408201) (lf 999876089398820876) (lf 3408201) (lf 3408201))) (node (node (lf 6644080675) (lf 98961684234292) (lf 6644080675) (lf 6644080675)) (node (lf 5436465223) (lf 1117024657037197396) (lf 5436465223) (lf 5436465223)) (node (lf 1974385) (lf 1103512763743715396) (lf 1974385) (lf 1974385)) (node (lf 3359103) (lf 891817189756682260) (lf 3359103) (lf 3359103))) (node (node (lf 7449468971) (lf 1035927976699035702) (lf 7449468971) (lf 7449468971)) (node (lf 122610110881991) (lf 16442064904) (lf 122610110881991) (lf 122610110881991)) (node (lf 17249018073) (lf 108856348950536) (lf 17249018073) (lf 17249018073)) (node (lf 1035927978913873974) (lf 972885277557686294) (lf 1035927978913873974) (lf 1035927978913873974)))) (node (node (node (lf 1630343) (lf 1117019160485757030) (lf 104464745103398) (lf 1630343)) (node (lf 1414162721943142426) (lf 1035953265466703930) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123710025179345) (lf 134701180551200) (lf 123710025179345) (lf 123710025179345)) (node (lf 3277089) (lf 936857579513495560) (lf 3277089) (lf 3277089))) (node (node (lf 47832447049751) (lf 1008923974476496982) (lf 999906881764573252) (lf 47832447049751)) (node (lf 127008023044291) (lf 1035945568885194824) (lf 127008023044291) (lf 127008023044291)) (node (lf 2040037) (lf 1103500667370799146) (lf 2040037) (lf 2040037)) (node (lf 3490133) (lf 738671705165316116) (lf 3490133) (lf 3490133))) (node (node (lf 10773348927598900822020) (lf 1116991671688134708) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 14966972615) (lf 9150621006130030886998) (lf 14966972615) (lf 14966972615)) (node (lf 974931) (lf 1103512764146368586) (lf 974931) (lf 974931)) (node (lf 128651921014795) (lf 8191291198819703324692) (lf 128651921014795) (lf 128651921014795))) (node (node (lf 3959873587) (lf 8855401025763917086774) (lf 3959873587) (lf 3959873587)) (node (lf 66526426882121) (lf 138003608223752) (lf 66526426882121) (lf 66526426882121)) (node (lf 1153058959936815292) (lf 108856349032456) (lf 1153058959936815292) (lf 1153058959936815292)) (node (lf 131950455947322) (lf 891813891624452122) (lf 131950455947322) (lf 131950455947322))))) (node (node (node (node (lf 155659) (lf 123154362794056) (lf 107764488110112) (lf 155659)) (node (lf 101716973625493) (lf 9150639002936354357302) (lf 101716973625493) (lf 101716973625493)) (node (lf 122610245066907) (lf 1103496267310956556) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293443) (lf 882796790993436680) (lf 3293443) (lf 3293443))) (node (node (lf 647215) (lf 100065759264822) (lf 7969903258232626429990) (lf 647215)) (node (lf 1153027620231151800) (lf 981890277923520576) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15504007363) (lf 1130496975964553252) (lf 15504007363) (lf 15504007363)) (node (lf 3326257) (lf 7305577262904345001996) (lf 3326257) (lf 3326257))) (node (node (lf 10403094669) (lf 1080992563630833770) (lf 999907981678854214) (lf 10403094669)) (node (lf 1663051) (lf 1080992560946430024) (lf 1663051) (lf 1663051)) (node (lf 1941739) (lf 134703329247300) (lf 1941739) (lf 1941739)) (node (lf 3457383) (lf 7305649324896429572116) (lf 3457383) (lf 3457383))) (node (node (lf 12416508069) (lf 8855464075059188760628) (lf 12416508069) (lf 12416508069)) (node (lf 6107603027) (lf 9150621011627589025888) (lf 6107603027) (lf 6107603027)) (node (lf 9224480056518695862450) (lf 972854491231649800) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 136349643374603) (lf 101166210138134) (lf 136349643374603) (lf 136349643374603)))) (node (node (node (lf 1335435) (lf 136348502523988) (lf 999907975236206624) (lf 1335435)) (node (lf 855785096552530086) (lf 125351037042746) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 6376087631) (lf 16442064918) (lf 6376087631) (lf 6376087631)) (node (lf 3195149) (lf 12751077384) (lf 3195149) (lf 3195149))) (node (node (lf 7600842271574581133446) (lf 131951596798010) (lf 12752191536) (lf 7600842271574581133446)) (node (lf 13624729795) (lf 8486484164185122619456) (lf 13624729795) (lf 13624729795)) (node (lf 1892455) (lf 1103512761596231716) (lf 1892455) (lf 1892455)) (node (lf 3408193) (lf 747674506507845644) (lf 3408193) (lf 3408193))) (node (node (lf 12819095707) (lf 1053941275965210676) (lf 8781623065464292442182) (lf 12819095707)) (node (lf 13624713357) (lf 1053965465221333076) (lf 13624713357) (lf 13624713357)) (node (lf 110620845065368920025317422) (lf 134704134602832) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3424627) (lf 101165002260500) (lf 3424627) (lf 3424627))) (node (node (lf 3288686629) (lf 8043645207327418089526) (lf 3288686629) (lf 3288686629)) (node (lf 12544182333624451366932) (lf 134700106678280) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16712130775) (lf 972858889278226440) (lf 16712130775) (lf 16712130775)) (node (lf 1053941277911760948) (lf 108863999754262) (lf 1053941277911760948) (lf 1053941277911760948)))) (node (node (node (lf 10000375941) (lf 1035951066443415563) (lf 1071961175925571620) (lf 10000375941)) (node (lf 106115288703129) (lf 1035945568885194810) (lf 106115288703129) (lf 106115288703129)) (node (lf 1004422578034032798) (lf 137999044313114) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3277079) (lf 108864402407432) (lf 3277079) (lf 3277079))) (node (node (lf 945853788618653843) (lf 128653061865544) (lf 999917870841004080) (lf 945853788618653843)) (node (lf 125357547602052) (lf 8855491103254022799424) (lf 125357547602052) (lf 125357547602052)) (node (lf 131407143526567) (lf 1130522264866586662) (lf 131407143526567) (lf 131407143526567)) (node (lf 3162443) (lf 936849886958714892) (lf 3162443) (lf 3162443))) (node (node (lf 11476967587) (lf 1026919677798449204) (lf 11476967587) (lf 11476967587)) (node (lf 6375989323) (lf 9150566962934502342742) (lf 6375989323) (lf 6375989323)) (node (lf 1657386792661942320) (lf 1103496271203270726) (lf 1657386792661942320) (lf 1657386792661942320)) (node (lf 3473791) (lf 7674728321559367811092) (lf 3473791) (lf 3473791))) (node (node (lf 16040452267) (lf 963870381587464246) (lf 16040452267) (lf 16040452267)) (node (lf 135804653068487) (lf 16443228168) (lf 135804653068487) (lf 135804653068487)) (node (lf 9445854497302812229816) (lf 122052099096584) (lf 9445854497302812229816) (lf 9445854497302812229816)) (node (lf 105557411708939) (lf 936857579513495574) (lf 105557411708939) (lf 105557411708939)))) (node (node (node (lf 145140366778374) (lf 1080992560946429963) (lf 882806693175001126) (lf 145140366778374)) (node (lf 1548469) (lf 1053968763756265530) (lf 1548469) (lf 1548469)) (node (lf 1153045214564909264) (lf 138000118136864) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3211559) (lf 972888576092618760) (lf 3211559) (lf 3211559))) (node (node (lf 10256777044239291965446) (lf 1117010365533585494) (lf 972886383511928902) (lf 10256777044239291965446)) (node (lf 1035945575865442438) (lf 1008926169741606984) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 61030076801099) (lf 16443179056) (lf 61030076801099) (lf 61030076801099)) (node (lf 3490135) (lf 891794094777614356) (lf 3490135) (lf 3490135))) (node (node (lf 12148056197) (lf 8634040095779488186420) (lf 12148056197) (lf 12148056197)) (node (lf 53331750412361) (lf 8855446081551400173658) (lf 53331750412361) (lf 53331750412361)) (node (lf 679987) (lf 1130534362313244752) (lf 679987) (lf 679987)) (node (lf 10201653306) (lf 104463939616790) (lf 10201653306) (lf 10201653306))) (node (node (lf 12282405043) (lf 8486484158687564480566) (lf 12282405043) (lf 12282405043)) (node (lf 66526963769417) (lf 1130484879725854732) (lf 66526963769417) (lf 66526963769417)) (node (lf 25636487262) (lf 122052099178504) (lf 25636487262) (lf 25636487262)) (node (lf 136347495383051) (lf 747687700647411744) (lf 136347495383051) (lf 136347495383051))))) (node (node (node (node (lf 548883) (lf 131950455947336) (lf 122058139484192) (lf 548883)) (node (lf 9002857885867424645268) (lf 963875879145439290) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1126021967331868826) (lf 1103472078591655956) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3449251) (lf 972868784883023880) (lf 3449251) (lf 3449251))) (node (node (lf 1302673) (lf 1053942378564239414) (lf 891806189405732906) (lf 1302673)) (node (lf 1597507) (lf 1053947873035190336) (lf 1597507) (lf 1597507)) (node (lf 8634112179769926238370) (lf 134702926430244) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3473717) (lf 8191020978444014092300) (lf 3473717) (lf 3473717))) (node (node (lf 10335977612) (lf 819754093865517108) (lf 999913479236993104) (lf 10335977612)) (node (lf 99740291233317385788735498) (lf 1026938369496236116) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1957999) (lf 134704134553680) (lf 1957999) (lf 1957999)) (node (lf 3457387) (lf 747678905225494548) (lf 3457387) (lf 3457387))) (node (node (lf 12349391012) (lf 9150620987438333214772) (lf 12349391012) (lf 12349391012)) (node (lf 14430134467) (lf 8634112179761805312100) (lf 14430134467) (lf 14430134467)) (node (lf 2023543) (lf 693635708220506120) (lf 2023543) (lf 2023543)) (node (lf 864790088797028363) (lf 972868784883023894) (lf 864790088797028363) (lf 864790088797028363)))) (node (node (node (lf 1597603) (lf 1035945571099918422) (lf 828753601907441700) (lf 1597603)) (node (lf 1107989974287311014) (lf 136347495497786) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 105784551419033653416149022) (lf 16845881366) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3162383) (lf 114354578391048) (lf 3162383) (lf 3162383))) (node (node (lf 1543675923) (lf 963875883574804544) (lf 108864402407472) (lf 1543675923)) (node (lf 15235375299) (lf 8412724209487914467392) (lf 15235375299) (lf 15235375299)) (node (lf 61029808136231) (lf 134702523793446) (lf 61029808136231) (lf 61029808136231)) (node (lf 3547567) (lf 936825693675978764) (lf 3547567) (lf 3547567))) (node (node (lf 158333969637406) (lf 864790090139303988) (lf 8781623070961850581072) (lf 158333969637406)) (node (lf 15906513037) (lf 1053967664244621396) (lf 15906513037) (lf 15906513037)) (node (lf 131407411994831) (lf 138003609010270) (lf 131407411994831) (lf 131407411994831)) (node (lf 3424633) (lf 936830091722620948) (lf 3424633) (lf 3424633))) (node (node (lf 164929965735972) (lf 8633941017687197483062) (lf 164929965735972) (lf 164929965735972)) (node (lf 48934106488855) (lf 137999044263944) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577650871) (lf 2147663880) (lf 16577650871) (lf 16577650871)) (node (lf 1080962874132037643) (lf 122058139484182) (lf 1080962874132037643) (lf 1080962874132037643)))) (node (node (node (lf 13221798021) (lf 1080989262411497483) (lf 7674737337554715590692) (lf 13221798021)) (node (lf 12953526425) (lf 1053962166686400570) (lf 12953526425) (lf 12953526425)) (node (lf 6510338081) (lf 137999044444186) (lf 6510338081) (lf 6510338081)) (node (lf 3195163) (lf 122058542137352) (lf 3195163) (lf 3195163))) (node (node (lf 1243022085866012676) (lf 119856968712276) (lf 111063426596938) (lf 1243022085866012676)) (node (lf 47834058006599) (lf 119852807913544) (lf 47834058006599) (lf 47834058006599)) (node (lf 16175128805) (lf 1130534359494672422) (lf 16175128805) (lf 16175128805)) (node (lf 3293515) (lf 972881982512627724) (lf 3293515) (lf 3293515))) (node (node (lf 12013887651) (lf 1116991671688036404) (lf 12013887651) (lf 12013887651)) (node (lf 7449862223) (lf 8855446079352376918102) (lf 7449862223) (lf 7449862223)) (node (lf 132507192107217) (lf 1130525565549002822) (lf 132507192107217) (lf 132507192107217)) (node (lf 105562176487435) (lf 7453376399873705295892) (lf 105562176487435) (lf 105562176487435))) (node (node (lf 1071961176664260774) (lf 1035927976699134006) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1108007568621101254) (lf 138001997414408) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 2056429) (lf 882790193923571720) (lf 2056429) (lf 2056429)) (node (lf 117653516009483) (lf 972888576092618774) (lf 117653516009483) (lf 117653516009483)))) (node (node (node (lf 614411) (lf 864790094702706740) (lf 972878685722574886) (lf 614411)) (node (lf 105565935550638) (lf 1117021358502264890) (lf 105565935550638) (lf 105565935550638)) (node (lf 140752589619408) (lf 16845881376) (lf 140752589619408) (lf 140752589619408)) (node (lf 3326247) (lf 999917870841004040) (lf 3326247) (lf 3326247))) (node (node (lf 14496768148) (lf 1080983767537811546) (lf 972888582535184458) (lf 14496768148)) (node (lf 40136939708425) (lf 1117012562409111624) (lf 40136939708425) (lf 40136939708425)) (node (lf 1630363545428901930) (lf 134703328297008) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3318163) (lf 999880487445118996) (lf 3318163) (lf 3318163))) (node (node (lf 1026919682161262724) (lf 8412697181293080428596) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1513271052884099144) (lf 8634112174264247173210) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 2007251) (lf 76967290437640) (lf 2007251) (lf 2007251)) (node (lf 10201653332) (lf 3221487638) (lf 10201653332) (lf 10201653332))) (node (node (lf 12282388627) (lf 8486511180285328752694) (lf 12282388627) (lf 12282388627)) (node (lf 136904298930329) (lf 1103472078054785036) (lf 136904298930329) (lf 136904298930329)) (node (lf 17248952545) (lf 90163174998024) (lf 17248952545) (lf 17248952545)) (node (lf 963875882433953856) (lf 91262686642208) (lf 963875882433953856) (lf 963875882433953856))))) (node (node (node (node (lf 1138821) (lf 119855827861588) (lf 909834881834975264) (lf 1138821)) (node (lf 1396146124410372118) (lf 1035933474257109050) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 745557) (lf 137999044263958) (lf 745557) (lf 745557)) (node (lf 3383707) (lf 104465013489672) (lf 3383707) (lf 3383707))) (node (node (lf 1433739) (lf 10201137210) (lf 936849888971980842) (lf 1433739)) (node (lf 6644342851) (lf 8265105220901695832128) (lf 6644342851) (lf 6644342851)) (node (lf 1603336999258325028) (lf 1103490771363348516) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3522871) (lf 747674506507763724) (lf 3522871) (lf 3522871))) (node (node (lf 12617678988) (lf 8633895980591412068404) (lf 7674737355146901635140) (lf 12617678988)) (node (lf 15772246211) (lf 1117010363385823316) (lf 15772246211) (lf 15772246211)) (node (lf 62129856897103) (lf 138003608961118) (lf 62129856897103) (lf 62129856897103)) (node (lf 3309935) (lf 7674593213570546450452) (lf 3309935) (lf 3309935))) (node (node (lf 58827831894059) (lf 100061195747382) (lf 58827831894059) (lf 58827831894059)) (node (lf 5973385299) (lf 9150639028225121796196) (lf 5973385299) (lf 5973385299)) (node (lf 8121147447) (lf 765693303332175880) (lf 8121147447) (lf 8121147447)) (node (lf 963869285364187188) (lf 936842186350477334) (lf 963869285364187188) (lf 963869285364187188)))) (node (node (node (lf 2483101701) (lf 1035947770123173978) (lf 891802890870849572) (lf 2483101701)) (node (lf 136901614297269) (lf 125351037141050) (lf 136901614297269) (lf 136901614297269)) (node (lf 123710025162911) (lf 138001997414422) (lf 123710025162911) (lf 123710025162911)) (node (lf 3293455) (lf 107764488110088) (lf 3293455) (lf 3293455))) (node (node (lf 1812127763) (lf 1080969473886650432) (lf 972885277557686320) (lf 1812127763)) (node (lf 55530236715075) (lf 9150593972437638709312) (lf 55530236715075) (lf 55530236715075)) (node (lf 13208400238163494748198) (lf 1103489671985922086) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3227975) (lf 7305658327697637818380) (lf 3227975) (lf 3227975))) (node (node (lf 1335331) (lf 8412580087702768582708) (lf 1335331) (lf 1335331)) (node (lf 129755929673868) (lf 1080990361923141716) (lf 129755929673868) (lf 129755929673868)) (node (lf 8855513644349823500462) (lf 1130517868833275972) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3539321) (lf 891813891221798932) (lf 3539321) (lf 3539321))) (node (node (lf 3288719403) (lf 963870381587365942) (lf 3288719403) (lf 3288719403)) (node (lf 103367511432038939215151174) (lf 134701314785288) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 25233924214) (lf 3221405704) (lf 25233924214) (lf 25233924214)) (node (lf 100064618414134) (lf 122058542137366) (lf 100064618414134) (lf 100064618414134)))) (node (node (node (lf 188423) (lf 1053968765702455398) (lf 8191291207615796346916) (lf 188423)) (node (lf 9150449853405433594008) (lf 1035951066443415610) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 6510288929) (lf 1130512368456482842) (lf 6510288929) (lf 6510288929)) (node (lf 3326235) (lf 936856480001851400) (lf 3326235) (lf 3326235))) (node (node (lf 10268876933) (lf 128653061865556) (lf 130854635896942) (lf 10268876933)) (node (lf 98531217785703672605851654) (lf 131948912214088) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1974503) (lf 1130512369530224682) (lf 1974503) (lf 1974503)) (node (lf 3244369) (lf 8191237151226128269324) (lf 3244369) (lf 3244369))) (node (node (lf 3557072931) (lf 1026919677798547508) (lf 3557072931) (lf 3557072931)) (node (lf 16040730831) (lf 8855464093750886432854) (lf 16040730831) (lf 16040730831)) (node (lf 16175177937) (lf 1130517869235929162) (lf 16175177937) (lf 16175177937)) (node (lf 119855827861515) (lf 8781541973183208931348) (lf 119855827861515) (lf 119855827861515))) (node (node (lf 1369155863667154990) (lf 8265105215404137693238) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 48934106603593) (lf 138002668584968) (lf 48934106603593) (lf 48934106603593)) (node (lf 2105533) (lf 3221487624) (lf 2105533) (lf 2105533)) (node (lf 126450682773515) (lf 882790193923620890) (lf 126450682773515) (lf 126450682773515)))) (node (node (node (lf 1663115) (lf 981883685014552628) (lf 7674728331454972461094) (lf 1663115)) (node (lf 105015575691422) (lf 981890277923422272) (lf 105015575691422) (lf 105015575691422)) (node (lf 6778806339) (lf 138002265882656) (lf 6778806339) (lf 6778806339)) (node (lf 3391789) (lf 666609712812425228) (lf 3391789) (lf 3391789))) (node (node (lf 118759605084308) (lf 1117015863091724384) (lf 999917876880851032) (lf 118759605084308)) (node (lf 48933703852101) (lf 1117015860944044104) (lf 48933703852101) (lf 48933703852101)) (node (lf 131407411765419) (lf 134704133701680) (lf 131407411765419) (lf 131407411765419)) (node (lf 3514795) (lf 765693303332274196) (lf 3514795) (lf 3514795))) (node (node (lf 10846928735012479320070) (lf 9150566944242804670516) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 16174948559) (lf 9150639022727563657306) (lf 16174948559) (lf 16174948559)) (node (lf 2023635) (lf 765688905285599240) (lf 2023635) (lf 2023635)) (node (lf 125354527219812) (lf 108856349032470) (lf 125354527219812) (lf 125354527219812))) (node (node (lf 169328347856932) (lf 8486529194683838267446) (lf 169328347856932) (lf 169328347856932)) (node (lf 136354006220952) (lf 134699570036748) (lf 136354006220952) (lf 136354006220952)) (node (lf 3162371) (lf 891802890870751240) (lf 3162371) (lf 3162371)) (node (lf 1026926274868150283) (lf 936839987327189024) (lf 1026926274868150283) (lf 1026926274868150283)))))) (node (node (node (node (node (lf 286725) (lf 1116998268757737483) (lf 114354578391072) (lf 286725)) (node (lf 99517816152213) (lf 8855473083357955145782) (lf 99517816152213) (lf 99517816152213)) (node (lf 6107521051) (lf 1103490769752735756) (lf 6107521051) (lf 6107521051)) (node (lf 3252619) (lf 91262686642184) (lf 3252619) (lf 3252619))) (node (node (lf 253963) (lf 1080962876816883764) (lf 7969885243834116915238) (lf 253963)) (node (lf 106115691421881) (lf 1080969471201968192) (lf 106115691421881) (lf 106115691421881)) (node (lf 15369789635) (lf 138004682096672) (lf 15369789635) (lf 15369789635)) (node (lf 3244337) (lf 828743704692031500) (lf 3244337) (lf 3244337))) (node (node (lf 14698143899) (lf 1053968766843306086) (lf 1071964476205285444) (lf 14698143899)) (node (lf 12101460469257547055112) (lf 1053968763756265544) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 9224444022773874507946) (lf 134706147213360) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 3539301) (lf 6125057704176870785044) (lf 3539301) (lf 3539301))) (node (node (lf 12282355879) (lf 9150593965840568942644) (lf 12282355879) (lf 12282355879)) (node (lf 1080987069898670224) (lf 9150612004428334268512) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1859795) (lf 891789696731021320) (lf 1859795) (lf 1859795)) (node (lf 131951596986480) (lf 936838887815544854) (lf 131951596986480) (lf 131951596986480)))) (node (node (node (lf 1335431) (lf 128651921014868) (lf 909835981346619424) (lf 1335431)) (node (lf 105015777091763) (lf 117653516124218) (lf 105015777091763) (lf 105015777091763)) (node (lf 6510338135) (lf 134701314785302) (lf 6510338135) (lf 6510338135)) (node (lf 3293449) (lf 999892582073188360) (lf 3293449) (lf 3293449))) (node (node (lf 1433759) (lf 125354526933050) (lf 1071961176328224810) (lf 1433759)) (node (lf 13624713411) (lf 9150548936441364922432) (lf 13624713411) (lf 13624713411)) (node (lf 15906676933) (lf 1103500666968145956) (lf 15906676933) (lf 15906676933)) (node (lf 3522875) (lf 972854491231731724) (lf 3522875) (lf 3522875))) (node (node (lf 2080595991) (lf 981883680853540916) (lf 8781623064364780814404) (lf 2080595991)) (node (lf 14027415749) (lf 1117012562409111636) (lf 14027415749) (lf 14027415749)) (node (lf 7449960527) (lf 134703463514182) (lf 7449960527) (lf 7449960527)) (node (lf 3482023) (lf 7231889370199221420052) (lf 3482023) (lf 3482023))) (node (node (lf 128654538793098) (lf 864791188845625398) (lf 128654538793098) (lf 128654538793098)) (node (lf 5973385237) (lf 9150666053121420951658) (lf 5973385237) (lf 5973385237)) (node (lf 7986798647) (lf 891794094777597960) (lf 7986798647) (lf 7986798647)) (node (lf 1026919677798285323) (lf 118753161773078) (lf 1026919677798285323) (lf 1026919677798285323)))) (node (node (node (lf 2483200005) (lf 1117012563415990362) (lf 891817190830424100) (lf 2483200005)) (node (lf 16711622839) (lf 981902372551442490) (lf 16711622839) (lf 16711622839)) (node (lf 1008928926708973726) (lf 134705073340438) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3162391) (lf 122058139484168) (lf 3162391) (lf 3162391))) (node (node (lf 14161191059) (lf 123155503644744) (lf 999907975236206640) (lf 14161191059)) (node (lf 11953940559313576148996) (lf 8634112159970596012096) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040911015) (lf 1103496269055787046) (lf 16040911015) (lf 16040911015)) (node (lf 3424585) (lf 104465953816588) (lf 3424585) (lf 3424585))) (node (node (lf 2886000675) (lf 963869282075738164) (lf 2886000675) (lf 2886000675)) (node (lf 6376005711) (lf 8265123247394833252438) (lf 6376005711) (lf 6376005711)) (node (lf 62129856716849) (lf 1130534361507938372) (lf 62129856716849) (lf 62129856716849)) (node (lf 3383707) (lf 936853186030469140) (lf 3383707) (lf 3383707))) (node (node (lf 7449468967) (lf 1053942375476953142) (lf 7449468967) (lf 7449468967)) (node (lf 135804653084887) (lf 16844718088) (lf 135804653084887) (lf 135804653084887)) (node (lf 17249018041) (lf 111055640641544) (lf 17249018041) (lf 17249018041)) (node (lf 1080963973643681799) (lf 999906875724562454) (lf 1080963973643681799) (lf 1080963973643681799)))) (node (node (node (lf 145136138895364) (lf 1117019159478976523) (lf 891803990382477350) (lf 145136138895364)) (node (lf 1414162721943142426) (lf 1053967664244621370) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 141302345490649) (lf 137999715434528) (lf 141302345490649) (lf 141302345490649)) (node (lf 3326241) (lf 972886377069330440) (lf 3326241) (lf 3326241))) (node (node (lf 10256632915856606773254) (lf 1026938372986011734) (lf 1071964475802632260) (lf 10256632915856606773254)) (node (lf 963883583311200390) (lf 1053959967663112264) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 2040049) (lf 1103503965905731626) (lf 2040049) (lf 2040049)) (node (lf 3359063) (lf 765693303332192276) (lf 3359063) (lf 3359063))) (node (node (lf 12148056227) (lf 8265105214304626065460) (lf 12148056227) (lf 12148056227)) (node (lf 16040714439) (lf 8412724223781565628506) (lf 16040714439) (lf 16040714439)) (node (lf 974899) (lf 1130534361910591562) (lf 974899) (lf 974899)) (node (lf 131950455947275) (lf 8781587009179482718228) (lf 131950455947275) (lf 131950455947275))) (node (node (lf 3691405347) (lf 9150548930943806783542) (lf 3691405347) (lf 3691405347)) (node (lf 53332287332425) (lf 134706147213320) (lf 53332287332425) (lf 53332287332425)) (node (lf 210014640652382) (lf 111055640723464) (lf 210014640652382) (lf 210014640652382)) (node (lf 131948912001035) (lf 936849887898239002) (lf 131948912001035) (lf 131948912001035))))) (node (node (node (node (lf 286731) (lf 125353386082376) (lf 108863999754272) (lf 286731)) (node (lf 9002857885867424759972) (lf 9150666024534118629430) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122610245001371) (lf 1103500665357533196) (lf 122610245001371) (lf 122610245001371)) (node (lf 3318163) (lf 891803990382395400) (lf 3318163) (lf 3318163))) (node (node (lf 9961593105864873558022) (lf 100065759363126) (lf 7969930279830390702118) (lf 9961593105864873558022)) (node (lf 140750441922748) (lf 1008911876090396736) (lf 140750441922748) (lf 140750441922748)) (node (lf 15504007331) (lf 134701180649508) (lf 15504007331) (lf 15504007331)) (node (lf 3375413) (lf 7453151215494289850380) (lf 3375413) (lf 3375413))) (node (node (lf 12684845205) (lf 1117021360649863274) (lf 1071965575716913222) (lf 12684845205)) (node (lf 12175256455500754599946) (lf 1117021358502264904) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16175177957) (lf 134703463465030) (lf 16175177957) (lf 16175177957)) (node (lf 3359083) (lf 7674584206371291693076) (lf 3359083) (lf 3359083))) (node (node (lf 1368229) (lf 9150611980239078457396) (lf 1368229) (lf 1368229)) (node (lf 5704933395) (lf 8855491120846208843872) (lf 5704933395) (lf 5704933395)) (node (lf 2040053) (lf 999876089398525960) (lf 2040053) (lf 2040053)) (node (lf 136349643530360) (lf 882796790993436694) (lf 136349643530360) (lf 136349643530360)))) (node (node (node (lf 1597579) (lf 981902375571374166) (lf 936859778536783904) (lf 1597579)) (node (lf 9076653869361651925158) (lf 126450682888250) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6376087583) (lf 16844718102) (lf 6376087583) (lf 6376087583)) (node (lf 3244301) (lf 107756703318024) (lf 3244301) (lf 3244301))) (node (node (lf 14026940557) (lf 136349643374650) (lf 107764488110128) (lf 14026940557)) (node (lf 14161600707) (lf 8634058116775067467840) (lf 14161600707) (lf 14161600707)) (node (lf 61029808365639) (lf 1130496976098770982) (lf 61029808365639) (lf 61029808365639)) (node (lf 3440961) (lf 882782497342226444) (lf 3440961) (lf 3440961))) (node (node (lf 14966579355) (lf 1080962874132086836) (lf 8191291228506517274698) (lf 14966579355)) (node (lf 15906463885) (lf 1080987063388209236) (lf 15906463885) (lf 15906463885)) (node (lf 132507192090855) (lf 138002669486160) (lf 132507192090855) (lf 132507192090855)) (node (lf 3252619) (lf 882786895388868628) (lf 3252619) (lf 3252619))) (node (node (lf 3288686605) (lf 8265006136212335362102) (lf 3288686605) (lf 3288686605)) (node (lf 1761367) (lf 137998641561608) (lf 1761367) (lf 1761367)) (node (lf 16712130743) (lf 999880487445102600) (lf 16712130743) (lf 16712130743)) (node (lf 1053941275965161483) (lf 111063023042582) (lf 1053941275965161483) (lf 1053941275965161483)))) (node (node (node (lf 13221601413) (lf 1080987064931844192) (lf 7305793448880598712356) (lf 13221601413)) (node (lf 136902151184565) (lf 1080981565829988410) (lf 136902151184565) (lf 136902151184565)) (node (lf 1843297) (lf 1130493676758532122) (lf 1843297) (lf 1843297)) (node (lf 3293463) (lf 111063425695752) (lf 3293463) (lf 3293463))) (node (node (lf 1220629) (lf 131951596798024) (lf 1071975465952673840) (lf 1220629)) (node (lf 1630279) (lf 9150639008433912496192) (lf 1630279) (lf 1630279)) (node (lf 135805726941351) (lf 1103503965637296166) (lf 135805726941351) (lf 135805726941351)) (node (lf 3195211) (lf 972878683977744396) (lf 3195211) (lf 3195211))) (node (node (lf 12013838499) (lf 1035926877187407924) (lf 12013838499) (lf 12013838499)) (node (lf 7449731147) (lf 8412724221582542372950) (lf 7449731147) (lf 7449731147)) (node (lf 1657386792661942320) (lf 1130517868967493702) (lf 1657386792661942320) (lf 1657386792661942320)) (node (lf 3506559) (lf 7969876226739257507860) (lf 3506559) (lf 3506559))) (node (node (lf 12819226791) (lf 981884780365381686) (lf 12819226791) (lf 12819226791)) (node (lf 999917878962176198) (lf 16845881352) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 2056427) (lf 130849265860616) (lf 2056427) (lf 2056427)) (node (lf 9060286522) (lf 972886377069330454) (lf 9060286522) (lf 9060286522)))) (node (node (node (lf 106507) (lf 1117021359509012586) (lf 891813892429758502) (lf 106507)) (node (lf 106115691372719) (lf 1080990361923141690) (lf 106115691372719) (lf 106115691372719)) (node (lf 123709958062288) (lf 16442064928) (lf 123709958062288) (lf 123709958062288)) (node (lf 3227943) (lf 999910174259494920) (lf 3227943) (lf 3227943))) (node (node (lf 84023517546408279781031942) (lf 1026940572009267290) (lf 999907981276201030) (lf 84023517546408279781031942)) (node (lf 8486466157489704943750) (lf 1035947767908483144) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 61030076604459) (lf 16845832240) (lf 61030076604459) (lf 61030076604459)) (node (lf 3162463) (lf 909808493555531796) (lf 3162463) (lf 3162463))) (node (node (lf 15369412773) (lf 8855401024664405458996) (lf 15369412773) (lf 15369412773)) (node (lf 62127843434569) (lf 9150593986731289870426) (lf 62127843434569) (lf 62127843434569)) (node (lf 1666396739890462770) (lf 1103512765085892696) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 10201022475) (lf 936833390257324054) (lf 10201022475) (lf 10201022475))) (node (node (lf 12148170915) (lf 8855419040162426601526) (lf 12148170915) (lf 12148170915)) (node (lf 136904298930391) (lf 134699569823756) (lf 136904298930391) (lf 136904298930391)) (node (lf 17249018097) (lf 130849265942536) (lf 17249018097) (lf 17249018097)) (node (lf 105557948629003) (lf 882795691481792544) (lf 105557948629003) (lf 105557948629003))))) (node (node (node (node (lf 548899) (lf 136348502523976) (lf 108864402407456) (lf 548899)) (node (lf 1499191) (lf 981890277923356730) (lf 1499191) (lf 1499191)) (node (lf 1126021967331803290) (lf 134700106907668) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3482023) (lf 999890383049900040) (lf 3482023) (lf 3482023))) (node (node (lf 1433745) (lf 1080963976328511542) (lf 999892582073237546) (lf 1433745)) (node (lf 4765294659) (lf 1080969471202066496) (lf 4765294659) (lf 4765294659)) (node (lf 1876069) (lf 138001461313572) (lf 1876069) (lf 1876069)) (node (lf 3522869) (lf 8781316788803793485836) (lf 3522869) (lf 3522869))) (node (node (lf 12617728148) (lf 8043600170231632674868) (lf 1071971073275052112) (lf 12617728148)) (node (lf 14698537163) (lf 1035945568885194836) (lf 14698537163) (lf 14698537163)) (node (lf 62129856929895) (lf 138002669437008) (lf 62129856929895) (lf 62129856929895)) (node (lf 3539307) (lf 828753600833699860) (lf 3539307) (lf 3539307))) (node (node (lf 1400875) (lf 8855491096656953032756) (lf 1400875) (lf 1400875)) (node (lf 14430134419) (lf 8855473108646722584676) (lf 14430134419) (lf 14430134419)) (node (lf 991351) (lf 81366008102920) (lf 991351) (lf 991351)) (node (lf 98965106786356) (lf 999890383049900054) (lf 98965106786356) (lf 98965106786356)))) (node (node (node (lf 7158066364012550996100) (lf 1080981567373705302) (lf 7305658340891777351716) (lf 7158066364012550996100)) (node (lf 1107989974220161190) (lf 117653516222522) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 123710025195735) (lf 134703328296982) (lf 123710025195735) (lf 123710025195735)) (node (lf 3211535) (lf 118753161773064) (lf 3211535) (lf 3211535))) (node (node (lf 1812111379) (lf 1026926278358106176) (lf 118760007204912) (lf 1812111379)) (node (lf 8338874188302428700867) (lf 8486511185782886891584) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 65427854647335) (lf 138001058676774) (lf 65427854647335) (lf 65427854647335)) (node (lf 3195205) (lf 6125057699778824273932) (lf 3195205) (lf 3195205))) (node (node (lf 158336117121054) (lf 7896071253637961613364) (lf 158336117121054) (lf 158336117121054)) (node (lf 15906414733) (lf 1080989262411497556) (lf 15906414733) (lf 15906414733)) (node (lf 131407411994799) (lf 138004682752110) (lf 131407411994799) (lf 131407411994799)) (node (lf 3449251) (lf 1071938082557001748) (lf 3449251) (lf 3449251))) (node (node (lf 164929965735948) (lf 8855301946572114755638) (lf 164929965735948) (lf 164929965735948)) (node (lf 47834326425623) (lf 16441933832) (lf 47834326425623) (lf 47834326425623)) (node (lf 1117028512710705334) (lf 90162369576968) (lf 1117028512710705334) (lf 1117028512710705334)) (node (lf 1080962875944468532) (lf 108864402407446) (lf 1080962875944468532) (lf 1080962875944468532)))) (node (node (node (lf 882795696851353733) (lf 1117018059967332359) (lf 7969885242734605287460) (lf 882795696851353733)) (node (lf 16711688377) (lf 1080983764853276730) (lf 16711688377) (lf 16711688377)) (node (lf 53332690018385) (lf 138001058578458) (lf 53332690018385) (lf 53332690018385)) (node (lf 3244315) (lf 130854635290632) (lf 3244315) (lf 3244315))) (node (node (lf 1243039678052057092) (lf 123155503644756) (lf 114361961480272) (lf 1243039678052057092)) (node (lf 56630151028807) (lf 123151745450056) (lf 56630151028807) (lf 56630151028807)) (node (lf 16711999717) (lf 138000118186026) (lf 16711999717) (lf 16711999717)) (node (lf 3342667) (lf 1071961174314958860) (lf 3342667) (lf 3342667))) (node (node (lf 15235113123) (lf 963869282075836468) (lf 15235113123) (lf 15235113123)) (node (lf 14027448523) (lf 9150593984532266614870) (lf 14027448523) (lf 14027448523)) (node (lf 17248952559) (lf 1103512763877933126) (lf 17248952559) (lf 17248952559)) (node (lf 9060286475) (lf 7674737328758622568468) (lf 9060286475) (lf 9060286475))) (node (node (lf 4362477615) (lf 1053942375477051446) (lf 4362477615) (lf 4362477615)) (node (lf 1108007568553951430) (lf 134703730999304) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2056381) (lf 909811792090447880) (lf 2056381) (lf 2056381)) (node (lf 119852807700491) (lf 972891874627551254) (lf 119852807700491) (lf 119852807700491)))) (node (node (node (lf 1155211) (lf 98966247637044) (lf 999900283486847014) (lf 1155211)) (node (lf 105565935550622) (lf 1117024657037197370) (lf 105565935550622) (lf 105565935550622)) (node (lf 1859683) (lf 134703328296992) (lf 1859683) (lf 1859683)) (node (lf 3195179) (lf 1071975465952673800) (lf 3195179) (lf 3195179))) (node (node (lf 118759605084308) (lf 1117012564556841050) (lf 972891881070067792) (lf 118759605084308)) (node (lf 48933703852103) (lf 1026943867054456904) (lf 48933703852103) (lf 48933703852103)) (node (lf 1630361895557480490) (lf 134703462531120) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3342687) (lf 1071938082556788756) (lf 3342687) (lf 3342687))) (node (node (lf 1368103) (lf 8486484157588052852788) (lf 1368103) (lf 1368103)) (node (lf 1513271053890756686) (lf 8855473103149164445786) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 2007219) (lf 76967961526280) (lf 2007219) (lf 2007219)) (node (lf 117657945825366) (lf 12348293142) (lf 117657945825366) (lf 117657945825366))) (node (node (lf 819754100241744018) (lf 8634085132875273601078) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 136354476007638) (lf 1130493675819008012) (lf 136354476007638) (lf 136354476007638)) (node (lf 17248952513) (lf 101166075904008) (lf 17248952513) (lf 17248952513)) (node (lf 963875879145439243) (lf 101166210138144) (lf 963875879145439243) (lf 963875879145439243))))) (node (node (node (node (lf 1204357) (lf 123154362794068) (lf 936856480001851424) (lf 1204357)) (node (lf 1396180759362289702) (lf 1053947873035026490) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 794709) (lf 16441933846) (lf 794709) (lf 794709)) (node (lf 3178761) (lf 882798990016725000) (lf 3178761) (lf 3178761))) (node (node (lf 1695883) (lf 10201235514) (lf 972878685991010346) (lf 1695883)) (node (lf 5033746499) (lf 8412679173491640680512) (lf 5033746499) (lf 5033746499)) (node (lf 1603336999258325028) (lf 1130512369127571492) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3359035) (lf 104463000059916) (lf 3359035) (lf 3359035))) (node (node (lf 1302559) (lf 9150404814656219037748) (lf 7969885260326791331908) (lf 1302559)) (node (lf 15772377291) (lf 1026940568519524436) (lf 15772377291) (lf 15772377291)) (node (lf 62129856897071) (lf 134706147819630) (lf 62129856897071) (lf 62129856897071)) (node (lf 3375473) (lf 8191102047635353419796) (lf 3375473) (lf 3375473))) (node (node (lf 90068884532267569981440010) (lf 1008906378532044854) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5704933445) (lf 9150666049822886068324) (lf 5704933445) (lf 5704933445)) (node (lf 974951) (lf 81367081844744) (lf 974951) (lf 974951)) (node (lf 963869282075574283) (lf 972870983906312214) (lf 963869282075574283) (lf 963869282075574283)))) (node (node (node (lf 4630585349) (lf 1035947767908483083) (lf 972867685371478052) (lf 4630585349)) (node (lf 12953526455) (lf 126450682986554) (lf 12953526455) (lf 12953526455)) (node (lf 122610245099727) (lf 138002265882646) (lf 122610245099727) (lf 122610245099727)) (node (lf 3326223) (lf 108863999754248) (lf 3326223) (lf 3326223))) (node (node (lf 3422740499) (lf 1116998270905679936) (lf 999906875724562480) (lf 3422740499)) (node (lf 55531042021443) (lf 8486529200181396406336) (lf 55531042021443) (lf 55531042021443)) (node (lf 16040911075) (lf 1130511269750145062) (lf 16040911075) (lf 16040911075)) (node (lf 3260743) (lf 7453232280287582666764) (lf 3260743) (lf 3260743))) (node (node (lf 2617548835) (lf 8486367063997741006900) (lf 2617548835) (lf 2617548835)) (node (lf 129756332327052) (lf 1117019159478976596) (lf 129756332327052) (lf 129756332327052)) (node (lf 1080995317913600174) (lf 1103500669115629636) (lf 1080995317913600174) (lf 1080995317913600174)) (node (lf 3187075) (lf 909828289731313684) (lf 3187075) (lf 3187075))) (node (node (lf 3288719399) (lf 981884780365283382) (lf 3288719399) (lf 3288719399)) (node (lf 103367511405016791359471638) (lf 137999849668616) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 206716307161176) (lf 12348211208) (lf 206716307161176) (lf 206716307161176)) (node (lf 100061195714571) (lf 130854635290646) (lf 100061195714571) (lf 100061195714571)))) (node (node (node (lf 319495) (lf 1053968763756265483) (lf 8191327236412815376420) (lf 319495)) (node (lf 172627285393450) (lf 1053965465221333050) (lf 172627285393450) (lf 172627285393450)) (node (lf 6510223393) (lf 1130514567479771162) (lf 6510223393) (lf 6510223393)) (node (lf 3178785) (lf 972885277557686280) (lf 3178785) (lf 3178785))) (node (node (lf 12147957909) (lf 131951596798036) (lf 891820490707484740) (lf 12147957909)) (node (lf 98531217821732469624815622) (lf 136347495596104) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2040039) (lf 1130514568553513002) (lf 2040039) (lf 2040039)) (node (lf 3260753) (lf 7969885229540465754124) (lf 3260753) (lf 3260753))) (node (node (lf 6778298403) (lf 1035926877187506228) (lf 6778298403) (lf 6778298403)) (node (lf 13893198023) (lf 9150611998930776129622) (lf 13893198023) (lf 13893198023)) (node (lf 17248952529) (lf 1103500669518282826) (lf 17248952529) (lf 17248952529)) (node (lf 123154362793995) (lf 7674755343157132083220) (lf 123154362793995) (lf 123154362793995))) (node (node (lf 1466419) (lf 8412679167994082541622) (lf 1466419) (lf 1466419)) (node (lf 66526426882133) (lf 134704670638088) (lf 66526426882133) (lf 66526426882133)) (node (lf 2007277) (lf 12348293128) (lf 2007277) (lf 2007277)) (node (lf 128649974464519) (lf 7305649328194964455450) (lf 128649974464519) (lf 128649974464519)))) (node (node (node (lf 1155085) (lf 1008905282778824756) (lf 7969876236634862157862) (lf 1155085)) (node (lf 1581121) (lf 1008911876090298432) (lf 1581121) (lf 1581121)) (node (lf 6778806307) (lf 134704133701664) (lf 6778806307) (lf 6778806307)) (node (lf 3440941) (lf 6051198665889813790732) (lf 3440941) (lf 3440941))) (node (node (lf 1269787) (lf 1035953268822163556) (lf 1071975470918910040) (lf 1269787)) (node (lf 44535120437257) (lf 1035953265466703944) (lf 44535120437257) (lf 44535120437257)) (node (lf 9224444023324234498250) (lf 138002668585008) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3375461) (lf 891794094777696276) (lf 3375461) (lf 3375461))) (node (node (lf 10847144907794593103878) (lf 8412724202890844700724) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 16175079633) (lf 9150666044325327929434) (lf 16175079633) (lf 16175079633)) (node (lf 2023603) (lf 76969035268104) (lf 2023603) (lf 2023603)) (node (lf 125354526933003) (lf 114354578259990) (lf 125354526933003) (lf 125354526933003))) (node (node (lf 169328347856916) (lf 8634103147273783115830) (lf 169328347856916) (lf 169328347856916)) (node (lf 1117015867454570648) (lf 137998104920076) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3187075) (lf 936838887815544840) (lf 3187075) (lf 3187075)) (node (lf 1035933476472012864) (lf 972868784883023904) (lf 1035933476472012864) (lf 1035933476472012864)))))) (node (node (node (node (node (lf 548869) (lf 9060384840) (lf 118753161773088) (lf 548869)) (node (lf 103916265447589) (lf 9150620988537844842550) (lf 103916265447589) (lf 103916265447589)) (node (lf 52232909905995) (lf 1130512367516958732) (lf 52232909905995) (lf 52232909905995)) (node (lf 3260675) (lf 101166210138120) (lf 3260675) (lf 3260675))) (node (node (lf 385055) (lf 1116991673835913268) (lf 8191246172719034187814) (lf 385055)) (node (lf 141300197744825) (lf 1116998268757803072) (lf 141300197744825) (lf 141300197744825)) (node (lf 15369789603) (lf 1103473179177041956) (lf 15369789603) (lf 15369789603)) (node (lf 3260721) (lf 855765302456254476) (lf 3260721) (lf 3260721))) (node (node (lf 14698111123) (lf 1080990364607578214) (lf 936857586895552582) (lf 14698111123)) (node (lf 12101460473106039095304) (lf 1080990361923141704) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 16175177963) (lf 138004682096688) (lf 16175177963) (lf 16175177963)) (node (lf 3359079) (lf 738671705970737172) (lf 3359079) (lf 3359079))) (node (node (lf 15503646887) (lf 8486529193584326639668) (lf 15503646887) (lf 15503646887)) (node (lf 1728595) (lf 8634112177562782056544) (lf 1728595) (lf 1728595)) (node (lf 1859763) (lf 909804095508938760) (lf 1859763) (lf 1859763)) (node (lf 131951596797963) (lf 972867685371379734) (lf 131951596797963) (lf 131951596797963)))) (node (node (node (lf 1597575) (lf 131950455947348) (lf 936857579513495584) (lf 1597575)) (node (lf 105015777091751) (lf 119852807815226) (lf 105015777091751) (lf 105015777091751)) (node (lf 6376087639) (lf 137999849668630) (lf 6376087639) (lf 6376087639)) (node (lf 3326217) (lf 1071950177184858120) (lf 3326217) (lf 3326217))) (node (node (lf 1695903) (lf 126454038577210) (lf 7969876238833885413418) (lf 1695903)) (node (lf 14161584323) (lf 8265123235300205346880) (lf 14161584323) (lf 14161584323)) (node (lf 15369543845) (lf 1103503965503078436) (lf 15369543845) (lf 15369543845)) (node (lf 3350935) (lf 1071933684510277644) (lf 3350935) (lf 3350935))) (node (node (lf 6375596059) (lf 1008905279020417076) (lf 7969930297422576746566) (lf 6375596059)) (node (lf 15906513099) (lf 1026943867054456916) (lf 15906513099) (lf 15906513099)) (node (lf 7449960495) (lf 138001998397510) (lf 7449960495) (lf 7449960495)) (node (lf 3359091) (lf 7305676346494193844244) (lf 3359091) (lf 3359091))) (node (node (lf 128654337392778) (lf 864791189650931766) (lf 128654337392778) (lf 128654337392778)) (node (lf 48933972254741) (lf 134699569741832) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986667575) (lf 909808493555515400) (lf 7986667575) (lf 7986667575)) (node (lf 1035926877187244043) (lf 12752191510) (lf 1035926877187244043) (lf 1035926877187244043)))) (node (node (node (lf 4630683653) (lf 1026943869403299936) (lf 936853187104210980) (lf 4630683653)) (node (lf 136901614297241) (lf 1008923970718318650) (lf 136901614297241) (lf 136901614297241)) (node (lf 1008928926708908190) (lf 138003608223766) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3211543) (lf 130854232637448) (lf 3211543) (lf 3211543))) (node (node (lf 12013756563) (lf 125354526933064) (lf 972888576092618800) (lf 12013756563)) (node (lf 15369543875) (lf 8855473088855513284672) (lf 15369543875) (lf 15369543875)) (node (lf 16577781959) (lf 1130517866820010022) (lf 16577781959) (lf 16577781959)) (node (lf 3457353) (lf 882806691430170636) (lf 3457353) (lf 3457353))) (node (node (lf 3422871587) (lf 981883680853655604) (lf 3422871587) (lf 3422871587)) (node (lf 7449747535) (lf 8486484176279750525014) (lf 7449747535) (lf 7449747535)) (node (lf 202317723713616) (lf 1103492972668338246) (lf 202317723713616) (lf 202317723713616)) (node (lf 3408255) (lf 7305793440084505690132) (lf 3408255) (lf 3408255))) (node (node (lf 11745452199) (lf 1080963973643829302) (lf 11745452199) (lf 11745452199)) (node (lf 135804250415303) (lf 16443179016) (lf 135804250415303) (lf 135804250415303)) (node (lf 141303956054201) (lf 114354578178056) (lf 141303956054201) (lf 141303956054201)) (node (lf 1116992772475125814) (lf 1071964470836232214) (lf 1116992772475125814) (lf 1116992772475125814)))) (node (node (node (lf 1188989884648439812) (lf 1117019160754192486) (lf 972868784883105830) (lf 1188989884648439812)) (node (lf 12953559221) (lf 1080989262411497530) (lf 12953559221) (lf 12953559221)) (node (lf 141302345490641) (lf 134701314785312) (lf 141302345490641) (lf 141302345490641)) (node (lf 3195173) (lf 999907975236206600) (lf 3195173) (lf 3195173))) (node (node (lf 10256777031044682629126) (lf 1053959970750283862) (lf 909835988728627270) (lf 10256777031044682629126)) (node (lf 1035941177349128326) (lf 1080981565829988424) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 136355549855972) (lf 1130525563669954602) (lf 136355549855972) (lf 136355549855972)) (node (lf 3408215) (lf 81367081861140) (lf 3408215) (lf 3408215))) (node (node (lf 15369281699) (lf 8412679166894570913844) (lf 15369281699) (lf 15369281699)) (node (lf 16040845519) (lf 8486511200076538052698) (lf 16040845519) (lf 16040845519)) (node (lf 811091) (lf 1103500669920936016) (lf 811091) (lf 811091)) (node (lf 136348502523915) (lf 8191327227616722354196) (lf 136348502523915) (lf 136348502523915))) (node (node (lf 3691405331) (lf 8265123229802647207990) (lf 3691405331) (lf 3691405331)) (node (lf 66526963769429) (lf 138004682096648) (lf 66526963769429) (lf 66526963769429)) (node (lf 25636552814) (lf 114354578259976) (lf 25636552814) (lf 25636552814)) (node (lf 131950724382778) (lf 999903581216423962) (lf 131950724382778) (lf 131950724382778))))) (node (node (node (node (lf 548875) (lf 126452897726536) (lf 114361557975072) (lf 548875)) (node (lf 9002857885867424759956) (lf 105557948629050) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 120410684874907) (lf 1130525561656688652) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326211) (lf 909818389160312840) (lf 3326211) (lf 3326211))) (node (node (lf 1187979) (lf 963870386016665654) (lf 8191327237512327004198) (lf 1187979)) (node (lf 140750441922744) (lf 1026926274868314176) (lf 140750441922744) (lf 140750441922744)) (node (lf 15772442819) (lf 137999715532836) (lf 15772442819) (lf 15772442819)) (node (lf 3391797) (lf 7674512144379207122956) (lf 3391797) (lf 3391797))) (node (node (lf 12684845197) (lf 1117024659184746608) (lf 972888582937837642) (lf 12684845197)) (node (lf 12175328513094792527882) (lf 1117024657037197384) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1974509) (lf 138001998348358) (lf 1974509) (lf 1974509)) (node (lf 3391851) (lf 8191093040436098662420) (lf 3391851) (lf 3391851))) (node (node (lf 1515687) (lf 8634112153373526245428) (lf 1515687) (lf 1515687)) (node (lf 6107619411) (lf 9150639026026098540640) (lf 6107619411) (lf 6107619411)) (node (lf 2007269) (lf 1071933684510195720) (lf 2007269) (lf 2007269)) (node (lf 98959939239947) (lf 891803990382395414) (lf 98959939239947) (lf 98959939239947)))) (node (node (node (lf 1335443) (lf 1008923973335646294) (lf 972891874627551264) (lf 1335443)) (node (lf 1107989974287311026) (lf 128649974579258) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 6376054863) (lf 16443179030) (lf 6376054863) (lf 6376054863)) (node (lf 3260685) (lf 108856349163528) (lf 3260685) (lf 3260685))) (node (node (lf 13959831692) (lf 105563317403712) (lf 114361557975088) (lf 13959831692)) (node (lf 15235342531) (lf 8855419045659984740416) (lf 15235342531) (lf 15235342531)) (node (lf 56631493189671) (lf 134701314867238) (lf 56631493189671) (lf 56631493189671)) (node (lf 3473729) (lf 891789696731185164) (lf 3473729) (lf 3473729))) (node (node (lf 14966841503) (lf 1116991671687921716) (lf 8191327257303536304202) (lf 14966841503)) (node (lf 15906513093) (lf 1117015860944044116) (lf 15906513093) (lf 15906513093)) (node (lf 132507192090831) (lf 134704671473752) (lf 132507192090831) (lf 132507192090831)) (node (lf 3375481) (lf 891794094777827348) (lf 3375481) (lf 3375481))) (node (node (lf 2885984269) (lf 8412580088802280210486) (lf 2885984269) (lf 2885984269)) (node (lf 52232775721031) (lf 16441851912) (lf 52232775721031) (lf 52232775721031)) (node (lf 16577781975) (lf 1071938082556772360) (lf 16577781975) (lf 16577781975)) (node (lf 1053941278180196404) (lf 114361557975062) (lf 1053941278180196404) (lf 1053941278180196404)))) (node (node (node (lf 11074183301) (lf 1117015861950873696) (lf 7674728330355460833316) (lf 11074183301)) (node (lf 12416622745) (lf 1008926169741606970) (lf 12416622745) (lf 12416622745)) (node (lf 6510338137) (lf 1130494776270176282) (lf 6510338137) (lf 6510338137)) (node (lf 3326231) (lf 114361960628232) (lf 3326231) (lf 3326231))) (node (node (lf 46732801122323) (lf 136349643374664) (lf 107764891713604) (lf 46732801122323)) (node (lf 47833655337027) (lf 9150666030031676768320) (lf 47833655337027) (lf 47833655337027)) (node (lf 131407143297191) (lf 1130525563401519142) (lf 131407143297191) (lf 131407143297191)) (node (lf 3244363) (lf 999900281742016524) (lf 3244363) (lf 3244363))) (node (node (lf 15235063971) (lf 1053941275965325364) (lf 15235063971) (lf 15235063971)) (node (lf 6375989319) (lf 8486511197877514797142) (lf 6375989319) (lf 6375989319)) (node (lf 202317723467824) (lf 1103500669249847366) (lf 202317723467824) (lf 202317723467824)) (node (lf 3539327) (lf 8191237155624174780436) (lf 3539327) (lf 3539327))) (node (node (lf 16040452263) (lf 1008906378532257846) (lf 16040452263) (lf 16040452263)) (node (lf 1108007568621101266) (lf 134703328296968) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 2056411) (lf 101165404733448) (lf 2056411) (lf 2056411)) (node (lf 4832313355) (lf 999907975236206614) (lf 4832313355) (lf 4832313355)))) (node (node (node (lf 221195) (lf 1117024658043895920) (lf 909828290939273254) (lf 221195)) (node (lf 106115691372703) (lf 1117019159478976570) (lf 106115691372703) (lf 106115691372703)) (node (lf 140752589668568) (lf 16844718112) (lf 140752589668568) (lf 140752589668568)) (node (lf 3260711) (lf 972891874627551240) (lf 3260711) (lf 3260711))) (node (node (lf 119309428007061) (lf 1035947771264024666) (lf 1071965575314260038) (lf 119309428007061)) (node (lf 44535120453701) (lf 1053962166686400584) (lf 44535120453701) (lf 44535120453701)) (node (lf 1630363545429098570) (lf 16443228208) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3211615) (lf 936830091722407956) (lf 3211615) (lf 3211615))) (node (node (lf 15369281669) (lf 9150548929844295155764) (lf 15369281669) (lf 15369281669)) (node (lf 62128917192777) (lf 8855464095949909688410) (lf 62128917192777) (lf 62128917192777)) (node (lf 2023669) (lf 1130534363252768862) (lf 2023669) (lf 2023669)) (node (lf 105563317338123) (lf 90162369658902) (lf 105563317338123) (lf 105563317338123))) (node (node (lf 12148170899) (lf 9150566945342316298294) (lf 12148170899) (lf 12148170899)) (node (lf 123709622509721) (lf 137998104707084) (lf 123709622509721) (lf 123709622509721)) (node (lf 17249018081) (lf 747687700647411720) (lf 17249018081) (lf 17249018081)) (node (lf 105562176651328) (lf 891802890870751264) (lf 105562176651328) (lf 105562176651328))))) (node (node (node (node (lf 77978150488493595035746308) (lf 117656804573268) (lf 114361960628256) (lf 77978150488493595035746308)) (node (lf 30239992635415) (lf 1008911876090232890) (lf 30239992635415) (lf 30239992635415)) (node (lf 1126020317460381850) (lf 134702926299156) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3514795) (lf 1071947978161569800) (lf 3514795) (lf 3514795))) (node (node (lf 1695889) (lf 1116992773347541046) (lf 882806693443436586) (lf 1695889)) (node (lf 5033730115) (lf 1116998268757901376) (lf 5033730115) (lf 5033730115)) (node (lf 195719848542276) (lf 1103489671851704356) (lf 195719848542276) (lf 195719848542276)) (node (lf 3359031) (lf 76967961608204) (lf 3359031) (lf 3359031))) (node (node (lf 12617728140) (lf 8264961099116549947444) (lf 999917877283504216) (lf 12617728140)) (node (lf 15772278987) (lf 1053959967663112276) (lf 15772278987) (lf 15772278987)) (node (lf 7584211051) (lf 134704671424600) (lf 7584211051) (lf 7584211051)) (node (lf 3162479) (lf 7231871355800711905300) (lf 3162479) (lf 3162479))) (node (node (lf 3959808043) (lf 9150639001836842729524) (lf 3959808043) (lf 3959808043)) (node (lf 14698569923) (lf 9150621013826612281444) (lf 14698569923) (lf 14698569923)) (node (lf 8121147495) (lf 738671705165299720) (lf 8121147495) (lf 8121147495)) (node (lf 98965106884660) (lf 104465013489686) (lf 98965106884660) (lf 98965106884660)))) (node (node (node (lf 872488965) (lf 1080981565829988363) (lf 7969741127546529169444) (lf 872488965)) (node (lf 12416639157) (lf 119852807913530) (lf 12416639157) (lf 12416639157)) (node (lf 123710025195727) (lf 138001863180310) (lf 123710025195727) (lf 123710025195727)) (node (lf 3244303) (lf 122052099309576) (lf 3244303) (lf 3244303))) (node (node (lf 3422724115) (lf 1035933477612863552) (lf 891820483057057840) (lf 3422724115)) (node (lf 1613893) (lf 8634085138372831739968) (lf 1613893) (lf 1613893)) (node (lf 13208400242012121219142) (lf 134702926446630) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3162439) (lf 828752500785184780) (lf 3162439) (lf 3162439))) (node (node (lf 1297089473536073758) (lf 8043645206227906461748) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 129756332376260) (lf 1117018059967332436) (lf 129756332376260) (lf 129756332376260)) (node (lf 1080995317913796814) (lf 1103490773510832196) (lf 1080995317913796814) (lf 1080995317913796814)) (node (lf 3473785) (lf 104465953882132) (lf 3473785) (lf 3473785))) (node (node (lf 164929563033612) (lf 9150449851752004452406) (lf 164929563033612) (lf 164929563033612)) (node (lf 52232641372183) (lf 134701180551176) (lf 52232641372183) (lf 52232641372183)) (node (lf 2039929) (lf 91262015422472) (lf 2039929) (lf 2039929)) (node (lf 1116991672695062580) (lf 111063425695766) (lf 1116991672695062580) (lf 1116991672695062580)))) (node (node (node (lf 1105927) (lf 1117018060974129252) (lf 8191246171619522560036) (lf 1105927)) (node (lf 136902151184537) (lf 1117012562409111610) (lf 136902151184537) (lf 136902151184537)) (node (lf 53332690018337) (lf 138001461231642) (lf 53332690018337) (lf 53332690018337)) (node (lf 3277083) (lf 891820483057057800) (lf 3277083) (lf 3277083))) (node (node (lf 10268876947) (lf 125354526933076) (lf 118760007991384) (lf 10268876947)) (node (lf 56630687899719) (lf 125351037141064) (lf 56630687899719) (lf 56630687899719)) (node (lf 1892581) (lf 138001058709546) (lf 1892581) (lf 1892581)) (node (lf 3178833) (lf 7305793435686459179020) (lf 3178833) (lf 3178833))) (node (node (lf 8338730055520019054755) (lf 981883680853753908) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14027448519) (lf 8486529212276024311894) (lf 14027448519) (lf 14027448519)) (node (lf 16175194321) (lf 1130534361642156102) (lf 16175194321) (lf 16175194321)) (node (lf 9060384779) (lf 7969885233938512265236) (lf 9060384779) (lf 9060384779))) (node (node (lf 62126769446959) (lf 1080963973643927606) (lf 62126769446959) (lf 62126769446959)) (node (lf 1777753) (lf 138002265882632) (lf 1777753) (lf 1777753)) (node (lf 2105589) (lf 90162369658888) (lf 2105589) (lf 2105589)) (node (lf 125351036928011) (lf 999913472794427414) (lf 125351036928011) (lf 125351036928011)))) (node (node (node (lf 1269899) (lf 98966247735348) (lf 1071957877524906022) (lf 1269899)) (node (lf 105565935485086) (lf 105558754000960) (lf 105565935485086) (lf 105565935485086)) (node (lf 6913040483) (lf 134703462531104) (lf 6913040483) (lf 6913040483)) (node (lf 3244331) (lf 666609712141336588) (lf 3244331) (lf 3244331))) (node (node (lf 118759605084308) (lf 1026943870544150624) (lf 999913478834339920) (lf 118759605084308)) (node (lf 44535120453641) (lf 1053965465221333064) (lf 44535120453641) (lf 44535120453641)) (node (lf 130307900137643) (lf 138001997414448) (lf 130307900137643) (lf 130307900137643)) (node (lf 3440993) (lf 7674539170375017906196) (lf 3440993) (lf 3440993))) (node (node (lf 30239724199971) (lf 8634058110177997701172) (lf 30239724199971) (lf 30239724199971)) (node (lf 12396716473473078771784) (lf 9150621008329054142554) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 2056439) (lf 738667307118723080) (lf 2056439) (lf 2056439)) (node (lf 119856969080922) (lf 12750946326) (lf 119856969080922) (lf 119856969080922))) (node (node (lf 1482805) (lf 8855446061760190873654) (lf 1482805) (lf 1482805)) (node (lf 123159866687640) (lf 1103473177566429196) (lf 123159866687640) (lf 123159866687640)) (node (lf 17248821441) (lf 104464610787336) (lf 17248821441) (lf 17248821441)) (node (lf 1008911878707740736) (lf 882796790993436704) (lf 1008911878707740736) (lf 1008911878707740736))))) (node (node (node (node (lf 1335429) (lf 125351037141003) (lf 972885277557686304) (lf 1335429)) (node (lf 1396180759362289686) (lf 1080969471201902650) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 1826911) (lf 16844587030) (lf 1826911) (lf 1826911)) (node (lf 3211529) (lf 891806189405683720) (lf 3211529) (lf 3211529))) (node (node (lf 1302663) (lf 117657945423930) (lf 1071957877793341482) (lf 1302663)) (node (lf 5570617411) (lf 8486466149786613104704) (lf 5570617411) (lf 5570617411)) (node (lf 195719848296484) (lf 1130514568150859812) (lf 195719848296484) (lf 195719848296484)) (node (lf 3391803) (lf 882782497342144524) (lf 3391803) (lf 3391803))) (node (node (lf 2214846491) (lf 864790088797077556) (lf 7969930296323065118788) (lf 2214846491)) (node (lf 129207314800843) (lf 1035947767908483156) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584211023) (lf 138004682702958) (lf 7584211023) (lf 7584211023)) (node (lf 3408241) (lf 8781397857995132813332) (lf 3408241) (lf 3408241))) (node (node (lf 129204361715875) (lf 1026920777309962294) (lf 129204361715875) (lf 129204361715875)) (node (lf 5704933397) (lf 8855491124144743727206) (lf 5704933397) (lf 5704933397)) (node (lf 974935) (lf 101165002031112) (lf 974935) (lf 974935)) (node (lf 981883680853491723) (lf 107756703318038) (lf 981883680853491723) (lf 981883680853491723)))) (node (node (node (lf 1409392645) (lf 1080983764853276679) (lf 891813892295540772) (lf 1409392645)) (node (lf 106115288719513) (lf 128649974677562) (lf 106115288719513) (lf 106115288719513)) (node (lf 122610245099679) (lf 134704133701654) (lf 122610245099679) (lf 122610245099679)) (node (lf 3195157) (lf 111063023042568) (lf 3195157) (lf 3195157))) (node (node (lf 5570224147) (lf 10201235528) (lf 909835981346619440) (lf 5570224147)) (node (lf 55531042054213) (lf 8634103152771341254720) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504007367) (lf 1103490771497566246) (lf 15504007367) (lf 15504007367)) (node (lf 3293511) (lf 8191102043237306908684) (lf 3293511) (lf 3293511))) (node (node (lf 2885984291) (lf 8633941016587685855284) (lf 2885984291) (lf 2885984291)) (node (lf 1695823) (lf 1080992560946430036) (lf 1695823) (lf 1695823)) (node (lf 1080995317645164718) (lf 1103503967650562116) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 3219847) (lf 936849887495585812) (lf 3219847) (lf 3219847))) (node (node (lf 7449485359) (lf 1008906378532159542) (lf 7449485359) (lf 7449485359)) (node (lf 122610110882003) (lf 134701583253512) (lf 122610110882003) (lf 122610110882003)) (node (lf 25233924184) (lf 12750864392) (lf 25233924184) (lf 25233924184)) (node (lf 1008906378532012039) (lf 891820483057057814) (lf 1008906378532012039) (lf 1008906378532012039)))) (node (node (node (lf 581639) (lf 1080990363466727526) (lf 828755801064947750) (lf 581639)) (node (lf 172627285393434) (lf 1080987063388209210) (lf 172627285393434) (lf 172627285393434)) (node (lf 53332287299617) (lf 1130525562596212762) (lf 53332287299617) (lf 53332287299617)) (node (lf 3211553) (lf 999906875724562440) (lf 3211553) (lf 3211553))) (node (node (lf 12147925125) (lf 136349643374676) (lf 936856486981271620) (lf 12147925125)) (node (lf 98531217821735768226848774) (lf 1008923970718318664) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16712081637) (lf 1103496269324222506) (lf 16712081637) (lf 16712081637)) (node (lf 3342673) (lf 7969903243938975268876) (lf 3342673) (lf 3342673))) (node (node (lf 55528894275619) (lf 1053941275965423668) (lf 55528894275619) (lf 55528894275619)) (node (lf 14966972619) (lf 8634112172065223917654) (lf 14966972619) (lf 14966972619)) (node (lf 1153054011731837136) (lf 1130522267282505802) (lf 1153054011731837136) (lf 1153054011731837136)) (node (lf 125353386082315) (lf 8191264177221939052564) (lf 125353386082315) (lf 125353386082315))) (node (node (lf 3691421747) (lf 8486466144289054965814) (lf 3691421747) (lf 3691421747)) (node (lf 53332287348809) (lf 138003205521416) (lf 53332287348809) (lf 53332287348809)) (node (lf 2007229) (lf 12750946312) (lf 2007229) (lf 2007229)) (node (lf 128649974464523) (lf 828753601236353050) (lf 128649974464523) (lf 128649974464523)))) (node (node (node (lf 147335430619140) (lf 1026919681288339508) (lf 8191237165519779430438) (lf 147335430619140)) (node (lf 21475369008) (lf 1026926274868215872) (lf 21475369008) (lf 21475369008)) (node (lf 7181492323) (lf 134704670638112) (lf 7181492323) (lf 7181492323)) (node (lf 3457325) (lf 6124985642184786214924) (lf 3457325) (lf 3457325))) (node (node (lf 50031738740763) (lf 1053967667331678308) (lf 891820491110137924) (lf 50031738740763)) (node (lf 48933166948361) (lf 1053967664244621384) (lf 48933166948361) (lf 48933166948361)) (node (lf 9224444023324234498218) (lf 134704670638128) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 3391845) (lf 909808493555613716) (lf 3391845) (lf 3391845))) (node (node (lf 10847144912192639614982) (lf 8486511179185817124916) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15101206673) (lf 8486529217773582450784) (lf 15101206673) (lf 15101206673)) (node (lf 2056419) (lf 101164465094664) (lf 2056419) (lf 2056419)) (node (lf 126454038847590) (lf 747687700647411734) (lf 126454038847590) (lf 126454038847590))) (node (node (lf 1387137825643986964) (lf 8855464076158700388406) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 136354476007576) (lf 134702926233612) (lf 136354476007576) (lf 136354476007576)) (node (lf 3195139) (lf 972867685371379720) (lf 3195139) (lf 3195139)) (node (lf 1035933474257109003) (lf 891806189405683744) (lf 1035933474257109003) (lf 1035933474257109003)))))))
set_option maxRecDepth 524288 in
private def p32208 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4840928c4aa45b48ac5fe85cd245a46fc614522d832206ac611522b97de4792914c1ab17e948965f792251969489e01c8064a44b2fbc9128c68a337466c2dd522597ce2fbc5fe8c27069a01cc0df8c89824206445de91f11911352666184b31a91353639f862a980f35341948c06a44744fc37e5221893247362b691cd0df9487e10a827304fa14640ed521d802a0c3233ac73f0ce947e68fc866ca43701748f35219823e023403f86330e7a18a290bc5cd0a2e29aa90ac0370c1a01a40be861d002a17f435b82daa4270d341a88d48a3e71b04308c08d0c2218f2306c6690ce217f4306861d0d7e47ca908c6370119483e0df85cf23d6314466d8ce117820d442a28b7514da03fc04686330c6e17f4302861d0d7647ce8f98068a41b1cb435d4cd78392335a5cfc5cd173d482e0df85cd241615145cfcb9f033229b2905c5cf198e35348f383510ce2183435f82db05be0a741d68d5b06be112a904c13b0351479e0a2817ca3cb17542e885830aee08c4626c29104e530c614e83b705c12ff65f38c4d17de32c40e28bfd023a04ac629806f23c92ff65fe807517de32c45f392091862479a904c5cd00de01c46298cd523560724903c02f0351479e62681c523cb33b40c89206a3c701742e6817b237604ec66a81c903512ff65fe91c919aa06bc647819119d931362e785cd069a0d4467c917119ed30c6616812118dd2fbe0e68bef023a472a5f7cbe723ca31340e685d50ba22fbc148827304ee0854097812b19da01c48f38c3097df070c03881cd0316089c13d812f23c6481c0d68bef17ea47c45d45207991e2f148f88c2ca3c7173c2e6834d06a60d448f191711aa547968e491e4a40b02c405d91db18a1480e032800301c9480603d8355015547fe8fd808ca3ef47dc04651fd8e5a19228fdc64923f31cb431b51e780b606fc62a91e7017647de31c916b01c931360c68c4c8d13183434451f5824a049c62351f3800e0b6a8f5c06f00e23142626c1cd0baa1744626827704f6089c14851e198a204946144ca98e7a1912626c1cd00ea47845f3811d025e04ac8f28071038647ac6118c4d18ca32a41a991dca3d72f9c0e6807523c247940e18071025e04748f58c2d1a060d4c8f88bc4a3bb016c8ee51f180b600ec8f7c06523db02348dbd1b70c3947ae0e6807523c206ac8f251e9876e03b28f3cc311a36016c1a9808ca3cb063c66b46578e32195a64ccc9917720bcc64e51e399f206ac64f51e18b9a05440d451d3a3a619a28efc73d0cd1472e2ea85d1237b09ec8e582769a3f1cfc32946d1829606a2304c73d0d6d180639f86348013040432986570c02182431a86d1011a00241864be797ce347a6b5c6570e321b42683c65d026933a6334873d0cb92f9e5f38d0699a717f430e806497cf47246748d6b190a2f9c02c91bd037601c4669812f025635bc6248c612366477605d808d0c6618d431b85fd0c02181432e86530c9204d4080842101cd334e0dd807104f609dc113827d19a605146a251db825646aa6b5d1c919d201c40dc81cd19a6341c0a291db04e609f46428be71a8b46f402e81330cba198433185fd0c0a182431986690c421a1c046817d00d601940ed84ab05aa0db401e8d571ad645546a251dba39233a40e68cd3028a06e410a8c4917ce321402e817b0cd217f430e91bd23b6000c03251db80ba03940bd864b23b31c6433751d781ca01948eac64523a71cf430e51d18cbe473e39f863ea39b1d1439351cb847a0a428e4c5cd237f01e48df51c780ea01dc08b51c58c1a19c28e1c7470e1f1d0438751c18ce20234306863aa37f07240d251bd824231228ddc14502f546e634191b78e7a18ca8dac635011946ce2e785cd069e0d2c8d8cd5722e235928d7c0930e47025413d46158c2a1c8a8d6c5950c36179a8d5c5cf235301dc08451438b2a450a13ac36308d509ce13a80a504e5469e2e681d10a821a6e05382768c33186434d518ba3161a7230bc6170e7146968c7861b8c361d0a8d1c081067946862cb85b8a33f16542f45187a30e1a728cec1e10b7a466e0fe91998e621a3e3a0868e8c271ccc30986ad04fd186e30d872f0b79465e13585e2a32b168c16b83ba848316b42c685f10482172a8c9c5950b79464630d86a8a31f16842f446978e8a1a5a348c6910502184c356518d8e86462e3a2868ca313077c0fe472b8e5615b28c3c7450e5d1b963a286e4a30b1cd434845518aa2178a8c1c1550396068a8c0c081022d45fe2bf8571229d45f60e481a0a2f7071c0d151798a160c7419b51778bca151c3a187450e3945d62d0821ca2e7052c0d0517180f60d741558322a2df19a439e8682a2db1af48b5c7190c9545a6031835d05ce459e25f84c70b15053e04e80a3006905360a6814f0b150f362d783cd00c60d74173516580c60d74172516386ce02aa8b0c34106e91bb639e86eca2bf0d641c2515d8d6e456e39e86d687a70f4c2bd83cca2b3119c2f1515797ae10245f1515586ae111603182a305cd110622280a70881454e1ab82e482d305c40b48034a2a316042b9914f84d2178a8a6c1510341452e2dd849922931cc437fc7410dfd451e2c4857b048645160c38230a28716ec2f391418e5e44fe3a2874296a744fc59683dd16a544fe1f083e7163144f62cd85bca27707642a7513983c6097289bc151038e062289ac1d90365) (ReplayFast.packedGroup 6 0x45c419483b707aa11c467084591061496e91a812b19b204ac920812b24ae047492cc05923dd495e0dd8cf0a4ab04b40958d32a4a7133c2a051b386a646cc928c0a7014a1734904c4c50a81480e05280990b9a46ec0bd91d7a41231aa326c0590c9a1bcc338817b002200148eb464d80b218943269202a3f347e40c0524f884204d2315c62b248704ac6194cd78b9e17341a5834f187a45c461d462b8256016492080650c3a187c39e873f0c6619143158cd7037a33c266bc12b025a34cc08e80590b9e173466b8c190166039c1db8d2722e234a4039834b0119335e095812d1a66047402c810b180201b4046834b068a0d3c66b8d28991f47f432a4601802e023430085fe8da317346478cd500f21b4291fc6a70d81456e1b8915b0c6548d603c8c5e993f327c0995215991218b28f5c0bb01c9317e2e68c5ea37b1d1c34fc7410d3d46de02c8121026603948c8d1fd0cc1342639986ac8c23184436f4c5f82a245ea305c6f30c151b8e8db80668c2f185c37147338e6a1cca5fac63b01191d3637586fb0e991b863a086e08fbb07840fe469d831e3422302c27f23221a72069c0d317ea46f467885cd0baa17443028c5e8cef46640fd46059a12075491b85cd0fbe1f7466c9251197205140ce8bcd0cee490430251bd81a62fd462b4c5f851a287262ac37d0abd2fd62e691bd18aa48d445440d3a42a46f40698c549767167c21285e881a7485491f91c901a6490c34e87450d1a173c2e68bf5246a0474095812f183631448f58c5f032e2ecc44988f1046e10ac44191f12495485667880d318ae30cc91b8cd9032e490c34e87450d1a06ac0d68c01021630640599215249707840fd40d3a4861a743a2868d042a078c925924f246e33640698cb91a1249460c592511929034e10a924f246e33640699251835633c2924cd29069a34d291bc0770b9a4922069c0770b9a32540fd8bcd19e2034c60081ad19b2052c0d340d3a48230cc0858c190166308c91b80d2a49f48fc926c12b04f5492e0f1821524861a743a2868d0b9a315c8e4827318a2315491a824918a606ac0fd8882a493069c0d2802f014a46aa923c13b034d49162ca85baa487097c13081e903c607840cb9215a42a2f348de8bb2a42b485462b924100b2019430f873f0c7e034c60081ad19e1034e08580d31831490601b80391802042c60c521580b201c491f91bd248209dc08e812f1836317c07286450c961cf438c861d0c7202341a7834b068a485462e52418b9a315411e8249123548fe0e885fca37b04ac2ea85d10bfa07448de523d83c6097a91dc5cd03a20d6c91cc5570a791d0e3a28743233d48de31f873f0c3d48960f0825f240b1a743a2872f0b75455e8ab8bb2989b48942ea85d1189a48949028583245f15dc118522d89861502915c5cd243d48a60dd81bd195948162fe85d50ba20a4491451e980b6339c66d9205025247a2914c273030e469a8edc0c123b5489691285fca44f09ec11f8276a44b07442e68bf5014e487e2a084db0a7932760f08c9c983f48bc60d811f183d322e645922917f14856603803700c947962e785cd19ba45c466d51e18b9a069266bcc07006e01fa669d1f92375328e396866c991706c40d68c8a993f1984644c72d0c41308e02e922697fb016c04691fb01d917f62fe8bef244a330c5f38bfd23ca308c65680710b9a173c8b88cc106a2309c0df8c8918d117f65f791e5032217f264ec1fb2316097a64cc7450d39308e03d85cf0b9a07240d480330646029c5fac277177308f413d45fda44a2ff42e785cd0bfa45c45dc8c9e8c0b18143108064977306ac91545fda44a2f9c5fe81bf17de174c2e8857f0aee13442fe8c9f193a2ee41a884b317ea157c651854505ee2c1a5facbb9193a0174194832517ea326490a45fd97ce2ff4912805d037e2fbc09e85fd17ae352401d817d19a619a22fecbe7184614845fe813d17de15dc2bf84d100ba2f9c0df85fd02f92e7e152833c8bfb2ff42fe8b9f065206c45d44b9f97ce2ff42e985d10abe2f6c2a28b9f23922f022fec6690bfa1874632c03b00c9308e5f7857717fa489463282730b0608c461185cd19ae487c02d8273042a2f9c0df85cf0b9a15fc2bb807b22e2134491680a903920c8c6568cdb00620d4425991db10ba06048f091c0a45b17342e7917100f616042bb8277014e04bc19183d5006606a49168cac99af173c2e68c3d185201ec0e481a904ee00cc053832298cb48945f785cf0b9a319466b8c3d185201ec91b4cd798ca48945f78be70b9e17342bf8577245601ec8b884d119ae32b491bc1c9035200cc8f28323047a48c6053827a99af160c2bb92370462335c91852378b9a173c8b89235047a48c40e48cdb09662412918c5cd0b9e45c403d85810aee09ec053812f06460f5401981a9245b336c67384b3076e2d7a915c5cd243f46fc66e4c6597de308c8f24c078b9e17348b88c06984701c49128be717fa06fc5f785cf0b9a308c6618c2718d245c464483511981308e5fe819100e248945f385cf0b9a06ac6118c9f18ca45c40908c9d06a2487a912cbe7246248b49159225069a01cc5fe921f024206ac632c19118c948d6129824304e5487e02e81bf011a18cc31b85fd0c0a1a0c33691e7243e46ea919d1990b7548c6916922b17ce0d340398bfd037e47246358bc1024247c40c88c8aa45f)) (q (ReplayFast.packedGroup 6 0x6e40e881cb19b232e40a286b705b20a4c14e915d1a511ade2e686b70d7e1cf437986d70ce20ddc0be8543095614da6a4c3430b9a14f42a0854319f312ac67c4c8386a20b342e7813108960eb4223805919060a4c14e915d1a92357c16f515d8b9e17348adc07b0645320e1a885cf0262112c1d6844700b20b6417082f90966320a6b0c351242e33e616f915d06ed31a61a8915a880b04ec1b18367080a17f4693440582760d9c1ac84050bfa34b2202c13b06ce0d7c6348bef080a34a2634c13b06ce0d642e885d30abe34d463481c305ee0d7c1b1833f00de01642bf85770b9a134467c84ed1ac2023407f92130a3229c267cc13100b233e46a4920a9ac318dc39686bb0c661cf436b82f700b2173c14e91d905b212cc1d68cb1088215146b04c6982760d9c634923517de3362634c13b06ce0d642e885d30abe0bdc69a83630152027407e857f0aee173426881a518d148b62598c5f1961484e90b8a6ca41f06fc0e28cb098d3016466a8cad0966483a607c5cd068e303c6424c0798d2301a901c2fd06e1309e0e78c26a3e717346074d5f85f20bdc6af84631ab547ae2a283729adf001c0344d61889a0dda665c329022d320e6658463198d303e0e792088c7717340e5922c8277173c2e68c0f080635848b88d53027634cc6418d6f0c76070c1a8806f00b205142598c3698bf17442e985cd06d215142af852114e104ee60784031ade17342e78d6122e2354c1a88ce7027634ca31dcbef199d04ee037813100b2173403c8c5f0392333c0d4827b038a04ec10a817b0ce21bcc31d808d1907047c64151b9842a09ea69acbe71a69350602c91ba981f173c2e684031ac201ec8b8836122de0c8c6a98ce705260a946a082f3237235a41948c0f035a340a8d8c07b06c2173c2e68323004e46c429e51b9a3720d0c2e6853d0a82150c255837322ba47926b0c403080a35828ecc34100b20a748ec51e580b2476617b82da8cd346ec334860d236f1cf42558683236e14e28d9c5cf0b9a46ca8d8c07b2361475e2e691c180f206928dcc1d11a6546de2a181daa36701ec1918381004e02aa8d8c381015545be03c85cd039606a401985cf06c20c8a6b2c35b0b9a072c91c46e3811a00ec3714d5789920baa6a2d1711a5213b41884ced8c7a023266bd23519b132162e785cd236131ee66c81c31a6931e602c80e698df0edc61e4c6b89da0c4a624cc890db5309e2e692528263309c098818f19d91a765f7869c984f04c46138bef1891312e9098d5706923592624c131246a312c6244c6980fa045a625c1ab19b1312664a818d0261311e319808c9877495c66c4c27a4a204c260dd1b903b520c62618cf68d0f173c2e6834b069e34a48b88d268cb334d40e28cb88c5712cc8f341318d0e04c4315811d014a026402c85cd1836309c623806f0cb2335c4188c29035200cc6258c49038a30dc053809f095612cc1738c3a989704c43158c1b0d0e311c05385cd014a309c66b865900de047402c8541095630dc0de8c2c906304c43438c4719ae309c32c862b183601bc08e80a7014a01642e681c1106231242a084ab186f47040be48318262309c0e08687188e335c3158c1b00de047402c8831187a1024276808d0c6a1cfc32986cd0626004c08048318c56306c037811d014e026402c85cf0b9a45c41918c3b05260a942598c3705e647cc16d4687826204bc6194659814a02642e6813b028a06a4614451b8cb20602098c51b026231ca32cd16f03b5146e09886590a361a1c05380a5013201642e68c6f0e5232142a0853d0956150c0ed86850e5a19b40be91e723ad1ca628985fc8cb304c431587290cb2312a394c12f18e519660988c8304fa196463946d18e821ca42b646598a3604c413982150cb21a1e0de8c6e8cb3016405d868718f61024037811d240619c4379865902011a1e08e80a7014a02642e785cd22e20c8c63c8033076e06a40768c6b0c9607048ec91ba8a3731a4098c131025e20c428d80a7014a17342fe8541199e15dc2e885812476130c663847119820f5422c83b705ee2b7a28dc12f00b246cc8db86610cc61cb438c86210c9219b431c868700ca047402c800301ce0eb405380a5013e016428d86d11a0607048f383b709560bac67b451b800a000408e80a7014a01642e681bd03b602340be85430a3614f46a251b7823a04ca8d9c11d193e319602c8c64826320c4315813118ae02ec8db41318baa17441468130906309f4098883080d747b403541318c5608541398c57017604c408e80a7013e01642e791b3026a198439686210c92338407383ad088247ac69684631a620ecc17f91e4a3d7029c04f82f705fa47966938d2305460b928d9c5d50c56045c10a827318ae02ec098811d00b2173c2268441075a039c322873d0c3a33848d98d310786349c17982f71a460cc469651b388be34b417f83311a45338602c806a997b06f43264c5389561502418c83100b2047462991eb0c8a1cf430e811d014a01643268065037a070401d86d098a718ac08e864d037a314a418c5d50c56045c08e80590b9e1734627806f017647ac32286490e7a1cb430e8655020220c4661917106520cac6608cc7197a0bdc01e806690631024667812f197118ae095862b1972490c096923524aa20c48d9925a9063173c2bb85d10b9a1604038806d00e631ac5fc8cdd23ca) (ReplayFast.packedGroup 6 0x1cfc36684ab243a30da315c31300de01642028659011a18dc396866d0c7632e43158d348c77101432c831300de01642e68cb919b234d403c84b30c751016189837705be495c0378059011a32e431b872d0cda0d6c02c85cd23ce12ac2ab853686ef0b7c6b28cd885bf01a4696410399e217f46788069247633f2034c069067e022c1a183470682321460782df0682173c2e68103033745c469441038686349a034c1030bfa0da42e885d30206157c034813b19e2101418981030cb233c41b485d10ba6157c034813b00de01642e68d351972066c1bb8079095618ee9238c36880b48d40cdc5cf0b9a34d46938cd90a8a45c4202410380d204c408181d104f6066c8f982271a1d066e0cd865305be48a40de863b1981194e09881d104f60854037805906ce0d946608d53037a049c8e4808d19a6336a0cdccf706ca18ec61382df195a3352081c0690206066c8f9410382060c4e0928c32820701a4678819b027601bc02c85cf0b9a349c65c91710c7606f46948cd9011a18d439f86530d9a0c440cc810283370d94693406986d204ec2e7857f0aee17442e985cd059a066c2af806917de2f9c26883770cd232c4259851716e501a61b485d10ba6066c2af806905ee04ec09880590b9e33c41898c831a6a112c223854506ee0eb42268cf88627066c35b923506251ade1b485d10ba6066c2af82cd027615fc2bb84d11a6a33c41bbc5450cd1066e03482f70276173c2e685130336074429e854109b2450c579419b80d247cc09885cf0336320c2258447075a113435b419b85ee01bc02c819b24ae01aa0cdccf1033606f465c419b80d201bc02c85cd011a33648b781cb18a631a2034c3690276173c2e885d30b9a01a491a819b17de157c6788377190634d466c835f0a8a101669484ed16f10dde034923503362fbc189ccf118f60bdc0378059011a18cc39e86d723d634d20cdc36723ea0d841b38069246a02a417b82cd027604c402c85cf0aee17342c0837704f6085411383d5080a0c4c0dd86e31692066c522431385ee01bc02c808d0c6e1cb435d8649187a346c1898c6e8dc730b46814405859a339c66e8c29053a47a41db864f247e0b621bbc36101520bdc03780590b9a351466b8068834b0a74202406985ee0b341b4813b0afe15dc2e885d300d2157c26881a51a6a19a42a2837719e119a62e785cd16f214845ba437780b232c464a84b30c19069632c920f17cd01a605482f7026201642e6836700d2021c0938c83199e340c13b827b04fa08540d2866919cd0696054809d23c101a61b380a900de04c402c86e304f608540348ccf1a0606f40468cd3034901a6034819506ee48a4656c1c119610dde034813101521b8c13d821506c201bc02c808d0c6e1cb433683131a82330a189c06f00b2023431b872d0d7618d439f86cd0c661cf436b82f70276173414e91d906260b6425583ad0a72150c0cc8377089a34ea034c0a902621b8c13b827d013a0bdc03785cd00d130b61db8c2c834b1734054809d05ee04c413b827d00d306940344c95826202a413d8215013a478c658406980b2173466a8cad037a023403491b70c651b8e054809d05ee01bc02c85cd1a9233640d4814b197233c464a81bd0dc535261b080a905ee01bc02c85cd1a8b495c046863318d21cf425586d70a72150c1b94405811a101431a4d0f86ca343a635c29d18d530f616c8013053a03b461e4d3b8b9e293c2128a449a630edc0734cc79a4e351469a4c83824e34ca634c6370e5a1aec8ec8d28989747e40464c07838246ea394c0fd0baa301c625463d8e7e1b32034c059011a18cc39e861d00d2001461b44058e7e1b3418642dd889a0dc209dc5cd080a0b7409d81cd24122fba16ecc690e5231a428982dd0b9e1734693863d22e24922634c13b1a6a20c60e88131239504ee09d84050b9e04c42258447089a0eb4639811f186602ec63c86c18c8a1cf4683463d8cb204ec2e78131080a112c1d6806f00b230cc05d81250a3702348fd80e685bf04c402c85cd03a209dc13d853d0a8209f410a85430956130c418851b19810b7609d85cf0262101422583ad088e01bc02c82df05ba47cc69a8bef06a233c46348c73037e0be408f8c5e85bb0b7c202813b00de016416e8d3506a2320c90786bb0e5a18dc046811f0bfa31ca16ec2df0b9e04ec0988405088e1734360863d06920b7417c82f31abe31a403d832303a20a9429e91b31a750b7620282df0d8218f41a4813b0b9e04c422583ad01fa175416e81d11a5a1a2e6658d2885bb1b0409880590b9a14f42a085430956155c6968cfd1a6209dc16e827d0d151b062e681b90a7a155c66381bd19f918f616f813b0b9e04c4202844b075a111c02c85cd0c7a0be463481d104ee14f42a0827d0a8612ac2ab8d3119fa0b84345c6c103b61a9c3454d3185260a748ae8d5a98d334b42318d308c7b04ec2e78131080a112c1d6806f00b218f462fc08d0c6618dc39e872d0c3a1aec6b782d88c7b047c91581d118e50b7e2e7813b02621014223844d08960eb4037805906860bdc63492351a9234d45f78cd919e2070c2a283770db61b7c39686a70d7618f416f808d01fe317a6a4c1cf1a9131a617b83430b9e04ec0988405088e113422583ad00de016435b8d35241e358407f8c69011935862bb82cd0afe13449168d608d6f0bdc1a180591a92))) (q (q (ReplayFast.packedGroup 6 0x33e2681c41d104533f6399871099f311e427a4cf78392493235fc05d0d7e48348e2800da42200340be4cf180e60d3437d4ce785460b925cfcb9f22b5336e673812519b5339e7b581291fcd336e0938fba99ab33547154cd99b7e04a47294cd7891213f266ac1bf1ca9334e16d8ccf8276019a663ccc321860bfc85b4cc385e60be485d443d887a33061c88410997b025c04a8c07091214f2625c391086a1042319c50918950d561aa817c8923124431942af855e0ab42c54cb984d60832658c13d18ca474c0bd4cad83d6083264fc50b0a052fbe0e0814500e201749088ca317dd30f601b8c3c992b11dc24e4c8f806e0192642c5c907fd320e28785e298a704bc6294c7b8a7e14f463cc4890a0531ce14a82d88a5f14bc0554c6f826a31ae03f8d4d0cbd31a65ba82ca98af0d9c6034c5383a2458a625c4830a05311e320862c9883129c16f4c3d8e8a019261dc1e104b930de0fd8c338d1e1aac13f4c3188be04d2616c55d0ab6178a614c6230cc604d2613c5c907f5306e09a919101cd30661d380d4981f1bec6834c0783a214fa600c0e7191e0402084c1090c0d2fbe0bd8be3842a09c20a6c14d02e52f7e1b2844497b716442c6825a97af15b43464bd384d204525e6c1d104ed2f2628585e2978b129c1654bc184fa09c25dec005176332240324bada3aa01925d4c6b105012dd615482a70b152dce0e8827896931a5c3464a45841620c602780e08e8b187c119cd4d00fd08ae115857d04651d0609391dc801301cc004473f80ba30da39ec05d18951cd62cd92248c1b017c306472d824247c21e6c3cd079d1cae15591688e4f01cc6354725869630c2191c12106451c6e0908c788e33048465e471786864792389c06922ad019602c806480cf0164033417b80ba05ea080c06f02010b6e02f82da861f01cc18742d980be0b62170c05f05c105fe02e817e830301740c040ed80b603b2073c05b01cd03a602d80e881d7016c07540e580b60392186c07306190c46039831080ff01b403f419d80e20672386c7350e551c2639a87088dd31cd437446c58e6a1b1234cc7350d311c0639a87008cf71d0433d46038e5a180a320c72d0c811bee39e8c468bf71cf42fd46cb8e7a1c5a359c73d0d951ac635986b08d4b1acc35246958d661a52340c6b30d011be637d86f88dd71bec37546c98df61b22385c7250e251c1e392870a8d8f1c9436347038e4a1c0a2b6c7450ad91bd63a2870c8de71d1438346a78d4e1bd236fc6a70dbd1bc6379871a8d6b1c6437846638e32198a2ffc73f0bfd199e39f86b48c1f1cfc333456d8e4e15b200bc60f002d181e30380168c07180c00b45ff8bfe005a2fdc5fb002d18d602c86348e530174603465386ae194a371c07923051b5e03c917a8dab01e48be46cd80f245ca35dc06322a508462c8821089ff173427f418980c206220d0c0790341068e03c81a28d6f01e48a641a780f2069a209c5cf0825140e2e68502882b173c20a44178b9e105a208c5cf08210b9e03182e68953163c25445018b9a1402282c5cd0a0913f62e684fc841f164410742138b22084a106c5910419172e2c685ca85d3018c17442eb80c60baa172c06305c91a2e15591648d0f018489b467f80d22f8a338c06917bd19b60348bda8cd301a45eb465980d22f4a328c0691789192e0348bc08c9301a45de464580d22ec2321c069175918fe0348ba88c770ccc2f14621823e02d401c8c230c3e188439f872d0c7e198431cc0d5083a04d231bc5110bc518d664f80648c67123c01a462b8d260bb6392867e851f018c1764289851e176c144460b8d4e1b52202c73d0ca10dde1ad833886ab005c3058670864702cc072431380d22f2216fc2a3059506a60348bcc811b02342a28c1a83370d8c268417d80ba05f2098c6390119040e020921880d301a408185fc82131c643214103906201a6034813100b2173c2e68c5719e230cc03b8109005e00c405882df1a5245c41918d2701520cfc1b0835506be040c0d48c7b1a6a34cc03881290336023216fc0691866315c92080d300e60b7c65c923519b230ec2768d35062649640948d3306ce47ca189c33f0692309c69342df98660b7c0908c7285bf33c40348c3318ae173c03b81310212030460c8c230c3a1cf43228633037a01cc0588059011a039c19f834b075a112c699419b80b218cc31b873d0e5a1b5c324819b188234c46b4419b85ee47aa09dc6090c39040e03481310b9e173462b8cd900ee481c084406980d217f408180690b9a0cfc0e8921e80d3040c0cd80690b9e173409d419b82060cfc09882df0336309c0e791b11a4e0d24694419b85be066c081808901160cfc09880590b9e0c4c3438cb91a66349c22583ad186602ec63c86450c961cf438c861d0cde01948f3803d095618aa189c2df020603f42ea83490d15066e08180690b9e17341bb813b9a6a0d441a6819b0e51040e08185fd1062040e09d806f00b2173c2e68313080a48d461d808d0c6a1cfc366863b0cb2331c32c863b00d20c4c03780590206101491a8c3b011a18d439f86cd027634b469a8c6b1a520ca40d68c008cb3335c202465380c2355a31dc069080a17340e78d2d06b64822315d1551a4510163158069062601bc02c84050cb2023431a873f0d9a04ec2e785cd1a5a349c65c91711a5218ec8aa8d23052e0c3231dc08d0c6a) (ReplayFast.packedGroup 6 0x18c600845d1bc530061b78c0125c94ba62738191095638b46fc92e7827a4a82972c41d104d4b8e07783fea5bf028404f821504f2394a0d2c0730349300617782f706d60b5496d8e3b1cbe0bbc17b8dc105ea39741ff83f501de0eb46f092c3024202cc07386470c7a4b7c2008c011ba6103472c92e1853a0c3296fc0a3013e111a905c12524154b7604f802323514b6e013801925b3138416552d78142027c96ac28504f14b4e051809f0b9e111c33f52d188ee125a964c161093d311e03f8c4701a94abe03680731afe0cac71f5129837a38a216ac2d5225217249578063004e00649648e3d25524ae2964c02700320bdc17792c899a74ae471e4667802a001466942c5858a199c30f52cf87124652964d2a91c754b0e03192c305ee0bf47a352c380c636941778da2a583139441a52b985ee0bf486e44a5804e006425282caa2534ae416a92c3258239ce0318e7305ee44a2961c7712572096496090fa82f3319430e81790df54ae616a92c900c6096496083d325864ae47338301100d4ae640482f5257130de0ef8c36a59b018c03082f506023832961d2c307b20f9440452c390160f6c41742d5a586096416a52cb8d2a2182899c0631cea12cc732476b813e018c89384b322222dcc89942d58ed64b0c051809100c601840c884dd09ca0e149648e6f1faa42348939059205e43243b881bd0ea21dfc16a872ca5931de43b883e50ee54b1e3bc877107be1dd2962c0a3012213641c242c38cce0b0a733c0631ce6372c1d98e66a5871dac9608e450ed64b0496151778b3a14648bb52c380c60f4c87d90ed1f660be41d98808a583028c04f80630892111c2d5839107a14afe011801904d603828e9d1d302014986051809124c14af66168384a577107441052b980c643b295bd18f256b09fc958c6b10e9d1dae2e492b08ed31da4925876aa5671dfc3b882d70ee93f9e7f3820ca563009c00c84e509c60b2c0518091070a018c8748e4121be0bcc957c807083a202a956c779255710743b952a989c60b2a932c0a301224992953c6230d7a0bdc16c800700cd4a968ea80eaa54706f435f52a1837a1cfa306c60d02f94a7e09e929d838a05f20a7c14f05cd4a6e1b282e6a5333fe417b8ffaa52f0a541958e5a8de306fc908440b881646a2369c30f0a561bc4369529580b604a45fa529387260ace159858aa5230c5421e4c01824a02ec600528f80e64a360a2873ea517349c2df5289872215942b08413082203f4185825f247613ba943c0fd06161052942c08106714a0e1bf8470a50317cc93fc37d08e549f639886ff092d49ee2d9858aa4f30afc93bc479092d08e611c8d40a4eb17345f381d10a7149ce18e833aa4e301ec03c8c78a4df439472382f321dd49b682f906f09da41da935c7010e4149a623c84990d2b1a54382526780f601dc20a52658aae0e12931c33b24c3156c1c2525f87da488292bc07b00f218cc03a802d0036142c92b45058a061414283853ea4bb144c2f3525b8e621a3c3ee525785960cea92ac49924a71c0c34952518e6216ea08cc07500ee0462926c269238d492604e809900f601dc91584490829491e8c2924aa4871cc4347924a897b12f42c552418c2a151a91dc70b0d4548e623c84988c33166c10f85bd0c321cea6adc5911ab548b61c28338a45701ec03b8391082d48a61348116a44b178408b51978b22465a910c5ab0b95487e3868748a43b16ac1f885f10b95485e0a981550b15484e02e813d0bf5483e1a6829d09660b82905c0bb0a354826039834b0df5481e27481a2a3ff16742f351fb86ca0baa5bbcb7708362cf23a1c7430e5d47e620d8af2a3eb127c8f9d1490b7547c60298c68a3d333f427851e78a92479630a8736a3c7349c89e51e18a22139a667cccf05b1088e03183d28437086c2b282229e3f06f40df8f1ea3bb102418651d989da0c3a8e9c6570c5e01fa8e5cbad01cd46ee848834d0a3530660238c18a36f01e40e480aaa367142c27f51b1816602ec73c5191818e46a28c1c5ff0c3d45f601c80648a37016c28d517b852e0a5485f51738a2212a28b4c3c322cb0d8c175515386ba454a778cef11de60f0c7754d65824247fc0754d4183d609ac1074d1b8256072413848658332145c852442b885614942f2486188ee126242ec6f30df9214623b922090970fcc237482381ba083a3ffc5f10bc51f6e1c884128f4f145c2f3471590463504432858d0b9e1f6c38a884b0bc51c5638a88511a82138c432471590ba176468d88610fb63504432806d00e21c5434081b71aca05843ff87a7049a0a4268dc7db0b9e35044328c838b1a17b464147db9a822194037806d00e209ac3d387db03c2098c35182ed1a3606dc430816109be21428b1c5070bc5455e1b3853e909717bc425515385560b9a8a6c7010e2144de2f685e28d2b1a540fd4fe78b0e12a27b5c2590b9535be18e8c4a9ad31cc49224d41a48a1cc434f8d410fb535960368071107935862f985e29abf077c10f4d5b84ce178a6abc31d082d354e20f84129a93145c2794d45890613f26a0c06f00e2098269dc31d082134d62fa82909a67072413b4d318b1e18da696c5f50bc534a615b84969a07121c24280349097340c4254d279a120a0268dc06d00e209a43ff883d83b206d2411c83d0836208a687c1e104c52176285851110ba2144683c07300e2)) (q (ReplayFast.packedGroup 6 0x2fc6d58d9507ea36a422683ad0d93364409080611b32018c6d2805724ca36746d78f1f06a212cc35e82e1001e004c28d46bd8d7a48348b592110016039a05fc4b5089a0b542568063017e38f49718e64896b113480a40bf85aa4bbc25680bf096a1b2416a83ff004629146ff46c9896a0b5425683ff1c8512d61b584ad0146024403086c91c82381c1c29265096a391a364c0ef017e12b40c88dfe817f0b5405f92e302b201840c94523804600648cb80e0817f028c04884ad017e0e1493282d525de018473a8e13096b12cc26d92ba895f16fc18486c90e7102fe1b582d5017e4bbc73740bf86d61b1472040bd837a015c8da92a10bfe12d425780bd017e15b439785b90f1112b616a8eb70a464b8c2918eb706d639cc17982f9095a10742df87310e721cec37f868f0df21ac4230841903224b4c5eb87b724ca3b947818ca5040230b410487969e07018402b803b1e0641f48488f93064a06fc0908065211633c430e4f0382c63f0c7ec832506a212cc7e9929f053a0c34307c63d0cd5058e09e81bd00761c6403282170c3a187c0fe91df0c1e058c968817c9dcb018483390bb219a3e9481e832506a2071486380730e591ede0308fd5211a4164090803b027a019431a861d04fa477c3db827e97af028c0488061070a3f548469059024200ec09e80650c6a187413e91df21921ede030908d1faa06f438c817d042a1daa256ce7305f23adc1b582d50146024403084ad070a42340c89059007604f486481bd0f12019412982430c3a1dac8ef817c895b39cc17c82f30a463adc1b582d5004e006426d8863095a4b64258d11f24ca4492256c3510a260b543b382f905e64b4c03082d7096612b42588cc9211a41f4930855d064a178c833908b041206fc3db80611f26015c7fe81211aca46ec0ef80bf17ae07f2739c2d525de3adc1b582d500c6430c739902900c601848428fcd0142027c38c8789042a094c13891089ce7018c030908521863f34050809f0b7e1cdc39c86c70df20c0c230803d02421c6410a86351782442237bc4db07091b1616a92e28a473adc1b582d5014602440318ee51eaa0e149328f5b25de39cc78184e109b6215c43185230dee1b1418182bf1055148e3b3806100c63c640e28eeb08c21cb420c834d0a4621147a9831d10d93c0e01d806100c63c640e28eeb1eaa015c2df87390df211840908c650c3a187c6788d4d1ea601fc77fc3291d1539ce0318e729dcb0dac7724efb83223c3277ac0611e3606f409e8eef013e3c0438c8c65042a18747a291df16e605f42598f649dcb0bcc3698f4b004a2f147868f3303563d1436a8f288da7028c048838524ca3b940308f171ea212cc0e283510a8602840128ef51e920a7436984e909da068c7924ef59e5a028401283291d1206840d68f249dcb150c19283311dca01847898e7f00c2028401281a1035a3c42772c0571dca3bd479a8f031ec23a540de812100e60d24776c03723dd3b9602b83511dca3bfc7768f311d1a048403680371e453b9625981c506a2028402b802500e60a7436984e909da068c7728e811e423bec01b81211e47019464486f09d6f0dac05180a10122018c03080251d6e3cfc79d8f15070a0bcc2a18f39064a499479e8f4106920a740e284b30da613a427681a31e45405616a92ee9d6f0dac16a80a30122018c0308eb701f21e241f590eb1f6241cc87a901105e604841c290e10b7e155c192872f21fa42c4879913f06a212cc14e92a317660b8275bceb71fc70b541fa4f4380c6018402b82f3007a41b47d5900d038a0484032861d0c3e33c46a690e7065201fc7644f27a1d23bc617990de9d6f0dac9698061004e008c00c8025075a30041798eb71a2643dc8388faf201e437c1e283bf02420b2c5e2849509464104778858a9d6f0bcc96980a301220e149308eb71e4d2f16013801917893c9e0518091070a0bcc1d6802700324b64030805720d63ea4805926502424394856806506a207142598c8924223b1e951800f05c13ade01b803b1d6e342c763855d0222178a75bc02700320b2c19884a71d6d30061d692d300c643a47d5900d18023f8c05d871b22d6188c0328037007a3b2419890dc980304340518091070a018c6868c2c86d74b4c16a806300c2009c0118019004a30041b58d0d1c7a41b47d590ed06024ae487583f505960eb41e283bf201a125425184a70242162c81f8ef18076319409e861d0c3e32a430780eb02c608540fb81f49ce70644785436ba5ca0dac16a83f50602028c04f84491ce50dae1d692e505fa30041b58063004e006485492ab1de20b2c7934ef19de20eb417e80631e4f4b0c7df803901663c9c80c4ef186020eb4969806300c203cc7788f8f1ff23c6401c80b31e4f2eb438d4ef1894e128c2c7849500c6008c0128f271de23f3c7c18039078a0efc09e8c650b16187c307816303ee3ed411281f49e4f163c1d6901500c63c9c30e8c6522fa3c2a793c06300ae009465480e7001602cc37d8f4303821b54793501580c6008c0128087024240547f7902b078a0efc658858b042a09cc12581f4a5e716542f252f1863a13f2854d2e505fa0c04600836b25560eb40318027003203bc88e90290596018c7e68061210a0094253905518ca1874654871b00161cb488481c10daa42a2977c3eb07ca20aa976c3ad07e94bae2068446a5cb) (q (ReplayFast.packedGroup 6 0x307c14e80bc894312842c888468943008c00c80e0892719445e183c5a57e178a1dfc4ad0206134c40e8e411b8e379c09085c901de2f6433684650046006495f80e107f6178c1018435078a0efc2c584a100c2384405180a1004e0094285915b0926068c73484ab1c460d240e0928e903b134c40e81029aa31d0c2dc481d80c638f407780a1013e008c00c8e4b01c208dc124827889a712b408180bf09a60bcc17e82b700d2018c40e846308d243b46a880ef257e1dcc2f182bf1db52076031802300323c9c7e580ef01c2409c10581211b26414a269c069095a040c05f806300c2015c013801909a6118c232881d1d9e03bc77982cb094a163c2f1810d1dea43a47d78fe520e201bc05d8bc5208200ec09e8c650c3a32a42fd82cf0e353bd603182f71f5604845e28d93207d3b3e25680bf0206134c232846300d2018c01380191d9e2f5c779d2b921bd3b3e08184ad017e134c23184651d9e207276dc5110ef53b3e03480630046006495f80e10b22082c2f184a51a7e0bdc7df8c01209934fe7e0904f180304846c9481d80d2018c01380190dee207416580ef0f41207680782f720191bde80c82f72039134e0348063004e006437b84d3204220745ebc7a105952076077901289a711a426947a18a22148a37bc0630046006437b90ed1f9e03bc09080e10416364c82b46f785ee1bdc23480690142008c00c80250f4234fc87180ef257e03842f1820b0666142c8288edb034606c40d790948f4301a4013801905961444198852301de30f476746f7a2423f5c0908bc51b26416a269d03105ee40aa258d0df08c6438a256c103017e0b5442784ad09620f5c26988490b2e16e4398868f0dc21bdc17983ff07ae20741d5856b03fa03743d046f785aa12c408192e3017e0b5442784d3109212c41eb85970b721cbc89f84ad00c2381c25985e489a712c41eb80bf05aa213c0318061004e006426983f5059616bc25184d10ac7144c8d644d3820612b425884d3014602442b18e3b05de1bdc72048478412178a362c0a301221bda2b1c4b105aa4b8c08144d3804e006432182f70146024403184db070a1b1479344b1895a02fc16a884f01460244030881d07d212c470985631cba0bbc15f8e6f09a6211a2b1c0bf05aa213c40e83e9056e16fc398872f0dc244fc1d585630bd1134e1c2926509a644cc42444b1817e0b54427881d07d212b417b84b1004e006416580a3012201842708385109a42342df873709ae185442484b30a8d12c617982f701460244030911f20fa12c45eb8384895b02fc16a884f0206028c0488063095a20741f48c011cca447417e82bf224e39cc4234c0185aa018c1fa83ff01de38f495c8c00895b02fc08184ad05aa213c05180a100c6009c00c881d05960fa477984e109ae213486185450a7e44aa779c02700320b2c3ae806300c2015c97183f51c7a41b47d583ad201a04845e2903f18ca187427084d71952213442480eb06da05e2256c0bf0206009c00c82cb0146024416a84ad1ce713841c244ad909e018c87492e3095a449a6d6c06300c242149669082876b415418090528207040c0318da5076a3d549618eeb017e3bf40908bc51b263c2a6d5c773086a126e20d8776876b018c0818da51eb2126c2318f5701e60bfc7a383b50eea36861ed8772876b10d41da449b817e040c1b480a301220b54427838509c2136c4238849093612b61f4881c89370b5442785970b721cdc3638303057e2072081c10305e602fc24d86d309592f5e25984db109112b617b8f3f0ef23bec1298ef51e65126e08182f305f20bdc05f849b095a2f5c7778f4b1e0204845e28f0d1b2730a46324bd788c63d340798bd725653596198811a97af009c00c864389ae0b2a256cf631e9e0cc461e8e928937018402b849b1ece3d8c78e8ef31e9e0fbc5e283251e1e31943a88c4b1ebe00ec09e861f25ba0a7477c80bb0bfd126e1d6843509363bbc7a58bc51e1a4b747808ef7017631948ea871a8937118c7a683b586624b7408941039b5a0ed424d82d507da36ac17a82f110ae36a40818da2893702fc6d683b50936190c3ae83ad1b22028404f805710ae12b46d483431b2a35948dc8da08c870fbc07944ad875a1b246ca449b89360bd41788da91b46215c3bc810380ae10d41928bc51b2a369c6cb833125ba01cc1a48d710206364a24dc3ad1b222eac6cf86431b56126c21a846308ca36546d4812125860d0c42b84a525ba178c6c9806f01762ff46d0821525ad126e1ff8daa876b36b425683b505aa4b1c1fe8daa876b01846cc8d911b3e365409084b51b56118c6d492c306860bbc2e48bd705ae0ed41dc849b10ae39cc75bc06d00e635c41958da690af01846cc81bd1b39126e6d58d9f0b9201846cc813d0292051c6cb86fd0e5e129c24d85b910ad39ce090873e828f05240a3856c97af01846cc8d9100ae1d64522c8390543450c14fc4b3038a484490682e100260a8414f8bfd0432085c431c5b90f2f15b439744b587661dd2256c0611b3236b46c88bab1b3e190c0318027003203cc1eb8fe308c611941f98da925860bbc16584a50946178c25a8daf096612b426885b125ae368225ac0f308c636a4961802700320b2c17783f307ae364425a82d709ae12b225ac513228620e2256c863104220cc1da83b90756185c2dc40bf889a0dac25682d5096a) (ReplayFast.packedGroup 6 0x499473a913310664b1414f8838900702fc20f80630ffa200c7328dc9069e04a41db8c290bb211ba614c22317ba19c43ac80611c2637240318e6500ae178c2e28a449007200c05f485f8be611ba401c41f0446018c4018dc3076211bc050809f00c617dc6e787749007107c11183af08de171441c83e9102d1fce1b480a109260cbc0c883310fe6178c8eb8c8b0ca11fce2e285f710721fcc89d91e524891ff62ed846e8f93028c0488385105e150c1f592c110711b0e2fb846e89a7115c6f344ad9b86378c1d88457105d0efe71e8dbd1c8603e425a42099f560ec4104436d883e088c17c8fb1076e082607c877482c7018c269816305f20bdc87a4163a1d60c048744103883e088c6f48e6f1b9211641db882e81db12cc94f40bf877e12b4076836d08e612b407683bf02c61b0c17c82f300c202fc80f90e11f8641f46618719042a4b5c88140bf820612b407683bf02c60be436180bf1f4a044475280a1004a06840d68f9c817f03b41df816305f202fc10490b1200e06440908d932079082607683bf02c60be405f8061041241cc7fe81910242364c81b479198520192104c325095a0df410487e28947494c24f4209877e058c17c80ed0206028c050809f004a128c95f80f9041209a40d08c9f09ae138c121853b100609c43c8885f096644623c8c1d90f221f243fe925b23411b0e17982f91c4a0db471186c29c4b124c69e4e2385f20bcc03480a1004a178c1978cc30a160ccc0d18ed9035a429a361c2f905e60bdc0348d67223e12942f14163895a03b41df836d02c611ca233c1c12435058e1df80ed00c6119c05f8163223a00f403280631f9a40a40908c2882c703b403184671f9a0efc8148061210a43ac1b482b703220c0c82a86c30dfe1a3c0b190c288cf12b408180ed077e0db4034806305fe119c86e80f909ed119e25680ed25020efc17f84ad01da0db405f806308ce406466380631f7e048469b806120f201a438c821521fe1fbc13e8285026e178c33083331912323c76b47ef8142027c1384467895a03b41df836d00d2124c0c8832f0662178c2338269004e006416587ef07d2138c40147ef8fde0764413480390de07644014e0180c6018481a81b11d75119e0318ec1207600dc3a28c6486db018c1b687431c02119c8624e0180c6430418090c28e870bdc17c90cb08ce43221b6c06106da0bdc17982f90e8637d487d91232262064482e833103623b826fac5f70142027c233902f1faa1c6410a827922211d0e847846721190db603180610e860db484384671b591d0e87590ed0602119c874436d86da018c3a1819120a91d0e18085ef0bee028404f80630e8609e433f82430f110db60de8e010bde17dc050809f00c60db47119029060237d2711c1bd0e321cb43b392452282463a700c0631f9a3f3c18084671f950db60de836d0bee028404f80631beb1d0c6f8c279108f08546584743a20e119c885436d8bde17cc1a3836d228621ba1dfc0ed095a0efc269884708e617dc2f7874300c6028404f8dcf9c9635de1218278908f134c4238e6f068606446ff847300c2384c09e8dc90142027c02b85f70be617bc6f48e35024206f47288279042a05ec6519211183f1d9c3b28bd78a8a46b2423c4d30142027c17a84730bee17bc3a1824304f2393a3a1c7890cff1d0c92244d380c638f472182f51c810efe25680ed077e018c23384d31c7a36f472180f9096a497c3c483e90ee5134e256810301da0efc42384d303222f5c60f8dff1c6a19fc8ac81b10222362a33fc0a1004a142c19981a30cfe362a60fc103095a03b41df84d317ae064423388470142018c0128c1f1c5e35dc2f1850b0666068c33f8d849aef018c7178c4d8222207260fc2f11bf238b460f9159036204446c14c1f814200942858333034619fc6c14bd780c62f745e882f1179d211e051809f00c616042bb85cf07a2112a269c493065e0cc425680ed077e0644269881d0ca245641428e2a903b028401281a10cfe35dc0d58d7a900348cc8c444d3865e12b4192819106620df426947e3804e0064165467f835a06c46f844d3814602840138019004a0b2c0d08c7b0c66134c6be8df30cdb06bc70c44d38142027c13b84d310d21f8c0cc8e1a89a707643e488010332145c7134493804e00642c782ca877f088c733846f0bee17cc3f9883503b238da076c4ad0206134c076846308d238dc33f8be10142009424985e3022236340d083be89270284012850b0666068c6c683bf835a3892076c4d3095a040c0308057103a0efc33f8e711c8a38546e582ef068603bc2e48e5f094a06441fd85231c020eb42fb813d25be37ac0908e37037a05ec3378ca322d6484400580ec877f040c25684d3103a018423283bf05de124c07783131c0e36f45e38e3b1bba12942f1810d1b9e02ec89482ef1c764abc0308e07178a37d409e8dbd02420d0c28d82d70e7d124e01380190cda124c1898bd71c7519b60308027003219245eb8e0a89ef12942914493892613dc291864b989a06a227bc001068612946e08de10b9204843254493892612946e08de1024217241a184f71c3a01c4325c5110a1e4ba227bc0a1004a068c283850909ee4ba40398e588927028401285230b9a068c2e484930c95128601180190b220382249c493028a01c41a183d70146027c0138023094219148ae86692356))))) (q (q (q (ReplayFast.packedGroup 6 0x10cc35a81308c2317cc03880730ece1d943ab85bf08361cc43ad870f1ade35243b1436d8542002c09d810301de02fc2e492e307f60eb4226834f06da048c1da813508021974376843286db02fc15081030276002c077841f0b924b8c1fd83ad06da0bdc1a7806300c23df494c90050252205a1d7c123026904ee05f82a10206002c30887e3069e0adc1eb85c9027636a475b830906fa1b1c39b85bf10de0ebc5e28d968277002c05f82a10c221ff41db8129069e018409d87e906620cac40d8f1a8fd3018402b8e8f1cfe3a0c1928e8d00e612b209dc34f0ffa04a41db806100ae01b43f48325032220847898f07027631940bc92a4904301b40308057095a06c4782413b80ae3cc47838725027631923feceef066239dc77381b103223b8a3f1c61105420adc05f87e3076e36443698eee8fc7184405f82a1069e002c15b80610fc61b4c7778f1b02521ff4747832b10373d747998073102f015c25647fd856e1b4c3f4cf3303623bea3f1c34f1b52364475b83250252369c0308d9900ae49946d78d9d241e48343784611817e0a841a782f70fc6184422c8d948c233adc2538d9710ae36440948057075e11563088374875f01846cc813d10ae3644094873f0a86028c05084ab0a3214fc6d742a18016040c05f8063075e0a847aa845508b23bf222ac0631b4a1f0c2e48eeb02520d140308f1900ae11549088ced19461b7c3f483750a86139c255819102fa04f478547e9894e3c2c3968efc8fb31cb478547c380c2018c78c81bd1e5d1156031806d00e63a2c1958f528543018c32c800b056e040c1eb80bf083e028c050809f01de13dc15085c70bee17cc1fd845518961f6c6b7840f04ee14f41ea85930b5e16cc01280a103461f0c2df886f0fd2219443647c38e621cdc34f86e10e0e1f0c3ec856708fe0eac41247d9896e185c29088688f871f6442d87c30f37066489c44558016040c07780bf083e018c32c84f70b8e0fec15085f3056e0f5c22a8841108a206c2ca85bb0e621cdc370870707560e1c2b383d50b5e20ec30bc519096d170e30b85be89a7018c2c2857907a91156081800b00c6196407784f70b8e115420d882a88ab040c00580630cb2009c00c82a101de13dc2f982cb0b2a16ec20d872f104e44fc26b8821077f14648ff43b589361dca1d7c0630cb2002c08180bf075e11a41da80ef09ed0ed60318efd00c636947758129089a0cc4745803718dd0ebe03186590016040c05f832505423bac7a981290696018c32c82a106623a2c2e480631b4a01b477580611e32015c1fa83ad095a3cba150c0ef25c6171c27b400b80c6002c19882a11d92018c61e8e3c85430a84005802700320c94165832f0626124c08180bf083e0ebc234836d0bc60b5c1db810d1f5a3da420a840909ae20ea1d7c0a3012239ca1b6c325065e124c23485e309ee04341f78415102e106c41642a180160cc47428bc51e1206c4795400b817e018402b83af069e0a847208faf20e204a41db8bc52082403c01d80650c3a182465480eb0e36002c009817905c10a8605f83af069e0064081841f00c6018401182f71b3e381c6de92af178a04a41db8ddd08b20a8423885db0b860ed407083fb06da08321dac3d700ae0fbc52242a1862636f41db8129255e0184703834f07ae015c41783b509ee0fc415043b59b7a018470383d700ae170c150c2a1109d0ebe05f806321d2403422c80631c7a3bd4806436d8b1215f41ea420985f20bc471d41638b3216f2081c0bf083e088c030820902c60db41da834f075e38d46e48e13037a0edc3ac8191252a37fc8e2813d02f6085472881030f9211aa1d7c3b5083e088c17a83af08da134c41743b580c6107c1118e631cca370c22a83b108da20ba1b6c163083e088c031836d076a0c047e583b10eea096441c846d07d620ba1dac0631b5a107c89390c31f9a0d140de8191076a11b481484590eba1cb21b6c41f0446018417c82f7211a3f5440190c884130efc104879b05e60be41b687f390663e921b6c0bf0f360efc034820906da0bcc17c8c29076e0be41798e2500d2107c11187fd185a20d43f98803198530a6712841f044601847c9907d0ffa0edc614479b817e0efc104836d00d2107c111806300c21e6c8428f8f197e0bfc1d887fd20f230a66168c288f3702fc1df820900c6015c3cd8fcd1f420bfc0de8fbf03223e0c7bd83250076048c7e48065241218723cdc0bf077e08241b68069083e088c031879b198e430c67a87fd065e0ec42f1855d18531fcc41a479b837a0efc05f812904120db420f82230c9a085410c821718520ec43ba8259049e20e48cd879a9853018c884846f0f93028404f85f704f10db6034841f0446028c050809f0122018c030838506da1f248618d4f1f9a421461690290e32085496a91088f93499420f822306da1f24614834f083e088c0308f9321223ff41db8191037e1d64396903698530bcc20f8223100620ce7e1819106623e1c0d88ea490070d3c02b8129076e1d6425647c985e6401c0c88ee4895b06f437d851b0c3a000c032436da58e1f241ef83e304b2213a104c3bf00c602fc104836d21d5082603180bf083e088c17c8208877f02fc20f822300c60efc05f841f0446200c41984ad075e1f22256c063095920ce20f822300c639946e4834f02520edc3ac80611c2637240318e6500ae) (ReplayFast.packedGroup 6 0xf8c16a884e80830eb403192c707ee3992005c063017e040c14f80410dda002c189854d1b490c4e2a68d911b2a0edc364400b8146010404886ed070a0a7c00580bf00c6018402b8313178e367c71e8e071b7a38ec1a78129076e0a54932926f1c5212cc170923f0cda35fc0888c2c8ddb0a7c00580630dda38f471d82ef1c811bb6005829f0e2601042a681028d8b018c328cde11bce0bbc6f1463185de38421c6ce2d05de38ca020c29f0016040c05f8063071a01043188de31bc2376c3768d950b9211a436286510ab6178c0c88c4c8ab706f46d98757069e107c02b85e10ab60c9c2558de50d7e1c92376c2ef1bcd19b603681bd19d918c6020829f1bb901061c6829f0016040c05f806300820c4c5e38d9f1c7a38ec17782951c8218ec3188d7f02220ed2318c631008601fa31dc0631c7a36f41db834f0146028491f82e1095612cc3368e4680830a7c0058103017e018c32880411b4a03bc95f80630c76361432c841f0dda11a402485e28ddb11c42ec833c8c77018c32c841f0142027c08883b508e217dc13b8e4a876b11a431d40498142018c012850b0346387c0d68e2e808302fc20f829f0092176423883b5066601046b843b5820603bc14f80bf076a17241fd8023083e01242ec8471013e0ccc1938117189646a2369c05719da06f43694611869e107c91f82e10956156a024c0bf0d8a040c005829f076a19442f184690b8e0edc02445c79b8202f61778dc680931bb405f841f09a6002c14f81030ca21b141c683b50bc611a4389802301de0064070820b095217cc2e3834f02460f5c19e8611066e1d6c72d92971bfa38cc09e804901791d6e17792e88ddb002c14f81030ca202fc36283b50bc611a43768713a58636a2376c0ef0ee91b1620f80a3013e018c01380230b0215dc2e7864522ba46ac1ea83b70e2620b2328c023003216445d580ef01c1010608185c900da040c005829f071a02fc09184a1069e0f5c3288da301de06446fc8e2d027a010495082d10179194605f8103053e0e340c882ef00da048c1da84a1076e0d3c20f80a1004a1b145e186511c6637cc234813d0bc6156c28584ab03461cfc369c1c11c311b1614a82ef00da0d3c09180a30142015c0de8ced247e0b8425584b3036237f4701866d8aae14fa2adc5d30bb217742388c2d23c112866b983c5832236d40d88dba876b06441da80a1004a04446cb8d9d034206ac6cd43b5903a02840128df31afa0684336438d853e002c081806300c238347038d991c1603bc1778e1108d24afc1b6c061177619242f18191066637bc70281b11af10a7e081806300c201a414f836d05fa0e348368f19210632fc0778c8508d20ed42f181910666380483243b580c2018c0c88111206a3aec0d89064871b0db401e829f020602fc1c683b50942113423483c502461e42291c44d0f210f1603480631dfa403463b80ef0789128614f81030942148c0318efd0a9b03bc6424523853e018c80644a1876a0e341b6803d053e040c05f8063094249947a190ee8943048c031805709421f0c9328f5b06a6019430e92090df63d4c0368efe894301a407792e30b8e148a1dac36d05fa0a7c08180bf083e018c8748f5501de172486083ff00c63f2c050809f204e11c438c85f7042a09e4883438d86da0bf414f80bf076a12841c68145027a028403180250322142c0d190388943018c7758f55064e1f0c7a98efd00e60d2c0c887d8876b0db401e82fd053e002c05f80a100c6015c0128f271f560c9c09490e70a1601cc1a581a3213207048f7438d82061724077836d007a0a7c1eb80bf0142018c01283b50ab60c9c288850b0346139c1c684ab09423e8484990bf025207041a5873e894306f40be91df0c3a01921dac5d9083e11c41ff438d8ece1d7c2df87310a161c3c683876286db0a7c0058103017e018c86e8f4706da0e3403190dd0b92446c7a380ef07ae107c3c484710be61e145eb90b6871b018c88d80ef0dee11643bc436d80160a7c031810306d243747a380ef07ae0c0c2e486c70f120a8639b85be853f0bdc17980bf069e002c081806300c2015c1da8129076e0a84793906b053e499493790ad09663b1c256429f80c241ac1db8129069e0f5c02b837d071a0fbc1f988350eb2200c41c829f0b7e47942a642a1817e040c00582f305ee0ed403082a101de3c5c25083ef10063cb2150c10300160bcc17b836d190a0df41508f4a89431b4c7a5436d817e040c00582f305ee0ed41db834f014602441c683851e96002c17982f7017e040c1da83b7083e1dd4269806909420db21c6c77502520f5c22683ed0f121dcc2df87310dc20eac1c6838b01ce13de21986a70c9d128625083d70b921b142e18788876b01a41eb841f014602447d48c351f823ba42e480ef0f120ed41c285bf08d21cc437084f70d8b03bc1eb8023003203841fd87730406134c2d783ab070e162a27bc7a109cd0ed607780611f1a0df42ab8fc709661b143bf436d8b92139c0c8917285430bdc179800b21be008c00c844d01c2082c69f901c827706f425987610e7d002e0058103017e107c031813b01de17241fd82a10b0215dc1ea42a18016040c09d80ef017e17241fd92e305420d3c1eb84f70bee17cc308836d0dda0ed23abc123025236ca376c3ad089a107c05180a1013e015c2008d6f04ee14f466c8cd50d6b)) (q (ReplayFast.packedGroup 6 0x1848478ee1225e01b414e8c230c3a484c0c8905c843301040bb82830432107c1db822309621dd210cc2830016033416a82188507002c024804105e60be40598061050641f4611861d195214ac33f42838146024414192db07090a0e024804105ee0bcc17c817700c6447c14183d3083e2f141dc85bf0e721cec37c86b105710ee63bc8061211a009c00c82cb04a6090c26b876b10910a0e020804905ee0be4179911f004e006414182d7076e0ee42dc87390e761be43588bc505960ae426b884885731edc23042838016033407987748093010414182f105ea0ae472d800b009212d40138019255112d6066821880930a0c00580cd07d2012215cc00b05060ae402044b184b220e215cc3b305e202cc066806301e61dd41e9841f096a10d42588de10242039c8fe8661057112c619892dd096112d63bc82d507d61e22258c0cd02250ae63b983e502690a0e00580b3008237a4090828306860b4c1a48e6f01ce39ac32383251a9a3974023807f0652362a141c00b019a03cc3a88de9008204840308e130166028c04f80571c6a06f4098851b0cc60eb41db8e670a9a1122104c57b0b1208d20bbc28302ee39040208343001636f4066805701e237743a8812106d6303c03091291c0d05de14180611c0e010400580cd02ee082471d8e43052a0ae4327916b01e237743a884b108c618ec72244b19b7a048402080611c0e018c02b9265225249bc1a8813085730a0c02081770412390c0058dbd016603340788ddd0242039c1d683b705720b541fe417780160a0c6de80611c0e010402b83311afe0c9471f8349053a3774072c03f00da02cc090807f0c5a18a48fe86030df605dc07242b9850636f4020800b019a03c425a87751c860edc2318e448507002c01c806505061874654861f001600e402082f9019a018402b80f10ea2188425890111f6241cc1928323024202cc8798349053a0ae2310c00b019a03c43a8861d1952187c02082f70072018402b900f1f5e41c419181210166039c16782d305730ae42ff44b18016033407892ad0c46198c226846309623dd41d78fb28963002c06680f10ea218746548041016612c4809852b82520edc07344b1801602cc30e8ca90c3e00e4020806100ae1c6c1918121059e0edc16985ff20ea0ae60bb86fa85071874654804105ee0bcc17c800b21c23ea405982830962402c1db871a85070104179806120d60bdc86f861d0d96477c05180a10122018c012838524ca150c93790ad06a212cc0df921b0a56481c84b4139807208ca05fc1d90505010603180bf2006002c03180bf201a01040318f7b016601847fc8c230c3a187c8e78d4d0072035409c90270c42406415c807f1d5e06447f7921300e60ca4812462180c60cc403f8eae8273018c050802506d20bf437b8bc51fde06ac0d08ffe817f002c020806300c2188405f808902423e3c7e58fa106d6308c31186270cc61b7c09c81d906e902fe020800b0072018c03086eb21d2420c7e580b3184618743c88ca9089a1c6c1d680bf0206449a375c041001600e43c8836b889a0daa31ac1210c69040e08183f68d13103419c465982421e42310c0a1013e018c31081211f563ed432c866d850a09da32cc6210242018c0918fcf1872002c32c80cd0cda4564199811a8cdb018c61c86590c4b028c04892bc8c430104005866d0c42189434486c88dcf01fc90a8c228d93033408d4689814602441c2806300ae0cc419486890b1a30e469b8d4705fe01cc6a783f50aae0eb467a8d55069a12b2344c0630cb230b2312c0a301220e14031865900c232fc61646218146024433683850082002c03180610c421894836906503223802312c5430072028404f806300ae019430e861f0c4a32a46a6868900fe3a847608323037a076c10a8bc11da1188605180910cda0e14020800b0072006401283310652019430e86230cc604cc310826b09c205ca310c03900c6018402b85570d9218848409089037e33c2310c0a1004a043c0d086208d93018c85f80730d91188613e80630dce18847ee46e7837a028404f8063035632c45f190a08d93018c03090651f4242dc81d80b322f6484a336c0410016148e01c85228a9b113409a404180c6002c6e180b30082378c09080e723fa19842a6844d00c6370c2e2c121026915360318dc3001601046f181210166039c8fe86610c8e1534731813506d711641b5454d9a9a018c6e180b300c238340508057004a05246c283310652395c7308047052e0c4c0d08e1e862701c40a285fe829300fc03f404981e61dca020c00b00c638f406680410092052473283e308e6171410cc0f30f1105260a48063075a309c71e414987ae01041f981490016018c0208de31b8604842268057026a19848fe8323042a1f2472541498016018c71e8041089a378c024831317a2196423885e3083e129472b800b008e018c6e181210082113405980611c1a015c09a86610c8247f406a832307120ae410b821907761b9c37586d10e7205242df87670c050c4e0318dc30242028404f8057026a19848fe8323042a4b5472540498016018c02080cd009239940798da0853f00fc623404980c60da471e83d70b920c1c36387370b7e1e24121806308d22f4432c8e4b25ae0ed42f180491b09040e12c83f48083018c71e804104b2018c6e180bf25da399205fc3b107be) (ReplayFast.packedGroup 6 0x3794039829d178a375c022813d002e48fc305920f05c20c3c6f684ab09d21502072c049020605da045c06100ae039409c8e110116379a09cc0e5007e02cc03081391bb20484637841d188d04e601f80570116376c6f281bd027204a46f5846305aa0fd41d682330d72483c9328dec8273015c01f806d016608cc09c408b807e01b40598121011601fa072c0b30146027c030805701ca0cc46c38d751af201cc1a4829d024235f40de840702720eb41db863d1b1a0c342318401088503966f38e33024239a41a4807300c238440598057037a101c0a183ad076e15347f1408b8c5a35348fe813901ce022c16780e48433038c1958049064a01a40208027003208640368d891aea0dac3ae83ef05961d6416b84d70ec10866071832b00d205dc10c8ddb1aea06c4258421981c60cac1928069001602cc020806100ae048410c8d891af235f41b581bd0573050c09a4219824201a400580b30082018402b803f029231bc6a6836b027238440de8e3281c701a40248177001602cc020806100ae038c15c831306da048423083290432382c7168d83037a05246a6813884330ca409080b300ae0a5402382d3083e0b5410c808b06a204e46a6807f24ca363a10cc329024201842ad8d791afa06f410c455b8242018402b80e5043238140df92651c2d0b4e023829500c2015c2ad83b705a636340728e148ab70484059806101ce191c6a6807f1af235f46c681bd069e101a25ac3d507e9118615c836d0166113423184b5052a011c090832908c20d3c6378d8c88c3018402b84611c0a03946be4461824202cc0308c6f1af211846c644b5824201847058e2d1cbe06f41db834f0a350db61b68bb5096a0a14050809f04ed12d6193802701464574048832325790db6724829506da0d441a78e551ca6118c93243138082012403480e3057205dc00583131c9a0d2414e8e4906db0db46ef44b18322375a1b6ce2b008e018470481210166015c0de92110c0604f40c88df686270104024806901c60ae400580b30142018402b802506da37947078e591c62048414a8047037a04e418981a11c410db60bb80a1013e0db41428d76880f048428d436d808205dc1c6804900d2038c15c800b080e0db4930833a86db0e3415c846308d20fcc1b68121025237aa1b6c4b10bc6028403080250a16068c1b68dd91bb6156c6f5436d86da0a741a4805701ca1b4c6c683b70c2112c62ee833a880f0d240598061080e118c1da8be117762f0c230c129076e06f428d4407814602441c284610242101c0308c2d177606f45e14461976a30b2203c3490a360eb41db8fe2871b028404f922703510ae6051802700e60ae48ae866885730e3415c807301460244194833317aa178c1da855d07090e3615c807300da028c0488ba70c7e361c6168327070a0c8e23485e2857301b403880a1004a0ae40d08d7a857301bc039810f0652375209cc647027246d2071c04100d20e340bb800b0572038c0de86c504a6048405980570ea6050c09942b980d201041c681770d8a09f407181bd0242002c15c82ef06d6392409a81210166015c330814323fa01c403783231c3a374c1dcc2151a350ae6727827d0142027c6bb421981664bb428d41438cc219748fe86fb02730b4c07340e380c218c470540698092010400582f301c6050c09c83312002018403483311fee31d405980a30122015c61181bd0c3a32a4295902108c60e149328329185a408c80d810f19e204947ed4139828605dc03081391d5606447f581b11fe504e60a180e302ee01040058219064a00e40598c230c3a04e4758819100e60a749098ea88273308c09c861e8433050c02082f3001600e40bb80b300ae3ab410c81911fd9050e071804105e6002c02480570286003415c8039175a02cc295871b05aa4bb215cc121007202cc2268463057231bc5d6852b1d850a0e09080b30d820a0a15cc331175a0a0e29590bc8287038c02082f3001600e402480b302ee0184141846307de0fcc0a18bad0a560cc483f41438092118c2268121001602cc0208061028641fc360852a82870124231844d02420f5c00580b30082018402b832505722f146378ebd1d7e3ad41a4829d076e14ac41c86470c9e16fc31e85ff247e1cc4186814302821c9420385970da10ae603680731d79038e020800b009205dc07182830445003609080b3184606f430e8c891952477c38d82d705a60032141c5c9007202cc032861d19524bb438d421980da0862111c2f305ee00e4059806300c2015c37b8ffb04463acc03681911fe2086609e821918ca0b3c8c14223844606447f8422380c23fec01c8057027a0cac8168073053a460c6114219827a01b4632861d1952477c90980e705a2021c0be40e3889a0bdc07180390cb24012071c253032202cc01c80650c3a32a48ef844d00c6018407186592531038e17b81bd01c61fbc10a871919623fc2071c2f7202e411c38d813d05ae05f2024c00b019a03cc10c804100920bdc17c80e300c24234111913108e6010417b82f91bea1d0a071c2190016012402080b3019a03cc111828301c636ac3ba40e380820b4c16b82190016012406680f30ea20be4030805705723ff48038c23037a18748ef86fb01c6060215cc44d00721962141c04105f20bcc891832506620a0a111c41f076e088c3ba42838082002c01c82f902ee))) (q (q (ReplayFast.packedGroup 6 0x37411c425784ae48721b5c4f90dc5071e0e386b686ab0c4c3eb415189660542189c06f00e2343a169c36705a3072c05542b98966134438a428786c60f0c673428582c206da141c7330b7509c620f867e84671e7c20d87988447341c3d6421998be00040078cce840f007401882ca82ef0d840e584fb0a750546333860c828f0f741c483bc8287146428b8b04827716cc11840ed8192102a072c48d0069038e2ca80e281470a8c35d40918bea157a043c4c3253501a60a886d680af032420791a880930d7c97540418a16123c18d84fc807f14dc0548538804f165c23b927d0b75005e3cb85ba801b12cc94e400b801600340208177002e0be417b8fd505e61fca012c5db0235005e6e482f505e2371c6e083310941002e0068041004e00940058db305e604ec32280a301224af417b8f7c80170094013800d0082002c030804900720bcc17b813b002e00fc7c886e71d45005e179813b0c8a028c04892bd05ee028c04f806100ae005c7c8832b1fa23e8c0398349053a06f4611861d0d661bec18681230802111c7eb40498016012401286c8809300340308db7175e05dc0208027004a01246e385c9002e19146dd81bd06d6213c1a183350bc601a442681d90fee0a1c6df40698eba015c2a184550eae19fa024cbaf007f19143124025804e00340bb80410016028c04f8061004a0adc17985c71b6e36cc9328dbb1b9a06f41a884a1021e0ca46d88dc5016a047c00484090802111c6e5402582ee009c0068041001602840308057004a01246db8db300d237040438dc706620c946b98dc5007e0d2414e807f0c521acc186830f080213a496e8db1243207040d18db8810f00340308db702ee01040058343032236d4022813d1b7606f4072404980720bdc02481911f0a319430e8fa323be01847c8813d037a05f416881b11d46043c7b6806f016a484a024c04906620644932808700720184032861d0c3e477c6a6807f1d3603b475340878072018474c86e71efd012605080611f1a49947cf8fc7037a308c259861d23be486c94f8f990d9a3e02013c00d02ee0104005802700920bcc043813b0072118c234844d0c8a178c1da832f1ef23f1474f812318dd04ee2498c34810f118c050809f00c204ec043814302463eec7ca8191050a09c44238f888287021c050809f00c23dc40c88f6f1eee0a146f8413b85e6148c7bc83311d2e3dcc0c881b11edd01260138463001a19140bb804100162ebc6e5875700920c8c0a1813b1ae5050e1a78331021e37041948db1052a371405a8409061a35ac080413b801a0f140bb404986661282013c00d0082005c252800d004e010400b84930c8a371c0bb85c9001636ec0308db7032236d409e80490bc601140de834301cb03940d88d7281cb01a402b810f1b620cac05a8dc51b660a7408f860080d302840128071034236e2024c34300c236dc1eb85f308ca372c3ab80490956307c950404980c236dc05180a10a7e04ec6e640278082003400b800b0142009401c82f7178a3e14632861d0c3e1acc6a6807f1d460cac7d18fd103560d2414e830f240e3e6a00bc5c705e60bdc7e0400d8082018c00b802705e6012437b8041004e0bcc17b80170092018483d800b00ae003485c404980d201240bb8c8500d2002c013875100820bcc00b804900c2015c226846302860484072907f001a0a0a072c44d0016010403480b3069e0edc295864f0ee61a9c072414380c2015c8108ff702520d3c1db84ad200104e62b9856f07a9009e034804902ee3214034804902ee009c2e48788804f01a402485b707f601a400b800b016601043b9802705de0d0c20d83ad089a1ddc21a8e5f025213dc295402780920f5c03480170b7e1cdc36387310d1e1cbc00587730ea202cc020806100ae0c2414a804707420afc3bd858f0a22165409c86491c220c8c2318026827344fc0a3860722d614ac2f4402789a604e4254401780d201241eb8177056e005c2e48789095e009c0058039009205dc2e48069024202cc1fd83ad2395009e01380190c8601240bb85c9002e0adc03483d70082002c3c492b30efe165c2dc87370d8e0c241ff82230ee60c94625849a827305640bb82070ed1039620d843281c7186c2f2408b807e31ba00bc04902ee1724034800b002e0dac09080b307f60eb460d401781160104034804902ee002c17b8d75065601846ec85c907f60eb400b408b80820bdc5e28dd70362376a034c00b00820124034821901c6022c072807d06d2129419c40e58082002c0bb804900d2038c10c808b071a01840728dd906d601846ec81210166306c03084930146028404f83ad076e3854704844908ca129433685e281cb002c020804900d2038c10c808b0166015c0728de5002e01cc14e8bc505ae375c6ed8045027a06f41aa40e581c60124072800b008205dc034821901160da4252833907e60fbc2268343071a124c1eb80b302720edc0a1823300e601bc7368dd508ca043c2f14233824202cc02b82b882870104005804900d2038c10c808b01ca048422681bd038a07040a186650269050e020844d06861b7c1ba85490e3e19ec0da4139824211343ac88390272039a072c0410016012403480e30432022c1a183d7016603941d683f1002e04841b580e70eba213c09cd1fd0a3619840de81370207184c2df4017868602cc05180a100ae) (ReplayFast.packedGroup 6 0x9821cac5b3072a07cc2c5438f871e109c8ca4da5883e19a26d1c0dd04252aee250826092af255c4ec486d90da2a1c54b83e5157521b643683e907ce29f26d0c87b084e21e210cc05f0431367e08284169b3b09748de85ea9b3728d42138a368187030c062858a9a8b16546a246b78d6e492a6ccc1e103be26726cbd2432489027e04f8277045536561cc8412930b258c20e89849b27107c61b46698cd24bca6c3cd8711bd2e7e5cf83389837306c3a34d918b2a363e1d187b6962f236c1f488ca91a30fa44684ae5962e0fa41ee8ae4962f2b641f18b169b1b29dc1f18a889b170c9c2f14d8987b621e26c3c8cf07b623aa251c4a303f536167e08dc105ee3efa6c1c54508a935fe2ce8b629afb05844c94d7b830608c26bcc2a305d135de1248d349ae707646b94d75883625e2106ccc3041935ce28b91e7232525de20d89768b8f14542e34d6b82c22662327c6ff0c9d35460ec881c9a8b167c2d089e4973f0d7c5cf4d3f812e112a687d1cd10c12c6e1c5838f163533f61bf8379015533c61f08b1293cf279c4e74cd98b5e162c072c48b01c92086334882099ab16546a842a18542126258fc41d163d331e212867e998705940b580349963094c69a4c8b8a1e0cf2642c521167931be5c2841d166d18a6359862885431c0c1504c6182d60842375c6eb0e09279e20d89e68ef7166c3bd4c5f8b72452491c4b6b8a2e1d92596cb6b08362cb262ec1d92569316e0c6823098a3020c08d4c4f8a2e14da626c41d1665311e301834d0d9e0c3261bd18f231a0aca29bc5370e0b11e4278468182c24b240db86810e0925c620e8970963b107458e4857883a215a614c1df184f05849344c2383b244ec5e0cbc104fd307e20e895e8ee310743b84c1b8dfe49da58ec41916392f8e1af84428097045408b804b01c118962cc8624978b025c2244807900e2caa5e0c6150d5d2eb612783bc96e7092c1de4b698726162a5aac51710352cbe28b86c8964307642a44b118a2e16842f24b078a2e076440d4b05902e47948d04aeb81fa045256fc3e707d22312545d1e90b751e8620d841d13cd1de63bc87a0948b166c2cb89d2939b11fc29084f092e31064569495793f20f944e448e38a2e450a2e1c5c3075521be0ef859b043921b64368a8c88c311844a9898507ca258a230c86f08c20fac4a1486f92920fa44ac486d87d629da434c9cf07d226fa432c41d08362a9a431c8fb119e0f9446f485b89664a82423c07500f6023c04e922c908b211c3bb87718832255a312c47f0a2a1dd21efc00b0ee10f6642283d90c4a0f7a42bc4191645213e42283d9105a237a422c857109e211242bcb11165e0f8c56a484f87ba0fa456f484d95aa106c5754849883621da423c77712b1211657d83db16a921060ef801687bf2c6c1ef8adc907723d420d88de9073121c0b384a8906b1c9420e84ae906711fc28a84f0905f0644078482d87c20fac460482b918a0f8c47148278b3616644d44825867602b41c2482383b209fa06ac0d523a204d2410c51725e5207695a85e69037479c92248178a32151a405c36505c913be28b84ef0ac2179a401c803100f107420c8b2090071e4459547ffa59249ac89d47fd82c21d9e2ca87668f8707643e147678ece4912246c5b1091a162a3fbc42708462d523f9d1490b711fa63f4845b089e1fbe14092b1231d1fa689e91e30e5e114c89f918e8fc714843a991c323fd1f664e68419139d184e30985ba8f93144c2af47c382c230da3dbd1f324ed1b363668a8a8f432c9420c8b2e8f2f2c7420c8b268f2b0e245a54791883610745b4478986fa18423c2c05305951dfe290859d0bc91dee0ef88628ef3107420d8b6c8eef106c20e89708eeb0b5c1f185bd0e6e1c1c25b477382c211dc92a82b28ed7058423b859722951da623f85210b8d1d9e398868f03f615a48a54765a56a1b223b1c5b104611d8620e8aba8ebf10745c7475d82c219de33b913c8eb70fa489e469582c211dc0ef869509391d660b082b383be07ea158c2b105651d5e1ee83e716991d4e23f852109dd1d460ac914a8e87002c3dd473981fa1f6a393c52123fd1c96005880a8cef077c33b47138b52134237cc7dd03fa077c4cf46ed814e09e2375c7110e0249da373c00b10291b8e0e4812b04ed1b5e018802101c11b4e01791a88d9b106454646cb8b1a17bc2f146c98b42179a00bc47f0b2e005a362c36908e11ade8c58c3a8d4f49148c38c3a8cdb1f748cc92448cd3148c3a4466787ce0fa457b46658a3246b2141c59505061c42327c71f0a8d19262ce85190bc9191659f8519167118fe28b8521160d18ee28b8521171118c628b8521167518961f083eb15a118861ca858a8c37106c5b246178b1a44da308c5f308e118362c687fe8c0f343c8c5924a8b8f0b5c25b455b8a2e038a0a1c1431615153689f83be8a77145c8d6453980a60cf229bc70b0e96179a291c733248913e6005879489ef0f941f38b0289a70afc8fa44b199fa3522257c00b100d0f661f283e707b22ba2252d23d094346f42f3449b8a422642249c519228511861f283e712a5103e2d091a48817167430b41478b32051a1e2c3490e4d01260968048877b09ac41143a1825e2dca15cc06f0b9a173c0398c5d22e2316c0388c51246a313c8b78c610afe15dc15c438d8a123512076c12d01d90db62f7925e8473)) (q (ReplayFast.packedGroup 6 0x17408e8e87025604bc73d8e771cf246c4749806f1e963a2c7a4813122d61c6c1d680a31d063a240de8f51807a47ba098ce87025e3a4c0958f4b1d163d2473c806f10c639fc02e811d1ea204c27a4c35306963a547a48e8c9ea3218c7a7ce7f1e9b06f47414f4b9d0e04ac73c806f025e3a4c73b88631cfe04741a783b7095a3a0a7a4c2ab010d3d1e73c812b1d0d3d160978e869e873cac7434f41831e39fa79ec1bf1d053cd60e68f271cfd3cce038814525410f9674a8095068e0d441a9834d1d1e3a2c7498e8d07863a441f28667891246ca1f2d171086a457c26c85250cce2c345c783e516813cc61db8e769e5f3a140c58e7c8983483c2608e5d9cba3a32008c01102f93cb615586ba9e57089c7424f2980e24a32793cd711cdf071417b81509cbb0c947444adf9d0606fc17b81511cfe2b7c5a5c18b1d092b7e74182f7068639f401d80670c4e1b7c8f54863831e3a12260c4b3052a0d4417044bd898212f21f5c3eb1cba0bdc88f43eb85de0bcc73743c790c62d2c56f83eb11a90f061e383c10b153c961c88d3a9e4716cc1e74efd9dfa359a790c12522d6195c33180e7249e040278fc04d05bd3c7628d86bd0027004c16c4f1b922e05844f8471389121c4a78cc01f1e2f00cc1654dbda27a461c89c41b3836606646de8678908f144442345058bea356a04ec09d013601ec03c85049e2718f41864f11806600c40fa4437862a10dc2084f0f80f201ec3194f0d8bae0fbc2394f0b86c2301a784c86109720564783c17503253c1617b8c9a9e07163c2c6818709cd3c0626884e69dff02cc09480e69dfb0bdc6a74efb8b363be691982b29def15a40fd4ed7874a3b5c2c888771dae163446f858f0ffa235a77ad1cd092d3bce0b092ca9ddf0bfc1808d389dd707140de8d049dd304f4773c1bd02f93b966a681489dc7013408d4ee183222f1a76dc1890325153623b854c9db33b6469b82f9179d3b6617882ff17a13b5e1eb80cd01e52b662cd8ad8970b2cdc27b8b849d930fa47644ecf95ea13dc56b4ecd8d3e48f2764c3eb164d0b7e2c782de9d8f221c0b089029d8716c411a4ec183c206641314ebf891213fa545c47f0a2a2a2a75ec3c30d153aee1358cac9b6336c401a4eb786ce0d7c66b4eb580b2016c02f8dc29d63173c2f140d58166048406a47f3a4f20fa43f94ea786ce3a9a062c0c1018a104a756c23719593aae1be83368a5b14b466b415186a20542754c35705d5181630291389d4f074429e4ea5a42e068232cc0370cb13a8e2538e969d43485c36a4d1f8616104232fcd1f0cbd02360df808c9d3f00cc01881f516e93a6e255813d02f91cfe2f78472851f0d74155828e802b003c00a873e9c7b142471e422180b601741104cb184d232c274cc34106e53a5e02981729ceb107c95b4e73a43e17a2377c5cf0c2d10ce21981011a3e1bba738c5cd0a161832736c5170c9e48e2735c54724d6125a734c1951875153624b854d0df9399e383874a86430c842084e61877e488c4304b498b422d2272fcab31cb3107454743cb87960f2490b4e4586920a7416c4e3f816a047c0804155a38206840aa84fc875f115c1d74e3d890613fa71bc599233938d607e8e309c6748f434f86ab050138c60f0825e9c530e241dd4e2781fa48f2712c69f04b9388e0ac88609c4315343974e1f83c215b26d1c26b1b4535de1338d769c3b17dc2384e198a1649ca425c5ef1095091e2d685ef048e2b920bcc05d02f1385e02d91f68e8301bc3a046bd80b61af270ac1211ba5384e17e8e0f807a019a704c66f0c460194002817c999f4a9c17b916b0e36004c0018cce9a4f01bc9054b2b84d20a32572c3f30b952b6669385ba8ccf2b9421a866715b20fac5954e05809a01440894e03814a029c29e4e0189fe071c2684dff80ea01ec19d497180ee01ec20b484d92e221326d8c0a11b61121e2438167030607c40ab4df58b0e15e41174d7f8b2a35fa266c4cd0b1537ce134811a92af107c237443d8822105c21e812d015521a643489569063046c08b80c110611fde02880e0884b1fdc2128b6c96d30e4c15a41718b662da20b4c17102d1378e135811b022e03646f14df1833209820d9c199036536366c683dd07d229e26f7c4350fb537b60d5827e9bd70fbc6f4c43508dd379e0d58c3a9bcb144c20f85ea8c4316bc3104de380ee00d2369c6d30341378684e90b1035a3b326eac07b1ba937762e780a11bb9377e1ac84489b2b041c6ca4ddd872249ea6edc19904b9376609591a89baf045c08d91db0351375615280349b7336e451483e9147136e61f38db89ba702cc073486990d20fac6e346918d2207ea69fc0931a7d35fe2cf8d7e82d309ac0b44dcf821603ea2a0c1d10a8137360f5927a964b0c6419b4b1b9c6642e417990c08f2b2c6c3ca8b2496930acc5a48d5e9b9704142094dc99f62390c85890730e3240426e3c9b9137e0f9c4e44dc183321ada0b4c1691b5637026e2c5b10142162a6e0c0d9041d1d863b08a969b7b1bd42784dbb8166101a416c2a31b5520ae416882a9b730fac5114db7a16a41240d590a29b6b42c482181ab213936ce4978199132d36c62d986209b5f140c29881a09b5b036401a4dab83da07bc01a40a183e236aa04fc0610142027a6d5c1f300692d2e45f83e7118912b602e84ac884b10945a54da9820e105a6d3c5e9237a) (q (ReplayFast.packedGroup 6 0x39fc0448e770c9a35c2046c215010a3a2c0448e771ae22d2c73e808d1d1e319430e8ca901d60eb4329408d810a3a2c1a38e95099e05da042ce7706a20d3c006ce95001a3a4a02ecbf51cee0234311866300ba09f473d8121026501766b880851cfa04f4743808d0c3a477c0bd82151d0606ac740817d1cee017468d8179024a39e2046c0851cfa31946b8408583223a1202ece771ae201c403780851d0239e41dc864c805335c401e80651ae100561f083e7151100167a280291d0200547458063026200148db8e86800b35c402c8e8310c639fc0de80151d160d7474683631d26482434180051d1e0d9474a854503b609f40148e81026234cc7434029800a3a3c01480151d163a0c4318e7f037a35c402c813100e23ca490884ab1912384c74482a325360b9c74a80a9011a09f45f78e86800b017400a8e8b1ae2001425591551d1200f40638bb10d9d031e00a8e8b06ae001425582e70526062c7468e950262018c74391b71d0213b4014830e800b062c7468e95002a3a2c1ab813100c6069474391b71d0213b44318e7f028a00a474181bd000a119c33586750c7a0674188840101fe031a0d2c0151d160d5c01480631d06218c73f81bd026206947948f4e834b3a0c4318e7f037a062c74680731ae2016401480151d1612ac8aa8f511d11062e74380151d160d5c01480631ae23a0c4318e7f026246dc740915309560c942338f331d12477c01e861d00ce0bfc7488ebd1cee04a47494029802a3a2c0c58e8f0052069474a834d22a63a320c5c18b1d263a1c00a8e8b00c60d1c1a08e951d1a01ec62941a582620054745806300523a541a68e8d24020cfc74391b707ca1a2a014c18b1d263a1c00a8e8b00c600a4629418b9d0e0054745806302620d141a9834b1d1e3a5474681d1240101ae26191fa802b3d140358e8f002a017474a40159ae23a0c4318e7f1cee01ac74781bd026205441a8801505f20eb41db8e911d26118c6ef406b859a3a0c4318e7f037a35c40988e6f03160bdc1a18e95034a3a0403c81cb015639dc7a1875500d506967a288631cfe01c41a18d7105ee3a0c0de806b80b201aa0c5ce8b1cfe06f402f833f1e4e3a541b083671d1a3a4c039829d099a062c908920d1e620b620c5c1231cf505de7418e851d0e062c73e82270d0e053e0d58e8081cf120c25440b1a3be1874632405d9d0a3d047418e851cf6155c02e81bd032235c473e813d18ca18748ef817d09563a1c62b81ab1d263a0405881771d1903261518086818f46a473c40b182464822014c0050056006c016807b1d1a0d2474584c3029d00367418e871cf635c40148e7f02620034795827a80531c6410a8e871be60e82002c1310052008c0738e8b000a39e40588351069e0d241a18e951d263a347478049001a33f2058c0c7034a3a5427d80c91cee3cf405884071cf5031e06480c71cfe039c745800d1d2a12cc74381c91d023cd42338e8f0ce648fc26040c99cee3d0c0638e7f01ce3a2c74380c9039207447418e811d2a01c40a2885a81930eb40648e771d0e039c745805b1e7a48446448219018e39fc79e802f1e521b54740421985ae33846b840c98d7e3a4c0028e79004600a409880731d1a0d7c2068d3f0155031e06381cd1d0d031e0028e790192031c73b8f3d016200bc5f58be90432069474a84cb09f6062410a8f4317f906960d28d7101ce2b7c74542199ae2039c7458e77075a069479e80b1005e0b747a1821885bb039c74582f70d7e3a4c0028e79026201cc0008e8d00ce0d7c206862708861b7c16e421980b6385c6769259042a48fc003818909561c5a0d2c6bf1d26001473c80e71d1639dc02d8f3d02623a3c1ac8e7b024235c410c83ad07663a442318443080210340d28e8c8433039c7458e771e7a02c428d821900e60bcc72e46bf8d7e2fd64318e7e89f700bc03880731d0213ec74640158966005235fce770252039c74583b71e7a00bc00a84b31d2a1afc03880731d023a340e584fa8d7f39dc79e812901ce3a2c1db80b10a35005635f801505c100165fa8e87042a00147a94bf59d06218c73f8e771ae21c6473d4005800a3a54006c1d11d0d00160738e8b06a2218c73f8e77024a01bc02d8f3d17ea47140068d71000a47ba074c35908c6110a073cf4b1e8e39dc7a18f3d01ce3d2c2558e871e9203a410a8f53826209ea7a4c1c91e523a02073cd7101120cfc7a584ab1cee3cf4058803105ca0eb47a480e69e9f3a1c8db8e809e9700c41738e771e7a02c419f836306ba3a4c746812900e6146c01883ad05d103a673b8f3d016200c4074833f06c60d747498e8d025201cc5fe83ad05d203a41b18e931cee0cfc0948f3d06ba3a34039805b17ea471425584c9030239fa074cd7100620b9c25582e51e7a03a47a4d16b1c123d1e2648e7e81d339dc05883ad01d13d1673b8f43824239ea27dc4fb03453cf60dc8f3d1d2a00bc7a78f43098a06227a1cf431e9d3c862858cd6899b0bdc6b844cb89961332667c4c322d11af635e82d8826335c479081311d1e333c74588631cfe029c18082fd1d223a242228ce7050e130c1d68e931d2a39dc7a481c51a4e3d1a790cd711cf63d147498e87025639dc73c91b119c23c843114ccf999e39da639c2ef18e5333e66783b71e8a3a4a667c1311d1e39ec1a18ccf1ae13d261a78f491d1504c66b888631cfe) (ReplayFast.packedGroup 6 0x265c2f78175083e1efc4ca868912d60fb426e8473131e0da48bb46898436265c26e894f0436265c0ba841f0f7e26544c782d70d12138c4c445d18bee20b22a7d1e70b7514f61b3853c8a3f0334575421b84e205d63f1871d131205d44b588830f7e1b142f789970bee24fc4ca844d0f521eb43d587af248a1cdc397873b0c2a44fc35888170a9e151c4c781d70a3e174448d918f0436048c14045d18486216a0bac8830f7e1b142f78997129e16542fb893f132a1eb41f185b9160a1cdc397898f0d8e185489f86970a9e151c0eb851f02ea218c10a82430ba21cf42188cd48ba3176c2eb85d10bb241c4191907290c71b142f789970b2a0f8c2dc873b0d621cbc89f85f7127e11343d487ad1236463c218821b8df6197409a828082eb0f8c2ca87a90f5a05d40c3891b231e087410d84310ad20edc908914b060e3224632485b87de03da3f1c7bf132a1b142f789970bee24fc922873b0d621f8c2a2827e8fc717bc8a189968e3b1efc36285ef132e17dc49f899503b2206c28c885a8d8b257c3f1893f10c6262436287bf132a11bc1eb871d132e464c39b86150a9e1cc434f859504d20a444a7823d09a6246c49581e303560972431c7bf132a1c744cb86c508de0f5c582885b89ae263a3f1c7bf132a1c744cb86c508de0f5c2ca85bd0e6e185489d471d88de0fb44b5885b0f7e26542cf871d227e1f8c2f3485b8f7e265436285470fc714643f145a98b523daa419c253105b09a414847e389ba263a3dfc7bf0f111f0607e8dee8f7f13944cb87bf12be0f744b5843512ed1efe272899723261cc437f84e109b626244a7898f08ee125c15f895e82f705ec893475580a63c5c0b9471b8596013419c47178e2e2e8c2908ba48e2f145c28c8ba08daf01b402c8eec897311fc29084b8887b048c66a431f887a0c7c05586bf887e372a344c4770c92399c205464f8a2e193c93b46838a0613f40e5853e8caf17dc6ad414f8a32053a329c65307c62342329c8bf07ba2302326c051059507fe0f081fe847708ec656462b8a32206a073c50901cd17860f186d08aa711dc3a387490dfe1c24784444f8cfe113c229928a8aa3058437f868f1dee126225ec4750ac2497427f42d5810a16146ab4265a326335439d84531751095e9219192844b491c38840ed87e24882071c5f5165502260e8812f0cae09a40448bb91a69022607185d70bba164416a862b03a204bc2f0865704d2046c060807706ce0224076804918f60cec67b87f7047e0a42076c58f0bba164467e8f0d0a5e0cf2044c077025e022469f8cfd0d11038e0e8812f04f60b5431581d1025e178432b82690236476c1b380ed01c602242fb864d0bc616c42a9858b044a0a42071c1d1025e178432b82690236476c07185f50aa1038e2d981d1025e178432b8269023603046ec843501da0b5431591db01fa144c20f8c571d4e32f426184bd1b9a07741e883d70ca6095c0428195015e0da434180e30d7e099436aca43083a298235fd2410d451a0e0718675968610745c846538fee386216ac65705aa144c32942d584d2107c2c682d509ba193232bc1d1025e09da329d1430dcd19361b38c5706c215022a9ccbd0aa602ba315c12f03a2314c03b85e1a45209da251c1e10945164e031882c80230d34008452f80a21b5c165451b855e0b9227dc0df01b20392267c05118d113360268c688997306c58844c18a2e1c12259cc3123a23062233c34b23b9110e02c81bd23dd109e0c1813a87cb066441943b984860614136822a876313c491d825c87430abc17443618be60a2a07bc5af030e08c42c485830aea161c1e882e31b8a03dc0c9435d8872372a1a2c50b25e10cfe01981a1034e072c02043118086474a16ec24f1b450b662878d60851717348b142278566463436442198a6214ba0e0c19504b903de02780f683672f042a441a58bb21784145419d825a2f8a0c5c12d235105ee1f582fd1cc905e6244848309cd05de2e68ea717cd053e23b8e6a828b0704794413381fa105c18587e2826318ac0fd40c78a2638f2046c131011a04cc06384d716c9031e0468145248a1cc434f80c70af6135c07f8a58828b16bc2d483d882674914397913f084e467a098c08d0b5e135c5a6408d8b26023492840eb843e0ec48c7408d8d1e031c3ac808d01d62562092c79b147103ae2be8bad11a90236063868f0eb21a7c2d7808d12ca0f743bb80c70af603fc493408d811a0f7434f80c70af215f42bd80eb01fe2eb445140ffa47a03f46a98cd481d7106c5279139032a06648d687910a2646ca046c0c70d3e16bc20d8b45011a2d443cd8a46818f16c426b89f1248a1cc42d789db0b26273c1c489e7011a27d43db82bd05821c3c37f87bf0f8227d423c9239133a1b440ae841b033207a467c8c470e09023628585af0af6355c69d81051d6e1122044c12f0891021618e8c9e80bb145423f81b2805309a46964007868a1024080865b0cae182c317830d000e01fa008c29723b1003601f853f06c2140a002c3171e41000e5fa8f4d00ba00147468e7b010a3a2c73b8d71011239fc001861d1952477c3459153075a12ac008871a800b39dc1a6834b0019000e73d80891cfe39dc6b88005015e01740428e8b00ca00a40018e8922aa028c25583ad1c1245ac38d40899e5e3a0c0a7808900ba021474584c90d0d022602e8215011a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1684125c4330d4a092a219c74f0bce0efc3d385131612257c586424b8b4248f489c80fd032a107457d8def05aa2ba458683890f4e11e42f08746843b0e9479b414583c616548d6913d23c61cc4397840f02461a7c34b83532272051410e40eb8cae18641eb80eb0d860f1c07dc0dd049603ea075c6190cce195c20085950a4626e453b81e315b2450c922867f08b6048c1a987310e5e1a7c89f8697247a03ac219821e8a47195c30c83dd144e0f9c33389c50a4648f407e8a8115f24912540c26b1502037408a45238a461a82540c6531ade364458b4a2787ae09ac434888b15da26ea4e2c3d704d62b5c27b83dd0cfe231c570841f08da03745418c4a8c33199c32b8619150227144e3859523261cc466a869f083e48f489c80fd032a289c20949c5a3261cc4397869f227e27144dc923d231e03f420f84130b122dcc45f49c5a3261cbc89f87310d3e09ac2c8841d138a48f489c918f0a7603f40ca841f0fb6104c2c48b7307f6038416a8af6938b173c4df85f711c62f244e24a819602199429d91ad15fa2bfc289895e8c33199c32b8a81138e2a140e1d193235a33540f191e30e620d4c30c869f247a44e40e187409503464c29d91ad0cca1cec28986b110462a02577c9c512be270a333c26b0cae288c5188aef0ccd1b0e1eb85d10d86092c21a865298e71d1c3d34a838652046a540ca8112be2a0a577c3d707ba36e444d8a2515db037421a8c4b023628be194846c8ccf14ec8d68665145e144c4af8a2c8caf1af4639840307ae320c12580e1078d100e4de86570b3616e4398869f247a199c5698403081d199e0f1859b0b721cc434f825d032a1cbc89f91430a26106c57884930f4e2bb43338aee8caf195c5114c8387ae17441e38c7b81ba03d2070c0e10cfd10ce05d843298e731ec65682730d7a4914641873b01ba1ac479b83a518e532b612786bd1907491439d86b118e6106c4614c7b8d7a16fc39d89bd0d6231cc20d8af10e4a29ea639cadb104629da4dec9b9083626f229ac5330a6a02aa62bc0dd049e03c2629d217034d31060cc87048deb1bf437a8704986307846134c1f82c2128a57cc73b0d622be44118a7c97fb05844a94bf596062c0453f8725138104ae095811495eb0e2457a42d38a5e046a005c00b05a5279e00589e691a3002c4684171801605c2168c00b05a10c7e005831e87d7002c1f540e5801603925f7c00b19b113ee00584fa81ef002c07b4219801608625f5c00b1a052fa60058dd497cf002c6ee4be38016378a0b4c00b02d12f060058daa9773002c67e40a1801602825d8c00b19852eb600591b69753002c62940ab801602aa01ac00b00692e4626e88c896cf462c3ac4b6586d244ea5a8c15924712bd623b85a31a1d28a620e8af8944f0b541c38b0b08f2178241ac39d0bc1205620e8a28902709a464148118d261c0c430480f87e61cfa406ccb1078d13de27b8af49013122470047cd84d239c23ddd19102291d0e0ac82dc8e4b166c389c5bb0e761b9e35888228caf106c51346358e3645e22e3c71f16410c8600588d1064200d2248c00b09210836005820c818f0654063428984a60a222a9c00b01be36b228ac2f320f5141623f85c689f300ec31a44af8bee11ca1efc50b0cad002e257800b04a60f7a257c8350ba2002a070c41f0d85027e287850480c70bcc81340618a2a2c8200ccded2271002e1ef801904860064005806104b22052030c01900c60184270800b01c10186005806109f2027c070c7fd1019027e00587bb1026166c26b85bb1c42203a031c24f09f10186127801880470374078401980320f7c06e80628033018c06680610dce002c011801909f212bc07080f907ae107439283ef101238dc3e6406381e20f7a030c09f09ca138c3a185a10016204c40680610d9213742a9880e80c3018c03085130a32145c407871310212d3623b82d7092e21742054b4b868a161469d4b45831a3c02594c4fd0a06072c7524b059702066452c4aeb8bae11aa56fc5d70bbe0a42545c34706a60d348964a8996ce106c5944a6195e2106c56d46bda3f22b7213bcd8d154a0f6c54b400f9e3a003c35e4099813209da0b8c1711b61279e2e7858b11a30e641cb8034878b3ef47da8f97078a3eda2a7c8d10d0505de0bb81a889e316ec398870f0a9e06ac27849db8b2e2a2a4e7c5970a9d265e58789510d4e28c24cac3350235263e31d8b8c93130f7446e40cb8732032a169c07905a5260604980a707090f3e1c883ce92ef08dc6a0496b825a0d7c8d5803122b9257e18e8f20929f144c1a2493f8bb61d1c4ab919e925710ec79142758bb60d5c13a491b8502342492248d592460fa449048d18a6a335a029c0531881228e04d827691071a7c1314545a1aa42ac2a290da90c70784934485b97161dfc5c7429f81660a7a40bc11f026912e62ce84b88fc70d2497047bf868631ca3d7c50f1d551eb601b80668a5b141c29641f383e608c23d5c5071b5d1dd62cc87748bab17546eb47a98bb637a2329c6531b0d12360f8848c8e7b17dc94143658d16028c19c42d189fa140c1b282d0833b10340ce471d84b20db2362c4730bb20cda1f5c12b236d05ee0bd83eb05f20bd41788e5a82f705ec36282ff05f6398a362d11b0602395a0bdc17b22391a2666990e88a93075c28e85488437043c19c417582ea307c4c041758436) (ReplayFast.packedGroup 6 0x149421e86f0873b11e43db839d0ad903fe06585950b761cc434f85b714a6106c56a8bd310560e4407587f3141203fc5384ad58746242c3db890094a733e44eb4a39971a27dc51bc79b14bd223e57d841d13ae2cfc5778a4090572de44f68aef14a9026e1f488dc8133026c04c40cb8196201e0f585b1046e451227dc2e309a1032e25585b701d6032c27d880704ce0e6c12785b707ea31ea403c595100e2c1a2a9cb5105b913ee06584ab09f616dc0758cf70b2a20ac2dc873b0d6214ec51c882b0a7616542dc873b0d621cc4370869f0dfe154c51b82bf09a6106c24b815914a6159c1d580cd04d608442c480ff10462872415c3e3113e223c47288e703c6066428b8479076113ee065882b0a76236c20e88f8819716dc07584ab019613ec56a8aed0b2a2c1e58b853b13aa2c1c4fe4b178b2a154c29d8a37160f1d0c2694aed95aa201e1f4880695ab099c1cd48078b2a238c3898a9289f7032c2d785b701d612ac27d8cf723261cc439d86ff0d622b544488a3924f2201a56ad1930e761ac439b86c70e621a7c2a9853b146e106c15f8a531bde331c07e82cd247a0c0c5eb8a1c94a72ab40a28a528aa7464c397913f0b2a116c29d8aec89f70fa456a8b17111a22740cc859b189d032e62b826b0b6e0ffc1e385af01d6471c5838391019607b466182e30aa631445e040cb8b9e09ac8e385910b16122c27d821101962ec26a0c16b00a2084a583c7910f42166c2dc87310dfe1a7c583880324f234fe3cd889c960f36f45834d3385c6330a583ca5908322942129c0dd04a528e641189b2946f28fc0a28a92900f2c1c4d34791900e1e440cc8814900f201c0cc87d9946e106451c47a18f421f625ebcbd704fd34b628b8b209a3f16543db49f193e210744e84d0f965e23fa129c25301e134262cd841d12fa16f4398869f14b22c1461d4d03965e05d267ec9f7083a275a67cccd9167d331e21a8cc699ef09242e8486b90d6341c4294cf1820e37ba24dc49b02e933663cd8a40931326244744bf5922e0f9c489496587ce0f744b24b3393a20f744ee4ad3a4960acc4cf48c595a627422cbc59714751d5e3ab88c48b2f27443cd8b328a1b165c5fa40298a1a163c0144cd382c21ada656ccbd02d6059465649f593ea10744ea4cc787220f52661c58907a132f61358cb90426037c5e04cad84d6154c5e0820e99070254049827b01c530ce508879b15252ff62db84e103852fd62cc859b13bd2fbe4e9841d13e52f4e5cc89ff15de299a5e2c16d05b92e26096844897072afc3cd8a1896ff38943a34b31828a2292593cab3028a296258fc5950bcd2c4e701827a95ff107c1b4846c95f72e344fb8aef14bd175619885d515092be61f183e916252bde13990d695df06646de46b58a4a1ad2576c14514c92b5e59a841d17052b561f488d695a7106c4f44ad1a2d6374a279c1991d824a1c2794a858bee453a541c52123592a060b68eac94f708f42e84a7982de059c01a4a4f883e347a1cac26b1ac10e062c785cd09060e52137c23f04de08aa00ac01515360f74546437b87020dec0554a27a3261cec35887310d3e095c6f3827e9393106458f48f791ee0f9c46b497f92fe10744ae49bd956a107454846198c322dfa35fc3910d7d05560aa8500888f024c04b8446928f024c5e248c599e22c9a405c2a310152306224812d082d133619b84cd0671213657083dd15ad205620d841d149d146e1ab851a89ef13dc4be480d825e02aa07bc24301ed1fbe20e89608f932e2420e8b3a8e73258420e89828caf30cc92540cb820e032a30cc41d166113de20e895a88b71e9c55f44038f921b221c9c39317dd0f3e12983fe879b094c2e8439b84a60e6a075c1c301d62bec20e8adc81d7070c1e68b0301d60df44a985f3139211c420f8bfd186d0f362c880eb038609ac201861915e5087621a83ce8387116c07581c3101a03ac0e1845b043a32c41e6440f872203fa1e6c40f083e464c397913f09ee0f3442644f7918a2ecc46043cd87220f34660445b838603ac10e894701c30f5c070421d838603ac658888a8387195c2cd8273102a26f427b81c310da29f420785bd198e107c211873114f229ec34f8e270fb5070e10e8ad5198e070c568873908b61fba511c0dd137d1ce620f8457084638cc39c8ad2843b070c1f383c7043a25244e2c9bb1ad108760e180dd043926fe12780f4843b093c10e44f795ae29fc27b81c2937b03ac32b875d8be61d744a349bb8d1e1d624a3c6c3081d20560758a23124220521e6c3ff07a60f341719152924317cc39ac7350ebb0f5c93f465781d6269432b888b0be626e44de875d1bd626ea3aec3dd0e6b3354361c41f0f11195e6e38265137d18662e782d88a47066429b443383321302125c5f7165503ae0758b0f146627242d08b0315ba100c1258af28807106c56e439b8bee0a42075c0eb07362b5c3fe8942873710cc07585230c32100c0f1865707ba16541d283a307363bd423c919b08c22514333cd6f02e9195e2ca919319aa1cc420f869f247a44e407e819508260e1c2f084790eba0b540ba440381d610cc30c81e30b2a100c20d83a52336251a30cc0eb0866271c48889bd0c320e9433646198a7619948d6851315dd148e07584331382252c336873517ea033407e8bd2886703ac51587fd124103ae32b80eb16062c3c4e48a3315ba)) (q (ReplayFast.packedGroup 6 0x166c10b81471b1a16e4398872f0dfe44fc41a815e828f085c2cd8d8d0b721cc439786ff227e051c0afc1c324f2116c5604147842e36340af84db0b3616e439786e50e6e1c1c0e187f3028e2af210bc0bf0b360a6410b826b022a03f46c685b91422223c39881e31105085e6c6859b0b721cc434782168533166c06680dd100224ca00ac0150532222c5468a9b0b3616e453e872f0dca1cdc383814709ae2ad2445c299017e107400a859b0b721cc434f888b178a24ca445c88f187628422f0cbc5017d0a6614c859b002a16e43988a8d15362acc1c484790bc2285a14cc59b002a02fc3c182991cb11e0e2cd85b90e621a3c20e82168f03107449943e78b360a662dc87310dfe154a05fc29911260a6405f88db07ce166c45c85bb0e761ac4397913f0f021e0c364918f06a609fc56c81bf0246303a14cc0bf053222341f4888a8533166c05f85bb0e621a7c69f83e90f36226a0afc93518522a72084c59b0b761cc434791891df61cbc34b81df044202e602285bb0e621c3c23c8d070f6e057c36880b90532042460c48b390ee0f9c43e484183be2102413c2e30e4f0ffc1e840bf817e224c05f8827019622cc8c9872f227e14ec3938a049167209c41a8827019602fc45981450b7e1cdc30a888d083a27dc03089f29167138405f8827019616fc39888910e1e223420e89f3133a06642908704904f02fc41388890b7e1cdc30a8d2d1129209e27080bf0b7e1cc437f882708f512ee2df87310dfe27c423d9239081f107478d4145935a10744d340bf881e051405f859b0b721cec35888231215126e51f841d14b9103e0a288b8817f138405f81450936032c25d840f106b09ac2c8850590d60b62207c8ff0b3616e439d86b10e621a7c37f85050b3616e4398869f083a200c2078a5c8a0b2ce451f801910c112ee24d80cb028a2b1454984e10b3616e439886ff157e11dc96888351439126e2cd81450b721cec35887310d3e1a3c0ba81df03f622e400c88a8828b14ec45988e70936032c541814514d9126e45984bb09ae166c2dc872f227e1cc4347853b093646244d2839f0a0926965418b3a8937126c36449a18a7626463cd8a1e93132a5454883e51421239e459853b1175232626b8a909167138425d488f83322842420c1e3123d12ee2cd88410b721cc434f84bb1705217e2f9850f06fa100a420c8410b3616e439886ff24f2070a420c8b3019644f4398869f150620ae3cd8a3c8a931a7c61944bb95062cc210bca8f0eb224ca05fc0bf0a92032c28682170b721cbc89f890509c212ea312c82314e1152610b80bf0196236c465890511fe0afc01344bb877e242a05fc2171126085c0ba84bb0b36077c2dc87370e5e1cec45c86150d2e1b94358822109c2135c46d88cb0f06239c482890b05ae152405f913b164238a420e8123068e303a25dc21702ea1ff447f42178976085c4d280cb0a1a16e439b86150c4a1384447850d0b721cdc30a8841105635cc502482b88fe26a2312c9a5019614342dc872f0dca1cdc38387310dfe085c2db83fb0c4a070c446927913ba27ec1c49195083e217c4f846258a1a070c41587f30c49223e4e18061138d18964dc89cb13a618944eb4827838649e4448447b92261ff44e84217897644f4398869f104e085c23d80cb111e232429d8990919344f439786e50e6e1c1c0a3853b120d051e1c4859b028d223e89e87370c2a2bbc4fe8a2c8ef716dc273447b897611ec26b8217104e1dec464913d131244f439b8707111d232689e87310d1e46241cf853b0a091dee89e87370c2a1cc434788c908fe26843bd839f231111ee10b8827227a166c0e187f308f5085e27089a50196209c89e872f0dca1cdc38387310d3e166c5fe87f311fa085c52649a58b6e0fec12d8af6904f12ec89e87370c2a269406589b5104d1dd623f86310ee926d627089a5019644f4398869f17fa1e6c51d8a3d146a11e44d4c5210ee926964d2853b11b9269627088b391ae44f4398869f0f3622c63fe89229083278c03089de904f236403088dc8a0b241c42088848977209c2dc87310dfe12ec4d389a524f226bc26b89a51352209c2dc87370e0e26c428284e1136912ee41385b90e621bfc25d84d7038622c493c88b4897722cc41385b90e5e1b9439b8707116222dc45782178712051e23f801705ae12ec10b8146872b16441ca4a4d8f36292251cc519164127f60308a30934301844a849918f3629324c4c72f227e340c4c8488f910a141443c486b84e606a2415c9ff13f627f428289dc8fc3173c5e443df8b9a0f7a3e2c37d19150c7e12c80f4824f0e4418f4007824e001a0e2d1c91d4105460e281508a0b168c282416982d232f2300c01914c913ee3fe89fc838716dc0e1447b8e5e44fc687890085770aec23d8496899f14ec4c5443d91620fa445741e7956e107454941e58b5e161c27d8bc08197135c26d80ca80ab020c02a41d58b22133c6308c688197315c065415d96a6223a07fd20514a5032e40380cb0956165407f89890b721cc434f815d14a6107467b8a3882bb16544c485b90e621c3c435873b0d621cbc89f869f14a62f4c0f28a090f8a26d44f189a11a3e317c1ce919f02ba09fc94582c1057a07a4217812303aa18020f2c1e514e2051456541e58b721cec358872f0f6e0e7416082bd03c607940f38a1f0fc2180c8d691e304fe) (ReplayFast.packedGroup 6 0xb1c4238cbc819703ec12485d104ce0a446a08d77249a32b406582a9006200cc19f855289e327bc20d89d88197032c278429185220924288826702da3f9a148cd770492139c14885d909f6145419b868b02f603aa28ac4e7049213ec2fb83d90a2a435a30dc9d90c0310744fc45e1930200c418c83292352045a148c24904ce0a422cbd29f02fa06f486645499c960bbc72744c5898a064a1d1c5491c0d02f66c283a3017913ee0c384fa817b02f46e142dd9d520b720a1c63f0285154e5f48c9e851717d41454549a0da0bdc838400d801a13fa292c1cb034111ee133824d0be20a42216c42d08f5145610b89810e460e12286c511058e3f9a065c5b70196139a27dc1eb0ec513c646f841d11f5133e6fd8dfd05de37e223dc47b1c2112ee0e88b1288f7382c1778e0c885b10b417e82f720f110b628a9082885700e401b8002881f38b41778e2e87470bf41798fca873b3acc17b8eae85bb0c9c15a421d8d1208747788e40856743e487884ed21350a862c382b4828f051c870421da5720bbc71d4217815248c20a3ce4305e643aa05fcb8d083a2cfa05cc5b307de087200cc5950a2e13c200bc753149e1dfa00ac015002e00642708a090b2a1c4c4d94019802e005400c80bf017227540a389e1106a0f7450486650196280a05cc017002a13ec0ba4019802a27d400bc01709ae005400c91430a2e1484502401989c2005e05f8017017200640a3c3ef1445006600a801701721644135801913ba231459985990b9e16e416c872f13fe44fc3d34019803202e600b8015017224640a392450e621a7c4628def1c6a267a0a3c0b9002a24644d78b33024b289c4cf40b9802a11ec0e182bf1a3d006605f801908f21d0c8a54017817202fc5e280150b6e21a400a80b90b7e1cc434f868f024a107448b899d1b321f741cf84d7002e27ca092c913133603fe0f08dda817303fc00a812513e2364423c80bf05ba02e43a84125817e005407f89f108f21d0c15040ff802a03fc4f88bf508f6103c3b340ff802a12ea05cc0cb14890066065850c802b02fc05c8bc5017200540ba80ff0032166c2dd873b0d62138431240ff802a02e426b84e1158a124c56540198b3616ec398868f05661cec358869f003102e605c859b0b761cc434f8015017e0374135811501fa48f4532859b0b761cc434f80b9017e0374135811501fa48f437f801501960b747118a6a817302e400a81751df6166c2dd873b0d621cc434f87fd0c0102e600a8abf01fe005405f859b01722a4c06e826b143a046c08a80fd08362ab40a38aa107ba16e4766873081ff00540f340b9802a01863fe8174802b02fc07f8bc5002a085c05f83ef024a166c03085bb0e5e44fc398869f0d1e0eb405c87a9028e37bc08d80fd019a48f48c48b2f125902e6226859b0b761cbc89f839d165e106c2cd85bb0e5e44fc421883f12361b248c7852701710e762cd85bb0e5e44fc597859b0b761cec358872f0d2e44fc41489611646077c77d827f0d92463c290842b085a4b9c8ba42178b3616ec397913f024a2cbc2cd85bb0e621a7c66c841d146d03fe2cd85bb0e5e44fc597812501fe166c0e187f307d22f4a07fc1250b3616ec397913f165e03fa092c4e1042e09ac05f80dd002a0a642cd85bb0e621a7c092839d083a0e8a1cec59b0b761cbc39886ff2472056410881dd0739085e05f80150532166c2dd87310d3e049420e821707471e6c52c42178b36363c10b4125817e005414c80610b3616ec398869f0fd2049205cc1230d69018605c85e100c102e60308015017e037405c83ef137d02e605f80610b3616ec39886ff0aa6397a030c3a3002a02fc05c83ef0b3616ec030859b0b761cc434f899081730e8c42080b90b3616ec398870f099e107455c8a1709ae0f9455a44cf8b3616ec398870f09ae262205cc59b017216ec397839d1cbd02e649981df0b3616ec397869704421cc43478933151e2a348cd82b301721e0a1d1c4e107450f9e43286cc874700542cd80bf053216ec42087310e5e397c1ce854885330fbc940414787de312c21a8a2e80c31cbc89f87370c2a145c5888aff0a8d005605f801500c20f5c5114061802a02fc5e28061002a02fc41a83e70b2d018600a80bf178a166c2dd87310d3e051c0308a4c828f02fc1f3801482131e5c58e861a80c3166c2dd872f227e2a0c0a340158b3616ec397913f00c2005408483e082bb05741f483e312a905764a283dd128504261eb84cf07ba4a04597896c802b166c00a85bb0e621a3c8c4806105320e943928b1907c62b6a030c061021200540ae84e10a7611342cd85bb0e5e44fc3d8896d0f6646b48c785250a4e478c2188c0e82bb04242cd80150b761cc434781df23120a640ae839f002e135c577872514d9057614c810909ae00543928b1915b61dd459d406182120a642cd80150b761cc434f815d00c2135c415841d15de296a030c59b0b761cdc30a806085331384084c29902120e8c4b383dd12b50e8e2cd87b70746133e4aa83e312850f864b2895507c22562084c10908b72be4426429988b61c1c14c859b0b761cbc89f885f099d1c1e22d859b03861fcc577892288b7271422d85978a762f4a22dc75d0533085c2cd85bb0e621a7c6848596842f2714577815f92461074493414797662c9a00ac0150b3636342dc87310d3e13844d04015802a))) (q (q (ReplayFast.packedGroup 6 0x13ea0b5c4690ee9046e85a904903623b4c194832b097d03d6486890f1206193c48182bf11bd03761358ee30e0d02ee00382510196093c0c883c707fe19c42fc827301d6465c85a904903623b4c1998335097d02968a982e700661c92003c26b000d00c613a82ea804300c40108722806343fc72482f9220500ae1fc80348047194c3a8402185fe0bc4725400781960a9c2c88505000e32b4015850c800f008c153859102d60db42f78007072e3ac40188021041e0c644ca82a080630ef48b284108043032c011802102d60a9c2c885ef000e3ac41cb835d080200cc13981a7063210dc20b810b06da0bac016803f089a00c465c818d03a62ee405780aa806300fc2c38205014a20ac0189047208a0bdc6fb40318062386c0d78d80806300ec032861d0c3e1acc6a683c500fe30041ce400782d60a9c00380dd07e603d2003c2a702d60db42718031019609cc01180070426083c08d81590b060774365832d066a0a841759165014e46a47f090d321b2102447088ed11de2bd446940a5865e0b72003c0cb04e60a9c0b5836d0bde008c00381a90b2202948b282af1d52170423540a58b220a9c0b58007019609cc2f78023004206a436580a50176172c2bd8579056a0cbc39f40bb89c606a4365844d0b82075405d8333052102ee01f82530f2d029615883270b821cfa003c2a702d60db401880330046008401f80cb04e6160c10286cb067e02948d48edb015206e4175844b19b602ec1528335065e20ac2f0883509162a2c003841b0dae238476883b71d3902ee2c3858905ba0a84129832d1055001e7268dbf1ba2393c6c080bb000d05ae0118021007e032c00a82730eb9008615385cd0042142c36540218042008c0b584250b6a17342c88b750f5505ae0b58425a4ae32b20b5c021197205ac10780d9005a17340b686248043008c2c3809d195a008438342919c7240247d386591d89008e01184dd0522032c13983fb0ca6435a148c291041e036465c816b02ca135c153836d0196132c0168424899709cc0d4862485230a9c32286210c62032c153836d09ae03ac2c482730b5e0b8c3938041002a0f5420f8463112e243448789030522132a318c4d70b5e0a9c2618621198e18c2322c0dd07de03d2318c021005a0db40f785830b1216bc1e883d508ca10ec8cb91a9244a0cd419687828c4307b4656850d8036109603a8be2863702a437642a7908e109418d80cb04e6164427284db09c203ac02080150c420adc15282a3054e31bc0d48c2d0bc218c428692d10dfa44fc3bc841d0822107c42d4621884a143c01980cb063601040d3801509c2139407584db04e6164463786210c620afc6918c2d164a1de2318cc851681188688290a5057e13b22f0d10d222a0bdc72a455988ee12dc42e8498884b0c6c0208425019609cc86d8549891610744c7863b0d9913b65a081991485122e3188644884b135c065831b0082005413984dd01d610941de82a305c60f641fa833f18de13b488182bf16811096065831b0082005426e84d701d617e41398425054a0a9c0d49197065e0cfc33a848b07b20fd4276911106de2e3a245c4dd004200c401685490c4206346d1442589ba122c010802d006615645b482b511a210922acc5e104a50a862c482a08637032c139831b077a06a48e38cad05461eac421850f232e156419b4843819600541568273007e0b8c26e8842908f471c6564843908610922aac16d01cd0ef603d82ab19590c6e065827303520c6c2878555232d0c6e18d83bd108e137401f484789c61eac6a082cb00660aa441347ab8a1637fc28accad091f123c1fcc33f0a290ef60658273063606a42c885f90eea465c01f8e03077a0cd41fc80dd02350fe618d91c7195a045c01882a72352188442143bd87f20ef406e85890b0e046415a8cac87f3471c656848b16d20fe43d5431b908e139403d8cad01960c6c00a83190ef1211e03d8cad06360c64018803f1c06211c26e80cb04e617e40d49196908f46a419692249087104420b83671711210604a80970a7d1c962478724907f3b3c7648b84906b394c88582f7222510961fa83d90882109488b482b807e050c82590a5035e3b52414c0150e2e1b2450348278a16327c29284fc9003039c2848be916511eae42790d6814b029476d47978286436a3c1c2b501ca139a3bfc5ef0b9513b688790a309da44623bac5cd17911d7638b90da8ea3444472882f722111d0e8b484708e4f15f469944bf897e3942383cbc1067e1c1a173c2e72536454c05481548e4b141c3d584fc8e47394417991088e0f161c28a8bc08d9b14645c346b58e0215a424c41a183420032344c41d11bd08b60c6822c8a2b0c6c64f450d883a2e2a23dcb7108362cda124cc5f10c22412065c2490ba2032c2c18b7308f6099e1ff85148197493412480cb02d2099c0b6850c8c4316bc41340cb813e099c1248621041e037c06c924d019611ec312c59109ce0e4c65646218492008c2be8589249a09240658cad08f61c9c17184e68aa713240c9453d8a7a15262d780e509a114561e38670897f444417e9102878312fc1e044fb879211b2168c4830a120b42129c2530523152417982fd220d094e8808e4905ee43fa126c621072600d207dc2fd05ee42da065c0cb01f6094c1fb824d0ba103ee065825307f5032e23d82911aee09242e880cb094e) (ReplayFast.packedGroup 6 0xc7402b91910b1602363fe823b0ee2023211dc77704e9067e2858329193e209c27e819f06b614d429f41eb804a48a406087f71c3246a20edc08904d20a2c2a1827d0b6e125465884db04260ffc68b8cff0322063c6528cc917ba00ec0d881bd181a076c04186851912019c285848f05ce0b2c070c23b1a9d0226070831105a21254044859502ea07ac3f981c285a30b44188c5bf0aa21cc2168c5950b721cdc30a827105a10b76097827b039207448d942d18bee142c8a8917f011209a470e873d1a760da41bc816d0a8e144c12591b309fa0fac66540898f120df4287924d0122092c5d4808101110ad63ee851f1c610ac625e8498831346b40c48cd484cf07b41a286a50a26099a157c6c90312463a155c2ab08361cbc89f840312250aae397913f08062452153c949057e2562150c3451a76144c6d24291a48a1cc434f91432272144c0ca91b284eb2584249895c843f035410f42678e9e1b22129c7fd126509460ca86a6849f3c3c168414d800e0532126d2670641092608f831084770bcc69e42398a26450a11bd253259108b60df8d82842716dc3fe846082bb116c3fe815c842309a4758420f81521a6a0f5c1eb02e9082e12680350b120b8c1ea4069a37e01a40d381531d8507ae471896082db35d44b0416596762c6416b8ada827717dc75840fb97d6279a06fc6f52471017602e89e50b46281a02ec5a50b4e2d8a003c05d100e001a02ec05d04a209ac00381eb0b5a316c11d40d9963603ec2074099859637fa02ec007046e04ec135816d0196001c11b897715023ab406f80d902b2059404c805d0a1e082c8e38cad0ef2234418c84170822367c0858ddf0671082e287826b1d5a07ac11b8395031a48ba02ec71700ba29d45ce8ba51afe148a02ec05d15862b245108acd10c206648a684c080bb1c5c02e820b1cc22e846bf853684171c5c02e820b1cc206645d0420b841649ac590405d94d22e5c5cd81d900b908363268e18827704ec75d420b94de218453441ef859212a20f2c2d70ab1060e0c18185034105b60f2816d041d079610584db03ca082c00381ef041a16cc28781eb019617cc1be8cb9072a157c8d3822c841b001c0f785b30416143c0f581e50b6e164411c897704d603648e3820d04ce465c2ae9293099907be10585b703de0f5c94083d883df082c2db8c5707f64a0462b81ef000e07ac0f2897704d632e406f91c702ca07ac65c81590b2a16e4397913f0e621c3c10986190212234400b8210842716542dc87310dfe0922108cb5917662e0209dc18d0275026604c802a827707ac09d409d843213fa015c4910055026604c8df50139082e00381eb03ca082c3bd41ef83ca07ba107c00703d6079465c420b830e1d8a102c3670d05080e1b4917883df09ac8e3851483db48f4052913883cb08dc00341d5883a29620b5ca5f083a29020abca17083a284204dc9c91511008e42b8b2c800f008c2708007019609cc011850f03520e52003c0cb000e094404d8015049e23ec065800704a2093c04d80150d11037618e9285024d026e0038251049e0f1c04d40a5832a03f416a409b8046136c28385cd014a09ac065800704a203ac1398023049e16441ff8c2d0ea1018e32886f705fa018a011c00704a2032c011809b002a03745d28a0d14ea135c38b86c90e8e054634f879a81bb032c0038251013603740ab815118ba0efa0abc015159a26dc0b585170b4212820a8cc5d1051037626b80228137001c128824f02a2243c065800704a2008c26b859502da16ec398869f02a2155424185090136173412788bb228619fc28983531c7a0e340ca8907065614a448d812304d609cc8cb83250bf2045c22680fd01ba098475a87e508a90546065800704a2055c01184d70aaa063c12788bd04e6120c284809b03b2308c13f90631c5642cc35782f70c2a0544590415782ae074e2ca871282af008c0b685550b22055c13582110b1215f40f681ef09061734164880082af032c003802309ae16540b685bb0e5e44fc398869f031e1554241820300a203640e98157032a0efc50d91391361074e78782c7006906be04a884102a9062620f8513169505ae00a8acd136e1e6c510411b98ba1b2208cc8a101eb106c44e40dda08e393c7dc8c01202d02ee28580930102460419c831d0da5008e00382510046139a04dd15317be13f202ac0a90311008e02a80bb04d6001c1278251019606440c7809b042203ac139826b01ba35942c3857d0b1209ac08c8c510b261344701802307f6331c3dd402387a2008a06ec26b0232037204dc5910406037c06c864d005a192c1c983fb0ca609cc19f8db680ab02ec08d80cb01360054003824f04a206440c780eb00aa0da407a405584d6084407582730232094c26180551782079415583fb0d89046e00380cb0136005412880bb049e046c1b480f501d5046e101859104e603ac0d48253098e0abc08d83fb05ca0d8c236411b835e459a04dc09b000e0644135821102320154383409b83a6001c101820b0196094407585cd04d602ec127859104e6026c1fd8021098e146a04dc273013605ac010409b8b9a12242d7858b04e60da426183c1079211bc2ec8cd70136243c61188bc8137046c04d8c230879074e00382030176032c128824f0b2203ac0e983fb02f6130c3458f2083a709cc12985cd091216bc2c581af8782)) (q (ReplayFast.packedGroup 6 0x6543a3869f1c6203f416a82c59416186c4ec8517083627bc003891d058a0aea166c16119290b16162874713461a7c07f42c5883e10d46a285e48577268c15a82c50e8e0aec2f38a0b1ade3512162c1e10d3e1c3c718825d01fa065416a84f314150aee4d185e70bd6351420f9288856b144c28b85191416257c50342ad8b36056477c42ab8682480a009cca90c120edc1a780130a550a5643987fd11690a3e2d6877e84770d4c1a890ec828f08f42e8818b051e1444271884f047a0ff472184d7092a064c25390e1007a08ec8758147052a0b14033429184d218da147c18b09c608f41fd8653031a071c6da419b86ce066a0c5ca7b03160ff4427828b09ce061c11e82151b910a2e134823d1a690a2679f8f3905de3cea0c5c23d0ba2062a0bec41f02f909d62d981f284e30e1c06d879484b70f8c332424da2ca0a3c17482ad082109063a6864884770a3c7548d79066d085e5bf85e6842717342848a84841b0dec19c4205a3261cc4387869f0409082e28981f10a9108162ad8517083e13ca0fac48f006a29e416480e683e3120c1a241eb83b20f9a0f2c2c7059202820edc75f1681037628580dc833f18ec47c418b87ee09020becd7f0bd1037e0b080de82f709a400380811062064a0b9c16103c905762d1927910ba1da20a5c5171836179a08bc48f0081015e1348056805700ac01a820b05c614f2089c68b06ca0cea07bcd3b068a02146ab8947025a002a079c7e30c1e1ca206dc50b1a760c740e2404f809e05ca06cc31702a9035e1c1850f01022e7a04cc1f1084d00b60c383ef0456451c49588a301ed006e00d802d0131021e0f88d7a803b009c00a801d010e491439886ff01ae0c742e68557068a161423a8571082e30b40878d291c31035e003801d010e0df40bd4087810e007494083d7004e001c00a85f30b2a16e4398850b092a123c0208551055502f6165864d18a10226347869f0569021e0138015000e142c24a848f01120b2c04180868113009c00a917902f5021e19c831d02f5018e0418538803b067c00e83d700c6176c138846e80c7009c003801d092a018c00a83d70b6e139c0bc859502ba16ec1388731010e1a7c79091b30652065408b80fd04c21ff446a408789860f4a031c19f003a0f5c138846c8043062c08b40058a6a001200ec0270b6e001c010825b15ee009c00385b7002a067c01083fb1ade076c00e80270b6e00540cf8021092a070c04483fb000e16542de87370c2a1b1c6b781db0b5e096c28583690a8e144c40482cd06060afc2a981590ece21da00ec027002a123c0cf85b707f635bc2858495010e0cf4031852f0596176c089801d031611c2043c027002a123c2db84950386096c04182cb043a021c05e4089892a139a031c2d3067900860cf8027002a1254010831d24ae123c020837906fe07ac2448f21005e10e429a4041863a142c31a4021892a070c0138015033e07ac2df87370c2a1b1c24480070a1617340ed806301120da42a385131e4246cc19480210b5e01042ed85df08de20241e483cb01e61cac06b81f48083142c08b8d1b10120b341838303007a01943a28ed2804302240138015000e12540e181eb03b616fc39b861506d2151c28980411e420c9403186bb04e60082044c063092a070c0138015033e07ac244850b08e611b42ed8eb700ae022421d80d9008246cc16591a3175a12fa06cc50b24e214d404080ae8113067c03184730bb6015c0f58027002a142c2368eb7091e0b940138015092a123c165808880c7009c00a819f03d612540e1800703b616fc39b861509120fbc03183690a8e144c0208f2123661aec19481c7032a001c2df87310dfe0aec39b86c70d3e165424a80d901de3ad408980fd01b6106c26982bf092e0c242b3856908fa00ec63285c304c618743ea8925019e17ea06dc2611b3619fa06cc00701e2064c06d814b02e5018e0cf83ef092a070c013801503d612ac28580d90bb611c42478eb705ca112c09680631c0a0b2a031c19f089a018a06cc4ab01b2015c0138495002a123c16540d9833e0fbc24a81c3089a009c00a850b066e1a2c03140bd804e09cc2a2406381b2018c10e818f032202f421685c5037a19843318ca31c1205f409e84ce83d712543bd41db8ffa05b20e2c20509f9067e003821302f6009c0c4801482f71ff44224027800e009a08acd950499041e28580a9062e0554285831706b60cda062c32f0ba902260bd81c280c3143c2fa917e804f009c04480c500c2238c3fe8738818b136c2fa850f0112009c134827d0b6e32c469a821307fe0a3410b8541012217f40c88c2d18862f7465284f918fd015e06d8c50809702041068df2804f493404481db0a16009c10b91af009616142b88579091207146038501063a015a025c2dd042e0314017c50b063a0d1406185350d05009e59580270126020414481ea804f2cac9268027051202240ed848900ae161418e8d571b3e041c0f580830921009e013808904d20a24062831d068a0214413800b005e04b402540278512009a046c7fd07c1009e04481db011a009c06180c58ffa057c14887a081870c740828414811b16142448d3b00af1ff411d4027965607ac2eb924d0112076c2e68269033e009c08a804b018a030c04481db0119009e2858057062e0cdc27e82b70a6a1ff4013897e80af142c2e680ab0a9e) (q (ReplayFast.packedGroup 6 0x1c3c30a913f077e0234034817503321e9c2b280f6811b126c28b84ef0f4e152c2f5830b0b3e107c2288cc1148d01a613f86ab0d3e195c61d81610332038c26b83928097008c0258779000a07ac003884507ce138c08481610cae0b22025c00503d6001c422881b0ffa14640254061800a079a027c04f000a1394270800709b601840348e5f03aa31bc27b883f144d01a603486d5013a0c0c4c240698ffa05d4230818880c313a4031859500c201a43fe82a70f6d01a60ea8b050d4e25f2030c00500c2113c72f40638daa0274099898480c31ff423082650055013e2728779000e21143fe804e80af135c07f404f89c20422025c10909ae026a015c00503e900a62d285191039001601484db013e00a402585b101ba085406f9249095616dc003823d030e00ac046818b00ae09bc0f980e507ea41cc808804f012e0c54002819b082a01a46e78de0809f112487d90b108a6048c0de813519d20602015c04b0052061c11e809f01be49242e78269072209d403085d7091a00ac0278c5101c9018611e882c805700a402580df24924a441c886bf030e08f404f85b10b9e1234015817b01560e141368193034a018c0a6402b847a061c13a85b100ae0ee4015404f847a001c0278192809700a426b80df0052012c4af851301ba009c030404b81ba009c025809f00c3049c4f8404b81ba012c2fa80270052135c030409f89ae00a2030cad70a2e038a025c0dd004e00a406f85b70b9e09a469881d513e2049c289895f01c61e6c64c872f107e464a014c0df0b9e49240bc85f5005201842879151013e123c18e804b068a367c10c409f81be05e42fa82690a1e3ac406e85cf013e00a42db8cb1060e0ffc2df8d170e6208f434f802703aa27c43cd80e282f305e43bd80dc82f3037406f820b2285054600382d0828f066407b412781be075406e8b1f03da1d1c0a880e281bb03741a7800701be09a42e7860d0a22204c3e6812701ba05d439c81990a2e051c20e895b0e0a1374387897f0b3a31ca0a3c19912fa256437582bf1291049e1bc80dd81be173c13480dd0b1e051c09386d4828f037c2e780dd005205e433a81c703b60dec0a3805c838f06640f080f682f3037c2e7858f04d2049e2f8863681bb037463781d503c2037c0ea87cd01c606642e7881315ae03de28b825d07621a942b0874f0f4d038e6268b8081bb09a406f85cf0706183436a80dd1862076a06ec0dd01be0e0c247804b01be09a42e7860d01ee038c0bc834481ef05e404240e38a26037c13485cf0c1a0c7436a81e100f2071c0e5836b0a4a049c0a980f71b3e030c2bd812f046a07b407140f782c2073c07f82710b3a214206ec26901be173c1c1860d0daa17d4030915112e230c40ed834501ee14c42ab80dc87272e1c20e8b38870705841c1850b0daa218c0ed43838bb209544164381933610744ce40df800e211406f87790702026c26b87fd02110e06003884501be1de43b5810909c2124c01140df800e21143e684dd10061e4427284e30a92037c08441d583aa28ea1bdc1f10a2607b21bcc00702bd0dde003895a869f001c4c2433d91a236a401a413383c21674290847f23fe1d1c34f86d11c620e1c099431788f214dc2b283b0859320543ec424b800e2112041c08305920cea0f6c5a10bce1d1c34f81ec847f0f6c96741ff862e0ddc1c6412b8922036a07fca6f013b0d3c04e8ac903ee03fc04e8ac904fe1aac34f8c3b1c6203f40ca8199025503fe0ec8ba301fe1adc64e8dc1032a03f4095cba105aa2dda07fcd7d09c22e5a04ec34f06f217dc1348867067a2e5c11f86930d1a0bb464c80ff03fe142c6f9917f00fa0204142824b032a04ac04e85031e1646ca07fcba101fe29ba11fc33d172e08fc3ac8a068427163c109423f847e17dc1bcc379171508fe484823f10590de620e8b3c869f001c4c9433d84d2163c288813b16ed07fe1ef899304d217dc2e68d31172e35f40668a6f03fe1a4c3818b3d16120afc24f43218b1e12a42e9858a86331dd40ba41cfa4e214d2006c03f039e1a1c006430986b220320fac781127106862008440811b02343ab41479e1e06840a3838103ea08f478781a1028e0e042d9801f00660c220d0c509090608f427084d7030606840b381928343138426b850909060ee40d04309806a02846bd430791661ff447b42dd8bde2b92133c30704ce2c3c8a1851306122c2c71e800705b90c2626b863e860f099c5878007060d099e56d8a2909c62c045188309138e16840f1831905a623344258adb083e0e2420d8e7315e211d423c826716150c662c685ef07da2984188c5cf189610d43d48d8b08d50c2612388cc860f2c043fe895085bb06544cb42d385a60b72148c58f05210b4e184830715c2138c5738ae905a6124c5714309860e13845704307944a07841698ef315c50c0e0b0881124950b9e2a885c685bb001c4a242d389ba2ba4003894509ae1ff457042d1922e107448942cd88560192162c05f00e60d2490842bb87a20f4c1c88446856b0ce419b80830595038e3e389d9056a283428785f5083a27e41be878901c6320c5d4855e856b0b14278805d93b2180418e82b5141a14b4503850b0b9a35bc2f987af13ca01748cb82b7123a27644d1838909c2280416684771c3e1bf215ac9a3000e247415a841f0576186a15ac2b5000e24740f08d9d0bd6) (ReplayFast.packedGroup 6 0x41c474c802f0a8612ac0dc851d22ae41da05fc00f20de004c8368349089a118c83883710dba198c2e28f8a809f018c007906f002641b414e83490d72483436d8081089a118c02740818c7a003c83781a10619018e009906d001e41bc01b8f15075a39140608f8a8027007c00983c300c645a426e804280f72304220404387860fd2009c36308c60e1426d9168801f003c75c8ff501420204021400f9fea003c83a8123065241c4009800f801e41b475e804280273fd483a801301a9003e7fa800f1fbe047c03780db01ba0ca4838807b003e02fc0dc80ab01bf04bc83440bf8686017c22e8c0e801f036c06e832920e202fc83582ef06863fd4196804300f6007c6598cb5025a02ac0dc810f0bc611940ce83ad1f16048400740db865241c406d8ff481bb0ca48388ff506be036e83a80130246035622c8134818345b470a40138cba030406a865d0182036c83a80131f15036e05f906b05de0356345906c81830eb405f906b0086182465487bf20da0f0c04e9074817f0cac05f8eb880870354838907301823ae4195906b006e010c78a40d581820ca475c40c1a0e600dc78a80a1064a41ac1d3829f1f1502fe19280a1a0e200dc78a8ff51f16048422e808a813f136c8a9409d806e3c541d68eff1f15024e01b8f151c2a3b943234081806e3c541928329010241ac75c862d0c5e47f4331809f1fbe024c04e8f2c813f00dc78a80b5102e10641244093806e3c54049812d081a03a404ec3ad013738547c54093a0da00dc78a907500b7048c02d8dd31f15020601b8f15065201fe0a48eb880f3007c03c8ba920ea00dc78a835b1fea0fac0918fdf081204d432f8e3e80c7018c1518d7905ca0d8c03f81130bb211c203fc2a3009a190a031d06b006e3c541d4844d00c63e2a03bce1318920aaa031cff5006e3c54835804701a9010e7c580b31fea04842594037808641ac0319071006e3ae47fa810b1fbe047c002844d026a19846448e131c0d018e021906b006e3ae47fa810b1fbe047c0888005089a32cc65a8e07007a04d43308c8900ce0bfc1da9072808700dc75c8331006e3ae47fa810b1fbe047c002844d026a198464480431c0e0e8c67040438086381a030c32b00c60dc2021c0371d723fd40858fdf023e001422681350cc6014c0404037800a01f4021906b1c0e026c7ef8077018200dc838806101260e8c18085d9054641cc32681690fee0fbc1b2403781363f7c0868ff51c0e010c8358005196632d401b9073065e0c8a01bc037196632d4197807f22b218bc83a8663075d026e7fa8e07006e00142268c6b102d024e2398471050e0e8a047d077037e4182021c0051f16010c2268ff518d61712040c62318ca40ca034c2c30c3d007e00f80811d71018e1a0906e803f381c00f80618f5a00dc3a2405b876e3e2a027c37120e1012e02d8f8a803f007c838804b20e60c04703404b8096007c8388097196632d40309075009e41ac22282a319ce0f041d68f8b02523fd422c80691e2a0144031906880d31b0470a40638126025404780a104f5013e00f804f20e1018600f907100960a1c835804f85fa381a025c01f074500be8da802382423e2a00fc0ad1d72381c647861f1a9a381c0568eb9006e01fa002c02f0056001427280070e71001600f8215000a008c00a834e805f00ac00f8215000a008c00a802f00c202fa017c04b005e00ac011801f042a001400a879b0d4246143ac804f15ad018627281da809f1394637404b89c200ac00f8215000a008c00a84e30ce900be0158023003e0854002801502d61b5401784df03a900be00f8023059200ac0b5850f042a001400a86d50dde09ac0af81df184e126a015c02b06f20014011802b003e085400a86d509c6007c0ef80230056126c61381d48057008c00f802b03b2181403487908057007c0f18023028e0182011c01f004600bc011802b000a075427084d700c5008e01582c90212092c00f85a1000a0f9c01181951c7a144c11381ab1039008e00f800507ce18140ec84e1004500ae002801f00560f9c16481e3009644e491e8197000e21140b08691186e2d2411383530e81012e00f86a1230a1d64125402b803e00ac017c31d0a1607b42898b4b0a02107c0ca918f237a44e2015c01f055e001c3a389bb02bd007e00f81510096007c0158cfd03b21e84002804f0c36005400e831d13e20e3426b8513139e00ba027c04f09ba00ba027c01f0702078477984e313e1012e00f8005028900be00f8bee8057007c27089f1003a139430d401f800a013c003804b003e05ac39c802b0f9204cc05f850b063a026a015c0070e7205ac01580bf1b82058426b8ad68057001c39c816b0912135c0428ad7032a334a00fc04b249200ac247831d013a061c24484d7010a209c00f8153005e02041658e18805f257c29984890b62142c0e7802f025e08d204ec04b00560c7428580050137018c0d7831d091e142c15a915f070a0d6c5a5408d863a142c1a280db038a1a0c2b9841506b6086c3ba4063863a142c2c7848309c6071434185f9082a07fc08787748057012c0038005011a055c030802b00c6026c26e876110da081204dc0051379018e002804b011a055c003802b03c2018428b81990b9e12ac2ce847f07ca276c01f80630e2216342d682450e1a427c1c38c52811b012c034c1d9000e09fc35586af0d52))))) (q (q (q (ReplayFast.packedGroup 6 0x1384455889d00560fa429d4079800a22746b78078811f001c45687fd008d01e620d88a080bf023c1df402b8056099c05b80e500be22bc03c88cb0056099c28385cd04d2185a072c05f115e032c02387fd119d017e02f88cf0056038a02fc0e500be491439d86b1113603a613f81ab0d4d03960038767008d00ae02f80e5119e037c03c88cb0a12163c07288cf0b9a22fc015841b118635bc542889b0ca6289c45740e589c6039444d80cb008e078404d8ef31721039645781d9000e011c44d88af0cae03760b0809c80f30374271807881c713941334079800e011c04d80e304ce01e444d40e389ca037602f80dd04ce138446780df8ffa026a06ec8e3119d036e2cd8d5e81ab14240ff409984860262063c04f133102ee1bf80ba818304f42cb40bf8b1e03ea05bc4e10135027604e809a81430764543409d89c6001404e84e1016e135c27082670142450c289814304a238f205bc21309ae050c8a140a1941e076431584d7145902762708add04ce28cc0f0858f0a22106c57985cf150a2a1c0ec814704fe2c343558483010a1a7c0e0409b9456028404d8a7f013a2c0c051c5951b2e1a9c0d5861281370274075828b01350276272809b8146270404d8b03013a001204dc5950b761cc404d8a7f0196252c51582690111028e00280a3083e08540e18b031096231a051c09b14fe09a4065894b231e1d1c0448a2a8143001c4a5409d848e231a04dc26703b209fc0d986ad0a321ccc57e924509ba2c0a049ca7b01d5023e23b85190e8e1d243a586ff0e121854968840b05de151a045c5a50a323542041c5bb0e621cdc33d861500ff44d40638b2080f310cc0b0822480bf001c023c05f00f2221403f887910ea020c43f8877057e2d34023408380fe21dc00288751b1217bc43c8079110a1354440851905ae023c12680830b9244ac045803e811f21e403c888510f63684120838e810721d443c8079049a020c045c4830119020e44082d700f2221428c803f21dd02062f7800480ff017c2c68877000a106c1f685ef062221ea02fc05f110d01e602f84e5110d017e01c887d1092017c43d4077804e01a653d800480cf238c0ba406390ee089c4464061800e254a02fd1430cfe107c2898b4b0f1205d428b800880bb0df4002405b80ba27ba027c9611aea0026004805b009e158c0f8405b80b62582004c9610012016e1f48266801316fc398870f0d3e24b40ba8961033200244b6805b061613d42b4841d04c61f044c1405b98960012004c92d02ea013c0cc85bf0e621c3c34f867b12c20e2402f830b00b60adc2e191ad0b3225841c485bf0e621a7c397817508020d34275856d016e33546f885270862002202fc4f50ad2097202dc5110f6a020c19d807d036e05642548839090a0cf2027c9610f621ecc4c5805b12da0f741c4859902c61cc439786ff0e1e05b4200805f02ea013c23c923905820af42b68141125a066462081e9188e13d202fc16d00b625b44b083dd0311016e4c587ef1306099c4b083e90b7e1cc437f92790cce05b2027c7b702e9012e0cc8316808f13744404039889a001201bcd6f000900be2f69220803f11fc290801e8047145c2cf881c803f06640f183b0801f003c7fa401386ce1502007c04b0026007c8388459001e41bc1a5812300e6303c7c59061006e3c54059802320d6004c00f907108b2003c837834b024601cc1169077005e0dd436d91fd1c2a14ac1d6880b20d900be01b8f150166008c8358013003e41c422c812303ae04dc064866120da47f42954023803e004c8388459001e41bc03b8e06803f004c09180371e2a00e400f8eb90292022c316842123fa026a00fc0470026048c007906f006e3c5400f906d058a47f402d401f809e008c023800f20de00dc78a8013069601cc00f8cb3196a00bc0304039809e008c007906f007241ac14b80371e2a004c1a580631d72019c8368f1300bd019e007906f0696007c6598cb500c20274789864680c70a5c0a48629061901861ab8333021e0c8c2f183850bda0fd202fc047001e41bc009834b024601cc02f91b4809f003c837803920d60a5c00980371e2a3f7c2048e3f0cb6182c2334023808e003c837803920d6004c1a5812300e641cc0118e06808f4184023800f20de007c0dd81bf20d2417c83b807906b611341c240478aae023a01ccf8b0026011c0498038808f0eb41db80a320d9004e00990688047016417f91ed1c1d004e0099073001e41bc01b8f15004641ac02383a7052e381c17f80691c1d00e61988eb8805f0eb46dd8f8a804741d4097801f00460d645d6905f06623ae40d690608047004c839800f20de00dc78a90710142117c75c8e07007201dc180806720d6189c36f8060802741d4009802f074641d4007906f002641b414e834900be01cc00f835908c60e14011855720c241dc0df91b50c7a0c3c274926d237e41a2017d075006e3c540178e070072019c30f8d4d009e0cc403f404f806e3c5483a8e070072019c31386df0c3a004c836907101423ae47c5812101be01d4007906f06920a7430482db00be01cc00f86fb037202ac1b390770a3a0dca017c02f001e41bc009906d06920a7403180bf0102017c039801f004646d40dc804f00ea0c24834404f803e00bc1ac800f017e498a017c00f20de004c8368349053a018c05f80810db2013c16d805f00e6) (ReplayFast.packedGroup 6 0x1c030877301ca24c2071c0610116038a06fc51905cd029626e806081431394030409389c6018600280610126070c53d80610142491439d86b104ce001c052882312610296030809301bd0286030800500564914397913f05321e24169841f0b3217a2049c495013a1384133800700c24914397913f077e135c4a6406180c228cc0fb80a501262a1c13380a10cae05840864093800a0574109809282bb032c4a98a33014a2c340f0814704cd029635e806109c2026c0b08a331b821adc64e80a5161904c60b781ee81eb299c0ec8a1880b7016c50540b3816604c201cc0f502ae2d5c0b08039153e05745b081d90cae292a0aec4e502ae2d5c07f80070ffa25a20abc4e302ad00e601c815d09c62d5a0aec00712d200e43e68b5f1862292a01cc0ff02ae2d5c013803914f62d3a0abc0ff000e25a458a82d307d2144458a858f000a106c5a385cf150a292c5138a9e82a3054426e8a90824f054454884dd02ae2a3c54b87fd024d055e464815182a22a5428c9143152e055c2718a8e82af29dc0a8805f1529054e0a88a9502a6124c548415389ba2a5c26b801d151d0546270815109ca2a5a0a8c00704a62a3a016c243005905364588a3a828b15c42c78f008003000460741438002110a0a0c0010de104de0009258826b000497341318002101a096c0010959045e00092a0821f00042ff40d3800233b205dc001242102ae000860281230004396408d9d7e03fa042c4e311d901e626e897480e725e43fe8b6e80e304c489a406f8bae177c1468bda80db130c27340318b421292004c005006224340038047001201b44814009801222f413485f70b1e1444758883a80db30c40204031801222f4134850b00621e3446f8005083617dc47a915122fe0c7421b835d010a153c05d80aa806300140188009117a0df427089030a0e001c02384db14f6024401580ff112e167428981df02e621444758d6f11be0e2c47a403189c2001c7634009907601e400380470012243c2708ec7193a1adc6e080fd032a0b544864009800e011c0ec827f0cae1aa4763913f077e015a000c0011ad200c40a1867b00e601bc000806d00e20014142883d000e08cc004837d022d00c6036806f0cf601c441e869f09c200c2039c073000204b4046800080e70004039808da48a0234398407380020a0c09b800100e64914398869f006101ce00080730ac215a42dd87310d3e1384038825d0fad01ce039807109e901be09a810f0e621a7c037814d0062034c003869f02821a7c3878d07028a141c2fa82110ae615c4150800081a71cc4003869f0466054418980d282a31a7c3e88313046505360a680070e621a7c18980010b6e1384063414d89c21f92069c41b0fa901be087814d0e621c3c03980711a921cc4037808d800e1a7c0a2406f80de034c046800702a1023600080270e621a7c18981530faa1cc434f83130002009c3eb85430906135c04641538836142c40f858f150a00120a8c001004e1e94241854309ae1e6420d879f011b00142fb808c829b01a4087414984620734117414582ea0c4c3ef41438d3e001c0a0c3550f4904de000807300e212c4922410f826a1cc434f810e826b4914000412d8506341a087c0070f260c4c3e5403180de01c413087e4800300c433c8c99000201bc03882610fd500c60008135100a01b4038883d10e2138442c82850259000600285ef00e601b40388001057248dc5fc8cdd065225ac2384001826a001c09b80010f261e3c94081430f650006000871d0281000609b80310d9605042f7844d000201bc123880f1096107c087831303c21a8435191850d321ba417681450f7a1fc440c85a71c66087c8c4414580e201b428785a90e2a051411f87f5107a20da0a2c06d00e21fb441e8266821f01cc03687d10f9e1f4c1ed832706663b7a018c06d00e2050438e810f0fa21f3c3e983db006213543eb82bf0d01043e425841f00da01c418986a10d461ba41768285021e1fd43fd87ed0fe208fc26a8714821f01b403883130d460bb441e806d00e20c4c35182ed050a0512018c7cf0fa601bc036871500620b5c76e810f1fd1051627284e310a504de1f983ed028a04dc3cc414580de01c40a087930f3a1e3c0a187b309c21e9420d879f0b3e09846d38abb0d46107c289870b1696088a0a1c06f00da01c441e8679193209820a0c06d00e21dbc3b683130d460bb4142883d0efa13843c3413780de01c43e8860702c2138c40f413581ca00142fb88330f1504b600387b8824f001c49940d98152036208cc50f18a9043604e89528213128c02040fb846e1d62072c25501c903de25391f080ab0ba4175803300a903d6003896881d70afc5a640e58ba2001205bc007018d023e003895c8083001402084e300f101060038047008222a408c889d005601e44528161011e0fb444f815d09ba229a047c0790bde163418880b7113e22ac0ae808e816f02dc37f871f0a2e39b45908369095e2262020c041114a138403c85ef0232120c26a808c808300ac02082bf1139010624a8007008e01e4964848f0dfe1c7c44e841b11421f34020889906d20df489d88aa816f48e40038161008d023e26c88a680f302dc397913f011e22ac456859500f21e9c4544079805622b403c889f07c603d40c488a0811f138404788a4816f4914456407980f222a404788a5115a)) (q (ReplayFast.packedGroup 6 0x6c43aa8c9a803733d42c785dd003616346a5803307ea0eb461c803d1a8e0d040298cbf025a048463b4053831e343201ec0030bae17742af803d002100ce00185d70bba157c2c7801b002200cc6a3803d865602bc5d48d24806700442268d4b0006175c2ee855f0b1e006c2a1830b0682458438d86d9052618f4186830f1a4a100427480d7175100862c785dd003600ac00185d705ee00841be8119007a1c6c6ac803305260d2402c805319410166019858f0b223a5a029ccfb18ca187469586b303a20c3c0d584e90346337a01ec011065602bc5d48d2a8043163c01582f700a616341fa802119f630fc01e8d59054a0cac3c28c0b0362328201ec02b05ee0d2467d83ad007a3314096812118f9008601582f700a60cc4008858f040e177c0108331064a163400883f50b1e177400d8003080210fc10681b900b230f4604405980b20d243f186cf0c1632240698c8f17da04845f840538022000c2b785731ace0d641be832507a201ea01dced901c10046001805d0022000c2eb85dd0abe00ac01d806b00c23bf42eb858d00a5018601d80110bae16345ee805388e20fd2028cd371a720bdc5e7403b8bba000c26d813922a6175c2af80c9066d00461eb80108007000c015401195d60012001c0610022000c2c7856f0b1a00ec5ec8bbb037a01445e78053176e139c09e84ab1dce06c4335867319462e9c31e923f1e3e0cac5e8814517aa0d0c14e82c50fc60c3c170842909d22f847538bca80a700ec770405180763b84001803b17b20bbc5e8858f0b1a139c2618be5068e12ac030801117762edc02881348077018400880030b1e163401d8cc509ce12ac68981910162328201dc06100220bf417b803b197632fc78f805317ee06c4643403b85ee0bf401d81911a16014c686403b80c206f418082fd0006163c2c684e700da00ec64b8ca51e3e03241438bf31956329c610834702521b5a036c4ab0161018600880030b1e163467d8bc3195e018430e91df00560bf417b8cf319ea014c06484e7191a3bac74d406199c2384c679858f05ee33d41518f1f0c9a0b32028cbaf02422ed201ec18f1a25004606e80a5000613240c7801080773c14650401180c200aa001c06f007a163c2eb858d005600ec27384ab00062f0c5ee8bb700a22f3c1788bd1098613245f28bbb1dd200140d8866b174e18f403a80ad06522f540088bbf03920c242374051976e2f0c1988142800700f401d802b00da000c65282ff192e0b7c028809a8007163c2c6803d0076139c255806d0992130c037809501520b7c78f80511dae000c60a40a9805601bc01d858f0b1a00f427384ab00da130c264809505fe04340588cba812b0d5c02c8cff1ada33240df80c1036219ac6518c0d0c7a02b41948f1f1aba34f4008834d19c602ec08e8bac80db00ac089815d02c500ee2c7858d09ce01b404a841f01c600f425580a9192231c467585531a3a00ec09181bf047604da054c18f015232346368d05195e30ac1a98eeb012102a602c80a918c632ac643812306a605045de8116815302a41a9834b1ac606c41948c10815302a46338c1d025204d2054c123026a334461281bf012101b604a806f007a0d6c60384c5083e15bc2c6857300da12d405485df02d20e6c13940a9848605a204ac06f01c600f409780f100de00f404a80a903920e142318ca71a0206ac672412f807a163410a8f030326090c1ff84631a0232046668719188903c62c7858d01e204bc6538d0109ce063c2558ccd016302c4774412f8b1a04bc23183cf04f103c656f8d19025e09e2071c03d176a038c2318be1014a048c2c7858d09ce12ac01e8bb717862eec0d88135174e0d2c1948bd481c72ed42c7858d09ce12ac5db8bc307fe0fd41d68baf024202940c98bbb01de3ba45d58ad10cdd01be0378bca814b063c5e3406f82be038c06e84ab007a01bc05280f10aa605a2052c18f19de319430e91df1dd232da037c0cd0ade15d40b584c90aa608d4052806e82d700ac0b480ef02d60bcc686416b99de348419881b117fd05a62c683ff07f6118c09c415f807a324a071c0e3007a00ac089815f17ba058e67f8d4f05e634f419881b11819057e5e5815d80560bfc17c8d3719ea0cc40d88c0482272edc64d82f91949038e01e858f0056038c5db8ca505fe325c151864d0135038e06e84c90986038c697410d97860bfc67940e38056037425580e31786341465782ff253e33cc8ef83310c3a323c5fd40e381ba00ac2c785dd01c6044c1718ed70006193408682ff028706c45d340038362000a086c1b11805038e0158f1f01c632ec17f8bba81c712ac09e8ee723be18746328bca81bb163c2c684e6814b03bc60b403d832200f4685858f0b221d5201ecbc7007a029468e8ceb0b1a063400780dd00560bfc68b80e30d160fd46888463069a346463881230285038e5e38ceb1a3a0f0c68c8c2f06a604a40a140dd8b1e15c42b7858d168902960368bc71a1a0286179802a80db163c2c6806c813b29d428b8a7281373b5c60940698a4201a2049cb930a2e2e52034c5191731018668982f71a1900ae00380a500d200ac002809b00c101a60348093000a01842d689c30056212c06e8d928137096416e409380d202944a6406980d20284133809d02c23982034c0070142099c28c80930b3a24446a880691261024e07180930136) (q (ReplayFast.packedGroup 6 0x51c0998b9d09b603fa000c03716ba31bc534859f00ae2b0c003898d03c200042f487470e9e1a7c358825f00d60a02000c007131a07842cf840110aa107c21880010d1e1a7c0fe81fb04ba097c05a8045027e03f40808413082a19541c380ab0da2120418e8b9a800310c42178057158611342cf88550d561d1c140827f0bce06fc000405798de09a413e85cf00e617dc5008007131a077c0288057173a2e6c0a38a6880e729ec561406b880229a434787dd1c7e195405a924b008a101432e8641023e18e202fc05f15461394035405f80d600ac0378a9d09ba017c01c406f89c601ae0158007126a2a940358a9d09c22a8c09382770836004c509820503122a82035caa5000e1ff449a4003800603da02ec003074101660018a8480af000c3f04053800605c2028c00305b100f60018e9e804f000c5f340258cee275a010c025003a00840028003002a09a42888a85027616042bb857f0b06004c19080c50836387425781a902ee0a1c25d848b0d3a1342012c02700260074010841b248a1cdc30a802513ae001410981531472135c4e94025803a009c009841b248a1cbc89f87310d3e1a3c003800501ce1b248c78513083e38f41c68195064a0cac2389139004a03348c48922804f0074241823906890086270801d803a00840158007002a009c09383e919aa46b420f851308362d2c0094027804e1e8c48c895b07d21d6c8f18cd5235a1cc4397873b083e048c1a9869f227e1ac413f81bf00022ecc211896700261f6c7138928804f000c00a802707ae0fa400289d1147600f4355893f10460d8459a403d8d1e1a7c0448ad32272176c0d58e7508dd009e8c987310e5e1cec34786970d622b4c37c81f9024a0a0413f859b01b621bc1108121037a1fa48d68cd506a60002010c02100a2000c0138269000a17dc3ba88ff00ae2292019c41b00250086002800301960084013898b0bee09a44718318804317d439a80048027004c271805d004200f4015805d00422aa40098151057e014c02c89ab0b420dbc55385ef142a052c55685cd0a16465c019893680a701740108053007b00f4557405380ba0084554801300a61374555405380260174010805280c30874015405980b20176072801280b3004c015802100ba2aac2728aaf00b22a640a884e301d62aa2029c05302a101660158021002609142728aaf06da2a9c1b7805d1556054402984e31551014e01582bf029d0086003802100b2014c4b94059800e008400980790042004c272806112f1012628b8174804301bc00980210092016400283f300d501be04080128093004c02c804900db091c002404980b20014009880f1096139426e8369083e27b48bb89ea804300140248059002617bc1f980212312033418f404980a60122035c0210eb1012602489e880c3017c015405d89ba004a02cc013008201640b0865703b213944794059810a004a029c4e300250126002801309c6004c12388ec807b1394009c03d248a004c397913f000a1b0c8cf4013807a001c0298073007a01643fe8013000e012449b405980a6001c4b98013155200f40518a5080a7004c0298aaf002600f426b8aab0056049c1f4866480a700f4003804912f200ac59183e9144e2952024c1d30079004e009804914a2001c4b9803d04d202246b4404980ee00f2009c04900a600f424a800704d213844bc8b790026015e92287310d3e19b428f8ec080a700f402888e311e101461e680048093084c002403d807a2df402484e116e1012652b803d16fa00142f9800712f60584925868d0f120464021d13f1bc900f601e8b71008614445bd85170a86295c02484d724ea06a2024c0030a2e00145428ab1028e15946a840438006173401e8b710a2200145428ab103b206cc28c8056807b00f4003855112f500f60018a570e8e1c7c003897b02c2078401e8c2724962dec34985cd0a161c0c01d84990a8e2c842b08ab10bca11445428b6c807b25ec0ca8cd314ad00ee2898519011900ce15f8c1e80431a3489f8957231d006e15f802a802729442708a548023106c093400380360014008802b00260be4180800306fa352a00dc0110056004c002800306fa175c2ee855f01923bba009c00300ba004401580030bae17742af8bd905ea0bec5e880c9179d004600d8bc700362f74008858d00662f440158013179e0bbc5ec846307ea2ebc001855717ca0d445e181bf07fe0eb40778bb501662eaa009c58f0036000c2eb85dd004200ec198804d0656157c16580110ae2177419f850300262f2a01dc01b17862e9c0d88ee1176d008626d80028037163c00d8021006633fc69e8f1f054630343c281b1194900ce00880030bae17741e1803308c601ac2af4021803600ac008858d05fa008401d8cff0786118c1fa403b8036000c04f8011003600ac17e802100060df401985571ada35741a68c43037e345c0c88ca5012231fa019c58d0085008600880030bae17742af8ccf1acd006e01580030036008417e82f31a9633d42ab8d55037e30e40198c9b036230141948d47069a024463b403385e606446864021805600ec00880030b1a01446798d3708c6155c1fa83ff1a860eb40df8351186a349c62c8c3519e6000c2ab8d43037e008464b809118e9008600880211806042c41740218bba01f4024833a8037163c2c880211a9e33d400d8331180a) (ReplayFast.packedGroup 6 0xa600c804300a600b401481470836016a014c0530062106c0ec8028806301dc02785a1028e0044285841b00a2027c04685190ee600c400080fd09060714009402d808600640198079008a00b2014cb6b00521d94008808d0a2602ba022c7c303b201140004043800e010a028c50b013e122479085030a26065410b40438032031c037806700d2106c058811a8033001400c800701050066003801908361e2420f809b00fe0e242cf80370bd21d2437483bb014a014200cc04300321a32021c09d09c200040b081fb0ad2127437e80198f12010c00c409d800e0274041c02700ce138400081610a1e492c35b86930d1a06540418703227e0ac204ec4e1016901ee04f868280b3167400e400b890603f404f809d193e0e340ca85130016073c55d807b1afd012e03380c7009601bc0ec841b016206ca025c0170a16012c02c8004816702cc87840b580360002050d0e5014243ba04cc09900e500260728008816743dc2048fe48097173400bc017009502c60638513002e146404680af813e3c82009c09f002500ae17c802a815b0bf401540ab85fe00aa054c2f10055029616b802a8027105400940a3882e004a04fc31d002502760828012813710d400940998722004a04ac50b01b102260ca8c9e809701ac0088089018e012c04689cd0b3a1c3c6394093803a0002025c4d700960002038c16105ce144c75f8195226a01c435a867c80cb2d9c3cd405383c2077c016405189b60232022c029003b135c04640118022004c00280450b9e007402984e100a20004135817502c2492c64e868d01fa1e2489f8def09b605f200ec01d00ca076413f86a9227e0efc046800702ea195c0b0805789ae0002008c41b00ad000600880008077004401d40918022027202dc01100b5023600880fe811300446d94085802235aa041c01109d90206008871680ff00444b740798022288203bc011159d01be008894080d70044497406980222472033c01112c501960088acc80af00445a0405380222e92027c011136d012600889d8808b00445394033802229d2016c0111345009e0088a42804b0044506402180222d0a00ec005001300442fb88330011005e02480c6802b01a40494011800a00740198017083e005400884e10101005e00880150906253c3344015803a004400b80210029005e00e80110042007400884e10836004c0128027248a1cbc89f87310e1e00b43f38a710a22135c5368017139a15ec2c28589073206540988487017d00b692287370c2a28e40ec8b5509ae29aa013d2450e5e44fc2ca8a1d0f4e287a012c01d0836004c92287310e761ac4397868f0b2a0044270804f24961f7403c8159073e0e9426b8e1f0056144423a813109520b1c013806f004a2b1c23f8aca804b081412d8ac4804317dc20d80130b9e0a4200ec011003a049c109801109ae00442708020803b0044270801d0022135c010c48b2285007600884e1009e173428484831e1e04c400e91930e6e1cbc30a86e5004200ac012815909ae039c02b81e500a6209c18e8013005a028c51c8a3c805b2cec1c78b18804b464c39b86150e6219ec0278257148201fc00840218022013c2ca802102b2020c012401d8022138400e802b0022142424181311e1e17342ca83e3005a491439b8615008a056426b80e703ca015c029815714722c6202bc01109ae491439b8615009e121c0ca86a7147a28e45204045a48a1cc434780110a12120c0988f0f0b9a013c92581fb03ba015c022804080af00440418b18805b00444eb8077004100760278215055a008200cc5f302310046003801d00324914398868f00222a3c39d86b1009e01e40a6401d800a29ec00e4019803a001453d804f000a006406880cf248a1cc434780110b6e015c121802b00ce2864925815b00ca017c14c802d09cd01962ca80110ff20fa492287370d8e1cbc10a83891c3e01ac55e8187001e05fc33591df021e187414d82cf00ca0c12035d2450e5e1b94008825b047e1b0c560406780ae00140158067002249141f4872f0dca106c00980b91492040c00880f50f12136c20f823f14c5019e051804e80af004402792450e761ac4398868f000e229403c829480334914398868f009e1f7437081fd040215a42b5808508360eac00982b700ae001400885b70032299c2f9837d0c2211cc21a83fa8033491439b8615002200645328a7b22f22d9450c4057a48a1cc437080850836004c2e7804f0d1e07f42b583ab056e15a410087dd0e6e185400280110486015c53383cd0032286453282032275015e1be80510f8a4a043c487af0056044475e8288809f00140038057009e019c0038057009e01ac0448213024e076431584d7011d0226019800500d6001c02b804f0112107c41081750906253c035800500ae3694044c007009e02040ba853b010b0fa401540819b2a499c2848483042604c408a81671072135c01081e50256060c0f880c30af62f3411a406b80220ddc0038057009e02042498987083601ac0094081800e019c0274027a45633c45f5802680f73c94009407981d2492a03bc159010501ce2088012802301dc003801100ae49143fe873b0dce013a008c0070022004c3fe92450e621c3c02b804f123e124c219893d02ea01ae11c895e80af248400240458132014a01bc3db0055000623d8a69000e26340f080011736)))) (q (q (ReplayFast.packedGroup 5 0x3ea02ac0490096000c0088ea9001e4342029c9e313ae029401b90ea80970da40258004800300040024051803e03e2027c013219d0026004820e809b00244354001851e0002025c73f000101261b68000808b4884000404387e6000201dc5ef000100d62e08000806716b400040318b560002017c00900bd00b600481268057002445a4029801224f2013c0091275009600488b680430024444401f84b20002007c00904e50036285807a80070004001806d003d000e000800f001a007c01283f11a2a001c2e084dd09c60bac03080031e221e12007c0090041003600084e51e0e003c0009041004a39042e084dd09c642bc632861d0d66009c8748061040e3c640d88ecb00ea01341958335006a43c414982a906920c3c014800d0d0e0aca014c4e9030a068c01f82b2804f000400f802507e2345402a805d04524352012c00109ba43d400f802522a6390405590df088a35e41b180990166000407685d91b9e0ce2012c02521e9008618d90d4803f007c87a8021004b43a40158e4080433904000801122a6007c87a80ab21be11146bc82a30192025c053836306da00bc91090f921ee176c80780bd08ae093c0cf401f8002001400f844d201e001c2718f191f5e3a8c8208c011c81007e0008005002217bc238916900c100761228000803316742cf8038802f138c0004013a1a202a486b401189ba0002005c4e5000100260048004800300140048019000e012c008800109060064285801d0016007c00b81270836135c04f81830026071431986e3041201ca00bc1d9104606cc355803b0d3e39a2000c00102c2000400e81e10022492c965868d0d1e023464c86ab0912005c20d809f1cd2327a00bc00b1046049a008c011000e007400c8017004200746188056804307840088199011a020423f83b0803b001c01380790032002c00f806b003a024401084d705ce0002010c01100f20854046847f14721c7c390841b0e1e1c244e68753081603cc25c401d80d601e400e807d0042023428c82e70002120c0ec8a390e3e106c33d809f011206d2010c50b00f20084035401d80f201ac00e850b0043135c0388000803b142c046851905ce000424180d50d06106c04f400b803202dc00c80210066007400881e10a16002c12e825f032a03f420d809f18f2004a005c033003a00440f081f70d424614925841b010a002c02c8000803b07840fb8dc11bb6066404286a300021c2c4e6801c803f010c00c801f0042049c0228048803f0064016804300a600a401285a10836002c008801f00ca024a005c1f700a2142c04f81af002603f40058c9d010a0002009c09f0a16004c05185850389) (ReplayFast.packedGroup 4 0x8c6a881750a260032013c049000e14640178d51004d00be96884770dfa1bfc379871f096e2c84052802e8063001400b80010086001c023800100862404016c1610211004e012841b001b02542858011013e00340aa858700250096002801700220124003802d004a256c4b0808f12aa146423b80a508161c243908b20804b001401680170022000402188d911ba037c46b40098012301a009c00f00660522007c00500220004026800f002e001c021800b006a0adc0238041007a0b2c70280fd1c621a8435287010e9e4b2448083bf11f9003e00880490002003c01d8ea90e85003e0008043002e002c0308369001e2404611802a801f00040218007008e004400b800b00c2118c1b4800f00262234010801b0ffd003e000804311ba006c00740138002010c008806106d2004c61180248027000402180070ee6011a007c0490002010c7d490dd21c60edc01c88e5029e23a2000c001001e012c00180110016004c024803722aa00c201bc013008a1764005804b00060124008804f06ae454c412403180620aec8af83d28027014401b90d70096000c0088ea921a2004c00b805307663e9a029c039029e239201bc00500160044029804900722cec01b800f21ad014e02580030022012475480170016001c0298055014a05945ad896d0036)) (q (ReplayFast.packedGroup 3 0x841738890801b003400b8001001e022c015400f80361532006c005002e000c000800900c6058446b40058006001428c800100162252002c005000e00260008046800b1dcc28c800b002e2404000c01f0001000e00e80018016009400082b70036000c0838013001e0044004853f030a08aa001c2b7000a005c0088049007e005472380ad01423aa40014001801e00940008005008600cc04380170062006420d802d00461464013800d034e427c020819911fd009e0078033010e004401f8009013e37d44134023800a00040218011002e00b447e40198062001402480110032009400b8007004e00e4014841b03b2) (q (ReplayFast.packedGroup 1 0x44001800500022362002c001000623f40008009003600b2001c0050016005c00180010012237444a890100361a52002c017000600040048005001a) (ReplayFast.packedGroup 0 0x7002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32208 : (runProg 6 (evenMask 217) (s32208,get4 s32208 0) p32208).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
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
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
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
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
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
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h8 h12 h22 h28 h30 h31 h46 h63 h64 h68 h75 h78 h80 h84 h88 h93 h100 h102 h106 h116 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u86 := (R u22 Z1076 22)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s32208 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4454,(R (R Z7436 u80 80) u88 88),(R u1 Z4 1)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5497,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2295,(R Z6068 u31 31),Z2295,Z2295⟩,⟨Z3320,(R Z6803 u68 68),Z3320,Z3320⟩⟩,⟨⟨(R u102 (R u78 Z288 78) 102),(R Z4794 u12 12),Z7612,(R u102 (R u78 Z288 78) 102)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R Z5593 u100 100),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R u57 Z2524 57),(R Z6338 u80 80),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3534,Z6889,Z3534,Z3534⟩⟩,⟨⟨(R Z621 u14 14),(R Z4891 u12 12),(R Z7771 u31 31),(R Z621 u14 14)⟩,⟨Z1836,(R Z5695 u100 100),Z1836,Z1836⟩,⟨Z2769,(R Z6522 u88 88),Z2769,Z2769⟩,⟨Z3778,(R Z7077 u80 80),Z3778,Z3778⟩⟩,⟨⟨(R Z942 u20 20),Z5399,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u102 Z2072 102),Z5839,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u121 Z2959 121),(R (R Z6722 u31 31) u68 68),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R Z4033 u12 12),(R Z7207 u75 75),(R Z4033 u12 12),(R Z4033 u12 12)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4570 u106 106),(R Z7465 u80 80),(R u65 Z23 65)⟩,⟨(R Z1365 u28 28),(R Z5519 u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2402,(R Z6178 u75 75),Z2402,Z2402⟩,⟨Z3353,(R Z6823 u68 68),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4818 u12 12) u93 93),(R Z7653 u31 31),(R u71 Z328 71)⟩,⟨(R u1 Z1675 1),Z5621,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u116 Z2587 116),Z6382,(R u116 Z2587 116),(R u116 Z2587 116)⟩,⟨Z3593,(R Z6910 u75 75),Z3593,Z3593⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5328 u93 93) u100 100),Z7809,(R u7 Z710 7)⟩,⟨Z1914,(R Z5764 u106 106),Z1914,Z1914⟩,⟨(R u63 Z2836 63),(R Z6570 u31 31),(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨Z3828,(R Z7107 u88 88),Z3828,Z3828⟩⟩,⟨⟨(R (R Z1070 u86 86) u93 93),(R Z5428 u93 93),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨Z2145,Z5864,Z2145,Z2145⟩,⟨(R u63 (R u57 Z3031 57) 63),(R (R Z6739 u31 31) u68 68),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,⟨Z4286,(R (R Z7241 u75 75) u88 88),Z4286,Z4286⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4638,(R Z7526 u28 28),(R u1 Z41 1)⟩,⟨Z1427,(R (R Z5548 u93 93) u106 106),Z1427,Z1427⟩,⟨(R Z2448 u127 127),(R Z6216 u75 75),(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3415,(R (R Z6843 u28 28) u68 68),Z3415,Z3415⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4840 u12 12) u100 100),(R Z7713 u88 88),(R u65 Z418 65)⟩,⟨Z1732,Z5640,Z1732,Z1732⟩,⟨(R u116 Z2644 116),Z6424,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3651,(R Z6985 u88 88),Z3651,Z3651⟩⟩,⟨⟨(R u1 Z819 1),Z5350,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u7 Z1981 7),(R Z5784 u106 106),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2877 u127 127),Z6620,(R Z2877 u127 127),(R Z2877 u127 127)⟩,⟨Z3875,(R Z7136 u28 28),Z3875,Z3875⟩⟩,⟨⟨(R u7 Z1141 7),(R Z5448 u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2217,(R Z5984 u68 68),Z2217,Z2217⟩,⟨(R u116 Z3105 116),(R (R Z6756 u68 68) u75 75),(R u116 Z3105 116),(R u116 Z3105 116)⟩,⟨Z4343,(R Z7267 u75 75),Z4343,Z4343⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4699,(R (R Z7578 u28 28) u88 88),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),(R Z5570 u93 93),(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨(R Z2479 u64 64),Z6292,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3471,(R Z6863 u68 68),Z3471,Z3471⟩⟩,⟨⟨(R Z490 u106 106),(R Z4868 u12 12),(R Z7744 u28 28),(R Z490 u106 106)⟩,⟨Z1791,(R Z5674 u100 100),Z1791,Z1791⟩,⟨(R u116 (R u84 Z2705 84) 116),Z6476,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,⟨Z3708,Z7031,Z3708,Z3708⟩⟩,⟨⟨(R u22 Z882 22),(R Z5379 u106 106),(R u22 Z882 22),(R u22 Z882 22)⟩,⟨(R u71 Z2019 71),Z5808,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2939 57),Z6664,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3955,Z7162,Z3955,Z3955⟩⟩,⟨⟨(R u57 Z1242 57),Z5477,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2248,(R Z6018 u68 68),Z2248,Z2248⟩,⟨(R u126 Z3208 126),(R (R Z6785 u68 68) u80 80),(R u126 Z3208 126),(R u126 Z3208 126)⟩,⟨(R Z4409 u93 93),(R (R Z7353 u28 28) u31 31),(R Z4409 u93 93),(R Z4409 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4478 u100 100),(R (R (R Z7444 u28 28) u31 31) u80 80),(R u1 Z11 1)⟩,⟨Z1326,Z5503,Z1326,Z1326⟩,⟨Z2310,Z6078,Z2310,Z2310⟩,⟨Z3324,(R (R Z6809 u31 31) u68 68),Z3324,Z3324⟩⟩,⟨⟨(R u7 Z315 7),(R Z4800 u12 12),Z7617,(R u7 Z315 7)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5608 u106 106),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u121 Z2544 121),Z6352,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3550,Z6893,Z3550,Z3550⟩⟩,⟨⟨(R Z651 u93 93),(R Z4896 u12 12),(R Z7778 u31 31),(R Z651 u93 93)⟩,⟨(R Z1844 u52 52),(R Z5700 u100 100),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u126 Z2803 126),(R (R Z6536 u28 28) u31 31),(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3787,(R Z7085 u28 28),Z3787,Z3787⟩⟩,⟨⟨Z969,Z5404,Z969,Z969⟩,⟨(R u57 Z2086 57),Z5844,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2963 121),(R Z6726 u68 68),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R Z4042 u12 12),(R Z7212 u75 75),(R Z4042 u12 12),(R Z4042 u12 12)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4579 u106 106),(R Z7470 u80 80),(R u65 Z28 65)⟩,⟨Z1378,(R (R Z5525 u93 93) u100 100),Z1378,Z1378⟩,⟨Z2414,(R Z6188 u75 75),Z2414,Z2414⟩,⟨Z3372,(R (R (R Z6829 u28 28) u68 68) u88 88),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4822 u12 12) u93 93),Z7669,(R u71 Z332 71)⟩,⟨(R u65 Z1695 65),Z5626,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2611,Z6392,Z2611,Z2611⟩,⟨Z3614,(R Z6932 u80 80),Z3614,Z3614⟩⟩,⟨⟨(R u7 Z723 7),(R Z5334 u93 93),Z7827,(R u7 Z723 7)⟩,⟨(R u102 Z1954 102),(R Z5769 u106 106),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u63 Z2843 63),(R Z6580 u31 31),(R u63 Z2843 63),(R u63 Z2843 63)⟩,⟨Z3835,Z7113,Z3835,Z3835⟩⟩,⟨⟨(R Z1075 u93 93),Z5434,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u46 Z2154 46),(R Z5956 u68 68),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u121 Z3046 121),(R Z6743 u68 68),(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨Z4297,(R (R Z7249 u28 28) u75 75),Z4297,Z4297⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4654,(R Z7535 u31 31),(R u1 Z45 1)⟩,⟨(R u84 Z1431 84),(R Z5553 u93 93),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R Z2452 u127 127),(R Z6232 u75 75),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3425,(R (R Z6848 u31 31) u68 68),Z3425,Z3425⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4844 u12 12) u100 100),(R Z7723 u88 88),(R u65 Z431 65)⟩,⟨(R u102 Z1757 102),Z5645,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u116 Z2649 116),Z6434,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3658,(R Z6994 u28 28),Z3658,Z3658⟩⟩,⟨⟨(R u1 Z827 1),(R Z5356 u100 100),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u7 Z1990 7),Z5792,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6632,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨Z3883,Z7146,Z3883,Z3883⟩⟩,⟨⟨(R u71 Z1169 71),(R Z5452 u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2226,(R (R Z5992 u28 28) u68 68),Z2226,Z2226⟩,⟨(R u116 Z3117 116),(R (R Z6760 u68 68) u75 75),(R u116 Z3117 116),(R u116 Z3117 116)⟩,⟨(R Z4370 u93 93),(R Z7272 u75 75),(R Z4370 u93 93),(R Z4370 u93 93)⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z4710,(R (R Z7588 u28 28) u31 31),(R (R Z164 u8 8) u20 20)⟩,⟨(R u126 (R u78 Z1542 78) 126),(R Z5575 u93 93),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2497,(R Z6300 u80 80),Z2497,Z2497⟩,⟨Z3498,(R Z6869 u68 68),Z3498,Z3498⟩⟩,⟨⟨(R Z517 u12 12),(R Z4873 u12 12),(R Z7749 u28 28),(R Z517 u12 12)⟩,⟨(R Z1815 u100 100),(R Z5678 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2719,Z6492,Z2719,Z2719⟩,⟨Z3719,(R Z7045 u75 75),Z3719,Z3719⟩⟩,⟨⟨Z899,Z5385,Z899,Z899⟩,⟨Z2030,Z5819,Z2030,Z2030⟩,⟨(R u57 Z2946 57),Z6680,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z3986 u12 12),(R (R Z7178 u28 28) u75 75),(R Z3986 u12 12),(R Z3986 u12 12)⟩⟩,⟨⟨(R u57 Z1254 57),Z5482,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2256,Z6030,Z2256,Z2256⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R Z6789 u68 68) u80 80),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩,⟨(R Z4414 u93 93),Z7379,(R Z4414 u93 93),(R Z4414 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4498 u100 100),(R (R Z7449 u28 28) u80 80),(R u1 Z15 1)⟩,⟨Z1339,(R (R Z5511 u93 93) u106 106),Z1339,Z1339⟩,⟨(R Z2342 u110 110),Z6098,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3328,(R Z6813 u68 68),Z3328,Z3328⟩⟩,⟨⟨(R u71 Z319 71),(R Z4807 u12 12),Z7629,(R u71 Z319 71)⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5612 u106 106),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u121 Z2551 121),(R Z6362 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3566,Z6897,Z3566,Z3566⟩⟩,⟨⟨(R u78 Z695 78),(R Z5315 u100 100),(R Z7787 u31 31),(R u78 Z695 78)⟩,⟨(R Z1895 u38 38),(R Z5754 u106 106),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u126 (R u102 Z2815 102) 126),(R Z6546 u28 28),(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩,⟨Z3805,Z7095,Z3805,Z3805⟩⟩,⟨⟨(R u116 (R u84 Z1011 84) 116),Z5409,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u121 Z2121 121),Z5850,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z6731 u68 68) u75 75),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,⟨Z4262,(R Z7222 u75 75),Z4262,Z4262⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4595,(R Z7480 u80 80),(R u65 Z32 65)⟩,⟨(R Z1391 u75 75),(R (R Z5529 u93 93) u100 100),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨(R u63 Z2420 63),(R (R Z6196 u28 28) u75 75),(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3380,(R (R Z6833 u68 68) u88 88),Z3380,Z3380⟩⟩,⟨⟨Z387,(R (R Z4828 u12 12) u106 106),(R (R Z7693 u28 28) u88 88),Z387⟩,⟨(R u65 Z1703 65),Z5630,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2630,(R Z6408 u88 88),Z2630,Z2630⟩,⟨Z3619,(R Z6940 u80 80),Z3619,Z3619⟩⟩,⟨⟨(R (R Z754 u75 75) u80 80),(R Z5340 u100 100),Z7843,(R (R Z754 u75 75) u80 80)⟩,⟨(R u102 Z1963 102),(R Z5774 u106 106),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2855,(R Z6588 u31 31),Z2855,Z2855⟩,⟨Z3859,(R Z7122 u88 88),Z3859,Z3859⟩⟩,⟨⟨(R u22 Z1088 22),Z5438,(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨Z2196,(R (R Z5964 u68 68) u75 75),Z2196,Z2196⟩,⟨(R u121 Z3059 121),(R (R Z6748 u68 68) u75 75),(R u121 Z3059 121),(R u121 Z3059 121)⟩,⟨Z4301,(R (R Z7253 u28 28) u75 75),Z4301,Z4301⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4675,Z7543,(R u65 Z70 65)⟩,⟨(R u84 Z1435 84),(R Z5560 u93 93),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u46 Z2456 46),Z6248,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3441,(R (R Z6852 u31 31) u68 68),Z3441,Z3441⟩⟩,⟨⟨Z460,(R (R Z4859 u12 12) u106 106),(R (R Z7734 u28 28) u31 31),Z460⟩,⟨Z1768,(R (R Z5663 u100 100) u106 106),Z1768,Z1768⟩,⟨Z2665,Z6446,Z2665,Z2665⟩,⟨Z3666,(R Z7002 u31 31),Z3666,Z3666⟩⟩,⟨⟨(R u65 Z849 65),(R Z5360 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1996 7),Z5798,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u116 Z2905 116),Z6642,(R u116 Z2905 116),(R u116 Z2905 116)⟩,⟨(R Z3895 u12 12),Z7151,(R Z3895 u12 12),(R Z3895 u12 12)⟩⟩,⟨⟨(R u71 Z1175 71),(R Z5467 u106 106),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2239 u75 75),(R Z6002 u68 68),(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨(R u126 Z3195 126),(R (R Z6770 u31 31) u68 68),(R u126 Z3195 126),(R u126 Z3195 126)⟩,⟨(R (R Z4383 u93 93) u106 106),(R Z7278 u75 75),(R (R Z4383 u93 93) u106 106),(R (R Z4383 u93 93) u106 106)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4723,(R Z7592 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1600 u93 93),(R Z5581 u93 93),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R (R Z2504 u80 80) u110 110),(R (R Z6310 u28 28) u80 80),(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,⟨Z3505,(R Z6875 u68 68),Z3505,Z3505⟩⟩,⟨⟨(R (R (R Z593 u68 68) u75 75) u80 80),(R Z4879 u12 12),(R Z7754 u28 28),(R (R (R Z593 u68 68) u75 75) u80 80)⟩,⟨Z1820,(R Z5684 u100 100),Z1820,Z1820⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z6500 u31 31) u88 88),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3754,(R Z7049 u75 75),Z3754,Z3754⟩⟩,⟨⟨Z910,Z5390,Z910,Z910⟩,⟨(R (R Z2052 u8 8) u38 38),Z5826,(R (R Z2052 u8 8) u38 38),(R (R Z2052 u8 8) u38 38)⟩,⟨(R u121 Z2951 121),(R Z6713 u68 68),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R (R Z4002 u12 12) u100 100),(R (R Z7189 u75 75) u80 80),(R (R Z4002 u12 12) u100 100),(R (R Z4002 u12 12) u100 100)⟩⟩,⟨⟨(R u121 Z1276 121),Z5488,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2278,(R Z6042 u80 80),Z2278,Z2278⟩,⟨(R u126 Z3303 126),(R Z6794 u68 68),(R u126 Z3303 126),(R u126 Z3303 126)⟩,⟨(R Z4431 u106 106),(R Z7406 u80 80),(R Z4431 u106 106),(R Z4431 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4555 u106 106),(R Z7461 u80 80),(R u65 Z19 65)⟩,⟨Z1361,(R Z5515 u93 93),Z1361,Z1361⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z6136 u31 31),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3339,(R (R Z6818 u68 68) u88 88),Z3339,Z3339⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4813 u12 12) u93 93),(R Z7645 u28 28),(R u71 Z324 71)⟩,⟨(R u1 Z1668 1),Z5617,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6372,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3575,(R Z6903 u75 75),Z3575,Z3575⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z5321,(R Z7793 u31 31),(R (R u78 Z703 78) u110 110)⟩,⟨(R u102 Z1902 102),(R Z5758 u106 106),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u63 Z2830 63),(R Z6558 u28 28),(R u63 Z2830 63),(R u63 Z2830 63)⟩,⟨Z3823,Z7100,Z3823,Z3823⟩⟩,⟨⟨(R u22 Z1032 22),Z5415,(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨(R u121 Z2128 121),Z5857,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3021 57),(R Z6735 u68 68),(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R Z4275 u106 106),(R Z7230 u75 75),(R Z4275 u106 106),(R Z4275 u106 106)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4614,Z7505,(R u1 Z37 1)⟩,⟨Z1423,(R (R Z5544 u93 93) u106 106),Z1423,Z1423⟩,⟨Z2431,(R Z6206 u75 75),Z2431,Z2431⟩,⟨Z3386,(R (R (R Z6839 u28 28) u31 31) u68 68),Z3386,Z3386⟩⟩,⟨⟨(R u1 Z396 1),(R Z4834 u12 12),(R Z7707 u88 88),(R u1 Z396 1)⟩,⟨Z1714,Z5635,Z1714,Z1714⟩,⟨(R Z2635 u52 52),(R Z6416 u31 31),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3644,(R Z6961 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R (R (R Z784 u8 8) u12 12) u14 14),Z5345,(R (R (R Z784 u8 8) u12 12) u14 14),(R (R (R Z784 u8 8) u12 12) u14 14)⟩,⟨(R (R u102 Z1974 102) u110 110),(R Z5779 u106 106),(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R Z2873 u127 127),Z6610,(R Z2873 u127 127),(R Z2873 u127 127)⟩,⟨Z3863,(R Z7129 u28 28),Z3863,Z3863⟩⟩,⟨⟨Z1129,(R (R Z5444 u100 100) u106 106),Z1129,Z1129⟩,⟨Z2209,(R Z5976 u68 68),Z2209,Z2209⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R Z6752 u68 68) u75 75),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,⟨Z4307,(R (R Z7260 u31 31) u75 75),Z4307,Z4307⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4687,Z7557,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1440 84),(R Z5566 u93 93),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2463,Z6262,Z2463,Z2463⟩,⟨Z3447,(R Z6857 u68 68),Z3447,Z3447⟩⟩,⟨⟨(R u78 Z472 78),(R (R Z4863 u12 12) u106 106),(R (R Z7738 u28 28) u31 31),(R u78 Z472 78)⟩,⟨Z1787,(R (R Z5668 u100 100) u106 106),Z1787,Z1787⟩,⟨(R u116 Z2697 116),(R Z6460 u31 31),(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3690,Z7012,Z3690,Z3690⟩⟩,⟨⟨Z864,(R Z5375 u106 106),Z864,Z864⟩,⟨(R u71 Z2012 71),Z5803,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2912,Z6654,Z2912,Z2912⟩,⟨Z3939,Z7155,Z3939,Z3939⟩⟩,⟨⟨(R u22 Z1197 22),(R Z5471 u106 106),(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨Z2243,(R Z6010 u68 68),Z2243,Z2243⟩,⟨(R u126 Z3201 126),(R (R Z6780 u68 68) u80 80),(R u126 Z3201 126),(R u126 Z3201 126)⟩,⟨(R Z4402 u93 93),(R Z7289 u75 75),(R Z4402 u93 93),(R Z4402 u93 93)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4790 u12 12),Z7605,(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1604 u127 127),(R Z5589 u100 100),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u57 Z2512 57),(R Z6324 u80 80),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3527,Z6885,Z3527,Z3527⟩⟩,⟨⟨(R (R (R Z597 u68 68) u75 75) u80 80),(R Z4885 u12 12),(R Z7762 u28 28),(R (R (R Z597 u68 68) u75 75) u80 80)⟩,⟨Z1827,(R Z5690 u100 100),Z1827,Z1827⟩,⟨Z2758,(R Z6512 u88 88),Z2758,Z2758⟩,⟨Z3762,Z7065,Z3762,Z3762⟩⟩,⟨⟨Z935,Z5394,Z935,Z935⟩,⟨(R u102 Z2058 102),Z5832,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u121 Z2955 121),(R Z6718 u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z4022 u12 12),(R (R Z7194 u75 75) u80 80),(R Z4022 u12 12),(R Z4022 u12 12)⟩⟩,⟨⟨Z1296,Z5492,Z1296,Z1296⟩,⟨(R Z2291 u106 106),Z6056,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R Z3315 u127 127),(R Z6798 u68 68),(R Z3315 u127 127),(R Z3315 u127 127)⟩,⟨Z4445,(R Z7416 u80 80),Z4445,Z4445⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4462,(R (R Z7437 u80 80) u88 88),(R u1 Z5 1)⟩,⟨Z1317,Z5499,Z1317,Z1317⟩,⟨(R u46 Z2299 46),Z6070,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3321,(R Z6805 u68 68),Z3321,Z3321⟩⟩,⟨⟨(R u102 (R u78 Z291 78) 102),(R Z4795 u12 12),Z7613,(R u102 (R u78 Z291 78) 102)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5594 u100 100),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2538 121),(R Z6340 u80 80),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3545,(R Z6890 u88 88),Z3545,Z3545⟩⟩,⟨⟨(R Z623 u14 14),(R Z4892 u12 12),(R Z7772 u31 31),(R Z623 u14 14)⟩,⟨(R Z1839 u52 52),(R Z5696 u100 100),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2770,(R Z6524 u88 88),Z2770,Z2770⟩,⟨Z3780,(R Z7081 u80 80),Z3780,Z3780⟩⟩,⟨⟨(R u84 Z945 84),Z5400,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z2076,Z5840,Z2076,Z2076⟩,⟨(R u121 Z2960 121),(R Z6723 u68 68),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R Z4035 u12 12),(R Z7208 u75 75),(R Z4035 u12 12),(R Z4035 u12 12)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4571 u106 106),(R Z7467 u80 80),(R u65 Z25 65)⟩,⟨(R (R Z1366 u28 28) u31 31),(R (R (R Z5522 u93 93) u100 100) u106 106),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨(R u63 Z2404 63),(R Z6180 u75 75),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3355,(R Z6824 u68 68),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4819 u12 12) u93 93),(R Z7656 u31 31),(R u71 Z329 71)⟩,⟨(R u65 Z1689 65),Z5622,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2589 116),Z6384,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3594,(R Z6912 u75 75),Z3594,Z3594⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5330 u93 93) u106 106),Z7812,(R u7 Z714 7)⟩,⟨Z1923,(R Z5765 u106 106),Z1923,Z1923⟩,⟨Z2837,(R Z6572 u31 31),Z2837,Z2837⟩,⟨Z3829,(R Z7108 u28 28),Z3829,Z3829⟩⟩,⟨⟨(R Z1072 u86 86),(R Z5429 u93 93),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u46 Z2147 46),Z5866,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u57 Z3032 57),(R Z6740 u68 68),(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨Z4289,(R (R Z7243 u75 75) u88 88),Z4289,Z4289⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4639,(R Z7527 u28 28),(R u1 Z42 1)⟩,⟨(R u84 Z1428 84),(R (R Z5549 u93 93) u106 106),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2449,(R Z6218 u75 75),Z2449,Z2449⟩,⟨Z3417,(R (R Z6844 u28 28) u68 68),Z3417,Z3417⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4841 u12 12) u100 100),(R Z7714 u88 88),(R u65 Z421 65)⟩,⟨(R Z1734 u38 38),Z5641,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u116 Z2645 116),Z6428,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3653,(R Z6989 u88 88),Z3653,Z3653⟩⟩,⟨⟨(R u1 Z821 1),(R (R Z5353 u100 100) u106 106),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u7 Z1984 7),(R Z5786 u106 106),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2878,Z6626,Z2878,Z2878⟩,⟨Z3880,(R Z7138 u31 31),Z3880,Z3880⟩⟩,⟨⟨(R u7 Z1145 7),(R Z5449 u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2220,(R (R Z5986 u68 68) u88 88),Z2220,Z2220⟩,⟨(R u116 Z3114 116),(R (R Z6757 u68 68) u75 75),(R u116 Z3114 116),(R u116 Z3114 116)⟩,⟨Z4350,(R Z7268 u75 75),Z4350,Z4350⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4702,(R (R Z7579 u31 31) u88 88),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5572 u93 93),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2485,(R Z6294 u80 80),Z2485,Z2485⟩,⟨Z3472,(R Z6864 u68 68),Z3472,Z3472⟩⟩,⟨⟨Z512,(R Z4869 u12 12),(R Z7745 u28 28),Z512⟩,⟨Z1805,(R Z5675 u100 100),Z1805,Z1805⟩,⟨(R u116 (R u84 Z2707 84) 116),Z6478,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,⟨Z3713,(R Z7039 u75 75),Z3713,Z3713⟩⟩,⟨⟨(R Z888 u20 20),(R Z5380 u106 106),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u71 Z2021 71),Z5809,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2940 57),Z6670,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3959,Z7164,Z3959,Z3959⟩⟩,⟨⟨(R u57 Z1248 57),Z5478,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2250,(R Z6020 u68 68),Z2250,Z2250⟩,⟨(R u126 (R Z3210 u110 110) 126),(R (R Z6786 u68 68) u80 80),(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩,⟨(R Z4410 u93 93),(R Z7355 u28 28),(R Z4410 u93 93),(R Z4410 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4486 u100 100),(R (R Z7445 u28 28) u80 80),(R u1 Z12 1)⟩,⟨Z1328,Z5504,Z1328,Z1328⟩,⟨Z2334,Z6082,Z2334,Z2334⟩,⟨Z3325,(R Z6810 u68 68),Z3325,Z3325⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4801 u12 12) u100 100),Z7619,(R u7 Z316 7)⟩,⟨(R Z1654 u88 88),(R Z5609 u106 106),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u121 Z2547 121),Z6356,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3551,Z6894,Z3551,Z3551⟩⟩,⟨⟨(R u78 Z683 78),(R Z4898 u12 12),(R Z7779 u31 31),(R u78 Z683 78)⟩,⟨Z1871,(R Z5702 u100 100),Z1871,Z1871⟩,⟨(R u126 (R u102 Z2806 102) 126),(R Z6538 u28 28),(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩,⟨Z3789,Z7088,Z3789,Z3789⟩⟩,⟨⟨(R u84 Z998 84),Z5405,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u57 Z2089 57),Z5845,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2964 121),(R Z6727 u68 68),(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨(R Z4043 u12 12),(R (R Z7217 u28 28) u75 75),(R Z4043 u12 12),(R Z4043 u12 12)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4582 u106 106),(R Z7471 u80 80),(R u65 Z29 65)⟩,⟨(R Z1388 u75 75),(R (R Z5526 u93 93) u100 100),(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨(R u63 Z2415 63),(R (R Z6190 u75 75) u88 88),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3373,(R (R (R Z6830 u31 31) u68 68) u88 88),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4823 u12 12) u93 93),(R (R (R Z7688 u28 28) u31 31) u88 88),(R u71 Z333 71)⟩,⟨(R u65 Z1698 65),Z5627,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2613,Z6398,Z2613,Z2613⟩,⟨Z3615,(R Z6933 u80 80),Z3615,Z3615⟩⟩,⟨⟨(R u71 Z745 71),(R Z5336 u93 93),Z7829,(R u71 Z745 71)⟩,⟨(R u102 Z1957 102),(R Z5770 u106 106),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2848,(R Z6582 u31 31),Z2848,Z2848⟩,⟨Z3837,(R (R Z7118 u28 28) u88 88),Z3837,Z3837⟩⟩,⟨⟨(R u22 Z1077 22),Z5435,(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨(R Z2160 u58 58),(R Z5958 u68 68),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u121 Z3047 121),(R Z6744 u68 68),(R u121 Z3047 121),(R u121 Z3047 121)⟩,⟨Z4298,(R (R Z7250 u28 28) u75 75),Z4298,Z4298⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4655,(R Z7538 u31 31),(R u65 Z66 65)⟩,⟨Z1432,(R Z5554 u93 93),Z1432,Z1432⟩,⟨(R Z2453 u127 127),(R Z6236 u80 80),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3427,(R (R Z6849 u31 31) u68 68),Z3427,Z3427⟩⟩,⟨⟨(R Z436 u75 75),(R (R Z4845 u12 12) u100 100),(R Z7727 u88 88),(R Z436 u75 75)⟩,⟨(R (R Z1762 u100 100) u106 106),Z5647,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨Z2652,Z6436,Z2652,Z2652⟩,⟨Z3661,(R Z6996 u28 28),Z3661,Z3661⟩⟩,⟨⟨(R u65 Z843 65),(R Z5357 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1992 7),Z5794,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2902 u54 54) u64 64),Z6634,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,⟨Z3884,Z7147,Z3884,Z3884⟩⟩,⟨⟨(R u71 Z1171 71),(R Z5464 u106 106),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2232,(R (R Z5994 u31 31) u68 68),Z2232,Z2232⟩,⟨Z3120,(R (R Z6761 u68 68) u75 75),Z3120,Z3120⟩,⟨(R Z4371 u93 93),(R Z7273 u75 75),(R Z4371 u93 93),(R Z4371 u93 93)⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),Z4711,(R Z7589 u28 28),(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨(R u126 (R u78 Z1545 78) 126),(R Z5577 u93 93),(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨(R Z2501 u110 110),(R Z6304 u80 80),(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3500,(R Z6870 u68 68),Z3500,Z3500⟩⟩,⟨⟨(R Z518 u12 12),(R Z4874 u12 12),(R Z7750 u28 28),(R Z518 u12 12)⟩,⟨(R Z1816 u100 100),(R Z5680 u100 100),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2731,(R (R Z6494 u28 28) u88 88),Z2731,Z2731⟩,⟨Z3722,(R Z7046 u75 75),Z3722,Z3722⟩⟩,⟨⟨(R u84 Z904 84),Z5386,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z2035,Z5820,Z2035,Z2035⟩,⟨(R u57 Z2947 57),Z6688,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R (R Z3994 u12 12) u93 93),(R (R Z7179 u31 31) u75 75),(R (R Z3994 u12 12) u93 93),(R (R Z3994 u12 12) u93 93)⟩⟩,⟨⟨(R u121 Z1265 121),Z5483,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2259,Z6032,Z2259,Z2259⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R Z6790 u68 68) u80 80),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩,⟨(R Z4415 u93 93),(R Z7398 u80 80),(R Z4415 u93 93),(R Z4415 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4502 u100 100),(R (R Z7450 u28 28) u80 80),(R u1 Z16 1)⟩,⟨Z1340,(R Z5512 u93 93),Z1340,Z1340⟩,⟨(R Z2344 u110 110),Z6114,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3333,(R Z6814 u68 68),Z3333,Z3333⟩⟩,⟨⟨(R u71 Z320 71),(R Z4809 u12 12),(R Z7636 u88 88),(R u71 Z320 71)⟩,⟨Z1659,(R Z5613 u106 106),Z1659,Z1659⟩,⟨Z2556,(R Z6366 u31 31),Z2556,Z2556⟩,⟨Z3568,Z6898,Z3568,Z3568⟩⟩,⟨⟨(R (R (R u78 Z700 78) u80 80) u110 110),(R Z5317 u106 106),(R Z7788 u31 31),(R (R (R u78 Z700 78) u80 80) u110 110)⟩,⟨Z1897,(R Z5755 u106 106),Z1897,Z1897⟩,⟨Z2825,(R Z6550 u28 28),Z2825,Z2825⟩,⟨Z3806,(R Z7096 u88 88),Z3806,Z3806⟩⟩,⟨⟨(R (R u84 (R Z1017 u68 68) 84) u88 88),Z5410,(R (R u84 (R Z1017 u68 68) 84) u88 88),(R (R u84 (R Z1017 u68 68) 84) u88 88)⟩,⟨(R u121 Z2123 121),Z5853,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3018,(R Z6732 u68 68),Z3018,Z3018⟩,⟨Z4263,(R Z7223 u75 75),Z4263,Z4263⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4602,(R Z7491 u28 28),(R u65 Z33 65)⟩,⟨(R Z1392 u75 75),(R (R Z5530 u93 93) u100 100),(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨Z2423,(R (R Z6200 u31 31) u75 75),Z2423,Z2423⟩,⟨Z3382,(R (R Z6834 u68 68) u88 88),Z3382,Z3382⟩⟩,⟨⟨(R u1 Z389 1),(R Z4829 u12 12),(R (R Z7698 u31 31) u88 88),(R u1 Z389 1)⟩,⟨(R u65 Z1704 65),Z5632,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2632,(R Z6410 u28 28),Z2632,Z2632⟩,⟨Z3620,(R Z6941 u80 80),Z3620,Z3620⟩⟩,⟨⟨(R (R (R Z779 u8 8) u12 12) u14 14),(R Z5342 u106 106),Z7845,(R (R (R Z779 u8 8) u12 12) u14 14)⟩,⟨(R u102 Z1966 102),(R Z5775 u106 106),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2863,(R Z6592 u31 31),Z2863,Z2863⟩,⟨Z3860,(R Z7123 u88 88),Z3860,Z3860⟩⟩,⟨⟨(R (R (R u22 Z1098 22) u30 30) u54 54),Z5439,(R (R (R u22 Z1098 22) u30 30) u54 54),(R (R (R u22 Z1098 22) u30 30) u54 54)⟩,⟨Z2198,(R Z5968 u68 68),Z2198,Z2198⟩,⟨(R u121 Z3060 121),(R (R (R Z6749 u68 68) u75 75) u80 80),(R u121 Z3060 121),(R u121 Z3060 121)⟩,⟨Z4303,(R (R Z7254 u28 28) u75 75),Z4303,Z4303⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4683,Z7547,(R u65 Z71 65)⟩,⟨(R u84 Z1437 84),(R Z5562 u93 93),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u46 Z2458 46),(R Z6252 u88 88),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3443,(R (R Z6853 u31 31) u68 68),Z3443,Z3443⟩⟩,⟨⟨(R (R Z461 u12 12) u14 14),(R (R Z4860 u12 12) u106 106),(R (R Z7735 u28 28) u31 31),(R (R Z461 u12 12) u14 14)⟩,⟨Z1770,(R (R Z5664 u100 100) u106 106),Z1770,Z1770⟩,⟨(R u116 Z2693 116),Z6448,(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3668,(R Z7005 u31 31),Z3668,Z3668⟩⟩,⟨⟨(R u65 Z854 65),(R Z5361 u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1997 7),Z5799,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2907,Z6644,Z2907,Z2907⟩,⟨Z3923,Z7152,Z3923,Z3923⟩⟩,⟨⟨(R Z1177 u88 88),(R Z5468 u106 106),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2240 u75 75),(R Z6004 u68 68),(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨(R u126 Z3197 126),(R Z6771 u68 68),(R u126 Z3197 126),(R u126 Z3197 126)⟩,⟨(R Z4387 u93 93),(R Z7279 u75 75),(R Z4387 u93 93),(R Z4387 u93 93)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4786 u12 12),(R Z7593 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5582 u93 93),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R (R Z2506 u80 80) u110 110),(R (R Z6316 u31 31) u80 80),(R (R Z2506 u80 80) u110 110),(R (R Z2506 u80 80) u110 110)⟩,⟨Z3506,(R Z6878 u68 68),Z3506,Z3506⟩⟩,⟨⟨(R (R (R Z594 u68 68) u75 75) u80 80),(R Z4880 u12 12),(R Z7755 u28 28),(R (R (R Z594 u68 68) u75 75) u80 80)⟩,⟨Z1822,(R Z5685 u100 100),Z1822,Z1822⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6502 u88 88),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3756,(R Z7050 u75 75),Z3756,Z3756⟩⟩,⟨⟨(R Z915 u86 86),Z5391,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R (R Z2053 u8 8) u38 38),Z5828,(R (R Z2053 u8 8) u38 38),(R (R Z2053 u8 8) u38 38)⟩,⟨(R u121 Z2952 121),(R (R Z6714 u68 68) u75 75),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R (R Z4010 u12 12) u106 106),(R (R (R Z7191 u75 75) u80 80) u88 88),(R (R Z4010 u12 12) u106 106),(R (R Z4010 u12 12) u106 106)⟩⟩,⟨⟨(R u121 Z1277 121),Z5489,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2287,Z6046,Z2287,Z2287⟩,⟨(R u126 Z3304 126),(R (R Z6795 u68 68) u88 88),(R u126 Z3304 126),(R u126 Z3304 126)⟩,⟨Z4434,(R (R Z7412 u80 80) u88 88),Z4434,Z4434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4558 u106 106),(R Z7462 u80 80),(R u65 Z20 65)⟩,⟨(R (R Z1362 u28 28) u31 31),(R Z5516 u93 93),(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨(R u62 (R u46 Z2354 46) 62),(R Z6172 u75 75),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3341,(R (R Z6820 u31 31) u68 68),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4814 u12 12) u93 93) u100 100),(R Z7647 u28 28),(R u71 Z325 71)⟩,⟨(R u1 Z1669 1),Z5618,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6374,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3579,(R Z6904 u75 75),Z3579,Z3579⟩⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u110 110),Z5323,Z7798,(R (R (R u78 Z704 78) u80 80) u110 110)⟩,⟨(R u102 Z1903 102),(R Z5759 u106 106),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨Z2831,(R Z6560 u28 28),Z2831,Z2831⟩,⟨Z3824,Z7102,Z3824,Z3824⟩⟩,⟨⟨Z1038,(R (R Z5421 u93 93) u106 106),Z1038,Z1038⟩,⟨(R u46 Z2137 46),Z5858,(R u46 Z2137 46),(R u46 Z2137 46)⟩,⟨(R u57 Z3022 57),(R Z6736 u68 68),(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨Z4278,(R Z7233 u75 75),Z4278,Z4278⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4630,(R Z7515 u88 88),(R u1 Z38 1)⟩,⟨Z1424,(R (R Z5545 u93 93) u106 106),Z1424,Z1424⟩,⟨Z2434,(R Z6208 u75 75),Z2434,Z2434⟩,⟨Z3388,(R (R Z6840 u28 28) u68 68),Z3388,Z3388⟩⟩,⟨⟨(R u1 Z398 1),(R Z4835 u12 12),(R Z7708 u88 88),(R u1 Z398 1)⟩,⟨Z1715,Z5636,Z1715,Z1715⟩,⟨(R Z2637 u52 52),Z6418,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3645,Z6964,Z3645,Z3645⟩⟩,⟨⟨Z811,Z5346,Z811,Z811⟩,⟨(R (R u102 Z1975 102) u110 110),(R Z5780 u106 106),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨Z2874,Z6612,Z2874,Z2874⟩,⟨Z3864,(R Z7130 u28 28),Z3864,Z3864⟩⟩,⟨⟨(R u7 Z1132 7),(R Z5445 u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2210,(R Z5978 u68 68),Z2210,Z2210⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R Z6753 u68 68) u75 75) u88 88),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨(R Z4322 u100 100),(R (R Z7262 u31 31) u75 75),(R Z4322 u100 100),(R Z4322 u100 100)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4694,Z7558,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1443,(R Z5567 u93 93),Z1443,Z1443⟩,⟨(R u46 Z2467 46),Z6268,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3449,(R Z6858 u68 68),Z3449,Z3449⟩⟩,⟨⟨(R u78 Z477 78),(R (R Z4864 u12 12) u106 106),(R (R Z7740 u28 28) u31 31),(R u78 Z477 78)⟩,⟨Z1788,(R (R Z5669 u100 100) u106 106),Z1788,Z1788⟩,⟨(R u116 (R u84 Z2699 84) 116),Z6468,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,⟨Z3691,Z7013,Z3691,Z3691⟩⟩,⟨⟨(R u22 Z869 22),(R Z5376 u106 106),(R u22 Z869 22),(R u22 Z869 22)⟩,⟨(R u71 Z2013 71),Z5804,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u116 Z2916 116),Z6656,(R u116 Z2916 116),(R u116 Z2916 116)⟩,⟨Z3943,Z7157,Z3943,Z3943⟩⟩,⟨⟨(R (R Z1207 u8 8) u20 20),Z5474,(R (R Z1207 u8 8) u20 20),(R (R Z1207 u8 8) u20 20)⟩,⟨Z2244,(R Z6012 u68 68),Z2244,Z2244⟩,⟨(R u126 Z3203 126),(R (R (R Z6782 u68 68) u80 80) u88 88),(R u126 Z3203 126),(R u126 Z3203 126)⟩,⟨(R Z4403 u93 93),(R Z7299 u80 80),(R Z4403 u93 93),(R Z4403 u93 93)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4791 u12 12),Z7607,(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5590 u100 100),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u57 Z2515 57),(R Z6328 u80 80),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3528,(R Z6886 u80 80),Z3528,Z3528⟩⟩,⟨⟨(R (R Z598 u68 68) u80 80),(R Z4887 u12 12),(R Z7763 u28 28),(R (R Z598 u68 68) u80 80)⟩,⟨Z1829,(R Z5691 u100 100),Z1829,Z1829⟩,⟨Z2761,(R Z6514 u88 88),Z2761,Z2761⟩,⟨Z3763,(R Z7070 u80 80),Z3763,Z3763⟩⟩,⟨⟨(R Z938 u20 20),Z5395,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u102 Z2059 102),Z5833,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u121 Z2956 121),(R Z6719 u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R Z4026 u12 12),(R (R Z7195 u75 75) u80 80),(R Z4026 u12 12),(R Z4026 u12 12)⟩⟩,⟨⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5494,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2292 u100 100) u106 106),(R Z6058 u88 88),(R (R Z2292 u100 100) u106 106),(R (R Z2292 u100 100) u106 106)⟩,⟨Z3317,(R Z6799 u68 68),Z3317,Z3317⟩,⟨Z4447,(R Z7418 u80 80),Z4447,Z4447⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4463,(R (R Z7439 u80 80) u88 88),(R u1 Z6 1)⟩,⟨Z1322,Z5500,Z1322,Z1322⟩,⟨(R u46 Z2304 46),Z6074,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3322,(R (R Z6807 u68 68) u88 88),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z308 7),(R Z4796 u12 12),Z7614,(R u7 Z308 7)⟩,⟨Z1633,(R Z5595 u100 100),Z1633,Z1633⟩,⟨(R u121 Z2541 121),(R Z6348 u80 80),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3547,(R Z6891 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R u78 Z629 78),(R Z4894 u12 12),(R Z7775 u31 31),(R u78 Z629 78)⟩,⟨(R Z1842 u52 52),(R Z5698 u100 100),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨Z2771,(R Z6530 u88 88),Z2771,Z2771⟩,⟨Z3783,Z7082,Z3783,Z3783⟩⟩,⟨⟨(R u84 Z948 84),Z5401,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z2081 u100 100),Z5841,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u121 Z2961 121),(R Z6724 u68 68),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R Z4038 u12 12),(R Z7210 u75 75),(R Z4038 u12 12),(R Z4038 u12 12)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4574 u106 106),(R Z7468 u80 80),(R u65 Z26 65)⟩,⟨Z1368,(R (R Z5523 u93 93) u100 100),Z1368,Z1368⟩,⟨(R u63 Z2407 63),(R Z6182 u75 75),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3357,(R Z6826 u68 68),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4820 u12 12) u93 93),(R Z7659 u31 31),(R u71 Z330 71)⟩,⟨(R u65 Z1692 65),Z5623,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2598 116),Z6386,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3596,(R Z6913 u75 75),Z3596,Z3596⟩⟩,⟨⟨(R u7 Z716 7),(R Z5332 u93 93),Z7814,(R u7 Z716 7)⟩,⟨(R u102 Z1951 102),(R Z5766 u106 106),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u63 Z2839 63),(R Z6574 u31 31),(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨Z3830,Z7110,Z3830,Z3830⟩⟩,⟨⟨(R (R Z1073 u86 86) u93 93),(R Z5431 u100 100),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨(R u46 Z2149 46),Z5869,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u57 Z3033 57),(R Z6741 u68 68),(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨Z4291,(R (R Z7244 u75 75) u88 88),Z4291,Z4291⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4642,(R Z7532 u31 31),(R u1 Z43 1)⟩,⟨(R u84 Z1429 84),(R Z5551 u93 93),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2450 u127 127),(R Z6222 u75 75),(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3422,(R (R Z6845 u28 28) u68 68),Z3422,Z3422⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4842 u12 12) u100 100),(R Z7715 u88 88),(R u65 Z422 65)⟩,⟨(R Z1735 u38 38),Z5643,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u116 Z2646 116),Z6430,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3654,(R (R Z6992 u28 28) u31 31),Z3654,Z3654⟩⟩,⟨⟨(R u1 Z823 1),(R Z5354 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1986 7),Z5789,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2888,Z6628,Z2888,Z2888⟩,⟨Z3881,(R Z7140 u31 31),Z3881,Z3881⟩⟩,⟨⟨(R u7 Z1148 7),(R Z5450 u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2221,(R (R Z5988 u68 68) u88 88),Z2221,Z2221⟩,⟨(R u116 Z3115 116),(R (R Z6758 u68 68) u75 75),(R u116 Z3115 116),(R u116 Z3115 116)⟩,⟨Z4357,(R Z7269 u75 75),Z4357,Z4357⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),Z4703,(R Z7581 u88 88),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨(R (R Z1473 u31 31) u61 61),(R Z5573 u93 93),(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨Z2486,(R Z6296 u80 80),Z2486,Z2486⟩,⟨Z3475,(R Z6865 u68 68),Z3475,Z3475⟩⟩,⟨⟨(R Z514 u12 12),(R Z4870 u12 12),(R Z7747 u28 28),(R Z514 u12 12)⟩,⟨(R Z1813 u100 100),(R Z5676 u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u116 (R u84 Z2710 84) 116),Z6482,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,⟨Z3716,(R Z7041 u75 75),Z3716,Z3716⟩⟩,⟨⟨(R u84 Z892 84),Z5383,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u71 Z2022 71),Z5817,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2941 57),Z6672,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3963,Z7166,Z3963,Z3963⟩⟩,⟨⟨(R u57 Z1250 57),Z5479,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2253,(R Z6026 u68 68),Z2253,Z2253⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z6787 u68 68) u80 80),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨(R Z4411 u93 93),(R Z7357 u28 28),(R Z4411 u93 93),(R Z4411 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4490 u100 100),(R (R Z7446 u28 28) u80 80),(R u1 Z13 1)⟩,⟨Z1336,Z5506,Z1336,Z1336⟩,⟨Z2336,Z6086,Z2336,Z2336⟩,⟨Z3326,(R Z6811 u68 68),Z3326,Z3326⟩⟩,⟨⟨(R (R u7 Z317 7) u8 8),(R (R Z4803 u12 12) u106 106),Z7623,(R (R u7 Z317 7) u8 8)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5610 u106 106),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u121 Z2548 121),(R Z6358 u88 88),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3563,Z6895,Z3563,Z3563⟩⟩,⟨⟨(R u78 Z684 78),(R Z4899 u12 12),(R Z7781 u31 31),(R u78 Z684 78)⟩,⟨(R Z1893 u38 38),(R Z5703 u100 100),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u126 Z2809 126),(R Z6542 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3801,Z7090,Z3801,Z3801⟩⟩,⟨⟨(R u116 (R u84 Z1000 84) 116),Z5406,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u57 Z2093 57),Z5847,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6728 u68 68),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R Z4044 u12 12),(R Z7219 u75 75),(R Z4044 u12 12),(R Z4044 u12 12)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4590,(R Z7474 u80 80),(R u65 Z30 65)⟩,⟨Z1389,(R (R Z5527 u93 93) u100 100),Z1389,Z1389⟩,⟨(R u63 Z2417 63),(R (R Z6192 u75 75) u88 88),(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3375,(R (R Z6831 u68 68) u88 88),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4824 u12 12) u93 93),(R (R Z7689 u28 28) u88 88),(R u71 Z364 71)⟩,⟨(R u65 Z1700 65),Z5628,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2625,Z6404,Z2625,Z2625⟩,⟨Z3616,(R Z6938 u80 80),Z3616,Z3616⟩⟩,⟨⟨(R u71 Z746 71),(R Z5337 u93 93),Z7834,(R u71 Z746 71)⟩,⟨(R u102 Z1960 102),(R Z5771 u106 106),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2852,(R Z6584 u31 31),Z2852,Z2852⟩,⟨Z3854,(R Z7120 u88 88),Z3854,Z3854⟩⟩,⟨⟨(R u22 Z1079 22),Z5436,(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨Z2189,(R Z5960 u68 68),Z2189,Z2189⟩,⟨(R u121 Z3048 121),(R Z6745 u68 68),(R u121 Z3048 121),(R u121 Z3048 121)⟩,⟨Z4299,(R (R Z7251 u28 28) u75 75),Z4299,Z4299⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4662,Z7539,(R u65 Z68 65)⟩,⟨Z1433,(R Z5556 u93 93),Z1433,Z1433⟩,⟨Z2454,Z6240,Z2454,Z2454⟩,⟨Z3428,(R (R Z6850 u31 31) u68 68),Z3428,Z3428⟩⟩,⟨⟨Z440,(R (R Z4846 u12 12) u100 100),(R Z7729 u88 88),Z440⟩,⟨Z1765,Z5648,Z1765,Z1765⟩,⟨Z2657,Z6438,Z2657,Z2657⟩,⟨Z3663,(R Z6997 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R u65 Z845 65),(R Z5358 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1993 7),Z5796,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2903 u52 52) u64 64),Z6636,(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩,⟨Z3885,Z7148,Z3885,Z3885⟩⟩,⟨⟨(R u71 Z1172 71),(R Z5465 u106 106),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2237 u75 75),(R (R Z5996 u31 31) u68 68),(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R (R Z6763 u68 68) u75 75),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩,⟨(R (R Z4374 u93 93) u100 100),(R Z7274 u75 75),(R (R Z4374 u93 93) u100 100),(R (R Z4374 u93 93) u100 100)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4714,(R Z7590 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1584,(R Z5578 u93 93),Z1584,Z1584⟩,⟨(R (R Z2502 u80 80) u110 110),(R (R Z6306 u80 80) u88 88),(R (R Z2502 u80 80) u110 110),(R (R Z2502 u80 80) u110 110)⟩,⟨Z3501,(R Z6871 u68 68),Z3501,Z3501⟩⟩,⟨⟨Z519,(R Z4877 u12 12),(R Z7751 u28 28),Z519⟩,⟨Z1817,(R Z5682 u100 100),Z1817,Z1817⟩,⟨Z2735,(R (R Z6496 u28 28) u88 88),Z2735,Z2735⟩,⟨Z3750,(R Z7047 u75 75),Z3750,Z3750⟩⟩,⟨⟨(R u84 Z905 84),Z5387,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z2036,Z5821,Z2036,Z2036⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6698,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R (R Z3995 u12 12) u93 93),(R Z7183 u75 75),(R (R Z3995 u12 12) u93 93),(R (R Z3995 u12 12) u93 93)⟩⟩,⟨⟨(R u121 Z1270 121),Z5485,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2274,(R Z6034 u75 75),Z2274,Z2274⟩,⟨(R u126 Z3301 126),(R (R Z6792 u68 68) u80 80),(R u126 Z3301 126),(R u126 Z3301 126)⟩,⟨(R Z4423 u100 100),(R Z7403 u80 80),(R Z4423 u100 100),(R Z4423 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4506 u100 100),(R (R Z7454 u31 31) u80 80),(R u1 Z17 1)⟩,⟨Z1341,(R Z5513 u93 93),Z1341,Z1341⟩,⟨(R Z2345 u110 110),(R Z6126 u88 88),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3335,(R Z6815 u68 68),Z3335,Z3335⟩⟩,⟨⟨(R u71 Z321 71),(R Z4810 u12 12),(R Z7640 u88 88),(R u71 Z321 71)⟩,⟨(R u1 Z1663 1),(R Z5614 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2560,(R Z6368 u31 31),Z2560,Z2560⟩,⟨Z3570,Z6900,Z3570,Z3570⟩⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u110 110),Z5319,(R Z7790 u31 31),(R (R (R u78 Z701 78) u80 80) u110 110)⟩,⟨(R u102 Z1899 102),(R Z5756 u106 106),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2826,(R Z6552 u28 28),Z2826,Z2826⟩,⟨Z3809,(R Z7097 u28 28),Z3809,Z3809⟩⟩,⟨⟨Z1023,Z5412,Z1023,Z1023⟩,⟨(R u121 Z2125 121),Z5854,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R (R Z6733 u68 68) u80 80),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,⟨(R Z4266 u100 100),(R Z7224 u75 75),(R Z4266 u100 100),(R Z4266 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4610,Z7494,(R u65 Z34 65)⟩,⟨(R Z1393 u75 75),(R (R Z5542 u93 93) u106 106),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨Z2428,(R Z6202 u75 75),Z2428,Z2428⟩,⟨Z3384,(R (R Z6835 u68 68) u88 88),Z3384,Z3384⟩⟩,⟨⟨(R u1 Z392 1),(R Z4832 u12 12),(R (R Z7701 u31 31) u88 88),(R u1 Z392 1)⟩,⟨Z1706,Z5633,Z1706,Z1706⟩,⟨Z2633,(R Z6412 u28 28),Z2633,Z2633⟩,⟨Z3633,Z6946,Z3633,Z3633⟩⟩,⟨⟨(R (R (R Z780 u8 8) u12 12) u14 14),Z5343,(R (R (R Z780 u8 8) u12 12) u14 14),(R (R (R Z780 u8 8) u12 12) u14 14)⟩,⟨(R u102 Z1969 102),(R Z5776 u106 106),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2864,(R Z6600 u31 31),Z2864,Z2864⟩,⟨Z3861,(R Z7127 u88 88),Z3861,Z3861⟩⟩,⟨⟨(R (R (R u22 Z1100 22) u30 30) u54 54),Z5440,(R (R (R u22 Z1100 22) u30 30) u54 54),(R (R (R u22 Z1100 22) u30 30) u54 54)⟩,⟨Z2204,(R (R Z5970 u68 68) u80 80),Z2204,Z2204⟩,⟨(R Z3069 u127 127),(R (R Z6750 u68 68) u75 75),(R Z3069 u127 127),(R Z3069 u127 127)⟩,⟨Z4304,(R (R Z7258 u31 31) u75 75),Z4304,Z4304⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z4685,Z7548,(R Z87 u68 68)⟩,⟨(R u84 Z1438 84),(R Z5563 u93 93),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2459,(R Z6256 u28 28),Z2459,Z2459⟩,⟨Z3445,(R (R Z6855 u31 31) u68 68),Z3445,Z3445⟩⟩,⟨⟨(R (R Z462 u12 12) u14 14),(R (R Z4861 u12 12) u106 106),(R (R Z7736 u28 28) u31 31),(R (R Z462 u12 12) u14 14)⟩,⟨Z1771,(R (R Z5665 u100 100) u106 106),Z1771,Z1771⟩,⟨(R u116 Z2694 116),(R Z6452 u88 88),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3670,(R Z7008 u31 31),Z3670,Z3670⟩⟩,⟨⟨(R u65 Z856 65),(R Z5373 u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u71 Z2007 71),Z5800,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u116 Z2909 116),Z6650,(R u116 Z2909 116),(R u116 Z2909 116)⟩,⟨(R Z3927 u100 100),Z7153,(R Z3927 u100 100),(R Z3927 u100 100)⟩⟩,⟨⟨(R u22 Z1184 22),(R Z5469 u106 106),(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨(R Z2241 u75 75),(R Z6006 u68 68),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨(R u126 Z3199 126),(R Z6773 u68 68),(R u126 Z3199 126),(R u126 Z3199 126)⟩,⟨(R Z4391 u93 93),(R Z7283 u75 75),(R Z4391 u93 93),(R Z4391 u93 93)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4787 u12 12) u100 100),(R Z7594 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5584 u93 93),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2507,(R Z6318 u80 80),Z2507,Z2507⟩,⟨Z3519,(R Z6880 u68 68),Z3519,Z3519⟩⟩,⟨⟨(R (R Z595 u75 75) u80 80),(R Z4881 u12 12),(R Z7759 u28 28),(R (R Z595 u75 75) u80 80)⟩,⟨Z1823,(R Z5687 u100 100),Z1823,Z1823⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6506 u88 88),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3757,(R Z7052 u75 75),Z3757,Z3757⟩⟩,⟨⟨Z917,Z5392,Z917,Z917⟩,⟨(R (R Z2054 u8 8) u38 38),Z5829,(R (R Z2054 u8 8) u38 38),(R (R Z2054 u8 8) u38 38)⟩,⟨(R u121 Z2953 121),(R (R Z6716 u68 68) u80 80),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R Z4014 u12 12),(R (R (R Z7192 u28 28) u75 75) u80 80),(R Z4014 u12 12),(R Z4014 u12 12)⟩⟩,⟨⟨(R Z1282 u93 93),Z5490,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R (R Z2289 u100 100) u106 106),Z6048,(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨(R u126 Z3305 126),(R (R Z6796 u28 28) u68 68),(R u126 Z3305 126),(R u126 Z3305 126)⟩,⟨Z4435,(R (R Z7413 u28 28) u80 80),Z4435,Z4435⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4562 u106 106),(R Z7463 u80 80),(R u65 Z21 65)⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z5517 u93 93),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R u62 (R u46 Z2360 46) 62),(R (R Z6174 u75 75) u80 80),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3351,(R Z6821 u68 68),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4816 u12 12) u93 93) u106 106),(R Z7648 u28 28),(R u71 Z326 71)⟩,⟨(R u1 Z1672 1),Z5619,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6376,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3589,(R (R Z6908 u31 31) u75 75),Z3589,Z3589⟩⟩,⟨⟨Z705,Z5325,Z7799,Z705⟩,⟨(R u102 Z1905 102),(R Z5762 u106 106),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2832,(R Z6566 u28 28),Z2832,Z2832⟩,⟨Z3826,Z7104,Z3826,Z3826⟩⟩,⟨⟨Z1049,(R Z5424 u93 93),Z1049,Z1049⟩,⟨(R u46 Z2141 46),Z5860,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R (R Z6737 u68 68) u88 88),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,⟨Z4279,(R Z7234 u75 75),Z4279,Z4279⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4631,(R Z7518 u88 88),(R u1 Z39 1)⟩,⟨(R u84 Z1425 84),(R (R Z5546 u93 93) u106 106),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2438,(R Z6212 u75 75),Z2438,Z2438⟩,⟨Z3390,(R (R Z6841 u28 28) u68 68),Z3390,Z3390⟩⟩,⟨⟨(R u1 Z401 1),(R Z4836 u12 12),(R Z7709 u88 88),(R u1 Z401 1)⟩,⟨Z1720,Z5638,Z1720,Z1720⟩,⟨(R u116 Z2640 116),Z6420,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3647,Z6965,Z3647,Z3647⟩⟩,⟨⟨(R u1 Z814 1),Z5347,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R u102 Z1976 102) u110 110),(R Z5781 u106 106),(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R Z2875 u127 127),Z6614,(R Z2875 u127 127),(R Z2875 u127 127)⟩,⟨Z3866,(R Z7131 u28 28),Z3866,Z3866⟩⟩,⟨⟨(R u7 Z1135 7),(R Z5446 u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2213,(R Z5980 u68 68),Z2213,Z2213⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z6754 u28 28) u68 68) u75 75),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨(R Z4331 u106 106),(R (R Z7264 u31 31) u75 75),(R Z4331 u106 106),(R Z4331 u106 106)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4695,Z7561,(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),(R Z5568 u93 93),(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨(R u46 Z2469 46),Z6272,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3469,(R Z6859 u68 68),Z3469,Z3469⟩⟩,⟨⟨(R u78 Z478 78),(R (R Z4865 u12 12) u106 106),(R Z7741 u28 28),(R u78 Z478 78)⟩,⟨Z1789,(R (R Z5670 u100 100) u106 106),Z1789,Z1789⟩,⟨(R u116 (R u84 Z2701 84) 116),Z6472,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,⟨Z3692,Z7018,Z3692,Z3692⟩⟩,⟨⟨(R u22 Z871 22),(R Z5377 u106 106),(R u22 Z871 22),(R u22 Z871 22)⟩,⟨(R u71 Z2016 71),Z5805,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u116 Z2921 116),Z6658,(R u116 Z2921 116),(R u116 Z2921 116)⟩,⟨Z3947,Z7158,Z3947,Z3947⟩⟩,⟨⟨Z1235,Z5475,Z1235,Z1235⟩,⟨Z2245,(R Z6014 u68 68),Z2245,Z2245⟩,⟨(R u126 Z3204 126),(R (R (R Z6783 u28 28) u68 68) u80 80),(R u126 Z3204 126),(R u126 Z3204 126)⟩,⟨(R Z4405 u93 93),Z7313,(R Z4405 u93 93),(R Z4405 u93 93)⟩⟩⟩,⟨⟨⟨Z247,(R Z4792 u12 12),Z7608,Z247⟩,⟨Z1606,(R Z5591 u100 100),Z1606,Z1606⟩,⟨(R u57 Z2516 57),(R Z6330 u80 80),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3530,Z6887,Z3530,Z3530⟩⟩,⟨⟨Z599,(R Z4889 u12 12),(R Z7765 u28 28),Z599⟩,⟨Z1831,(R Z5693 u100 100),Z1831,Z1831⟩,⟨Z2766,(R Z6516 u88 88),Z2766,Z2766⟩,⟨Z3775,(R Z7075 u80 80),Z3775,Z3775⟩⟩,⟨⟨(R Z940 u20 20),Z5397,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u102 Z2070 102),Z5835,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u121 Z2957 121),(R (R Z6720 u68 68) u88 88),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R Z4027 u12 12),(R (R Z7197 u75 75) u80 80),(R Z4027 u12 12),(R Z4027 u12 12)⟩⟩,⟨⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5495,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2293 u100 100),(R Z6060 u88 88),(R Z2293 u100 100),(R Z2293 u100 100)⟩,⟨Z3318,(R Z6801 u68 68),Z3318,Z3318⟩,⟨Z4450,(R Z7419 u80 80),Z4450,Z4450⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4474 u100 100) u106 106),(R (R Z7440 u80 80) u88 88),(R u1 Z7 1)⟩,⟨Z1325,Z5501,Z1325,Z1325⟩,⟨Z2306,Z6076,Z2306,Z2306⟩,⟨Z3323,(R (R Z6808 u28 28) u68 68),Z3323,Z3323⟩⟩,⟨⟨(R u7 Z314 7),(R Z4797 u12 12),Z7615,(R u7 Z314 7)⟩,⟨Z1639,(R Z5596 u100 100),Z1639,Z1639⟩,⟨(R u121 Z2542 121),Z6350,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3548,(R Z6892 u31 31),Z3548,Z3548⟩⟩,⟨⟨(R u78 Z632 78),(R Z4895 u12 12),(R Z7777 u31 31),(R u78 Z632 78)⟩,⟨(R Z1843 u52 52),(R Z5699 u100 100),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u126 Z2800 126),(R Z6532 u88 88),(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z3784,(R Z7084 u88 88),Z3784,Z3784⟩⟩,⟨⟨(R u84 Z952 84),Z5403,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2083,Z5843,Z2083,Z2083⟩,⟨(R u121 Z2962 121),(R Z6725 u68 68),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R Z4039 u12 12),(R Z7211 u75 75),(R Z4039 u12 12),(R Z4039 u12 12)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4578 u106 106),(R Z7469 u80 80),(R u65 Z27 65)⟩,⟨Z1372,(R (R Z5524 u93 93) u100 100),Z1372,Z1372⟩,⟨(R u63 Z2413 63),(R Z6184 u75 75),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3359,(R Z6828 u68 68),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4821 u12 12) u93 93),Z7663,(R u71 Z331 71)⟩,⟨(R u65 Z1694 65),Z5625,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2602 116),Z6390,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3613,(R Z6916 u75 75),Z3613,Z3613⟩⟩,⟨⟨(R u7 Z720 7),(R Z5333 u93 93),Z7823,(R u7 Z720 7)⟩,⟨(R u102 Z1953 102),(R Z5768 u106 106),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u63 Z2840 63),(R Z6576 u31 31),(R u63 Z2840 63),(R u63 Z2840 63)⟩,⟨Z3833,Z7111,Z3833,Z3833⟩⟩,⟨⟨(R (R Z1074 u86 86) u93 93),(R Z5433 u106 106),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨Z2151,(R Z5954 u68 68),Z2151,Z2151⟩,⟨(R u57 Z3034 57),(R Z6742 u68 68),(R u57 Z3034 57),(R u57 Z3034 57)⟩,⟨Z4295,(R (R (R Z7248 u28 28) u31 31) u75 75),Z4295,Z4295⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4650,(R Z7534 u31 31),(R u1 Z44 1)⟩,⟨Z1430,(R Z5552 u93 93),Z1430,Z1430⟩,⟨(R Z2451 u127 127),(R Z6224 u75 75),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3424,(R (R Z6847 u28 28) u68 68),Z3424,Z3424⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4843 u12 12) u100 100),(R Z7719 u88 88),(R u65 Z430 65)⟩,⟨(R u102 Z1744 102),Z5644,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u116 Z2647 116),Z6432,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3656,(R Z6993 u28 28),Z3656,Z3656⟩⟩,⟨⟨(R u1 Z825 1),(R Z5355 u100 100),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u7 Z1987 7),Z5791,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6630,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨Z3882,Z7145,Z3882,Z3882⟩⟩,⟨⟨(R u71 Z1167 71),(R Z5451 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2223,(R (R Z5990 u28 28) u68 68),Z2223,Z2223⟩,⟨Z3116,(R (R Z6759 u68 68) u75 75),Z3116,Z3116⟩,⟨Z4364,(R Z7271 u75 75),Z4364,Z4364⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z4704,(R Z7584 u88 88),(R (R Z163 u8 8) u12 12)⟩,⟨(R u126 Z1539 126),(R Z5574 u93 93),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2488,(R Z6298 u80 80),Z2488,Z2488⟩,⟨Z3489,(R Z6866 u68 68),Z3489,Z3489⟩⟩,⟨⟨(R Z515 u12 12),(R Z4872 u12 12),(R Z7748 u28 28),(R Z515 u12 12)⟩,⟨(R Z1814 u100 100),(R Z5677 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u116 (R Z2713 u100 100) 116),Z6484,(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩,⟨Z3718,(R (R Z7042 u75 75) u88 88),Z3718,Z3718⟩⟩,⟨⟨(R u84 Z894 84),Z5384,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u71 Z2023 71),Z5818,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2945 57),Z6674,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3967,Z7167,Z3967,Z3967⟩⟩,⟨⟨(R u57 Z1251 57),Z5481,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2254,(R Z6028 u68 68),Z2254,Z2254⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R Z6788 u68 68) u80 80),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩,⟨(R Z4412 u93 93),(R Z7367 u31 31),(R Z4412 u93 93),(R Z4412 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4494 u100 100),(R (R Z7448 u28 28) u80 80),(R u1 Z14 1)⟩,⟨Z1337,(R (R Z5509 u93 93) u100 100),Z1337,Z1337⟩,⟨Z2339,Z6092,Z2339,Z2339⟩,⟨Z3327,(R Z6812 u68 68),Z3327,Z3327⟩⟩,⟨⟨(R u71 Z318 71),(R Z4804 u12 12),Z7627,(R u71 Z318 71)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5611 u106 106),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u121 Z2550 121),(R Z6360 u88 88),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3564,Z6896,Z3564,Z3564⟩⟩,⟨⟨(R u78 Z686 78),(R Z4901 u12 12),(R Z7783 u31 31),(R u78 Z686 78)⟩,⟨(R Z1894 u38 38),(R Z5705 u100 100),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u126 (R u102 Z2812 102) 126),(R Z6544 u28 28),(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩,⟨Z3803,Z7092,Z3803,Z3803⟩⟩,⟨⟨(R u116 (R u84 Z1005 84) 116),Z5408,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u57 Z2095 57),Z5848,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6730 u68 68),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R Z4259 u93 93),(R Z7220 u75 75),(R Z4259 u93 93),(R Z4259 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4594,(R Z7479 u80 80),(R u65 Z31 65)⟩,⟨(R Z1390 u75 75),(R (R Z5528 u93 93) u100 100),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨(R u63 Z2418 63),(R (R Z6194 u28 28) u75 75),(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3376,(R (R Z6832 u68 68) u88 88),Z3376,Z3376⟩⟩,⟨⟨(R (R (R Z386 u68 68) u80 80) u88 88),(R (R Z4826 u12 12) u100 100),(R (R Z7692 u28 28) u88 88),(R (R (R Z386 u68 68) u80 80) u88 88)⟩,⟨(R u65 Z1701 65),Z5629,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2629,(R Z6406 u88 88),Z2629,Z2629⟩,⟨Z3617,(R Z6939 u80 80),Z3617,Z3617⟩⟩,⟨⟨(R u71 Z751 71),(R Z5338 u93 93),Z7837,(R u71 Z751 71)⟩,⟨(R u102 Z1962 102),(R Z5772 u106 106),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2854,(R Z6586 u31 31),Z2854,Z2854⟩,⟨Z3858,(R Z7121 u88 88),Z3858,Z3858⟩⟩,⟨⟨(R u22 Z1082 22),Z5437,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2194,(R (R Z5962 u68 68) u75 75),Z2194,Z2194⟩,⟨(R u121 Z3058 121),(R Z6747 u68 68),(R u121 Z3058 121),(R u121 Z3058 121)⟩,⟨Z4300,(R (R Z7252 u28 28) u75 75),Z4300,Z4300⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4666,Z7541,(R u65 Z69 65)⟩,⟨(R u84 Z1434 84),(R Z5559 u93 93),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u46 Z2455 46),Z6244,(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3430,(R (R Z6851 u31 31) u68 68),Z3430,Z3430⟩⟩,⟨⟨Z450,(R (R Z4847 u12 12) u100 100),(R (R Z7733 u28 28) u31 31),Z450⟩,⟨Z1767,Z5650,Z1767,Z1767⟩,⟨Z2658,Z6440,Z2658,Z2658⟩,⟨Z3665,(R Z6998 u28 28),Z3665,Z3665⟩⟩,⟨⟨(R u65 Z847 65),(R Z5359 u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1995 7),Z5797,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6638,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨Z3886,Z7149,Z3886,Z3886⟩⟩,⟨⟨(R u71 Z1174 71),(R Z5466 u106 106),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2238 u75 75),(R Z5998 u68 68),(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z6769 u28 28) u68 68),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,⟨(R (R Z4375 u93 93) u100 100),(R Z7275 u75 75),(R (R Z4375 u93 93) u100 100),(R (R Z4375 u93 93) u100 100)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4722,(R Z7591 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1585,(R Z5579 u93 93),Z1585,Z1585⟩,⟨(R (R Z2503 u80 80) u110 110),(R (R Z6308 u80 80) u88 88),(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,⟨Z3503,(R Z6874 u68 68),Z3503,Z3503⟩⟩,⟨⟨Z588,(R Z4878 u12 12),(R Z7753 u28 28),Z588⟩,⟨Z1819,(R Z5683 u100 100),Z1819,Z1819⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z6498 u31 31) u88 88),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3752,(R Z7048 u75 75),Z3752,Z3752⟩⟩,⟨⟨(R u84 Z906 84),Z5388,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z2047,Z5825,Z2047,Z2047⟩,⟨(R u121 Z2949 121),Z6708,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R Z3999 u12 12),(R (R Z7188 u75 75) u80 80),(R Z3999 u12 12),(R Z3999 u12 12)⟩⟩,⟨⟨(R u121 Z1271 121),Z5486,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2275,(R Z6036 u75 75),Z2275,Z2275⟩,⟨(R u126 Z3302 126),(R Z6793 u68 68),(R u126 Z3302 126),(R u126 Z3302 126)⟩,⟨(R Z4430 u106 106),(R Z7404 u80 80),(R Z4430 u106 106),(R Z4430 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4554 u106 106),(R (R Z7456 u31 31) u80 80),(R u1 Z18 1)⟩,⟨Z1355,(R Z5514 u93 93),Z1355,Z1355⟩,⟨(R Z2346 u110 110),(R Z6134 u31 31),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3337,(R Z6817 u68 68),Z3337,Z3337⟩⟩,⟨⟨(R u71 Z322 71),(R Z4811 u12 12),(R Z7644 u28 28),(R u71 Z322 71)⟩,⟨(R u1 Z1666 1),(R Z5615 u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6370,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3572,(R (R Z6902 u75 75) u80 80),Z3572,Z3572⟩⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u110 110),Z5320,(R Z7791 u31 31),(R (R (R u78 Z702 78) u80 80) u110 110)⟩,⟨(R u102 Z1900 102),(R Z5757 u106 106),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u63 Z2827 63),(R Z6554 u28 28),(R u63 Z2827 63),(R u63 Z2827 63)⟩,⟨Z3818,Z7099,Z3818,Z3818⟩⟩,⟨⟨(R u22 Z1025 22),Z5413,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R u121 Z2126 121),Z5855,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3020 57),(R Z6734 u68 68),(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R Z4274 u106 106),(R (R Z7229 u31 31) u75 75),(R Z4274 u106 106),(R Z4274 u106 106)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4611,Z7497,(R u1 Z36 1)⟩,⟨(R u84 Z1422 84),(R (R Z5543 u93 93) u106 106),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2429,(R Z6204 u75 75),Z2429,Z2429⟩,⟨Z3385,(R (R Z6836 u68 68) u88 88),Z3385,Z3385⟩⟩,⟨⟨(R u1 Z395 1),(R Z4833 u12 12),(R Z7705 u88 88),(R u1 Z395 1)⟩,⟨Z1712,Z5634,Z1712,Z1712⟩,⟨(R Z2634 u52 52),(R Z6414 u31 31),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3642,(R Z6949 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R (R Z783 u8 8) u12 12),Z5344,(R (R Z783 u8 8) u12 12),(R (R Z783 u8 8) u12 12)⟩,⟨(R (R u102 Z1971 102) u110 110),(R Z5777 u106 106),(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R Z2872 u127 127),Z6602,(R Z2872 u127 127),(R Z2872 u127 127)⟩,⟨Z3862,(R (R Z7128 u28 28) u31 31),Z3862,Z3862⟩⟩,⟨⟨(R (R (R u22 Z1101 22) u30 30) u54 54),Z5441,(R (R (R u22 Z1101 22) u30 30) u54 54),(R (R (R u22 Z1101 22) u30 30) u54 54)⟩,⟨Z2207,(R Z5974 u68 68),Z2207,Z2207⟩,⟨Z3071,(R (R Z6751 u68 68) u75 75),Z3071,Z3071⟩,⟨Z4306,(R (R Z7259 u31 31) u75 75),Z4306,Z4306⟩⟩⟩,⟨⟨⟨Z88,Z4686,Z7549,Z88⟩,⟨Z1439,(R Z5564 u93 93),Z1439,Z1439⟩,⟨Z2461,(R Z6260 u31 31),Z2461,Z2461⟩,⟨Z3446,(R Z6856 u68 68),Z3446,Z3446⟩⟩,⟨⟨(R u78 Z467 78),(R (R Z4862 u12 12) u106 106),(R (R Z7737 u28 28) u31 31),(R u78 Z467 78)⟩,⟨Z1773,(R (R Z5666 u100 100) u106 106),Z1773,Z1773⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z6456 u28 28),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,⟨Z3689,Z7009,Z3689,Z3689⟩⟩,⟨⟨Z859,(R Z5374 u106 106),Z859,Z859⟩,⟨(R u71 Z2010 71),Z5802,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u116 Z2910 116),Z6652,(R u116 Z2910 116),(R u116 Z2910 116)⟩,⟨(R Z3935 u106 106),Z7154,(R Z3935 u106 106),(R Z3935 u106 106)⟩⟩,⟨⟨Z1191,(R Z5470 u106 106),Z1191,Z1191⟩,⟨Z2242,(R Z6008 u68 68),Z2242,Z2242⟩,⟨(R u126 Z3200 126),(R (R Z6779 u68 68) u80 80),(R u126 Z3200 126),(R u126 Z3200 126)⟩,⟨(R Z4399 u93 93),(R Z7284 u75 75),(R Z4399 u93 93),(R Z4399 u93 93)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4789 u12 12) u106 106),(R Z7596 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z5588 u100 100) u106 106),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u57 Z2509 57),(R Z6322 u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3521,(R Z6884 u75 75),Z3521,Z3521⟩⟩,⟨⟨(R (R Z596 u68 68) u75 75),(R Z4883 u12 12),(R Z7760 u28 28),(R (R Z596 u68 68) u75 75)⟩,⟨Z1825,(R Z5689 u100 100),Z1825,Z1825⟩,⟨Z2755,(R Z6508 u88 88),Z2755,Z2755⟩,⟨Z3760,Z7063,Z3760,Z3760⟩⟩,⟨⟨Z928,Z5393,Z928,Z928⟩,⟨(R Z2055 u8 8),Z5830,(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨(R u121 Z2954 121),(R Z6717 u68 68),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R Z4018 u12 12),(R (R (R Z7193 u31 31) u75 75) u80 80),(R Z4018 u12 12),(R Z4018 u12 12)⟩⟩,⟨⟨Z1288,Z5491,Z1288,Z1288⟩,⟨(R (R Z2290 u100 100) u106 106),Z6050,(R (R Z2290 u100 100) u106 106),(R (R Z2290 u100 100) u106 106)⟩,⟨(R u126 Z3306 126),(R (R Z6797 u31 31) u68 68),(R u126 Z3306 126),(R u126 Z3306 126)⟩,⟨Z4442,(R Z7415 u80 80),Z4442,Z4442⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4567 u106 106),(R Z7464 u80 80),(R u65 Z22 65)⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5518 u93 93),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2401,(R (R Z6176 u75 75) u80 80),Z2401,Z2401⟩,⟨Z3352,(R Z6822 u68 68),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4817 u12 12) u93 93),(R Z7651 u28 28),(R u71 Z327 71)⟩,⟨(R u1 Z1674 1),Z5620,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6380,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3591,(R Z6909 u75 75),Z3591,Z3591⟩⟩,⟨⟨(R u7 Z707 7),(R Z5327 u93 93),Z7808,(R u7 Z707 7)⟩,⟨Z1911,(R Z5763 u106 106),Z1911,Z1911⟩,⟨(R u63 Z2833 63),(R Z6568 u28 28),(R u63 Z2833 63),(R u63 Z2833 63)⟩,⟨Z3827,Z7106,Z3827,Z3827⟩⟩,⟨⟨Z1062,(R Z5425 u93 93),Z1062,Z1062⟩,⟨(R u46 Z2143 46),Z5863,(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R (R Z6738 u28 28) u68 68),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,⟨Z4283,(R (R Z7240 u75 75) u88 88),Z4283,Z4283⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4637,(R Z7524 u28 28),(R u1 Z40 1)⟩,⟨Z1426,(R (R Z5547 u93 93) u106 106),Z1426,Z1426⟩,⟨Z2440,(R Z6214 u75 75),Z2440,Z2440⟩,⟨Z3413,(R (R Z6842 u28 28) u68 68),Z3413,Z3413⟩⟩,⟨⟨(R u1 Z402 1),(R (R (R Z4839 u12 12) u100 100) u106 106),(R Z7712 u88 88),(R u1 Z402 1)⟩,⟨Z1726,Z5639,Z1726,Z1726⟩,⟨(R u116 Z2642 116),Z6422,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3649,Z6968,Z3649,Z3649⟩⟩,⟨⟨(R u1 Z817 1),Z5348,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1977,(R Z5783 u106 106),Z1977,Z1977⟩,⟨(R Z2876 u127 127),Z6618,(R Z2876 u127 127),(R Z2876 u127 127)⟩,⟨Z3868,(R Z7132 u28 28),Z3868,Z3868⟩⟩,⟨⟨(R u7 Z1139 7),(R Z5447 u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2216,(R Z5982 u68 68),Z2216,Z2216⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R Z6755 u31 31) u68 68) u75 75),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,⟨Z4341,(R Z7265 u75 75),Z4341,Z4341⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4698,(R Z7568 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),(R Z5569 u93 93),(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨Z2472,Z6284,Z2472,Z2472⟩,⟨Z3470,(R Z6860 u68 68),Z3470,Z3470⟩⟩,⟨⟨(R u78 Z483 78),(R (R Z4866 u12 12) u106 106),(R Z7743 u28 28),(R u78 Z483 78)⟩,⟨Z1790,(R Z5673 u100 100),Z1790,Z1790⟩,⟨(R u116 Z2703 116),Z6474,(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨Z3696,Z7023,Z3696,Z3696⟩⟩,⟨⟨Z873,(R Z5378 u106 106),Z873,Z873⟩,⟨(R u71 Z2018 71),Z5807,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2928 u88 88),Z6660,(R Z2928 u88 88),(R Z2928 u88 88)⟩,⟨Z3951,Z7160,Z3951,Z3951⟩⟩,⟨⟨(R u57 Z1239 57),Z5476,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2247,(R Z6016 u68 68),Z2247,Z2247⟩,⟨(R u126 Z3206 126),(R (R (R Z6784 u31 31) u68 68) u80 80),(R u126 Z3206 126),(R u126 Z3206 126)⟩,⟨(R Z4407 u93 93),(R Z7322 u28 28),(R Z4407 u93 93),(R Z4407 u93 93)⟩⟩⟩,⟨⟨⟨(R (R (R Z269 u8 8) u14 14) u38 38),(R Z4793 u12 12),Z7609,(R (R (R Z269 u8 8) u14 14) u38 38)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R Z5592 u100 100),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R u57 Z2518 57),(R Z6334 u80 80),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3531,Z6888,Z3531,Z3531⟩⟩,⟨⟨Z615,(R Z4890 u12 12),(R Z7769 u31 31),Z615⟩,⟨Z1833,(R Z5694 u100 100),Z1833,Z1833⟩,⟨Z2767,(R Z6518 u88 88),Z2767,Z2767⟩,⟨Z3776,(R Z7076 u80 80),Z3776,Z3776⟩⟩,⟨⟨(R Z941 u20 20),Z5398,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u102 Z2071 102),Z5838,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u121 Z2958 121),(R (R Z6721 u28 28) u68 68),(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R Z4030 u12 12),(R Z7202 u75 75),(R Z4030 u12 12),(R Z4030 u12 12)⟩⟩,⟨⟨(R (R Z1312 u28 28) u58 58),Z5496,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R Z2294 u100 100) u106 106),(R Z6066 u31 31),(R (R Z2294 u100 100) u106 106),(R (R Z2294 u100 100) u106 106)⟩,⟨Z3319,(R Z6802 u68 68),Z3319,Z3319⟩,⟨Z4451,(R Z7427 u80 80),Z4451,Z4451⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32208 ok32208)
