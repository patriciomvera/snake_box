import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s29160 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506559) (lf 130856782643226) (lf 90117)) (node (lf 10805813393) (lf 1032244) (lf 10805813393) (lf 10805813393)) (node (lf 56630687948871) (lf 1117018059967332438) (lf 56630687948871) (lf 56630687948871)) (node (lf 679987) (lf 138003206422598) (lf 679987) (lf 679987))) (node (node (lf 900799099506311300) (lf 1116987274916986924) (lf 8560181056392919564330) (lf 900799099506311300)) (node (lf 1417261) (lf 8043618180232095678508) (lf 1417261) (lf 1417261)) (node (lf 1062962225558880396) (lf 138004682309640) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 9445858999802391134396) (lf 7305631303900850290696) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 3288604689) (lf 1026932871938015243) (lf 3288604689) (lf 3288604689)) (node (lf 1387172460461703204) (lf 1117015860944044084) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 14832853149) (lf 138004682424342) (lf 14832853149) (lf 14832853149)) (node (lf 3244321) (lf 1071944681639903244) (lf 3244321) (lf 3244321))) (node (node (lf 972878684649324680) (lf 119857237147676) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 864796144299262110) (lf 109959619199048) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 57731273252903) (lf 1130514568285077542) (lf 57731273252903) (lf 57731273252903)) (node (lf 3490133) (lf 855766396733440022) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1138823) (lf 85770967351324) (lf 1044936279357980704) (lf 1138823)) (node (lf 11208532131) (lf 112163608428616) (lf 11208532131) (lf 11208532131)) (node (lf 7047028807) (lf 9150612004428334268512) (lf 7047028807) (lf 7047028807)) (node (lf 9224480056518695862450) (lf 138004280311912) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 112709673787525) (lf 9060728884) (lf 1044953872617766960) (lf 112709673787525)) (node (lf 130304007577741) (lf 94565114232876) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040845519) (lf 134702523580428) (lf 16040845519) (lf 16040845519)) (node (lf 3260675) (lf 7231916385199915925512) (lf 3260675) (lf 3260675))) (node (node (lf 3422773267) (lf 8456405003) (lf 3422773267) (lf 3422773267)) (node (lf 855785096216887446) (lf 1116994970223018042) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 1008928926708908190) (lf 138004279394330) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3457325) (lf 891813890684928012) (lf 3457325) (lf 3457325))) (node (node (lf 1279039888305635340) (lf 8265006121918684200988) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 141300197630113) (lf 112157300260940) (lf 141300197630113) (lf 141300197630113)) (node (lf 135805189808295) (lf 1130525563669954602) (lf 135805189808295) (lf 135805189808295)) (node (lf 3440993) (lf 972874286601994262) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1409392645) (lf 11543863340) (lf 828755800930730020) (lf 1409392645)) (node (lf 125905692565637) (lf 15301640276) (lf 125905692565637) (lf 125905692565637)) (node (lf 128107668906121) (lf 1130480481410842632) (lf 128107668906121) (lf 128107668906121)) (node (lf 2040055) (lf 6051198663690790535176) (lf 2040055) (lf 2040055))) (node (node (lf 647185) (lf 1116994970222805003) (lf 122060287705182) (lf 647185)) (node (lf 11879702699) (lf 1116994970222805044) (lf 11879702699) (lf 11879702699)) (node (lf 1531287650685304900) (lf 1103472078591655956) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 3178765) (lf 972888579313844232) (lf 3178765) (lf 3178765))) (node (node (lf 10537312389) (lf 1035947770123173978) (lf 10537312389) (lf 10537312389)) (node (lf 1414164371814563866) (lf 981890277923520576) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1153045214430691488) (lf 1130525562998865952) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3277119) (lf 828750302298767380) (lf 3277119) (lf 3277119))) (node (node (lf 2214846491) (lf 85769021210652) (lf 2214846491) (lf 2214846491)) (node (lf 14161600707) (lf 1117004865827848268) (lf 14161600707) (lf 14161600707)) (node (lf 136904835915977) (lf 138004682637360) (lf 136904835915977) (lf 136904835915977)) (node (lf 3539307) (lf 8560181045397803286550) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1105927) (lf 15301927012) (lf 855785095410728998) (lf 1105927)) (node (lf 1400875) (lf 126458870415456) (lf 1400875) (lf 1400875)) (node (lf 981896882577490058) (lf 138001058430984) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2056379) (lf 7231799291609604079624) (lf 2056379) (lf 2056379))) (node (node (lf 1695883) (lf 105561572507659) (lf 1044953874094161990) (lf 1695883)) (node (lf 106114751766673) (lf 1117004865827602484) (lf 106114751766673) (lf 106114751766673)) (node (lf 1794139) (lf 1130493676490096662) (lf 1794139) (lf 1794139)) (node (lf 3227927) (lf 972858892767887372) (lf 3227927) (lf 3227927))) (node (node (lf 12416376969) (lf 123153758814219) (lf 12416376969) (lf 12416376969)) (node (lf 1564735) (lf 1008911878103760960) (lf 1564735) (lf 1564735)) (node (lf 13134604253569890156580) (lf 1103503965503078436) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3293511) (lf 891813891221798932) (lf 3293511) (lf 3293511))) (node (node (lf 999903581619609750) (lf 11543412780) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 125907571876035) (lf 1035953265466703956) (lf 125907571876035) (lf 125907571876035)) (node (lf 16040902862) (lf 1130514569895690302) (lf 16040902862) (lf 16040902862)) (node (lf 3506553) (lf 101166478606362) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 155659) (lf 112159246352395) (lf 828753601639006240) (lf 155659)) (node (lf 123705863938193) (lf 123157785346106) (lf 123705863938193) (lf 123705863938193)) (node (lf 98531217821735768159698950) (lf 8456585302) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2007251) (lf 1130531063107223622) (lf 2007251) (lf 2007251))) (node (node (lf 352267) (lf 109960223064116) (lf 855785096081817648) (lf 352267)) (node (lf 26941055082509) (lf 8486367059599694495788) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695823) (lf 1130485979237498892) (lf 1695823) (lf 1695823)) (node (lf 1720444884563509310) (lf 1071944681371467784) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 10805715085) (lf 9060401236) (lf 10805715085) (lf 10805715085)) (node (lf 12416606375) (lf 125352782102580) (lf 12416606375) (lf 12416606375)) (node (lf 1826911) (lf 137999849668634) (lf 1826911) (lf 1826911)) (node (lf 3195173) (lf 828753600296828940) (lf 3195173) (lf 3195173))) (node (node (lf 50029859659795) (lf 10470015004) (lf 50029859659795) (lf 50029859659795)) (node (lf 175926223028256) (lf 8412724213885960978504) (lf 175926223028256) (lf 175926223028256)) (node (lf 128108608643271) (lf 1130525563401519142) (lf 128108608643271) (lf 128108608643271)) (node (lf 3424599) (lf 7305631311597431685142) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1204363) (lf 981870486713761803) (lf 972885282389524512) (lf 1204363)) (node (lf 12013854883) (lf 125357748158536) (lf 12013854883) (lf 12013854883)) (node (lf 4899512329) (lf 1035951068054077536) (lf 4899512329) (lf 4899512329)) (node (lf 958549) (lf 134706148212840) (lf 958549) (lf 958549))) (node (node (lf 95118293049477) (lf 918836583665713163) (lf 118760007991358) (lf 95118293049477)) (node (lf 8707709976289488486564) (lf 9150566939844758159404) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 630857) (lf 1130512367516958732) (lf 630857) (lf 630857)) (node (lf 3326211) (lf 891813890416492552) (lf 3326211) (lf 3326211))) (node (node (lf 12013723795) (lf 123151745466379) (lf 12013723795) (lf 12013723795)) (node (lf 1107989974287171734) (lf 8265123232001670463546) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 6510338081) (lf 1130496975696117792) (lf 6510338081) (lf 6510338081)) (node (lf 3260721) (lf 130854232883212) (lf 3260721) (lf 3260721))) (node (node (lf 121506840682645) (lf 7527172387765978988572) (lf 121506840682645) (lf 121506840682645)) (node (lf 9445602264933595480224) (lf 1008918473160179788) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 9076870067985174806694) (lf 134702523875376) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3391845) (lf 118759605059606) (lf 3391845) (lf 3391845)))) (node (node (node (lf 4630683653) (lf 12483354682) (lf 972874287541518372) (lf 4630683653)) (node (lf 125355399856260) (lf 15033172054) (lf 125355399856260) (lf 125355399856260)) (node (lf 1663051) (lf 137997836304392) (lf 1663051) (lf 1663051)) (node (lf 1693419988264583272) (lf 7010429355525432049672) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 385031) (lf 900825487650652224) (lf 130857454469224) (lf 385031)) (node (lf 11745452199) (lf 105560230330420) (lf 11745452199) (lf 11745452199)) (node (lf 52232641470535) (lf 1103478675661520916) (lf 52232641470535) (lf 52232641470535)) (node (lf 3162383) (lf 5534689831825006821388) (lf 3162383) (lf 3162383))) (node (node (lf 10256777031044682629126) (lf 1117012563684425818) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 9224227824150620029098) (lf 105561572671552) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7181492323) (lf 1130494776941264932) (lf 7181492323) (lf 7181492323)) (node (lf 3473729) (lf 6493992585651732906004) (lf 3473729) (lf 3473729))) (node (node (lf 2080595991) (lf 9150566931048665137180) (lf 2080595991) (lf 2080595991)) (node (lf 8338874188302428700867) (lf 123151745466452) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1117020816129425608) (lf 138001998348358) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3482023) (lf 999917874599149590) (lf 3482023) (lf 3482023)))) (node (node (node (lf 581639) (lf 868363) (lf 118759605190694) (lf 581639)) (node (lf 90067113590792198824411146) (lf 136354743648356) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5167996941) (lf 1130511267736879112) (lf 5167996941) (lf 5167996941)) (node (lf 2056413) (lf 720650709317664776) (lf 2056413) (lf 2056413))) (node (node (lf 1433759) (lf 109960223178824) (lf 999917878088810570) (lf 1433759)) (node (lf 864788446912544912) (lf 7114227764) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1558297154224275482) (lf 1130500273559961622) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3162395) (lf 7231799293808627335180) (lf 3162395) (lf 3162395))) (node (node (lf 12416458901) (lf 1117019160485757030) (lf 12416458901) (lf 12416458901)) (node (lf 69823350956079) (lf 8412634141893413404744) (lf 69823350956079) (lf 69823350956079)) (node (lf 125909316706469) (lf 138004682539044) (lf 125909316706469) (lf 125909316706469)) (node (lf 3342667) (lf 972885281584218132) (lf 3342667) (lf 3342667))) (node (node (lf 53330676293661) (lf 125355869110316) (lf 53330676293661) (lf 53330676293661)) (node (lf 125907571875973) (lf 126450951569492) (lf 125907571875973) (lf 125907571875973)) (node (lf 131407076245678) (lf 138004682752062) (lf 131407076245678) (lf 131407076245678)) (node (lf 3375485) (lf 130853292556314) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 548883) (lf 10469212171) (lf 972870988738150432) (lf 548883)) (node (lf 8265006124671624773776) (lf 109964048269376) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 927851487757353094) (lf 1008926171754922074) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 2023635) (lf 1103503968053215306) (lf 2023635) (lf 2023635))) (node (node (lf 1663115) (lf 9060401204) (lf 118759605272624) (lf 1663115)) (node (lf 1351106279510409228) (lf 8265060173910305767468) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 5302214727) (lf 1130491476795719692) (lf 5302214727) (lf 5302214727)) (node (lf 17248821441) (lf 828753600028393480) (lf 17248821441) (lf 17248821441))) (node (node (lf 11879587985) (lf 125351037141003) (lf 11879587985) (lf 11879587985)) (node (lf 12416508055) (lf 864793388808405050) (lf 12416508055) (lf 12416508055)) (node (lf 69825498701911) (lf 138001460477978) (lf 69825498701911) (lf 69825498701911)) (node (lf 3227943) (lf 8560054939110678544396) (lf 3227943) (lf 3227943))) (node (node (lf 85232590831888008332066826) (lf 7527109337371195686940) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115691421873) (lf 9150611991234194735176) (lf 106115691421873) (lf 106115691421873)) (node (lf 135805324288199) (lf 1103478677137915946) (lf 135805324288199) (lf 135805324288199)) (node (lf 3440987) (lf 8560027923010472411158) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1597587) (lf 1026906483658555403) (lf 972886381901168672) (lf 1597587)) (node (lf 8338730055520019054755) (lf 119860458373196) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 128106595147973) (lf 9150621013826612281444) (lf 128106595147973) (lf 128106595147973)) (node (lf 2023543) (lf 630578716367486984) (lf 2023543) (lf 2023543))) (node (node (lf 6346382602072256233604) (lf 981886979388424203) (lf 999906881764573252) (lf 6346382602072256233604)) (node (lf 8707709976289488437388) (lf 9150593961442522431532) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12396644405983100600336) (lf 1103503963892465676) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 3514795) (lf 1044936277747367944) (lf 3514795) (lf 3514795))) (node (node (lf 29139004465171) (lf 136348502523990) (lf 29139004465171) (lf 29139004465171)) (node (lf 2039993) (lf 7527172407557188288576) (lf 2039993) (lf 2039993)) (node (lf 123710025179297) (lf 1103486373048336416) (lf 123710025179297) (lf 123710025179297)) (node (lf 3506485) (lf 972886380558991372) (lf 3506485) (lf 3506485))) (node (node (lf 121506572181645) (lf 900805695837372444) (lf 121506572181645) (lf 121506572181645)) (node (lf 4765294659) (lf 8412697194487219961932) (lf 4765294659) (lf 4765294659)) (node (lf 8121032807) (lf 1130512369932877872) (lf 8121032807) (lf 8121032807)) (node (lf 3539301) (lf 7305766419586253045782) (lf 3539301) (lf 3539301)))) (node (node (node (lf 11074084997) (lf 12886040640) (lf 891813892295540772) (lf 11074084997)) (node (lf 10847144907794593103878) (lf 1032278) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 99740291179273090748661770) (lf 1130493675550572552) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 141303956185305) (lf 972858892499451912) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 81605370723245044590002182) (lf 105558888153099) (lf 1044953873557291070) (lf 81605370723245044590002182)) (node (lf 16040452263) (lf 109956800512052) (lf 16040452263) (lf 16040452263)) (node (lf 65426780905495) (lf 1103492969312894996) (lf 65426780905495) (lf 65426780905495)) (node (lf 3293455) (lf 6124985642184786214924) (lf 3293455) (lf 3293455))) (node (node (lf 1302679) (lf 1026943869403299936) (lf 1302679) (lf 1302679)) (node (lf 1126004372998078634) (lf 1116998268757917760) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15369789635) (lf 134702523777060) (lf 15369789635) (lf 15369789635)) (node (lf 3178821) (lf 828753600833699860) (lf 3178821) (lf 3178821))) (node (node (lf 6375596055) (lf 9150593952646429409308) (lf 6375596055) (lf 6375596055)) (node (lf 46734412161093) (lf 8456421460) (lf 46734412161093) (lf 46734412161093)) (node (lf 199018786078794) (lf 16846094520) (lf 199018786078794) (lf 199018786078794)) (node (lf 3473779) (lf 1071984264730181654) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1630343) (lf 1106046) (lf 8191210143922015158310) (lf 1630343)) (node (lf 102816082665643) (lf 16643981418) (lf 102816082665643) (lf 102816082665643)) (node (lf 121509793849541) (lf 1130514566271811592) (lf 121509793849541) (lf 121509793849541)) (node (lf 2105565) (lf 891787497707880456) (lf 2105565) (lf 2105565))) (node (node (lf 1187857) (lf 1035937874518523976) (lf 130857454731368) (lf 1187857)) (node (lf 3959857203) (lf 123151745466420) (lf 3959857203) (lf 3959857203)) (node (lf 122610245066955) (lf 1103490770423824406) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293467) (lf 765688905285713932) (lf 3293467) (lf 3293467))) (node (node (lf 14564139157) (lf 136347898544135) (lf 14564139157) (lf 14564139157)) (node (lf 11732696719070832476190) (lf 1026930672914825288) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 130307497435301) (lf 101166210785318) (lf 130307497435301) (lf 130307497435301)) (node (lf 3211601) (lf 8191246162823429537812) (lf 3211601) (lf 3211601))) (node (node (lf 10625756967207516225564) (lf 11543756844) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 8412634141899923931268) (lf 136347898544212) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 974965) (lf 1103503967650562116) (lf 974965) (lf 974965)) (node (lf 3473789) (lf 108863999754266) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 1138821) (lf 864776894657298443) (lf 882806692772347936) (lf 1138821)) (node (lf 6644080675) (lf 125357211287616) (lf 6644080675) (lf 6644080675)) (node (lf 1035941177349128326) (lf 1117012562409242714) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2056371) (lf 138004682850378) (lf 2056371) (lf 2056371))) (node (node (lf 80999653353768227677749252) (lf 126452897726516) (lf 8191210149419573297200) (lf 80999653353768227677749252)) (node (lf 130304007577771) (lf 1116987273641623596) (lf 130304007577771) (lf 130304007577771)) (node (lf 14966972619) (lf 1103475376589717516) (lf 14966972619) (lf 14966972619)) (node (lf 3195139) (lf 8191102041038283653128) (lf 3195139) (lf 3195139))) (node (node (lf 1812111379) (lf 136348502523988) (lf 1812111379) (lf 1812111379)) (node (lf 12013854871) (lf 8043681238323460374586) (lf 12013854871) (lf 12013854871)) (node (lf 123710025195679) (lf 111058526748698) (lf 123710025195679) (lf 123710025195679)) (node (lf 3195179) (lf 8560081960708442816524) (lf 3195179) (lf 3195179))) (node (node (lf 18143888236565) (lf 7379562406379015110684) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115557171377) (lf 1117002667207360584) (lf 106115557171377) (lf 106115557171377)) (node (lf 127008828350631) (lf 1130512369530224682) (lf 127008828350631) (lf 127008828350631)) (node (lf 3277151) (lf 7305676347593705472022) (lf 3277151) (lf 3277151)))) (node (node (node (lf 872488965) (lf 1116978478823964700) (lf 999917875270238240) (lf 872488965)) (node (lf 55528894275589) (lf 13691240524) (lf 55528894275589) (lf 55528894275589)) (node (lf 128106595147913) (lf 136347898544234) (lf 128106595147913) (lf 128106595147913)) (node (lf 8523800679) (lf 828739306377019400) (lf 8523800679) (lf 8523800679))) (node (node (lf 7527046286980775231620) (lf 1026922976333217803) (lf 118760544862278) (lf 7527046286980775231620)) (node (lf 4228259887) (lf 94566456573996) (lf 4228259887) (lf 4228259887)) (node (lf 6107619411) (lf 138004682342412) (lf 6107619411) (lf 6107619411)) (node (lf 3227913) (lf 8560172030501967134728) (lf 3227913) (lf 3227913))) (node (node (lf 10182836931262867980292) (lf 1008926169741606919) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 34638576050203) (lf 8412634137495366893632) (lf 34638576050203) (lf 34638576050203)) (node (lf 1013431976714764448) (lf 1103490771094913056) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3473723) (lf 7305586274501646270484) (lf 3473723) (lf 3473723))) (node (node (lf 990895282853224588) (lf 918820093004709916) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 13624713411) (lf 1008918473831350348) (lf 13624713411) (lf 13624713411)) (node (lf 66527500738633) (lf 138003206242352) (lf 66527500738633) (lf 66527500738633)) (node (lf 3391851) (lf 7453367393773962166294) (lf 3391851) (lf 3391851)))) (node (node (node (lf 13221601413) (lf 1106006) (lf 8560199067492894195748) (lf 13221601413)) (node (lf 11745419427) (lf 14630600794) (lf 11745419427) (lf 11745419427)) (node (lf 120410416439491) (lf 1130496974085505032) (lf 120410416439491) (lf 120410416439491)) (node (lf 9445854497302812360888) (lf 6051207670890045292552) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1433745) (lf 1035933476472012864) (lf 1044953873959944260) (lf 1433745)) (node (lf 4362477613) (lf 109958276907060) (lf 4362477613) (lf 4362477613)) (node (lf 15101272265) (lf 138004682407956) (lf 15101272265) (lf 15101272265)) (node (lf 3227925) (lf 7010429357724455305228) (lf 3227925) (lf 3227925))) (node (node (lf 14563860629) (lf 123154631311456) (lf 14563860629) (lf 14563860629)) (node (lf 12953559213) (lf 981890280339488832) (lf 12953559213) (lf 12953559213)) (node (lf 1876069) (lf 1130512369127571492) (lf 1876069) (lf 1876069)) (node (lf 3162439) (lf 1071950179734994964) (lf 3162439) (lf 3162439))) (node (node (lf 14966595743) (lf 85770363551772) (lf 14966595743) (lf 14966595743)) (node (lf 97926090784102505085681668) (lf 119855223881812) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15906676941) (lf 15973417077) (lf 15906676941) (lf 15906676941)) (node (lf 3408249) (lf 891800691847462938) (lf 3408249) (lf 3408249)))) (node (node (node (lf 9740205138888510980100) (lf 864785690750451723) (lf 828759099868315690) (lf 9740205138888510980100)) (node (lf 783720904639398026) (lf 94563637559340) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 121509793800333) (lf 1130525561388253192) (lf 121509793800333) (lf 121509793800333)) (node (lf 2007229) (lf 6125039683181291503624) (lf 2007229) (lf 2007229))) (node (node (lf 139277) (lf 109959619084299) (lf 139277) (lf 139277)) (node (lf 1466531) (lf 1008926169741606964) (lf 1466531) (lf 1466531)) (node (lf 1126020867820241098) (lf 138003206029334) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3490077) (lf 909804095509053452) (lf 3490077) (lf 3490077))) (node (node (lf 14564139145) (lf 10469408796) (lf 14564139145) (lf 14564139145)) (node (lf 12953575599) (lf 981894675970048072) (lf 12953575599) (lf 12953575599)) (node (lf 9003074083391570215076) (lf 1103489671985922086) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3375445) (lf 1044953870738718740) (lf 3375445) (lf 3375445))) (node (node (lf 106113677910173) (lf 15033172020) (lf 106113677910173) (lf 106113677910173)) (node (lf 1630279) (lf 1035951066443415638) (lf 1630279) (lf 1630279)) (node (lf 974931) (lf 134706147917892) (lf 974931) (lf 974931)) (node (lf 3383707) (lf 891820483057057818) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 155653) (lf 3539327) (lf 828752502127362080) (lf 155653)) (node (lf 12953329821) (lf 109963645616186) (lf 12953329821) (lf 12953329821)) (node (lf 98530627489893313900199942) (lf 125352782102614) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13651122103079349665842) (lf 1103503967784779846) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1138699) (lf 94566456066059) (lf 1044953872215113770) (lf 1138699)) (node (lf 26941055131685) (lf 7527136367765052981292) (lf 26941055131685) (lf 26941055131685)) (node (lf 1062970472097464460) (lf 666609718516678668) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 69826975096895) (lf 7453205256490795139080) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 270353) (lf 112157300195339) (lf 270353) (lf 270353)) (node (lf 1387172460461703188) (lf 123153758814260) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 15101305037) (lf 134700912082970) (lf 15101305037) (lf 15101305037)) (node (lf 3277089) (lf 828752500785184780) (lf 3277089) (lf 3277089))) (node (node (lf 972878685320429704) (lf 123155772080156) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 1581121) (lf 8265123239698251857992) (lf 1581121) (lf 1581121)) (node (lf 56631493189671) (lf 134704671277094) (lf 56631493189671) (lf 56631493189671)) (node (lf 3539285) (lf 891795194289274902) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1204359) (lf 85767544340491) (lf 7231979448788838760480) (lf 1204359)) (node (lf 11476967587) (lf 13422461000) (lf 11476967587) (lf 11476967587)) (node (lf 4899528713) (lf 1026943868799320160) (lf 4899528713) (lf 4899528713)) (node (lf 2007157) (lf 16443621592) (lf 2007157) (lf 2007157))) (node (node (lf 95118293082253) (lf 8456142859) (lf 130856380661808) (lf 95118293082253)) (node (lf 103915460010125) (lf 1116987273641639980) (lf 103915460010125) (lf 103915460010125)) (node (lf 1071978770998051014) (lf 138001058463756) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 3285391) (lf 972874285662470152) (lf 3285391) (lf 3285391))) (node (node (lf 5570256915) (lf 119855827861590) (lf 5570256915) (lf 5570256915)) (node (lf 1107989974287270054) (lf 981886979388653626) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 123160269275294) (lf 16846274586) (lf 123160269275294) (lf 123160269275294)) (node (lf 3506477) (lf 909828289194442764) (lf 3506477) (lf 3506477))) (node (node (lf 1279038238836817932) (lf 8486367050803601473564) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 7121298999747529801888) (lf 1117004865827668044) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 9076870068535266394310) (lf 1103509463463952426) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3490145) (lf 8560081966206000955414) (lf 3490145) (lf 3490145)))) (node (node (node (lf 2483134469) (lf 1105972) (lf 972870989006585892) (lf 2483134469)) (node (lf 94569074278532) (lf 15435874388) (lf 94569074278532) (lf 94569074278532)) (node (lf 972888033719779464) (lf 1130484879457419272) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 2023655) (lf 6124985639985762959368) (lf 2023655) (lf 2023655))) (node (node (lf 253963) (lf 1116994971498381370) (lf 127557845844072) (lf 253963)) (node (lf 11879702695) (lf 900825483422728244) (lf 11879702695) (lf 11879702695)) (node (lf 1531287650685304852) (lf 1130493676355878932) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 3195149) (lf 999917873659625480) (lf 3195149) (lf 3195149))) (node (node (lf 85771907383428) (lf 119853881704459) (lf 85771907383428) (lf 85771907383428)) (node (lf 1414162721943142426) (lf 1008911876090396736) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6913040483) (lf 1103509462792863776) (lf 6913040483) (lf 6913040483)) (node (lf 3350935) (lf 7231844334202947633172) (lf 3350935) (lf 3350935))) (node (node (lf 2214846487) (lf 1116978477548617756) (lf 2214846487) (lf 2214846487)) (node (lf 15235342531) (lf 112158642618444) (lf 15235342531) (lf 15235342531)) (node (lf 136904835899593) (lf 138001461477438) (lf 136904835899593) (lf 136904835899593)) (node (lf 3285391) (lf 1071965573032230934) (lf 3285391) (lf 3285391)))) (node (node (node (lf 73735) (lf 15436144742) (lf 882806693175001126) (lf 73735)) (node (lf 58827831877675) (lf 136354475212896) (lf 58827831877675) (lf 58827831877675)) (node (lf 981897982089117834) (lf 1103486371437723656) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 3113076) (lf 7305586267904576503816) (lf 3113076) (lf 3113076))) (node (node (lf 1302663) (lf 918844280247222283) (lf 130856380842054) (lf 1302663)) (node (lf 864788446912544912) (lf 119852807913524) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 52232909840411) (lf 1130494776001740822) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277079) (lf 8191020978444014092300) (lf 3277079) (lf 3277079))) (node (node (lf 14563860617) (lf 123154631475296) (lf 14563860617) (lf 14563860617)) (node (lf 35738356244527) (lf 1116998268758081600) (lf 35738356244527) (lf 35738356244527)) (node (lf 13134604255219358924836) (lf 1130525563267301412) (lf 13134604255219358924836) (lf 13134604255219358924836)) (node (lf 3342663) (lf 1044936278552674324) (lf 3342663) (lf 3342663))) (node (node (lf 1318945) (lf 11543429164) (lf 1318945) (lf 1318945)) (node (lf 125907840311491) (lf 125351439925332) (lf 125907840311491) (lf 125907840311491)) (node (lf 16040902830) (lf 134704671473726) (lf 16040902830) (lf 16040902830)) (node (lf 3539321) (lf 118758664650778) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 286731) (lf 9060401163) (lf 7305658338692754096160) (lf 286731)) (node (lf 123708011454621) (lf 12483117114) (lf 123708011454621) (lf 123708011454621)) (node (lf 113812943986883) (lf 136347898544214) (lf 113812943986883) (lf 113812943986883)) (node (lf 2007219) (lf 134706147934278) (lf 2007219) (lf 2007219))) (node (node (lf 614411) (lf 109955995041803) (lf 882806693846089776) (lf 614411)) (node (lf 1351106279510458404) (lf 864785693569187884) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 647243) (lf 134699569856524) (lf 647243) (lf 647243)) (node (lf 210015244501054) (lf 828752500516749320) (lf 210015244501054) (lf 210015244501054))) (node (node (lf 11879456909) (lf 5772050443) (lf 11879456909) (lf 11879456909)) (node (lf 12819308711) (lf 136347495776308) (lf 12819308711) (lf 12819308711)) (node (lf 53332690034775) (lf 138000118136858) (lf 53332690034775) (lf 53332690034775)) (node (lf 3309861) (lf 828755799320117260) (lf 3309861) (lf 3309861))) (node (node (lf 50031738740763) (lf 9150359765465805717532) (lf 50031738740763) (lf 50031738740763)) (node (lf 1441187619047604256) (lf 1008916274808094792) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 128108608643239) (lf 1103509463195516966) (lf 128108608643239) (lf 128108608643239)) (node (lf 3490135) (lf 1071944682310991894) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1335435) (lf 981870490002604060) (lf 8191237162221244547104) (lf 1335435)) (node (lf 15235080355) (lf 136352864600136) (lf 15235080355) (lf 15235080355)) (node (lf 57729259970569) (lf 1117015860944126048) (lf 57729259970569) (lf 57729259970569)) (node (lf 958517) (lf 138004683096168) (lf 958517) (lf 958517))) (node (node (lf 112710479093893) (lf 102260219002891) (lf 891820490707484740) (lf 112710479093893)) (node (lf 8707655931444491223180) (lf 981879285223211052) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 794701) (lf 1130514566540247052) (lf 794701) (lf 794701)) (node (lf 3350935) (lf 909828288926007304) (lf 3350935) (lf 3350935))) (node (node (lf 14161207443) (lf 126452897726550) (lf 14161207443) (lf 14161207443)) (node (lf 1107989973884518550) (lf 981886980462428218) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 193520556818464) (lf 1103478676466827296) (lf 193520556818464) (lf 193520556818464)) (node (lf 3309873) (lf 972885281047347212) (lf 3309873) (lf 3309873))) (node (node (lf 103914654638221) (lf 900805693153017884) (lf 103914654638221) (lf 103914654638221)) (node (lf 9445602264933327044768) (lf 112157300277324) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1908841) (lf 1130507971886301232) (lf 1908841) (lf 1908841)) (node (lf 3424613) (lf 999900282413105174) (lf 3424613) (lf 3424613)))) (node (node (node (lf 4630814725) (lf 12482723851) (lf 8560081973902582349860) (lf 4630814725)) (node (lf 125355869642884) (lf 15435874390) (lf 125355869642884) (lf 125355869642884)) (node (lf 58829979623499) (lf 1103469878763061256) (lf 58829979623499) (lf 58829979623499)) (node (lf 206716307161204) (lf 7231790284410349322248) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 385055) (lf 918839882200645643) (lf 972886383914434622) (lf 385055)) (node (lf 12819226795) (lf 1116998268757737524) (lf 12819226795) (lf 12819226795)) (node (lf 47834326425623) (lf 1130500273425743892) (lf 47834326425623) (lf 47834326425623)) (node (lf 3211535) (lf 666609712409772044) (lf 3211535) (lf 3211535))) (node (node (lf 1252047977422446598) (lf 119855828156506) (lf 1252047977422446598) (lf 1252047977422446598)) (node (lf 1126004373065261234) (lf 981890277923536960) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 6913024035) (lf 1130496975964553252) (lf 6913024035) (lf 6913024035)) (node (lf 3506497) (lf 828752501322055700) (lf 3506497) (lf 3506497))) (node (node (lf 4228112411) (lf 981870489130188828) (lf 4228112411) (lf 4228112411)) (node (lf 1613893) (lf 125351037157460) (lf 1613893) (lf 1613893)) (node (lf 136355080093896) (lf 138002266783818) (lf 136355080093896) (lf 136355080093896)) (node (lf 3359091) (lf 1044953870872936470) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1122439) (lf 16644104312) (lf 999900283486847014) (lf 1122439)) (node (lf 90068884478223274941366282) (lf 15301853284) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 42336231399437) (lf 1103490769484300296) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056381) (lf 747672307484540936) (lf 2056381) (lf 2056381))) (node (node (lf 1695903) (lf 981894675969933323) (lf 1044953874362597450) (lf 1695903)) (node (lf 105564995960976) (lf 136347495596084) (lf 105564995960976) (lf 105564995960976)) (node (lf 1558297154224209946) (lf 134702523662358) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3195163) (lf 7453160222693544607756) (lf 3195163) (lf 3195163))) (node (node (lf 14563942549) (lf 126452897923174) (lf 14563942549) (lf 14563942549)) (node (lf 69823350956063) (lf 8486421118188385828936) (lf 69823350956063) (lf 69823350956063)) (node (lf 130307766132933) (lf 1130496976098770982) (lf 130307766132933) (lf 130307766132933)) (node (lf 3457357) (lf 1071964473386369044) (lf 3457357) (lf 3457357))) (node (node (lf 53330676293649) (lf 126455380754476) (lf 53330676293649) (lf 53330676293649)) (node (lf 125907840311429) (lf 126452293746772) (lf 125907840311429) (lf 125907840311429)) (node (lf 131407076245678) (lf 1103490773510832196) (lf 131407076245678) (lf 131407076245678)) (node (lf 3391869) (lf 101166881308698) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 548899) (lf 774704900767711243) (lf 1071950180540301344) (lf 548899)) (node (lf 1335331) (lf 12885590080) (lf 1335331) (lf 1335331)) (node (lf 8486430125394151096454) (lf 1026940568922259546) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2023603) (lf 1130525565817438282) (lf 2023603) (lf 2023603))) (node (node (lf 1155085) (lf 5771788299) (lf 999900284157935664) (lf 1155085)) (node (lf 97318390292645) (lf 9150503889449974857772) (lf 97318390292645) (lf 97318390292645)) (node (lf 6375989323) (lf 1103472078054785036) (lf 6375989323) (lf 6375989323)) (node (lf 141303889002688) (lf 7010510420318724866056) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 792721505079361672) (lf 126450682986507) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 16577405095) (lf 8043645209526441345082) (lf 16577405095) (lf 16577405095)) (node (lf 69825364451415) (lf 138001863180314) (lf 69825364451415) (lf 69825364451415)) (node (lf 3260711) (lf 1071950179198124044) (lf 3260711) (lf 3260711))) (node (node (lf 85232590957989897477251082) (lf 8043618171436002656284) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 106115691389105) (lf 1026930674659786824) (lf 106115691389105) (lf 106115691389105)) (node (lf 128108608413863) (lf 1130500274902138922) (lf 128108608413863) (lf 128108608413863)) (node (lf 3473755) (lf 828753600967917590) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1597603) (lf 1035913685262712860) (lf 8560181050895361425440) (lf 1597603)) (node (lf 1351717) (lf 123158993305676) (lf 1351717) (lf 1351717)) (node (lf 110514274869385) (lf 125352782151780) (lf 110514274869385) (lf 110514274869385)) (node (lf 8523817079) (lf 5903588682303826657288) (lf 8523817079) (lf 8523817079))) (node (node (lf 7526974222789667537028) (lf 981886982677020730) (lf 1044942878038360132) (lf 7526974222789667537028)) (node (lf 1433647) (lf 1008900882987483180) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 1130525561656688652) (lf 1728595) (lf 1728595)) (node (lf 3383707) (lf 8191210127429340741640) (lf 3383707) (lf 3383707))) (node (node (lf 46732801122323) (lf 136347495612427) (lf 46732801122323) (lf 46732801122323)) (node (lf 16711688377) (lf 900825485704495168) (lf 16711688377) (lf 16711688377)) (node (lf 141302345490593) (lf 1130507970812559392) (lf 141302345490593) (lf 141302345490593)) (node (lf 3522869) (lf 8560181039900245147660) (lf 3522869) (lf 3522869))) (node (node (lf 846764701413179532) (lf 918820091528314908) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 5033730115) (lf 981896876067078220) (lf 5033730115) (lf 5033730115)) (node (lf 7047274569) (lf 1103492971191943216) (lf 7047274569) (lf 7047274569)) (node (lf 3408231) (lf 972881983183503382) (lf 3408231) (lf 3408231)))) (node (node (node (lf 13221568645) (lf 13422878792) (lf 118759605174308) (lf 13221568645)) (node (lf 1324114368157466630) (lf 123159932829786) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 99740291233317385788735498) (lf 1103473177297993736) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 141303956185273) (lf 8559955857719852957704) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1187979) (lf 981890277923356683) (lf 130856380776510) (lf 1187979)) (node (lf 16040583343) (lf 981894675969933364) (lf 16040583343) (lf 16040583343)) (node (lf 12618104422856248672326) (lf 134704671129620) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3326223) (lf 6272559594774731063308) (lf 3326223) (lf 3326223))) (node (node (lf 10805764245) (lf 1035951068658057312) (lf 10805764245) (lf 10805764245)) (node (lf 12953559227) (lf 105561572687936) (lf 12953559227) (lf 12953559227)) (node (lf 15369789603) (lf 1130507971080994852) (lf 15369789603) (lf 15369789603)) (node (lf 3195205) (lf 7305658332095684329492) (lf 3195205) (lf 3195205))) (node (node (lf 6375858207) (lf 1008892086894460956) (lf 6375858207) (lf 6375858207)) (node (lf 55530505183301) (lf 1008926169741606996) (lf 55530505183301) (lf 55530505183301)) (node (lf 199018786078762) (lf 134705074077790) (lf 199018786078762) (lf 199018786078762)) (node (lf 3506547) (lf 765699900402040858) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1122313) (lf 1032203) (lf 972886382303821862) (lf 1122313)) (node (lf 102815948431523) (lf 1032298) (lf 102815948431523) (lf 102815948431523)) (node (lf 130305886871749) (lf 134704671031304) (lf 130305886871749) (lf 130305886871749)) (node (lf 2105533) (lf 909801896485797896) (lf 2105533) (lf 2105533))) (node (node (lf 1140957193) (lf 109958276907019) (lf 1140957193) (lf 1140957193)) (node (lf 3557187619) (lf 125351037157428) (lf 3557187619) (lf 3557187619)) (node (lf 9224371956933029675210) (lf 1130512368188047382) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3375389) (lf 101164465209356) (lf 3375389) (lf 3375389))) (node (node (lf 12416458889) (lf 136348502573176) (lf 12416458889) (lf 12416458889)) (node (lf 12953575611) (lf 109958277005384) (lf 12953575611) (lf 12953575611)) (node (lf 9003074085041039229124) (lf 134702523793446) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3244369) (lf 8560181044298291658772) (lf 3244369) (lf 3244369))) (node (node (lf 10625756967207516225552) (lf 12885426228) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1026930679425286276) (lf 1008926169741606998) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 958563) (lf 1130525565414785092) (lf 958563) (lf 958563)) (node (lf 3506557) (lf 122058139484186) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1204357) (lf 900805696441352220) (lf 891813892027105312) (lf 1204357)) (node (lf 2886000675) (lf 12885770304) (lf 2886000675) (lf 2886000675)) (node (lf 1646665) (lf 119855224012890) (lf 1646665) (lf 1646665)) (node (lf 1859795) (lf 122060287156318) (lf 1859795) (lf 1859795))) (node (node (lf 81000833945388945089052676) (lf 136348502523956) (lf 8560172052492199690288) (lf 81000833945388945089052676)) (node (lf 95119232770189) (lf 94566456393772) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040714443) (lf 1130496974353940492) (lf 16040714443) (lf 16040714443)) (node (lf 3219847) (lf 8560036922513145774088) (lf 3219847) (lf 3219847))) (node (node (lf 5570207763) (lf 136347495596043) (lf 5570207763) (lf 5570207763)) (node (lf 12819161239) (lf 8043699252721969889338) (lf 12819161239) (lf 12819161239)) (node (lf 123160269373646) (lf 138002265882650) (lf 123160269373646) (lf 123160269373646)) (node (lf 3309867) (lf 1071953477733056524) (lf 3309867) (lf 3309867))) (node (node (lf 18143888236557) (lf 864776895999770652) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115557105825) (lf 981896874993287244) (lf 106115557105825) (lf 106115557105825)) (node (lf 135805726941383) (lf 1130514568553513002) (lf 135805726941383) (lf 135805726941383)) (node (lf 3318163) (lf 8560054944608236683286) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1409359877) (lf 85770967695388) (lf 1044953871544025120) (lf 1409359877)) (node (lf 10773132750418740527108) (lf 704596) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 128107668906181) (lf 138001460928574) (lf 128107668906181) (lf 128107668906181)) (node (lf 8523800663) (lf 7231754255613330292744) (lf 8523800663) (lf 8523800663))) (node (node (lf 139275) (lf 102261695397899) (lf 999907981276201030) (lf 139275)) (node (lf 3154468903) (lf 1116987274044571692) (lf 3154468903) (lf 3154468903)) (node (lf 14698569923) (lf 1130485979774369812) (lf 14698569923) (lf 14698569923)) (node (lf 3260681) (lf 972886380290555912) (lf 3260681) (lf 3260681))) (node (node (lf 10182981046450943836164) (lf 1008926172358901850) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 32439015923739) (lf 8486421113790339317824) (lf 32439015923739) (lf 32439015923739)) (node (lf 9445746397716005191840) (lf 1130512368859136032) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3506491) (lf 8559964871516177481748) (lf 3506491) (lf 3506491))) (node (node (lf 990895282651824268) (lf 9150503880653881835548) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 14161584323) (lf 9150593979034708475980) (lf 14161584323) (lf 14161584323)) (node (lf 8121032777) (lf 1130525564072607792) (lf 8121032777) (lf 8121032777)) (node (lf 3441003) (lf 8560172038198548529174) (lf 3441003) (lf 3441003)))) (node (node (node (lf 11074183301) (lf 704523) (lf 999917875538673700) (lf 11074183301)) (node (lf 15503515811) (lf 136354072559706) (lf 15503515811) (lf 15503515811)) (node (lf 8043708269824413548682) (lf 1103478674856214536) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 9445854497302812229816) (lf 6124994647185017716744) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1695889) (lf 105560230330379) (lf 1071978770258968644) (lf 1695889)) (node (lf 4362477585) (lf 1117002666804314164) (lf 4362477585) (lf 4362477585)) (node (lf 16711950553) (lf 137998775828502) (lf 16711950553) (lf 16711950553)) (node (lf 3326229) (lf 7231790286609372577804) (lf 3326229) (lf 3326229))) (node (node (lf 10805764233) (lf 1117015861950873696) (lf 10805764233) (lf 10805764233)) (node (lf 12953559197) (lf 8486511185782886891584) (lf 12953559197) (lf 12953559197)) (node (lf 57731139018789) (lf 1103492970386636836) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211591) (lf 7305703368091958116372) (lf 3211591) (lf 3211591))) (node (node (lf 12819095703) (lf 1116978477951549468) (lf 12819095703) (lf 12819095703)) (node (lf 97926681079912863791333380) (lf 123152416637012) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676909) (lf 16443621560) (lf 15906676909) (lf 15906676909)) (node (lf 3424633) (lf 118757993480218) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1188989884648439812) (lf 94563771711499) (lf 972874287944171562) (lf 1188989884648439812)) (node (lf 837765199746654346) (lf 1008900880973856812) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 130305886822541) (lf 1103509461182251016) (lf 130305886822541) (lf 130305886822541)) (node (lf 1941725) (lf 6493974564656153624584) (lf 1941725) (lf 1941725))) (node (node (lf 2214731785) (lf 112155958018059) (lf 2214731785) (lf 2214731785)) (node (lf 1466515) (lf 1117012562409111604) (lf 1466515) (lf 1466515)) (node (lf 1126021967331868874) (lf 1130525562327777302) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3522845) (lf 130851279159308) (lf 3522845) (lf 3522845))) (node (node (lf 828750302433935496) (lf 102265050841116) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 12953575583) (lf 1008916274136924232) (lf 12953575583) (lf 12953575583)) (node (lf 9003074085041038983332) (lf 1103490771497566246) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3391829) (lf 130856380432404) (lf 3391829) (lf 3391829))) (node (node (lf 123705863954589) (lf 15301640244) (lf 123705863954589) (lf 123705863954589)) (node (lf 47834058006599) (lf 123152416637014) (lf 47834058006599) (lf 47834058006599)) (node (lf 974899) (lf 138004682801220) (lf 974899) (lf 974899)) (node (lf 3408255) (lf 909835981346619418) (lf 3408255) (lf 3408255)))))) (node (node (node (node (node (lf 286725) (lf 1105931) (lf 7305649331493499338784) (lf 286725)) (node (lf 15100813469) (lf 12482936890) (lf 15100813469) (lf 15100813469)) (node (lf 98531217785703672605851654) (lf 126452293746774) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2023669) (lf 1130525565549002822) (lf 2023669) (lf 2023669))) (node (node (lf 106507) (lf 102258474123275) (lf 130856380612650) (lf 106507)) (node (lf 26941055131661) (lf 8043645201829859950636) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707854107422429315212) (lf 1103463281961631756) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 210015244697694) (lf 972865489569316872) (lf 210015244697694) (lf 210015244697694))) (node (node (lf 401425) (lf 1117004867103031372) (lf 401425) (lf 401425)) (node (lf 11363716796102272647188) (lf 1035953265466703924) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 15101304989) (lf 137999446966298) (lf 15101304989) (lf 15101304989)) (node (lf 3326241) (lf 972867688861040652) (lf 3326241) (lf 3326241))) (node (node (lf 50029725442067) (lf 125354795368476) (lf 50029725442067) (lf 50029725442067)) (node (lf 35738356162593) (lf 981894677043822664) (lf 35738356162593) (lf 35738356162593)) (node (lf 65427854647335) (lf 138003206160422) (lf 65427854647335) (lf 65427854647335)) (node (lf 3359063) (lf 1044917583901573142) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1335431) (lf 85770967367708) (lf 972881983854592032) (lf 1335431)) (node (lf 12013838499) (lf 13422477384) (lf 12013838499) (lf 12013838499)) (node (lf 57729259986953) (lf 1035951066711900256) (lf 57729259986953) (lf 57729259986953)) (node (lf 991349) (lf 16846274776) (lf 991349) (lf 991349))) (node (node (lf 112710479126669) (lf 864793387331960843) (lf 882809992917844030) (lf 112710479126669)) (node (lf 130303739076749) (lf 8265123224305089069100) (lf 130303739076749) (lf 130303739076749)) (node (lf 794703) (lf 1130507969470382092) (lf 794703) (lf 794703)) (node (lf 3293443) (lf 855785093397463048) (lf 3293443) (lf 3293443))) (node (node (lf 12013707411) (lf 119852807929867) (lf 12013707411) (lf 12013707411)) (node (lf 1107989974287270038) (lf 1008908577555529786) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 122610177917086) (lf 1103472079396962336) (lf 122610177917086) (lf 122610177917086)) (node (lf 3522861) (lf 118759604977676) (lf 3522861) (lf 3522861))) (node (node (lf 1279039888305586188) (lf 9150449837458353291292) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 9445602264933595545776) (lf 112158642438220) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 9076870068535266394278) (lf 1130531061228175402) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3514795) (lf 1071953478404145174) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630618117) (lf 425995) (lf 8560054952304818077732) (lf 4630618117)) (node (lf 125355869642914) (lf 16643981396) (lf 125355869642914) (lf 125355869642914)) (node (lf 1044945627757707400) (lf 675614718748180488) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 2039929) (lf 6493920521460625080328) (lf 2039929) (lf 2039929))) (node (node (lf 385035) (lf 102263642112058) (lf 15973679288) (lf 385035)) (node (lf 12819243183) (lf 105558753935412) (lf 12819243183) (lf 12819243183)) (node (lf 12544308434414017740820) (lf 1103473178103300116) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3244301) (lf 1044953869933412360) (lf 3244301) (lf 3244301))) (node (node (lf 1237015) (lf 119856096428122) (lf 1237015) (lf 1237015)) (node (lf 105016045559979) (lf 105560230494272) (lf 105016045559979) (lf 105016045559979)) (node (lf 7181475939) (lf 138004682506272) (lf 7181475939) (lf 7181475939)) (node (lf 3408193) (lf 7305631310497920057364) (lf 3408193) (lf 3408193))) (node (node (lf 4228128799) (lf 8265123215508996046876) (lf 4228128799) (lf 4228128799)) (node (lf 14161633475) (lf 1117004866230616140) (lf 14161633475) (lf 14161633475)) (node (lf 136355080093924) (lf 134703329247300) (lf 136355080093924) (lf 136355080093924)) (node (lf 3408241) (lf 972888580253368342) (lf 3408241) (lf 3408241)))) (node (node (node (lf 188423) (lf 15436177510) (lf 891813892429758502) (lf 188423)) (node (lf 32438747488291) (lf 15033417824) (lf 32438747488291) (lf 32438747488291)) (node (lf 1679437) (lf 1130507969201946632) (lf 1679437) (lf 1679437)) (node (lf 2105595) (lf 972859992011096072) (lf 2105595) (lf 2105595))) (node (node (lf 1433735) (lf 109960223162440) (lf 8560289158177139441734) (lf 1433735)) (node (lf 105564995961004) (lf 123151745450036) (lf 105564995961004) (lf 105564995961004)) (node (lf 50033349713947) (lf 1130496975025029142) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293463) (lf 8559955859918876213260) (lf 3293463) (lf 3293463))) (node (node (lf 14564139159) (lf 125351439925259) (lf 14564139159) (lf 14564139159)) (node (lf 35738356244511) (lf 1116998269160849472) (lf 35738356244511) (lf 35738356244511)) (node (lf 128108474425541) (lf 1103509463061299236) (lf 128108474425541) (lf 128108474425541)) (node (lf 3162443) (lf 7305766418486741418004) (lf 3162443) (lf 3162443))) (node (node (lf 35736342749213) (lf 119858310889516) (lf 35736342749213) (lf 35736342749213)) (node (lf 125907840344261) (lf 1117018059967332436) (lf 125907840344261) (lf 125907840344261)) (node (lf 131407076245678) (lf 138003206357054) (lf 131407076245678) (lf 131407076245678)) (node (lf 3187075) (lf 999892582073188378) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 548875) (lf 136348502523915) (lf 8191102054232423186464) (lf 548875)) (node (lf 15100813457) (lf 136351925076026) (lf 15100813457) (lf 15100813457)) (node (lf 127007083520195) (lf 1008926170412744794) (lf 127007083520195) (lf 127007083520195)) (node (lf 2056439) (lf 138004682817606) (lf 2056439) (lf 2056439))) (node (node (lf 1155211) (lf 9060384820) (lf 891813893100847152) (lf 1155211)) (node (lf 1351106279510458380) (lf 7527172396562072010796) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 647239) (lf 137998104739852) (lf 647239) (lf 647239)) (node (lf 17249018081) (lf 972867688592605192) (lf 17249018081) (lf 17249018081))) (node (node (lf 10805715081) (lf 119852807913483) (lf 10805715081) (lf 10805715081)) (node (lf 12819308695) (lf 8456585268) (lf 12819308695) (lf 12819308695)) (node (lf 69825498701915) (lf 138000520839194) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162407) (lf 7453250294686092181516) (lf 3162407) (lf 3162407))) (node (node (lf 50031738707987) (lf 981870486713958428) (lf 50031738707987) (lf 50031738707987)) (node (lf 175926222913568) (lf 1008916276150272072) (lf 175926222913568) (lf 175926222913568)) (node (lf 131407277777095) (lf 134706147672102) (lf 131407277777095) (lf 131407277777095)) (node (lf 3359067) (lf 828752501456273430) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1597579) (lf 1008892084880637959) (lf 8560172043696106668064) (lf 1597579)) (node (lf 12013887651) (lf 13422805064) (lf 12013887651) (lf 12013887651)) (node (lf 7047028745) (lf 123153758896224) (lf 7047028745) (lf 7047028745)) (node (lf 2040053) (lf 5460866824533992112136) (lf 2040053) (lf 2040053))) (node (node (lf 112711552835717) (lf 102263641784378) (lf 909834889216999492) (lf 112711552835717)) (node (lf 8707709976289488486540) (lf 8486511174787770613804) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 794697) (lf 134704671064076) (lf 794697) (lf 794697)) (node (lf 3449251) (lf 118759604944904) (lf 3449251) (lf 3449251))) (node (node (lf 945853788350218387) (lf 7114244107) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 1581241) (lf 981886981804605498) (lf 1581241) (lf 1581241)) (node (lf 123710025212121) (lf 1130500274231050272) (lf 123710025212121) (lf 123710025212121)) (node (lf 3391797) (lf 8560172032700990390284) (lf 3391797) (lf 3391797))) (node (node (lf 121506840682637) (lf 8043681221830785957916) (lf 121506840682637) (lf 121506840682637)) (node (lf 9445602263833815416992) (lf 1117004865827684428) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 7047274597) (lf 1103489672657010736) (lf 7047274597) (lf 7047274597)) (node (lf 3457381) (lf 1044936278686892054) (lf 3457381) (lf 3457381)))) (node (node (node (lf 9463472261) (lf 12483387450) (lf 855785095276511268) (lf 9463472261)) (node (lf 1368103) (lf 868438) (lf 1368103) (lf 1368103)) (node (lf 58829979607107) (lf 1130491476527284232) (lf 58829979607107) (lf 58829979607107)) (node (lf 206716307144808) (lf 7305577260705321746440) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 647199) (lf 105558753935371) (lf 8560181067388035842110) (lf 647199)) (node (lf 16040452267) (lf 105561572507700) (lf 16040452267) (lf 16040452267)) (node (lf 65427317907527) (lf 1103486372243030036) (lf 65427317907527) (lf 65427317907527)) (node (lf 3244303) (lf 5903624713299868942348) (lf 3244303) (lf 3244303))) (node (node (lf 10256777031044682629126) (lf 119855223881739) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1126004373065261226) (lf 1008911876090413120) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 7181459491) (lf 1103478676735262756) (lf 7181459491) (lf 7181459491)) (node (lf 3522881) (lf 7305649324896429572116) (lf 3522881) (lf 3522881))) (node (node (lf 6375596059) (lf 8412724189696705167388) (lf 6375596059) (lf 6375596059)) (node (lf 42336097181763) (lf 7114244180) (lf 42336097181763) (lf 42336097181763)) (node (lf 136355080077512) (lf 14497022069) (lf 136355080077512) (lf 136355080077512)) (node (lf 3391859) (lf 130856380448790) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1237127) (lf 16643981323) (lf 1044936279760633894) (lf 1237127)) (node (lf 90068884532267570048622602) (lf 136354877866086) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5167947789) (lf 1130512367248523272) (lf 5167947789) (lf 5167947789)) (node (lf 2105589) (lf 101164196773896) (lf 2105589) (lf 2105589))) (node (node (lf 1695919) (lf 1008916276754251848) (lf 1044957173837004894) (lf 1695919)) (node (lf 105564995944592) (lf 8456405044) (lf 105564995944592) (lf 105564995944592)) (node (lf 1558295504352788506) (lf 1103486372377247766) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3244315) (lf 8559964867118130970636) (lf 3244315) (lf 3244315))) (node (node (lf 12416360585) (lf 136347495776267) (lf 12416360585) (lf 12416360585)) (node (lf 69823216705583) (lf 9150503904843137646664) (lf 69823216705583) (lf 69823216705583)) (node (lf 130307766132901) (lf 1103478676869480486) (lf 130307766132901) (lf 130307766132901)) (node (lf 3490125) (lf 7453376399873705295892) (lf 3490125) (lf 3490125))) (node (node (lf 10625612834976808796176) (lf 11543593004) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1026932878649893058) (lf 136347495776340) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 860209) (lf 1130512371275055172) (lf 860209) (lf 860209)) (node (lf 3416479) (lf 891809487940616218) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 77978150488493595035746308) (lf 85765396856843) (lf 7305703374689027883040) (lf 77978150488493595035746308)) (node (lf 2617548835) (lf 12885606464) (lf 2617548835) (lf 2617548835)) (node (lf 1035937878814244998) (lf 1035947768177016922) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 2056419) (lf 1103509465611436106) (lf 2056419) (lf 2056419))) (node (node (lf 42333143965709) (lf 119852807651339) (lf 1044936280431722544) (lf 42333143965709)) (node (lf 103915728511147) (lf 1008900880974118956) (lf 103915728511147) (lf 103915728511147)) (node (lf 6375989319) (lf 1103473177566429196) (lf 6375989319) (lf 6375989319)) (node (lf 3162371) (lf 7453232278088559411208) (lf 3162371) (lf 3162371))) (node (node (lf 1204243) (lf 9060565076) (lf 1204243) (lf 1204243)) (node (lf 12819259559) (lf 864793391492759610) (lf 12819259559) (lf 12819259559)) (node (lf 105784551419033653416149022) (lf 134703462531098) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3309863) (lf 828759097855049740) (lf 3309863) (lf 3309863))) (node (node (lf 85232590957989897410068490) (lf 837755299711893532) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115691389089) (lf 9150620998433449492552) (lf 106115691389089) (lf 106115691389089)) (node (lf 131407143526599) (lf 138001058709546) (lf 131407143526599) (lf 131407143526599)) (node (lf 3490139) (lf 7305658333195195957270) (lf 3490139) (lf 3490139)))) (node (node (node (lf 7158066364012550996100) (lf 85769020735499) (lf 1071965573703319584) (lf 7158066364012550996100)) (node (lf 55528894275619) (lf 125358016593996) (lf 55528894275619) (lf 55528894275619)) (node (lf 128107668906183) (lf 1117018060370149476) (lf 128107668906183) (lf 128107668906183)) (node (lf 8121147495) (lf 6124949611188743929864) (lf 8121147495) (lf 8121147495))) (node (node (lf 7527046280383705464964) (lf 1008908577555300359) (lf 130855038550084) (lf 7527046280383705464964)) (node (lf 3288719403) (lf 1035922479409578028) (lf 3288719403) (lf 3288719403)) (node (lf 5839167571) (lf 1103509461450686476) (lf 5839167571) (lf 5839167571)) (node (lf 3178761) (lf 7305793433487435923464) (lf 3178761) (lf 3178761))) (node (node (lf 46732801187861) (lf 9060728918) (lf 46732801187861) (lf 46732801187861)) (node (lf 1531963) (lf 918839882737614912) (lf 1531963) (lf 1531963)) (node (lf 141302345441441) (lf 1103489671583268896) (lf 141302345441441) (lf 141302345441441)) (node (lf 3359035) (lf 1071965572361142284) (lf 3359035) (lf 3359035))) (node (node (lf 990879889489035404) (lf 918820091662532636) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 5033746499) (lf 9150566957436944203852) (lf 5033746499) (lf 5033746499)) (node (lf 8121032805) (lf 1130514568956166192) (lf 8121032805) (lf 8121032805)) (node (lf 3457383) (lf 8191210135125922136086) (lf 3457383) (lf 3457383)))) (node (node (node (lf 10000375941) (lf 13691314252) (lf 8560172045895129923620) (lf 10000375941)) (node (lf 1324114368627269638) (lf 125358956118106) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 120410416455883) (lf 1130494775062216712) (lf 120410416455883) (lf 120410416455883)) (node (lf 141303956054201) (lf 1071938084301602824) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1187975) (lf 1008911876090232843) (lf 972886384317087812) (lf 1187975)) (node (lf 1450033) (lf 1026930672914726964) (lf 1450033) (lf 1450033)) (node (lf 12618104422856248672278) (lf 1103509461987557396) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3178773) (lf 6493920523659648335884) (lf 3178773) (lf 3178773))) (node (node (lf 10134659209) (lf 123154362876000) (lf 10134659209) (lf 10134659209)) (node (lf 12685107373) (lf 8265123235300205346880) (lf 12685107373) (lf 12685107373)) (node (lf 15504007363) (lf 1103489671851704356) (lf 15504007363) (lf 15504007363)) (node (lf 3227973) (lf 8191102047635353419796) (lf 3227973) (lf 3227973))) (node (node (lf 10805829783) (lf 1035913683316555804) (lf 10805829783) (lf 10805829783)) (node (lf 55531042054213) (lf 119853881704532) (lf 55531042054213) (lf 55531042054213)) (node (lf 199018785882154) (lf 138003608961118) (lf 199018785882154) (lf 199018785882154)) (node (lf 3252619) (lf 101165807435802) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1188959098322862084) (lf 1138814) (lf 999917875672891430) (lf 1188959098322862084)) (node (lf 102816082649251) (lf 16644030584) (lf 102816082649251) (lf 102816082649251)) (node (lf 112713566560397) (lf 138003205914632) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007277) (lf 118756382818312) (lf 2007277) (lf 2007277))) (node (node (lf 2214731789) (lf 1117002667811340360) (lf 2214731789) (lf 2214731789)) (node (lf 3557187603) (lf 136347495612468) (lf 3557187603) (lf 3557187603)) (node (lf 1126021967399051474) (lf 1130514567211335702) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3440925) (lf 855760899175301132) (lf 3440925) (lf 3440925))) (node (node (lf 14563942537) (lf 136347898544139) (lf 14563942537) (lf 14563942537)) (node (lf 106115691405487) (lf 1117002666804412488) (lf 106115691405487) (lf 106115691405487)) (node (lf 9003074085041039229092) (lf 138001058676774) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3260753) (lf 1071965572898013204) (lf 3260753) (lf 3260753))) (node (node (lf 10625756967207516209168) (lf 13422362676) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 1026932878448541828) (lf 119853881704534) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 958547) (lf 1103509465208782916) (lf 958547) (lf 958547)) (node (lf 3539325) (lf 127555697704986) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1335429) (lf 900805692213133323) (lf 118759605141536) (lf 1335429)) (node (lf 3422871587) (lf 136352327729216) (lf 3422871587) (lf 3422871587)) (node (lf 4899528773) (lf 1117012562812010586) (lf 4899528773) (lf 4899528773)) (node (lf 1859763) (lf 134705074339934) (lf 1859763) (lf 1859763))) (node (node (lf 81000834017446539126980612) (lf 136347495333899) (lf 972886382974910512) (lf 81000834017446539126980612)) (node (lf 130303739125901) (lf 981879282807259180) (lf 130303739125901) (lf 130303739125901)) (node (lf 14966972615) (lf 1103478675124649996) (lf 14966972615) (lf 14966972615)) (node (lf 3227907) (lf 828755799051681800) (lf 3227907) (lf 3227907))) (node (node (lf 1812127763) (lf 136348770959444) (lf 1812127763) (lf 1812127763)) (node (lf 16577454231) (lf 9150503897146556252218) (lf 16577454231) (lf 16577454231)) (node (lf 1008928926708908190) (lf 16846094362) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3375405) (lf 855785093665898508) (lf 3375405) (lf 3375405))) (node (node (lf 15944730714125) (lf 864776896133988380) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115288670369) (lf 1008918473160163404) (lf 106115288670369) (lf 106115288670369)) (node (lf 135805726941351) (lf 138003206193194) (lf 135805726941351) (lf 135805726941351)) (node (lf 3375457) (lf 828759098526138390) (lf 3375457) (lf 3375457)))) (node (node (node (lf 2483101701) (lf 85770362912779) (lf 130856380530720) (lf 2483101701)) (node (lf 10773348923200854310916) (lf 14630469716) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 119310502109321) (lf 138001997799494) (lf 119310502109321) (lf 119310502109321)) (node (lf 7986798679) (lf 972854494452875272) (lf 7986798679) (lf 7986798679))) (node (node (lf 253969) (lf 102263910383674) (lf 1044943977549987910) (lf 253969)) (node (lf 4228243499) (lf 900822184887795764) (lf 4228243499) (lf 4228243499)) (node (lf 14698569875) (lf 137998641610772) (lf 14698569875) (lf 14698569875)) (node (lf 3293449) (lf 8191246156226359771144) (lf 3293449) (lf 3293449))) (node (node (lf 10182981059645083369476) (lf 1008926169741606923) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1414164371814629418) (lf 918839884214009920) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1153045214564941984) (lf 1130514567882424352) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3522875) (lf 101165002080276) (lf 3522875) (lf 3522875))) (node (node (lf 8117414157133615890572) (lf 918820094346887196) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 15235326147) (lf 1008918475173527628) (lf 15235326147) (lf 15235326147)) (node (lf 136904835916005) (lf 1103509463866605616) (lf 136904835916005) (lf 136904835916005)) (node (lf 3457387) (lf 1071964473520586774) (lf 3457387) (lf 3457387)))) (node (node (node (lf 13221666949) (lf 15033491552) (lf 828755801064947750) (lf 13221666949)) (node (lf 15503581351) (lf 14630764634) (lf 15503581351) (lf 15503581351)) (node (lf 927853687049044106) (lf 1130500272620437512) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 9187586568371679461560) (lf 6493929528659879837704) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1302667) (lf 1116998269764829248) (lf 8560199086184591867974) (lf 1302667)) (node (lf 11215908654132681342992) (lf 112155823800372) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16711885001) (lf 1130491477466808342) (lf 16711885001) (lf 16711885001)) (node (lf 3162391) (lf 7305577262904345001996) (lf 3162391) (lf 3162391))) (node (node (lf 12416458903) (lf 1117015860944044043) (lf 12416458903) (lf 12416458903)) (node (lf 12684992669) (lf 1008911876761583680) (lf 12684992669) (lf 12684992669)) (node (lf 13134604255219359170628) (lf 1130514568150859812) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3227975) (lf 1071953478269927444) (lf 3227975) (lf 3227975))) (node (node (lf 14966579351) (lf 105564659515436) (lf 14966579351) (lf 14966579351)) (node (lf 97926681115941660810297348) (lf 1117015860944044116) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906480301) (lf 16846274744) (lf 15906480301) (lf 15906480301)) (node (lf 3449251) (lf 101166210138138) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1188989885118226438) (lf 1008900880973791243) (lf 8560081977201117233194) (lf 1188989885118226438)) (node (lf 837764100167843978) (lf 94565113954348) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1062970472097464516) (lf 1130531058946473992) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1941693) (lf 828750301493461000) (lf 1941693) (lf 1941693))) (node (node (lf 3288473609) (lf 981896874993221643) (lf 3288473609) (lf 3288473609)) (node (lf 12550824099) (lf 119855223881780) (lf 12550824099) (lf 12550824099)) (node (lf 15101305051) (lf 1103509462121775126) (lf 15101305051) (lf 15101305051)) (node (lf 3178785) (lf 828750301761896460) (lf 3178785) (lf 3178785))) (node (node (lf 972865490509791368) (lf 109961632350236) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 12819325103) (lf 1026930672914841672) (lf 12819325103) (lf 12819325103)) (node (lf 1892455) (lf 1130512369261789222) (lf 1892455) (lf 1892455)) (node (lf 3424597) (lf 1071978767037743124) (lf 3424597) (lf 3424597))) (node (node (lf 12953329823) (lf 868404) (lf 12953329823) (lf 12953329823)) (node (lf 56630687899719) (lf 1117015860944044118) (lf 56630687899719) (lf 56630687899719)) (node (lf 811091) (lf 1130514570432561222) (lf 811091) (lf 811091)) (node (lf 3441023) (lf 1044943972181000218) (lf 3441023) (lf 3441023)))))) (node (node (node (node (node (lf 548869) (lf 105562176487435) (lf 8560027928508030550048) (lf 548869)) (node (lf 106113677893777) (lf 119859250413626) (lf 106113677893777) (lf 106113677893777)) (node (lf 98531217821735768226848774) (lf 136347495776342) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 2007267) (lf 1103509465343000646) (lf 2007267) (lf 2007267))) (node (node (lf 221195) (lf 105557411659787) (lf 1071978768514138154) (lf 221195)) (node (lf 24741897609229) (lf 8265006130714777223212) (lf 24741897609229) (lf 24741897609229)) (node (lf 1062970472097415308) (lf 1130484879725854732) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 210015244697662) (lf 8560009900915381501960) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 9731940489) (lf 112158642372619) (lf 9731940489) (lf 9731940489)) (node (lf 1387172460461588500) (lf 1117018059967332404) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 14832738461) (lf 134701180551194) (lf 14832738461) (lf 14832738461)) (node (lf 3178789) (lf 8560027917512914272268) (lf 3178789) (lf 3178789))) (node (node (lf 50031738724379) (lf 136349911810076) (lf 50031738724379) (lf 50031738724379)) (node (lf 175926223028272) (lf 981894678385999944) (lf 175926223028272) (lf 175926223028272)) (node (lf 13208400238713586335782) (lf 1103503965637296166) (lf 13208400238713586335782) (lf 13208400238713586335782)) (node (lf 3408215) (lf 7010483406417541988374) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1597575) (lf 85767678558219) (lf 7305793446681575456800) (lf 1597575)) (node (lf 11476983971) (lf 123158724870216) (lf 11476983971) (lf 11476983971)) (node (lf 7047028805) (lf 9150621011627589025888) (lf 7047028805) (lf 7047028805)) (node (lf 958565) (lf 138004683014238) (lf 958565) (lf 958565))) (node (node (lf 112711552868493) (lf 900822184887795723) (lf 891817192172601406) (lf 112711552868493)) (node (lf 6936768500368374268044) (lf 981879283881033772) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6510190665) (lf 1103490769752735756) (lf 6510190665) (lf 6510190665)) (node (lf 3318163) (lf 882806691161735176) (lf 3318163) (lf 3318163))) (node (node (lf 14161191059) (lf 123154362794070) (lf 14161191059) (lf 14161191059)) (node (lf 1107986675349635222) (lf 102263037804602) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1843297) (lf 1130494776672829472) (lf 1843297) (lf 1843297)) (node (lf 3178801) (lf 1044936278015803404) (lf 3178801) (lf 3178801))) (node (node (lf 88521223348365) (lf 864776898818342940) (lf 88521223348365) (lf 88521223348365)) (node (lf 9445602264933595545760) (lf 981896874993303628) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 9076843046387410583718) (lf 138004682588202) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3375461) (lf 891813891356016662) (lf 3375461) (lf 3375461)))) (node (node (node (lf 2483200005) (lf 1138740) (lf 828759099465662500) (lf 2483200005)) (node (lf 1026915284114751620) (lf 1032276) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1044953874296258696) (lf 1130485978969063432) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1693419988264583272) (lf 828743704423596040) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 253959) (lf 102263037575179) (lf 1044957171689521246) (lf 253959)) (node (lf 16040468655) (lf 981890277923356724) (lf 16040468655) (lf 16040468655)) (node (lf 1531287650685190164) (lf 1103475377126588436) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 3326221) (lf 8560289124092278980616) (lf 3326221) (lf 3326221))) (node (node (lf 1252017190627065862) (lf 1117012562409111563) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 105015911276715) (lf 1116998268757901376) (lf 105015911276715) (lf 105015911276715)) (node (lf 6778806339) (lf 1103473179177041956) (lf 6778806339) (lf 6778806339)) (node (lf 3440961) (lf 1071944682176774164) (lf 3440961) (lf 3440961))) (node (node (lf 6375612447) (lf 981870487788011548) (lf 6375612447) (lf 6375612447)) (node (lf 15235375299) (lf 119852807929940) (lf 15235375299) (lf 15235375299)) (node (lf 128108541542600) (lf 134703463465030) (lf 128108541542600) (lf 128108541542600)) (node (lf 3457393) (lf 8560199059796312801302) (lf 3457393) (lf 3457393)))) (node (node (node (lf 319495) (lf 1106026) (lf 909828290939273254) (lf 319495)) (node (lf 58827831894059) (lf 126459138850916) (lf 58827831894059) (lf 58827831894059)) (node (lf 5167996997) (lf 1103489669972656136) (lf 5167996997) (lf 5167996997)) (node (lf 2056429) (lf 8559964864919107715080) (lf 2056429) (lf 2056429))) (node (node (lf 1695879) (lf 109956800512011) (lf 1071984267951407174) (lf 1695879)) (node (lf 97318457409680) (lf 125351037141044) (lf 97318457409680) (lf 97318457409680)) (node (lf 1558297154224275530) (lf 1103478675795738646) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3326231) (lf 1071938084570038284) (lf 3326231) (lf 3326231))) (node (node (lf 10805747849) (lf 126450951569419) (lf 10805747849) (lf 10805747849)) (node (lf 69823350956091) (lf 918844280784126024) (lf 69823350956091) (lf 69823350956091)) (node (lf 128108474425509) (lf 134706147655716) (lf 128108474425509) (lf 128108474425509)) (node (lf 3195211) (lf 7305793440084505690132) (lf 3195211) (lf 3195211))) (node (node (lf 35736342732817) (lf 123156845821996) (lf 35736342732817) (lf 35736342732817)) (node (lf 112713432342661) (lf 125352782102612) (lf 112713432342661) (lf 112713432342661)) (node (lf 16040706222) (lf 1130525565012131902) (lf 16040706222) (lf 16040706222)) (node (lf 3219847) (lf 1044928579017981978) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 286739) (lf 9060728843) (lf 7305676353091263610912) (lf 286739)) (node (lf 15101075617) (lf 12483280954) (lf 15101075617) (lf 15101075617)) (node (lf 127007486189767) (lf 9150593986731289870426) (lf 127007486189767) (lf 127007486189767)) (node (lf 2023651) (lf 138003206455370) (lf 2023651) (lf 2023651))) (node (node (lf 1400971) (lf 5637570571) (lf 909828291610361904) (lf 1400971)) (node (lf 1351104630041640972) (lf 900814489111822380) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 778319) (lf 1103469879031496716) (lf 778319) (lf 778319)) (node (lf 17249018049) (lf 6494001586253917896712) (lf 17249018049) (lf 17249018049))) (node (node (lf 11879456905) (lf 123154362794068) (lf 11879456905) (lf 11879456905)) (node (lf 16577454265) (lf 136347898544180) (lf 16577454265) (lf 16577454265)) (node (lf 53332690034719) (lf 16845832218) (lf 53332690034719) (lf 53332690034719)) (node (lf 3211559) (lf 972870987395973132) (lf 3211559) (lf 3211559))) (node (node (lf 85231410240267290920763402) (lf 1116978477548339228) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115691421881) (lf 8486529204579442917448) (lf 106115691421881) (lf 106115691421881)) (node (lf 131407277777063) (lf 138004682555430) (lf 131407277777063) (lf 131407277777063)) (node (lf 3391835) (lf 7305649325995941199894) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1335443) (lf 1008892087498440732) (lf 1071964474191675424) (lf 1335443)) (node (lf 15235113123) (lf 13690896460) (lf 15235113123) (lf 15235113123)) (node (lf 119310502125765) (lf 1117015861346893920) (lf 119310502125765) (lf 119310502125765)) (node (lf 2007269) (lf 5534653800828964536328) (lf 2007269) (lf 2007269))) (node (node (lf 112711552966797) (lf 102260353220619) (lf 118760410644548) (lf 112711552966797)) (node (lf 8707709974640019669132) (lf 1008900881645305900) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 598033) (lf 138003205947404) (lf 598033) (lf 598033)) (node (lf 3482023) (lf 999900281473581064) (lf 3482023) (lf 3482023))) (node (node (lf 1220629) (lf 136347495612423) (lf 1220629) (lf 1220629)) (node (lf 16711688377) (lf 1116994970625966138) (lf 16711688377) (lf 16711688377)) (node (lf 141302345490649) (lf 134702523744288) (lf 141302345490649) (lf 141302345490649)) (node (lf 3424565) (lf 1071964472849498124) (lf 3424565) (lf 3424565))) (node (node (lf 103914386137229) (lf 8265042150715703230492) (lf 103914386137229) (lf 103914386137229)) (node (lf 1597507) (lf 8265123241897275113548) (lf 1597507) (lf 1597507)) (node (lf 66527500755045) (lf 1103490772168654896) (lf 66527500755045) (lf 66527500755045)) (node (lf 3506533) (lf 130854232965142) (lf 3506533) (lf 3506533)))) (node (node (node (lf 10000343173) (lf 12886007872) (lf 882806693040783396) (lf 10000343173)) (node (lf 1324083581831888902) (lf 16643981398) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 99739700883462732043010058) (lf 1103472077786349576) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136905775456473) (lf 7453151213295266594824) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 647215) (lf 105562176667712) (lf 999917877283504190) (lf 647215)) (node (lf 12819226791) (lf 918844280247222324) (lf 12819226791) (lf 12819226791)) (node (lf 52232641372183) (lf 1103489670777962516) (lf 52232641372183) (lf 52232641372183)) (node (lf 3260687) (lf 6051198665889813790732) (lf 3260687) (lf 3260687))) (node (node (lf 1237139) (lf 1026943867054456839) (lf 1237139) (lf 1237139)) (node (lf 1126003273486450858) (lf 105560230510656) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 15504023779) (lf 1130500274499485732) (lf 15504023779) (lf 15504023779)) (node (lf 3547567) (lf 8560027921910960783380) (lf 3547567) (lf 3547567))) (node (node (lf 4228112407) (lf 1008892085552283676) (lf 4228112407) (lf 4228112407)) (node (lf 55530505150531) (lf 136347495612500) (lf 55530505150531) (lf 55530505150531)) (node (lf 58830516477995) (lf 16443441336) (lf 58830516477995) (lf 58830516477995)) (node (lf 3424627) (lf 8560289131788860375062) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1368199) (lf 16644137080) (lf 130854233096230) (lf 1368199)) (node (lf 90068884532267569981440010) (lf 15436071014) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1495237412451287052) (lf 1103492968507588616) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2105581) (lf 882780298318921736) (lf 2105581) (lf 2105581))) (node (node (lf 7600842271574581133446) (lf 1026930672914726923) (lf 130856783642718) (lf 7600842271574581133446)) (node (lf 1466419) (lf 119852807929908) (lf 1466419) (lf 1466419)) (node (lf 12765570287405265141786) (lf 1130507970141470742) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3277083) (lf 1071939184081682444) (lf 3277083) (lf 3277083))) (node (node (lf 14563844233) (lf 136348770959466) (lf 14563844233) (lf 14563844233)) (node (lf 11732417495893935505438) (lf 1008916274136907848) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 128108474179749) (lf 1130500274633703462) (lf 128108474179749) (lf 128108474179749)) (node (lf 3178833) (lf 972886381095862292) (lf 3178833) (lf 3178833))) (node (node (lf 10625756950164884652048) (lf 136350985551916) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 918844288368394372) (lf 8456585300) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 24696913968) (lf 134704671522884) (lf 24696913968) (lf 24696913968)) (node (lf 3441021) (lf 107764488110106) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 1106053) (lf 837755296490422283) (lf 1071953479075233824) (lf 1106053)) (node (lf 2885984291) (lf 119859653066816) (lf 2885984291) (lf 2885984291)) (node (lf 1035941177416278150) (lf 1035947769519194202) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 2056403) (lf 134706147967050) (lf 2056403) (lf 2056403))) (node (node (lf 42334217805837) (lf 125351036878859) (lf 130854233178160) (lf 42334217805837)) (node (lf 97318390292621) (lf 94565114216492) (lf 97318390292621) (lf 97318390292621)) (node (lf 13893198023) (lf 1130494775330652172) (lf 13893198023) (lf 13893198023)) (node (lf 3187075) (lf 972868788104249352) (lf 3187075) (lf 3187075))) (node (node (lf 1543675923) (lf 7114227723) (lf 1543675923) (lf 1543675923)) (node (lf 12819259543) (lf 7527172404258653405242) (lf 12819259543) (lf 12819259543)) (node (lf 123710025195727) (lf 138001997414426) (lf 123710025195727) (lf 123710025195727)) (node (lf 3326247) (lf 972874285930905612) (lf 3326247) (lf 3326247))) (node (node (lf 1286173) (lf 9150422815860589019164) (lf 1286173) (lf 1286173)) (node (lf 106115691323553) (lf 109959619362888) (lf 106115691323553) (lf 106115691323553)) (node (lf 131407143526567) (lf 1130507971483648042) (lf 131407143526567) (lf 131407143526567)) (node (lf 3539291) (lf 8191102048734865047574) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1089541) (lf 1116978478555529244) (lf 972888580924456992) (lf 1089541)) (node (lf 55528894341157) (lf 136353133035596) (lf 55528894341157) (lf 55528894341157)) (node (lf 119310502125705) (lf 1117019159881777254) (lf 119310502125705) (lf 119310502125705)) (node (lf 8121147479) (lf 6493884492663606050824) (lf 8121147479) (lf 8121147479))) (node (node (lf 7527046286980976582794) (lf 1008908580172857402) (lf 909835988728627270) (lf 7527046286980976582794)) (node (lf 3288719399) (lf 1116987273641803820) (lf 3288719399) (lf 3288719399)) (node (lf 6107603027) (lf 134706147459084) (lf 6107603027) (lf 6107603027)) (node (lf 3211529) (lf 972885280778911752) (lf 3211529) (lf 3211529))) (node (node (lf 46732801122309) (lf 8456421387) (lf 46732801122309) (lf 46732801122309)) (node (lf 34638576115755) (lf 8265060184905422045248) (lf 34638576115755) (lf 34638576115755)) (node (lf 1153045214564942040) (lf 891800695001890848) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3391803) (lf 999917873928060940) (lf 3391803) (lf 3391803))) (node (node (lf 990895282853224596) (lf 8265060165114212745244) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 13356277955) (lf 981896877409255500) (lf 13356277955) (lf 13356277955)) (node (lf 7047258185) (lf 134704671359024) (lf 7047258185) (lf 7047258185)) (node (lf 3359083) (lf 7305793441184017317910) (lf 3359083) (lf 3359083)))) (node (node (node (lf 11074117765) (lf 13690830859) (lf 972886382169604132) (lf 11074117765)) (node (lf 10847144907794593103878) (lf 126458467762266) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 120410282221763) (lf 1103475376321282056) (lf 120410282221763) (lf 120410282221763)) (node (lf 136904835801273) (lf 5903633718300100444168) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1302673) (lf 1026926274868150283) (lf 1071965576119238724) (lf 1302673)) (node (lf 4362477615) (lf 1035937872303685684) (lf 4362477615) (lf 4362477615)) (node (lf 136904298930377) (lf 1130531059751780372) (lf 136904298930377) (lf 136904298930377)) (node (lf 3195157) (lf 828743704692031500) (lf 3195157) (lf 3195157))) (node (node (lf 12416376981) (lf 123152416636939) (lf 12416376981) (lf 12416376981)) (node (lf 12685107357) (lf 9150566950839874437184) (lf 12685107357) (lf 12685107357)) (node (lf 15504007331) (lf 1103490771363348516) (lf 15504007331) (lf 15504007331)) (node (lf 3342661) (lf 8191120062033862934548) (lf 3342661) (lf 3342661))) (node (node (lf 12819112095) (lf 1116978477548781596) (lf 12819112095) (lf 12819112095)) (node (lf 55531042086981) (lf 1117012562409111636) (lf 55531042086981) (lf 55531042086981)) (node (lf 1630361895557480490) (lf 134705745166440) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3375481) (lf 855771894291628058) (lf 3375481) (lf 3375481)))) (node (node (node (lf 9740205138888510980100) (lf 837764092583575563) (lf 1071978768245702694) (lf 9740205138888510980100)) (node (lf 6862972516324592599178) (lf 900814488306352172) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 121509793849485) (lf 1103503963624030216) (lf 121509793849485) (lf 121509793849485)) (node (lf 2007261) (lf 6051252706886319079432) (lf 2007261) (lf 2007261))) (node (node (lf 3288473613) (lf 109960223506504) (lf 3288473613) (lf 3288473613)) (node (lf 1532083) (lf 8456421428) (lf 1532083) (lf 1532083)) (node (lf 1126021967399051466) (lf 134704671146006) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3473693) (lf 891789696731136012) (lf 3473693) (lf 3473693))) (node (node (lf 14564139169) (lf 94568469331996) (lf 14564139169) (lf 14564139169)) (node (lf 106115691405471) (lf 109959619182664) (lf 106115691405471) (lf 106115691405471)) (node (lf 9003056068993060733092) (lf 1130507971215212582) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3342673) (lf 999917874464931860) (lf 3342673) (lf 3342673))) (node (node (lf 10805829789) (lf 14630469684) (lf 10805829789) (lf 10805829789)) (node (lf 1026932878649892996) (lf 1117012562409111638) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 974947) (lf 1130531062973005892) (lf 974947) (lf 974947)) (node (lf 3359103) (lf 130854634897434) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1597573) (lf 918820090991050763) (lf 999900283084193824) (lf 1597573)) (node (lf 6644097059) (lf 12885934144) (lf 6644097059) (lf 6644097059)) (node (lf 40136939708425) (lf 1026943867457142880) (lf 40136939708425) (lf 40136939708425)) (node (lf 1728691) (lf 134705745428584) (lf 1728691) (lf 1728691))) (node (node (lf 81000834017453136398098442) (lf 136348770959412) (lf 999917876343980080) (lf 81000834017453136398098442)) (node (lf 97318390243469) (lf 1008900880974135340) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040714439) (lf 1130500272888872972) (lf 16040714439) (lf 16040714439)) (node (lf 3252619) (lf 828759097586614280) (lf 3252619) (lf 3252619))) (node (node (lf 5570224147) (lf 9060728916) (lf 5570224147) (lf 5570224147)) (node (lf 16577257623) (lf 918836587021303866) (lf 16577257623) (lf 16577257623)) (node (lf 123160269373598) (lf 138003608223770) (lf 123160269373598) (lf 123160269373598)) (node (lf 3391789) (lf 882806691430170636) (lf 3391789) (lf 3391789))) (node (node (lf 18143888187405) (lf 8043645193033766928412) (lf 18143888187405) (lf 18143888187405)) (node (lf 141300197695665) (lf 1026932871938080844) (lf 141300197695665) (lf 141300197695665)) (node (lf 131407143297191) (lf 1103503965905731626) (lf 131407143297191) (lf 131407143297191)) (node (lf 3408225) (lf 7305703369191469744150) (lf 3408225) (lf 3408225)))) (node (node (node (lf 4630585349) (lf 11543085067) (lf 828753601907441700) (lf 4630585349)) (node (lf 125905692565667) (lf 15033172052) (lf 125905692565667) (lf 125905692565667)) (node (lf 128106595131529) (lf 1103458883646619656) (lf 128106595131529) (lf 128106595131529)) (node (lf 16712130791) (lf 5534689829625983565832) (lf 16712130791) (lf 16712130791))) (node (node (lf 385041) (lf 1116994970222804999) (lf 130855172767814) (lf 385041)) (node (lf 4228243495) (lf 981886979388424244) (lf 4228243495) (lf 4228243495)) (node (lf 119860928987282) (lf 1130491477332590612) (lf 119860928987282) (lf 119860928987282)) (node (lf 3326217) (lf 8560181037701221892104) (lf 3326217) (lf 3326217))) (node (node (lf 10537312403) (lf 1026940568519524363) (lf 10537312403) (lf 10537312403)) (node (lf 1414164371814629402) (lf 9150503900445091135552) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1153045214564909216) (lf 134704671227936) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3244351) (lf 891794094777647124) (lf 3244351) (lf 3244351))) (node (node (lf 1302559) (lf 1116978477548601372) (lf 1302559) (lf 1302559)) (node (lf 13624729795) (lf 9150611993433217990732) (lf 13624729795) (lf 13624729795)) (node (lf 128108608659657) (lf 134706147754032) (lf 128108608659657) (lf 128108608659657)) (node (lf 3506539) (lf 972886381230080022) (lf 3506539) (lf 3506539)))) (node (node (node (lf 13221798021) (lf 15033171979) (lf 828759099599880230) (lf 13221798021)) (node (lf 1035923583015338118) (lf 125359358771296) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 981897982156300426) (lf 134702523547656) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2056411) (lf 828744803935240200) (lf 2056411) (lf 2056411))) (node (node (lf 1433739) (lf 105562176995392) (lf 999917877820375110) (lf 1433739)) (node (lf 106114751783085) (lf 981896874993221684) (lf 106114751783085) (lf 106114751783085)) (node (lf 136354476007624) (lf 1103472078725873686) (lf 136354476007624) (lf 136354476007624)) (node (lf 3211543) (lf 7453151215494289850380) (lf 3211543) (lf 3211543))) (node (node (lf 14563942551) (lf 123154363039840) (lf 14563942551) (lf 14563942551)) (node (lf 864795044787617948) (lf 9150593972437638709312) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 13134604255219359170596) (lf 134704671260708) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3260743) (lf 882806691967041556) (lf 3260743) (lf 3260743))) (node (node (lf 14966841503) (lf 112161729380396) (lf 14966841503) (lf 14966841503)) (node (lf 112713432342723) (lf 123153758814292) (lf 112713432342723) (lf 112713432342723)) (node (lf 130307430383788) (lf 1130512370872401982) (lf 130307430383788) (lf 130307430383788)) (node (lf 3473785) (lf 891803990382395418) (lf 3473785) (lf 3473785)))) (node (node (node (lf 13490069641) (lf 94565113888779) (lf 1071961176327831594) (lf 13490069641)) (node (lf 837765199679471754) (lf 7084387488397454164012) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 990904631520952460) (lf 134706147426312) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1810621) (lf 7231844327605877866504) (lf 1810621) (lf 1810621))) (node (node (lf 139273) (lf 1008918473160097803) (lf 139273) (lf 139273)) (node (lf 12550824083) (lf 123152416636980) (lf 12550824083) (lf 12550824083)) (node (lf 14832853197) (lf 1130531059885998102) (lf 14832853197) (lf 14832853197)) (node (lf 3211553) (lf 7305631306099873546252) (lf 3211553) (lf 3211553))) (node (node (lf 972878685320429716) (lf 112160655638556) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 12819325087) (lf 1117002666804428872) (lf 12819325087) (lf 12819325087)) (node (lf 57731273482311) (lf 1103492970520854566) (lf 57731273482311) (lf 57731273482311)) (node (lf 3473749) (lf 720658405899059222) (lf 3473749) (lf 3473749))) (node (node (lf 15100813471) (lf 16643981364) (lf 15100813471) (lf 15100813471)) (node (lf 56630687883331) (lf 125351439925334) (lf 56630687883331) (lf 56630687883331)) (node (lf 811059) (lf 134704671539270) (lf 811059) (lf 811059)) (node (lf 3473791) (lf 127557845188634) (lf 3473791) (lf 3473791)))))))
set_option maxRecDepth 524288 in
private def p29160 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x450a34dc7271ad2363c10a80670d3602348cc91c10cc247146e082c5052e369c04482bb23d247c41c08393049e1c443ea91c30d9a03bc24480d0a3e3470434d82971b4e0aec044806703be389c8c991ef81a247b636691eb8d3e1c448d051e9a38a37048e881031a891a8e35186e3028d47163938d691b1e08548e0866b0cce0b5415482cb1a46021c8e291bb020235148e48ddca38b1984165869b011a09fc01291990912464c07781df1c4d46ee15b8067236346c406847278d36470414d829f1b4e370404482b50e4e06fc0ef81db03ae389c6808d452326019408080d10d9a1a7c388917b2342363a8d9d1bb0e191c9e34d8d23238a320403191c1053e370414d8da7056a1c9c34b86dd0e1a46846c7831b1a0246cc8bcc1c9028d1c9e34d91c1053e37048e28c8101fa018c8bc8d450536369c15a82810cc2186430686b50e4e01d48f482dd00760e0c66c838102d20b3c19351e980c6054c03a91e5807633628e2d1791a8a05cc6ee51b78b7e09228bcd179190237740bc8e24a2f346dc1678d8f0d36470414f8dc10536369c10d82b5238a45e28a1c2dd2286093a8e3c7e50e1946de0f1869b23820a7c33586650cc20e0419683ac8d371a6c06e91b68d3732e48e091e323a2351407a80850cd619a48f28da7236e077c0ed8e271a02348c0dc819b023a01948c991a3238e03440a386dd0dbe1a5c34d86fd0dd607bc0c8818f0a1a099c4ec51b7a382478c1628661236e0e028f3c7e70dd5479665c91c123c647446a280f523460b1404282810cc2197c149827f1ad200cc0218d230336026436086970dd247941c080eb03be076c2318e271a02386408e84e3032147968e091b723c719ac3338661055a0ac404782cb23bd46668e0866b0cce198406980d701b20e041709199055a478615891df844609fa8ccd1c10cc2035c06c838105c237041c180db01a60a0433586650cbe029c084810708be35141d68c811c32468c18580630116363c15b9198a3bb119432f914708ea38346fd83b1083a475c71391db893214928ecc7e50eb1475e2468069039a034436486cd0d2e1a7c3b7875d0962142c20151d58dd6474e3f386caa3a3075c33082c5239f0e5c1c051c1a38237728e6c6fd03dd471e08e8065238d46c68d886d0a31719ac33286612315472e330838101de0e0c24481ed01a2466c37e5197a32e066c0468cb8a3871864306806d00de0c9a8e0c661238647248e08dc107260e0406b82e2a39319840eb8395070147068da8da7056a35148d1830d0616348c6808d8f023a086c8e051c78d921b2c36686970d361a7c37e86eb0dc207bc0c8850b0291470e8da8da7059e363c10d82b3061a470c68051c580ce093c38686970d6a03f48d191c1000601d28e1cd23039204748e0c067028e093c389c6e30f861c4a8dfc14700ea46f636e91bb8fca1ad28dcc7e70dad46de1c98ddca36b1984125c08f049546ce08e8d22a363093c8d7c6a70e2946b63fd91ab8fda1ee28d4c2c5234f042c17351a58e2a034435386d084970b2c13d4245848a007412551a38382348a063c0cb018e468610d824ea33f14947135179a2f234028cec2dd01a21c9c8cdc7e50d91466632f810505ba1c9c34b86c901a2122c2469190a32f065c0cc819b19b232e48cac0550161464e32f84950926464670691471c31463e4f889e50a26278a8c6c06b23191f1e2f786af8d5e1f1a8c6c66b0cca1984040817902ea035c8c5c0d9021e0eb41c051898c661a1c8c3d0fd0c8d461603883b70829460e00f80330485460634386b38fee1acc3f4c7e90cc545fe08782e6a2fb1274292517b861637728bcc30d1bb908ae0758380845308a41158620a2ab0d6c28391548d631ac43f051778c661a228bac7d922e71fb439646ad8fb61ab43a38386a2e345c435687ef0c4a198a8b8c6370c4a1f6c325516f8c5212d4261516d8c7a0ff4269516b83be0e048b4c0ed0a45459e320862d0d1e0cbc32d51658e960e223d0c52b0c5212d43d0877d098544d6181872f8cc644d439751638c4a192a8b0c3fd21c51df63ee877c8f1b1e343fc86f2a2bf1de48aec7f90f191f3e30187910fba1f3a8adc7790f0b1fe43c251598cc20d2c1a682fd04f1455e3ee872e8413141c05282090371455610380a50371454e1ad8680a2a30b2413c514f8fb61f743d0514d8c5212d4260514b803600c41f74225844a088c8a05149869645040478223059609e228ec49d0a39447e1df911ea28f024424b83bf08c545162108ebaa2871c343f28726869f19841aa834ea28319841a7513f86b21a0289ec071082144ee3af85918f861b8a2c4c5890b22188289cc0e101ce00d289bc6630f5644d63ee87eea26701c424b8410a2631284077451d83b21472897c63f0cb944b60188142a257140c243512985d603a4108512780d6043c040512580d610fc0405123822244861ce82eaa23f024424b845aa23b199433485408a3f31c42718c788a37147c075851aa237198c1c387eb0fda1d1288cc5dd0c2e182488bc50706ba1a0288ac5070d01444e22584e72223198c3c6910f8ff21fa2886c2cd04f5442e22585d4a2131894324855f220f1f643d4c7ed0f51441614591038cc61c843e487f0a203140c34050ff8d0e43f63eb90fb8ff21fda87cc6250c6e192a87bc50b21eb12e427350f385b20a2a323c6250c8d) (ReplayFast.packedGroup 6 0x6fc07580dd00c6197c6f48d231a8a4a5c0ea81d91a02389c08e919301a21b2c36687e70faa1bac3ae819509c638648a384631c1a0ebc1dc84cf0806107c6fd473fa28e384a34fc0eb01d2179c393869f070a37a234fca0b01d603a42f38727250e4b246f48a0b250e4a5c69181bf00c63774188836f1a021cfc08e869ea59f38342488e18a59b1b240684a7f870a0ce453f52cb8622370a964d2a50572365a505c0eb01d2179c50552038cbe124c24a9202a5870ce45944a0b9416076c96192c79b1e0afc6f452c381fe282c0ea81db258606fc07480dd00c619846c78d231a8a37a47139193010e034436687d50e224b1c6d3827f0426093a963cd23010e06fc031919301a21b2c3f387190dd603ac06b80dd0cbe0ce410d82690502465c0c781930022138c70c914708be118c7068465077237ec20f91d6a413482470952c5899a132488752b7a34a0942505d2b714154b0e30c860d03be077419547cd8fda1f3430152c184360ce495fc28104d12c462898b10a56f4adc07580e9257b179c39352bb876e0fba95cc063007a01d295bc14524b14ad619c836ea56703ac958c0e90bcd4abe08e8087031e4ab632f86eb0fce1bfc8a781eea55703ec15b91bea55315f42f552a79b4e09f46b452a5857a0ad46d552a38bce389a950c0eb01d212447028e27253f167c2f5529d80c600fc2158076a3ff15f412f4a0b81d603a450551f787060baa8dfc06323ee1e6c38a824f001e00148df51f780c61af437291fe84ab47dc12a529b87064a6614082e2a3bf49fc8fd86eca3a7005406891d30d311c6e3cd871a9a9f19846a78d93011e477a94bd2971a4509f6111827ca52f0ce46d347558faa1d5294ac22305594a4e3a18762a5230e4c175528f811a198414b827aa51b0b1c2f346f18f361bc290fd21f01a14a2e02b829b0446090a944c6cb01a1475619c80d123aa063a36bc03b00c603ec0cc80770dae04e2943c08f24b509f6330808f052609f2942c339031d4a0e03180f32505330e01c803b1986321c9138ccaa507026403b92818d721b1293fc11d028d49f625c850b09d137062f38dc0a4f703a49365279811209a23edc6250fb549de16282a8a4eb0d9c1c3525b8cc2496a939c7fb0e6f1fb439b527180c603ec0e181ed028e49be8fd8700a4db035c175526b8cd2197c33292698a82146a933c11105d51b1e3a186c688230edc208526582ee3472931c2c305d5489e046810b053e489a930d1d11a19083e10785408e8f1cb43a3525b844e0b2413f514f8a4e146a67cc79b0d49293614f82e68c93192450dc6630fb21fb43f54a0b8bce3402358c6b10f0127b68a7852a8fb718cc324478f8ff6192e3f6878e872b19845268a0b072a286c539836703c60e2492d8744872b29343258d11072a343a325ccf9028a293430c860d06c20c94197839d14e2192c4fe472d8fba1f6a325c66114160bc453986330c4a19ac3338d0d0c961f643f6872d0e6e0c041a182330506098415489ec8da31b440684cf9949a343c0ae8d0f149a05dc67c4a4d8cc2282c539866b0cca29341b083671436497e19683a6a2ef1e2c3d28800949b1984505865f14b229cc526863b0a261a243fd87ed0e6e45da3bdc7ed0ef5496e3f6873724b5497631582f10605496e33091771415496630c860d0655495e1c98d0ea4ab4844929c57d0bc1494631d85110d11490e1788300a47f48fc66d51e9821247a28bbc33f05e227f23fbc7f90fee45da36bc6d70fce1ada8c7d18f0e4d462e06b810d2315147e28f8c48a31f0b4c921918f249f12842f3518f8cbe463c6ea524d899e04748fc524b856a0adc6b5520580ca36846cc920503a245ea924c3b50029491e083921ca48b0b4c2f35243a4861c9a8cac221048532fe06b80dd232932f665f8cbd190e06646464cbd833e066c65e4cbf997e34140ce8c90a45f1984917524385a6198491782d3248303ac2f3522f865a0e0266ed22f19b6070466e523f828e047408b8cbca47b197c6cd91471b3146ee04782cb0cc209fc10991baa4771f5438852398e021ae63ea86b8a45b197c638914718d9481e033922c8d3f1a7c903523780ca051a91acd81228e35f28fcc06501a247e40a647358ff21cd2919c10101fa3132918c17318b148be0e181c91a0948b601d80748d871f9c361510f8c06198c88787caa4571acc34452298c4a1acc8bb522780ae02c28fbd1f70e21489610583aca447019c9085221893a483290fc6c90fca1b0290ec08d009a02c28f9c155036d1aae3358669009a013c0dd46a78ec6034435586d28d2f1c3438a86970d4e1ad43b091f2a4371b3406851f3a3e601e290cc7d50eb9485e14d827aa42b019c0348d7ca4270c346ea521184360942907c3b5099e1022906c65f0a49482e0338661049e46841098d93059609fa904d1471c09481e3708146a40b047468552039a2e451c68d5201823a1a8a8ffc0750006051a8fed1f901a11a8e35180d0a3f71f5437051f98dc247de3ea86cc8d471a8c367472b8d4e1caa8fac1c9039a33ea8f9c007080947c604380891a1547a604681a723291b763f286dca38b040c69651c180ca00f407d91a380ea466e068919b0d6945ee267814c8ddf1f0c3774727a2f61a6e3938d691b1e085403391c1050219ac33386610d3602f406581bf234635148e88dc105520b2c1c091998706)) (q (ReplayFast.packedGroup 6 0x2c96202897b8afa178a0c5c0630cc2496c13f8d8904460afc65f8d62816f02dc16982b301da037c271865f0316352c6f0845f08c611941d78d5c831702dc16882b301da037c27181cd010e197c0c5897b228e117c2318465075e494c5924a0b94160342592c1cd010e018c07f848f1aba35f458fc21b256d25ee0318d8101fe123c10d818da4a64ada0c5c0b7059a039427181cd19c102de2f3818b016e063427181cd010e19a433286610912127c24d8dfd1bc24a1465d8b2701fe0474267850d23f22c9415a853d23a236d20c6c4e3039a179c043866b0cd219840708489093637846cd80ff24b636048dd8db5251e47446558d3d0372066c4bd40b7a57e063415e8ddd09c607340c5808700c632ec08e80ff091e034436486cb0d9a1f943f387d50ede1bac38c875d031e179c24780ff01c2039c06d849f1bfa108c58f80b704d1063627181cd010e197c0c68cfb0122126c013846294ff0a1453f4ddd80da062c67d82bd257e179c04384e301fe0734031848f01a21b343ea875d0d961f9c38c86eb0d921f943b786b500da038406d849f1bfa108c58f8269016e063c680c00300ed2c7e03182130026086c20291ff1b0102de0cb86690cce0a0458f80b1016e016423e4b1f891e19a43338661090632ac04b8b1f0a1a12c267dc4e3039a021c0c692af19c3340491e418d8cc2366c247808f24b609fc67982132559062e0c58187031a47bc6708cfb05a649246f34cfb99f60b8c33092491bce0e041c192711a8247246ea4d59804e03ba670cce1010e197c6ee80910936117c2318465075e4b4415982d31ab2352a968d2bf1bbb338427191ef031a061c1718661197637841698381070649c469e91c91b953386271865f0cc20ce467080250042009c07280e704fe37728f7c18d03164b4492492131bcd25fe043848b12fe368415d91ee92ff122c22480870cd619a433391bb1b764a3c8e88cb3090606e4234897ea493021c33083391b42023c92d82cd255e09fc6c48e130426088c15f8d63007a018c07f848b256e03442be86cb0bd61f9c24f869924923812968c06d19c24b6c6a582d325a14b6e271806d19c2197c94280910936117c2318465075e4b441598d5ca5a3138c94292bf8936179a942cde1061a372a670c4e30316021c3308339250a3384047925b059a09fc10992ad255f198404782cd04fe00cc32f849b08c54ab60318dfd1b02127c07f848f057e17ac950c57d256d4a1619c818b1a031254271808705c619a432f86671a0233ce03186611b36023c92d82cd01fe33ca8ebc2cd0bcd3406048849b08be118c2328033075e0ee42438d011abb021c6acc0ff0846475a680c66105660ae4077827f0216364a679c27f0846360411182bf1aba32fe068803d14171b3435c807885c703fc171473f9c4e133c680469f899e2c8a171ca0b01d603a4171869f1a2e4a7c691469f85c6282c94391f1037e03ac07480630d3e35640ea81d703b232fc39f80d10d961f9c3758cf3253e369c8efcd0123be37a2679ccf31b32377c8efc11d067206526acd2b31ab207740ef869f14164a1c8f881bf00c64a146808de9023a0ce48ef8194a50b4acc50591c1a50e369a6acca0b1ab24acc07480eb05c61c9c65f4d59a566282c171873f0d3e4a1c8f881bf00c6034439386cb0fce1c6437591f1037e35640c98da7067237a26acc1bf01ae369c6a28de9232e0ce41408195001e09a234fc2e30d3e076495f4cbb99f6138c67a469f85c6282c0df80eb01d24b6c0ef81dd0d3e356465d929f1bd20ce468092af1a8932ee0ee81df05c6282c94391f1037e34ec9568cba9ab34a1c6cc929f1b4d32fe65f82bd1bbe4a7c6f44cbfa50e365c6cc929f25a132ee6798d991bbe0474942469f8d3e4acc171848b23211a7e96d81dd03be282c9438d590d3e32269688de88d3f4b6c0ef81dd1ab2282c94391f1037e018c06886cb0d9a1f9c3ea87190dc235140c3819703ba1a7c505928723e206fc0318199033649fc65d8c89244e32fa6acc19705c61a7c505928723e206fc07580e9253e34ec6798d991bbe066c15e8ca9244e47046ac473f81d603a432f85e723263814950873ea5b70b8c95fd2b31c4e138c8c8c65f2321352e32f8ddf1bce451c2718de099c348f42718da085c74acc39382e3256637a21b7d1f1252e065408e8d0085c703a434f836106de0b8c0ea86190c1a448c192436fa566348a171ca0b250e4acc6d382e314164a1c8f8848d037e018c95992d101a21b2c3f387190dd61a7c06b80e90672063c007826905020b9a171c36f14164a1c8f8848d037e018c95992d101a21b2c3f387190dd6338419c8195001e09a414082e299c3065c505928723e212340df806325664b4406886c90fca1ad434f8d290846066c64d92271a9600f403b436f94164a1c8f892b325a212340df806301a2061c34f86cf0f861d041b74cbf99ca32246708cbf042e4afa96cc06302910dbe505928725a206fc06b80e923ee0dba96bc0d701d20b9a171ca0b250e47c424681bf00c64acc96880d10d9e1f0c3a0869f01ae03a4171838306dd4a6e134929b06dd4b5600e825e964f197c3308b2d164e138c969c4cf19e94b4615e8da69bbb118c6cd4dc18d721dca34fc69f01d603a46e0444d857a0ce40088013032a1134137469f81d603a42f38a0b250e1c9c964869f23e2) (ReplayFast.packedGroup 6 0xb144bd412182460484887415786de055c171865f24261492652c7e70ecd0dbe1b78489091a122c946919086df055c171865f06de1492592c08f058203ba22fc09108bd0dbe0ab84a1258e0dbc211917c86df128404381cb00c6034436587e70dd61b243f286b5016e2c9404381cb00c637cc068415782ae0dbc65c8ca5251a357265cc65f091e122c9044ca586de4a3496380870396018c0688df30396021c05b86cb0fce1bac39f91df02be3892592c339163334040ca446380c6034436487e50d6a01e400292b686df055c1b78ddf093e35721b7c48902ae02dc043806303960dbc96380d10d961f9c38c86eb0396021c8c88df3089a1b2c3f387670dd6072c24480db01c202dc04391911be6113c19c846508ce11a40c98dfb1972065c02c80b286df072c24480ed01c2021c330849b093e37f46be82bf01a21b2436587e50fce1b0437587190ece0dbc2278007089a36640c6827b19520a0404e436f857e036c070808708ca119c2348ded1952063402c8d99258202d20abc157251a35740ab928d258e123405b808705c6018c32f86190c1a072c06886cb0fce1bac652811116320244231802701de0b04592836e96331b343ea875d091a02dc661818b0d961f9c3b38423010e197c3308e191b1e37cc2278581067238942338e2b163210ec6fd4cc3876a3862652d28d0e7f1994334853d016e197c3308e271a8a37cc29492c282af055c6f38d77039a3574076848d016e021c031849b1bc20ed439f8c9792f6062239fc75b0eba1f9c3ea87670d9a113c068846905761b1e652818d1b2d055e211848d05aa021c03181cb0d8e4b1c06886c90fca1ad464b873f02ae054c8f2807682af018c33586690c321834191815700ee06dc01e8cc2992f1b343ea875d0d921f9435a8423091a1d8e03192488d8f072c246808700c64a3c363928501a20afc6c484cf19c6057c6c246c78936072c07680e10846123404380630cc24a7c06882bd057e33cc6b583b5031a09ec2018c9705021d8c23486c719f54a7e03186cb0d9a1f9c3ea86eb0eba496c201528f8936072c24680b7010e018c334865f0cca199c29e928501a20af415f8cf31b1235ac693818d0a52120c64b8469175d4a1624d80ed091a1b2c36687e70faa1bac3ae925b12f6062a93fc6190c1a0594191525b839602dc0438011076a065419c8cf284db49146ae40b7816e197c171826d0a49492603b8007080533760e08cdd063634ca91ec65f242f0244231426d84da02dc909c4a11ab909b607f826ca3b701bc16180ee84db197c05b82e323b609b28ffc429096147be048865f08c60ee4013845f0cce0b0c077810b225509b605b82e30cbe09b42448524a3bb0b4494f426d84da02dc171865f22fa14928e0c2c30bcd464e03192a0a2fb12742508e0c84df036c07682e684db02dc137826d229f38643dcc4a10b0b0b442f3426d816e0b8c32f919304d909be8be82bd010e072c03180d10d9a1f5438886cb0fce1c6419c80b70a1219848e08d81043609bc90885490ba216143dc87ed0ff61a14507426d80de45f415e80870396018c06886cd0faa1d7436587e70e321b243f2876f067202dc171865f0cc206248a7857d08ca112c23492d5117a09b4292828101b6128405a8cb8a393128494651c1a2fa0af404381cb00c6034436587e70e321b243f2876f067202dc171865f229e112c1378525043612846c7514f8cbe108c8a784b0a2fb02dc8be865f05c6476a8c9c0ed0a4945f605b8ce105c645f491092cea2fb369c047925b06c24b1c0e5808705c6018c32f80d10d921f9435a8d6922fa38326b4c423011e0b8c031865f0cc201e401c803d0a4a32e46b480ed242d37ce36687d50e22369c047925b1b1e0d849638063254e08541274de9891a122c6fe4ddd85720afc6b74d6380c619846be8d99011e0b3413f821304a1338632f82e306e31284292418d85824a3a05bc0b71c4e02dc6ae80b7031a33840e68087067203fc15e919300c6034436486cd0d9e1f943ea87c30ede1d743a0865f228e38348c98d6306e135666ac84629ac7018c21180910cbe144c286840309620ebc232846099c302dc6708d5d8e4e37a2670cce101da0acc07f80b70cbe06348a3809108c60ee48c981cd010e018c06886c90fca1ad46a5c0631c1a37ec01f841f00f1338605b80ff238202dc1b092c7031a464c0e6808700c6034436487e50d82338267dc03901393386048808705c6197c3308da704f609fc1408033044611846b4846523ba00f404e8cb899570cac592c15d0645095612a80d092ff036c175418d89c602dc70c418580c6468205bc65f016e061404891470936118c70283b91be600fc20f808700c603fc24685e705660b4c6f381cb1415061605b8e13010e018c07f848b030a03b415982d105a60b346c48de71b42086c0e5818c830b06142f341898916018c1da81888317018c0c4c4230809061605b8e1301c2127c70283b50846062c6f381851b42062490991f48dc746844bd86968313108c05b8e13076a122c0318b251c26122c07f808700c61d743af87d50f861b3437180d10576362418d927f1975061633080ff010e018c92d827f1b12084c1118d63007a01e435a87e50d2a00540c4818512fd062e05b849f1c0a108c1da80e1091603fc04380630396062c6d082bd164f034436687d50eba))) (q (q (ReplayFast.packedGroup 6 0x3c07680e10cc2048413f82131b1e048e043806323610486043806301a21b2c3f387670e321bac36487e50d6a02de007814d016e46446d39297089a1484254844e801f053400781210b0a0c2c6c2412182460484922808700c6128424f8d7d1c0a0adc0e691bb01a247b46cc41219b62127c922400f829a048c05b808700c6197c330873f001e4a1c2c292c90942126c24f8d01187a37f47028ddf02423662007c14d05c6197c58c88b3029a1cfc58c8087001e35dc8eb82b7030a365a007c08700c6053439f82b901a21b2c3f387670dd61b243f286b5163202dc32f85e10eb20ce429081950022003c2549193089e48d23acc14d163217842be85e7059a021c03180d10d9a1f543888d630eb216342168da49633021c03180ed0942127c6808d7d1bbe0afc06886cd0faa1c444bd8d7d00c648446b1473f8246021c6d58db10396127c8eb91dd1b2635bc6ee81858436055e8c985e0829b055c393814d05c6197c4598157030a4a1c39f418582ae021c03192c7030a1b8c0684185a58e108c36486cd0fca1f5435a871100c6363c03c8005049d055e0a69245029a1614171865f1166108c091808700c6055c95280d10d921b2c36687e50fce1f5435a86eb0e22148419c91a11aed055e091818502ae377415b8d7682af0534211808700c603443ac92af059a4aa40ab4759810e35ac9298462830b048c6d58d93255e0b34679414d829a1b8c0c29287029a1c9c39fcc890e7d148605b808700c62c620a6c18509420534680831b23e9053624d84a1030a4a1c0768423024602dc031865f0cc21484185831b192e053415a8cbf17ea099c591414d8846021c03180d10d9a1f543ae86e1029a37543ac92d2997f36ec2678ce8992f0fe46d08d9b19ca0ed490284cf0dce4a4c2014521893603b4091808700c6337424d8185250e03b4091808700c6365c6c982b9198506160c285210dc7072c6ae4521830a1b8c29082610e7f108c043806301a21b2c3f386eb0d921f9435a80b700f2000c6ae929703291b8e34d92c68a43199c335812301da038433081851b4e09ec13f8223056200cc1fc808700c6034436487e50d6a14846b484a28a430fe432f846108ea352a0c2c0ed0846048c17180630cc212840c280cb039a34046c48dbb07020e0c29086e31b41148607680e10cc209fc13d82130502450a0c2c4a10246021c031873f030a36246dd82b701a247b465f418582461484130818524960aec6b741858a4203b424d808700c6034436687d50e221d640c28d808eb3021c03180d10d9a1f543ae8c968a431984076873f093603842118123010e018c290827f0426088c65f8ccb056e36046a4803d00f21ad43f28759192d332e0768123010e018c6da8d4f076a00f403c86b50fca1d6434a8403002a133c08c8ce91b7205646654cbf81da0384330842305c60e041c1852104f60a0403180d10d9a1f54388919d01c2482c6b745219b2635ac15b85208e7f126c07680e10846048c04380630cc2338c39f827f044633cc6bb8dab1aa60adc65f4cf38246021c0318ddd1985338e24d80ed0246021c0318cdda54a330e67180d08e7f03b409180871b26365c6b582b90a4325ec231412385c6048c39f84890cbe12342458cb9232214848ee91ef1bf92cae0688ca50d95048619c81208e7f048c171865f16561cfc0e58cdd23a222ce2928d008e7f1cfc09182c306c22cac661473f96561cfc67982e30cbe467a39fc123250e021c0318dc9191203446ae8b2b02460b0c943806f016e0b8c32f86610e7e0444077929711651cfe284873e9b932cac679d1c102452cae0918b2b061633cc3938d85893e372267ad26f03e533ce5958cf30e4d05362018011076a053467a4cf39656048c18584a11baa2cac091831b0942474433286690a7a0d8466e9287016e021c031865f19e636140688b2d04ce306c6068ded8a222fd2596c65f0cc22cb459485111645361624d8b2b02460c6c1b091d119ba018c36687d50dc2361467a811d22f5361636687d50eba048c1618c9699e71994334853d0cbe34a46728529099e2fca595c1231656072c0e492cb19dd2cae5958d5d02464a1c5958c89010e018c06886cf0f861d0436587e70e321bac06d82c3016e37cc19c8195001e4a6a595c123250e02dc04380630cbe1984250849b093e34046798ddf187a36647028dfd06720af4090cb2b165a03442e786830d961f9c3758121032934060e581cd1bcd33ce043806319e603446808d85057a370a6c2c123250e34046ca436d8cd219940f185290a7a0db2679c49b19e5340624d84a101b6048c1619287010e018c6808cf301a2448469982bd1a5134060919287016e021c03186690cca078c29e8cf301a20db42948de7057a36821b6c65f0cc22ca46088c0d04ce0db46cb4cf382460b0c671c97b02af1b343ea875d0d961f9c37581890316496c6f0412385c6048c244848d241a32e2091c12302ae0b1495e4cc38bce3572091c1230e4e055a091c15723a21284651849f0cc20b1417183810726048c6e44ca3839a07046a0412382ae198416282e307020e4c0918d7486df0aec8d0412382ae126c33082c505c60e041c9808702460aec4bd8dcb076a062433082c505c60e041c980b7010e1d6c3f38767089e11a46ca818d1945048e03180d10d9a1f543ae87110246062c00982568247) (ReplayFast.packedGroup 6 0x21c0638d811b6a34f40338385020202dc8ce40c780f2064c16692410cce19ac04782cd0cc209ec13f82230562084c01282811bba072c043800f016e031c25080ef020e320462e40c78cca19ac1d48ddd0396021c334865f162a320408380ef093e14f490a80c71a4e2c6c6c440c7810e072c6ee8c510d9a1f5438880c69903003c62a8c4d2466019c1c2919c962b19a432f86650cc234b46dd84e30a7a14a45aa8b2906ce30420c9d2b300f2003c0c98c71162a05cc6e54c43820a123c0684b159b360ce46da866b0cbe19941d48d3d070a0dc4588c65f0cc22c4c58a8b111c252fd6007923095031b3c0684a7f82c20caa363c66b0cd2199c33082ad03721b1c19c8bf51502138c6a08a7f19652a0632f866116262a041c2828519212fd632f86611a5a327c6dd819b09c6264a363c65f1b26326c6948da103360e14271899e8243003c32f866118b23174626851f067204820c9c07917ea064c36381731ae91b1e0c98d6b067201e46b7866b0cbe199433083a91a4e0e1458984e306e236220c9c07917ea064c134c6190c1a05cc191419380f22fd46ee866b0cbe19941d486c706e2041c03381cb010e2cdc19c821b18a21b2c3f386eb0e3209a4140921d1886065c0c9818f023a32ea628c48b01a204148e24c43820e19ac3348c3da3e6487259bc6650cd214f432f8d931a52368458dc38509c614a45aa46c78cca19ac03c83a90cd2197c333848303720dc43358667055a19a432f86650cc214f459b83390d8e138c4c98b1b16522c4c540809703d2324259bc6650cd214f46c98c9b1a52368423483850a522cda5facddd0396021c0078c5518b23174033810509160ce410d80d10d961f9c375871904d20a04142828318823144046805717ea47a40848c43016204640cb818e97eb0ce432f8371082101e630c860d0656054403c48b389c622ca371c4d90a811b1e3308cb31a82066c234899088231994334853d001e197c330851f18f231342948b2884fb0584687407980f2055e30c860d02ae1d9a03cc00f0c32183403c8c4902af1b8c195407980f209f424f84a10cce19a40c6848304c2003c32f815718ca37843638de71bbe1b8c23484e319de133c5d3427d8582179a0abc08702ae01e404782c10cc209ec140818d04fa48546f4841116331b8c92c4411801e104463846e38c3218340b083228823003c62a8c5118820afc021846901f209b690f809c80f301e40ab86e31a45055e0ab8d11239210420abd1c91a0101e630c860d065609b403c8d2302ae2c62596cde71a6619a432f86650a7a14a460648b38cd219944594b198ece056c6ae8e190cbe149433486651c4e138c459c53d1165055e03c876702b601e48f8826d0ece2c6491081571aba0ce490a848901b6363c6a2821b0206034436587e70dd61c641348281232e063c08c815519b12c6670c86650cd214f471384e31aba22ce32f866106722ca42948d448ecf003c640407980f2044416386190c1a4484191407982ae1d9c682810300f24a323b3d28d04da055c25080790e8222cc3b381031a8122ce0818d3c8ecf0ce433286690a7a138c5964741820634ca353c00f02063132136c00f18b2058c6ce415782ae0af415d8d7682af1d9c6cb4079893e485424491f101a21b3436787d50f861c443a0807902ae09b2171c4e31ba909b606d8257858e0baa0abc383093e485412b92b502ae342212bc49f242a35dc0abc2c70436031e4bd825680f349fc6ce400f82ae2c6400781570e4e055c16992be801f22cc03c80bd0196055c00782e300c619846848d0d018e023c8da82cb04fe0a041c082132331031e0078d1b00f2055c3538d0b05a6031c38a85e70bc61e6c24f857d0ec2062468b407982ae09b403c870d0e4d01e613688b302ae003c6848d0d056e01e43934b2384060eb2136c15704da2c66185800f1a1d09b613680fd01f6055c00792611a0909b6136866102ae0b8c1598381001e342415b92571a1909b6459815706c2003c6868d09163212241364b19801e346c045815700c603448dd86cd23d6342a459c157001e0b8c33082c524ae0e020abc00f02ae3442290c489092247746ef415782ae1484353870d89361612290c52102ae377435380798cbe451c007806309364abc91e83b91a26343468b8d091a1600fc20f80fd00f21ad43f2870d24a9055e0ab86a6830b0e140f64157830a161429081851bba003c171865f1a363424292800f23ae342c10d808b1a1a03f42088d1f2406055a0c2c52103091d6695292c91b25061600784a1082203fc24f848901da343468d8d1705720612290c5210d4f003c6914521801e344416385e70a42127c3534521893614843ac9287001e1284208848901fe0b1c68582bd03091d6624d87590a411d9e15f8d6a8eb3003c2508411091203fc1638d09057e061239fd1d90d691a9e0078d168a43003c68d441183a6347a0c2c97b029b018c04586a70311003e07f800e8247479c3ad4121870a2c4a05bc48923ad003e007848d091632e46709190801f003c393800f016e0484171865f1166003c963808700c6034436487e50d6a053470680710242363c0918079083610a42088dfa824700140914121801e048405bd287191235740e5808700c6034436587e70ece1c6437586c90fca1ad494380b68243003c0a68e0d093a340400792c71aba)) (q (ReplayFast.packedGroup 6 0x1f2c30140158d520052352c6a500291a8635080148d3b1a7400a46998d32005234ac69500290dbe033836e9327047403291788817070420549918c56490a4bdc08f22a11476298851c916b18b4897445b8122116a05cc08d017102d604680b48aeb18bc2ba445d81221172230c09108c1097e037825e84ff023c13f4277811e09da13cc08f04f10d2e330834a89eb197c27a44f78cbe13da27cc65f09f113ce32f84f2882701c420940b3811a02ca058c08d016115ce31785728af718bc2bd45778c5e15da2bcc62f0af1020603580808cb318b432c465d8c5a197232dc62d0cb50d463308350869b19841a643498cc20d2227dc65f09f510560388414882f01c420b40d188920342459c48d197120ae007922c8ed30efc899475d80a2449a3acc00f18f11d060078c748e43003c6384719801e31b238ac00f18d11bc60078c5c8dd7003c62c46e9801e3152370c00f18991b4e0078c468d9f003c62046cd801e3122364c00f18c91a6e0078c7c88331764340440b810e04640cc818e87bf1f2439041b581fa481a0d9c1b50cfe06ca1e4c5dd05510eae2ee847c8747310c29486c90fca1bf416c81f2872b01c420c42e383b2148a133c6f10e2906361d586730745034603c91d10cd619a430c860d0d9a0c9c36780d1031a06e40aa8cbd02c649ac13382e31a1d099e32f898081a31b3c03c860d0c321b3419383c901a2099c8e883950cd619a40dc865f02aa32f417189c68793043c03c860d0c320c9c8e191d10cd619a461e807903b60b14087808d01de01348e8866b0cd2186430a8617053e05540408231036e053c01a80b308160f7c1e440d180f20344133d1c90e4d0346335866900f247440dc86cf0c1a186436683270cca199c0688d051a3e3234241853d0a5211a434d89b681a301e48e886cf058a183430c86cd064e034433586690372197c13384e310561a6e0aa8cbc84cf038495140d180f2474465186cf021e183430c86cd064e076c8e182c5011603bc24482671a4e35046948c9100ce0aec271869b093e0db469d80d108d20ed4369844f0e861da2133c07923a2328c367860d0c321b3419381db23861b8403c860d0c321b3419381db058a470c367810f01de19ac33491d10372022c32f86611b2a1a6c24f836d242a055465e899304ce472a370c2c5021e4744651808b09c636246d08cb300ce0aec0cd80f523951b3e05b86cd80f21984162839324da0e02363c6c10d3f1f943744521810a03dc14480430131113600a8cf90e29051e08b814686770abc13ec10b05d509ee19682ea816f003c630407980f202dc68d8d231636345c248833b04f64a1c8f88d111a0a071458d8d1700d2342c15e8d0d0202034436687d50dc2003c62486190c1a113413e8324889b2c6c68b8069001e31240b68161247d0cee05b8d1b00f24a1c6918b1b1a2e0ed424882d11a22342c15e800f189247c40908d210842113419d8d04889b01a40e28103164d02de2268dc3089a25ec05b444d816e1864306844d0a420ce403c800f0ece31840078b1b18da0b4432f86610622493c623851f0d3e31e2290c0b700f24a1c5fa8d94889b056c0b98324867705cc30c860d02b60c92090c2c30b1e178a05bc1211bc201e494391f1016e35742908d33038236ac08092870eb22c6c6ef806901a21b3c3e187991b2e30ec33286690cbe19842c284a10a7a379c2718529165a2ca428a85cf06764b12090c6650cd602dc1d48079250e04846da8d3d1b360e1419c914f16211046110824882af0884123412180f202dc332866b0752048494384111b4e0ce422681570d8e197c365c0d701b61492363d2870cca19ac1d4815700de19a432f808124d2197c26c851a82af2cdc45983391b7635041c28156889b19a432f86670cc2013c02686ab00a632f42428993132a112c4c8441180f22c6c16880b70cca19ac1d4812103964a1c3ac91f10b0a036c25086c7166e22d458a804d18a21b2c36687e70faa1bac38c875d089a178c9438b1b116a01bc2be858f0822106c0404411891610142f68e0882434a1c09087b90ecd02de05b80790ece043c1618410816f02dc03c82c3249d0db608180f9192102de03c928723e2340405b8de11bce138c6ae8de70926003c6328d33250e2c6c3a08ddf06da14a403480d10d9e1f0c3cc8515099e33bc0b18de4816f01e41619287016e043c208c41105d522d633286690a7a19840348d991c0a34ec19c852911692c6e24f91dc882319ac332925e816f003c62c8339082101e603c80b704f749946874079816e01e413d8d2284d3023c886407980f202dc6888d091bba343468281011a36022c0e280671a3e480c06886c90fca1bf41c28d1f1a0a040429481f2816f02dc1348dc312f7003c0b98c6484d302dc03c8de11aba35dc13d82688e230b342f544e580d60144040427b89424ac490642699a6607040438dab0202019c15b8de70926034436787c30f32138c3328c3b0cd2197c29e85291822145412ac63b2301064e272910e82af197c3308b1309c6389a05bc0b702ad031e047866b0cce19848f0827a816f02dc0c982cd248102de333866b00f2064c04782cd0cc209ec13f82230562031c08480251bba072c04380b701de127c90a871104d20b340078c55020a25ec12a4711801e09a462e40c783261984166808f04f60a0403c8ddd0396) (ReplayFast.packedGroup 6 0x477616191c0a3ab016405a4a2f948228bc1e98a22a3a317dc2fe84d2a39b098c3f487350679472e116822f0c414716339866d0cca0bf4310822f2281470e04482b50da14706110825e99c30edc67051bb8116124c3b250e9857e074c90d5037a1d214a481b51b18c721a1a8d0c111233f075c077519d822246660ec80eea32f127c20b519385820b9a3fbc7f70fad441e8838646a32315142b0517da26645028bdc2d9223545e62f786af0fbd341668284028f1f1e3c27451518072453e234809aa293138c227418f839204740c751438f461fba899c08f059603ba898c117023a3b2a897c6990d6d44b62b78248a253017c01a5125842e0a1c93c51218c86188205cc5790bb2176c05c426b856a085c141826aa21f03b406d825f003a02026f2c4971bc944360e191fd029541fe2e98e2b86c209841a44e278f2a20043c987b50ba238962fb868485db042c05a42e585da03641724e1984c641fa709c3730699383628380af037927ee4ff85b513f5352e1b08d4a9c13150c2af4df3896a37ca702c5111bfb49446fdc52b0f4620026f9d25109861df43fe4de98d1e1a024b3c7b50ba9244e045808912ce17543da89131bcf18a43e94de5877e104a6f0c6fb03450fde31587d287db0fb400f83f69bbf1f046eec72521e5375602c847507720fba6e5c7810fdd3726286852a89df144c2774dc3896a36ee3bd84c09b730d9c1a04db5810a02246bb4db189fe02bc0dd4dab8fd21ddc2ea4da78fa61ed42eb4da58c3615d42b9805f07760fba6d0c20b074d36761b0834a9b37140427a4d998aa600d26cbc50d09d536563be84c29b2718cc8b14d8f85960e026c4c72d098617e48b14d858aa6154401a4d8189820f2c2434d7d86aa1a023a3c63722c61d1c1c44d7785b20a326b7c135034535ae3da87d29ad31bec33143438fd20bc439a83429ac70bc41a145e5894217926aeca1b22c5354e043808503d206826a7d27d1a9335243c84d4b83c60e9a6a4c72d22c535162a285d69a8312dc2764d3d80ce1d8490c91af2436002c1284d3b8036090a699c50722aa0d6c077808d037134b627f84f89a530edc217913c8f97161c3d687ca993707b464d80989a4f01640594d2180b6092268fc6c30eb5345e1da84251a11344e03284cf0fba44ec0a44d118082019407a8d11028e1b743604d11833e0262687c62f049110ae01f80fd085601da686c5050379107e01f841f1a131014682c73f00ed340602680b299f7036c06c85e68a7f136429cc53f0ce214e267cc2c505cd33ce0878053224933be0e7923699d303e4022846d0139166e02884410101113622682508b2b00f403b43c38b2a166c31043c187860f043104ce581120af48ea4ce3a36609421cdc7f507dd0e461d0839b0d010ba61c882e89877085461d92b899c310c420941db80da076c077439987321a0266ec039085211b403b8cd9a502026a665c38119870d5c65e4cbf8672072c0c74cbd85ee4502646c1df191932e61d884029947017c1f74c9f83de026c64dc6c30dfd325e3fa83f299231284628431d863a0c5c3104c8d85a644c2644c49d082d320636c86c498fb127489e4c7985e20cf263ac1ef18e31c048fd814698db11b404d4b2d8ade2cb2389c71304a131a62c886a098cb1e5427342a5a3f6264a151c2a505461a02630c7350fd131761db913c98b3133c0a44c558eca4732628c2d30bd1313611282429893065c0a14c47804a090a621c57d0729310624f8c3d876e104a61dc6b5238e093a5fac3b108092cde3a686628557127c07742a7855619f41534b2d876e10c41f9476f8ede12c2594c56f07e52c9e1c19270962b1b744c94b11823a07044e3c6c523f648da4cac3b707e51fe6331874d07111fd61de83bb0c411fce03a87f1a37a264a194c6b30d090c86190861306510e8e08283a28fdb007c896426d810a09b23f5c067256d1f9e02e912c829b12440a6469780d21a5a3f2c0ff23fd1f76249920e8daf046436b47d5810a4a0a3e4c66122911f0e0889128828f070c0a347bd83864b623dbc1c32555062e246818a8a3f021467d400f801e147a03ac06300e901ee031807a80ef018c03b407d80c601f22b0c6270ac1063e043818e849f019c127409d810a0272135c08904d506460438190832b021c0ca440580d2101204cc085013111460458450880701a4201440980d21022203c069080d094e033825284a3019c128414980ca05220a5c0650295113e045844e8137021404d409f810a027a182c62b06090c0e3158302860f18ac18344c78c52131a262c6290989130e31484c2860318ac18044538116114a326c6250c99130631484c08ac7189c2b1455d8c4e15722afc6270abd1e263ee87888f571f743d547a58fda1faa38fc7ed0e3d1a763ea869c8db31f5436c47658fca4b3234ac7e50d291d3e3f287648e9b1d3c3a6473d8e9e1cf2399c74f0e651c963a787248df71d3c37d47a38f4a1e8a3cac7a50f291e2e3d2878a8f031e943c0476d8f4a1db237cc7a50df11ed63e487bc8f5b1f243da476b8f921daa3cdc7c90f591aa63fc86a88eef1fe43db47438e861dda3abc7430ead1c2e3cd870a8f331f0c3cc47038f861c0a34cc7e70d311d4e3f387528e131f9c38446638fea198a3f7c7f30cc51fae3f586628fa71fc433147d18fde198a301c7d30c051f2e3e886028d53)))) (q (q (q (ReplayFast.packedGroup 6 0x46244074807856e070c0308385049e201c8d247f78fee1f6a752c027002e140c1f74e9d80d63ab2174c027002e18bc1f94295a5c61aa4035829502e23aba14ac6a920e64b8c97384210836039406a806f00da01ac298852d0a5e10740b880b71d22397c62f8ea71cfa4ba43408e6d023a4bbc15d82bf056e3a747528e9f052a0ba2977c41d00d63a9c20d8027002e0fbc232880900de3a447588b291d160854081806d1cbe070c24691f907fa1faa976c0e501aa0b9a068c0d10e414bae17b834aa5cf4b8c354807100d605c475452e3a0e61aa4256807125c614c4973817121ca312600b841b01f601c40368023084610b47d390bd03862ca482892b90d761c0c62481eea5d3009c00b83f30bb20fba973c07102e2108c80d52e58846409a971c071084605c485d52e18836137a96fcebb25bb10a486a52d988361732839c4ad10b93dc6038806f20e53cfe21690e08d5312b442e86a900e201ac726842d1ee63dbc07f8e4b1ee201b479c806f1ea612b420d80d5004e005c2988f4503862ca41f98f4d0ab200f410a92b90d6e1aec3848703047a07bc140819701623b740cd8f3e9c93392c20d8e45804e005c1f746a988464b6210fc06b00de390c07280d5057e0adc72492911c89087610f821d0d514b660358e5501ce03942f352d58a9e15d2969c5cd0b96153c2bc52d181ca03542e685db05cd4b3e15f91be9a4315bc69052b1a2e60c1a594c027002e2ca27ecc56f2561091e2b7829f048d23260cf88c89def3bdc7ec819d1dfd3bde0cf81991ded4b2636e9236a49718cc342510d857e4432718c5dd015e121a640c73109bd25463ec88f1a2e60c02476c8ed1c66067473448ed833e06647184563846e158a464c09b190204ea404c06b010a022c4048e3908ea3aaa3d0c80b23f11cc696a92cf0cae1cc442e841b00e201ac013801711923aa43d090e49193106c0358027002e108c20e8ea70f434b641f9474ba1ca3aa2398d2d509ba01b496a92cf0cae193c037832705de0c841b087a1119223b444488e511d22544398874b00da01ac18188f10711431e038806b1d5210847584d09802600146844e6780e201b40358e670842398a75ec07100d63a1c2108e8092a301b403587810f4645bc29588f1825e078c0bd481b86ae4b223d0c32f0d1e4b543d086590c7e4b4c75e881b25a201bc863906a9037137447847a1a5aa1e8409784dd103623b4472895111d1456e01f807707b61d4c35b495180de01b419088f706c237ca40dc81b0b7a1e84097915b12a212b44874951895a25428adc4292495254e25a916c92a3249c4a984b522da456c262481b804e005c96a87a109ba0fcc09785ab00d6206c476890f12a20f5449384b5098a1dfc3bc879b0f0a15748e884231d4d206e26e812f095a239431488e91b9645ba3d0d2d509ba206c01380170f42392c1f985bd095a01c4493895307fa3d823d0c81b00da01ac47688e502f623a40f187a090374b5496e806b00da05ec10184dd00e24b4c85d84231036239296ec0e701c601ac2918eaea49701c4035841d1d51392e0388e4b084610a47b34e4b80e201ac726841d1c95439621184292155431e2c090c69d8f1904197924a9d7b01c40358ec721ca10b475e4ec78846108476352db8bb61a0296ad2d325a94b662e184ad10a54b5619890c0883f0ec420f4ec380d63b0a969c0e701c6148a967c331259d206e40d813511114b4603890baa59f0394071806f00da0c84320832724960bdc1c052cd87064b0a965c3870e9a200a706c35d1c194b2628081b6a58f0ff442c52c58a0e0fba961c0e501aa0baa960c5010d014af62ed857aa56f01c403792b58a9e169a958c017004a0922903c679240d1d8e35d875f08461d8a956c2b70fd51a5e34b8250a557186c30f8230a54f09fc13c92a585ee4a861aa834a8d8f03e40e6819d09c631b436392a08827127c20952a388ea0ee422d52a1823206740c8529f816202d488ac35722294a762718194a53701940e886d0a52f0f1c310528f81aa034c1dc805d00694a360838080a50b1f4c3da85d0a5071ed43c94e1386a6384a93fc06f04be00ac077478d8f1a0682938c6350c8d44fe348913ea4df15142ae520b8bf217ec905526d8a0a14f2935c1d72265496e286925b0bfa17e4934c5d124cb46b434252618e4e0b4c2f1525b8a1a389c27352598cfa19ec0dc81b700aa02d2921c54f2485139e28684e6a4af15242e8525587c20fa401a49918c562642929c63f24971a3c32c524999c601da921c5bf0ae5227e44f813510713c2e1448f0aa483024491fc50109ed3ba623484671dd148d615d8764a287450c295523398d2051a918d0fb0d0d48b630192218f02130290fc50709053d0609781e302fd3cf67a08f3d03363b5a90ec3030e661f8c8b14d89825e3622909c08d011e0ab415385db2405484609781ba9bc3378433149918e5e26426c4c6250fde1f443c08d88a41f112c273520d896e130a905c4c3060648263998782a40f343c15747c78f8e1f4a902c7d30f36157268bc4911a2d480e00c802b049147fe6b585d2a3fb1d741d651f585e244d28f9c0390a3f01dc940851ea3e3080c1d351ef811a14148f6c20503711ac635884c2a3d7037c06982e68d5f1abc3e94d959b2a1f428f4cdcb098119263128648a3cb0b24113825ea3c34a748efd1bd246d) (ReplayFast.packedGroup 6 0x11ec72f8117083a12348638ea70fee074426787a11d3e0e4402080471c72091c7454391938e1194404806b08f6106c10f806d1cbe045c0da848d083a3a9c3fb81d1099e1e8474f88550dbe1b0c72590c700de3a4462f80b701ca035403092e916523a2c10a8699076a3aac2388475072238e407c92990139271e035847b083606d420e8e451d4d202623d806b036a1074753841b1012119472247a180d601b472f806f1d220adc08287a08fef392c23d806b036a1084690806f00da3abc29884ad0e62256c19083610fed2156725847b00d606d42108d21043e01b472f811719de09dc7578531095a1cc44ad87f78fee257a410c041022e070c4e38e408e57009c00b847907dd11ee21181b484ef074462c41b580e231d413b90e518ea01c413b81b5085a42f20dac07104ee31d400b802501fe06d435a92b9225a41420dac277043e01b40388fa7022e06d423d90730a6242ec0e892c888f701c485c8277836a01c413b872b213a1cac23d8c7500e203f44108f71056e3f6461d9056904301c479f472b82ee06d223dcc7500e206d40bb92dc879b0b641c64277873a4b0a0d5c1ab0d0106d663a821f00e211ec80d81b5202a09dc97682a1079a035400b80b300e234e40358719052a215428284a710b90f3697682a100e234e40358719052a11e4395427780e201b47c4811700de402c01d841b00c2009c00b8eff010a03cc13b88210d8a026404d828108ca311c80292b9042a1adc34c83cd07de409a410c0711dfe03cc01d88368e5710a4813427780e23bda0dac21f00e211ec63a82771dee087c63a847b00e209dc0cb806d1f12045c037900b036a1ad436e8cef0d7a1cac15b80fd01aa005c058828105ba0e243a680711a6e198a13bc071025e01bc80581b50d6e1c24361803b00de01c480580fd0836039406a8027002e0094214842d25ca40cc59483ef07e640142328559042a026c11e8eff05020a0c23c80b1201e09dc1ab81b688f7087c63a803b083601c4037806d01f611ec4108b2703863e547cf8429085a12b40da8fb71f821adc35d87090e0607d4036807100de3e54013801716520fcc7c78559042a0b6411e4b2798ea087c07d803b095a07bc38088378d7201d2410ce4b0836087c63a847b085210b4410883700e201ac38c806d004e005c6788fb71f7e3f0432b92c5073120de08b8b272585208623d821f025e01b4035817d18ea10a4216882f09b620844128837096a18dc3238dbb0fb111ee10f8c75085211ea68ac0610d4511ee0cc819701f601c4035871901aa01bc0368061002e345477b8fdf1fe23e0c7fc80b3038611e423a847b1ff60a54045848b1fda06d415b919a905f12b44174e4b843e04bc724c06d00d605ea623c017188d39060cf80f5013531d603580711d7601ac0388ea902ee31d2363c0490d8d31d610f806b00e239042938e81020601ac038806d1cc6070c0308c7500e201ac0cc8e709c87067c64f48c9808203d44644e4180d601c4754833100d601c49708eba9c7f01c40358e7f083a3a0271dc07100d638ec75a84271d7d38ee210841d1d71201e20e8e3a895f1074750421f895e087c038806b100e3aa4624c41d1d4d203e036806b083a3982403c21f101e05c4725414b8b22052a257c429095d17a6144809c895f01c410f84232156203c0b88f668747153c2b9421f8836009c00b83ef100e203c0b8821e873f01bc03581031cf10e669688295a5860e7c1cc421f852a0e8c24a880700d6108c2108e53189201ac2f4856f1c8212bc10f45e9810a022c71684751c9d087e035806f1c86085410f806d1c7e0744030921b2476094407380e500d615f42f48e5498930e8c2118807084201ac729880f0cae4b621d1c807101e0a5462484ad00e201ac726842d1ee6106c0bb8f451c9201c40368f3900d6393472881d101fe018423283a31dba11d47b691bb0d6a2ca495c8f4c874701c40368f3900d6393472881d1091e03fc030808500722a041368703074607cc9668f5a9ca301bc0388f53056e0afc7ad8f6507264b0a624c80702e2203a49dc733060d201e14a8c49092a106c013801707de119449d806b101e1424037806d084610848638e471d22397c404816b099e39f40818529100e14f43288061221a24c48c48934900f01ac03688071cbd3126407829500e23d840b5901b0a5201ac0388ea91892406a49dc41b101e0a540388027002e0fbc28184ff08e239442118f61216e3fc4271816b127614a480d4e5180d6009c00b83ef09fe11c42818e471d5639b4271816b127614a473e480f852a14240388d211ca246940b4880f206214a442e480f8a1246940b4880ea34b05a429c5175842a093a86ac64722ea0c0a74ec0fd056e1d948fc86b5000601d2728c0711ca2108c7b74e5180d63942690c0711d3a108c85c480f884601b40358e851cca14a4403c4cf124d0a56403842305291aa610d87ea852b1aa48398295100e3484038841b217210a486a8ea5101d3a3615d92229a431a44690842300e24b0c84e4d2188463dc474680710f6e3482746c07100da3efa690d0df0a6640c2403c29520e61aa4038806b1d763a74038806b228a3b0c20d80251d8a10742468eb71d4a34847468807101f05a42a0480780de01ac74b821500da399403086910d1a14cc9618e851d46070c08182b7100e093c91d921b101a)) (q (ReplayFast.packedGroup 6 0x12dc273480b898210742694807900e202a730c4b71a82457c2604e5d803e09226f4c62d1bd12cde59b838a9cb7088c2bc4dfd8a220d9c0f48dfc9cb304d48b74e578b5216942e0913c972f12b45cb4e5581ca00d21f3c3e7090d394e2ea8e518f6a1ffc3434e4f87d609042bc4e4d826a12d44e04e4b8c4a18a45754e4587d6121a721c581089d39062d8844e9c7f0cb41904e3d8f4a1f643ed4889802a222271dc2c105d538de0bf843d02f5239600a88e49c6b189c7174e33844e0b2413f4ad9895a2b62718c4c30c020c0a717c5451b4d378631481351bc138263198d5c9b6b18dc6ae4db19a7e14a470e4d6b8c4a35a2672c1cb19c90e4607a83909ac719d4903476381fe1d8a69cc06721d1344e0e88d12829b03fc0a645e9808617a269bc1cd253931b607c8c6c9a470b148d044ef897213ba690c3571b61337607c8cdc8fbb01a43ee47d580721f52226c48b0899346e0208e409a2b141c7184d0b8b5a38220a3c065028d3426043808b1a36022468592af1a453406026928c91df23bc64d80b499e3117c22e83c509e9326e00e801f190309e4076845c98e317f42764c5989ea187c8a048f3810e02246b148ef81b2036c13c803308b921fe25082cd01dd215e24e8d2883430684422476b834604d448b41a198b2021c3b588570c5619ec33780850956255c479854103c6082c41a86630df606823b5cc5910ae18ac045808510fe23bc3e9876b08de0f5c48b487f98e23164315887f18eb440c6da4c7198b2236a4b2c237051d23ce62c88570952136447948ef8bb62592473c5bd0cb20c2c2d244d789ae23bc1eb88e698b318ac62248578c56022c04488570bb236ac4814c47a2060a3242bc8570c562594622cd6b186f022c04485d490af30dc41f85dd10ad30de0448085046e0a3c3928c318c56198a5cac2f706452e3e3e285ee965300bc00d8248964f34241294a2181fa1a5a4c2c61f064d25ee8de807692f301448ca471189361c4234bcd090d2d016e02d814292b70f5c8c849278c7a18dc31d8c368bc716dc2f145b38b6e16cc2dd8c3091db190c2a785a2900f201c8a2482f821e0baa407d14105261f22405cec5100f108c79f472b826a37ca383ca290bc716ec53445e187ae0f5451044af8b5a16dc2da8b9488f72e442d88b8e88e7041c680444f8c66461c342444d8766119c22744098b1a104a174c22712f50a5602584270ab60f6a123c977130a08dc4bc41b58bc203b42f140278586097a00ac027002a06d4211806d00d63992013c1b50846009a10fc5070379009e035801500da31140138247036a108473384ad0cae256c023ca1b0c99009e00a847b048e06d4204821f1cce106c75282e90a4e01b403586d3004e005c0bb8e5707e60fbc9748b290ab2119472c8047052a3972023c06b00da01bc72d8215056e1134035806d00de396c10a80470206035400b86c10dfa1c1c720823d1c5e0a0416c80b1032e07d2226d1c7258e0942204c423101d0e7e25b84c087331a1487e916287230104721438f842a4ab2136c70f049d00561c8821f048e106c0358027002e05dc23d84af002a024c1368ea507de141c476882e84db09b425780150126106c013801707de4ba42414015836a087c123839108f612bc1368421091a201c20d82e902ee01bc0358015073e3a5471a8e9b095a022c3958657071e0e64747438f80d601bc0bb8e790386045c1c7814923f61c040f781991cd50e3e20d872b00d601bc0bb8e7905d2039c07280e3099e3a6420482b91d26148c29792e90d022c9c1c783808813070c4054015843e06d4123839108f612bc136880708360ba40bb811700d601842398ea525d210247418ebd002a022c1da8b29052a0ff473b8e7b008e085415b844c8813087c0da847b04da01ac20489270116021c73949278206070c246880b822e3452204c1b5043e045c1c884af091a108423984db081213441e582b7036a108435689190bde370c3e246ada2f2191a204c1030386149c030880b126205248fd910d23f21c0415b81f30d5a193200ac41b091a045c07380e500d601847418ebd01160ed45948e77008e085400a929308124aa47444473836a0e4420d84ad124e133c64043fb88ca0fba136c4af0836009c00b83ef083612bc01380e7247a0ba4123847108e60a5440284af08ea11941c8847b048e05dc0da821f00d60fec73d8e33091a3af4082826d039239a2136c04100d601bc73c82b700c209b41448fd91ced0fee257847508ca0e4423d824702ee087c08b81b500de01ac03081c3188e38d471b8103095a0adc1fd88ed03dd311e0e1821f008203d42568e42964f19e4339867d01aa005c1aa929e90ab090c2bc480781ca038c9178078895f01ac23d8807036a12bc1c8824702ee38fc08081c3043e1074256885503de066473749c7a4f21c6c8e1485580c231c21fdc7010dfa47ec3b283fb0291201e23d8391048e05dc0da821f083601ac71f8e3b0386195c96892ed25864b4c1408383053e201c020819f101303d464d4391836a108c1c847f7866224c23d0c13512110e4610f812f00da01ac0be8247036a087c20d806b083a123475b87a107221fdc08b806b00c21a8c042808b1c7a3b0423a8e44872301ac072810507211fde03581c91ce91e86037806b1d2e039415b8391a2463a8a123c1b5043e01b40358017004a) (ReplayFast.packedGroup 6 0x112448a85611835245631587e922ba399452c47db8c3e367492847a78c562a5c5f78be3046e1f6c2808c590f4e08b23edc4491cd22f523d3c507122a2a5c1ab8c5908aa13d45e682610c3e0d2c1b092511ee21fec899871f06ee43cc5a246b1843e307c3ed8c2b0d622a841e283c7220d1ac655782370c5611245ff8507185a0d5c23884f517f6309430f863b1a160d2c3d38361246111c631f850718b2115c22a84f505d2475c30d8e56843f087c35883cb0c56112423889cf138218ac7a289b8939f2abc4e78f5b177111c610f86b107960f942388b3d0c561f443be83cb1f12393426344718c562f6c7a289ce843f1ac41dc8aa10bb23e54238862f0bb2401423a83e5079618ac2248b3d043e1a3c73f8b331ff2306a599cd811c7a16ec5c2421f87ca1124599821f154f2a9c55c4b33895a2cca10fc475079618ac16c821f025e3bda10fc357043e078c3158b4f8f4a1d141c64b3d895a2dca238c6b107722a84315847095431184280822d18b111c65ed83570796176423884751f2a303425b87d10efa275e90884c48d63352465e86b11382275c5508fb7169d2a8631587ef0df21f443be89b9026a45bc5508b3c972f0d849754b3d89562cf2550c1e9034a2a8404b8baa969f12ac5e049d7990212ac5e149c189562e82358c6b108aa115c65e8d492376270461c84ff0bb20e8c1ca8b97090e170c4ead247088927066a486b1197a13fc2ec91bb17d218ac33087d10efa27041a98de913ae04d47b349c1997a352435884ff23762fa431587ef0df21fa487d87d10efa17646cc83a313aa45bc4e08b4f03d20694049848693ab04d44ea8c651ce536664eb81351ed92fa62ec862b17de2fb41d187e917d243ec6cc8e72997b35243158bdb139e04d43e8877d098612d45fd46b19a9237b422f849b234239ac22f80ed08c200cc13c83c70c56191465e867d1c1215cc5f785ab0d6146863158bdb181a273c25b81351b2937b62ec91a1089246ec31591bd1cfe0e8c6f68c08a37b2fbc5f683a31bd946ee3158e0917de3d4c4ec4e698fd2457473451a58b5615da6a4cd49232b140462c822d0bb23e526a4d1a12376352422f849b1cd7451c3158449234a18ac3f490fb232a39fc7358deca32b2fb473591949a9346841ab862f0cc217642838d490d012e561a482e91729352622491bd0d1e2fb460c8d49187146f631584490d260e8c8d28ded8c561fa487d915d232a399460a8ded1ce546565ea919517d146ee8d0862b089238248d2cbef1813306c25b8c08a34318ac2248bff97fe30324dcc4ab1371319628889c08fb72abc60f8c2d046e16d431987da97ff31945fd45618c5630243e885fd09721eac5ff8aa1046e15828cdc3b908c146562868e72a2131e243c84c65897230b43f7851318c930263f7879521ee139c60448f18c6e3bfa3edc7db22121f642ff88f0a30f01540584b9586622e524f3c23713cd2ff6289850d17f92c16584910d1609457e30d861122bd45968a0834b059609e28afc25b0b5145161b0834ca247189470449518bf6254288ac6f922c9444617b837d0691443692b91ad2361441e316866105ee19043104e5b9cb609e2881c32d172943f631587a4a1d343dc5e750c785ee0d42855c7ef0f2a43dc5e85073a20e49ba82bc4b9179d1ebe93792210f5d414625a8bf693bb08dc4ee4e77a26e49ba553c629154e39dc5574bb38c522ee473b8bb2982718a46098e77183d396e2a98e5aa06718a47048c18a04f18cc3244d498c52352473f500f87ae3e22805c3d50981401633091149ff709848a04ff9896e3e227f6c10901613f7e30286070b453f661308d449f6f0bdc70983730c820cbc17483229d0712d47414d998a222f32405c57b0aea0fac6cc478b8f161e0431d880a9f3f1444915480b896a14444054f9586ae13fc22a8c5909ea186c30f87c9069615e4165847504f206e47b8802524d53e3e30e87c89f1318a48f44f7396022bd49288b0e9ee3029410081b89edb18a43e8877d1ecf45bc6034cf19c561a1a640c6331dfd3166280835718b124ee1e2929691df24ec331422d9902326c47782e919e20d5c0dc8459227213d40dd822d0c22054c0b483269ecb0d4c17b837306953206017803119013d6e04b87ef0eda11ba7a9c1351c613d360f487f88b5f16bc9384e31a41638c27a2c1350e5f1fbc39783030f0218042624f3f89be41a2733c1352416399a79cc4bd09e93bfe3158d5c9def372c2634ec18a22450a75fc3bf092e117275ec5451d7744dc2af4eb58a8a4a126bec6611af9399e73391629d4b18ec289922a9d470d646f44b078c4a189c5834ea1802a23d274fc6250c56226a74dc2c104fd3a66316868d0d01300e31b8c029d2f07dc0774d81896e141c73287910efa360274ac62b23e93a3e24d82cd1d1d31c663885f30bea175c94184ec98e31fa46d3915d18e13a4e11782230ae93a3e13f8033242d39c65718e7115d135263198d491cc93a261f292429c63458c3ec91730ef638c2741d20909853a0687b915f22dd25464a8864c9cff30e473b8c189ce339c45764e7b8e5a193273cc5b5008d39ae2de854f1cd50e8e2de83a29cef44447324e758cae39f2739c6390d0939c692d8ae49cdf0dfc1924e6b8c7e168a5e3c50d0a222f1a734d0f71799399e95887d88d6330e460d89d90c9a12dc09a86b09ccb))) (q (q (ReplayFast.packedGroup 6 0x1904585866f0ad6305c32d816b17490bf62e585bd06ae176452c865305fa243e71e82f7220e1f2425985790f8f0f2c7c4472d8f8e172a17ec1b505ca2d1454b82d9212d02ae2e58fb706ae18ac2e580ab05fa2d845de8ab305b2243c17b872d069639143ef8361182e078c59b490f8b8612a45c642fd8c56172c1ab82fd0f4a1fa43fd87770f8e1f7c28486850d1617dc5e147c786ae1cb617b864122ca00cc5ff42fd81560d5c31585cb17721e9433187d10ff61c943be82fd0e5a2e5c3ef472d955e2d7416c8bdb06ae38f43158c0d096e1cb41309105051a08cc04985750aee19ec1e589d68e5b18ac1a6836118290bf62e184a9171502ae31587a50f8a02ac5b0895f139e2aca055c5cb0c561f1c1ab85d914b202ac7ad850915d902ae1ab85d901560bdc72240ab8156172c31583570a0e17643d287c5121e1f443be86630e4a1fec52c8e3d0b7a31342bc872d07960f8c25b84c505fa04bc1b081bb236211d45ad89631559243e4878a951686273e11282d9139d1f1e557895516ba0b6411285ab0f8d089628385d906ae2e141f58f4504492bb671e82f70c82441c8a0834b1c8a12cc13082e906c216f43298327028a1a2c3fd87fd23561e242e985f70a9213545fc49c1866219624b1c2d90bb217bc2d584830aea024c11982908e5b2a945aa82d90b7a194417281b52145172e2e589630e5a2b842558b008e5b27041ab872d12c6392c28087df0a122bb45ef9142982f0d5c7b6925917b3036c2914aed97b22bb24e0c9631c9627024b1cf6512c52f7e0f18d89036d258e315896317be172c39687df06ae142417b834b06c212ac5e287a50ff61a2a5efc9630c561e943fd872d06ae1f7c6178b978a122e5c3454b0d89321172585d14106960b2c72d4add87a245324b1c3570e5a38f428085cb0c5e19843ef85090d261a044b18b0b06c22b743159229153645ec5a44b0b86ae3db41a6808f22d245624b1c3570c562c2c4b18b6115660b643d2911b0e8a0d841c6915903c6036492c4b0b8a020d5c9148361069a0d2c30f82ef09f2326c632812f1f292b763158c251c62198c09787331f2a06ec0db805903c627b473847df8a02465427b472d8e5a392c56e8b0b15f51eb63ef87ad0b0d2c2e6da8aee95bb1cb456e8aeb0b962b845808e4b096e2c2c732911295bb1cb472589c1161a0bdc56e4bd98fd243ec9254add86ae172c3968e4b15ba1fbc3c0903295bb2b746048aec961b382458649c19b6a2bc2396c5cb0e5a27045da84ab181d27065ef862b0fde1e545ee8bed1746112c874472d93822f64315872d0bf23572396c62b0fa21cb48ab8f890796320477f85fb0c6a305c2a78e709837088c60d4bd999022f624e0c5cb17be270283fc6950ea20f6a738c64d20fe0c025f7c54f0aed2f7e17b84b70c561fbc7fc87810796130c0978ba586ae39c24e0cba5138218ac1ab8bdf089642ac315835709cd2f7e17b862b17de18cc2868d9d24552e964e0862b174a1fa487d8b9d8c66143434249c18c562e743f490fb0eee2f7c5ed8357138141fe11991a4a0670d5c25b8ff909860f2c0978e719c7a1f248b28579003a19ec7ca4ae995ba2b8c574844b1ce13e560db81bb021202d272dce5b04f23e3e00e803307dd391671e87c90ae93666317854f22412b963318733060217ec6ae422586ae38f42ec85730aea0f8c1128d9895a32b942568ad08157141c2ec80ab1c8938f630e855322c90bf61ab834b069a3a4c17e8e3c9edb03745534f6788aa11f27adc5d91f2a48fa7a2c08d0122120a478c889002a23a447888f49def12d47c44e93804237a2744d03b0a5243b25ffc02f097e2ffa42ac025046209d407745cb8bb23a2442a83e507d60f8c1ab82f71c2639fc1748b950c8638f42e58e929c7b38f46cc4e898d26296273fc02b22c921562ec885514b21a4c28385d9090e02340558e131cb6039413a8d9890ab00cc00f855110a939ae25584ad159d39a62a485d29ccb142c57a4e4d8932148a57ece4d15fa142c57b4e4d8a2214345774e3d81ca09e26f6c5bb13e9011e31280469bd30d2c1a6808f05fd36661ab82ff22c936068128529219d0bfe17e82ff0069352604681ba997b154c1184c658c5644d2619c2d9156d30962fd8efe983f2abc5ae82d9070d306e1608278982b2abc8bd8b5c98270ee422e4c098896139a5ffc62f0cc20bf42a9862097d3112c92d4be380ca48025eac5110c761a125e6c54920fe46c25e1c3610ba609841a64bb38b7a19725d5c51116952e869658686972b0dcc88149c18896442c4e087a6970b15cc7c7857a96e7112c6d587d30fd209843da90fb06920d843d34b3d8b4e1694599c49f22792a9e07481df22b12a862ec8e8894b318bc2ec9004939f16ac2f744e78fd245743e987b50a1a139c2fe85f90bae48ac4e0c2612289254632082f706ae2e52477c63b0d0d1e9e2e885f70d0d0e2e1b081e307151ac609a88ee860b18ac3e887d322ae0f7c18286b1051d1d261ef8749070d1ac604992108ac32544324421f843e1ac43d389c115420f146cd821f089215844e78c1307ae2eca4e7cc3307ae2f0a4e0c50706ae270422a84f50c3e0d2c8b280251ee20dfc8be49c18892087c35887a70ac22a9c3158c090c56304c3e887e9046e0f543d5915d1a16399460a9033170a26e62e08331122b137445a4561843e) (ReplayFast.packedGroup 6 0xc166ce8ea4859745dc26a422f8c0213a2112c261235611c20fbc28b03270bdc0c981f7015630d46108be50c521e943fd835706960d849288c0083270bdc11281f7032630ac617862706ae1e943f487fb0eee2f346138e130c860ba45ca422583ee064c5588b010c4e0d5c5af86630e4a3fec18241939eca07dc3138357045e089455d8ab71552151427381931545089617b81f714e207dc4aa822f06ae29d411282cb15722ed2182c23721e50b2e0fb822f059629d2112c6271812089411b8afa8597189c1ab914104c21e943fd834b06c249442838bf70a1a48ac2fd83051ee508be0fb862706ae0b2c1a5822f06c22aec3d287fb24a22a8a165c61f059508be0fb8a7106ae45048b2801d04c20d2c1b081f70c4e25543e8877d0a02256c117822d1f2a14240978df3175a0f5c91585f9098908be0fb83571cfe0d2c8a0826122ca256c11782e906c21f242808f7106fe215422a923f0a122b124adc627161e2d9411b8ddd0cc525560fb835717da189c3f4877705ee45041308470921f151431391fe911b189c3d287e91d7a1f143bb85ef050611c238ec21b051f0ad44e3428b8c4e39e210fc4b9111a13a20fbc21f0156297c7db821f03ee0a2c6168c0d17f618ec289895106c21a24401874d183d0a2e147821f03ee2fec2808b5d155e2bfc11b895506ae0b64616895b0c76187c8a0834b04c20d847b8828b0e3a43ec1bf868922fa1424487479986c21e3a28aca810f321452477c627156a3ad20fbcfb703ed1e3e31d84b90a261e3c34441f783ee087c1ab896505ee25441b08a790c4e1fa487d88ef1d4a2dcc5d44a798c4e30445de844b1559259610f81f712a20d841ab850705ee189c53c8aa712ca3a9454f8ab38c4e45ea4b2c62715662594556cffb1c5d2a9e57c8aa511de08dc16c87a894f32d845aa8ea516991ea62a287fb0f521c7c8d59191052229e42e84965960608dc55a48ef97e623bc60847ab812235620fbcaf30a02087c1ab82cb051e186c30f8e7f069645048b287c906c209841748f7103ee215422a923f0a12128424e915f158a11c45598c290f7608dc2b1c7ab1a1507de1ab82cb0c3e4504174826106960d8473f850115e612ec30d8611043e03ac0fb8aa70ac606e427b8093089235143e0872512ca2acc8868aac95e7087c1ab82cb0c3e0d2c8a0836104c22c0c578863b0f612b6611b89f0843f3edc10f4ac99bf61a22562c471235a1a2a0c9c7e922ba1e943fd863b24a249f40c9836105de0d2a55cc50d0c521e9455c87fb1c492ae628687a50fd21fec3bb8bc30d152ad622482d90c4e198c392829101261f4c3cd9191079611fa53ec7a50e8a0f3253cc0930796112423f421f843e0d5c3168a78860b08dc1824a7985ee19042e547db8c4e1e923e3c50d17551ec672884708ac7475c72b44718a8a174a10fc21f051f14041ab82cb0c22187c8b29141003a0ba47ca822d1eda148c06d8331016a0c9c0a981b8843f0a3c28080ab06ae256c308861f097645948a0801d05d20fcc10f8f6d0a463d9c19887b1064e057c0ac81b6843f0d5c4ad861f22ca14047b8834b06c24504130802509660a3c05584f7089211c422a926b036e04bc10f85630a0213dc2248e348ac72c143158d9517ce44345f0421f843e2b62147c28f0a0202ac1ab82cb0c22187c25d91652282007417484dd1f2a0fd41168f6d0a460cc424e832702aa110a116c501045a13da165c50106ae366c27c8f6d1c990a3e16584dd12b61ec414783570c3e0d2c1b0914122ca00942808f71096618ac05585630fb644cc22a87c708f91f6e1ab895b0c3e450417482611cfe184425d861b0c56140405580eb154e475c27b8e570892087c6d3854914cd1ec6308866f0662196a2b1cbe7179618ec7cf428f86ae256c30f834b2282137430885011ee20d841309165004a0b2c3ed91330662115432e865b247e16ac2e0866f0a123d9c24183cb01260a3c3158e7715722ad431c922a851f08dc2b1828f0e4a1ec23edc35712b6187c8a082611cfe0b2c3158501154e13dc2248e2f043d0b2e05582cb15ce18a43d287fb01562c241ab8af30fb6256a165c3570a02137417b8641066239fc8b291410696197432d8025238a0984165837f0b5619bc7b884b301de1154241847d01260f2c5628a7d0f5e29e2562c62715a22b243d78ac495a30b64623495b86ae34b46cd84551eda148a487c45509ed223688484d4855701c4155439f88960f5c1cf877f0f6a3f648a047df87ae3bda396c50b0a55172e3309165228200bc2e5465387820e522e5c033097e472a112c629226e256a055c7df0e5a02ac2e5888d0ca608942e18ad08fbf0d5c2e587df0bb2243a3efc72d0ca7194c3ef4aeda1fe458a54bc6371a9d239e2a788e6952b0b6450b49638932117a357c6af12c52a362888e728157172c7db80aa93af01640dd40ab81561cb43efc3570b9614043ef85090e62089417b864122ca391400e866f182e3e540b48658939f49542b942fd86621972055c5cb05fa170c2d580ab0c561e943e284ab095a2cc44b18a8c85fb0bf42e5872d1eb60d5c2848e3d14b219442ec85bd036a170c17b910722820d2c3e484b304c20d842bc8c890796273c7c48bd117d645845bb49cf9f121a2c3fd91ab0ba61524521496385b217ba17ec2fd0e5a194e2e5833106ae1f7c2e585c305ee)) (q (ReplayFast.packedGroup 6 0x2096398897310ba23d448c47e3831e1a2439889308d1319040c78bc310b9180e038806d2172133c7d4438790ba237439888cf0a22237a0c7c387031d15fe6cd8824870f18c477f418f831e21745e58890831f2174182863101ce038c8b187d721f615fc3218523031e236473988de831f18c48b187e30e9a01bc036806b1066063c1c4838703c60b54344830f20e23acc3db8fb4831f18c48b187e10f462e1441d86030fae1e14462894b09722a5c26a81c91326226436f8363031d20ce31891630c061f843d18b850c861f5c87d922906d60da444c88a1118a39cc41948c58c22366a450ce73128122668b187d70f0a1f6432584b9152e43dc26a808709162f8a301c7e30e9a07ac082838c8aff190c49a8e4112550c161828899178e18c4321832d17a20d841b992290c4a24d448f896b118a12d445082f10ef21e0430187850fc247442bf864697a301bc0368e3e9783061c93e411f823e045c261492385e20cfa182c899178e2f0449a8bd1060a0bc4318806d00d6487409787a1124620925e8c06f00da0dcc71f4bc1a2e22f1a450c06d00d6247c8b7812f026a05ec101883a9133217444880e701c6148c4508511113201c419690ba9133217444888a10a22039c0718523178e2264037806d1f2e22441968bc09133390c3218898979714444504bc981f607b491c807691eb12d4038806b17921fec400877b0f16130447a83cb08852f263188684978f21743208973178624c448c8631178e1a12491c20312452f1e036806b0ff620043bd87a322de14ac09781e312470cb40bd47df90ba1f7c288850d124523de474851111ed2f0e4b9851112612f06038806f20ca133c8354bbd80de01b430e860f064d2ee68978076976b01c4037806d0c862d0c30e832a97570b348e592a68bd3177472740f781ee17a25d0c5011e71249e2ed8926960f18ac58348e78c821a341988ba08d47019435144818c7e239a23fc4810cf611fa0a4c1c302911ef6214803f00ed1d8e3b184230b221ef400880031a092ea617082df01dd2e9609a925c9743136c32d4b9980ba0fba0c7d1e7031d2e5e138834c972b16c43244b8b858e46725c2c1e90a552dfe15882af05be09fa5b9c36717411216046809109092db604884f896c70d5c04780dd01be332c7494b5d820e02d255ec36715792d6e06f8e5496b31874307832496af479c35b4b55808207144044b518b3a18825a6c35b04163432262c4b709892d160ef83809687190c2d34ac59b1e075c0dc49278aa608fc2ba428b924e0a2a367c6f1158a1b3a59bc2f115d92c2e1308c789613023c8a04b058ce606f2580d0791e16410255ac09115692bfe25a8b7895e72bcc83d8f17050e4122579caf305060a247874af39e0a0a148214aed86ce0cfa568d0891e3a0a248264ac5a36a463c14286ea957301146364ab7805e34ea55ac3b900692ace2308551077215e20a4c11702912ac691e8078955f0f1422d4aad97fa2fdc2888c0e955718ac7254aa9864605941954aa7859e097a54fc36707112a7681c90cf070a427a53cc501097a366c58684f88327064c8288bd683c305440f049c78c8625443104965807601da4afc2f12399256e06c80d70701254617c8950859701bc07282ca92ab053c0be495185f600d2477c2d104bd22de3198aec915b18cc1cc488d80ce3a72344d06b1d5e424c7d587b7203d177e5e385de86830d9c3449273068121562858b588fbf257c4a5850b12691ebe0b781b28f5702bc90f47a98c3e0c8a1a1c62b06851d268549091070a407219ec3670679177e5e4851317a5172e5ab850d16bd0e7e2828e988717049409386208403080474b437783ae0e02182c8b70a2222b2165c06d01c60e04190428d814606e2145c635180909d62a285d084ab126c3d541f7851607da116c6430b4907ee1eb885483ef0bdc0fb838b03f60896055869104160d5c1b9925e83f70d5c0fd82250bbe064c313822d073e1f7a116cbc5060a2eb2112c1fb044a301c25a87de844b0d5c8a0826106960d8431380ab0a0a08b410285090372024c5628abb15a22d920fdcbed17e22f3c31d8357069645041b082610f6107de12a81f706ee189c1ab81fb180e30e41828c1883f707dc0558691041614140fd8225032609d45e787af0dc62dfa13ac62706ae0c12112c37714b5082631d82cb0d0907ee0558691041614146058bf1096a1ebc3718b9883ef189c1ab81f7180e2d8c61c8305183230cc55b80ab0a0a0d5c1a5916522820d8413a8261041207ec0dc80930e920a320fbc1f7015614141ab8a450b961ea40c9888d0c760892446caa3111a2d423d4c0ab0a0a0d5c5ab8aa917ee0b6431d8afb046e1ea43438361069209846ef8470911b23bc7c4855b111907de6058bf1096a2aec5b286270156141416c87ef0f4a1e043a284c3025e07da2e5c35706960df41bf820884ab095432085ca8f5f0f542db87ae844b144c34287fb044a45022e5c4e10c5a0d5c2e542559f6e09521bbc35706960dd41bb820884ab25441b0837d06fe082450b862715662aac12a8a9c84130d5c73f80ab22ca082401280ef08aa145c91f485587aa2db23efcbed201e2f022efcbf70fbe2ed21c5c3570156141433085df1d3107de1ab834b071606da0c9c4b720ad02ae0c981f701561f263e48eff1902300a3e4c6251c122c22273ce2b070d) (ReplayFast.packedGroup 6 0xc6c76c4c398b3e3b9a61ad1b300ed30ce1868ed68297052c3af4c2d9da60a4c1724c2b838a0ae43b24c2981120af490d4c27849e46cc03e4c258fea44a203ac06f190e321495c80751d9e00dc110803f006a1fd476d4c21a3ee07ca607cc0f1daa041401e80770d6a476477384a109363b8c76f81eb099e3b2460fc15f1dc130660868e2d181e305e01e807a982b0e4c76b4c118bda3b52607c423181338b40ba8ee0980f0c4476b490989322422602c30b1dad300e2198b8a8d5302243544c019dc205e476b44638afa0adc0058463091a3b746008ee6801700040059248980316342f68ee497ff47947694bfb9dae05947704bf9886210225fbc41d08463ada5f6c0f71e79281651f8a131b02291c1b38a0497d7141c23e484181ee2c044208ed697cf0e148234be398ce252c6374be18c5e10425efc1170d4521be044886e97bb017c1fa4bdb81e647ca5e9c0550285252e02c862f12952f4602e814292970ee44a54bcb893e0e524f9d1e523ba0aba48ec059123927764f989dd1431270632089c0978f0cc419042a5854a1b125e1c10f1717014c040495989b6146a43ac01d00660fca423c5e711d900860108847190221d20d2c097026a06924a2c13518c922f61318091011a023c04b8f0d1de2112c0c388bc90df0af43514851a2de18a46e54841850e0a147a443818c4e3ad206ec5dd222d00864378b8b0b560084198864101be037432c83810ce62562010cb8b0c8216ac198865901c2037c06e802101a60244046802d0032023c33786710ce61a342f38de90a460bac27b82ad01a6037c175885110ea21344a28840971716ac763451f81e600e4234851e96bb17647a2495985ee2c224a2c367011e0b6470c909912b214344a24b57833607ba3eec0dd0a45048e3ee81231a6d202e2ec880a956317642b94a9786aa37a2533c2f502620c0a52fca5f18f5260e21184291306381a52fc4231c0d28860af83249417476c2d24253842a094a4f3c9e714bd27462ff8300936318bc31685cc935b18bc02882490446091433c86751a021d7415649839bea017c48e497b842a25ce15b825092d7071c1c84969a3b21d424a5c47507e925062a19204926b03fc3de493193a204d45ee492b80a6265248ec62f1329227e09786770cf218b46a4889f1239247e09a8982841b19dc336820d0a812466321832a92130f14278921691ef0e2c01a48f584e60d3a46fc5db0ae923762508b8a91b307240e68fce90bb018c42e48a185e60c0a42ec06500d2398a41dc67b0cfa06e2026c04d16b9151e55883b900f10f3e250924481ef228441d885c80270a2400980070e1e1b0c38480f7047a151c1e792048af717642bd48cf8cf2231633b81b69143067c42e47a98c221ea244dc089010e3f9a235c28708d6277a44cc0f300ed1ffe166827e8d671ffc3da85d10f4e17cc35947ff8ffe1f4c2f8868691232244681819f191522460ce8199191d217677e81991de520ee0ce8fd4906720cc53485ad14d908de53489ff046e27ba419c5b50b62299a394c7030e51209601c8098901b0d6c0dc47f7838a3e023f5c3b5092210123f1c31b062206323f0c089010e3bc23efc1c319ea48da3dbc0510492090c2ed85728f4326c44d7850d13591e7634685408f0f153c2de85748e63043c9314713892e0efc1ca46a19a7a101400680130fd51a2633783a28ca7189c32485f71d7518c630d84f509f20f1c58646038932116a2c1c05f156915fe3fd8684835b0adc51041ab835a06aa200c3b300961a821c3c1d7239d0dae0318a0a861f164c6704305807604640cc80fb03222d5c03b429588ce0a5210ec3090626194a0f5c491076a100a0c7c119038206420bece8324b9039e07e8076804b00948b880e6826f1444456413381f6051c01d897a81cf00944488c8112690096012885d002a21ac39884dd11ed038e24686a2804b0094071806d00d60602071c02501ce038c291885d00e201bc0368871026618943198d930fae43ec09b851124a2437c83a8fc91eee0afc2658e43022e073c91b821d0e2504de099887101ce038c2918891115a1f7c484801511d2364c3ec877b00e201ac71887a108860f2c26084b30afd04ce438802501ce038c29187f710ba01c4037806d00d6018428887311d86437c83a8fc91eee386c406803b022e05f40f18919099618ec288852b0f3e1e743bd90fb043a453492883b118d233ba012c025126a04bc42e806d00d6247c8b787810ef61f843cf81330306078c301852a826724d487c833112e5009609780e701c6148c42e806f00da008c00b80250286065c09985111d861cc483a8fc9218205a400a903901f604dc15f87b71876427c82d824305020a7c3ea8f36826f14449148df3123104ce01180170286217409780e701c6148c09988911212063c09b8e3117860cc4280806f00da261427a418f8fbe04de3988e31126104ce3f1818f0d121cc474f86310266246425a84d30f4a1e1a099c7e30d121cc40c78305070e039c0718523026e190c4b4840100de01b47cb882512e6226c406885d00d62464187836106d20dac190817702e240347aa81eb02661a8a187ce051be641c40f1812f061e05ea09bc7e30d121cc40c7897311363a7c42e8919096a203431880610c8625a41ff85830d0a08243fd88010ef61f343d1916f023e0bcc29581372465))))) (q (q (q (q (ReplayFast.packedGroup 6 0x534038823d00063b946008e2d00c633bc769808905763a348d7827b02ba03bc244849d0da23b8c186929b1d9105760ae886484f70b1c773415d8b1a3b9a0a6c27b1dba08f4677815d1dbe0c3c769808f164a476c76886bd00da3b246008e2d099a053415f86a0899b070c0e784cc861f3b7411e8c011c5a057476f81890ec246bc1878e8d1da10c3e13d80031dca33bc1878ee682bb05742e746bd99de4b0c592415d84f633bc04891db1da23b7411e8ee702ba475c769415d891a30047168c0900c63b5c1c98ed902ba30a491d8e8c84f703b413d46a1982a3b62266c4cd1db1173e12b8ee6847b15f40da8ee680f7085401e807b047a1c2c35e42ab893e3b9a001cc011c5a000c21240e598021b9471640038006008467785811dce3b7416382aa8007000c072886284a7094c01e8c3481cb3b5c00185cf01ca4a422e7c5ab176910963728ed0868b08a412f40039dce00846008e2d19de0b1c0778c090912127c24d8edd1dbe06243b091af0006345c01e8ecf23ba1094768400380423004716849b1dbe127c76e818925261afc3b091af09423b8c244842d18121094768859d00ee30047168029190e3214001803f007a3b6c7678221184a0c641a244259802109471644cd872e3b32264c4390b26443c20b4337891a10745fa426b9dba3b4419b8ecf04d63b9a19bc2b700d2302424480db1dce126c2508edf1dc6022c5938c1f0d421b443b28581235e1ad47728ee11796166c716426b856e0b5424d8edf09423b8c593808b181212246008e2d007a303c1b581c71d99089e773849b1dbe12847718b27076a022c109806918121224641824d0442089c7678ed3056a0a0c58d86d124360a3c2f6871b243209ac20184050b9e133426484cf0f963b2419b8c3a872b2ffc6824075893a0e5401988ef1dcd004676b807500223b5203ac26105aa313476a80fd005230144268ed706220c4c1848ec900ea44c48ef484d9db23b4c76590c706722132372ced700230c44185831306123b240088ed88bd70adc35c923b1755118e07e8462861f0b442c7927e82530edc5fc40e39d9a3b840bb8ed6805300a476540c581122c7a014c1291d92072404380291dba031408a8c0901c506566488ee28183036c89e40298052127477181291d9212240e88c09022a031424b8edf01161a8a014c031227a17ac2c886bb1a8a38b40148ed101823b54770842f086a065476d4267861e3b92060c02f0586099a014cd451c5a17ac2c886bb0dca46bc20d80c51756301c76a80c10051301e20d80c51797093c03b4bab81ce093e002824e8bd704a476485eb0f7b072476545eb82523b240f5c115246d00a60948ec900ca0314018802905860b141608ed11db23b4c0e7808903d6302490d402982523b240628115004600a467780ef01e2044476681c30d4610ae0438eca84cf3b9c2cf825e83d748ec6218e8c832b10ac772412980623b9c09487bd03d63b9c1688ed1032a0b341b78ed2832b07ac77382d11da2019c76582d31db20b347698339058e3b5407e85eb01da021c062811500621c3c91d91e7032a486a094c1eb1dce0b4476882cd1da6086c1638ed501fa0b4c76c80ed1d9604ac09480c5190e32142be83c31dba2f2c13382508bd707ac06c8ecb004600a40e681cb1dc63b646468ee684ff3b7c2be871283d707ac6198ed883d73b2c0948115005e0d84773827f0dde07ac250849b17563b8a0f5c27f0dde3b9c6048ecb06c2301c768812b025200bc6438c850bd615f41e18edd03d62f2e0e580c5022a00c419c86a9032b065424884e1242e3b7a2f5c5eb1dcd2eae76f8d37067207aa5a8d21708ba13fc27a47bd97963b7213fcee718123b2c0e58c071da2019c043812b025203146438c85150212342458edd1dbe0f0c38941eb9da609fc9508278819316642d08620818b3b9c08a80c9093e128424d8edd1dc63b7c59380c51d92133c13b913b03d503160628c87190a04ac18f831b1db22eac3de4b27884634ea1a2cd131d91032606282b3005e032413f8ed3057a2c9a064c0290566008c0628031003600bc6438c8505fe032412f859716a103260188335018a0acc08a8cef025612f476492171d963b7c2f5857d0b3e3b7409185251dc503161598ee70bce3b4415d8ed3056600bc13f8ee709363b7c24f8edd076a1284771802305763b4c15b8ed5057e3b6406480c5022a00c400d8029066a0bfc1a28ecb1a6e1bb44078ecf042a1a7401e8d3a861b074c1868ed8983f07440e38ec9183e3b325ffc03317963b9a58dc1d103a631a23dec2bd1da500460e78065181230e43de86b50d72476436e923700223b9c58d8edd091a062c614857d17fd1ef66048c87190a1ef476d87f500ee106c211842d1dba3b942c984149873073c0038003007a48dc76786e723ba4a4c2be818b1871057676c81cf1d9207140ae8ecc9ab310dc3b44d4f8e8612c2604c0ff020630226a2c4371dc134f620e8cb89a7730047164d0da39609fa07ec10101fa30266048ecc9a1703f495c4d058b26097a681c42d01fe123c1b54cf58b1e3b9a203c4cf080d33be9598ee699c303fc1b54b27980a3b62212c4250b022c9a64dc1cf185109ee13d8ed6991708848964c79863218843fa8c6f825612fa636c3b508090a561d98294989b070c6264c6998763b2261ccc391db9313676481c51877) (ReplayFast.packedGroup 6 0x2c464c98ffe817f31b4875409f817e3ccc86e8ffd08d2066c588809e963f070c24686a3023a3ffa58dc1271b320922582c15502da3eb24d3c167087a40ea4d1d255049126764ce841093430144124441180a210424cec8ed0866490a07ec0fd00f1266e02d8bd10af1266647389a1066226744cd89a309ba26624d1c4b5134e144458289a3151a1fec40082090ef61e8c0a2916f1e8214aa582c23b133312b44cc4b0380ae092216ec38505b91fde3fb81c90386073c7eb47f78fee07040e58f868fef1fdc7bf46b18c561ac2578c06f006a097c25e8d9895db347c674487f811e21fa0d6c42303592b96581851315e12b66286850b170123de035804f11ed2a7e56c8a00946b04fc0d94a2f81120ad490d45cb8b962d92272c10d09c928a62a780e48e530234153402384be479416182a6802f005c011806b0e5127b60ca82cf0c21274602f8b2c8e53050c0c042dd838a040416e872903e5273e1b387e924561cd42fd8aec8c3b07a454f457b8c3a15ea4c2c61d05f6273a48ac66b0cfa490c6cc92b705f6495215ec2bf057a4172309c6130c16186430f8d0c91332ab460e488d895a12a45d7479d83821e72182c1c10609101e24a840683ef15640fb4865885a305a387c6070e1d09ae198826a909b123469e46cfa3c61b3a1f3c0391131083626c820c870f0b141c3418f8332063a016c02d07cd0a2e322828a8fc302143f048258c1a18540da85a7093e197c8a3924500f1202e314922c8fe70d645bf47cb8c562b92319c66b03710f9e00c8b62851718cc14540a181420f9a3decb79170e14445c147b98ed2120a084c1091a4d1eae312862b15f51e7607a8b568ec7097c15986a2850b0a1441243f180b20ee423a83f08c2318444c2476197ee4b7a387c60f0c3a1854164470b8a0617641f2847c8e130b5c2f746e58156177480246d18e0247ec0a346bd8ab21712354c9ed21f11a8694983368d2f153c95a87b90b45197612d82308bd7081428285ea82bb0cbc0ae45eb89b61e722f0c6910a0a1502290c5dd1af90bd631792da8477170448a41318b7a3b1a009c21500ce0a2402180850e1e004c36187090d32148411d82f5026231922e7cb49026a269a2d9c05d07e515ee1928327059e0d122afc56b0b8d13ae3148d94899b18ac3e986630f361ccc4e8855e895f0774291447b86ce4942231cf4f200e3c1c7c8905908d220821fcc42707f110ae2468762884b070c0f7433f87ca15ea117c7370c9608bc19f43c79dd23ee21cac395078e28d2209c093050a2c021fec3c122790fe6236855b16d10f3e01780331f1e202c1f943c7945e0e541e88a28872b1784517436f80b2325a1b5c48709fe485c23f430f89264522131c2631cd10c3602a80b285930f0420a42ab955a30ba005c5b3001509fe1e3846084f718ac88d426b89ba190432e426782a20bdc737425186ba06da127c09109324662014c0291e323c1c1418f10847b0d4c1d342278cfe0e9a0cac6110c3e0c920aec69106b636820a6c44b1c4e13aa07ec3cf0e4d03962ed857881c7077c29140d58bba1eaa066c2d3233d01d623a919a80e30d6c1d44029805241f4143904a80530a241429044802319c4582400b895e11ea002c00302160a5c8c940038016000c0728ed080073b5c5fd8ec9180238b400180f1000a3b3c01e87f31d95001600282bf1db20adc76a8393057630b2005ced5000a0ae476c82b7180a3b42002c005019a2fec764800301e23004716800b237e3b42005c48d1dba123c7718ee70b3e01d2002c0051da23014005400597f63b2401487bd00223b545fd8ec9000603c406d8c011c5a018c3b2921b2346223435a923b000a01f4128841b07fa15f420b8edc80532fec764800301e2300471680c3237d00465fd8ec9000603c46008e2d02223b340e191be80173b640058ed108562fec76481cf000603c46008e2d00c61d9435a8011126a3b6a008cbfb1d92073c6008e2d00c6000c07887650d6a036c06a80d30052321c64280e502263b5c184831300223b3c01e8c1906d63b74216826680230884612400b97f63b2476c81cf000603c460092cf1c59000e0718edd0016000c24e8c1f1dc5000e0718edd00e200447688cef00061ad48e3836f1da6023c113400381c63b746008e2d000603f449a807d1db6106c62e400b829a038c76e800300223b4415b8c011c5a03f40ae8edb007e10a41b5800b011609fa0aec1951da6023c0a680e31dba01c400180111da20adc6008e2d01fa018c67783b702ba486c0458edf092e089e07782cd1dcd05760718edd02ba44f407182ab1db906560a680e31dba000c0088ed1056e300471680fd00c60224354921b0afa1ae449a8edb076e05742098ee682bb3004716800300223b4420d85ea829b3b840a6848f1dc505360718edd10ae3b6c6008e2d019a038c76e800300223b4424584291dbe118c38940e387f2000c0088ed1056e300471680fd19de09ac211848d1dce1a5c2be80e31da6023c16680ef00da3b240a6880500c6486c1b5923b049d05360e78ed903a20652071c0111da2086c6008e2d0846000c0088ed1056e03f46134011980238b40a682c91da60044071414d80060b540a68c111dc9053667a814d1dba000c677825f044e49fa0a6c5930729000e6008e2d1daa109476a814d00e233bc00182ab1649000e76b8c091daa)) (q (ReplayFast.packedGroup 6 0x405c0b78d111eb9052e0e884cf0296101a0a2c08501163be208ac4f109322aba07ed0d708da3cd2003c007022a05b418f8051044203f447790c4825702240438fe8800f04540b6815b028a001c110812b154e0b420f6cff52166408479381c903d90c7e0b7811483db01140cd8808822b056c0a28007044207b412f8aa701b204542cd817905a108761aa8348822b08840f688ef23ca014412f824901da03a406f8aa7004e056c0a2800717c201ac18f82d102e61edc30a8d85043a045485190d3210a438c81e81cf011204041c287630fbe1254293852321dd0c7e11081ed004e056c26488ef154e479485190d31ef64214871848d020a073c08b80890ec50bee36f875307b50b76044808501163c320f6c22100a246dc095415b800e08840ad81ed02460884028806b04be053c12480df1b0a1eda0f6c15b03da08844778aa7000e0b440bc8fcc85a32d643db41ed8256056e0f6815b00fe166c11088ef1f99056e168822103da097c07680e901be23bc553802700fe166c2d5805117c201ac0ad8311063e0c643f1814f049236142e1817f0a4a1d2416e828b0c8e1f5c87d878506da0bec25a84b916810db65a98b9d16950bee26a87c710a90b7629385cb21dd0b4611081ed04be03b407480df154e009c03f859b0b5601445f0806b0492170c2b382d102b60c4418f83190fc605fc292853f0e922d7c8138b6085a307b4028822104be0acc553802700fe166c168824305023e8416e8fb285a307b411088ef1f5e05cc7c541ed80a203f20bfc65f0c4204b625e84bb006904ae003822102470144124854f0f6d04367dd8eed1f0a3cec7e786c71f8d03f611091b6813f3ba41e3846d1dd5001e110843f013e001c4778027087a0b42003c12b087e027c010843d0866106c110805100d60974189841107c215c41f2925512a20bec1218007053e0a6c239813f032e0454028831304ba190c2be80fd064a05cc3fb924f021a04b43768701024640448128cbf1fb504b690c91fb0fd648dc7e2410d8fee043409187010dfa47ec91b8fb11f323e0c34f8cbe8247040c0f78529153a07b2086c5ed202903f6185817f03ae080c665400788b610fc208806b0442027c010807f0256190c028843306260f8492a89510486045412e857107ca0bec2be800702e60c9464680fd055a1ffc19a85ed1f3a42347f5908f0246424a07ec80f070d001e22d8051044201ac21e843f013e0084095864308660c4c20883e124aa2544121828104ba15c41f282fb0b2e09ac20d8be1146a001c47b8e37021a0c2c95382ac813b26ec8b889b4800f2aac2be86170cbe01e488e836d01fa04b41b0812f0a8e001c2558a6514a63a945244007916601e41b0865f0aaa15a41b886df0dce0fd43619293000e02746548407196515a665d8cda8aab2b7c5d38baf176e1cac5cd45478a8e383c2aa8469195d15564d989b51be626da2a3c9d9137a274c4e5844b206d116e21f84110c8610cc34b8051044201ac21e843f013e008403f812b0c8610cc189841107c2254412183590ce619fc1ae859717c219ac47b845b02e615041858355122a12cc1e58f891409116e192817f191a14dc0eb821087eb1b9c94984051c010dc64c98d1c86270884476824885a317b4851412b887e027c010822100a201ac124814f24a9033e36881ec817f27bc16c8a1c813f0144110824906260b4411088ef0b2e15f42ce83f508b6106c219809f017e033c246805117c201ac1f0857107ca04ac0479287130a2bc463c8f3b1f8e3e8c7c28c6d020a1d6c36183711dda0a6c0264371808206748a7412b862604ac0708584825715c41f08313044223bc2cb83f508b610cc05f80cf00a22f84035898524aa0dc418d812b00f2271a1b8c3e111de15f4168848d00d2106c67f8fc71f463e6c578808b18da041415a8f852432486c0df837111b10c4e05f8051044201ac189825f01be092492a814f1fa1116e38683b904420144189825f01da09241f2845c85f70bec24d923c87eb10f405f83f52076056c7e543f5813e477418981e3021b0144110824907c20b0c417832d1c6e053c89c85e6819f3f0418890bc817f10f4219822100a201ac05f802723ca097c55388ef01be092492a811521ce033c91b81cf21a1033e24691fb00ca428484190d1020a326a05fc0cf087a106c035857d04ba0fd422d86e7252602fc203903b21da0434127445b887a2c421fac43d0866438217dc0910936116c4c28af0819f027c21e8433083601445f0806b019e4a1c8f283130b2e3de40a386e7252643842be808f017e101c1dc89c7121243b2067c41b086610f417d91c1062615f408181c303c6051404f805100d610441f083e502fe0c2c7bc8117028e1b9c94983f5019e126c32f845a87eb02fc84090cd21ba122c43740bf891a02fa189c64308660144476899d0b46055c2ee855507e90bee219843d0206070c0f18145013e014403580ed059e151c7bc80cf022e43ac870908321a2124443740cf84422ad417d8be1049205fc2b483e50626188425e919a813f027c4d38b05087a10cc87081150386040c17d8051044212340678e211635033e8f2889b0ec5027e03582210b0601444d1809f010605b458289a7087a10cc0818b1f2179027e06f91c10afa023458289a7087a10cc20d80cf164e027c596c28112f12c9e05f875f0b22) (ReplayFast.packedGroup 6 0x10363218aa9088e1d042068643065631bc1e1437f8bbe492a1bec37d06fe03ba272c3b7166513561548b0305590dbe23e836f090513262dc8a6a892b017c222446ba2e22bda231c5b50f9108f61b9823c88b713641e3441184b62d0a1ccc5110731101e0a7803488070dec07741ed83da2d9a1fcc5030a810fd63de850d0a262dea1ecc35d079f02bc28381b880e31a441058070878f082c2f0439f8c4e48121c3c78d09d90dc667c83a686db0db423484671e3d0db6856846d1e450d96165832683e30d740f8433b86760aa207ec9af0d5226aa00ac01501f90d8e00a887e82ff00540bf424f802a093a18fc015079d033600a80cc8637005454b4315802a271a189c0151b090bfe00a8ba885bb005446e4201802a0802168c01515690b2e00a8950851b005417f4289802a49aa13ac0151649092600a8d22848f00546994239802a3232077c01501dd00d600a8034845b112c1c042078a4207da0fdcb7d0c6e3bfc56a417d826a05f20fac5dd1d4507c62ee80af055d07b62558b6e83a32dd40fd8b90825b0d5c0dd406b802a31646cd8273025900960888e3a802f096c1164015802a01ac197806b002e00920c6c3b107b1047e348835b244901ae03588f0823739f42948eae80d70094035832d002902f60fa80bd03e1005e26d801680df0d5c975406da38e1ad40734061891a100a00ac015023e0cc443588630c6a2e5200ac0150c8601842df92b680c3218408f833110d601842da918910e1018600a811f06623a7c427806f00da01841b08919176a0bbc17b85ab0b7e201443588431092218442c836306ca18dc2b086470d5a435411a82390fb20b6c43391ab04ea151483983b309161f3408d91d2802b0054429415b86ba02bc2ee82b082ab0d742ed839e823f009408f806b89b2005e036806b002e060a08fc1551c9204bc08f8ea1111238c4472415580da01bc190836103c6213c08f8ea1002a1d1c4744017840a005a08fc06f00da18445de9107059504362a187ac81a7081c14640c980ba275a060c4ad09562c5a04ac553044215d2027c9e713f100a623992470a060eaa008c029000e03042648bef1a020974008810f0e620b9c04083831d8e0a040278157012a058c0ba913d092e12740f6810c813f2bf45728af8812b13242cf90f0802300a400380c109922fbc0088175116a055c86140118b3e0254393825b005216642d08007018213245f7801102de034c45a81571bad004604a8d010052030426480070636004404f90951e4e3d8c7d690210512344204fc76908c5004618d859f17de055c4e087690cde19cc008847f05620ba4794809f208e3d2c8018f8d0826344204fc24707f240640cf8f5e812b3404014859f000e03042648bef019205543b4913d08fe036c2448081009e06344e088b50cde19cc008816305620ba416e87f703a227844ef8629013e1fbc0ad8781023e1a8c124824701ee02540014249820a411a0e8cad11082091c4cc8be72005063600380c10992167c0148bef02ae4322069c04f11ee034c0404155800e03042648bef005205d445a81570b3e4322064cbef1d8e06340ab817521e100a60bc816102e605b419683310192340400380c109922fbc3988157054e00a46808769227a127423185391d12279c53d40c9819218240aa82e90cfe19cc33e8d7d1c650556064830b02a9055e0ab85b50e0d055e2f18a2a82ab38cc30f834a81931da40aa830b00f20c2406441559a0205e40b9816d000e03042648bef0cea19e433b81bd02ae07441579147090e055444882471abd0746680832d05d219e433a80070e620ac20abc6770ed213e20aaccc719a2000c667846b1981048e1418f0281970fcc1f785d925a90306029843301020edc21980c0800f014411080070102036406d91c10196132462e81228197001c02880810196036c2c240fd863205fc63c40cb819603f40b6816f217103f606580071a0203f479881791e4103f6065800709ca40d4065815500a2001c680808101b247041898c8b1eea03f441040cb80a2001c04080d923820c4c645815500a2001c04080d9238215f42728d010196055c19b875f0b2207440b6816f1e49074600181471e01055e06580071a023cac0bc8f1e81970884003805109ca020407880d9238215f40658155091a01ac06983130b16190c5f0808502ae09240b7817905a23d0c08b86a3039e0744811902b062a05fc36542d1891a070c35181171ebd0926246902903861a8c08b8f6902da42ba0abc337063e1d6c2ac86c302ae0a04674415580a2001c04080d923820884189815505a215f468082490ab215bc7778fbd063f11b4022841d07620cdc4b483da85a30c440b190c482ab2cb40aa8fbf02f23e9a0aac0070eba1394680831b02aa0c440b187491ede3cc48659031033e2d52065c0070eba139468080cb12f20a041688fc30636058c86582b921390b4679a90e3206a34440b78f74819725e40658051000e020406c91c104420c4c2be84e505a20c7c81e816f04923d1c2b78117205e0db491b431f800e3404028808104420a0406c91c10afa0c7c0b6816f21890c7e124856f063e34440a38f2f06db1a84373431f80063dac576833685a3001c3ae82d11f4a0c4484b42d185720b440b181791f5d0b467e6831b21a5056e0ad82b5210a3c4c809816f1a223d620add0a31e36))) (q (q (ReplayFast.packedGroup 6 0x1dec3c487a322de134c2958049028e0ffc17d47858ed2461423e47498c5e1d22149c29304891d8e2c691968ebf122c23387e48e97022491a45b181da25fa00dc01b0b611d262ec91008e8f18ac4af46598b7a19623a0c2d913d1178613985e08257146c0da82ab0256436c7be9001210e41dc024811900ce086c83f45c38b863b1a385c65f09fe07d212ecaa10e1617641f2825d22551cae28492688e53170c135436580a2058c1b244198a0e106238ac3e307d60b2a389c6290c562b9a383c2d109051bb609a8a448dbf2a6409a898a8bfb0de48d3439f9f1217f41cf46d18a2218ec7608d4b245514fe320862d0a7e0c82367c66f0cfa0eb22b1c6270ac51b2e31d851306510dce31386c6847b0bdc1b98a21047913c62788bd48d8f18f428883288d5b2f141eb8bf0844f19c411346a9811e023415644078c860b2c554832504b6101a351c08f0e511a86021869781ea327a2ccc59917d516a62d484350b49197663987d519591926294804e8c8f00cc72e45e18aae17820bfcd4902fd06b624681ac8c8b17346eb45bb9a9637222b0c35b0b750a7e1ae8560813f0a7c04f45cf8b9e2b32115c0ed045518de1ad832d164518ce1318a728af7186c30a857a85170a2c324439380f20e4c05b412181a204843b346258716266a2f0c2f90cb9177e55980788b9710ec26f429fa3ca096419d405780ae0a7a2b1c3d712810f4e2b187d08163007405841d187a607422dfc96f1072230c4408905117a2522023c015008d025e04b8c468b77197c96043d387a62f941e883d5177d0f4e1e983d517450e8633883a110190aae55682ab1132142c60545b983821b322dac807257616422d8c03107e5168625684a9146516762ce8a268b23164421384291d8916762888a2c8b2f165c74843f587ea1d622c0d06f0b0242fa2ccc7690ad1165e21190648b2343642168eb68b17167c8cb4585899e104a2c1c46d17b515de1498c1a87eb0fd43de8ad91719000e01d8039000515d638a841d0e3115a62b4874a8ae316f49294569a1ca31220b3c16723f9157631487d30f360f542ae85fd1f11159e7438e751d09158632f850105e9155668082b08aa7340474842ed85de0bb2235cd0119e60ac20f8c44b08dd00960ad802503e1118e1578e9b056110ae68a82d101a90d660da90c480d7490403542078a0e081a069c35901a50a160798284863f00ac18f439988360e62209c0fb0855005e2ab8016825b1404096440d806229e2200c6690c6506062a88180828b021c0a243fd80c6468a1f4c06317710f8616a8412863f007418f43c3820230aa1ccc42d13050dfe045840086330b6493a43158416141440642ed84c20d3a14fc29f05d9083e26c8691041d0c2625a854685d312dc907425d8e2627520d4c16b02e20e9a0d2c35d05e906061f18ab0813f479404f417f840206f20a5c54f256a0edc59e41098a0a1a448a940958bb644fa00ac0150b6245c45254015812a005207ed2d50cf619bc5f78541063214f200ac4630b564b542ec854f11be005408484d90296078c10280fd224635ac51c8a4713e206944c4414ba5aa19ec3378540821337b42dd8c811459005600a828b0b6229bc53083991495027e12f82c30551005623180150042027c1f483e105960f2c2a786430c5e16ac08484330ace4ad42ba825b0cce05fc18a84b3035104262318015013e0fa401083e10596042404a862f0b56190c95a854f0b4a20941e1840f0042475c92292ab02fe1032084c02108c6005404f83e907c20b2c1e58aa10a9e190c31785ab04b6097401a817f029e052c3a08447062a0e2c20784b312aa0604100832d061604243e192a705d2237c2b8414b802a027c217814a85d308cc3e58f8915d1052e12d8463002a027c1f483e1004200d4317854f0c860b2c0bf851b0afa053c20d814b062a12cc1e581a98c4a1e947c487fb06fe291a07ed1231401027e2d584630a9e15dc04ac23308d5005632284df012a118c2d5854f11be09042ed8573124e190c3178021013e0f8c1db8553256a0d7400387410736005418482e9030606a4101869305e9027e32284df08c616ac2a780950bb615cc1e588df048208cc6f689270c8618bc0108b3d006a0fbc165800702fe15843a0832d062a0e2c34984b3223225540f1821107fa201c04f80fd0aaa399c5bb431990ae1a5a04ac0951bda08cc3e542e986120c640c0409588c602542ec867b0c8619142d58bef0796160c07680db05ce2e2c8ea82e900660eec1dc83b704f2137c34b880715e613cc2b48a8e85d3008423180950cce16ac5f786430a9e2cf4322858301b62e2c2c28d99096617648ea80ed05ce0f2c32284df05d215c22c2c30906320b2c02e84df0301160e23185ab17de190c2c183b711da4ad412e85e68b07153c3218b3d227a09744234571a2462bcc7c48a9a812b118c2d592d50a9e15cc02f86430486460c04a8b3c8ad33e247fc8afe8acf10cc00392b48ac3053c19380070e820e2c0c0446ba2461f2c23545559b2622b43ec8dbb0bbd052e369871902961d622a9c05f0a9e190c31780210b563e3c1f78da509be0edc95a80070e8236643f3801506120602108c0db01d6084204fc09f07ea1e847a98b768a8f04d42754543a3ca4704154453f832a0d1229cc91f147d149606b8bd88a43034436744f19b861fea191ca7f0645) (ReplayFast.packedGroup 6 0x461c0c680550756049626c876880ab069c0758055031a0edc2178bd1230a049406541a7823a0604075830d0a06461c0c6816f1d2235cc6ba92270536069c151905f20ba41ac29a8105091e402407981d920c610b44e8906c831b04740b78e910a4e41940938597091a03fc0c68465096207b43b941a78a5a14bc151418d81e6418c07f80eb023a149c0c08d2717323c241dc83e720ce1afc2348d4e824f136408e40f381d604742938127126a37043f240eb823a149c0cb80eb1e12069c8048fdd038203cc831810303de1c0435c8935051503ce0758f09034e40247ee81c1032e0474293810303de1c0435c80f3031a3a442cb85ac81e706040798c031d2103ce0758f09034e40247ee81c1023a149c0cb810303de1c0435c80f30b59054e232847502a612c2079c3b701d63c2402a808d083610b483689d1024a0ce401a40eb823a14142938093061e418c0c68e9101d6402410c841b01e6165c33783b70f722e62142d05d050a417a079c5050a8249b442b859681d706340cb8fdd01d62c5474880f30d821ad48a883e720ce106c3b48596861f41a40b7819719ba3a42152c2a501350bbe1f380f319b10a2e0c68e90823b0474834421987ce1aec381879d1fb907ae08181eb0ee505ae837823920c104760b78e9102d640240ac8f93023a3f7420d87f10b5907b674881eb8d7201f2095c2b303da03ba093c18108ca11b41868f08823b41a408e816b20110476834812702b23e4c0e187ed02de3a4408e9063061e24d435a86dd025607ac5e9412ba0c624d435b86c31e1204ac832818b966641ba093d069023a418c18781971fba021c0e0816f020606047488063007e24d45e486b50d760e0c38181ef094a1d9415982d705d6417a08ed069023a05ac80481591f2605bc74884df024e419420984cf20d6062c2d983bb077234b44ac41ed894241ba0c5c4df071616f4145411d82de3a440b5900901f605647c984df024e4194034805d079604bc6b98d7517320ebc1dc9067011612442cb8413099e1344265906b03da131c3bc915d071618d4327903f073600f42ca82ef0d6a1adc40591d90e9e08640c586990a9204742748452871741b42f6905f239241ba145c1b520dd049e02e8d731aea26541d48bd1230a153c1c5863f1e7d04960938125076e35cc6ba828a875301741db83ef132a141c5ae813f00ba0edc01a906900ba265419c89d1230a137c31f814a86730c7c094906e86471da4833430f885205bc74842fb82ea41a216ec2bd1a050ad621790688517162420a4255886e41a20ffc15f1f250786247906f05ba41aa0ecc063038e123c51786b90b5907569408ce8831b05bc834418199f641ba0a9c48b20cd04ae1f386b70ea61ad48ec803908da213468d8851031904862f6905e81d7054c7c940d5a512070c068c1631f25031e66b8cd50d0102e6317841880f3093c06a407586ce0bea018c6150bd200942ed80310302237c2b983e500ea489c68086f10bda1a6a03ac66b00ea02045e180d9018e0ab203ac65f00ea485c24d876680eb01e4290830b016d00c633485db006201d42b7829b090d01d633080311c663424335865f0c32185430686170bb6199c1f283e308d61b3403a82b101a23a3c3b340758cc238cc3748067011e197c2328075014e0a5c03c87210de2122c08282b70ece102411c87190eb20ed418781cd165500c630a85e90cd6197c01285db00620abc05c83c900ea33cc09040318cd2176c2b784870062029c01292270bb619a42b78485050211f40ea80eb1a022a849308b1881d7197c8a3921508921b3437586f1105604143748767091a086c24d80cd0d920ce40e5828e8063029c01886190c1a176c07581d90256001c19141d9804a489c2ed8031014e0a04075865f0cd215bc23e91470892075490a8b190de21b3437586c90d4e20ac3748339091a1c720eac70d000e1d9a075c6690ade11f40758726825716e437040eb8cbe0b4c12a40318bb619a42b7865f01d604ac018921708f904ae2ed86690ade1214012866b04820f3c91381d502560dec1d4412b8ade489c0ea83af01d6035c0748669090a342423e8449077e07640ff812b03b60782095c56f244e07fc0df85ab0cbe11942ac82b51a02001c20d872915422f4c145812a856b342441586cd0dd61bc43ac86d3091e1a9c15a924c83ff197c28d41d981ae03a4334866108ca149c1fc853d0b3607745a2882b0de21b2442e85750dc21a9c24683c30edd07560eb81d903aa07fc3068079077e1864192865f02ee05cc3b0844307e90f3e2b786690bb6121a012c35d079e02bc283835d0376176c68a83e30a0e3d1409f87b7048200923dbc35d04060f3a286c44b0d6508be28380af06ba06ea0c3c50d030e08ba397c6290e5d1eb631591ff0bfe3192389c0fb18a9199e31785790cce188231ac56f07d916be3138712821b18d408685ae8f43138428d479b848a08dc6b2478d8c7e2eca11ec6410d1e0cbc11e91668cb318fc32c477b8846000a3a0c74114311af655e8ac28483090411f80348007000c03b45ad81f601f2295ca1d141a0d9c53a44f1856e45d210ac41d0d8a1d5490c83b1066e0f6c2be86bc80270854009897289a70cdc2d683da87ff3aac75784e31cd90bee31586b30f4a1fa43fd87350d16138c59b4209896a18e42888bd509e208243fd87fd1002)) (q (ReplayFast.packedGroup 6 0xb5c83681f302521c0483291fb04ed034602080651e1200a4294804d20ce03cc2a94041805214a4026906701a24194020906301e6095474840d1883603448318041808241a2068c04d20ce0ed401485290206124c23380f309623a443b980b124320182020c41b00ca3c2401485290206071c0c0843d03da1c043b9804103dd02c606880288137058c83440698eae1b6a020c19702a6349a014d06920d6026c020802900ca165c6808f08805301547a8906b00523a4401d80fb00ee1ad436e814720d60194784808d0136419402a8f5100523a4401d80fb00ee1ad40c081dd00d207140b54069811a0134833849100d2022c0c0812b0ec900a6014804103022e2a032c05500ca3d42014c04d20ce026c8328491076a418c01480b10d6e03e42028069011624d40818e9101aa15f415985e520dd00a6831804d20ce026c832849100aa3d44293810308ce03cc2588e910ee21dd436187031a363c24014819702c610947c940f9809a419c04d906509221d6c90c87730162149c0818467096102c6026906700933294058404181f2010402a8f5101f2418c024841b009a419c04d9065076a1244293810308ce03cc2588e910ee6110490c875509a641b207cc41b009a419c04d9065076a124403480551ea2060421e843b1d2241b4081803b00ee00840f686b523b21b742028581047241840e28c2920ba0d8c0ee8fdd1f26046491b4041a0c60134833809b0082110474889350d6a1d3c058c7a108990106831906520da3f74010804d20ce040c02a8f5100920ed424880690116060408c819900823c242f680b120be41bc81f82c704720a54830875119ca1a5482e8213052e09e2058c1810bda417c83782c71499026e0f1804d20ce022c02a8f5110ae418c02483b30206122c233809b083610dc21a8e9120da24d48ad86b50ab61a7c81f85ed1fba417c2bb81190382102c1fe83e904ca417204dc11d093a44f400f805503020204257817a809b01547a880f9201201347848065833e0102026c04d20ca03e4804906900aa3d443b4841b086e3f74748830509c2451a026c0f92012013423280551ea201948318d711fba021c08c81c10332049c09c8125013602440c082b301de077c83082bd0572417c14b80b104f104e602a8f5101f240247ee81990382046404381250136013423b846500ca418c04881811ae234540db8357024e0acc07781df20c20af4134906e824f107424683b100d2040c02487652436474c36a8751243204e41ed8337046a0f4a092c04d00ca418c20e848d01f24024081846520d614a4258877303d648640928e90824307bc059c1991fb9013604d80f9201241a402a8f5102420134832911f0ed2138421b8fdd060a3a42026c0b31d22013423980f900aa0944280845e816712340329063076201a409080b30a1203e4804810300aa3d4402484491ae224d420f86b523b21a7c426863d1fba021c08c81c103321b5c0c8840b0d2a43d425c82f10a961f3a059c0f92012040c0c0906b038e14a409381ef032e02ca093c06520c641a438086b9126a3a440938d5920c9049e03290630e021ae449a8e91243241ac092c0d1109904860329063083610743b4906481f3019483190690122060417d8e9101fe03e40929065092e1da421a906d02be3e4c09080ef037e4782090c09120d20bec0929065092e1da421a815f1f2601948318e91126a1ae40748e9101fe018c0c0812720c2073c09081e104ea30a482e4121824241b2093c2d320dd049683481ff091a41a407c806520c60bec74889350d6a1b7435c80ff00c6060413b906b049e3f7415980870392486a07cc0551ea2045c0ff40eb883a123413b84cf0dce4a4c65c406580aa3d440328f09008206747ee406580ca026e24d906e80cb11d4609404180aa3d4402081191fb9010683480f900aa3d4402080651d22026c8339151106e1b1204dc0651d22061407c80551ea20104049812720ca165c3bd82ef0d6a1adc36e869f237204ec04d9009095603ac835827703fd03ae02a80f90126049c832877b0d7e1d0c24683b901220494075409b80aa3d440c283cb1ff2063c7ee4065830a0f2c02a8f5100a610f40ba900902c63e4c0c5906500ca419c1dc809b03860fec1c8409b81f23f7425580551ea201041524065891a019407c8041010a11a41da809b11921b1436086d923f61a743a7813902920bcc22884cb09a21534405418b830a05d480481631f26070c02a8f5110ae41ac093852920ce11a41c8418580aa3d448318cdd15723a4436291fb20d205d40b19009028f051c7c9412589c204947ee4127885e1da2092c0551ea2067408c86b50d6e1a7c361819100aa3d440ce8181039a072c835906109320a241248284816702cc00f845c820304040c240d1899e0344834411d823a0edc15a818a823b0474959906e823b41a48318527023a14c4835848f024a05d47484125926a03cc35f90670e861f942328ebe823b41a483185272012047474880f3024a419a08ec4370ed20344831906708ce122c04581030a4e01547a8818100ca070c1c88f09011a00a40cb8c55056603bc24f906e81e724d46e0875e81d7126430192a308ca3c2407c84b080ab41a408e818d00aa049c075906300ba0edc4ca8b990a0617643dc40eb824e06340b78e9101e6122c1914055823a0604075830d0a06) (ReplayFast.packedGroup 6 0x27f208ec50100d60d740438085011204540d48ef1158a047477a41a9810e02244b08a09147e36e43148c60829b234449b8367115d034647988a2819f2294479888680d702bc03589610956241a035c06b015e034449e80cf0a2624a2068c08b095623f492d890280d701ac05480af01a2045404380890956241c4548db90e7a200c23d88fa823b12ac4838367115104560438089114a0d0c44340d18a02020c2068631031e12ec883406b8a0202a4057896101a204640358631022a441a08cc96111aa021c0458089141236e439c87b50baa255a068c8d50106021c0458d1909f213dc25e84bb0a12063c4e78a08819f021c47f895712c2053449e40c38e720f7c6bb4005800a06fc05dc4db22cd00160e481cb000a25d449981cb03920014068808b010e251c48d8d410c961e7c3cb86fb070602ec06180850c763a04396821f113a35bc06740d18392072c00289470a1624ca002c1a101a222548b3890d09ba23ac49283330d1e18b40428089129a146c25385110f1623f439d880111e64944458836106a640141d281a9105204d40028f5681a3459c0d084dd06661a3c3168087011602140e687970df61cf40e788f303b204644858e611ade0344802882682330ccc347916709ba07343cb873d11e607641a9864b0f3e021c08c89210b761e3a08cc50b09720ccc347916709ba07343cb873d11e607641a986fb0f221e243be8087011602147308d6f07960474489916d103a23e43cc8118823b18b41d181dd103a047425588e283bb402c56e88310dca24020e7c1cd0f221e243be88931116223c25c850b2016254c0e7889683b307343c887890efa22ac45788a7096e142c80589531172073e32c8912839b021c0458d4121ee242a0e5c1c912ba24f449484b9010e022c27689f90f2e1cf4479823d141107260e481be81a3034447d41c9847a1a3c31681c91156221404380851bc206842b08816839321140e0c08701120d0a0dfc08b011222744b68f65118223cc0d3c9670e7106960e081c71fe506761bc8402826304c44fc419993762cfc0f48bba83234a54158418f806a0a3447a418d816e462c040418b826633f20c3d08d214e0e1480d418198ca0bc450641378ada171a098d25d1411049e25581270a2218ec2d78328824f04c4394812702622a8420d8559026e29b410481b5154204dc5368a8d10061d3430e8aa114da2d1c1968dd90d8d04c625685110c7615fc87e864b178246ac0938131026e0cd40c086bc826304dc288863b24a21fec40091730e6e46ac0c387a3170a2b2425681311586060656d8ad30d1e0ccc385865914ee27f41318ad68263248c0cc925c824f049c6fe8130824f06340938181030b13748b34181824e062c0c6818108f626e459d41818ff6200c3ed874d0c3a2ce2093c197095a049a098c18d032e061409884ad166104c60988180830b063404d8559031e4944401874d030a187459a418f86ce170c59a418d826e026c5d1418b88360dcc09b82091746106c1b982090e522e7a0c2c5c3173d06060c084ad16d62a343fd9173159e2e945b34181895a26a20b5c32f016d059e315827b1322198c16a82330e7a2c2c15441538a0a06920a4c03905dd04060e28100828f0eec1f9413b80ce1d2a092c60f024904e62ab8410825705b40b34129883616d2092c6070af5048626d83c680df04945138a2513ea01bc501862b024e0484516859d0c7604a45088367245504a6347835b06661b42037c127024217ac037411986660462037c12713ea18ac5168a250c7616740378361245504761ab8661040e02e408e412792fa288c512830913e904964738121808e28aa018c665006101b601e806d09e104760fd8b9116e22e4c4738a2501362e2208cc68f23e103ee16c8a1e81f300ac00c92130485035609a872e81a30f4451240cd8aa215e2059ca9f14d502c611b8d50813718ec288862906510256317809480ef0d4c13883750699019609a89cc80c30054326405588624612026c05500c20134329804880ab277402a82d9009245c44f140618e820156024804d22f21932026c015009327bc05f8237009227ec5838663220a264450e874d0e4a1ccc1308a0d22f60f34148830705ee0d840cf834906ae261a024ca69046e13344ff40418cfa19bc1b886ce807703641638a0a805341a4024841b00aa3d440308e91007601040149009009a419c0458181086a10bc836906301fe24d4079846700420ecc8ad86b50ab61d3c81f844d0bda138482f906f0aee147424f80cd20d6418428782dc80930134833806520c601847488429126a03cc35a86b70a4e1d3c024844d15b241aa032c09b008300a4804804102be41a2020c0411f25018601482fb2011010601490091fba010407f82fb1d21010602a8f510052402483481751d22165c01d87f100ed00a60328f09008200a40318552805300a42948103009a419c24981c7011601547a8806101663152030c0d120c6010406a8f9301f2018404dc4e520dd018683280610136165a030c04d20ce0ed435c9219020601547a880610162259474840f9805214a408181c700aa3d44380812081ab0acc01485290206071c0c080d520be41bc07c91fb0e02308207cc0551ea2045c0689063008203e401440d581aa41ba07cc27709ca419206ac0551ea2045c0689063005214a408181c70bda)))) (q (q (q (ReplayFast.packedGroup 6 0x2f6c65a422f8c5a18bc02489fb148a0a0406a865c843f19dc33a8483043218b42558a62843318b451b42098faa2f6c103c46d01a9080628f8cb483ff16c493d862f0c0e181431680ef007607ae41981ea83f7005470f41f38c5e480c17f8244816318bc3168245016107b6317862d0f3507ae0da8e2883c318bc14941df98f601bc52f8c41085237d20eeccdf02663302094c141027e0b0c39881970cf219d4140827d13e6096c21581dd02e2197420d89b102510776302860b064a05646e741d986ce1fe20e7c16f02ea34045f6415385b22dca067ce6b13f101c61ab8507036d00c60188691053e054c0388057019d073624c82e28397140c7a241238b4201ba043cb01010e048c78a41c982f20d92030ca1b00c107160238a6c827b319430084ea8203071415c81010e0604f20e0c23f0bc100c62818031012906fe2568a3e835718bc3124145828a09b2000c00117bd06a60008712834f00041e141a3800214520d0c00119c105a6000838e829b000469c414580021a6209ec001150104b600086a4823b128407140c18182282207dc0fb13e104565ad825e81a317140c285c6819f176c01885de818719643378786815b12a45d8408b952a2792044c1e914f9021e58083e1050e411a042c1911341020e37689fe80d7190417e4069928a18042a3400d825e08ba004c6290cc5001662384691b5500064348001002a30dc73d87ba8003000400480050002003437a877d110e233472c88d08003000441f800d023a02140448d770e461be46a980690c5631d2034c8e713f10036000806b000a204c40c88230c5231d2004c06b000a021c042881900d2221a000c00900d6021c04580850002253441e89211a821e5c37d80c28003003400080ad001228fc49e8087011602146a087970df635bc4fc40018012021c045808901061efc3ca80cf000231c4004808b011238d449f4001801202b408e868d01061efc3ca80cf0eda1f0439e86fb0f6a34240028087011203444698db9000222c447e83550e91034604187bf0f2a1ddc043808b09da17d43f440838012022c04480830baa033e043808b128613bc4964083a2ba30dc0418916815b01ac0458089015a1e4c3da85d5106902b6004806b1052021c04584ef104d003603580ad107a20d40358009001a20a2056c0050012021c0458085015a253447081e9070e12e449b40ad8012021c04580ad1aa61bcc37d915d1b2e30c444a40ad80120014043808b010a221c4698d970f2e1bec034400d8116496a004c0091146002400288e1019e00344b08d530dea24843be813522de24da006c0ad0012231c1aa811d1a120032067c00900d620f2056c06b015a070440a40ad8012021c0428921015a1cec37c80c39ade228a056c00901a101a66b788cc80130024035808b011201a40568835034e030a056c087011602240568d530dee1bcc3da87350baa36e445d40ad800a0452034c009015a01a2061c06b000a021c04488171b722062056c08b011217543e0873d015a001406740ad811602242ea87c10e7a04740438db911ce2822034c005001201ac0438085011220d445d88db1b721cec37c876b13f9002608e806b1a120d54056812d018600244ab800d89fa068474c400980d6022c04485d50f821efc3da86fb0eda05144088001801a0024000808701160214044846f1bce0fdc71a81a309520f74034813c828b047447388fe8187051425580c3103d051625589028187022c0448d530dee1bec3da80c2825b02b41aa800511b6232c002811d1a12022c04280890baa12ac3df88d50eda1a3427e846f05ea234425484d711ae18ec29b85450e5502b6002808b011202b446d85d50f6a0fdc44340ad823a13fc0358d0906aa177474c80ad0c3612ec0a28957125a144431d812c828b022c04485d50eee1acc71a87e906c218a418d85e9122102b61aa80ad0bee17c408e84ff1a12177474c808b0112369c0a240ad815a142408e84ff1a120d542ee8e9900d604b6045808902d249942ea40ad823a13fc0358d0906aa177474c84f3025a05340568169906a255c6a986f321f61a120a6c4ff1a120d5408e85dd1d3202242f885f723fe0516035883512ae35a46a9412d89fe01ac6848355023a177474c808b025a1a0c359883512ae07a488a8d52825b13fc279811d1a120d542ee8e99015a255c288892c815b115c27f808b01121754729877706c20c6c2ee80ad090e0fac2d787e8823b25b404580891b5618ac44e411981de09c488840838c521fa2035c86d000a239c041806b0155020e041850900d6045408c885f10e604743fd884b08f6216a08ec08501121c7c6bb4119810e022443c887711060d0431d887a8187175c2f98662810701ac041826900d6020c04390010496021c7fb8119029a14444394083810e02247f2808301863f8a041c06b0c5a020c3f08d09010e02242948fd3034206aa061c087011219547f04083810e021404488d512c2282443e80c31b7101ae035814500d61f8408e80831d1e01ac04380851df50476035811d06ba141c1ec81bb010e02140b48ef2823b01ac0458085023a0cc4791411d810609fc23083c5220d020e035835d0106021c04280890a020474096814503723bc4139827103521034100814108b244e20d4c50106ba06e422a8200823b047401285af188a021c04488bb0686) (ReplayFast.packedGroup 6 0x123c0e9816918a600f40d0402b807e17b4316862f000600ac6a64049885e36da01fc0110032000c2be862f18f636f46c58d6503da03fc4bd923b01664624227848f0299006600880030c5e18b42e2883318f636f46c58e2903be106c01f87111c2a0064317824525160a04100403f8c5a18bc41985c5000636f415b80ff1b46086c613401980da3592008c0030c5e19e43168675049a00642e2883323ca00fc0088d65055208dc4f5810d13d10046001862f0cf219d41108010807f18bc1408245000636f46b282831b450066033804900ce023c058803f00e60062058c62f0c5a106c2e68a5e80e701cc2c7804703d901ce03786070c0a168c21d8e22803318bc047803f048a01cc03380b10b1e0062058ca5f088a01ba00cc0190afa18bc30386050c5a168c2e6841b1c1603146fc408f80ce164c2cf8e28807f019c01f804998f6163c63f403f80ce00fc703858f1c1500fe03980670afa000c33c8675007e163c52f806f088a01241588d65129600f4073808f1c2900fe039857d0c5e181c302862d0b46173420d80b11bf200fc062c33725261afc07340b1800619e433a80490562252c6b38e17007a039c047c73f031101ce03380031b7a163c6df4067800617b462d842d00de16ac2be8dbf0b3e36bc222844700c603fc00180491a9a219435b86c300ce327401e8d17129636ca033c6bb0e06000c0b8817702ca33246958ce71a36067c255842480c7000c2f68da88093017c5f0403b9aca000c31786790c5a19d4158802b808e08da00dc6790c162c2400186a30cee18245b6862d0cea072c8f780470b7d00660248c670096313a008c4d50489002e11c832a8007006c001862f0c5a1734001800b0032162c01d8010803300ec00186070c0a00640158b3d18f6007c8934019801600ec001862f0c5a465c2e480119c0e31ec680875d0031002e01d80030c5e18b400885c9001631ec02dce1f02f2375a008c02b0076000c31786070c0a18b42d28fdf0022055c63d4011821e020400f80108077000c02d87690cee19d4031803b0f71018e015800300b61da4039806f0c5e18b41f6859109be149c0ab8e1501e637d202dc00300de18bc316805b085a1734703405b8006014e211806e809300fc01e8d548077247423e402b800626c200dc0030c5e18b40ab401980de19dc317867518f610746fa83ed00360c7c02987068007000c00c808f005602346b191ea8007000c1968049007618bc068858f1bb501260248003007618bc06840498076019c05080670afa000c20d804901ae036c07881f30052317c1298d5080930124033806300b619e4001866d074e00ec2be80b103b612242078dcf0c5a172c6978c5f1b8a371c081841e816319e433683a70c0e18140c184350b5204746978c5f1b8e33ac2c28dd280cf0cb4001400199ee34fc6c18de31bfe334c08182bf091a0002031c003009219e433682c524bd016e33b866d0dc5000e02486770cda1b8c01d80030092106c316862f0b8a0134161827d0502163c2d8882f00b6018c2e580b100ce3282058c30b062205c46668d3118c604cc676406798be160c6e240639bc60c2c6e7405b8502018c316836100b6011c65b80670b96388a033c62d00ce1b1435c83e71896319c236819880cf33a46fc40638cee18b433a8465090e172c6568bdb18e5016e16186770cf204a40bf4003807602c4024841b0c5e18b41728281105e1714175827d0afa03c41068525018e07840018c4b18a631dc62b81c700ce123c15d80c4800718bc59480031b0e367c658821b0576338c1f340038c5a000c6d885290b96323c2c18d348007123c4fc8a3f00060824647400380c6071c00181a90faa325415d8c988007065c09a805b198a331c001813b0d69031e05882e505d60834292827d105e0a04024841b018e34946278d61192614a45ed87d513f2081c51f40c781620bac078862d007618bc2e2857d0b6220bc20d86070c0a031c2f385a8818f31cc1298d828163011c162862d0cf2182c160834905aa188c50e852b223501260249267058a0b0c302860b195502862208dce80930e5c1ce86050c1628846e7403b883619dc31786790c5a19d401d80490292036c0878111021608342238445079602c414080c7043e304c522883313f60ee4050872f01aa04e490b8d0f025e066c6908462816318bc3168245046e02c46278d2502e205940ee40c78cee19e4336867518f6350c65a8dd70faa05c40cf80c6829307fc0a481ff009200ec20d86770c5e181c302862d0c1220cc2be85a71fbe062c24d84a1041e13cc1558e111c061fac3ad92930ea61afc0ce8d61000e12545f0419d90ca0a5463b8df1087a38720c5c1ff0316012620d86770cf219b433a80151bae07ec0bc81770091062e33c866d065a02c417082ff033a07f41d34149865a375a01dc41b0cee19e43368675007600546eb8e1f02ee10dc024c17102ca350c63d818b018d00ee01d862f0c5a103c0f5403b8092052401d419b8c5a261a01dc03b05be03bc1bd81fd0cf219b492f403b8c5e181c302862d25ae09bc17381ed007620ca0a4c41b0c5e18b406b80db021e044408582e103e608dc6278d251926052475f821908d2356a0a4cc9308ca05240cd8d068093106c317862d0cea16c40ff810f0216083410f8ebf077e11941b583cb1a520124117828118f6)) (q (ReplayFast.packedGroup 6 0x36006925c800300041a240c58002158205cc00106dd02c6000893a815b000416440a180021622047c0010211022e000831c81130004686407f80021b9203ec00101b901ee000839a80e700046be406d800244fa033c0010451018e00083c080c30004151405b80021fd2024c0010d0100fe0008620807b13fc001403784160f6200cc56900dd000e0018019007a00dc024835b0d1e016c05c832f007e047c0ae831502aa17f202dc003006e080c0018019007a00dc024832f0d1e0d6c1d383ad00b6141c0fa915519f1016e02d803d015a01ba02dc019007a00dc76385ab00de157451e4049865e1a3c8b3835b02d61aac0ba918d074d00fe446806e806f00dc50b403d806e00640c28a16806f27dc01b8019007a16ac2db826b00dd00f600c8037000600fc16a82d9099a08cc51e89e50aba056c0378a3104d6170401e403f806e1f6c5c7403d8ac6295a01dc36702cd00de01b8a55007601bc3948018807712b4529403791ce0062015c35703f206e200dc4a900dd000e023801b1392000c5eb81930a8d000e023800311ce2bea00dc8e7000500561ea806e8007297401580150006006c589899f024e2d2a00ac02b003600dc4c68015157d00de00d802b1302297431581e903b2281a015c9f90036282417889c5128a28fa00dc98114ba000c00d89f700562a1495283610c56000c8c0863b169500ae00d82f700562a94950802b13ee29741b08c0d127218ac3d287f90d6609ec8c087fb03ce079416b863b0d16124c0d1402b93ee18ac17b803700563d3201bc1e9169e000c045402b86c24a8200dc003003627e456380890c522b8a00dc62b003602240348a3e8037000c0348a128007000c00cc7ab00c2296a001c23d11ce000c4c68abf13f20056577812714b9000e473823d000600444e28a0902fa2fca008c185001712b40374003830a06fc0374001800200dc71140018022006400d816102f2002c0008439087e37fc0158cf71bde387408b80ea8003000402d8010800316ac0088019000218bc122816d02e6001c00d80150c0e18143168833148a27ec2d38433000600ec706819b026a00aa001c0030cea18bc0008011048a19e40288d0f032219dc23e803d08e5002e00880190cea19e4000862f048a01446878003032205840839203000e1814305800a807b004400c81730cf205b4462403b8022000400386050c0e3afc2d34001803200440bc803b002a00f444f812f0036006400880030c5e19e431686751abe387c21c843f1bfe37bc11b82b10552041c0b98161059a34fc67b81c3022e03ac70e82390002163c2a1403b800617b46db402b8076004200dc011000619e433a802b0aaa006a015c9ad0021006e008801902f2357c00a862f0c5a08da00ac019002205cc01584a1000619e400a80f900361f7200ac02b007a04bc01f8019065a004403f81790a1200542278239119e173c0018de31b6e0e1469f403f80561424317806f007e22b4264403f80320044001862f0c5a188c0bc8db71c3e172468089ad0afa163c6568d5f0026360a01ec037007a006201bc037003100ae00c8011005600ee0bc803c805700fc00886770cf204bc0de8d01003200440bc841b007e065c01580030c5e00ec6db8d3f1c3a04140e3848f1b6228fc0f786fd0e0a1d0c25883d7129e308c0d388b6807f00640088179003200ac001803d1b6e34fc70e8105091e36c451f89f9026a20b44e98101116d00f6669816d002100ee00880031b6e37bc21f85ed1c3d00de0bc80108057006400886770cda05e429d4019802218bc00c806f0056109c2108dc51256371a015c0190c5e18b432240198022018c0508dd680230044001862f0c5a00642be802b006e316c6c88d6d01fe3a348e386b500fa106c2f185cd1b7900de0158019002200ec01e80ff007e01bc2f68675000619e4317824509aa084c00e82ad0c8e2ca42be807d0d6a471c4b98036807f18bc316841b0b9a0e6201ec02b0cea000c33c862f0076091426a8213055a18b400c857d0022314c2f6897318f631fc38b85cd0b1a4a4c20d803c806f106c6c5857d006e35e449a86b523b20cdc6bd858d1b1900de31789d112962f746bd8d7f015e06240a19293198a1afc4b2402b80564a2c1118d0f00be00dc317824505020064008862d007e012461f8c670bda33a42368c7b18fe08542c68c6a809315f42f680491bea35e46fc81ad0b1a37aa024c57d126a1ad435b91d90d860cdc6748cb5196e1634653403f8006316c64e8dad03aa24d2015c0190022000c31786070c0a18b401d8c5b1a9a35b401f85a7005636f414081570bc601ec2ad80491b5900fe001803b1a9a00446b68c5b01fe18b400c857d0c5e173420d8252807718b400880190afa000c31786790cea019c01d8c530bda25ec63d8c7f0e2e173401f858d2526106c158803d98d61fac19b8be280770064316801100ce15f4001862f0cf219d407f803b0bda362c6c685cd007e163420d82b11af6165435a91d903120cdc6bf894b1af100ee00c862d00ce00f42be862f12f6471c35a80e70836178c05885cd007624d448e8df480cf15f40088c4f1a8e06b42f68d571aca16346b3403f803215f4317862d0b9a106c0088003007e316c6a68d6d01fe094a01fc5ab0afa00fc6278d471ace06b42c68d56807f0414317862d046e02cc8c4844f0572) (ReplayFast.packedGroup 6 0x4cc04c8aab01ae018400680f500761fa487d877700ee0d9c3d3850d0d1601e622480ae80ef01dc07f406181ae025431580d300f201841ab80910131034e04a82d904f60d9c07f409185ee198c3d287d30d5e1d3404887fb0f6a16ac1e68233179a078c07e81c4812b02540a1813b06321d34004400d9556034c070800d01b9038604c80d301ae04cc0a980ea81a7025407f409393f22aac07381e90125032e26192090261031e0c0839e80d7031c0df83fe80430ffc02990bb1fe2138c85b401786620084758801701a642f200bc9c10ce219bc198806b1d8e1da40df90b31a520edc8c280e1002d00864e086710cde0cc40358ec70042034c0de8ea90ed206b47538d29076e461400bc49f002e03bc2418059059644e420380cb04564a2c1a78ab681df328c3c383ec81a707040298eb0819301bc0df8ea88057044408e810b22dd000e099800302fa026417b85450c4e0d54140833501ba1f4c3f487a50fa20e0448787b521f61d148ab8261031208742fd863b06c20c0450a816d0d1609ec1c4821709260b6c015400381ba000c0a68099018a18ac3d287fb0fd21ddc3e891570f8a1ecc17b8355026a251435880d514ce22842ff85fb0466012c1e5818914524af4094816b038a16ac92b85870e120ecc0a240b184c21eb2057c509034d02ae0608e95019d028e0808135021100ee0c88aab0fd24574055803b015e00ec55580ab012a06440848a1302220d9c05140af85d2026201dcaab0cc61d343f48735012a141c0ae810d02ae04844c882f10cfe19ec19e927500760a0c0b040a3a45617e405140ab8a0a045c0c840a3a226026204ac35705ee0d2c1b08f65018a18a403b917b01ad024616c874d0e4a0242049c10513f23b040b3409189ce43ca03cc00303ee05f203bc00301d501ce001822480c3000c055402b838e0a3a001d2a50056072c0158205005614141ab81b904a204bc03080930122000c0be82f7069e026413085450ba61eec3df877d0eda13140f8816480c300ac2828251025e0d84001809102fa05dc17b834f0132098423880610f7618ec3be920d02d101863d88176800700ac2828357000647b2016c63b01e1000e0158031005a14141ab80a90146000c0ce806103360252030c02b0a0a00c401680a900060674051837c800701840018199031d00ae1ab807700e61774057807f0d260e84354802a80e73d9403b819106ae1a4c0398079069a0d2c14e861f0372068c0e6800280f301dc0c8813306ae19841b08cc304e60a741a381b90376075c05881d10346148c0cc819300f102c604c8449221a071432180b1161a11740308079828244e203bc07700fe1edc3494077826602440be809900ee08b40aa4077813202440be85450c4e2fa40ad8be9097218ec0c187fb23561f3417685d28057141c057802b07b201dc069807901de067c0e8409181223d9404c802506ae03742ed8171089618ac3e887e922ae1ddc2e8910b0bfe09841808233069a49dc19d40919eca00b41ab86610322024417a86930336067429981b901460462048c19106ae074403080030122186c1e285db031e0904064857883a306440d341cb840a0f6209cc0c5027203c404d8132831745340784171824205940c5815a8217041409a80f8810702ec08580830299042e097820b0a0a0d6c0db4041875a012408582a1008103f632180fc822f05c408b850b0239072613090c680df107403741c1884201ba0dfc42900dd06f6216806e835b109c03741a989c212fa001c4f50005069e27b8002834713e400141a189f6000a0cfc4550005067628b80028337146400141998976000a0c9c4bd000506462808002813f070404f418d8b3201ba0c5c6290d95054e0a983670be217ec8e6418999e2174a0c1cbd5024106062db806e82ff406c32b9030809f27e4504804f1321011e023893082fb011c5344083808e020a0bcc047030105de02386ac82e7011c36f40bf808e02fa0b8c04717f905b6023892e82d7011c4b84169808e2f3a0b3c04715e905960238ba282c3011c549415d808e2b820adc0471759055e0238b3e82ab011c5dd414d808e261a0a4c0471595050e0238ac08277011c5754139808e298a099c04714e904ae0238aba8253011c5b24121808e2f1208fc047165d04760238c0a822f011c6174111808e2fc2086c047163904260238b20820f011c45f4105808e2c3a081c04713490406023899681ff011c50640f9808e276a07ac047146d03ce0238aa281e3011c52740eb808e27ba073c047131d037602389fe81af011c50e40cd808e270a062c047148902f602389be801b1f448ab800c8133011c5384095972e03ba042c5d907c60332036c007039101865d08002807f198417b803e808734043ae808480730314001403787a201ba007c6650c6e0b7c32f800306b6080c01c80af008600dc00792bf0ecd010e1ad82030cd206dc0b6816f1ba100e633481b8806f197c4b183928063048422d8031006e00e402381d0807300c422d803707da1a44090820b0a0a149c140835b032e0e0c0ab85cd205a37dc05e806d0e021bfc35c86c300c22d3479680f50132010c01c905502563ae2030cdf71a0201841508eb920aa342c84d403188b6141404a8315006202a4196818c81a3206c001409f8bb60d5417b823f04e632f4709809e818f42c485684e31fdd))) (q (q (ReplayFast.packedGroup 6 0x2440068c5100f2014c85f40018026020c00e800100460142000c61f00820004011c0df0e2a171a00ec041064e0c94167809c8023049400980830012005c02380b7005a010417b8095015a0c9c19284b3003203248f28aa706c221d402d8f8f0ad600740178a59013e06a401e8011133601a4260817b0efe1e0c0f18fed0f6a1d342418087071211240329257009900260168013010601040b181751a0205bc092800905ee099c04a8327064a27b488791e5154e49fc0178033021e06a4153808701a2073c4bb40098026058c0418d0102ea00b4020803101320c940ca910f23ca186417c84170146009c01180d90012021c5c58081003e00dc01f80610956015a01fcb5108fd00c60098083012e2e2c006841718a200c2016c01301060104016805f02c60204003812500de0c8401f809680bf01b411980130106010405b80170ade04dc02f80ad05ee02f464487690f0a01ac01e405f8026020c00b806d0ade0062028c04100ea004a016c0130106007c028805f005901d60af80a480e30e44794406d8026020c3238041240601b42e3801680df27b48e08610804300840d04067836a376201bc18700de02fa014c01b010e002c5484013a18a0d6404780710b1a42e4009809b021e02ca009c359011e163485c858f005201d403386730cde01c42d580a90afa42440598dcd1a0200dc792801320a502fe852908b070a4062059c0531d590296193832105ee0272012c025014a01a408940038b5602cc0298002817b033c4c880c080731fb401c85b2817717642e3400382fe000a059c5670005005e00b80028163030c001400d801a08aa057c00d0b6102a63c68002814714fc00140a1801a084204ec00d06ed026e006825681332f1c0014097801a256a04ad1070005024e0068d8e812300348b5408f916a000a044c00d06bd020e26e800280ef136c00140758c7e000a039c5bd000501c62e0800280d3003417240678cb6000a032c00d151101860068a8680af0034541404d801a2a2a023c65100050116033811480870cc400140418c82000a01bc043048900565238a0100d229444c484b5006e000c5358f89201e0f2c00a8a3909ba34540068245016603ec1729048806f003400184b51312287c500862b006e28e42ec802513e203ec2758f890cc61f4c09783cb0e9a1ed41d1838d14de078c0388633141d00de00184b51f121ca401b40119476000c4738a3f0016000c4738a3f06621ca411d8a4114860dcc523400d80060cbc00180bb008200440068a3f096a08f40654041800602ec52480118022000a01dc065147d0036041800d0a72013201cc56503550036101800c801f18e431d8a4a801b000c03b800d00c2003c1f6856f1d8d003e001835b0d1e0eb403b800d00ae01843ae83a7032e459c023800f02b206ca007c00300321da43478763001e322463e84810c8d003e1b6800f037e42d2007ce7d1d4e38e472f811b008a070c34b400d800601cc030807700760d6c34783ad001e0e9c04482a10152010401c81b102f6023c0a78003062e3b1c00c800d00e9023e1f783bd0776022a044c00300c201dc01d835b0d1e0eb40d9813f1eca023c14c80891f1e1fca044c00306b61a3c1d6803b053200e40398061001e0e9c162916700323b1c03a864f001a187c044408f80760d6c41d82ae80e7000c030806322cd00ee001868f06b60e9c1d682c522fe000c030807700760fb41ad868f075a09bc1d380bb01c60e54039403b80061a3c1ad83a7075a46a401d800306b61a3c1d68061074e0b14173857104de30f4001806100ee452c7c784011d8e06cc2af928f011e00e429280208077000c2b8800306b61a3c1d6826f00c200ea03cceaf1d1639f408d8e39038e1a8203ac01900ea3794035407780061a3c1ad83a7075a0b143db826f25ae091a03acc89003100e6001868f007101ce122904f2032192485840639a021eba026c003030a0132030c1850005013600180bb001627e2025ce4700a63d82023cec7000500ee20b8018806342d403790be805b105400c402b800618fc2de865902961a22006c0030c7e018c0d480a0801303a48b4400381ba00340018009014605e2001cf650005003631582f1001a198c39983030012000c0418046801b18ac00487ef0f020bc4015800d01362514066402b801200aa006c0bd024e05a2004c009000600c409c4009800601cc0bc8099025e000c1ad80eb01fe1d1c1b08203065a089c0db4005802a031a001c0d7001a0014062800301ba18a404c86630e661e943fd8009005a2e9408f402d8c52198c3998135060e1f4c3da86fb005a0d9c1b48107128a035453388a10f5a17fc02585d107660dfc09686ef0e3644942fd8d6f1a6e0ca2016c629230217ec4a24009813203e4080809d06ce01d4359868b007a01e2001c00d029a031431480030f4a1f1401d87ef0f0202fc2f7802d0b56001400480f48077000c026402d835a062a004c003001a097419f82330d62024a002c0c5005a03fc06b800d001218a400187a50ff60014343863b22f603ca002c0d7013203741b0800d000600140b980b1218d00161b0862905b20724002402d801a002431487d122ae00b40818ba5029100b63d287fb06ce00b4343400981f20024399803b023e2e9406e403b825218a4001812b05b2025c130862905ee45ec1b08350801b) (ReplayFast.packedGroup 4 0x24025801902be003423280031baa06d42514011802600040ac80830012012c00c815f02a202dc020852300220bdc00e807b00b2006c001401d801202dc00980830032010400882f700b600040a8852302b2012c0af814f002e119405d8003011a375402c847901720c4c04a81a9034d004600081510a46004c0ac80830012012c00c815f001a1194008800307e201640a380208007004c0418017000600740298eaf023625ac71c401da1763c84294896a8023004c0418009002e00b4000801902a2148c00680bb029e02dc04283eb0aca004400e83170116024c0d48231007a3d1401a401d8026020c00c83eb00822aa43d482f905a20082008c0090026020c00c8017005a00040a88523001a0fac04280bb08ca057c00181590096053c02380b7008206d402281150352096401e927f0092009404480a701ee069403c807100a614a485d400d8026020c09140018026020c00480b70022000400684170032008c0bd801d05c6187c60980208047004c041812f01550036076800d0145000600980830012005c05d80010032063420b84150fda02840bd40018026020c00480170176004402380b7008200040bd80390a0e01240d780130106002400b80bb008202dc008800102f600e42838f45032e01748c28465005a487c1dc82cb064a)) (q (ReplayFast.packedGroup 2 0x4c001800702ea018a003c0830025000e00980830002000c002c00b13f228fc002803b0279000e05880070055000600980830012005c05b802d0082000420b8055082a02b438785c705ee007c06d80ed0026020c0728085015e184c05a8028800300042848067002a003c19440018022004c00081590106) (ReplayFast.packedGroup 1 0x10c00080770025000600980010006001c041801700e60012003c00d002600040418003002e01cc02380b700fa01fc005804e8007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29160 : (runProg 6 (evenMask 217) (s29160,get4 s29160 0) p29160).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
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
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h40 h44 h46 h54 h55 h56 h61 h64 h76 h77 h84 h90 h91 h106 h107 h117 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u27 := (R u91 Z1341 91)
  have u104 := (R u40 Z2030 40)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s29160 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3885,(R (R Z7396 u55 55) u77 77),(R u1 Z4 1)⟩,⟨(R u76 Z795 76),(R (R (R (R Z5087 u20 20) u84 84) u90 90) u127 127),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1782,(R Z5805 u107 107),Z1782,Z1782⟩,⟨(R u57 Z2947 57),(R Z6640 u44 44),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z190 u84 84),Z4248,Z7671,(R Z190 u84 84)⟩,⟨Z1076,Z5227,Z1076,Z1076⟩,⟨(R Z1973 u104 104),(R Z6028 u55 55),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u126 Z3210 126),Z6786,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u7 Z342 7),Z4531,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5401 u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u126 Z2384 126),(R Z6232 u55 55),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3471,(R Z6945 u55 55),Z3471,Z3471⟩⟩,⟨⟨(R u76 Z596 76),(R (R Z4913 u20 20) u84 84),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R Z1603 u127 127),(R (R Z5679 u107 107) u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2623,Z6428,Z2623,Z2623⟩,⟨Z3713,(R Z7179 u77 77),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4082 u106 106),(R Z7451 u28 28),(R u65 Z24 65)⟩,⟨(R u65 Z840 65),(R (R Z5127 u20 20) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u40 Z1824 40),Z5841,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u121 Z2964 121),(R Z6696 u44 44),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z286,(R (R Z4310 u90 90) u127 127),(R Z7728 u44 44),Z286⟩,⟨Z1118,(R (R Z5281 u107 107) u117 117),Z1118,Z1118⟩,⟨(R u71 Z2023 71),(R Z6062 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3323,Z6831,Z3323,Z3323⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4587 u106 106) u127 127),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u91 Z1388 91),(R Z5549 u106 106),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2451 u127 127),(R Z6288 u77 77),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3531,(R Z6994 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4984,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1652,(R (R Z5713 u106 106) u117 117),Z1652,Z1652⟩,⟨Z2659,Z6484,Z2659,Z2659⟩,⟨Z3760,(R Z7244 u44 44),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4124 u20 20) u84 84),(R Z7502 u28 28),(R u1 Z40 1)⟩,⟨Z909,(R (R (R Z5151 u20 20) u84 84) u106 106),Z909,Z909⟩,⟨Z1864,Z5956,Z1864,Z1864⟩,⟨(R u121 (R u91 Z3048 91) 121),Z6734,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R u7 Z306 7),Z4415,(R (R Z7763 u28 28) u44 44),(R u7 Z306 7)⟩,⟨(R u71 Z1158 71),(R Z5338 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2157 u44 44) u46 46),Z6114,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3372,(R Z6870 u44 44),Z3372,Z3372⟩⟩,⟨⟨(R u76 Z477 76),Z4630,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5609 u106 106),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2506 u104 104),Z6340,(R Z2506 u104 104),(R Z2506 u104 104)⟩,⟨Z3610,(R Z7072 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5025 u107 107) u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1700 65),(R Z5748 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2700,(R Z6532 u55 55),Z2700,Z2700⟩,⟨Z3809,Z7276,Z3809,Z3809⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4166 u20 20) u84 84),(R Z7588 u28 28),Z88⟩,⟨Z1023,(R (R Z5173 u20 20) u84 84),Z1023,Z1023⟩,⟨(R Z1922 u117 117),(R Z5992 u28 28),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6756,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4467 u127 127),(R Z7828 u44 44),(R u71 Z326 71)⟩,⟨Z1222,(R Z5371 u90 90),Z1222,Z1222⟩,⟨Z2295,Z6180,Z2295,Z2295⟩,⟨Z3425,(R Z6897 u44 44),Z3425,Z3425⟩⟩,⟨⟨(R u76 Z580 76),(R Z4671 u127 127),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1553,(R Z5637 u127 127),Z1553,Z1553⟩,⟨(R Z2585 u54 54),Z6390,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3649,(R Z7130 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R Z754 u77 77),(R (R (R Z5063 u20 20) u84 84) u106 106),(R Z754 u77 77),(R Z754 u77 77)⟩,⟨Z1741,(R Z5774 u106 106),Z1741,Z1741⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6580,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,⟨Z3863,(R (R Z7333 u28 28) u77 77),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3931,(R Z7413 u28 28),(R u1 Z12 1)⟩,⟨Z799,(R (R Z5108 u20 20) u84 84),Z799,Z799⟩,⟨Z1791,(R (R (R Z5813 u107 107) u117 117) u127 127),Z1791,Z1791⟩,⟨(R u121 Z2952 121),Z6648,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4266 u90 90),(R Z7688 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1088,Z5242,Z1088,Z1088⟩,⟨Z1977,Z6036,Z1977,Z1977⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6792 u55 55),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4554 u106 106) u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u91 Z1369 91),(R (R Z5407 u90 90) u127 127),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2401,(R Z6244 u77 77),Z2401,Z2401⟩,⟨Z3489,(R Z6961 u28 28),Z3489,Z3489⟩⟩,⟨⟨Z612,(R (R (R Z4920 u20 20) u84 84) u127 127),Z612,Z612⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5687,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2642,Z6440,Z2642,Z2642⟩,⟨Z3719,Z7195,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4091,(R Z7464 u44 44),(R u65 Z28 65)⟩,⟨(R u65 Z851 65),(R (R Z5132 u20 20) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u40 Z1831 40),(R Z5846 u127 127),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6710 u55 55),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z290,Z4379,(R (R Z7737 u28 28) u44 44),Z290⟩,⟨Z1124,Z5290,Z1124,Z1124⟩,⟨(R u56 (R u40 Z2042 40) 56),Z6076,(R u56 (R u40 Z2042 40) 56),(R u56 (R u40 Z2042 40) 56)⟩,⟨Z3327,(R Z6841 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R u65 Z427 65),(R Z4595 u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1392 91),Z5559,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u40 Z2463 40),Z6304,(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3548,(R (R Z7000 u28 28) u55 55),Z3548,Z3548⟩⟩,⟨⟨Z691,Z4991,Z691,Z691⟩,⟨Z1656,(R Z5718 u107 107),Z1656,Z1656⟩,⟨Z2665,(R Z6494 u28 28),Z2665,Z2665⟩,⟨Z3776,(R (R Z7253 u28 28) u44 44),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4134 u20 20) u84 84),(R Z7518 u44 44),(R u1 Z44 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5158 u20 20) u84 84) u107 107),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1871,(R Z5968 u77 77),Z1871,Z1871⟩,⟨(R (R Z3093 u28 28) u64 64),Z6739,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z312 7),Z4422,(R (R Z7768 u28 28) u55 55),(R u7 Z312 7)⟩,⟨(R u71 Z1167 71),(R (R Z5348 u90 90) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2200,Z6126,Z2200,Z2200⟩,⟨Z3382,Z6884,Z3382,Z3382⟩⟩,⟨⟨(R Z515 u12 12),Z4644,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1495,(R (R Z5616 u106 106) u127 127),Z1495,Z1495⟩,⟨(R u57 Z2518 57),Z6352,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3617,Z7084,Z3617,Z3617⟩⟩,⟨⟨(R u7 Z716 7),Z5034,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1706,(R (R Z5754 u106 106) u107 107),Z1706,Z1706⟩,⟨(R Z2716 u84 84),(R Z6544 u28 28),(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3830,(R Z7287 u44 44),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4175 u20 20) u84 84) u117 117),(R (R Z7593 u28 28) u44 44),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1044,(R (R Z5181 u20 20) u84 84),Z1044,Z1044⟩,⟨(R u40 Z1928 40),Z6000,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u126 Z3198 126),(R Z6764 u77 77),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4478 u107 107),(R Z7837 u44 44),(R u71 Z330 71)⟩,⟨(R Z1232 u120 120),(R (R (R Z5378 u90 90) u106 106) u117 117),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6192,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3441,Z6909,Z3441,Z3441⟩⟩,⟨⟨(R u76 Z584 76),Z4702,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1562,Z5657,Z1562,Z1562⟩,⟨Z2596,(R Z6400 u55 55),Z2596,Z2596⟩,⟨Z3670,(R Z7148 u44 44),Z3670,Z3670⟩⟩,⟨⟨Z774,(R (R Z5067 u20 20) u84 84),Z774,Z774⟩,⟨Z1754,(R (R Z5779 u106 106) u117 117),Z1754,Z1754⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z6600 u55 55),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,⟨Z3873,(R (R Z7342 u55 55) u77 77),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4051 u20 20) u84 84),(R Z7430 u44 44),(R u1 Z16 1)⟩,⟨Z808,(R (R Z5115 u20 20) u84 84),Z808,Z808⟩,⟨(R Z1813 u107 107),(R Z5822 u127 127),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u121 Z2956 121),Z6662,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4278 u90 90) u107 107),(R (R Z7693 u28 28) u44 44),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5261,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1990 7),Z6044,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3306 126),(R Z6808 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4567 u106 106),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u91 Z1375 91),(R Z5512 u107 107),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2407,(R Z6260 u77 77),Z2407,Z2407⟩,⟨Z3501,Z6980,Z3501,Z3501⟩⟩,⟨⟨Z621,Z4968,Z621,Z621⟩,⟨Z1634,Z5696,Z1634,Z1634⟩,⟨Z2647,Z6450,Z2647,Z2647⟩,⟨Z3737,Z7213,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4099,(R Z7470 u44 44),(R u65 Z32 65)⟩,⟨Z859,(R (R Z5140 u20 20) u84 84),Z859,Z859⟩,⟨Z1847,Z5855,Z1847,Z1847⟩,⟨Z3018,(R Z6715 u77 77),Z3018,Z3018⟩⟩,⟨⟨Z294,Z4391,(R Z7745 u28 28),Z294⟩,⟨Z1128,Z5296,Z1128,Z1128⟩,⟨(R u40 Z2052 40),Z6090,(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨Z3337,(R Z6846 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z446,(R Z4614 u107 107),Z446,Z446⟩,⟨(R u91 (R u76 Z1430 76) 91),Z5587,(R u91 (R u76 Z1430 76) 91),(R u91 (R u76 Z1430 76) 91)⟩,⟨Z2487,Z6314,Z2487,Z2487⟩,⟨Z3569,(R Z7018 u44 44),Z3569,Z3569⟩⟩,⟨⟨Z696,(R Z5001 u127 127),Z696,Z696⟩,⟨(R u1 Z1663 1),Z5726,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u56 Z2671 56),Z6508,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3783,Z7258,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4140 u20 20) u84 84),(R Z7524 u28 28),(R u65 Z64 65)⟩,⟨(R Z940 u20 20),(R (R (R (R Z5164 u20 20) u84 84) u107 107) u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1894,Z5976,Z1894,Z1894⟩,⟨Z3114,(R Z6744 u44 44),Z3114,Z3114⟩⟩,⟨⟨(R u7 Z317 7),(R Z4435 u107 107),(R Z7792 u44 44),(R u7 Z317 7)⟩,⟨(R u71 Z1174 71),(R (R Z5353 u90 90) u106 106),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2209,Z6146,Z2209,Z2209⟩,⟨Z3388,Z6888,Z3388,Z3388⟩⟩,⟨⟨(R u91 (R u76 Z525 76) 91),Z4650,(R u91 (R u76 Z525 76) 91),(R u91 (R u76 Z525 76) 91)⟩,⟨(R Z1499 u77 77),(R Z5623 u107 107),(R Z1499 u77 77),(R Z1499 u77 77)⟩,⟨(R u121 Z2541 121),(R Z6362 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3632,(R Z7097 u28 28),Z3632,Z3632⟩⟩,⟨⟨(R u7 Z723 7),Z5040,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1723,(R (R (R Z5760 u106 106) u107 107) u127 127),Z1723,Z1723⟩,⟨(R (R (R Z2740 u54 54) u55 55) u61 61),(R (R Z6556 u28 28) u44 44),(R (R (R Z2740 u54 54) u55 55) u61 61),(R (R (R Z2740 u54 54) u55 55) u61 61)⟩,⟨Z3839,(R Z7292 u55 55),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4186 u20 20) u84 84) u127 127),Z7602,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1051,(R (R (R Z5188 u20 20) u84 84) u117 117),Z1051,Z1051⟩,⟨Z1955,Z6008,Z1955,Z1955⟩,⟨(R u126 Z3202 126),(R Z6772 u77 77),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z334,Z4494,(R (R Z7851 u44 44) u55 55),Z334⟩,⟨(R u57 Z1242 57),(R (R Z5383 u90 90) u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2332,Z6206,Z2332,Z2332⟩,⟨Z3447,(R Z6920 u77 77),Z3447,Z3447⟩⟩,⟨⟨(R u76 Z588 76),(R Z4729 u127 127),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R Z1579 u27 27),(R Z5666 u106 106),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2605,(R Z6409 u28 28),Z2605,Z2605⟩,⟨Z3690,Z7155,Z3690,Z3690⟩⟩,⟨⟨(R Z781 u12 12),(R (R (R Z5072 u20 20) u84 84) u127 127),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1761,(R (R Z5788 u106 106) u127 127),Z1761,Z1761⟩,⟨(R u57 Z2933 57),Z6618,(R u57 Z2933 57),(R u57 Z2933 57)⟩,⟨Z3877,(R (R Z7355 u28 28) u77 77),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4071,(R Z7445 u28 28),(R u65 Z20 65)⟩,⟨(R u1 Z821 1),(R (R Z5121 u20 20) u84 84),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R Z1817 u107 107),(R Z5833 u117 117),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u121 Z2960 121),(R Z6672 u55 55),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z268,(R Z4294 u90 90),Z7702,Z268⟩,⟨Z1106,(R Z5275 u106 106),Z1106,Z1106⟩,⟨(R u71 Z2018 71),Z6054,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3319,Z6815,Z3319,Z3319⟩⟩,⟨⟨(R u1 Z392 1),(R Z4582 u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1381 91),Z5524,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2431,(R Z6269 u77 77),Z2431,Z2431⟩,⟨Z3519,Z6990,Z3519,Z3519⟩⟩,⟨⟨Z653,Z4979,Z653,Z653⟩,⟨Z1643,(R Z5707 u127 127),Z1643,Z1643⟩,⟨Z2655,Z6468,Z2655,Z2655⟩,⟨Z3754,Z7231,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4116,(R Z7483 u44 44),(R u1 Z36 1)⟩,⟨Z884,(R (R (R Z5147 u20 20) u84 84) u127 127),Z884,Z884⟩,⟨Z1854,(R (R Z5871 u117 117) u127 127),Z1854,Z1854⟩,⟨(R u57 Z3029 57),(R Z6721 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z298,Z4399,(R (R Z7750 u28 28) u44 44),Z298⟩,⟨(R u7 Z1137 7),(R (R Z5309 u117 117) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2095 57),(R Z6100 u55 55),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3353,Z6861,Z3353,Z3353⟩⟩,⟨⟨(R Z461 u12 12),Z4621,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1461,Z5602,Z1461,Z1461⟩,⟨(R Z2502 u104 104),Z6322,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3594,Z7046,Z3594,Z3594⟩⟩,⟨⟨(R Z702 u77 77),(R Z5008 u117 117),(R Z702 u77 77),(R Z702 u77 77)⟩,⟨(R u65 Z1692 65),(R Z5734 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2680,(R Z6520 u44 44),Z2680,Z2680⟩,⟨Z3803,Z7266,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4154 u20 20) u84 84) u107 107),Z7555,(R u65 Z68 65)⟩,⟨(R u91 Z954 91),(R (R (R Z5168 u20 20) u84 84) u117 117),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1908,Z5984,Z1908,Z1908⟩,⟨Z3119,Z6750,Z3119,Z3119⟩⟩,⟨⟨(R u71 Z321 71),Z4450,(R Z7813 u44 44),(R u71 Z321 71)⟩,⟨(R u56 Z1197 56),(R (R Z5359 u90 90) u117 117),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u76 Z2286 76),(R Z6168 u55 55),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3415,Z6892,Z3415,Z3415⟩⟩,⟨⟨(R u76 Z576 76),(R Z4660 u117 117),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u126 Z1541 126),(R Z5631 u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2560,Z6376,Z2560,Z2560⟩,⟨Z3642,(R Z7117 u55 55),Z3642,Z3642⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z5053 u117 117) u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1734,(R (R Z5767 u106 106) u127 127),Z1734,Z1734⟩,⟨(R u126 Z2815 126),(R (R Z6565 u28 28) u55 55),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3859,(R Z7300 u77 77),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4203,(R Z7633 u28 28),(R Z164 u20 20)⟩,⟨(R Z1072 u117 117),(R (R Z5198 u90 90) u106 106),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1968,Z6020,Z1968,Z1968⟩,⟨(R u126 Z3206 126),Z6780,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R Z4511 u127 127),(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5390 u90 90),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R Z2346 u77 77),(R Z6220 u44 44),(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3456,(R Z6926 u77 77),Z3456,Z3456⟩⟩,⟨⟨(R u76 Z592 76),(R (R (R Z4905 u20 20) u84 84) u90 90),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u91 Z1584 91),(R Z5672 u107 107),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2611,Z6418,Z2611,Z2611⟩,⟨Z3707,(R Z7168 u44 44),Z3707,Z3707⟩⟩,⟨⟨Z787,(R (R (R Z5081 u20 20) u84 84) u90 90),Z787,Z787⟩,⟨Z1765,(R Z5797 u107 107),Z1765,Z1765⟩,⟨(R u57 Z2940 57),(R Z6626 u55 55),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3881,(R Z7370 u77 77),Z3881,Z3881⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3886,(R Z7401 u28 28),(R u1 Z5 1)⟩,⟨(R u76 Z796 76),(R (R Z5103 u20 20) u84 84),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1787,(R (R Z5806 u107 107) u127 127),Z1787,Z1787⟩,⟨(R (R u57 Z2948 57) u61 61),Z6642,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z194,(R Z4251 u127 127),(R Z7683 u44 44),Z194⟩,⟨Z1077,Z5236,Z1077,Z1077⟩,⟨(R Z1974 u104 104),Z6029,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z3230,Z6787,Z3230,Z3230⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R Z4539 u117 117),(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5402 u90 90) u127 127),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u126 Z2388 126),(R Z6234 u77 77),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3472,(R Z6949 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u76 Z597 76),(R (R Z4914 u20 20) u84 84),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1606,Z5680,Z1606,Z1606⟩,⟨Z2629,(R Z6434 u44 44),Z2629,Z2629⟩,⟨Z3715,(R Z7181 u77 77),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4083 u106 106),Z7453,(R u65 Z25 65)⟩,⟨(R u65 Z843 65),(R (R (R Z5128 u20 20) u84 84) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u40 Z1825 40),(R Z5842 u127 127),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2965,(R (R Z6698 u44 44) u55 55),Z2965,Z2965⟩⟩,⟨⟨Z287,(R (R Z4311 u90 90) u127 127),(R (R Z7729 u44 44) u55 55),Z287⟩,⟨Z1119,(R Z5283 u107 107),Z1119,Z1119⟩,⟨(R Z2024 u104 104),(R Z6064 u28 28),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3324,(R Z6835 u44 44),Z3324,Z3324⟩⟩,⟨⟨(R u1 Z405 1),(R Z4590 u107 107),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u91 Z1389 91),(R Z5551 u107 107),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R (R Z2452 u107 107) u127 127),(R (R Z6292 u55 55) u77 77),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3533,(R Z6995 u28 28),Z3533,Z3533⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4986,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1653,(R Z5715 u106 106),Z1653,Z1653⟩,⟨Z2660,Z6486,Z2660,Z2660⟩,⟨Z3762,Z7246,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4126 u20 20) u84 84) u90 90),(R Z7508 u44 44),(R u1 Z41 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5152 u20 20) u84 84) u106 106),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1866 u104 104),Z5960,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u121 (R u91 Z3059 91) 121),Z6735,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R u7 Z308 7),Z4416,(R (R Z7764 u28 28) u44 44),(R u7 Z308 7)⟩,⟨(R u71 Z1161 71),(R Z5340 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2159 u44 44) u46 46),Z6116,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3373,(R Z6878 u44 44),Z3373,Z3373⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z4635 u117 117),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5610 u106 106),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u57 Z2509 57),Z6342,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3613,Z7074,Z3613,Z3613⟩⟩,⟨⟨(R u7 Z710 7),(R Z5027 u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1701 65),(R (R Z5749 u117 117) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2706,(R Z6536 u28 28),Z2706,Z2706⟩,⟨Z3823,(R Z7277 u55 55),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4170 u20 20) u84 84),(R Z7589 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1032,(R (R Z5176 u20 20) u84 84),Z1032,Z1032⟩,⟨(R Z1923 u117 117),Z5994,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),Z6757,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),Z4471,(R (R Z7829 u44 44) u55 55),(R u71 Z327 71)⟩,⟨(R Z1229 u84 84),(R (R Z5374 u90 90) u106 106),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2310,Z6184,Z2310,Z2310⟩,⟨Z3427,Z6898,Z3427,Z3427⟩⟩,⟨⟨(R u76 Z581 76),(R Z4672 u127 127),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1555,(R Z5648 u117 117),Z1555,Z1555⟩,⟨(R Z2586 u54 54),Z6392,(R Z2586 u54 54),(R Z2586 u54 54)⟩,⟨Z3651,(R Z7135 u28 28),Z3651,Z3651⟩⟩,⟨⟨Z758,(R (R (R Z5064 u20 20) u84 84) u107 107),Z758,Z758⟩,⟨Z1744,(R (R Z5775 u106 106) u117 117),Z1744,Z1744⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z6586 u44 44),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,⟨Z3864,(R (R Z7339 u44 44) u77 77),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3939 u107 107),Z7416,(R u1 Z13 1)⟩,⟨Z800,(R (R (R Z5111 u20 20) u84 84) u117 117),Z800,Z800⟩,⟨Z1792,(R (R Z5816 u107 107) u127 127),Z1792,Z1792⟩,⟨(R u121 Z2953 121),(R Z6650 u55 55),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4267 u90 90),(R Z7689 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5243 u117 117),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u40 (R u7 Z1981 7) 40),(R Z6038 u77 77),(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R (R (R Z3235 u55 55) u61 61) u64 64),(R Z6796 u28 28),(R (R (R Z3235 u55 55) u61 61) u64 64),(R (R (R Z3235 u55 55) u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4555 u106 106) u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u91 Z1372 91),(R (R Z5413 u90 90) u117 117),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2402,(R Z6248 u77 77),Z2402,Z2402⟩,⟨Z3495,(R Z6972 u28 28),Z3495,Z3495⟩⟩,⟨⟨Z615,Z4935,Z615,Z615⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5689 u117 117),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2643,Z6442,Z2643,Z2643⟩,⟨Z3722,(R Z7201 u55 55),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4092,Z7465,(R u65 Z29 65)⟩,⟨(R u65 Z853 65),(R (R Z5136 u20 20) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1834,(R Z5848 u117 117),Z1834,Z1834⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6712 u55 55),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z291,(R Z4383 u106 106),(R Z7741 u28 28),Z291⟩,⟨Z1125,(R Z5291 u127 127),Z1125,Z1125⟩,⟨(R u56 (R u40 Z2044 40) 56),Z6080,(R u56 (R u40 Z2044 40) 56),(R u56 (R u40 Z2044 40) 56)⟩,⟨Z3328,(R Z6842 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u65 Z428 65),(R Z4602 u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1393 91),(R Z5562 u117 117),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6306,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3550,(R Z7012 u44 44),Z3550,Z3550⟩⟩,⟨⟨Z692,(R Z4993 u107 107),Z692,Z692⟩,⟨Z1657,(R (R Z5721 u107 107) u117 117),Z1657,Z1657⟩,⟨Z2666,Z6500,Z2666,Z2666⟩,⟨Z3778,(R Z7254 u28 28),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4135 u20 20) u84 84),Z7520,(R u1 Z45 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5160 u20 20) u84 84) u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1879,Z5970,Z1879,Z1879⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z6740,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u7 Z314 7),Z4427,(R Z7778 u44 44),(R u7 Z314 7)⟩,⟨(R u71 Z1169 71),(R Z5350 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2204,Z6128,Z2204,Z2204⟩,⟨Z3384,(R Z6885 u77 77),Z3384,Z3384⟩⟩,⟨⟨(R (R Z518 u12 12) u27 27),(R Z4646 u127 127),(R (R Z518 u12 12) u27 27),(R (R Z518 u12 12) u27 27)⟩,⟨(R Z1496 u77 77),(R Z5617 u107 107),(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨(R u57 Z2522 57),Z6356,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3618,(R Z7085 u28 28),Z3618,Z3618⟩⟩,⟨⟨(R u7 Z719 7),(R Z5035 u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1712,(R (R Z5755 u106 106) u107 107),Z1712,Z1712⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6548 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3833,(R Z7288 u44 44),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4182 u20 20) u84 84),(R Z7594 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1046,(R (R (R Z5182 u20 20) u84 84) u127 127),Z1046,Z1046⟩,⟨Z1931,Z6002,Z1931,Z1931⟩,⟨(R u126 Z3199 126),(R Z6766 u77 77),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 Z331 71),Z4483,(R Z7838 u44 44),(R u71 Z331 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5380 u90 90) u106 106),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6194 u28 28),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3443,Z6911,Z3443,Z3443⟩⟩,⟨⟨(R u76 Z585 76),(R Z4706 u127 127),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1563,Z5658,Z1563,Z1563⟩,⟨Z2598,Z6404,Z2598,Z2598⟩,⟨Z3675,(R Z7151 u55 55),Z3675,Z3675⟩⟩,⟨⟨Z778,(R (R Z5068 u20 20) u84 84),Z778,Z778⟩,⟨Z1757,(R (R Z5782 u106 106) u127 127),Z1757,Z1757⟩,⟨(R (R Z2877 u117 117) u127 127),Z6602,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨Z3874,(R (R Z7343 u28 28) u77 77),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4055,(R Z7433 u55 55),(R u1 Z17 1)⟩,⟨Z811,(R (R (R Z5117 u20 20) u84 84) u106 106),Z811,Z811⟩,⟨Z1814,(R Z5824 u117 117),Z1814,Z1814⟩,⟨(R u121 Z2957 121),Z6664,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z247,(R (R Z4279 u90 90) u107 107),(R Z7694 u28 28),Z247⟩,⟨Z1103,Z5266,Z1103,Z1103⟩,⟨(R u7 Z1992 7),Z6046,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z3315 u120 120) u127 127),Z6809,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R Z386 u104 104),(R Z4571 u106 106),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u91 Z1376 91),Z5513,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2413,(R Z6264 u77 77),Z2413,Z2413⟩,⟨Z3503,(R Z6981 u55 55),Z3503,Z3503⟩⟩,⟨⟨Z623,Z4971,Z623,Z623⟩,⟨Z1637,(R Z5697 u127 127),Z1637,Z1637⟩,⟨Z2649,Z6452,Z2649,Z2649⟩,⟨Z3738,(R Z7217 u28 28),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4102,Z7472,(R u65 Z33 65)⟩,⟨Z864,(R (R Z5141 u20 20) u84 84),Z864,Z864⟩,⟨Z1848,(R (R Z5859 u117 117) u127 127),Z1848,Z1848⟩,⟨(R u57 Z3019 57),Z6716,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z295,Z4392,(R Z7746 u28 28),Z295⟩,⟨Z1129,(R Z5297 u127 127),Z1129,Z1129⟩,⟨Z2083,Z6092,Z2083,Z2083⟩,⟨Z3341,Z6853,Z3341,Z3341⟩⟩,⟨⟨Z450,(R Z4615 u107 107),Z450,Z450⟩,⟨(R u76 Z1439 76),(R Z5594 u117 117),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2490,Z6316,Z2490,Z2490⟩,⟨Z3570,Z7020,Z3570,Z3570⟩⟩,⟨⟨(R Z699 u77 77),(R Z5002 u106 106),(R Z699 u77 77),(R Z699 u77 77)⟩,⟨(R u1 Z1666 1),(R Z5728 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u56 Z2672 56),Z6510,(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3786,(R Z7261 u44 44),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4142 u20 20) u84 84),(R (R Z7527 u28 28) u44 44),(R u65 Z65 65)⟩,⟨(R (R Z941 u20 20) u27 27),(R (R Z5165 u20 20) u84 84),(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨Z1897,Z5978,Z1897,Z1897⟩,⟨Z3115,Z6746,Z3115,Z3115⟩⟩,⟨⟨(R u71 Z318 71),Z4439,(R (R Z7793 u44 44) u55 55),(R u71 Z318 71)⟩,⟨(R u71 Z1175 71),(R Z5355 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2210 u44 44),(R Z6154 u44 44),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3390,Z6889,Z3390,Z3390⟩⟩,⟨⟨(R u76 Z573 76),Z4654,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u126 Z1530 126),(R (R Z5624 u107 107) u127 127),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u121 Z2542 121),Z6368,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3633,Z7100,Z3633,Z3633⟩⟩,⟨⟨(R u7 Z725 7),(R Z5041 u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1724,(R Z5761 u106 106),Z1724,Z1724⟩,⟨(R (R (R Z2741 u54 54) u55 55) u61 61),(R Z6558 u28 28),(R (R (R Z2741 u54 54) u55 55) u61 61),(R (R (R Z2741 u54 54) u55 55) u61 61)⟩,⟨Z3840,(R Z7295 u77 77),Z3840,Z3840⟩⟩⟩,⟨⟨⟨Z141,(R (R (R Z4187 u20 20) u84 84) u127 127),(R Z7614 u44 44),Z141⟩,⟨Z1054,(R (R (R (R Z5189 u20 20) u84 84) u117 117) u127 127),Z1054,Z1054⟩,⟨Z1956,(R Z6014 u44 44),Z1956,Z1956⟩,⟨(R u126 Z3203 126),(R Z6773 u77 77),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4499 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1244 57),(R (R Z5384 u90 90) u107 107),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2342,Z6208,Z2342,Z2342⟩,⟨Z3451,(R (R Z6922 u28 28) u77 77),Z3451,Z3451⟩⟩,⟨⟨(R u76 Z589 76),(R Z4730 u127 127),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u91 Z1580 91),(R (R Z5668 u106 106) u117 117),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2607,(R Z6410 u28 28),Z2607,Z2607⟩,⟨Z3691,Z7156,Z3691,Z3691⟩⟩,⟨⟨(R Z783 u12 12),(R (R (R Z5075 u20 20) u84 84) u90 90),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R Z1762 u106 106),(R Z5789 u107 107),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u57 Z2935 57),Z6620,(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨Z3878,(R (R Z7359 u28 28) u77 77),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4074,(R Z7446 u28 28),(R u65 Z21 65)⟩,⟨(R u1 Z823 1),(R (R (R Z5123 u20 20) u84 84) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1818,(R (R Z5834 u117 117) u127 127),Z1818,Z1818⟩,⟨(R u121 Z2961 121),(R Z6689 u44 44),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z269,(R Z4306 u90 90),Z7710,Z269⟩,⟨Z1108,(R (R Z5276 u106 106) u127 127),Z1108,Z1108⟩,⟨(R u71 Z2019 71),Z6056,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3320,Z6816,Z3320,Z3320⟩⟩,⟨⟨(R u1 Z396 1),(R Z4583 u106 106),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u91 Z1384 91),Z5534,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z6272 u77 77),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3524,(R Z6991 u55 55),Z3524,Z3524⟩⟩,⟨⟨Z654,(R Z4981 u106 106),Z654,Z654⟩,⟨Z1646,(R Z5709 u106 106),Z1646,Z1646⟩,⟨Z2656,Z6472,Z2656,Z2656⟩,⟨Z3756,Z7236,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4118 u127 127),(R Z7484 u44 44),(R u1 Z37 1)⟩,⟨(R Z885 u20 20),(R (R (R (R Z5148 u20 20) u84 84) u106 106) u107 107),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1858,Z5918,Z1858,Z1858⟩,⟨(R u57 Z3030 57),Z6723,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4407 u117 117),(R Z7751 u28 28),(R u7 Z302 7)⟩,⟨(R u7 Z1141 7),(R Z5312 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2126 121),Z6104,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3355,(R Z6865 u44 44),Z3355,Z3355⟩⟩,⟨⟨(R Z462 u12 12),Z4622,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1464,Z5603,Z1464,Z1464⟩,⟨Z2503,Z6324,Z2503,Z2503⟩,⟨Z3595,Z7051,Z3595,Z3595⟩⟩,⟨⟨(R Z703 u77 77),Z5010,(R Z703 u77 77),(R Z703 u77 77)⟩,⟨(R u65 Z1694 65),Z5736,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u56 Z2683 56),Z6524,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3805,Z7270,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4155 u20 20) u84 84) u107 107),(R Z7561 u44 44),(R u65 Z69 65)⟩,⟨(R u91 Z958 91),(R (R Z5170 u20 20) u84 84),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1919,Z5986,Z1919,Z1919⟩,⟨Z3120,Z6751,Z3120,Z3120⟩⟩,⟨⟨(R u71 Z322 71),(R Z4455 u117 117),(R Z7816 u55 55),(R u71 Z322 71)⟩,⟨(R u56 Z1202 56),(R Z5361 u90 90),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u76 Z2287 76),(R Z6172 u77 77),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3420,Z6893,Z3420,Z3420⟩⟩,⟨⟨(R u76 Z577 76),Z4666,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u126 Z1542 126),Z5633,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2576,Z6378,Z2576,Z2576⟩,⟨Z3644,Z7121,Z3644,Z3644⟩⟩,⟨⟨(R u71 Z748 71),(R Z5056 u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1735,(R (R Z5770 u106 106) u117 117),Z1735,Z1735⟩,⟨(R u126 Z2816 126),(R (R Z6566 u28 28) u55 55),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3860,(R (R Z7303 u44 44) u77 77),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z4219 u107 107),(R Z7639 u44 44),(R (R Z165 u12 12) u20 20)⟩,⟨(R Z1073 u117 117),(R Z5201 u90 90),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1969,Z6022,Z1969,Z1969⟩,⟨(R u126 Z3207 126),Z6782,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4519 u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5395 u90 90),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R Z2347 u77 77),Z6224,(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3458,(R (R Z6931 u55 55) u77 77),Z3458,Z3458⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4907 u20 20) u84 84),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u91 Z1585 91),(R Z5673 u107 107),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2612,Z6422,Z2612,Z2612⟩,⟨Z3708,(R (R Z7169 u44 44) u55 55),Z3708,Z3708⟩⟩,⟨⟨Z788,(R (R (R Z5082 u20 20) u84 84) u90 90),Z788,Z788⟩,⟨Z1770,(R (R Z5798 u107 107) u117 117),Z1770,Z1770⟩,⟨(R u57 Z2941 57),(R Z6628 u55 55),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3882,(R Z7377 u77 77),Z3882,Z3882⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z3903 u20 20) u84 84),Z7404,(R u1 Z6 1)⟩,⟨(R u76 Z797 76),(R (R (R Z5105 u20 20) u84 84) u106 106),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1788,(R (R Z5810 u107 107) u127 127),Z1788,Z1788⟩,⟨(R u121 Z2949 121),Z6644,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4259 u90 90),(R (R Z7684 u44 44) u55 55),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1079,Z5239,Z1079,Z1079⟩,⟨Z1975,Z6030,Z1975,Z1975⟩,⟨(R (R (R Z3232 u55 55) u61 61) u64 64),(R Z6789 u44 44),(R (R (R Z3232 u55 55) u61 61) u64 64),(R (R (R Z3232 u55 55) u61 61) u64 64)⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),Z4548,(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨(R Z1312 u28 28),(R Z5403 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u126 Z2390 126),(R Z6236 u77 77),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3475,(R Z6955 u44 44),Z3475,Z3475⟩⟩,⟨⟨Z606,(R (R Z4915 u20 20) u84 84),Z606,Z606⟩,⟨Z1614,(R Z5683 u117 117),Z1614,Z1614⟩,⟨Z2633,(R Z6436 u44 44),Z2633,Z2633⟩,⟨Z3716,(R Z7186 u77 77),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4086 u107 107),(R Z7457 u44 44),(R u65 Z26 65)⟩,⟨(R u65 Z845 65),(R (R (R Z5129 u20 20) u84 84) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1828,(R Z5843 u117 117),Z1828,Z1828⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z6700 u44 44) u55 55),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z288,Z4371,(R Z7733 u28 28),Z288⟩,⟨Z1121,Z5285,Z1121,Z1121⟩,⟨(R u56 (R u40 Z2038 40) 56),Z6068,(R u56 (R u40 Z2038 40) 56),(R u56 (R u40 Z2038 40) 56)⟩,⟨Z3325,(R Z6839 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u65 Z421 65),(R Z4591 u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1390 91),(R Z5552 u107 107),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R Z2453 u107 107) u127 127),Z6294,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3534,(R (R Z6997 u28 28) u44 44),Z3534,Z3534⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4989,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1654,(R (R Z5716 u106 106) u127 127),Z1654,Z1654⟩,⟨Z2661,Z6488,Z2661,Z2661⟩,⟨Z3763,(R Z7247 u55 55),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4127 u20 20) u84 84) u90 90),Z7510,(R u1 Z42 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5155 u20 20) u84 84) u106 106),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1867 u104 104),Z5961,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z3071,Z6737,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z309 7),(R Z4418 u127 127),(R (R (R Z7765 u28 28) u44 44) u55 55),(R u7 Z309 7)⟩,⟨(R u71 Z1163 71),(R (R Z5342 u90 90) u106 106),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2161 u46 46),Z6118,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3375,(R Z6879 u44 44),Z3375,Z3375⟩⟩,⟨⟨Z493,(R Z4636 u117 117),Z493,Z493⟩,⟨Z1475,(R (R Z5613 u106 106) u117 117),Z1475,Z1475⟩,⟨(R u57 Z2512 57),(R Z6348 u55 55),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3615,Z7075,Z3615,Z3615⟩⟩,⟨⟨(R u7 Z713 7),Z5029,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1703 65),(R Z5752 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6538 u28 28),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3827,(R Z7279 u44 44),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4172 u20 20) u84 84),(R Z7590 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1034,(R (R (R Z5177 u20 20) u84 84) u127 127),Z1034,Z1034⟩,⟨Z1924,Z5996,Z1924,Z1924⟩,⟨(R u126 Z3195 126),(R Z6760 u44 44),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4474 u106 106),Z7830,(R u71 Z328 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5375 u90 90) u106 106),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2313,Z6188,Z2313,Z2313⟩,⟨Z3428,Z6899,Z3428,Z3428⟩⟩,⟨⟨(R u76 Z582 76),(R Z4679 u117 117),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1556,(R Z5652 u127 127),Z1556,Z1556⟩,⟨Z2589,Z6394,Z2589,Z2589⟩,⟨Z3661,Z7138,Z3661,Z3661⟩⟩,⟨⟨Z761,(R (R Z5065 u20 20) u84 84),Z761,Z761⟩,⟨Z1750,(R Z5777 u106 106),Z1750,Z1750⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z6588 u44 44),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,⟨Z3866,(R Z7340 u77 77),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3967,Z7420,(R u1 Z14 1)⟩,⟨(R u76 Z802 76),(R (R Z5113 u20 20) u84 84),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1794,(R Z5819 u117 117),Z1794,Z1794⟩,⟨(R u121 Z2954 121),(R Z6652 u55 55),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4274 u90 90) u106 106),(R Z7690 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5247,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u40 (R u7 Z1984 7) 40),(R Z6040 u77 77),(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R u126 Z3302 126),(R Z6802 u44 44),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4559 u106 106),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u91 Z1373 91),(R (R (R Z5414 u90 90) u117 117) u127 127),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2404,(R Z6252 u77 77),Z2404,Z2404⟩,⟨Z3498,Z6976,Z3498,Z3498⟩⟩,⟨⟨Z618,(R Z4944 u90 90),Z618,Z618⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5692 u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2645,(R Z6446 u55 55),Z2645,Z2645⟩,⟨Z3733,(R Z7205 u28 28),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4093,Z7466,(R u65 Z30 65)⟩,⟨(R u65 Z854 65),(R (R (R Z5137 u20 20) u84 84) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u40 Z1837 40),(R (R Z5849 u117 117) u127 127),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6713,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z292,(R Z4386 u107 107),(R Z7742 u28 28),Z292⟩,⟨Z1126,Z5293,Z1126,Z1126⟩,⟨(R u56 (R u40 Z2047 40) 56),(R Z6086 u44 44),(R u56 (R u40 Z2047 40) 56),(R u56 (R u40 Z2047 40) 56)⟩,⟨Z3333,(R (R Z6844 u28 28) u44 44),Z3333,Z3333⟩⟩,⟨⟨(R Z436 u77 77),(R (R Z4607 u107 107) u117 117),(R Z436 u77 77),(R Z436 u77 77)⟩,⟨(R u91 (R u76 Z1426 76) 91),(R Z5565 u127 127),(R u91 (R u76 Z1426 76) 91),(R u91 (R u76 Z1426 76) 91)⟩,⟨Z2481,Z6308,Z2481,Z2481⟩,⟨Z3564,Z7014,Z3564,Z3564⟩⟩,⟨⟨Z693,Z4994,Z693,Z693⟩,⟨Z1658,(R Z5723 u107 107),Z1658,Z1658⟩,⟨(R u56 Z2667 56),Z6502,(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3780,(R Z7255 u28 28),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4136 u20 20) u84 84),(R Z7522 u28 28),(R u65 Z62 65)⟩,⟨Z917,(R (R (R (R Z5161 u20 20) u84 84) u107 107) u117 117),Z917,Z917⟩,⟨Z1888,Z5972,Z1888,Z1888⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),Z6741,(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4431 u106 106),Z7780,(R u7 Z315 7)⟩,⟨(R u71 Z1171 71),(R (R Z5351 u90 90) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2206,Z6134,Z2206,Z2206⟩,⟨Z3385,Z6886,Z3385,Z3385⟩⟩,⟨⟨(R Z519 u27 27),(R Z4647 u127 127),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R Z1497 u77 77),(R Z5618 u107 107),(R Z1497 u77 77),(R Z1497 u77 77)⟩,⟨(R u57 Z2525 57),Z6358,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3619,Z7088,Z3619,Z3619⟩⟩,⟨⟨(R u7 Z720 7),Z5036,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1713,(R (R (R Z5757 u106 106) u107 107) u117 117),Z1713,Z1713⟩,⟨(R (R Z2718 u84 84) u120 120),(R (R Z6553 u28 28) u44 44),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3835,(R (R Z7289 u44 44) u55 55),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4183 u20 20) u84 84),(R Z7595 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1047,(R (R Z5185 u20 20) u84 84),Z1047,Z1047⟩,⟨(R u40 Z1937 40),Z6004,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u126 Z3200 126),(R (R Z6769 u28 28) u77 77),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z332 71),Z4486,(R Z7849 u44 44),(R u71 Z332 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R (R Z5381 u90 90) u106 106) u127 127),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6198,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3445,Z6915,Z3445,Z3445⟩⟩,⟨⟨(R u76 Z586 76),(R Z4715 u117 117),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1568,Z5661,Z1568,Z1568⟩,⟨Z2599,Z6406,Z2599,Z2599⟩,⟨Z3677,Z7152,Z3677,Z3677⟩⟩,⟨⟨(R Z779 u12 12),(R (R (R Z5069 u20 20) u84 84) u117 117),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1759 u106 106),(R (R Z5784 u106 106) u117 117),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u56 (R u40 Z2897 40) 56),Z6604,(R u56 (R u40 Z2897 40) 56),(R u56 (R u40 Z2897 40) 56)⟩,⟨Z3875,(R Z7346 u77 77),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4059 u90 90),Z7437,(R u1 Z18 1)⟩,⟨(R u1 Z814 1),(R (R (R Z5118 u20 20) u84 84) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1815 u107 107),(R Z5828 u117 117),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u121 Z2958 121),Z6666,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z262,(R Z4283 u90 90),(R Z7695 u28 28),Z262⟩,⟨Z1104,(R Z5270 u106 106),Z1104,Z1104⟩,⟨(R u7 Z1995 7),Z6050,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3317,Z6812,Z3317,Z3317⟩⟩,⟨⟨Z387,(R (R Z4574 u106 106) u117 117),Z387,Z387⟩,⟨(R u91 Z1378 91),(R Z5520 u127 127),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2423,(R Z6266 u77 77),Z2423,Z2423⟩,⟨Z3505,(R Z6982 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z625,(R Z4975 u117 117),Z625,Z625⟩,⟨Z1638,Z5700,Z1638,Z1638⟩,⟨Z2651,(R Z6456 u28 28),Z2651,Z2651⟩,⟨Z3739,Z7220,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4107 u117 117),(R Z7473 u55 55),(R u65 Z34 65)⟩,⟨Z873,(R (R Z5142 u20 20) u84 84),Z873,Z873⟩,⟨Z1852,(R Z5862 u127 127),Z1852,Z1852⟩,⟨(R u57 Z3020 57),Z6718,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z296,Z4393,(R (R Z7747 u28 28) u55 55),Z296⟩,⟨(R u7 Z1132 7),(R Z5303 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2086 57),Z6094,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3351,Z6856,Z3351,Z3351⟩⟩,⟨⟨Z459,(R (R Z4618 u107 107) u127 127),Z459,Z459⟩,⟨Z1447,(R Z5598 u106 106),Z1447,Z1447⟩,⟨Z2499,Z6318,Z2499,Z2499⟩,⟨Z3589,(R Z7021 u55 55),Z3589,Z3589⟩⟩,⟨⟨(R Z700 u77 77),(R Z5003 u107 107),(R Z700 u77 77),(R Z700 u77 77)⟩,⟨(R u1 Z1672 1),Z5730,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u56 Z2677 56),Z6512,(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3789,Z7262,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4146 u20 20) u84 84),Z7544,(R u65 Z66 65)⟩,⟨(R (R Z942 u20 20) u27 27),(R (R Z5166 u20 20) u84 84),(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨Z1899,Z5980,Z1899,Z1899⟩,⟨Z3116,(R Z6747 u55 55),Z3116,Z3116⟩⟩,⟨⟨(R u71 Z319 71),Z4443,(R Z7799 u44 44),(R u71 Z319 71)⟩,⟨Z1182,(R Z5357 u90 90),Z1182,Z1182⟩,⟨(R Z2212 u44 44),Z6162,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3412,Z6890,Z3412,Z3412⟩⟩,⟨⟨(R u76 Z574 76),(R Z4658 u117 117),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u126 Z1535 126),Z5625,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u121 Z2547 121),Z6370,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3635,Z7104,Z3635,Z3635⟩⟩,⟨⟨(R u71 Z736 71),(R Z5047 u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1726,(R (R Z5764 u106 106) u117 117),Z1726,Z1726⟩,⟨(R (R (R Z2743 u54 54) u55 55) u61 61),(R Z6560 u28 28),(R (R (R Z2743 u54 54) u55 55) u61 61),(R (R (R Z2743 u54 54) u55 55) u61 61)⟩,⟨Z3854,(R (R Z7297 u28 28) u77 77),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R (R Z4188 u20 20) u84 84) u127 127),(R Z7627 u44 44),(R (R Z162 u12 12) u20 20)⟩,⟨Z1060,(R (R (R Z5192 u20 20) u84 84) u127 127),Z1060,Z1060⟩,⟨Z1957,(R Z6016 u44 44),Z1957,Z1957⟩,⟨(R u126 Z3204 126),(R (R Z6775 u44 44) u77 77),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z336 7),Z4506,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1245 57),(R (R Z5388 u90 90) u107 107),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2344 u77 77),Z6212,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3454,(R Z6923 u77 77),Z3454,Z3454⟩⟩,⟨⟨(R u76 Z590 76),(R Z4731 u127 127),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1581,(R Z5670 u106 106),Z1581,Z1581⟩,⟨Z2608,(R Z6412 u28 28),Z2608,Z2608⟩,⟨Z3692,(R Z7157 u55 55),Z3692,Z3692⟩⟩,⟨⟨(R Z784 u12 12),(R (R (R Z5076 u20 20) u84 84) u90 90),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R Z1763 u106 106),(R (R Z5792 u107 107) u117 117),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u57 Z2936 57),Z6622,(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨Z3879,(R (R Z7360 u28 28) u77 77),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4075,(R (R Z7449 u28 28) u44 44),(R u65 Z22 65)⟩,⟨(R u1 Z825 1),(R (R Z5125 u20 20) u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u40 Z1819 40),(R Z5837 u127 127),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u121 Z2962 121),(R Z6690 u44 44),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z270,(R Z4307 u90 90),(R Z7714 u44 44),Z270⟩,⟨Z1112,(R Z5277 u107 107),Z1112,Z1112⟩,⟨(R u71 Z2021 71),Z6058,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3321,(R Z6819 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u1 Z398 1),(R Z4584 u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1386 91),Z5540,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R Z2449 u107 107),(R (R Z6280 u44 44) u77 77),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3527,(R Z6992 u28 28),Z3527,Z3527⟩⟩,⟨⟨Z657,(R Z4982 u107 107),Z657,Z657⟩,⟨Z1649,(R Z5710 u106 106),Z1649,Z1649⟩,⟨Z2657,(R Z6480 u44 44),Z2657,Z2657⟩,⟨Z3758,(R Z7238 u28 28),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4119 u127 127),(R (R Z7485 u44 44) u55 55),(R u1 Z38 1)⟩,⟨(R Z887 u20 20),(R (R (R Z5149 u20 20) u84 84) u106 106),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1859,Z5926,Z1859,Z1859⟩,⟨(R u57 Z3032 57),(R Z6727 u44 44),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4408 u117 117),(R Z7752 u28 28),(R u7 Z304 7)⟩,⟨(R u7 Z1143 7),(R Z5328 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2128 121),(R Z6108 u77 77),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3357,Z6866,Z3357,Z3357⟩⟩,⟨⟨(R Z464 u12 12),Z4623,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5604 u117 117),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2504 u104 104),Z6328,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3596,(R (R Z7058 u28 28) u77 77),Z3596,Z3596⟩⟩,⟨⟨Z704,(R Z5011 u127 127),Z704,Z704⟩,⟨(R u65 Z1695 65),(R Z5737 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2694,Z6526,Z2694,Z2694⟩,⟨Z3806,(R Z7271 u55 55),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4162 u20 20) u84 84),(R Z7568 u28 28),(R u65 Z70 65)⟩,⟨(R u91 Z961 91),(R (R (R Z5171 u20 20) u84 84) u127 127),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R Z1920 u117 117),Z5988,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z3121,Z6753,Z3121,Z3121⟩⟩,⟨⟨(R u71 Z324 71),Z4462,Z7821,(R u71 Z324 71)⟩,⟨(R Z1203 u20 20),(R (R Z5363 u90 90) u106 106),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u76 Z2288 76),Z6176,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3422,Z6894,Z3422,Z3422⟩⟩,⟨⟨(R u76 Z578 76),Z4667,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u126 Z1546 126),(R Z5634 u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2581 u54 54),Z6380,(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3645,(R Z7127 u55 55),Z3645,Z3645⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5060 u20 20) u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1736,(R Z5772 u106 106),Z1736,Z1736⟩,⟨(R u126 Z2818 126),(R (R Z6568 u28 28) u55 55),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3861,(R (R Z7322 u28 28) u77 77),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z4227,Z7641,(R (R Z166 u12 12) u20 20)⟩,⟨(R Z1074 u117 117),(R (R Z5204 u90 90) u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R Z1971 u104 104),Z6024,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u126 Z3208 126),(R Z6783 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z340 7),Z4523,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1279 121),(R (R Z5396 u90 90) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u126 Z2377 126),Z6226,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3469,(R Z6936 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z4909 u20 20) u84 84),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u91 Z1590 91),(R Z5674 u107 107),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2613,Z6424,Z2613,Z2613⟩,⟨Z3710,(R Z7171 u55 55),Z3710,Z3710⟩⟩,⟨⟨(R u76 Z790 76),(R (R (R (R Z5084 u20 20) u84 84) u90 90) u117 117),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1773,(R Z5800 u107 107),Z1773,Z1773⟩,⟨(R u57 Z2945 57),Z6632,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3883,(R Z7381 u77 77),Z3883,Z3883⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3923,Z7409,(R u1 Z7 1)⟩,⟨Z798,(R (R Z5107 u20 20) u84 84),Z798,Z798⟩,⟨Z1790,(R (R Z5812 u107 107) u117 117),Z1790,Z1790⟩,⟨(R u121 Z2951 121),Z6646,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4263 u90 90),(R Z7686 u55 55),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1082,Z5240,Z1082,Z1082⟩,⟨(R Z1976 u104 104),Z6032,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R (R (R Z3233 u55 55) u61 61) u64 64),Z6791,(R (R (R Z3233 u55 55) u61 61) u64 64),(R (R (R Z3233 u55 55) u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4551 u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5406 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u126 Z2394 126),(R Z6238 u77 77),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3488,Z6957,Z3488,Z3488⟩⟩,⟨⟨Z609,(R (R Z4919 u20 20) u84 84),Z609,Z609⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5686 u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2635 u55 55),Z6438,(R Z2635 u55 55),(R Z2635 u55 55)⟩,⟨Z3718,Z7193,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4087 u107 107),Z7461,(R u65 Z27 65)⟩,⟨(R u65 Z849 65),(R (R Z5131 u20 20) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u40 Z1830 40),Z5845,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6708 u55 55),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z289,Z4375,(R Z7734 u28 28),Z289⟩,⟨Z1123,(R Z5288 u117 117),Z1123,Z1123⟩,⟨(R u40 Z2041 40),Z6074,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨Z3326,(R Z6840 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z422 65),(R Z4594 u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1391 91),(R (R Z5558 u107 107) u127 127),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2454,Z6300,Z2454,Z2454⟩,⟨Z3545,(R Z6999 u28 28),Z3545,Z3545⟩⟩,⟨⟨Z689,(R Z4990 u127 127),Z689,Z689⟩,⟨Z1655,(R Z5717 u107 107),Z1655,Z1655⟩,⟨Z2663,(R Z6492 u55 55),Z2663,Z2663⟩,⟨Z3775,(R Z7250 u28 28),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4128 u20 20) u84 84) u90 90),(R Z7512 u28 28),(R u1 Z43 1)⟩,⟨(R Z913 u84 84),(R (R (R (R Z5156 u20 20) u84 84) u106 106) u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1869 u104 104),Z5964,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R (R Z3092 u44 44) u64 64),(R Z6738 u28 28),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R u7 Z311 7),(R Z4419 u127 127),(R Z7766 u28 28),(R u7 Z311 7)⟩,⟨(R u71 Z1165 71),(R Z5344 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2162 u44 44) u46 46),Z6122,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z3380,Z6881,Z3380,Z3380⟩⟩,⟨⟨(R (R Z514 u12 12) u27 27),Z4643,(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨Z1484,(R Z5615 u106 106),Z1484,Z1484⟩,⟨(R u57 Z2515 57),Z6350,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3616,(R Z7081 u55 55),Z3616,Z3616⟩⟩,⟨⟨(R u7 Z714 7),(R Z5032 u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1704 65),(R (R Z5753 u106 106) u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6542 u28 28),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3829,Z7281,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4174 u20 20) u84 84) u117 117),(R Z7591 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1038,(R (R Z5178 u20 20) u84 84),Z1038,Z1038⟩,⟨(R u40 Z1925 40),Z5998,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u126 Z3197 126),Z6762,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4475 u106 106),(R Z7832 u55 55),(R u71 Z329 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5376 u90 90) u106 106),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6190,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3430,(R Z6900 u55 55),Z3430,Z3430⟩⟩,⟨⟨(R u76 Z583 76),(R Z4695 u117 117),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1557,(R Z5653 u106 106),Z1557,Z1557⟩,⟨Z2590,(R Z6398 u55 55),Z2590,Z2590⟩,⟨Z3663,Z7145,Z3663,Z3663⟩⟩,⟨⟨Z772,(R (R Z5066 u20 20) u84 84),Z772,Z772⟩,⟨Z1751,(R (R Z5778 u106 106) u127 127),Z1751,Z1751⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6592,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,⟨Z3868,(R Z7341 u77 77),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3971 u127 127),Z7427,(R u1 Z15 1)⟩,⟨(R u76 Z803 76),(R (R (R Z5114 u20 20) u84 84) u127 127),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1797,Z5821,Z1797,Z1797⟩,⟨(R u121 Z2955 121),(R Z6660 u44 44),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4275 u90 90) u106 106),(R Z7691 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5248 u106 106),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u40 (R u7 Z1986 7) 40),Z6042,(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R u126 Z3303 126),Z6807,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4562 u106 106),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u91 Z1374 91),(R (R Z5417 u90 90) u127 127),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2405,(R (R Z6256 u28 28) u77 77),Z2405,Z2405⟩,⟨Z3500,(R Z6978 u44 44),Z3500,Z3500⟩⟩,⟨⟨Z620,(R Z4950 u90 90),Z620,Z620⟩,⟨Z1633,Z5693,Z1633,Z1633⟩,⟨Z2646,(R Z6448 u55 55),Z2646,Z2646⟩,⟨Z3735,Z7208,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4094,(R Z7467 u55 55),(R u65 Z31 65)⟩,⟨(R u65 Z856 65),(R (R (R Z5138 u20 20) u84 84) u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1846,(R Z5852 u127 127),Z1846,Z1846⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6714,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z293,(R Z4387 u107 107),(R (R Z7744 u28 28) u44 44),Z293⟩,⟨Z1127,(R Z5294 u117 117),Z1127,Z1127⟩,⟨(R u56 (R u40 Z2049 40) 56),(R Z6088 u44 44),(R u56 (R u40 Z2049 40) 56),(R u56 (R u40 Z2049 40) 56)⟩,⟨Z3335,(R Z6845 u28 28),Z3335,Z3335⟩⟩,⟨⟨Z440,(R Z4613 u107 107),Z440,Z440⟩,⟨(R u91 Z1427 91),(R Z5586 u127 127),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2486,(R Z6310 u28 28),Z2486,Z2486⟩,⟨Z3566,(R Z7015 u55 55),Z3566,Z3566⟩⟩,⟨⟨Z695,Z4995,Z695,Z695⟩,⟨Z1659,Z5725,Z1659,Z1659⟩,⟨Z2668,Z6506,Z2668,Z2668⟩,⟨Z3782,(R (R Z7256 u28 28) u55 55),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4138 u20 20) u84 84),(R Z7523 u28 28),(R u65 Z63 65)⟩,⟨(R (R Z938 u20 20) u27 27),(R (R (R Z5163 u20 20) u84 84) u107 107),(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨Z1893,Z5974,Z1893,Z1893⟩,⟨Z3105,Z6742,Z3105,Z3105⟩⟩,⟨⟨(R u7 Z316 7),(R Z4434 u107 107),(R Z7791 u44 44),(R u7 Z316 7)⟩,⟨(R u71 Z1172 71),(R Z5352 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2207,Z6138,Z2207,Z2207⟩,⟨Z3386,Z6887,Z3386,Z3386⟩⟩,⟨⟨(R u91 (R u76 Z522 76) 91),Z4649,(R u91 (R u76 Z522 76) 91),(R u91 (R u76 Z522 76) 91)⟩,⟨(R Z1498 u77 77),(R (R Z5621 u107 107) u117 117),(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨(R u121 Z2535 121),Z6360,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3620,Z7093,Z3620,Z3620⟩⟩,⟨⟨(R u7 Z722 7),(R Z5038 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1718,(R (R Z5759 u106 106) u107 107),Z1718,Z1718⟩,⟨Z2738,(R (R Z6554 u28 28) u44 44),Z2738,Z2738⟩,⟨Z3837,Z7290,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4184 u20 20) u84 84),(R (R Z7596 u28 28) u55 55),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1049,(R (R (R Z5186 u20 20) u84 84) u127 127),Z1049,Z1049⟩,⟨(R (R Z1949 u46 46) u54 54),Z6006,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 Z3201 126),(R Z6771 u77 77),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z333 71),Z4491,(R (R Z7850 u44 44) u55 55),(R u71 Z333 71)⟩,⟨Z1235,(R (R Z5382 u90 90) u107 107),Z1235,Z1235⟩,⟨(R Z2321 u61 61),Z6200,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3446,(R Z6916 u55 55),Z3446,Z3446⟩⟩,⟨⟨(R u76 Z587 76),(R Z4716 u117 117),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R Z1574 u27 27),(R Z5665 u106 106),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2602,Z6408,Z2602,Z2602⟩,⟨Z3689,(R Z7154 u44 44),Z3689,Z3689⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z5071 u20 20) u84 84),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1760 u106 106),(R (R (R Z5785 u106 106) u117 117) u127 127),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R (R u56 (R (R Z2900 u54 54) u55 55) 56) u64 64),(R Z6614 u44 44),(R (R u56 (R (R Z2900 u54 54) u55 55) 56) u64 64),(R (R u56 (R (R Z2900 u54 54) u55 55) 56) u64 64)⟩,⟨Z3876,(R (R Z7354 u28 28) u77 77),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4067,(R Z7443 u55 55),(R u65 Z19 65)⟩,⟨(R u1 Z817 1),(R (R Z5119 u20 20) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1816 u107 107),(R Z5831 u127 127),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u121 Z2959 121),(R Z6670 u55 55),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z267,(R Z4291 u90 90),(R (R Z7696 u28 28) u55 55),Z267⟩,⟨Z1105,(R (R Z5273 u106 106) u117 117),Z1105,Z1105⟩,⟨(R u71 Z2016 71),Z6052,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3318,(R Z6814 u44 44),Z3318,Z3318⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4575 u106 106) u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1379 91),Z5521,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2429,(R Z6268 u77 77),Z2429,Z2429⟩,⟨Z3506,(R Z6988 u44 44),Z3506,Z3506⟩⟩,⟨⟨Z652,Z4977,Z652,Z652⟩,⟨Z1640,(R (R Z5704 u117 117) u127 127),Z1640,Z1640⟩,⟨Z2652,Z6460,Z2652,Z2652⟩,⟨Z3741,Z7224,Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z35,Z4114,(R Z7475 u44 44),Z35⟩,⟨Z882,(R (R Z5146 u20 20) u84 84),Z882,Z882⟩,⟨Z1853,(R Z5868 u127 127),Z1853,Z1853⟩,⟨(R u57 Z3021 57),Z6720,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z297,Z4394,(R Z7748 u28 28),Z297⟩,⟨(R u7 Z1135 7),(R Z5308 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2089 57),(R Z6098 u55 55),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3352,(R Z6859 u44 44),Z3352,Z3352⟩⟩,⟨⟨Z460,(R (R Z4619 u107 107) u127 127),Z460,Z460⟩,⟨Z1458,Z5601,Z1458,Z1458⟩,⟨(R Z2501 u104 104),Z6321,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3591,(R Z7031 u44 44),Z3591,Z3591⟩⟩,⟨⟨(R Z701 u77 77),Z5005,(R Z701 u77 77),(R Z701 u77 77)⟩,⟨(R u65 Z1689 65),(R Z5731 u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u56 Z2678 56),(R Z6518 u44 44),(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3801,Z7265,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4147 u20 20) u84 84),(R Z7548 u44 44),(R u65 Z67 65)⟩,⟨(R Z943 u27 27),(R (R Z5167 u20 20) u84 84),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1902,Z5982,Z1902,Z1902⟩,⟨Z3117,Z6749,Z3117,Z3117⟩⟩,⟨⟨(R u71 Z320 71),Z4447,(R Z7802 u55 55),(R u71 Z320 71)⟩,⟨(R u56 Z1191 56),(R Z5358 u90 90),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2285,Z6164,Z2285,Z2285⟩,⟨Z3413,(R Z6891 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u76 Z575 76),(R Z4659 u117 117),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u126 Z1536 126),Z5630,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u121 Z2548 121),Z6374,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3641,Z7115,Z3641,Z3641⟩⟩,⟨⟨(R u71 Z739 71),(R Z5052 u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1729,(R Z5766 u106 106),Z1729,Z1729⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6562 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3858,(R Z7298 u77 77),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4199,(R Z7631 u55 55),(R Z163 u12 12)⟩,⟨Z1070,(R Z5196 u90 90),Z1070,Z1070⟩,⟨Z1959,Z6018,Z1959,Z1959⟩,⟨(R u126 Z3205 126),Z6779,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4510 u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R (R Z5389 u90 90) u107 107) u127 127),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R Z2345 u77 77),(R Z6218 u44 44),(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3455,(R Z6925 u77 77),Z3455,Z3455⟩⟩,⟨⟨(R u76 Z591 76),(R (R Z4904 u20 20) u84 84),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1582,(R (R Z5671 u106 106) u127 127),Z1582,Z1582⟩,⟨Z2610,Z6416,Z2610,Z2610⟩,⟨Z3696,(R Z7167 u44 44),Z3696,Z3696⟩⟩,⟨⟨(R u76 Z785 76),(R (R (R Z5080 u20 20) u84 84) u90 90),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R Z1764 u106 106),(R Z5794 u107 107),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u57 Z2939 57),Z6624,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3880,(R (R Z7369 u55 55) u77 77),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4079,(R Z7450 u28 28),(R u65 Z23 65)⟩,⟨(R u1 Z827 1),(R (R (R Z5126 u20 20) u84 84) u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1822,(R Z5839 u117 117),Z1822,Z1822⟩,⟨(R u121 Z2963 121),(R Z6694 u44 44),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z271,(R Z4308 u90 90),(R Z7727 u44 44),Z271⟩,⟨Z1114,(R Z5278 u107 107),Z1114,Z1114⟩,⟨(R u71 Z2022 71),Z6060,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3322,(R Z6829 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4586 u106 106) u127 127),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u91 Z1387 91),(R Z5541 u127 127),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z6284 u77 77),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3528,(R Z6993 u28 28),Z3528,Z3528⟩⟩,⟨⟨Z663,Z4983,Z663,Z663⟩,⟨Z1650,(R Z5711 u106 106),Z1650,Z1650⟩,⟨Z2658,Z6482,Z2658,Z2658⟩,⟨Z3759,Z7241,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4123 u20 20) u84 84),(R Z7491 u28 28),(R u1 Z39 1)⟩,⟨Z897,(R (R (R Z5150 u20 20) u84 84) u106 106),Z897,Z897⟩,⟨Z1860,Z5954,Z1860,Z1860⟩,⟨(R u121 Z3046 121),Z6731,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z305 7),Z4413,(R (R Z7753 u28 28) u55 55),(R u7 Z305 7)⟩,⟨(R u7 Z1146 7),(R Z5332 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2131 u106 106) u107 107),Z6112,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3359,Z6867,Z3359,Z3359⟩⟩,⟨⟨(R u76 Z467 76),Z4627,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5606,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2505 u104 104),(R Z6334 u44 44),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3609,(R Z7061 u77 77),Z3609,Z3609⟩⟩,⟨⟨Z705,(R Z5019 u106 106),Z705,Z705⟩,⟨(R u65 Z1698 65),Z5741,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2695,(R Z6530 u55 55),Z2695,Z2695⟩,⟨Z3808,(R Z7274 u44 44),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4163 u20 20) u84 84),(R Z7578 u28 28),(R u65 Z71 65)⟩,⟨(R Z966 u84 84),(R (R Z5172 u20 20) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1921 u117 117),(R Z5990 u28 28),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6754 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4466 u127 127),(R Z7827 u44 44),(R u71 Z325 71)⟩,⟨Z1210,(R Z5365 u90 90),Z1210,Z1210⟩,⟨(R (R Z2289 u106 106) u107 107),Z6178,(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3424,Z6895,Z3424,Z3424⟩⟩,⟨⟨(R u76 Z579 76),(R Z4670 u127 127),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R Z1547 u90 90),Z5636,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R Z2582 u54 54),(R Z6386 u44 44),(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3647,(R Z7129 u28 28),Z3647,Z3647⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5062 u20 20) u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1739,(R (R Z5773 u106 106) u127 127),Z1739,Z1739⟩,⟨(R (R Z2821 u117 117) u120 120),Z6576,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨Z3862,(R Z7325 u77 77),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z4239 u117 117),(R Z7659 u55 55),(R u76 Z185 76)⟩,⟨(R Z1075 u117 117),Z5222,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R Z1972 u104 104),(R Z6026 u55 55),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u126 Z3209 126),Z6785,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),Z4527,(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨(R u121 Z1280 121),(R (R Z5399 u90 90) u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u126 Z2382 126),Z6228,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3470,Z6939,Z3470,Z3470⟩⟩,⟨⟨(R u76 Z595 76),(R (R Z4910 u20 20) u84 84),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u91 Z1591 91),(R Z5678 u107 107),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2616,Z6426,Z2616,Z2616⟩,⟨Z3712,(R Z7173 u77 77),Z3712,Z3712⟩⟩,⟨⟨(R u76 Z791 76),(R (R (R Z5086 u20 20) u84 84) u90 90),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1779,(R (R Z5803 u107 107) u117 117),Z1779,Z1779⟩,⟨(R u57 Z2946 57),(R Z6638 u44 44),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z3884,(R (R Z7393 u44 44) u77 77),Z3884,Z3884⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29160 ok29160)
