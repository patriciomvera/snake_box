import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s20103 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1103490769484300296) (lf 155653) (lf 155653)) (node (lf 16040468655) (lf 747674506507845644) (lf 16040468655) (lf 16040468655)) (lf 6241820701) (lf 3260743)) (node (node (lf 3288473609) (lf 138001058545686) (lf 3288473609) (lf 3288473609)) (node (lf 140200551833775) (lf 855785094605422618) (lf 140200551833775) (lf 140200551833775)) (lf 131407143526567) (lf 105563585773596)) (node (node (lf 120407194837147) (lf 134701180911652) (lf 120407194837147) (lf 120407194837147)) (node (lf 40136939708425) (lf 118760544075846) (lf 40136939708425) (lf 40136939708425)) (lf 2040053) (lf 123157516910646)) (node (node (lf 368677) (lf 16845881406) (lf 368677) (lf 368677)) (lf 12544200349672429731908) (lf 3449251) (lf 9150539933640156676168))) (node (node (node (lf 2483101701) (lf 137998104789004) (lf 2483101701) (lf 2483101701)) (node (lf 1466419) (lf 6125012668180596998164) (lf 1466419) (lf 1466419)) (lf 123710025195679) (lf 3391835)) (node (node (lf 12013707411) (lf 1103473178505953306) (lf 12013707411) (lf 12013707411)) (node (lf 106115557171377) (lf 655392) (lf 106115557171377) (lf 106115557171377)) (lf 1630362445313294378) (lf 8265096193911231774748)) (node (node (lf 103914386186381) (lf 1103500667102363686) (lf 103914386186381) (lf 103914386186381)) (lf 118760746287240) (lf 16712130743) (lf 9371981917422762115126)) (node (node (lf 127005875364007) (lf 1130534361910591562) (lf 127005875364007) (lf 127005875364007)) (lf 6376071191) (lf 3260687) (lf 126458467762266))) (node (node (node (lf 13221666949) (lf 1130525561656688652) (lf 13221666949) (lf 13221666949)) (node (lf 11437512784544503578646) (lf 972878684514615316) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 12986944728738600517664) (lf 3252619)) (node (node (lf 14295408773) (lf 134701180551200) (lf 14295408773) (lf 14295408773)) (node (lf 14161600707) (lf 972878685991010346) (lf 14161600707) (lf 14161600707)) (lf 16040911023) (lf 119858310889516)) (node (node (lf 6375596055) (lf 1130525563669954602) (lf 6375596055) (lf 6375596055)) (lf 7449731147) (lf 893021) (lf 1736788)) (node (node (lf 1417261) (lf 666607513789169672) (lf 1417261) (lf 1417261)) (lf 66526963769417) (lf 3244321) (lf 9371954912317672259668))) (node (node (node (lf 85771571798148) (lf 134700107169812) (lf 85771571798148) (lf 85771571798148)) (node (lf 16711622839) (lf 8191210135125922136086) (lf 16711622839) (lf 16711622839)) (lf 1603340847750594628) (lf 3359103)) (node (node (lf 14564139159) (lf 134704670638112) (lf 14564139159) (lf 14564139159)) (node (lf 1026930679425286276) (lf 7969885257028256448574) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 2023669) (lf 9150620983040286703660)) (node (node (lf 2885984291) (lf 134703731900490) (lf 2885984291) (lf 2885984291)) (lf 1728595) (lf 1720444884563509310) (lf 139653412798566)) (node (node (lf 8707709974640019669132) (lf 6051198665889813790732) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 52232909840411) (lf 3473717) (lf 1130485978969063432)))) (node (node (node (node (lf 548883) (lf 1103500665089097736) (lf 548883) (lf 548883)) (node (lf 12819226791) (lf 891789696731185164) (lf 12819226791) (lf 12819226791)) (lf 15101305045) (lf 3244363)) (node (node (lf 5436219409) (lf 134700241387542) (lf 5436219409) (lf 5436219409)) (node (lf 1144019871287656606) (lf 747687700647411744) (lf 1144019871287656606) (lf 1144019871287656606)) (lf 1108016365720846534) (lf 125354795368476)) (node (node (lf 981871590655615122) (lf 1130525563267301412) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 48933703852101) (lf 118760812511306) (lf 48933703852101) (lf 48933703852101)) (lf 8523817079) (lf 139650191573046)) (node (node (lf 125905692565637) (lf 1130514570432561222) (lf 125905692565637) (lf 125905692565637)) (lf 119311307530437) (lf 3211529) (lf 9371927884122838220872))) (node (node (node (lf 4630618117) (lf 1130494775330652172) (lf 4630618117) (lf 4630618117)) (node (lf 12282388627) (lf 7305604288900155785236) (lf 12282388627) (lf 12282388627)) (lf 140202699612319) (lf 3514795)) (node (node (lf 14161207443) (lf 134702523695130) (lf 14161207443) (lf 14161207443)) (node (lf 106115624272048) (lf 91270471270436) (lf 106115624272048) (lf 106115624272048)) (lf 7315693613) (lf 8412724189696705167388)) (node (node (lf 990895282651873428) (lf 16845684774) (lf 990895282651873428) (lf 990895282651873428)) (lf 1486237360290619458) (lf 2039929) (lf 119859653066816)) (node (node (lf 126456052433063) (lf 2056272) (lf 126456052433063) (lf 126456052433063)) (lf 12618104422856315781142) (lf 3277077) (lf 126458870415456))) (node (node (node (lf 1188989885118226436) (lf 1130485979774369812) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 105015777091751) (lf 9932767252) (lf 105015777091751) (lf 105015777091751)) (lf 15101313240) (lf 3449251)) (node (node (lf 3691241495) (lf 138000118136864) (lf 3691241495) (lf 3691241495)) (node (lf 55531042054213) (lf 12349472816) (lf 55531042054213) (lf 55531042054213)) (lf 16040960177) (lf 109962706092076)) (node (node (lf 14966579355) (lf 1130507971886301232) (lf 14966579355) (lf 14966579355)) (lf 13893198023) (lf 2056381) (lf 1884262)) (node (node (lf 11068532859376786243596) (lf 792708304429383688) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 14564368585) (lf 3260711) (lf 9372062998708729348180))) (node (node (node (lf 1302673) (lf 16845537300) (lf 1302673) (lf 1302673)) (node (lf 12953559197) (lf 10066984982) (lf 12953559197) (lf 12953559197)) (lf 1099008066820260036) (lf 3506559)) (node (node (lf 14564139145) (lf 2007072) (lf 14564139145) (lf 14564139145)) (node (lf 1630279) (lf 999903577189777470) (lf 1630279) (lf 1630279)) (lf 2007219) (lf 119858981978166)) (node (node (lf 11476967587) (lf 134704671424600) (lf 11476967587) (lf 11476967587)) (lf 680003) (lf 1148555360443678910) (lf 116561118134336)) (node (node (lf 3288719399) (lf 7305577262904345001996) (lf 3288719399) (lf 3288719399)) (lf 122610245001371) (lf 3522871) (lf 137997836353544)))) (node (node (node (node (lf 1597573) (lf 16442785800) (lf 1597573) (lf 1597573)) (node (lf 4362477613) (lf 855785093665898508) (lf 4362477613) (lf 4362477613)) (lf 1826911) (lf 3260753)) (node (node (lf 1204243) (lf 1130525562327777302) (lf 1204243) (lf 1204243)) (node (lf 1581121) (lf 11140382752) (lf 1581121) (lf 1581121)) (lf 1108016365720617126) (lf 109961632350236)) (node (node (lf 1286173) (lf 1130496976098770982) (lf 1286173) (lf 1286173)) (lf 12101460473106039095364) (lf 8523800679) (lf 9150566945342316298294)) (node (node (lf 1026915284114751620) (lf 16443293766) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 119311307415701) (lf 3178765) (lf 119860995244116))) (node (node (node (lf 9463472261) (lf 1103489670241091596) (lf 9463472261) (lf 9463472261)) (node (lf 169328146415636) (lf 747678904554356756) (lf 169328146415636) (lf 169328146415636)) (lf 1144037465621381278) (lf 3457383)) (node (node (lf 1946329107) (lf 1130512368456482842) (lf 1946329107) (lf 1946329107)) (node (lf 5033730115) (lf 118758262374436) (lf 5033730115) (lf 5033730115)) (lf 1957999) (lf 100067101294636)) (node (node (lf 2214846491) (lf 138001058709546) (lf 2214846491) (lf 2214846491)) (lf 119860593516738) (lf 25233924184) (lf 136352327729216)) (node (node (lf 3288637449) (lf 16443490398) (lf 3288637449) (lf 3288637449)) (lf 5973385289) (lf 3277079) (lf 139653278580836))) (node (node (node (lf 109960827576452) (lf 1103473178103300116) (lf 109960827576452) (lf 109960827576452)) (node (lf 105015642841239) (lf 84672461881366) (lf 105015642841239) (lf 105015642841239)) (lf 827491) (lf 3187075)) (node (node (lf 12282224791) (lf 134702925594656) (lf 12282224791) (lf 12282224791)) (node (lf 125907571876035) (lf 13154844740) (lf 125907571876035) (lf 125907571876035)) (lf 1949872) (lf 123156845821996)) (node (node (lf 999903581552459926) (lf 1130522265537675312) (lf 999903581552459926) (lf 999903581552459926)) (lf 16040714439) (lf 1941725) (lf 136353669906516)) (node (node (lf 95119232770189) (lf 96766150443016) (lf 95119232770189) (lf 95119232770189)) (lf 16711950553) (lf 3244331) (lf 9150621011627589025888))) (node (node (node (lf 1695903) (lf 137998775877654) (lf 1695903) (lf 1695903)) (node (lf 35738356211759) (lf 747682203089240090) (lf 35738356211759) (lf 35738356211759)) (lf 1099008066820014244) (lf 8264916049926136627228)) (node (node (lf 118759605059720) (lf 1130500274499485732) (lf 118759605059720) (lf 118759605059720)) (node (lf 113263121064130) (lf 122058542137406) (lf 113263121064130) (lf 113263121064130)) (lf 2023603) (lf 136351656640566)) (node (node (lf 12013854883) (lf 1130511271360757822) (lf 12013854883) (lf 12013854883)) (lf 14295916691) (lf 3187075) (lf 9371927879724791709760)) (node (node (lf 4228243499) (lf 6125012663782550487052) (lf 4228243499) (lf 4228243499)) (lf 9224362949183415074970) (lf 3375425) (lf 1130494775062216712)))) (node (node (node (node (lf 106663500726404) (lf 1103464381473275916) (lf 106663500726404) (lf 106663500726404)) (node (lf 12953460909) (lf 111060070252556) (lf 12953460909) (lf 12953460909)) (lf 8523604059) (lf 3490133)) (node (node (lf 1812127763) (lf 134700509429786) (lf 1812127763) (lf 1812127763)) (node (lf 175926222913568) (lf 972881979022753824) (lf 175926222913568) (lf 175926222913568)) (lf 7449894955) (lf 123155772080156)) (node (node (lf 18143888187405) (lf 1130507971215212582) (lf 18143888187405) (lf 18143888187405)) (lf 119310502109321) (lf 7986798647) (lf 9150593966940080570422)) (node (node (lf 6912663591) (lf 1130522267282505802) (lf 6912663591) (lf 6912663591)) (lf 9002984002601856041108) (lf 3326221) (lf 136353669906516))) (node (node (node (lf 10000375941) (lf 134699570298892) (lf 10000375941) (lf 10000375941)) (node (lf 30239992635415) (lf 891794094777696276) (lf 30239992635415) (lf 30239992635415)) (lf 53332690018337) (lf 3482023)) (node (node (lf 14295408787) (lf 1130525562596212762) (lf 14295408787) (lf 14295408787)) (node (lf 13624713411) (lf 108862791794726) (lf 13624713411) (lf 13624713411)) (lf 8523735119) (lf 105564659515436)) (node (node (lf 2080595991) (lf 1130514568553513002) (lf 2080595991) (lf 2080595991)) (lf 6376005711) (lf 1121531563521802424) (lf 123158724870216)) (node (node (lf 95669055742114) (lf 5460866824533992112136) (lf 95669055742114) (lf 95669055742114)) (lf 8120901705) (lf 3244315) (lf 8265123246295321624660))) (node (node (node (lf 1206988890464952324) (lf 1130507970007253012) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 9076653869361651925142) (lf 96767089967126) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 15369789603) (lf 3416479)) (node (node (lf 12416376981) (lf 138001997414432) (lf 12416376981) (lf 12416376981)) (node (lf 125907571875973) (lf 1507408) (lf 125907571875973) (lf 125907571875973)) (lf 974899) (lf 139649520484396)) (node (node (lf 10625756967207516225552) (lf 138001461477438) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 1513254010252492816) (lf 2089087) (lf 126458870415456)) (node (node (lf 130304007577765) (lf 108860778528776) (lf 130304007577765) (lf 130304007577765)) (lf 52233044189259) (lf 3309873) (lf 1130480481410842632))) (node (node (node (lf 1140957193) (lf 1130494776001740822) (lf 1140957193) (lf 1140957193)) (node (lf 11732696719070564040734) (lf 891797393312579610) (lf 11732696719070564040734) (lf 11732696719070564040734)) (lf 13208400242012121219110) (lf 100066027552796)) (node (node (lf 10404368998033204142098) (lf 1103489671851704356) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 126457663250626) (lf 909835981749305414) (lf 126457663250626) (lf 126457663250626)) (lf 1859795) (lf 8486403093894271664182)) (node (node (lf 8338730055520019054755) (lf 1103500668712976446) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1744981) (lf 3260675) (lf 119860189937736)) (node (node (lf 7449600047) (lf 7305604284502109274124) (lf 7449600047) (lf 7449600047)) (lf 6241869909) (lf 3547567) (lf 134702523547656))))) (node (node (node (node (node (lf 286725) (lf 1130514566271811592) (lf 286725) (lf 286725)) (node (lf 11745452199) (lf 101164465258508) (lf 11745452199) (lf 11745452199)) (lf 15101305051) (lf 3342663)) (node (node (lf 5435957257) (lf 1130507970141470742) (lf 5435957257) (lf 5435957257)) (node (lf 140200551833759) (lf 972878684917268506) (lf 140200551833759) (lf 140200551833759)) (lf 135805726941383) (lf 1277980)) (node (node (lf 120407060603027) (lf 137999715794980) (lf 120407060603027) (lf 120407060603027)) (node (lf 48933703852103) (lf 122059079008326) (lf 48933703852103) (lf 48933703852103)) (lf 2007269) (lf 125356540198966)) (node (node (lf 827429) (lf 1130534361105285182) (lf 827429) (lf 827429)) (lf 12544200349672429731860) (lf 3547567) (lf 9371900862525073948744))) (node (node (node (lf 4630585349) (lf 1103472078054785036) (lf 4630585349) (lf 4630585349)) (node (lf 450611) (lf 828747003763834900) (lf 450611) (lf 450611)) (lf 140202833862863) (lf 3440987)) (node (node (lf 14161191059) (lf 1130494776270176282) (lf 14161191059) (lf 14161191059)) (node (lf 869299194305118384) (lf 14496235552) (lf 869299194305118384) (lf 869299194305118384)) (lf 1941613) (lf 8412670146501176623132)) (node (node (lf 121506572181645) (lf 1130522264866586662) (lf 121506572181645) (lf 121506572181645)) (lf 1663051) (lf 17114783975) (lf 109964048269376)) (node (node (lf 100067236438178) (lf 134705073340496) (lf 100067236438178) (lf 100067236438178)) (lf 5973270551) (lf 3293455) (lf 136354072559706))) (node (node (node (lf 13221798021) (lf 1103512759985618956) (lf 13221798021) (lf 13221798021)) (node (lf 105015777091763) (lf 12349243412) (lf 105015777091763) (lf 105015777091763)) (lf 123710025212121) (lf 3375481)) (node (node (lf 117108525670533) (lf 137999715434528) (lf 117108525670533) (lf 117108525670533)) (node (lf 15235342531) (lf 12349423658) (lf 15235342531) (lf 15235342531)) (lf 17114718415) (lf 126455380754476)) (node (node (lf 6375858207) (lf 16443064362) (lf 6375858207) (lf 6375858207)) (lf 6375989319) (lf 25502253148) (lf 1785946)) (node (node (lf 26941055131661) (lf 693629111553441800) (lf 26941055131661) (lf 26941055131661)) (lf 136904298930389) (lf 3277089) (lf 9150611997831264501844))) (node (node (node (lf 94567664820356) (lf 1103500665894404116) (lf 94567664820356) (lf 94567664820356)) (node (lf 16711688377) (lf 104463671476246) (lf 16711688377) (lf 16711688377)) (lf 1603340847750594596) (lf 3383707)) (node (node (lf 12416360585) (lf 138003205521440) (lf 12416360585) (lf 12416360585)) (node (lf 8412670170696942895236) (lf 8191246185913173721150) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 2056437) (lf 109963377180726)) (node (node (lf 2886000675) (lf 138002266783818) (lf 2886000675) (lf 2886000675)) (lf 696403) (lf 140204310388959) (lf 139654620758136)) (node (node (lf 8707709976289488437388) (lf 6124985642184786214924) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 12765570287955625000986) (lf 3522869) (lf 1103466580228128776)))) (node (node (node (node (lf 1161964990027153412) (lf 1130522262853320712) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 16040452263) (lf 76971182915596) (lf 16040452263) (lf 16040452263)) (lf 15101304989) (lf 3178833)) (node (node (lf 9731940489) (lf 137998776270870) (lf 9731940489) (lf 9731940489)) (node (lf 1144019871287591070) (lf 792723697592205344) (lf 1144019871287591070) (lf 1144019871287591070)) (lf 1108016365720846502) (lf 126454307012636)) (node (node (lf 119857371906203) (lf 16443015204) (lf 119857371906203) (lf 119857371906203)) (node (lf 44535120437257) (lf 14496235600) (lf 44535120437257) (lf 44535120437257)) (lf 8121147495) (lf 8412670160794827784246)) (node (node (lf 94569074278532) (lf 134703462613062) (lf 94569074278532) (lf 94569074278532)) (lf 121510330785989) (lf 3227913) (lf 9150593976835685220424))) (node (node (node (lf 2483200005) (lf 134702523580428) (lf 2483200005) (lf 2483200005)) (node (lf 100067571941522) (lf 693635711844433940) (lf 100067571941522) (lf 100067571941522)) (lf 1144037465621479630) (lf 3391845)) (node (node (lf 14161240211) (lf 138001058578458) (lf 14161240211) (lf 14161240211)) (node (lf 106115490054320) (lf 96768029491236) (lf 106115490054320) (lf 106115490054320)) (lf 1941733) (lf 9150593952646429409308)) (node (node (lf 990895282651873420) (lf 1130534359494672422) (lf 990895282651873420) (lf 990895282651873420)) (lf 13826089154) (lf 206716307161176) (lf 123158187999296)) (node (node (lf 3288653861) (lf 138004682096720) (lf 3288653861) (lf 3288653861)) (lf 12618104419557378146326) (lf 3162391) (lf 139653010145376))) (node (node (node (lf 9731907717) (lf 1130488178797658132) (lf 9731907717) (lf 9731907717)) (node (lf 105015777091735) (lf 118757188632596) (lf 105015777091735) (lf 105015777091735)) (lf 15101296856) (lf 3473785)) (node (node (lf 1252030385236402194) (lf 138000520839200) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 11953868501719538221060) (lf 108863462883376) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 1949932) (lf 8265042159511796252716)) (node (node (lf 12819095703) (lf 1130512369932877872) (lf 12819095703) (lf 12819095703)) (lf 14966972619) (lf 2007277) (lf 2031736)) (node (node (lf 97318390292645) (lf 9127067656) (lf 97318390292645) (lf 97318390292645)) (lf 16711885013) (lf 3408169) (lf 9150621008329054142554))) (node (node (node (lf 1433745) (lf 1130534358286712852) (lf 1433745) (lf 1433745)) (node (lf 12684992669) (lf 118757322850326) (lf 12684992669) (lf 12684992669)) (lf 1099008066820260004) (lf 3539327)) (node (node (lf 101165137297544) (lf 2056224) (lf 101165137297544) (lf 101165137297544)) (node (lf 5302198343) (lf 12751339582) (lf 5302198343) (lf 5302198343)) (lf 2056439) (lf 123157516910646)) (node (node (lf 12013838499) (lf 134705074077790) (lf 12013838499) (lf 12013838499)) (lf 679955) (lf 1148555360443547838) (lf 119859653066816)) (node (node (lf 4228259887) (lf 7969660049559096819724) (lf 4228259887) (lf 4228259887)) (lf 9224371956933029675210) (lf 3244351) (lf 1103472077786349576)))) (node (node (node (node (lf 1335443) (lf 16845438984) (lf 1335443) (lf 1335443)) (node (lf 11215908654132681342992) (lf 972878683977744396) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 6510338139) (lf 3342673)) (node (node (lf 1543675923) (lf 16442900502) (lf 1543675923) (lf 1543675923)) (node (lf 35738356162593) (lf 104465953177632) (lf 35738356162593) (lf 35738356162593)) (lf 7449976931) (lf 9150485866255372320796)) (node (node (lf 18143888236565) (lf 1130500274633703462) (lf 18143888236565) (lf 18143888236565)) (lf 119310502125765) (lf 1040503) (lf 9371927874227233570870)) (node (node (lf 125355869642884) (lf 16845946950) (lf 125355869642884) (lf 125355869642884)) (lf 121510330671253) (lf 3195149) (lf 123159530176596))) (node (node (node (lf 10000343173) (lf 1130512367516958732) (lf 10000343173) (lf 10000343173)) (node (lf 20669825044) (lf 101165002129428) (lf 20669825044) (lf 20669825044)) (lf 1144036915530023070) (lf 3391851)) (node (node (lf 5704491029) (lf 1130514567479771162) (lf 5704491029) (lf 5704491029)) (node (lf 5570601027) (lf 122056797306916) (lf 5570601027) (lf 5570601027)) (lf 8523735143) (lf 7379517379178834346028)) (node (node (lf 2214846487) (lf 1130507971483648042) (lf 2214846487) (lf 2214846487)) (lf 1695823) (lf 136905775325369) (lf 1638472)) (node (node (lf 162730942431240) (lf 16846143582) (lf 162730942431240) (lf 162730942431240)) (lf 8120901717) (lf 3326231) (lf 136354877866086))) (node (node (node (lf 1155085) (lf 1130494775867523092) (lf 1155085) (lf 1155085)) (node (lf 100617327796375) (lf 855766396733489174) (lf 100617327796375) (lf 100617327796375)) (lf 843875) (lf 3219847)) (node (node (lf 100615985488019) (lf 138001460477984) (lf 100615985488019) (lf 100615985488019)) (node (lf 125908377182403) (lf 13289062470) (lf 125908377182403) (lf 125908377182403)) (lf 1933488) (lf 125355869110316)) (node (node (lf 53330676293661) (lf 1130525564072607792) (lf 53330676293661) (lf 53330676293661)) (lf 16040845519) (lf 1941693) (lf 139652204838996)) (node (node (lf 103915460059277) (lf 12349145096) (lf 103915460059277) (lf 103915460059277)) (lf 16711885001) (lf 3260715) (lf 9371981940512506298464))) (node (node (node (lf 1695919) (lf 1103472078725873686) (lf 1695919) (lf 1695919)) (node (lf 35738356211743) (lf 101165404782618) (lf 35738356211743) (lf 35738356211743)) (lf 1892455) (lf 8486276978811053899804)) (node (node (lf 118759605043336) (lf 134702523777060) (lf 118759605043336) (lf 118759605043336)) (node (lf 1035941177416278210) (lf 108864805060676) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 2056419) (lf 139650191573046)) (node (node (lf 15235080355) (lf 1130512370872401982) (lf 15235080355) (lf 15235080355)) (lf 14698569923) (lf 3195139) (lf 8412724209487914467392)) (node (node (lf 7449468971) (lf 828747003226963980) (lf 7449468971) (lf 7449468971)) (lf 9224371956382669815962) (lf 3408193) (lf 1103475376321282056)))) (node (node (node (node (lf 1089541) (lf 1130485979237498892) (lf 1089541) (lf 1089541)) (node (lf 11879686289) (lf 9395896332) (lf 11879686289) (lf 11879686289)) (lf 105785658228184424664121374) (lf 3539285)) (node (node (lf 3422740499) (lf 137999044313114) (lf 3422740499) (lf 3422740499)) (node (lf 106115691421881) (lf 999903577189629984) (lf 106115691421881) (lf 106115691421881)) (lf 7449698347) (lf 125354795368476)) (node (node (lf 51129505521685) (lf 1130512369261789222) (lf 51129505521685) (lf 51129505521685)) (lf 118760746303684) (lf 974903) (lf 8486529194683838267446)) (node (node (lf 56628540203047) (lf 1130525565817438282) (lf 56628540203047) (lf 56628540203047)) (lf 9003002017000365523092) (lf 3162383) (lf 139652204838996))) (node (node (node (lf 11074117765) (lf 137998105182220) (lf 11074117765) (lf 11074117765)) (node (lf 34638307581975) (lf 81369229426708) (lf 34638307581975) (lf 34638307581975)) (lf 53332689952801) (lf 3359091)) (node (node (lf 117108525670547) (lf 16442933274) (lf 117108525670547) (lf 117108525670547)) (node (lf 14161584323) (lf 11140726822) (lf 14161584323) (lf 14161584323)) (lf 8523735087) (lf 109962706092076)) (node (node (lf 4228112411) (lf 138000118448170) (lf 4228112411) (lf 4228112411)) (lf 7449747535) (lf 136905573990584) (lf 126457259802696)) (node (node (lf 11678351531) (lf 5682227753418909384712) (lf 11678351531) (lf 11678351531)) (lf 53332287332425) (lf 3391773) (lf 9150566961834990714964))) (node (node (node (lf 95118293082253) (lf 1103489670777962516) (lf 95118293082253) (lf 95118293082253)) (node (lf 9076626847213796245654) (lf 12349259798) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 15504007363) (lf 3441021)) (node (node (lf 14563860629) (lf 138002265882656) (lf 14563860629) (lf 14563860629)) (node (lf 125908377182341) (lf 14497022040) (lf 125908377182341) (lf 125908377182341)) (lf 811059) (lf 8486457131592242069548)) (node (node (lf 10625756967207516209168) (lf 134703329247300) (lf 10625756967207516209168) (lf 10625756967207516209168)) (lf 1513262256791076880) (lf 69826438225983) (lf 136354475212896)) (node (node (lf 103915728511117) (lf 9127460872) (lf 103915728511117) (lf 103915728511117)) (lf 52233044189211) (lf 3375413) (lf 1103463281693196296))) (node (node (node (lf 2214731789) (lf 1130496975025029142) (lf 2214731789) (lf 2214731789)) (node (lf 140200686117047) (lf 84667764310042) (lf 140200686117047) (lf 140200686117047)) (lf 13208400238163494748198) (lf 100066027552796)) (node (node (lf 1270064574955225115) (lf 1103490771363348516) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 1646665) (lf 8191264204709729747014) (lf 1646665) (lf 1646665)) (lf 1859763) (lf 9150485880549023481910)) (node (node (lf 1351717) (lf 1130522266477199422) (lf 1351717) (lf 1351717)) (lf 51132995625029) (lf 3285391) (lf 123158724870216)) (node (node (lf 11879702699) (lf 693631313797922828) (lf 11879702699) (lf 11879702699)) (lf 6241869853) (lf 3227973) (lf 138001058430984))))) (node (node (node (node (node (lf 548869) (lf 134699301863432) (lf 548869) (lf 548869)) (node (lf 12819226795) (lf 855760899175350284) (lf 12819226795) (lf 12819226795)) (lf 14832853205) (lf 3457353)) (node (node (lf 3288604689) (lf 1130512368188047382) (lf 3288604689) (lf 3288604689)) (node (lf 864796144030826654) (lf 12349292570) (lf 864796144030826654) (lf 864796144030826654)) (lf 135805726941351) (lf 116558702215196)) (node (node (lf 120407194820755) (lf 1103500666968145956) (lf 120407194820755) (lf 120407194820755)) (node (lf 44535120453641) (lf 130855172161606) (lf 44535120453641) (lf 44535120453641)) (lf 2007253) (lf 126456051843126)) (node (node (lf 6778363941) (lf 1130525565414785092) (lf 6778363941) (lf 6778363941)) (lf 12544200348022960848916) (lf 3383707) (lf 8265123239698251857992))) (node (node (node (lf 1409392645) (lf 1130493675819008012) (lf 1409392645) (lf 1409392645)) (node (lf 417811) (lf 7010456383720266088468) (lf 417811) (lf 417811)) (lf 140202833862815) (lf 3277151)) (node (node (lf 10403111059) (lf 1130496975293464602) (lf 10403111059) (lf 10403111059)) (node (lf 106115624304824) (lf 14898937888) (lf 106115624304824) (lf 106115624304824)) (lf 893029) (lf 9150539909450900865052)) (node (node (lf 846763051944411276) (lf 1103503965637296166) (lf 846763051944411276) (lf 846763051944411276)) (lf 6107553867) (lf 17114783927) (lf 1572928)) (node (node (lf 126455515504802) (lf 138003608223824) (lf 126455515504802) (lf 126455515504802)) (lf 6375923735) (lf 3326223) (lf 139652607492186))) (node (node (node (lf 7231862348606289805445) (lf 1130534357749841932) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 101717107957927) (lf 108861583835156) (lf 101717107957927) (lf 101717107957927)) (lf 123709958095064) (lf 3408249)) (node (node (lf 954848892909928580) (lf 134701314785312) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 15235375299) (lf 108863060230186) (lf 15235375299) (lf 15235375299)) (lf 17114718383) (lf 139649520484396)) (node (node (lf 10671579287) (lf 16845717546) (lf 10671579287) (lf 10671579287)) (lf 7449731143) (lf 2056429) (lf 1835104)) (node (node (lf 24741897609229) (lf 738665108095631368) (lf 24741897609229) (lf 24741897609229)) (lf 15101272277) (lf 3326241) (lf 9371972926716181774420))) (node (node (node (lf 94568470151309) (lf 1130525562193559572) (lf 94568470151309) (lf 94568470151309)) (node (lf 136352328261814) (lf 108861718052886) (lf 136352328261814) (lf 136352328261814)) (lf 125909316706469) (lf 3408255)) (node (node (lf 14563844233) (lf 134705073340448) (lf 14563844233) (lf 14563844233)) (node (lf 1026937276495052932) (lf 108864402407486) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 2007267) (lf 1490998)) (node (node (lf 3422871587) (lf 16443179088) (lf 3422871587) (lf 3422871587)) (lf 6107603027) (lf 140203773386943) (lf 109964048269376)) (node (node (lf 1433647) (lf 828743704692031500) (lf 1433647) (lf 1433647)) (lf 122610379350227) (lf 3359031) (lf 1130488177992351752)))) (node (node (node (node (lf 1204357) (lf 1103503963624030216) (lf 1204357) (lf 1204357)) (node (lf 16040583343) (lf 972854491231813644) (lf 16040583343) (lf 16040583343)) (lf 14832803997) (lf 3211601)) (node (node (lf 11879456909) (lf 1103500666028621846) (lf 11879456909) (lf 11879456909)) (node (lf 9371810785588483047582) (lf 11006148640) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 1071983720075411622) (lf 136349911810076)) (node (node (lf 119857237680274) (lf 16845668388) (lf 119857237680274) (lf 119857237680274)) (node (lf 48933166948361) (lf 14898937936) (lf 48933166948361) (lf 48933166948361)) (lf 991351) (lf 8486457137089800208438)) (node (node (lf 125355869642914) (lf 138001997496390) (lf 125355869642914) (lf 125355869642914)) (lf 117112149942421) (lf 3260681) (lf 9371954905720602493000))) (node (node (node (lf 4630683653) (lf 138001058463756) (lf 4630683653) (lf 4630683653)) (node (lf 20669939748) (lf 7969687075554907602964) (lf 20669939748) (lf 20669939748)) (lf 1008928926708908190) (lf 3424613)) (node (node (lf 7748434236364146507923) (lf 1130507970409906202) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1597507) (lf 12349374500) (lf 1597507) (lf 1597507)) (lf 1941677) (lf 9150611967044938924060)) (node (node (lf 990895282651824268) (lf 1130500274902138922) (lf 990895282651824268) (lf 990895282651824268)) (lf 14631420107) (lf 25233924214) (lf 125357211287616)) (node (node (lf 2617548809) (lf 16443441240) (lf 2617548809) (lf 2617548809)) (lf 1777753) (lf 3211543) (lf 126459138850916))) (node (node (node (lf 13490004101) (lf 137998641659924) (lf 13490004101) (lf 13490004101)) (node (lf 101717107859607) (lf 693636808134836246) (lf 101717107859607) (lf 101717107859607)) (lf 1859683) (lf 3506553)) (node (node (lf 10671546515) (lf 16443179040) (lf 10671546515) (lf 10671546515)) (node (lf 11953940559313576148996) (lf 118759067680816) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 15973843120) (lf 116559775957036)) (node (node (lf 14966579351) (lf 1130514568956166192) (lf 14966579351) (lf 14966579351)) (lf 16040714443) (lf 2007261) (lf 2080894)) (node (node (lf 97318390292621) (lf 90169080578056) (lf 97318390292621) (lf 97318390292621)) (lf 136904298930377) (lf 3457321) (lf 9372063002007264231514))) (node (node (node (lf 1695889) (lf 1130488178931875862) (lf 1695889) (lf 1695889)) (node (lf 105565801250972) (lf 122055857782806) (lf 105565801250972) (lf 105565801250972)) (lf 1099004218327990436) (lf 6715389547731715719196)) (node (node (lf 118757323341960) (lf 138004682096672) (lf 118757323341960) (lf 118757323341960)) (node (lf 6912811079) (lf 8191327250706466537534) (lf 6912811079) (lf 6912811079)) (lf 2023651) (lf 125356540198966)) (node (node (lf 15235063971) (lf 138003608961118) (lf 15235063971) (lf 15235063971)) (lf 14698586323) (lf 1148555359906676926) (lf 125357211287616)) (node (node (lf 7449485359) (lf 81373255860236) (lf 7449485359) (lf 7449485359)) (lf 9224371956933029675162) (lf 3277119) (lf 1130493675550572552)))) (node (node (node (node (lf 1597587) (lf 1103512759717183496) (lf 1597587) (lf 1597587)) (node (lf 11879702701) (lf 12349177868) (lf 11879702701) (lf 11879702701)) (lf 69825498701915) (lf 3391829)) (node (node (lf 1812111379) (lf 16845553686) (lf 1812111379) (lf 1812111379)) (node (lf 175926223028272) (lf 1507360) (lf 175926223028272) (lf 175926223028272)) (lf 7449976875) (lf 116558702215196)) (node (node (lf 18143888236557) (lf 134702523793446) (lf 18143888236557) (lf 18143888236557)) (lf 110514274869385) (lf 8523800631) (lf 8412724203990356328502)) (node (node (lf 1368103) (lf 1130534361642156102) (lf 1368103) (lf 1368103)) (lf 9003002018649834406084) (lf 3244301) (lf 125358553464916))) (node (node (node (lf 11074084997) (lf 1103492968776024076) (lf 11074084997) (lf 11074084997)) (node (lf 1499191) (lf 855765297221861396) (lf 1499191) (lf 1499191)) (lf 1843297) (lf 3441003)) (node (node (lf 10182981046450943836164) (lf 137999044706330) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 5033746499) (lf 96768163708966) (lf 5033746499) (lf 5033746499)) (lf 7449927759) (lf 100067101294636)) (node (node (lf 4228128799) (lf 1130511270018580522) (lf 4228128799) (lf 4228128799)) (lf 5436465227) (lf 136905708437720) (lf 116561655005256)) (node (node (lf 3154485291) (lf 1130534363252768862) (lf 3154485291) (lf 3154485291)) (lf 6510288969) (lf 3162395) (lf 139653412798566))) (node (node (node (lf 9887652997286160605188) (lf 1130500273425743892) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 105015642742935) (lf 91269531746326) (lf 105015642742935) (lf 105015642742935)) (lf 15504023779) (lf 3375485)) (node (node (lf 100066162565266) (lf 134703328296992) (lf 100066162565266) (lf 100066162565266)) (node (lf 125908377215173) (lf 972888582535184458) (lf 125908377215173) (lf 125908377215173)) (lf 974947) (lf 126455380754476)) (node (node (lf 10625612834976808796176) (lf 1130534360165761072) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 1513262256791076936) (lf 1810621) (lf 123159932829786)) (node (node (lf 103915728511141) (lf 104462731952136) (lf 103915728511141) (lf 103915728511141)) (lf 1117015867454554312) (lf 3326251) (lf 9372063005305799114848))) (node (node (node (lf 113261375897744) (lf 1130493676490096662) (lf 113261375897744) (lf 113261375897744)) (node (lf 69823350956087) (lf 855768595756744730) (lf 69823350956087) (lf 69823350956087)) (lf 61029808136231) (lf 9150359765465805717532)) (node (node (lf 1269787) (lf 138001058660388) (lf 1269787) (lf 1269787)) (node (lf 126457260597442) (lf 13153992772) (lf 126457260597442) (lf 126457260597442)) (lf 2056403) (lf 109963377180726)) (node (node (lf 12013887651) (lf 1130514569895690302) (lf 12013887651) (lf 12013887651)) (lf 14698569875) (lf 3219847) (lf 9371972915721065496640)) (node (node (lf 4228243495) (lf 7010456379322219577356) (lf 4228243495) (lf 4228243495)) (lf 1810525) (lf 3440961) (lf 1130496974085505032)))) (node (node (node (node (lf 872488965) (lf 1103466580496564236) (lf 872488965) (lf 872488965)) (node (lf 12953460881) (lf 118756651761676) (lf 12953460881) (lf 12953460881)) (lf 123710025195727) (lf 3359063)) (node (node (lf 10134659219) (lf 1103472078994309146) (lf 10134659219) (lf 10134659219)) (node (lf 106115691421873) (lf 13288128544) (lf 106115691421873) (lf 106115691421873)) (lf 1630363545496207434) (lf 126454307012636)) (node (node (lf 10478164982626875817996) (lf 1130514568285077542) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 110514207752328) (lf 17114800375) (lf 9371972910223507357750)) (node (node (lf 10847144912193109418018) (lf 16443326538) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 9003002018649834291348) (lf 3211535) (lf 123159932829786))) (node (node (node (lf 13221601413) (lf 1103500665357533196) (lf 13221601413) (lf 13221601413)) (node (lf 65425170161703) (lf 972858889278324756) (lf 65425170161703) (lf 65425170161703)) (lf 53332287299617) (lf 3391859)) (node (node (lf 10537312389) (lf 16845586458) (lf 10537312389) (lf 10537312389)) (node (lf 15235326147) (lf 118758396592166) (lf 15235326147) (lf 15235326147)) (lf 17114718439) (lf 1409068)) (node (node (lf 6375596059) (lf 1103500667370799146) (lf 6375596059) (lf 6375596059)) (lf 5302214727) (lf 2089211) (lf 136352864600136)) (node (node (lf 11544125602) (lf 630578716770140168) (lf 11544125602) (lf 11544125602)) (lf 66526963769429) (lf 3178785) (lf 8412724220483030745172))) (node (node (node (lf 95118293049477) (lf 1130512368053829652) (lf 95118293049477) (lf 95118293049477)) (node (lf 9076653868811560468630) (lf 7305766419586253045782) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1876069) (lf 3506557)) (node (node (lf 12416376969) (lf 16442327072) (lf 12416376969) (lf 12416376969)) (node (lf 1026937276696404162) (lf 14899675230) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 679987) (lf 9371900847131911159852)) (node (node (lf 1335331) (lf 134703463465030) (lf 1335331) (lf 1335331)) (lf 12396644407632502259728) (lf 1720444884563640414) (lf 139653010145376)) (node (node (lf 8707709976289488486564) (lf 118756383326216) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 51133398278219) (lf 3391797) (lf 1130484879457419272))) (node (node (node (lf 5435957261) (lf 1130500273559961622) (lf 5435957261) (lf 5435957261)) (node (lf 140200686117039) (lf 972862187813208090) (lf 140200686117039) (lf 140200686117039)) (lf 13208400242012120989734) (lf 7822239228152575868956)) (node (node (lf 1270064574955216914) (lf 1130512369127571492) (lf 1270064574955216914) (lf 1270064574955216914)) (node (lf 44535120453701) (lf 111063962566726) (lf 44535120453701) (lf 44535120453701)) (lf 1728691) (lf 116560447045686)) (node (node (lf 6778298403) (lf 1130525565012131902) (lf 6778298403) (lf 6778298403)) (lf 51132995624981) (lf 3318163) (lf 136352864600136)) (node (node (lf 11879702695) (lf 7969687071156861091852) (lf 11879702695) (lf 11879702695)) (lf 6510321749) (lf 3342661) (lf 1103486371437723656))))) (node (node (node (node (node (lf 286739) (lf 137997836746760) (lf 286739) (lf 286739)) (node (lf 16040452267) (lf 882782497342226444) (lf 16040452267) (lf 16040452267)) (lf 14832853149) (lf 3195211)) (node (node (lf 5436088337) (lf 1130514567211335702) (lf 5436088337) (lf 5436088337)) (node (lf 1144019871287656622) (lf 108861986488346) (lf 1144019871287656622) (lf 1144019871287656622)) (lf 131407143297191) (lf 119857237147676)) (node (node (lf 86871888846994) (lf 1103503965503078436) (lf 86871888846994) (lf 86871888846994)) (node (lf 48933166964745) (lf 999910174259544138) (lf 48933166964745) (lf 48933166964745)) (lf 2023543) (lf 136351656640566)) (node (node (lf 125905692565667) (lf 16443277380) (lf 125905692565667) (lf 125905692565667)) (lf 12544200349672429617172) (lf 3178761) (lf 9150566955237920948296))) (node (node (node (lf 2483134469) (lf 1103473177566429196) (lf 2483134469) (lf 2483134469)) (node (lf 12282388643) (lf 7231817312605183361044) (lf 12282388643) (lf 12282388643)) (lf 140202699612367) (lf 3490145)) (node (node (lf 12013723795) (lf 1130500273828397082) (lf 12013723795) (lf 12013723795)) (node (lf 106115624304816) (lf 7305658340891777351716) (lf 106115624304816) (lf 106115624304816)) (lf 892973) (lf 9371927859933582409756)) (node (node (lf 990878240020267148) (lf 1130525563401519142) (lf 990878240020267148) (lf 990878240020267148)) (lf 6107521091) (lf 16577781943) (lf 116561118134336)) (node (node (lf 126456052375714) (lf 2007120) (lf 126456052375714) (lf 126456052375714)) (lf 12618104422856315781190) (lf 3227925) (lf 125359358771296))) (node (node (node (lf 1122313) (lf 1103464382010146836) (lf 1122313) (lf 1122313)) (node (lf 101717107957911) (lf 111060607123476) (lf 101717107957911) (lf 101717107957911)) (lf 15101313244) (lf 3424633)) (node (node (lf 1237015) (lf 137999849668640) (lf 1237015) (lf 1237015)) (node (lf 1613893) (lf 118758665027626) (lf 1613893) (lf 1613893)) (lf 1144045712428351662) (lf 105564659515436)) (node (node (lf 12819095707) (lf 1130534359763107882) (lf 12819095707) (lf 12819095707)) (lf 7449862223) (lf 2056413) (lf 1867876)) (node (node (lf 26941055082509) (lf 747672307484590088) (lf 26941055082509) (lf 26941055082509)) (lf 136903762026697) (lf 3227943) (lf 9371981933915436531796))) (node (node (node (lf 1216014783430770704) (lf 16442884116) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 12953559213) (lf 111060741341206) (lf 12953559213) (lf 12953559213)) (lf 130307497435301) (lf 3441023)) (node (node (lf 14564139157) (lf 138003608223776) (lf 14564139157) (lf 14564139157)) (node (lf 1026937276696404100) (lf 972881979022901310) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 2007251) (lf 116560447045686)) (node (node (lf 11208532131) (lf 16845832272) (lf 11208532131) (lf 11208532131)) (lf 745555) (lf 1148555360443678942) (lf 8486403099391829803072)) (node (node (lf 3288719403) (lf 7010429357724455305228) (lf 3288719403) (lf 3288719403)) (lf 122610245066907) (lf 3424567) (lf 134699301470216)))) (node (node (node (node (lf 1335429) (lf 1130525561388253192) (lf 1335429) (lf 1335429)) (node (lf 1450033) (lf 9395503116) (lf 1450033) (lf 1450033)) (lf 1008927827197329564) (lf 3244369)) (node (node (lf 11879456905) (lf 1130522263792844822) (lf 11879456905) (lf 11879456905)) (node (lf 1144019320927797406) (lf 792724797103849504) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 1108012517094375590) (lf 139648446742556)) (node (node (lf 119857371898002) (lf 1130534359360454692) (lf 119857371898002) (lf 119857371898002)) (node (lf 48933703852041) (lf 122060286967896) (lf 48933703852041) (lf 48933703852041)) (lf 8121147447) (lf 9150539923744552026166)) (node (node (lf 125355399856260) (lf 1130525565549002822) (lf 125355399856260) (lf 125355399856260)) (lf 121510599237829) (lf 3326217) (lf 9372062992111659581512))) (node (node (node (lf 4630814725) (lf 1130507969470382092) (lf 4630814725) (lf 4630814725)) (node (lf 20669939732) (lf 738671705165398036) (lf 20669939732) (lf 20669939732)) (lf 1144037465621479582) (lf 3457381)) (node (node (lf 1220629) (lf 1130511268944838682) (lf 1220629) (lf 1220629)) (node (lf 4765294659) (lf 11006509092) (lf 4765294659) (lf 4765294659)) (lf 15906676909) (lf 9150620974244193681436)) (node (node (lf 1302559) (lf 134702523826218) (lf 1302559) (lf 1302559)) (lf 14631395522) (lf 206716307161176) (lf 126456722931776)) (node (node (lf 3288653833) (lf 16846094424) (lf 3288653833) (lf 3288653833)) (lf 6510288981) (lf 3227927) (lf 136354743648356))) (node (node (node (lf 13490069641) (lf 1103472078591655956) (lf 13490069641) (lf 13490069641)) (node (lf 135802102669479) (lf 7010456384819777716246) (lf 135802102669479) (lf 135802102669479)) (lf 6913040483) (lf 3539321)) (node (node (lf 12282159251) (lf 16845832224) (lf 12282159251) (lf 12282159251)) (node (lf 117111478853827) (lf 12752191550) (lf 117111478853827) (lf 117111478853827)) (lf 15973843120) (lf 119858310889516)) (node (node (lf 14966841503) (lf 138000521101360) (lf 14966841503) (lf 14966841503)) (lf 14966972615) (lf 2007229) (lf 119860995244116)) (node (node (lf 130304007577771) (lf 91268592222216) (lf 130304007577771) (lf 130304007577771)) (lf 15101272265) (lf 3195179) (lf 9150612004428334268512))) (node (node (node (lf 1433759) (lf 134700240994326) (lf 1433759) (lf 1433759)) (node (lf 1564735) (lf 738675003700281370) (lf 1564735) (lf 1564735)) (lf 9003074083391570215076) (lf 94568469331996)) (node (node (lf 118759605059732) (lf 1130494776941264932) (lf 118759605059732) (lf 118759605059732)) (node (lf 12027736546106405347394) (lf 118760007204926) (lf 12027736546106405347394) (lf 12027736546106405347394)) (lf 2023635) (lf 126456051843126)) (node (node (lf 11476983971) (lf 2007224) (lf 11476983971) (lf 11476983971)) (lf 14295916739) (lf 3162371) (lf 136352327729216)) (node (node (lf 3154468903) (lf 6051225687487578062860) (lf 3154468903) (lf 3154468903)) (lf 9224371956933029609626) (lf 3350935) (lf 1103473177297993736)))) (node (node (node (node (lf 1597603) (lf 1103463281961631756) (lf 1597603) (lf 1597603)) (node (lf 12953460911) (lf 108861046964236) (lf 12953460911) (lf 12953460911)) (lf 8523620447) (lf 3424597)) (node (node (lf 5570207763) (lf 1130534358420930582) (lf 5570207763) (lf 5570207763)) (node (lf 175926223028256) (lf 104458973855776) (lf 175926223028256) (lf 175926223028256)) (lf 7315480619) (lf 119857237147676)) (node (node (lf 15944730714125) (lf 138001058676774) (lf 15944730714125) (lf 15944730714125)) (lf 119310502125705) (lf 974951) (lf 8486511180285328752694)) (node (node (lf 3691372583) (lf 138002265931850) (lf 3691372583) (lf 3691372583)) (lf 9003002018649834406036) (lf 3260685) (lf 126458065109076))) (node (node (node (lf 13221568645) (lf 1130514566540247052) (lf 13221568645) (lf 13221568645)) (node (lf 34638307680295) (lf 882786895388737556) (lf 34638307680295) (lf 34638307680295)) (lf 53332690018385) (lf 3285391)) (node (node (lf 10537312403) (lf 1103500666297057306) (lf 10537312403) (lf 10537312403)) (node (lf 13356277955) (lf 12349390886) (lf 13356277955) (lf 13356277955)) (lf 7449927727) (lf 7822239236948668891180)) (node (node (lf 6375612447) (lf 1130512369530224682) (lf 6375612447) (lf 6375612447)) (lf 5436465223) (lf 136905708437688) (lf 119860189937736)) (node (node (lf 1342097980676988962) (lf 16846274670) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 8120967257) (lf 3195163) (lf 139654620758136))) (node (node (node (lf 1206980094371930116) (lf 134702523645972) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 9076653869361651925158) (lf 93468555034646) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 15369789635) (lf 3391869)) (node (node (lf 10134659209) (lf 134703462531104) (lf 10134659209) (lf 10134659209)) (node (lf 117111478853765) (lf 13557497930) (lf 117111478853765) (lf 117111478853765)) (lf 974931) (lf 136350985551916)) (node (node (lf 10625756950164884652048) (lf 134702926594110) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 12396644407632502259728) (lf 1126034063100707004) (lf 139652607492186)) (node (node (lf 97318390243469) (lf 107761266884616) (lf 97318390243469) (lf 97318390243469)) (lf 1794139) (lf 3391789) (lf 1103458883646619656))) (node (node (node (lf 1187857) (lf 1103473178237517846) (lf 1187857) (lf 1187857)) (node (lf 11732417495893667069982) (lf 882790193923620890) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 13208400242012121219142) (lf 9371720694350722990108)) (node (node (lf 1270031589472165906) (lf 1130507971080994852) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 126457663258823) (lf 118760409858116) (lf 126457663258823) (lf 126457663258823)) (lf 2056371) (lf 8265042165009354391606)) (node (node (lf 15235113123) (lf 138001460625470) (lf 15235113123) (lf 15235113123)) (lf 981901281160872082) (lf 3227907) (lf 116561655005256)) (node (node (lf 7449468967) (lf 7231817308207136849932) (lf 7449468967) (lf 7449468967)) (lf 6510321755) (lf 3522881) (lf 1130500272620437512)))) (node (node (node (node (lf 1409359877) (lf 134699569905676) (lf 1409359877) (lf 1409359877)) (node (lf 864788446912544912) (lf 6051225691885624573972) (lf 864788446912544912) (lf 864788446912544912)) (lf 140202833862875) (lf 3490135)) (node (node (lf 10403094675) (lf 1130493676758532122) (lf 10403094675) (lf 10403094675)) (node (lf 106115691389105) (lf 13556596768) (lf 106115691389105) (lf 106115691389105)) (lf 1630363545496207402) (lf 136349911810076)) (node (node (lf 86322065875085) (lf 137999850012710) (lf 86322065875085) (lf 86322065875085)) (lf 118760746303624) (lf 16712130791) (lf 9150620988537844842550)) (node (node (lf 127005875298467) (lf 16845979722) (lf 127005875298467) (lf 127005875298467)) (lf 6376071239) (lf 3244303) (lf 125358956118106))) (node (node (node (lf 11074183301) (lf 1103503963892465676) (lf 11074183301) (lf 11074183301)) (node (lf 11437512784544503578662) (lf 9932374036) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 12986944728738600517712) (lf 3506547)) (node (node (lf 14295474325) (lf 1130534358689366042) (lf 14295474325) (lf 14295474325)) (node (lf 13624729795) (lf 122056931524646) (lf 13624729795) (lf 13624729795)) (lf 16040911055) (lf 116559775957036)) (node (node (lf 4228112407) (lf 1130522265135022122) (lf 4228112407) (lf 4228112407)) (lf 6375989323) (lf 2056411) (lf 139651399532616)) (node (node (lf 11678343330) (lf 5682263782215928414216) (lf 11678343330) (lf 11678343330)) (lf 66526426865737) (lf 3211553) (lf 9150593983432754987092))) (node (node (node (lf 774704907479523460) (lf 1130514567077117972) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12953526455) (lf 7969849206241004863510) (lf 12953526455) (lf 12953526455)) (lf 55531981545509) (lf 3539325)) (node (node (lf 14563860617) (lf 16844980256) (lf 14563860617) (lf 14563860617)) (node (lf 954873085387358340) (lf 15973417070) (lf 954873085387358340) (lf 954873085387358340)) (lf 1666396739890462770) (lf 9150611975841031946284)) (node (node (lf 2617548835) (lf 138001998348358) (lf 2617548835) (lf 2617548835)) (lf 1513262256791027728) (lf 1720444884563640382) (lf 139653278580836)) (node (node (lf 8707709976289488486540) (lf 122054918258696) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 52232909905947) (lf 3424565) (lf 1103464381204840456))) (node (node (node (lf 2214731785) (lf 134702523662358) (lf 2214731785) (lf 2214731785)) (node (lf 140200686117023) (lf 10335027226) (lf 140200686117023) (lf 140200686117023)) (lf 131407143526599) (lf 9150404801462079504412)) (node (node (lf 87421711769747) (lf 1103492970386636836) (lf 87421711769747) (lf 87421711769747)) (node (lf 48933166964805) (lf 13288210502) (lf 48933166964805) (lf 48933166964805)) (lf 9224480056518695862450) (lf 119858981978166)) (node (node (lf 6778298403) (lf 16443228222) (lf 6778298403) (lf 6778298403)) (lf 48933972254741) (lf 3326211) (lf 8265096218100487585864)) (node (node (lf 12819243183) (lf 738667307118886924) (lf 12819243183) (lf 12819243183)) (lf 6510321693) (lf 3227975) (lf 1130507969201946632))))))
set_option maxRecDepth 524288 in
private def p20103 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12d621d835c832b05240a38193025e01c403784f709d614f40ca825d109212d44388883112201fc0fa8c27185a019c2cf86410b8e06b443a81bd10f6058c0ce8473098e225c2ad86f2985b064c25a81af10f912d60238c2d096a30be03f8bb3119512d661688490326051c27b84eb032a09740a4812f00e201bc0d781ad12a6232c47884b50c6e30a46154c2d80de06b461288490326051c27b84eb032a09740a4812f00e2243425a8637185605244758c29136530ae29f86e89853170c2d8812f0a7e032c0488413021a04440ab490d921a06f44a248c3919206f44614c2580fe23aa5c7c12f0a7e032c0aa8091184921260a3884904762602424c147032621240d78bd49093064c5c7881b003a05244488c27028e220c0fa887100fe04bc03780670b3619442de859100d214fc424810d0222055402a82910382087a424c19310e2027c424811900ad2e3e0c981491122309c0a3888303ea21c403f812f00ce166c32885bd178a06b443a8b8f00bd309e29f833f0686221c59b8884984b04440864bd5929208ec43e4b8f8222064c097887510e22e3c5ea4b83825e01a403785490a8a07844618b8f043d12d60f781630a7a16842e48067033a11cc25a84c716d226d22dcc099027208ec07b8c0d0b4616e25c0c00b00ce2e042b948f191e22e0c4964c238402131a0dec169037917ee32085fa984305a40ef46038bde180a60fc1cd03752e8e5d18066983b05a40c54b2180ce0d74590859a98370804265484b8a7e212c0658091021930660978b771759305e088811500be20b20dec1cb0379305608881549723059c5c84c1380f20154608c049181f2edc2ca4c0d8132032a1f1c3f706ce104c1f14c0b828e07fc14545dd8cb21772604c5490a8e14fc0fe821f00d202340858c078512027c0964c0584220a625f0c5490a8e14fc006803f00762f82601c4f309c615142354c01832613dc27580eb178209625ffc07f026605540658bfd8b4617025fdc5470a7e14f45fcc44b08552fde30985ef0b312fd615b82f097e702340eb821e80bf02340eb805e8beb191c2fa4bf182de080c0df4bef886a10aa5f6c1d700c52fae0c9889497d307f40d14be78a5a2f962a186450cb2195a2e6c6390b992f8e006803117c304b40864bdf975e08ba5eec0af045d2f6e0fe8b6097ab15242a3806f00d22f5410f4bd98a7a0a7c1434bd78a1214b25eac1d70259188632c86208c8f19243234bd3915a064c4414bd184be0a925e7c19311552f3630f86290cd1185632c8614979706fc4994bc98a26105c2b04193828a064a5e2c53f17892f1e29f801d003e20bc42c8bc5813e047c08648b3914a126c459442f885e1f925e1c41911212f0604f8b7296d701a45b54bbf8a7a0a3c12f828a977b236c0998886975b2eb4436813110e1212e06580990126212a5ddc53f12722cdc49b4bb98b822ede320858a976b02240334bb3810a02043f44bb1845a2ebe5ac852c975b04cc09c889a8bbb17741164bab8ca6164a5d4c53f114622cc23a8b3711612c7626f8543163a18ea2c2c5850ac12d6e2c28b5a80bf00ec02f4ba78ca6173a5d2c34f17312e8e2cd86510b212e86018805e973f167c0334b9d8c8217fa5cdc53f06592e6629f853d08652e5e00981be929714fc1a08345129a2cdc4a54b95966e263a2ecc5af019515f62be80668af715ec03345a38c8216ba2bec5af0c82167a2bdc57b0b41084e03385a3042615f42ec4b938ca216aa435c06710d6161a5c8c2090492068a5c7c29102a92e3629e829f04920a1a2bdc57b0b62032a5c5c13901952e2612f82aa970f194c2db4b858a9215140ef81e3040a2e0e0b481be9703194c2ce45718ae22dfe2de81568aeb02642ba4b7d8a7a0a2c03a829106662dee0aa8b7980ce21ac2de4b778a7e042a5bac069043d15d62cd859d0ae215d42de85b702ae104c07c4b73828e0a225b8c5ab0ca2161a4d0c3e1134118ce32c863296df021c0aa49a1865a26820c9c53f16d906360c6800f03252db6052810e90d719442cd48458222044c08a886b108a2dae01c805e96d314fc1a1833f16cf265459b89a096cb01a4035828e96c708245b0c16703452c5e58b852a96bf15142654661856e0bd232ac0110bd3005c0c545858cc2161432a8542851314fc0874287851201bc1434583897a15a20b9c5830bd105c60b8817309fd2d7628083c70a692d6e284856096b319145abc6590bb9160632385810bea0a525aac5710c160d625a9c51705da0e9a5a8c16d0031179633185e4969f0f4c5a34b4d82a60a5a5a5c0bf02512cbe33086630bb5177e2a18b2f0bbd185e3248616969314f428e8568968f140429a461d8cc618725a2c6490bbd2d0e10e821700e92d0613485568373080c0dc4b3f8a0611a42a88394967b145413a823e96770d8c1c04b39801a005416f4b3786920afc1984b3580d201b42164b3386062762300c601166318dc2d8462d8a8618b4597c6490cb505b60b5816d09fd2cb61a482f09657132c269820116530d4c03a4b2781460dda592c33506b514ee280853a9647023c0284b218ca2182a217c80307c2203a215c42f00e210aa58fc543052a195c32c85f2963b198c32a4b1b8a5a118c58cc6450c5719643154b178c862c56331866096270f04298452f8a1e14ba588c36f06e2006237bc3b707721bda188c2ed0621) (ReplayFast.packedGroup 6 0x171c4c2423d80de06fc0b481ad121108de612809b029604bc2a4853f0a7a0d1c13c82a7046e0c8c033859f0c8217fc11e83df118e246448e89130ab60f6a1efc06f035e06b447843db85260f843b8432380a60c8a11bc27900a608dc191c8a3035e229a13cc347184a014c09780710a7e09e44518323114a22cc033849b166e0cc42cf8ba911620ab415c8641115e17fc2e3432380a606f40d6889e84f308dc13c88c7035a230a13cc347184a04bc033859f0c8217fc11b823d0b4218dc312859b0ca2164404d814b00a601bc13c83db0ab60c8c1f089390376307c0e085d3106d0f6e03789330376307c0e085d3105d0c8e097841b087624ec029806f0a92151c29f853d183e06f409586a7022a06b441242798a92151c29f853d12322474488855b07c2307c0958829022a1a9a11ec07100de14fc1918331002e0ab415c81bf126a244411e8bba846f0d1c612812f00ce168431b85ed0136052c038853f065a08da11ec4750b8d08de0978237093625d211bc53f0a7a156c3ab827907c20f7c1ed8499092a247411e82371639026e04d88948b17026c0a688948137026c47545758cb218f426f41d1886a0d720cbc53f0a7a30ac13a8756832b14fc394409b81361764494814f032a07442ba85c30c6e168403f812f00e206bc0cb895300ce0cfc5cd894c8aeb04bc03f815502b214f40ca8235050e15240e882ab029e014c0d788a712a6044c21c885501ce25420e8c195046a053c5ec896d03a206b447a41d180a622ac03f812f00e206f460b89310aea07bc033833f1736258a0cac053035e065445388ab053e164a0cac12f035e01fc04c8c0d17fe16c408881150c6e164c2d085c9035a065414f882d00be23d204dc5d900fe014c097809b03a206bc2c588ad129202646068bff0b56044408a865110ea20bc2c3804900be008447b458b825e026c0e885d903ea162c60685af0c8217ac13b458b80a622f2175c219054d074604d80c700a605442ec812f00de228c48c8099181a0bac5ff85af10520444089864110a617ac5b581d1122207c413b409b8bb2026c49441d1983e074448981b111dd0bae02988a300fe04bc08a8099109a03da04dc05300fe04bc038806f0a92151c11d88ad121a02644248111025204ac04d815500720a9c2e085c3183e190431b89330aee162c2d081ef00ce2194024800b05f60bac15682f112e52196034802117da23da424c23b10c9176629e82910bb208d414388490476026c432c87500a6031c0a8853f0a7a248c215843510c9248e034801b003a0184417486580a622b403f812f0092162c32085c110ca055a486c06f02ba058c5e5486580d2044c08a88590f9a20ba04dc53d046a0a1c11d807f025e044443281570b8219042c5809b10eb25dc17d8071060a0c2c4b98bf512e12196029853d046a0a1c06381510a7e2fba04dc5490a8e014c09581110a7a08d4143823b115a031c0a8841100fe012401081af01362f52426c53f0a7a16dc32985bf17de055a424c2910a7a176411a828700fe014c09785490a8e228c48c809904ea245c4248111025203dc05f80e70b6e1d4c49186530b7e0ebc0ab484980a6228c034853d0d1e044c08a885310521f3601c80608bb30a442c989288ba700742e9459380a622f409781af00fe30342d886370b4217242c981ad0329164e2c981ad1219174e08a80548b73251c0de890e8b2704bc60685b10c6e174c034806f02c607bc10f819d838206da0cac12f00e201bc29e88f102c607bc033819d129611cc2638954813701bc5f98909029e16e447b4053832a01c4037853f0a7a219443a886517e221245f58147025e014c49988c900fe164c033859f0136190400085d88b272fc4038806f0a7a07e44a384c7090e0e9449b409b97d62fc4464807f028e24cc4328849025e01a4037853f0b36167c32886410b2216f42d780cb171e02441488293021a24b4088821f0136070402a4053984a21245f58147025e014c0008bc7038b032c0f8857c80a73094432884917d6051c097806f0a7e014c08680130122032c2d886370b42019c0f881f3034a07144c14053808e014c617814700a61c4c0888865109204bc033859b0b42026c32886370b2616f42f681c3119625240ab841704f11c4e0f881e71291014e088886517d6051c097807100de14f40298c250136019c0f881f31306131c0e2c487036b0e944b9409b90922fac0a38193025e14fc27b84eb0a7a166c2cf85a10ca2190431b85870b7a16bc02480cb0126026c0da8c2902ae105c389825904c21f341178b59162506d64108bc51099014e0888bf1025e014c03c8593038206d40e280670b3619442de8b8302ce2f840c5459380f221945f58147025e01c402a8c130b260bec329859d00ce0e940f881f312e6260c24382f690cb2fc44248beb0292051c097806900de14fc4be88e7128201fc0f88c2d00ce166c2cf86510c8216442de85af171e032c1488293012200040498953021a219410f8111178a070402a8840985b052429f8c2713362cdc4c783371349309e038806f0a7a0cf41a0898f136a26de24384c6909321240a489b2909321240cac195125121d619f834706862da42638487065a2622424c849046a01c4037853f0346005c198899e90932fc4424849b1289212611a8beb00de06a41d289b7090e264a2e3c30105dd)) (q (ReplayFast.packedGroup 6 0x14fc451891108372e5c0874197827e050c44881931171020618286a68003000403f80811196065c000807f0c0d065e3128001010201e40418197129e25dc4d588750b8e269424d89970696106a0cbc0010106020403b8053129e080403a8353104a16e20cac19703291ca611d86e88003000411e409b82220182000c00103fa026c19983230e520c8c199833d08372e6c4cb432386660cdc19d833508360d1c19147298bd62d7a2e3c53f0a7a23d204dc09b135116e61a989a4813700040fe8053013604ec45f409b813600042dc85c7171a214c4b645c78c4a151c208858b888e1d5a04dc09b16be16e42e38000813716e404d88531365026e5af86250136234c2088728813700040fe85b90a7a131c2398bf1060a14fc24c858b00ce0cb404d4499893212d2461cbfd02b116e65af85b900022e341a9896d06a620962a384470c4a1d5e29f853d0eae105c3aa47718432018a2dccb5f00022fc43128353069a0d4439b85b912e624dc4c481f111dd1cde09d813d12f916e639b80670b721dc40f889588ee300045f885b912611ca62a3843b088e1ca239bc5b9060a0d4c2cd86510c160d744b686250a7e14f420b87568b730d341a9800117e216e4033894503e226022c5c58b11a516e62dc800103fa026c23981a9049a239c1d288708b7300045f886250a8e111c2dc80670e5210ec4be81f112811ca629f87548b73000418281fd0b36167c32886410c1616bc04d8473035208d412684b5181a224204dc59f0c8217fc2ce86530b6e1dc439488c912e900060298001066616e45af863d174a026a2dcc333066e2e640fb40018b7200040ff80530a7a2d0c145460780a614f40ff828b053e233a2dccb5f00a614f400081ff05160a7c4b3800106a6181c1a881ff00a614f4145829f0b72257a303c13d104916e600081ff00a614f4145829f122e0d4c00081ff00a614f4145829f12da00040ff80530a7a0a2c2dc81ef043206ec4a245b9860a019c2cd86510c1612d4475409b866614fc31e8b3701362692000c9a90002014c29f853d115610ca2adc60b06b909e6329860680031cdc0fb8001130107de29f8339066a09e2000c8c30e6e189447881f711ee14fc59b813b00ce189429e8001124616e43ab855b11d916e62ce86530c0e189448785b892470bec15682f08003167432985b70b3619442c3813b0c4a000407e455b8936156a489c1fb121923c629f863d166e23c4494813b0c4a07d4033859d0ca6181c194899e91e323c4494490d837623f610d807491e304ec0fa80670b3a194c4cf85b70689230e39b88c312e60d445af48c386661cdc312853f027623c40fb80670b3a194c30388fd166e2434461890e8ab7156c4cd490f8a7e14f447a83291335230e39b862511e20ccc09d81f700ce167432985b7118524362ce86530b6e04ec20d83450b3a194c30383330c4a0ca420d48fd8c4a23de29f853d131e265447ac55b0ead23c609d8333069a0d444c4891b03ea23be033859d0ca616dc3038345065123b62a384470c4a14fc4da88ef11d91cde4c0813b066e18942a3853f088e1cdc03381f5124e231c477c43b0f391cde18282e90c4a014c023853f0b3a194c2db83df11b20c7c39b48d989ee13ac46c80d501c2095a46cc13b012203f2464c13b0c4a230e00480fc915f2d7c29e820d00a60a2c2a48bbf05551896312853f0a7a014c4578432917f03d429e8131175a234c12a828e916714fc19848af8c4a22ae1a98b5e913f12cc3a4489783fa01d243ac83b106e24ea31ec4f309d614f431e486586160d5a1a3c20b068d215627984eb0a7a08042638ba5091d171e0fe85c68c7b080431e485380a62e622dcc94717e224ac0d685b8909321244c4884d866a2632424c33d066e265a0f5c1eb03ea244a422c353086520de0fd8c1e9067007402c482f932e151c29e844711b610ec3ae46258c4a2d7a416c34d1735209609888e68c4b18944d94771866a0ad4394c30505dd1a9e0338b550b35189629f862507c2267a000c001009118f624784c68c4b0d3419645eb868e2632029cc2500a62d7a2ecc89107c2221a2e9c8970682221a0cec6410aed017e08888d90226045442e883300be2dac0ce88fc8b932fc44a2441b8a7e2d9a029c41b00a601c403785c7868e264a20dc41b16bd06760b0819c8b4b22cc45f4593846a068a20dc0710a7e106c19e8337065a265a20dc0710a7a01bc263847300a62fc4097853f083625144d481f1060a019c2cf86410bfe0cb417782b5133d162e0f888c8893314fc30786130c8217bc2ff85a505de019c15682b503e20cc449c4495914a22d40f8843b1641106e4c0814b029e0f7e44a83a513650f6e5db860e868f14f44db434580120c9c07e43239736262211ec54509a508de2cd806681f71c4c0f5893280a7014c2c589b281370cfc4cb40538136162c02988eb117a01c429e806f098e151c29f84f309d6123c22389a9166e10ec4cf83e10ea9026e04d814b01f607de11b81f703f2246211bc92b03ea260a07dcc250b1601bc11b892b11da26d407d8947037e05a40d6890e81f7014c45f812f16d2019c2ce86530b9e16dc03880690a7e058c0db81c1108a268407d4237984a162c29f8237124e08f41a0834504f32e544cd423d847a250409780710a7e019c2cf86410bfe126c4cd8b370662263c15682b908ea) (ReplayFast.packedGroup 6 0x9dc09d805f00ce166c2ce86510ca6182c2db85cf036e001c07b81531649054601381f704ee14f40fe828f06a6131c23982e90a920a4415282190b92017c0a88347868a237c03e8820868b021c03d883a82a3023c2a4854702a109de19e884c80bf23ac0f8808f0276019c2cd859d0b3e168432886530c8218dc2de85b70b9e17fc2f6834504ee08d45f4800f00a2225c17d815505de017a174c00110250a3e147899b11b6151c29f8447132e20bc21d84190ea90a3e2a38447051e26ca0fbc351068d05460a88ba0833b00d40284027804e08f204dc3351769014e19a80670112021c4654027917a26044cf80270a7a01bc00085470a7e13dc27581f704ba014c0dd8219032a0ba4372809b0fe2106c48b409b84762252029c4f709d607dc12e8027025e01a4000808100a606742c588790fe2247c463809900620cd404380670b3a194c2db809b01ed162e29e80010a8e14fc372823b0fc2220420dc0e917f10f861e7844a833b15242a3812b0dca0f8411d88c7033a20a21f0c871033a206a029c1f700a50ba61f089b283ef009c0a68547088e0a3c0a6841a833b0454341415181c604a2029c151004f2d7c02981fb037e0004489835306a2009c45c88b10fca16a41d2886c804f014c489835106a607ec0df8001004e1ffc4be89730b521692013c2e900a607ec0dd81c1037e20dc0de81f71092164c2d480270b16221a013c1f709d613dc12e883703f606fc0ae81bb038206f42dc8099004e0f8410c8194804f26944c7890910820ad4013807d00b2002c0ce85948b7314fc2ec87428b53004c27b84eb01ba095c06a459380021fc440387ed0fb207d4013807d085f2e8c02c405380a62d7c174c42f115a0ba40cb442f8e6e0ba65d281f680a7014c5af40fd8cf209d4340405380a6000410082e90fca023c07e886d03ee164a174c053085e0d445d2820106b60ba2217c4f709d6097404081f7085e25cc4be85a5874a220a217c1f70c7a151c22384950bb210bc2c5c989074a266a24ac53f0dd21d5c493823b112110be19983e10bb2249c47385b9013208ec043857a85d313dc275825d000214fc3f887e10ffe10bc39440fd86a201d2029cb5f0402020400080530fca22d444d808f01f9014e029863d174a0ba420dc001101e03744b642e9974a080400082e9085e0d6e047807485d3151c5d2858a80a702041a98053064e0ba447380870b710c9e4cb808711b50ba62a38447051f0f843ab416392ee021c46940fd810e014c03a4081810207c40f7891881032094499405386a20d4c19980670b3619443058053010203f445a889b117210ec1ad40fd8666019c2ce86530b9e16dc1a9806d0402087c0e081b7000e058c07e891d07c2249a040c54706a6111c2a482a50002020406e880e8103000406e842f0ead014e2ce86530b6e24cc49c88a5126e25041f0839f11b224fa000c081092a014c29e8209051e0924145854905560c9c040849500a614f4104828f046a0a2c14882e9115600020a0c6370b51000629f8053021e02445bb81110326000420d8bff0282239a20dc871026e22420fbc3530c790006000882d16bd00066128081092a014c29e8209051e09541248bf10836000402980810a7a0a3c0238c0080030204029853d051600040fb88a503ce229c5a1886d06a60d442c9c8b9074a22c220dc081092a014c29e8209051e09241458549064e0aac29f8053021e02440098b770222020429e8209051e0954174806d06662df4033841b10e1125624a88af01011256040800100a613dc275853d03fe0a2c147829f179e096a20dc59f0c8216bc2c980ca87bf0a4c0aa4081810208f207dc71301f624b2174c5490a8e14fc2e341f780021692040cb5f0002014c2a485470a7e08040fb82010002014c2a485470a7e0f7c30383df05d202040008053068e225c5a188b104363022040c3df0102000402984f709d62d0c0ca825d032622f2174c2e9066e0c1431e88530002065c5f88c2500a6225c5a1821b181222e424a889a87bf0f7c0008353032e0d441998c250402014c29f841b116207c40c9810f00ce2214048859f0c8216bc06586a70476246a1efc353064e064c1ef482583ea2442193c00111790206100800100a615242a3853f010207de4568b77021e027c0fb800117a60d4c1a881b5836a25f2040cc250402000402985490a8e14fc19380810c0f22d42e3cb77021e027c0fbc82500e9020661283270002014c2a485470a7e02040fb834711622ddc0878897013e20920fbc53f184a0c9c31e8b370102171c0f8800100a621540cb81f700ce166c328860b133e309459289b3087623aa040cc25064e171c0f88001066e214c0cb8080864f00041a9819706a20ccc2e381f100ce167c32085af064e181c353c00100a614fc4588193021e221400980910196189611a8be8864f171c0f8800106a6065c19980670b3a194c2b98351069a189400080530a7e22c448d8989021e058c1938091013e002c00f885c8b8f080400080530a92151c29f85c717e222945bb810f013e1a9c44b8825811a04b2353c001114a064c43d835306a225041d2841a8b8f080402985c7121a25122e3c6a7040200041a983510b8e106c0cb81f50c491a9e03c808310e9189619980010c0f020445a85b903260e94445441b8002014c29f88b1083624da2e3c00100a6))) (q (q (ReplayFast.packedGroup 6 0x198c1f944df8bde184a24cc5ef0bf911c631b85c287db194c1f6446f8cbe150a236c65d0a8511ae32b854288d3196c2a1441b8c7e137a1f9c63b09bd002e2bf800a87e315e400543ef8aee002a1f6c57300150fae2b7800a873b08140df439b81322e2a1ccc40d16950e5e29e8582872b140c23543558a7a15b21a3c53d0ad10d1629e8566864f14f42b543258a0a0e5a191c53f07d90ab629f83ee854714fc1f8428f8a7e0faa144c50308d109de281847083ef140c23641eb8a0611ba0f4c505073906d62828398832f14141ca41958a0a0e6a0c9c5010a6d05462808538824f14fc1f941258a3e2d1a07dc2bf1659026e01a8b2280030004405408180021ffa033c26703b9014e09385550249009e32885b48007009c4b180030102009c27b84eb032609644ac841b00a62fc407d40538006020401381fb0a6a13dc275819304b2152415185470a7e15140ca832508362fc40338289021a01bc03481490346059c0ee8063025a03940da8053119d019e29a819309e613ac009809f0346069c077806b041605440284027800603d40008197004e2f4c3ff80e912f607ac00180f517a6234c040894912ea04cc5f880fb01362dda013c0030002009c40180e91332064c44383a117f6266a013c081032e2fc407d8549054e000c03380e301d206d4013806f029207dc02988e30742239a029c13f03d20214149805283ef0cfc61340538a7e014c086811116f507a64a883a112a5014e0098091034608d402980ca804f000c0408549054e2fc407d8067036a151c5bb812d0116009c0f481f680a716c431b85a100a507de47183a117f6239a013c33300ea082c01341e980062ddc088808117e203ec0da813f03d202141498b7a83d302044a883a117f6254a0dac08117e203ec0018193036a0cf42e981f71109019e0c980010fee2ecc3f087e9027e0a4c0f487dd012609dc0a4880f067e019c2cd859f0ca219042de85af02b2032c11a8413032909de000853f0a7a2ddc08881550b8618dc2d0806706660cfc219880e83d300043fa87f70a9215145e287d903be070c35c41978102000c07a8001032e2f4c3ff8975129203a44bd81e916ee07ae0a483a112f907a64bd88d3123207a4099809b822225dc042809b087a15c42cd41978006064c0408001032e200c48e894d177a236c44380e304760214149885f02c603a42d589990ca216f40ac843d132d065e0018081032613dc275825d0a920a9c0cb80e909c60d12029c05300ce253c04288de836b064c438887d026a021414980670b3619442de815902aa223c21c8111112205245bb4197832a0c940f58193000214fc3f887f717661f843f4823b027e0a4c033859b0b3e194432085bd0b5e058c3ee809f182a04320b1c093019502060408003032e25d44ac80f517a600043ff8535011e038c42c809301d225ec02882fb11a604cc4bb8163066a10f413b8be900262d7c14481f7029206d213bc235019616ac328855a832f02040fe8bf10006064c2a484f709d615140cb82a504b230245ed8be903520784174800f002611cc5e2808d00a20a2407782fb00e204bc0a4831712c6065419288cf12ce257c4b680870931065e0018081032e2fa4009828905d2003c03480e901c6005c5ed8b5f0a8e13d4271839700a213cc2a281f7063611ac172419781022fc40018193046a0ba40718197177a24e4443885f03e2024c06585b10c6e16840c98bbd064e265c1918066832f151426582e9000614d4040808f01d2151c225825f01c6014417d823501ea14fc29e81f7063610ac0cb82770a7e14f4001819305d20204074842b17e207c443d893f0742250213bc53f0a7a151c225819309ea07dc215827703fa138c1cb84f30a8a0d1c5f9846b0b1601c42638473051e0b9415685930c82167c30780670b3a238c46f88e7086e0d522cec53f0a7a10ac04385eb074a26922c9c5ff0b5e0bbc065809310b9162e29f810f0afb00541724347832615242a3812d068e0a3c2be884a851f14fc29e8547089610ac4478891073e22120fdc0010ff50206001828f12ea00043ff85490a8e14fc040883703f606fc009810d025a038c4ac408180021ffc29a808f00a20bec46980f517a604cc040897702c60cd4033859b0ca2182c4ac833500021ffc074897b092b10f41ab428f8006064c27b84eb04ba0ba42a485470a7e0a3c41b81fb092914d601985490a8e14fc5f14495837e004c086812d01c6106a147c003032613dc275825d01020a3c20dc8950dca08ec48b428f85d2138c27580e9051e0d1629a8264851f0ba407480e303260a44147891d177a236c1938887132e217c4cc823b012610f446180ca851f0ba4047828f00621dc2147c54705d203a422580e3011e064c2a4853f0a7a0d1c0968b77021a30640a4800d0122014417d8495064a0a3c5e1874c851f019c2cd859f0ca2190430585af06b2032c11d891e8007000c45e4151862e122207bc167031d017e06780ac804f0cd41a089aa800f01a40368432800708f45af8981133e009c0fe853d051e0d4c263847303ee0ba40478151043e172400188eb03e207040fb8277011e07f429e84c708e6021c03d83450bd6017c01882b502c201440db82fb0baa180c177400383e2070413b813b00ce167432985cf036e000c0b0842f00be001c475405f9206075c41d400783e2) (ReplayFast.packedGroup 6 0x1246248864492a714742ec45f5853217d4296495189c2155a4a7c34d099d11de1768476929b105c220494b8a8a212a4a4c18903d5251e3238bd6928b11ac3228bd6928303bc18c80ea927f02cc1c3893b906e08ca49cc207099924de28e8326926b23a44d8843b134d24ce1c184dd045d24c65f28530925b09944b445f780f617da2e3c07b0b8d20b62a5882c925701fc0ab43ab8a1a0eaa494c07d00ad181e0128606924f07c40db44b5810e12d2491c01d1825236601288d88b27053c2c947e187fa1f8248fc53f021a005408580710662051c00143e782920f9a43cc03110f12476039832a92370d3c313491986da245e05f81949227191c296491183fa06a2487c62b0b952436009800d031d24260b381a692072dc402448db807e0312464c3f91191126e56b8adf09362b0a1d5c3b306c60eaa464c4010d2d209646d882514f9196618286588adf149c22a8488860f0c1c4ed856f13b90c1e18388c88fb302cc3ec43e781560f9a2dec08b0b79166e045859a91fb0db4191442f80fa0cec21748ed8a1223b247bc4ad043d0b9e20582e691eb09a415248f183fa0692477c3f906ca0e0246fc3f906ca237a476cb170ab9171e01285c68b03160429848e7831607aa471c39d054d187e08c807b0c3d237e30a838091b7046408989fc800300042ab465995e60c2c57f43a7874e14e432c48d9823201ec02b45c78232171a469c4f90329233e255886c860f0c1c1828b0a919704cc0ac48c995fe0c3c58048c788a2129423148c388aa0e5244dc89b139d12465ab8232891b1244276848c917f22fc53c8117141122fe08c811313f11ba628186e8917b14242ae48b986da10140738194916b177432248b1916227044dc8115137d22c645889bd022e270a458c119022626ea457c21f09a511a61118181094e11a2456c4ab051122ae13382190555229e18289de914b12bc2ab45b7844616da271c4e30459228e28e8b468cd70a542ad866a913706ac4e848978aae103416f4891885a0c9a447c4070aad222e0d689da910f1154247458b8a2e162c5a9482d8a9e20b2179c011002e2c440da41cf86a20bca0dcc16f039e06e2442c2b90661220e292834687cf0f9c087488182e2068a43ec3e9166d21ee05480d490f3022c0284297852e14c243ac34d058a0caa41dc4bd0a460d12230c45108c1135e26b84d9107521c620584468fb30ff43ec45d58baa04a2436c45505111ae61ca828900861ae2432c2d105b200622bec00d0af9217e0cc8ab6846302bc118446988d22d1411641518796054242ec3c107fe18c242ccac3142a070c56443978a460e5a42ac51d0325214e28f81928b4f169c220484d883614dc1c045e19466288c08a89e489c7138c2f0484b844608ba424ca2f022a2782420c45108c520ee1c1822f106f151430d482d8c0a0782410c821150120a64168829146a045c502482d905a29d2419c01d0092303c419482f8232044c4fd46578cae11a2353c6a7070120b6512811913e920a6089811513cd209608b8a0c9043284408a8a929037290454181171425204e101816f0349203e5b880ca901707f4403417582ea05dc27f480782ce0692401c35105ed1ffe50a802514851fee58c852c8fef0f6c1ac45a78a8611b2016c02d0b4d1fd610481a28fe3010c00c47ed8a4e13fa3f4c145014a03523f2c08d00c51f861b183af07051f661b187d88fbb105c5e484410cd3150c33447d9875e2f241c186170ccd1dc620485568eaf14840c94737813e041a394c36d032d1c4e25584d28dd312ac2ab42e784d612b42ab42dd85ba004417346b985720b7a353c53708d91a06202836d0649198e1b681948cbf0b540f4465d89f20e54144804305760b7a32dc2d5167d1966326852a8caf185c1c146538a1214aa328c6450a55192622c8457003119061b6828e8c7f13bc147463d842a23f231dc4c500e90a5e2fa82968c7302fc1924637876618c65f2852a8c5f0f8c31186470a55128622884a08c5300340c54627856e0c4c178461f82aa16fc02a4619807a0182309c03f031d182e012807b0c0e058c5c985908c0f046402a46058a06063a2ffc40b025917f60a280a5020d17e61e784488bef01542df81568be701f401480588bdf041c08580ab051d17b601e80628bd713242ab43438bd60ce41a18af88bd72c1c19b8afa88ff11fc24184fe8bcf154c26542c3881a155a160c2c3058213fa2f1c58305bd176626183448baf0a842ab45d58072018a2e9c3f708d10806100821e8b9f023401d8bec8b93053c2de45c782ae015c2dfcbab0b7d170e1a782f88b7b083459445bb869e0bda2dcc2b7069e0bc22dbc22d16ae17cc14a45b5887a055a2d8c2b705bd0b8600b82e08b5f14042ab45ab8aa6134a2d4c23716fd169e1bf80b48b3b167414243f1816a05060a083f08b4b0adc17c45a186a20adc179459f87e6176a2cec20d0689166e01880608b271594106828c8b1714e420d4583857a0aec27f457f96e20e6a2bcc33b06b115de2368543087d15ce0418864896b0ce425a41638266058a2b8c03f031515be1878b328adb19242f3446b8cb211aa2b5c6590bad15a632c85ba87df19041f745678c82169a11bc651046d0fae32883ea8ab717e42fb45458bf2178a2a1c6290c4d14e6314861e8a6f18a430c45358c7218c227ac6390c09138e31c862e87e7)) (q (ReplayFast.packedGroup 6 0x1b140c08490977f155c603812a9777239c1954b4b80e62d2a5cbc4ab172d0eee1dd8bbb177d2e5e46785e911852e165c2871296eb01bc5ba4b858ae210342558b8509962dcc2f488ce970b12ac461857113762dce5cb820096d312ac1ca4b4b80da087a2b8c7c90956140c1348b4b0816251c095812d0ae22f041754b4b84d21f242558503169610342ab8b73095610342b84929805224a22b8c50304d2155c2798bc50ae207aa5a5c2690f9212ac2818b691696155c2b88b7384322e14153457184d204ac0968b730ae12c4e27d816b16252d2e5a584ab17652f2e0a3810e96972da42558b4b017a062c00b845905be0a225a5c40716d21f240298629021e01a40ce8145169518a60098628978f010c1444b6984d21f24255850316d2155c27981eb178b04ac0968b73013e2f04020800317870ae400c4bbf946625125dec32f08ae0ae40f54bbb877a29044a24b698f9226ec25588c3080e0e5413b84d308ae2ce410b82df098e01c40208b68868708640f1433f867e0d0a471c21911c607725dac18b176708642694b73802e004c29f810f16e601c45d6c8b300052ea627c81ea974712ac5d14ba5816e2e625d0c25701c209725cac20903491f265d087c909562e5401d8ba3831611641444ba18f9212ac5be8276972b1f2453c4103880e0dd40818b9517372a641514b95880e0c8c08180188f770d9c1b187ba96fb075c2694b038a4e1b5c27f473196fa1cc23f2c36d16bd1a9e1b184a70d4d1f2601e87c90fca1c4a453cb03114e2c32370c3c508951b5e1138b948d8b1b1436b87d509661b8236bc8ed0dad2e6613280cf01d92e5e035806d098d2e0e215836d17052e5611480188f931f245c7c1d70e252e3626384d09717082c0d24b838856101c151810108620d4c26847b9882e1ee244fc0ff0251225e16f845707291f5644f88ec8f9300f413584ab0a060e542798457112d1f0605b80528f1f014c0768145019e043a1ddc3bb17061f021ddc78f0f920eec3ea4b83877e0ef43c647b988321ee25bfc22b0b052df613a86f096f710643a74b778ada199a5b8c0a1014613fa5b5c40d02592da6087805296cf27744918a1c96bf101c1474b299652257a3e8c1990fa1251e2058556917b251c45e4b5580b6077a5a5c3d501d92d161d6840b08952cfe1b9832a851b01ac034828c966713bc31c4b2f87a204921e6c51f07991e8e3d183f90f312cb61e888a293c327842314b19979a0ea241bc4a5106d18be1db862e908312f426546518a1e19421a0c341065120de2958b1910810e1641b83848837146c111841a96532cbc4c64b21817e0f2c192449f88a2127a58ec18509c7138c420490f921e06ca58dc19908f12c5e1e588a28c2f185c1f14b1385122c1e021818a8c6b0f4c451462f8a1a18ba311c34b06590f661ec86348c2f188c30b88ee95f70f4c4e74af990ca0a22574c395051217a602185e905bd2b9e009801706ed2b0e0368430953711ac332855c95330d2c1954a97858e22b2549c4c309952a0e10581a28c6f143431b4a8188220c9a4dac4ab118526ae4d589b494fb0b1c53cc4ab04ed262625589889483129c36648df801e005c16f46cf91be1b3a3f6c50308aa1fb251ac46f0a8a08b426c86308d9f129c3674a33894e1b42512c50f0a161c32511c45903151f063e083c10f051efe111850f047d1e2e108829487630ec41d783b714451dfe5858aa308762c3a1d8c77f07660ec23bfc7bf07721dfa1d8c3b10f15288e1da87808e431424287850b0e41284e5098ae9087a2a6a509c439086e2a5a508ca9915ce10ec5764a0d85720caa504c4a70db107a620680bf079207a24fcc36109ba27e2502c221045927f625585ae936713bc1c48b4687b32f5c4a28643162a0f644d949fb891e122c1a882f08cd7257c13a866a93f32f740ca49f582da062a4f3c1811319279615c832e8bbb2c6c32284db0bb9278626c84e28923124429849d18796273e131853a938707f426649c1882a26ca48bc40d122d1eae3d583f70f4926fe2a884ca8beb054c2fa4983963214aa31ac635130526f6284850b0f691b2e1dc86ca934301cc4d048e78956239a4ddc4ab099526d64da8790937312943ca49b791ee13423fdc4a50ff611824dac3f70f251e7e1fc879e936315144d849b3896614442ae4651844615d432849b189b208b24d5c3f907fa1e724d4c4e109ca12224d2c4170ab92686036899f843e13424cdc2230a320fca23bc453096611da4ccc3b70f79265e60d84d2932b308c269499384c21d5a45ac8b50a5d263e28e8344879b0f345a3498d844608b24c4c17b118526164be832a930312944c048e7802e0044473497d80e601b44be498388a612cc24e4981894e1b4a4bec21f129d239e16282b911cd25ee05984d692670ff4200869889af135c4994977894a1a6a4bac32b069a132a4b9c94f0655252e059894a92e31494193496d877a1e9a2d3c4170b4d0afe15f8349065518b622884a50c5a118a45ac2231169083610684ce92cf1244295496380e20a32250c4a50941257e28a82750abd244e229850b0aea244a0bbc2c505720a220b4c17702d20e524a3c9470ccd167e111859f109525660a280a5021124ce295864516ae185449949138c8a14b231ac509122618d249dc45512b10e0e49d838292b3147c24445db8bb608b24aac3d30635) (q (ReplayFast.packedGroup 6 0x1ef628087bc905b005c008882c9777269c5d6cbad06120c2c4d68811177303a44b74bad85f6140c2828ba585ba261a5cbcaad156e06b44e94b8d96260632375c2750dd52e1e13a86e2970b29bc2694abd860a0bf44eb4a6f811e28be01b8050943f1ae416e4a0188160f824f5c4f909de2af2412c82513d521264248a1e93ff27fc5378117145d27a603c88329307045c50048bf917e27a23a7c8a301d22152343c11502ad11864c184608d0b1a1c1fd83f90d091a1e34384010e9d2e0e29e8556929312bc16d8948845f0784112c08d00c102c611280b1045d2c6e1ff846a82cb057c0b2822c9633140428283b08f87060c3e14ab58a1e2ebc4c647bd84ca25ba26dc4db04591ab6281850503061ef2351c5030a021a8c35646a9810619a2351c5030a0a1a8c1de86a89557153422549118a4e097228cc519163517762ee8911099908ee55b8a5b04762b3a53fc05b03c50b0e282826b05850b8600782e094ef0824124888089ab060c26a4a6d895e0e524e6c4bd1375226e536889b139929b653681af035a2aaa536caa903622ad209ec139027a29b2309c1670c2529ce282853f080a155a51ec3630a262f2420b83af163128c6201840b0211018e018806294432eb415c800293e7288453989f2945b10340ca41298a9e15340944a21823227ca4f8c119022627c23fac16704aa1fd2103c207037d281e13e83269407100423549f793ee045c0898a0693ef27dc08c8a7693d328844f449e39406278a4f5c9eb145a045451e4a29944e045451b4a21947204545144a039442045451849f39406044c4f94a73822e29ca46cc119022e29fa2dfc03513e9056e03d811911b216fc0ad4b7f804201220d4c1a9034a093c0b84b7784d204aa527c135149d007600e804890f7053443d419180860064169819096d7005c00a8b7e96bf10243704b4589321662599c035031e062c509c4af051116d604385b49423243406a4203942628420b7c16f0406068a24ac3030929019e256806693c3100c20f83228bbb082c0d444d58bba13544f045dd8bba14b2590c0b30802135a55ec4bd09112ac619a83588323010c0c84a81833e062a2aec50b09661572162c4f906460a8c1628a988ca714fc54042eb84ce0baa23ac47515a5025600f8095022601fc07c8653009123f620288fc88fb066423e4a81880e16ba511c26f1501282616a84af10d9240e03f8163003e240a0cdc19b08f118e62068638934302cc425415580fe05545dc8048932b0c0457a497d881a2d024b3c2d51159257e4af8b771679253e32289398c2a2cea469c8d303d5246616a886c82eb05d40df4897890e2e2a19fc411067d1f962068b20893f129424f47d58a7a1ba2230c4a508c116f60a785bc8c0f01ec30344c1895e1302394c4050e5119a618580230091158601a8b50887f10fc33485608f1f100c3c747c988b60bc23dcc553099d1ede02082de8c77130c31d420d83fe08323d5c4230bb109f613f827d00e91e3e20f84468883054c1ff84408f172654265476b807a01040294767819e096a031c08b00c51d6622b82d305110eee1dd876a8eab225c13b46d989661d9a367c4fb09da0962329cb870b1117fe02987e901d5121624284fe8aef19143678a40891f149c247432f870e077a0e4c32f0005000600081c904d61f2405f8b6a898311640c3839482d305a40df4387898206fa000c74b039209ac3e484ab0a060e1c00089470bfe04ac5df853f016e2f2c03881bd865a000a000c7c9039209ac1c38577030e12ac28183d5076206f40ef809b000106f60de8754870f102c1c383d507622b6a2bbc4ab03c2078c32983948ae311645b4438789560e1c2bb81c90f9209ac1c386d9030e06242b8840b09560f543aa809b174a00623aac1df127206fa36cc4ab03c2078c0f58653842a11640df457788ae0a22222c0b700bd0e1e3a682c70ae20994205840707ea072413587c9095615dc00b856b09a6026c1ea842b0762194c32286150f1e02bc1c384448aef072413587c90aed171e55889dd035a2af22bbc4ab05be003c0c4856b83c2078c10a81be888b1ee45874211882e15da0e4c211119e111416984ab1186010c22a81c9170a062c0b383ad166627ea222cb97042308445a281c887770fe43b443998a162eba108c211073207241d680bf0d010e661d881c884230e64255857104210e662b881c9170a0eec1d68399088a13e431c444589560e54314810f00de01c45ba8b8c877726ac1dd874a87b30f1422242118422179a0e4c1c90e9908465b984d283931d2c1ec85710a1214ac327855b0c8a15ac21a86bd0e4a129c1088181180a1e2c0e48967026a171a360c8ef0d8112460a4805287b30f642488b8509561d543db8a090db21d641b68195051209dc0618a228eab0f642b88491170a1b643db8a090eb20db43aa87d48eb31eac0c08a3486df0b4c1b7819487b312442b88b8507b2233c3aa875906da1f563f282a302922e0c5a584308eb31d2c28486bd094e18c420ac74507ee1d0a1ecc74b082a12445c2891907b1105620a874a8eab28341a689a0882b12444a783d90fca10443ea43d98faa1054519875507b21d6220ac4150e85253e2b884ab12fa2832248c74b09221c4a362c4ab129e2eea248c57116962dd45c287c909562e5c5dd8b730cba179c095812d013e02bc0878b5f0822) (ReplayFast.packedGroup 6 0x1e4132825d01c603a40e0809d0a9a153c09685010a0a112c04a843d014a206442381190d420ecc35540a590ce086c25681c10c160e8441f814f1655027641e888d0c16218a04ac83910c2182c4444079803e153427084e9043608640e0825b0c2220ac43f860b10ae00cc072805112d20f844b2843d0e0100e627084e9043201e401c84e909c2140410c84ad04ca0974265801f06a218f40a3881101c604a42cd4079839a007c10c80791022250c44989a71322038c0f78133010e0cdc010886680f31384274803984b61ef2010c0930af5007e03c807f12de086428082650042092c12482350072007c00e8bbb16fe161c5c981ad0a0a21dc0b1839b10a2228408f802680f325bc10c850104ca0084124801f035a2312010c8e912de01e4070889312de01e4073886700fe007c10c850112de099411a80210d5a058a03cc039039a250c01c80470a0208644b7801f04ca025403c80ed0a0a0074013811f046a07040b0809d11a221bc0248898813b140410c896f003e099404a807912fe007c0b08039008e140410c896f01da141400e8027023e099411a81c1013a223445b804980920e6a04ec1350072011c280821912de03b4282801d004e047c0888265046a027449585c10b46057a04ec35f003d01e606c824d00f1025610c850112de099400f80470a9a02bc076824d056206b44904079835a2142024c5ad174e249a01cc01f004208645dd8079010601242c38b93007220ac2808265013a08d440b809501c2207c0b18818812b153404a409d8a9a039c04ac2b1107900e603c8083177600e203ccbbb038227a441c4039838220ca013c0390189007e10a8219003e01fc03c88c117e6207a00fcbbb003e007428281c1004e025404e88d51062248c088811911b6216a04ec1cb105a140c282804305c9025628288c111f2208c49181110232213c030c0410189009e0eb890a803f085410c81c10046018400f81d712020c2c0248bb70b1e183c0138ab111fd009e0eb8901003a137c25a890706960cb41eb83e9113a04c42828049012a161c2c6884f004e11c401c80c5022216d407c89050132036c439401f8382086410a8061004600742a6854f0a0a007c41c88230616072c41680490b1e137c25a883f013a0d4c558883506620f5c1f4881d025604c404a88db102d02762bc8842803f00740e08bbb0046027400f8900813b008c28280491246162408881191756236c2f9886080c3008c46088dd17e60c2c40f801f982217ca00ec5030a02086c10c800d121a029400f809d013e033413280b7046a0744439889d11820e6c03f8b310b1a2eec00e806110450746052801f016e003410d81d100fe01e4030881e83a3033400f80e70a9a0744158c44b0b65074610c8501019a099411a801f01ce027c04e80a5116e2eec446857f16fd057e449839b1175033605280cd00fe2332066c01f013a0294281890d11e6033431e8333008e005400685010a0a03c44b289a305c6256c496830b03a1033600f809d10fe027c4548503121a23cc05280130a9a139c10a80cd029e25ac19188cd00fe0ce44ad892d0562161c0af8b93122a18941cd43398a0614142be42b1814a007c04e8503121a23cc466807f10fe0084048892d0b0e0fac1d282b112ba2cdc4b040cd89c213a412c81a30fed007e05280470a0624340488501043219a409780cd01d6099411a8339109e21cc460801f019601fc356cb310b1a2eec0244339814a008433484e909ce033405682190a02029402380eb04ca08d40a4812f0d5a02442a6850511f6111c1ea82fb067201244078888913f225c26543398cd213a427380cd015a02940a4854f0a9a227c10d82fb067119a635680a50a06243400982150cd2033c07081a311e61fde0d689148cd3140c48680a50d5a18f447d8333002a00344c58901109e007c3fb83330a06140428282e311f20c2c0e8866893170294356863d11f60ccc28085050042262c4d18bbb009207462c784df03a20f524d1c0a500420ccc3fbc2fb0fee01224c5c63d043612b44448b9913160e945e489a297330d44265492d97762dfa47dc08300fe2372356c6ad13591f3e280892c8d5b029410c83ad0a9a112c02386ac8f8716cc47946ad875a140c48685010b662e6447946038b6621cc1d188fa8b67140c280835f0d5a0ecc0c187ce86bf140c2808505075e0edc3e140a58436003405280510432085425684cb06be12fc03a80cd025e11cc17d8091134e1ef44498235019616cc3018bcd090e264419b82ef07460abc4d68319130d2f3627084e909ce244412d814701c602b21afc4ad099600541af8bc186a20be21afc21b014a12b41af80e901be03945e48bad92d621fc1d2895c86bf086c00680a500a2140c282857d063502964028bad0fce086430882350122029404e809f0fbe1f8c09c80cb0b66137c1af46118a0209943fc435f810e0d7c21e880901ce1fe2052c219043612b45e487db0fce021c2a68447101a12d421d860f0c22168c2388137001a055c0898bc111521fe4052805110fe03bc1d2831712b92f06281890d0a02099411a80cf02c621cc05986ac8673140c486833900422f0219cc083001a070443380490b12163c5d584df067223943038061107d0ce619c8358979313a42738b2b029a05240564bc597ee0d625e0c01f109d2efe409880b03c1))))) (q (q (q (ReplayFast.packedGroup 6 0x3f4347443788722a8421b877e825704ac028443988721dfa320c79908021a7a312c353099d178625785e109822192309c39f07422972308c4f109f6122a302c553136a180e0ea84d28b1715541f043b5876a0d9c209858a8be708a402f45ef970e1cfa145c3270a86104422040c5818a03b2106c20d051517862f08288818b005400880c48bc319240c482768bbf19e405986e68b8b1a3c05987528b7b2ce403045b38e8a0ffc341407b80f601622d6c4fb023d138e0c184e28b3b1d041de87448af713ec1148af8858b15542a982c503d500c6018875e814b029c0524511857e0a8a1d3c50d06ce104c1d340c18172030400c435f826215ea12ac51106bd01e604380788207144c4d240138026040a0d8c4e5036107c612a81f080cf08640334343895a0d0a2c7c4050c8105160a28b6c8b1312b44714587895a15aa271c4a509c5040e00681028b07129c58e434384ce0d0a2bfc789082e1e122bec03f16a115ee03d86868af3069c0d2823503ca15ea0d8c4ed09f613cc0d8456d8792197a274c36109f22a5c1c0443f882e10fa161c4ad058508fe2b6823e89b7066423d4495834a202c22c8394890b0874389447d884e176223cc51f1276221c461820b16c1118e19085a5063d0fb61348bd085af030416b81b487d7146c176847c87d3140c45243d988120f621cdc5050ee10e1e0cc8ab886bf114c259847886b317bc156425b814e08aa12cc62911b5047e12c825b0412047a19cc50f17cd0cb601482cb168a015a0c2c4a9030a18ac5ab84db08c50be61db853085df06340c784ad1841055e099815685c713ec114822710ca22b215fc107021a052414742b185820bc2142c401127d07ce2ce832683e3052c10482848397099c0e54109813e04220d8c2c105e906be0d781b1139206b454741b1836206ac4e341af951627140d78a8883df07bc5468ab308762aba0f7c1ef03e206b4548843b157d07c64e5843b13bd07be4458aba83c312b45d941d185aa06d427c88ac839b177c4f341cb895a29ca0b8c7e900a5058627d84ed04ad057e0a3805282bb059c405818d160e233a095c06b034504a60b38098823f05c40d240f989021212066c44b0aa2134a052c14b01a9027615a82ee8133160c3f8405585e201b402840498c76133a01cc9f30bc100c639682750dd9009e39782750ddd007e3988762803b01f419a8bc500a9005e00f80170fce005c2808219003a0994466401d802e1384274802701d20374470886f02520e8c1d0825d11ae23940a7801c804f005c466401d869e18f200bc01f003a1404282821b0432005c11a82650c22009c01980d700a20314072887f05f604443e7813312ca021c21e85b50b8a137c03c835d12ba0cd415f8960804f08642808017046a099442b81c1004e20ac303859708e2046400f86110a9a140c4b2803110fe037c3e7844b0f8616d40978a108063181c2cc84df0b2e11c408c802500f614041328505026617dc2da84350f9e0f5418b82fb12ba0cdc1ac40278432140400b823504ca215c00f86110a9a086c25681cd03ae21e4018892f11e60f840b085b300561f3c06f8317063221fc07c896512ba256c099809312ae021c19b82af03e22e0200bc01f0432070401c809d019a18443ef801701d61f6c124860b02c61ff43eb85ad039a075c5d387f302561faa00bc219003e033404e87df100a18440248039003a1384274854f0436085425680e704b202640528bbf034a009c00b833305f102960cf889e81331384274809d0432007c06686110092039c12c87df100a00e400e854f043612b44008337004e2efc0cf8099007e181204cc0390432007c0668611095a153c5df819f0149009e09980870a0a0734013811f0fe604443f18099073615ec2d181f30b8220540ab85c908762032066c04901ca00e4066804901d202742a784ad02be05bc5f4887f11e6215c0f0815d0126058c01588790b5a0c5c18c83ed12ba0abc4ad415f8072033402480e9013a1384274854f04360854256825901f2003c01881a5014b02940f040f981d2014418b84cb0b922eb2066c03501b10276024801f01be0332024c54d0896012404e803912d22c6402680d90f8502961c384ca813b029407840498072007c00e85030a020864132824d049202743ef80ed0ffa184c3f580f90a0a07040e680270fe6047c0b080490fc503e62a784ad17e2078204ec0e3007208642808265049a027407c8862813b038c280821900720994124824d038204a4446809d12f2058c0e681d70b5a24f44828ba702570584493412984321404132824d01f312b42a685010a0a112c1d8804d01b2180c265809586a2025206cc50301ed025644b8487002e0be201cc01f09c213a42808219095a070401c87ef012a248448a826501c6037412e885110ee182c1d08827124a16f4265409581d2245201cc01f0072025405280cd81c21fe2052c219003e1844068863d0666140428281c110122aac1d882fb100a021c21e835d0ff2183406c8bab0fb6181c2d987d703ae1faa04ac03901ae037442b80390432035c06f8aab01ba007c10a89690a9a153c10785b311e62fcc096882b02321a8c48788c680f30cdc24a40398072007c27084e90a02086c10c84ad038201e4132825d012a1f7c3eb860b0fb6039c40484cb0b920e84406409589d2138410c85010072) (ReplayFast.packedGroup 6 0xfec3c8476387ee1a623b0c2d514f1184627e84f1110218420a5c587024613e427d84ed015a05340a58326804f009c3b04491892210b2398c4290b1d1cb64f189f1130629c2391c79f0f291a6e34d87948ddf25b44cc43a1899612c41d046ed8f8e0ef43e946e18e2e0ef438646cb8956140c5a046ad8cf60ffc380469b88021a6a351c6fd080219ea350c7d500011a562b786808d1f129c364468796d60b7a33cc26b07d119a65e085c30689197e409865e84af149412f8256825b00ec01f812c8ccb115444382b713f5093612680ec8cc7053412e428185021314441448985a6122232fc1a503fa077214dc29b0aad122622a82db0911025604a831e8cb712ac3c5465996961e2a0f4c2d503d1195e0d28b8b138515862b0886506390c860718320803b0c5400e88868c6f28cc1de8a408c1f0ecc35046018f52150442e869c8bdf13ec58983948bcf105c22045db88b203020d4c1fd03510cc62928283066117562208a23169917062018556869723f41a5856e8b4703ac0778195079228ba2bcc5d516ed15be1b6840509a3144404f82a2897f087426944b580d22b0a246c5050a7e0db427f44898a0a2c44581448191ee2caa239c9390cc9119e01d805288b7152c2694095812a2442227c43102920a8a21cca2f01d91066246848b069e1f221f6c98108d5033614a820f01990f9e1148766833f067c24743a1882e0edc476435786ae1a421bac3b30f050dce20c857e86bf17bc391435d8a0a25f21abc3fb0ef10cf634883ff0ef50cbe1f3832f064d0cc62128326865f163c5e542e593f21942156c3b70d95057e0f9815f064d093e20686e0847b14345f34065811a0192109c41f13c22cfc1564205883e21c20f3c183089e088c4cd85da83cb09ec1f641d9837e081c1028346838b098c42a41c387962d1a0dcc41f0689068e11180af17bd06861b1865682c71014331415d951a272c0d68a90815302a453041518152297a09ec13d13b6265457f413d8cb22af44ec413b89da13bc1e3865a825f0f240e8412b8a0a2dc41c6857c823311640b38394822f2b7456980f9874a296a01ac035090e134426581b901f1036606c884881f303ec243849a81ef03dc08b8115147503de4f68113141503664ff8119022627ba065caa11436182c5244091880610241bb4055942a046454a403580aa003c01a8055001e012c43c8487003a068412f85e70b0e267a035caa5087a2c3201ac1a300e60bc2012c3150cc1007601a8167003a0144035806d100e00945fa809081572bdc58082fd1615009601a8167003a01440358807004a026c0c7809108ce062c43c8605065d009601a801d00a201ac4038167004a04aa00ec167003a2e2c01a818f11e2062c25784cc80b30cd41ab8bf700b102a605483a507422b82054cae307462bb2051c0c10369027629f84ff06ea0dcc00c401d803a059c048c035031e1154599408b8d2a1a7c4648636811307542d5402582ce15bc0c7401d8122007453480dd15b1007601a8167031e2fc423382d10116082c5b081671716120400e8025062a02440a8803501b215ec43280890fea02a40018b0281130b445c5848108e6082c19b82fb112a299c52c8a570872028c04e808903ce29445ce8b9f025e04f409d835308661594531408b803a1342012c167004a022c0d180731419022e15c8167019603da012c2b9006a059c5e180d904162d8411e86d701f100760b3803510162f6c0fe815d031e032c0ec82d1003a070c055401d806a058c5ed808b02ce063c0ae81c11016032c24081d701b20bec4758a3f141e2a7c051802511b200720b1cbdb011600d40b3818f05a205740e0880b019611cc0eb82fb062a0c640488151066e021c25f84bd0656058c03c835d096a29ac587843501a210c20b1c2fb0c1e18345ce8bab013a291c3038a1882a3299406e8ad281ef24740d2409181220c6407b83a3154503de0488315153902ae1a683310af610e2051c2d110ca02ac581409197e20bec18a83190146054411a80c70116059c01a8091100e11cc065818f01de0b445c884bf0656197c04381330126058c30080f683870d3445940f781ee2b145728afd066a071207bc3370d45032e293808b06320c5401a856f01ee12242a884f908b60c941724091862a0c640518151046a021c09980c7011600d403981e5041608240fe8a210cf2197c04880cb01262c245808ac715de0cf40e24151810e04cc0b3816f17b6068c5b1806b03ca082c33c80cb16022b1c57783370526084c0e081c30bda2872065c087026610f41d18ae5160a0a4c19d8b791195028e18c831516160e8c57f409182ce2f0c11480d9031e03bc232824f09fe0dd44f2408b8116038c56c408b82a2027c04886690d1e04cc343823506320c5406585a30b82028c5808a87087a16d41af8111142e022c3e640a3812204cc0438229006a059c19b8579074626bc051415182ce00d40a846a3813a0e8c58446798cf22b2a051c0a30fda063a347c0d701c6296a343c16717b6068c10584d08cf30e8c566466981c62a520a8c865031d03de0a880f68cbf292c1d18a4481ef00d407b41518ade0c54436413f871a2c9a030c8db00c207aa09cc2610a420542098c131027204cc09f8a748263197c098813b14a5197e5278a4c887300640d281a306ea1fb207cc34d171622141ba80f881fb)) (q (ReplayFast.packedGroup 6 0x1ea43d0869d0c5e044c4254339871e175a156cb5f136a0ab419e83390732142c28786ad0a310e66296864516ae279c3568be6867b0ab419e83990a5e19ba1cccb5f0da10cf61568b5f0a622d642af42ad936a2d7c19e82ad07320fae1e0868e87331c043d4839913cd0cf634785310c8a2d5c19e864b0a6a26d436a86b50a1606641f582ed092611ea19ec9e70dc90ce636883c1067a0ce4359455f8302279c3568a348a370ee4399451986721c5c1e086f886af0ee41ab430f861e11aa28ac4a70d822902284c4ab08b2195c2e344f58702290226dc68f077e2902254c4a90d69128625386bc81a71494069449f827a0c7439944998c9202720bcc4ff02f22c42069c28301a60972243c0710655118659a821f009111062cd813c819312b4064437b92620dec5f3442f8a36145c38f40d581aa10a409343ff875e1c3a1c3c2ed070d0fe635583af0d490fce038810687e3154c32481ea87d327dc51489ec876b158c2c7410b8216051c0a4832686fb1e5c1fc87a086f7142c28786e08237046c49843738eba1bac395436f9006132a1b5c6e504ea1c921b3c07312c50c0e29f888e847f14542af823f0ccd02ae055836715ea0c0c57943698f2a12a4366436786120bfc57f435993aa2bac1828ae4845f08bc0ee43418ea61c9c13a86e6865f0c8c093855112e90c4629f85c0861f0fec186c3ff0f390c2e2d08306837b14fc0de40d981b222c2172caa1060a2a72165c8bf11620c044fb89ed0596045451342cb946e0c0451c42bd857a0b2c186830913b50b2e4eb830f15e90af657b8b0b061627720d6c4ab08b207aa06cc0d9035a1cb215ac48710050ace2098b5282b30dcc2bf84130f1901fe03f815884e7274c56c830515a509c62dd8803131d08e629f840707d1030e16d80c302c5084e1b8832e8237150408d83a70a5e0fec3ce41e988ee1e820dcc3310a4a100c20f81b906b20d341958213002a041a0e8c36d02820ae415141b787f61a620cdc50b0a121bb2005c00b0dc905fe286852c82e31294381416588a612cc28c40cd94020002064c63d14fe01d204bc5e10d41022e2a0808a805f15542a988d280570ee439a400b8e4a002c01780c902e22ad40bd83ad0ae22ad40bd89b50956143c296864516ae212c01586430446193c2ad852916d2134c2658277019a195c22682bd041e2f0443a827304e209941f9829915a62b5c56c8ab7012e021c15a833702ca2e020b8c50f0a5a19145ab884b015e2ad40bd81710ade26841db879282e30eb408d82d50ada06d42a88ba882370ee41db877a8193143c296864516ae212c057802f075a002c29480c91402099407980ef10f205c2064cab502f626d4287852d0c8a2d5c42580af0b3a088c1d6863903a20d8448983b90e7502c64f386dc805f0324058802f00162ad40bd89b50a52099424c811b1642143c29686430c3a192c29a869104721a7208dc50f0a5a192c29a87970eee046c229860e819302c4017800b14022ad40bd850f0a5a19145ab884b0446102c29486a1136a09ac064863102fe0df4489874882ff143c08ec52d0c8a2d5c4f386be823706643cb40b1801600bc2948ab502360f54058411b82f615c44da852914f205ec13281a715b60c645cb40c98a1e14b4321861d0c9614d42538a4105661b22058c52904ca2b6a017cb5f005e143c0058ab502f61d844da80b1067a1804287852d0c9614d416540b18a1e1c9455a817b001626d43b0802f0a5a088c32180b10192046c3d4879d08a60d9c4cd411b8a1e14b455a864d0a86192c29a84410bea104c3bc87a108a60bb40d5847a81931a4434c869d0d2e114c1da40b18a1e1c9455a817b001626d43b0802f0a5a19145ab884b015e10140b1836f058e050407a850f0a5a191432185e50446032431884a7156a2d5c425802b0c9614d427a85690d061ccc3a4874502a60474229819b0a3210bc188402f801600bc20a8ab502f6143c296864516ae212c057816300260b6c3248b68805f07a4294800108be2ad40bd89b50a1e14b432585350c621d24253858880170b94017800b07661e52017c2e50e4a0dac1bd802f0a1e1a6c318402f8a1e14b43228b5710962ad40158633094a1144017858302fe18c432880b107f6046c1b4829707de09c42e88609036e127c1a084a086f726e4590897686d71d1c088802f8a1e20dc230802f0a5a19142288b57109605fc328837b06d20dac1f840c984e6032412042e596be136c3a3850f0a5a19145ab84a505ca118226dc00b076e1e9a24cc3cf15b50b2e22982ed09b50ace11c874882830db45cd88fc8017143c296864516ae212c55a802b0446129422887fb02fe0504501857501620acc005849907720b2a0a0c02b0a5a191422887fb02fe15d404b82b3028200b2363c1831319183e176847a8b13114c0cc847b05da1aea05dc0c301761922297c3ff12610eae25386c686f7129429786430a1e088c1bd863084730d8c287845312260bb423d8239075512de2538b1a85cb0ce41fa82e48337114c25b819a88bf14f416142bb85da0aea1d3c7630d2d0b9645a82c708be0b9215dc3b7074d09460a3810a827f0aec09f4013802a004a052c25101491256133858883fb07f424a45838446160a2b7c3b70c1d0d2e2b7832b00e21cdc1a54767935624c21bdc4510ff60dec1f9437587720dd2045c8c90116) (q (ReplayFast.packedGroup 6 0x7de5ca8b8b1691032e0658a6883e313e44a48b1083d72dd45a58432825f12ac4b3812f0eb2176a0ddc527119e26d43328043150106e60c1862c836f11cc08141ad86c6145c426414b874e052c186406f80de01c4263417989d625420bac45d03c205be0c6806681a3033c0684141880a05020b0c53d06b9034e11480d282970fdc0db413b82762d7208fc27b04ad046e289843e8203104421b40ff844e15ea061c1a904b902f61df897a80cf078403380d10306030a033c0d109aa019c05e84a881a301143a340cf894a1352061c25f155902f62878bae80cf1b1c254402b876600aa02fc26b047101164da802f805e017c02280670ae202f45b485e104d612bc14087d51526032407f814a817b00bc022805f0bc215c45b484af0236019c27684fb09f209ac32f80cf088a0974605811e80bf01143b08a7900ce0344292804505b20b1c02f802f16d215c427d80c3017a0eb45b484ab05b2195c2558a9309f60a0432480d300ea1c4c047846281a3017c02282d9058e00bc5b4857109f613b406189ab02c202f2061c5030026126202ec2d305b61b5c0098649091901160ba802f008a14f4161857104d612ac2c3805d0ea90116255802f008a030c05d81ea8187011416d805f005e019c0ba85250a5205bc06182810376046c255850302020eb431c84f909fa0342080c045005e017c03381750a4a14a40b780c30942105449840d1817e0a04292853d02f213fc1c480d108c225c40f8824901dd030e00980c30c920fc424682d30dad011602f80450a520ec42508766817b14c42bb8766808b05d40338281095614940178503002611f418181ad07e20b1405e8101024201d40258044835b14a402f83d5076212ac5b48755006e14220bac1f7005d017e02f8a01005d017e02f824f005d017e53c802f00be102c28184ab00ce149419882050a7a19e408d82c71672043c3b585e30442112c1d685310c8a185428a846b02ea142c1be41758a62191430a85150c662f9c1dd837d08a6244c0ba84b11106133c137820f0b0105d624e83dd06c61e4208fc39d03b9016603e805880bf00bc20584ab09961e2c1a98446805f05d410e8067023606e410b84ab005e14940fe81e514e609b402f88b9023d00be0178175843a028e1db8744805f087410b8067050206e4298864f0ab619342a184a30a4a046c25382190146017c0d681eb037e069427d845717420304137802f03ba083c14a872480bf0b6c16983890722017a051c4a3037205d4051405f8502149429e85030dae13fc22c8649034a034c02f810b08fa074e31e871282eb019c0dc82170ec208740f2852509460a0408d85310c9a150c327855b094e08640ba855505a60b6c321861d0a7a1b5c117836103a61a5c34c869d05661a420e9c06702361494298864d0a86193c2ad84a70432079429e84a3050205d42aa82d305b61b5c117838d09f2042c5de824d15aa206c24b81d31581093603385250216140c292853d104a074c2cd824d02f1034603480d1087108be28184ff0bb60c920bac2db0a7a140c3ea822f071605d210cc3ab043219ba10ecb5f037107f6298893103fa191210cc5d51465028e0f581ad09f2115c051421783721d8428d874d137a06e43b0852b0c9614d43a484770e6507f618783a683731d040fe80670a52085c49981b90115085e1d985310c8a185453e8b3a83fb1d041d981fc842716f407641fd94f21d044de81fd08021a0a0fec2c7129e14aa0cdc4ab0cb21c4a0b0c19b0c6e2f9a08dc9b5023502ee27c80bb1459046e033816102361c4c14f84ab16d229e42b8865709da115c16c83e70031072e27c84f30b5905864da816100cd046e033811b04f626d40b0c25f02c2084a08dc5290002072c10c811a83cb1a54340872905720d2a08dc0670236079413389b504be12ac0fe81cb042e0a740b04217843a29cc152835704de085a133cb5f03cb046c29483b10236136c08d83ad06ea112c1fa8944839714a400080670396046c0f28b5f075a08740fe86c50d2a0d5c4a2421d876e0ee43c6421796b60ee40ac41fd87d628ca0f2c52902360ec4033811b075a2e242aa844a8237019c08d81e5023607de294800083a3102c1348578823726d408d41af96e2018208dc7130432046a0b0c2a50aa62da40fe81608237019c38981af16be12ac13b825f043a28bc08d838f072603ca08dcadb07120e442d185fd03a2128408d41af94f206bc46f8713043a085c51781a5172d072e12f81ca823f152428181f7005e13e427d80db023d090631284308427097c15441cb84ce0aaa0d7c25f00cd0476277821280cf002c03385710929019e033800b023a09a4294816e823b26d40d7811d135612841bd41af80ce101c00581a38a7e1b2a08ec067023a09a4005416f881a1d84350411d8956140c601894680cf019c0b786fd001604740d18342823b26d4033816f144a04720d1c4850c3229e20b7c3b300ce05bc35184d7016619ea0b7c9b50ae2069c005850f0a5a19145ab822317be02cc4f3866f04320d0c2cd889a818f02cc1c289a080cf1d84156800b04ce2d7c1a1821910f2019c153826f0dee0eb428782230a5a190c2f28241018e068c076406780160ab4033834310f208640e589b504ce2d7c153816f0e021bd438282bb0dfd05be137816f035e14c432185e50c8a2d5c4da87bf0332) (ReplayFast.packedGroup 6 0x62c17383d1058e05ec1d6869f050a1e62003c09507a2007400180070a4a000425583c509da0e541448b390106070446d803c8107025400e8003078a00ee25584ed15d1001e04a83c5003a12ac00184ed072a0a2406382df000e002c15b83d101220036139873c800700742558095078a003414480c711be00fc001400791561952001c095003a12ac006803b00060f1432e83d101220ba428184ff04860992001c095078a0074255800d05122ce401d80c705be0e5435c8003000e0c9c1e880010cba140c27f8221056e0244073817b04ca0914086866509a60894154873d040a1a3201dc4ab001a0a2404a83c5003a031c59c88df072a0f44003803b064e000446d818b038200f604a83d1003a00042558289078a031c16f82b70d72024421a84d304e6089402c403b895600341448095078a00741ca865d003a2ce404885030186236c0fd80eb014a13fa006c095078a007425584f308b200343aa803b081619e40c5403b88aa11642558657003a02540068091007600f44ac80eb007e13ec1e8826504a22e8201fc3c509562ed43aa403b812a0f14255801d001a1d5422c80e70076025407380db0a06003422a803f0396002a01fc095015e0f14255801d0eaa05ec1e883ad0f761e8c1c18798807b02541e284ab003a0034279850309f6178c22a81b108b2115c226865d07a2024401e80190be6002c217803f0f021e1c34982c50df500fe22082cb0d3d00f627d84ab0eaa116422b865d003202b4070803b9156062a006c08b0122025422c800d007a12ac13b803f08aa195c01d80c3021a00740d88007021e0c9c08a8555054a04f43c580e1066604c434883e901ee22c439688290d52020c0fa886a822b001c223410f88aa12ac00e81b10122134c14f813d00721a42045c091012a0f4401e84ab04ee062422a80c3003a06c41e280070116134c1078b4b027a1e2c3478765064e09bc58f40c3800e21c201ec00710e202541e884550086011401e8457003a0f143db800d0362116404884ab01860454086810e822b011422a845909560452061c09507a211540218045007a115c00e83c50f6e116404884ab0186045607589590229030e0218045007a115c00e8095078a1edc0068455095619741e88091000e140c070844709a6099427981a901861a7c06c81471461045632b80d90d3d043e1a1825f0cae093a063cbc70729025600384488123007400384ab0a0602441ca8a7909e613ec276803707b2178a048c01d0956026c269401f950a045454a401d8bf2001e00384ab003a0d8421180c6803b024400386230956140c03480710292053c0a6842505d6000c173871309961e2c4da88cf0c0a173c00f85570736149c221810f003a03fc04a401f8016099400f88210d19043e0ce82128123001c255809108461094063c63d09a50246003862309560d84038814f0006024403789ba812312ac28189b5119e049428f83cd10a60cf40c48665078609142f140078956001c048884106b9024600384ab01222cb40f5836100de1332048c10f0e95001e4dd833b000e043c42285c9029201bc0e889b5119e0b1c5af8091033a0f34320858b054a097c3dd868d0ea2031c3784091867621140a4806f0c46001c2e4800303a22d7c25584d3136a233c0a68503033e110c5c686290caa024423f802c833f26d425585030bae0964075410f821e110c1fa84ab137e134c1a9819f040207ac04789cd08c60b04347823c833f0d5c208833b117a1d32087c3570c4612ac087833b06c201c40a7814d000612ac281804508221e2c269844b08aa233c2eb83ad1236010c476818b02ce067c11d86f286c3001c595433b89560cec269410f89560114281800b06c214f44e6842517060a0429284cb0896201c2b2810e86c312ac1aec1eb09a5043e32a8629021e2e8413684fd0dae15f42334357896226ea19dc423084a2d0a108c70d13ce1b6a0fccb4304d906863148b688043144c20b8363075e169c0d0821108da2a6c2c28135010e14e419d81f900420ea21a6c07100da2caa14bc07100da01cc240428b82a60a5c298826f0516193219ec4550512189c23c432d89f211940ca430f8bba2aa217cc86d118611e402185b08203253c17c406b820201ac3bf430d803e2b3a185cab708ea2b7a15dc1490576006203ec44f085500b6021831f05bd002649485950ace01f41bf802d00120cb2042c08507bd0c16389809b16d1087635483db0439015e03e8bc500ad01e626f807885db046454142e590d2219c2ab42d98e8a0ff43a042c586ca02cc2cf42c3881a02ec35042c186160af20a8c67f01661c3a054c0a902a1016656c87ff15ae016450a42bb89f213ec05642b987ae10aa08ac11514290ace0c6890b055b060c0c086de837b0044174853d00a201b45b281bc855711bc4d88be68417115428f89fb16c201cc10582f112750aa64de8bb084f706240c3801884cf0e043a0425d85ca272a061c4ed09f6030c367425b8ade0fe212bc4ab099621d41a68a0d115905ae0b5825a849f036433f86750d261abc0c082ed03322a9a126c4ab02ee0cac54c834d06a908e6021803d0ad508be0ba800a844f1f2c0cc8710839f073c265421d866a15ca10ccae702d9085e16086688153184c0544205916203dc18288be83fb250414440bb85aa02ec14440f781ee29ec07b882f1455)))) (q (q (ReplayFast.packedGroup 6 0x24c00180d505a60b6c2818347064e130c216814d015e2da422c864901720aea06ac2d5095614f428184f909fa020c1b8838b027e0e241ca8129023e0c1429e80f301da0a6c43d8326816b12ac4b9829d0499024e2558161012610141b6816309a2239c1a540938126130c05a827f16861c4a05ac12f0006233c2558161016a0c9c59a814b012614f4281880301aa29e43148655051204f427c857d036a0eb41e5807b0e790356255819d04ed02d625584ed051102ce07f807a815f14f44fa4093915a13b41a2834704fe000c2558b35165501ee2508930805705fc3228b57008a05ec116802b010a01ec29385290442115428184ab119e0004063853d0bc501de3a08b210d0500ae4c48093136a061c22a8077010a01ec0bf864516ae00ac28185270c2a14a4116823309ba088404e8685139a000c46785c507aa10ac1638b0f07022dea042c07b037605fc3228b5708aa01140bd85030a4e061c0f880850a8e281427f4085808a061c25780af02f605fc3228b5703e2021448f80ff119e1d644d783910be609ea057c40d0a5201ec049826b0d41021622a85030a4e122404284fe812701ec0dd408589fa0884118819480f701ec504808505b20fd41f0408588aa01ec50982c7008a28240bf864516ae05ec11684dd0c2a03fc133407b80f605fc3228b57008a05ec11684d909ba185407f8003119e0b6416384f50c6101ee0bf864516ae01140bd8233015e24642a8856c80f30f043c9407783120112039c0870b5101b628181ae80b32ce446f822a8097154c1ca89b508b2195a014c2f710060dbc039806d136d007e28e883b097a106200dc4c1095605a410382150999003e1bb850304321582004c16d160d001643c8a15001201a40368077011e2b6456480790096006c07280d7001e2a5452d8adb087a28540148111003e042407d83d715ae0cd4002860d1649001613c8bab0652001403d4029826617dc0148bf515a1006e004804b00f22a540478ac900ee21e450a87ff1486006c02a86070b2a165c2b38471010a2b3c02c8a5b01de024c099860b02ae02cc05a8235086a0a441bc828d10aa0f5202cca151486181c2cb847115b2037c56d843d0b6a04dc56e85b901f62b44184805880f32b4c0048ad9011e21e402580d515b601e406b83a314b501e654a8a151486006c30380790b310356004804b15b20cdc54a808f159201dc43c8a1501be039452d8a4302660e9456e801b0166182c3038291052608d42c88acf046e164c0f68ade80372b2450a800f8382071c42c8c1d155900260048add001e006c569400f80a2004400780d505e1002643c80510066002402a8a428013014400880f900120bc456940f9869e2b4c004c00915b1006e1cf8adb01be03e2004ca2f15a20abc028803314860674556801b10f2285449482fd0b2a00242fd8adb059a037c52d817d01260fba06ac07306920d440df849a816721e40728a150ffe187c521406794aa0e9455c402d81661f84378894b0c35001e28e84ed09c214f417582a703960d542f584c9080e00b420283ad000e05ec03383950559001e28e85250a0e1d2c295864516ae2634003402d85d61384153853d0a4614940e583550bd6101c264820f0a3a13b406a81c903a205ec0c6865505122f04016804702a2172c0d9415196ae26340a8823283a313b41ca851d055a148c3d985250de2066418741cb884e10a45a141c989de18e40f240d585d6019c06a818d095629ca06ac2a709c2083c175850700ce05ec0c6862909560934181825901fe14ac32585cd01aa03b402381b281ab149427787e901a9045632a8629022906f611384130159025e29287068123121412b80970c76005415284290121025e1aa842708520a945a187b88027004c04b41b180721a7a0d6c2650f66067e42f87068317240c44941818a0214f428e821682ef060c0c086d2826b0bd433082f282630c1c33082bc822b0cac28840ff81fe2d7c051410f894a08f207fc3b3021e03fc4dc823c821f000c05140ff81460eb41fa844a81ef085426284cc81b7004c1364085826a0212069c2290889033605088da819309ac06440c3850e14fc0de81c8817b2f044dd40bb88a606b2056c7d10e31029616c80bd0f2502562f080d303a502462aa863e808712ac05d8000807f049401ec4ab119e11e418982b70416230a00ec9910602261a00ac4c30c7610a450340038006100c1f0803d0006100c2558083051e107c00184ab010600f4201801d007e0054288403f8006100c2558083007a0a3c20e878b136a233c0218b5f05bd00f625581770079007628184ab00060c4402f8269007e007404881bb03350246048801d007e000c28184ab062209a402f853f09961c4c07f87ed16e50246255800308060f84041401d800612ac2018447083a112c281803f062209a4143801d09961e2c46782ed1236221c28f808b84ca0c32041c36d0cb900fe3c78002803b000c3c7801d0a52033201ec00308062a64223401d808a000c00e841d0842140c255831109a607540fc401d8006100c22340078bbe08ca001c01d012a000c27583c5095613b414488df018e001c01f82c70a0e13c432e83d1075a09943f68525007a14c4322864b0c2a14d404188ef0eee1e6c23b879681071e940f48778807b140c00184eb095613b41ca8095078a007414488df018e) (ReplayFast.packedGroup 6 0x190c58a804b010a028c3a6801b0d16179c397401b882e157200ac52512e20a0c00d801480971d143a083bd00ed006e10d8712801f0784132800b001e0784006883b00b20784132800b001a130400189b514da069c27c84ed08ae2adc007832703e6051c19780b4801f0a1c186400d8982006c038800f001a014c00184af085614fc02a89fd009606243c5850308aa147c04e4055801e006c03881e1095e0154005802b0f150156001800f0856006c0f084c1029e014c257850300aa1154063809d0a4e022a02ac00f003612bc038878a8037003c00184af069a10c2007c9cd00360034257800f00aa0774549863c80ab12bc5be800f003600340f08003095e077c02a8063052e10b2031c00d0faa14f402981e10a060f9427f85250a3a016202ac4af003600340ef821b001e13b400a400f898212bc32b800d0faa014c0f08071085205340a780630016012c0c48b8f001e115c15d81ad1146039c42a400f898214f40f080030a06284c2d280b9013213fc5b881f1001e103a025c14d00d213042578a6d04ee15ac22b82390c32048c15d400d895e019453684ed000607844da806708ae170c025826b00a616ac10d81db002a0524031800d0e9e0152006c1e1001601b458b876104ca0032036c4af04ee26d40f080550c6a16f406c868280cf1e2c038829704810196257860280a712bc27d83950112014a02cc00b00e5014e032805900ca014c2578a93029a074a02cc4c109f612bc07b89cd034a2a4c0f0874f060a0254132808c80a713ec5098065139a12bc2788a930b4a1f541ca84f700060704033806d00a60334091811100b2264c1d883d5060e2d9a036c4fb14261f5400180eb01da0e3c1ea826100b1019e26084af01ee27340d28a9303c2025431a85e104ca02840754065800610ac25a84af09f60e540638a1309e213dc0f08067011a28bc036816b04a616e436b8757091e1d64009827300c901b600180f101d60e44036865307a9023627d84af0bc2028405381fc80cf13c40f08067169e0b8c132406789f6284c2788a2f00ce09845a383cb00b1019e25784fb018e0784001801304ca091c36b875900cd0206001813b081d01ce3d9890904ca067a033c3d5018901961d882d90e721cf429886430c9a1a4458a85430e7e253408181530db1018e292808c8027101c135801280c3117c004405d84ea088c2ad854502e60a544c681ab167900b614b865a805312ac06b803906be12ac06b82e9005a01342328bf30956035c01c80290bba000c088840d080e287c2158273114e0c1c0cd833f0286038407381c104ba019c0fa8199019610ec039404d8956035c01c8029027a0d7a01cc029000600e4203842b15e20d640ac4039810200b625586790cb1001e0018009012627340328039000e0b1c25585ef001600b416c8055030218d402686e70d4e1ac2026c2d9009a088c1c380bb0e69013623486c2805b0eb44518265005a2ada01cc1c500b900b63d980ad03320ffa00aca9300ea18ec26681ff068d003e2488326800f12ac14484ed139a09dc32a8669000e024c0048003063a04f434782d90dc6073435d40078956001c14484ed0135001e25589970e26132c04784c3043e09f4007801501220a8400340158956265c389808f043e003c265856300c60a44004874f009a0054071874b01fe2a8c525806b02b6287200ac4ab132e1c4c047821f001e13b400481a10996130c13e80630e9e013400188f500c2043401c825b15b5003e38984ab132e132c261808f043e024c13e835b14de0c5416880370e9e01944e6800900060c9c00a814d001e2da402285710576192407180b7156e1a343a8802d0159003e29e8629001d026e29e850304ee0a2427c85be809b12ac00183d5063201345d182768127264c02e408d8506198c4b84065895604644e6865680bb1d2c02bc00301fe002416c807a801300243894055801606b2004c0af09561d64004891905aa19a41e4831a8013002402a84ab015e14f4029c759018211640294009817e0022029cb6902560a22004c4ab00ae002402940578b9e02342f68276801302bc06a84ab15261d641958997001201541618057028a04740758a6f122d015e206836d05461cc40b1812106b601742ff4055812612ac02a826d14e501562558a9301aa1d641788009015e019402a810b03610156022809b04e62b4c56c8a43142a1ffc19b805500ad0026255800901af026c5378276801312ac3ac80d5139a073c004813d051209dc347832d0efa0fd411e400981ae273406a853d015e00240228b69071e1f54281838903520b6c049800304ca2d2c5ba82810c9201d406d8b3503de1d6a004c3890011035e04980d5015e000c34080ed04ca2d2c5ba824b1121035605781c28013140c00440af8a46024c292800b09da259c00184ab0eb20e540e780af0173148c28e87b30a4a0994484830b156e158c05ac1bd15b902be27689670a4612ac3ac81cf072a031c28e80930a4a002c3d98a7301b600640b38265130a0ed418540938956058404982d505a602bc27784ed072a0c1405c840514e6050405a8629057d02e625580af0a46000c0b0809302960b54330851d0a0602cc39e813104e614f41c785d709a502be04980d50956058416980af080a29cc0a0847d016a0afc0828b4309a502be25580af04fe12fc31d84ca815f)) (q (ReplayFast.packedGroup 6 0x8fa010c003003e0f240138197059e00a40108a99004500a604f82bf090e1cda013c003003e0c92011c3230e8500861518742803f10143a1401b87fa008200bc0090f15000600080190ed9005618d80ab0e65004e00c8006801f04c43994009800e14745a780070a3a2d1c00383cb000e14740c98b4700320b74004827101d2127a004c5230012002e5a780068013003c003400180021dba003c0010e95000e1b687428003005c004802b003e000400b8007081a068c00b801f000e000c3a28379000214a43a183f703c2002c11e4007800207840038017008a006c00f40078e86001c1fd80150001001e3a1817f0c862c5400180070046004c0bf8647094e174c3a24009802e007c097800880470784000401f8002000c16c801583c202ca000c017003e000400a84a0802719dc33889c10ce5000600b85290002008c3a0400b80462902000c01f0942001c00b8003003e14a40008541001605fc32286210c2a004c2f087430e8a0ef427480d301ea0f8a00fc5290006005c00f823d00460b6200fc003002e01140bd85b30555003615e87328007000c00b4007800e2d7c3a2801f000e0184006401f800e007c07f802d004e033c22f876d019e14941458688803f015c00bc0cf0e8d004611a836b0e99003e28e853d10a6007c1cb883b097a0824124800f002227ac1a780168047018402140118022184200bc0110561003e0088a768013002c0118009002e008c294800f0012001c0008733000600fc00387210a56192c29a8035005e02945908028806b0b64253837a805f19dc33981650cd900a63228b57042200a433e84b70d6d00a632585350c8a2d5c003819904aa02c2004c023006a12ac0048455136a233c00586290322059c18286650996120c00882e90e66134c0148339060d00260118035001214a4017800100061ccc00d814b00f60f043a24035804614a40074023801605d4068817b156a1c0a00ec2c90e65005e46789b503c217a2008c45b002e00d400882b50045004600e801709ca138401d89fb10220044591403b806a005c40180238046264201ac01d002e1ccc01a8811011e29bc028898700220bd44c882ff177226b201ac01d002e1394270848b135220440478051002200d200ec017003a03ec02387330a06140428282dd057a0f5421a899d134e08744c3401d802e1ccc281850505ba0072011c7330a0614144d382fd1749005e00b82fb0a9a153c2a58023046a25bc01e80e901ce038440888e903160b92011c02300760f3c555403b80760b1c18e8bb9063500ee282850d0a0608bc377852b0c8a185401d80490a0a140c11786ef0a1a14ac322861500760b6408040498a0a001c281822f0a960e843e2403b8a0a0b6459d879280470bec2a6854f0a0a152c2738017000e03fc4b789ad079e0c5c18980e701c223a440889a7130e0b9444980230d52240c099858d046a11c43de829102aa01fc089893511760d3c43e807c802f005c01d403d81fe26b201dc5030a020aca01cc05d08dd001e0038039001b00b400a8092800f00b401c803b008a061c003800d03b225c42ec82830c7a00f201fc3bf00f100e601c82d9021e1d1a01ec4ad04d62d54024403b80720b640bf864501260fb201cc03b005a05fc322803905020cc400387ab0006102c29e826b01920b9c00b8075025a016c1774039807a18ac001878f130211ac3cf8039118d00f6001878f06d211ac39181850d9900ee07f80768073060c3914007800e1494016c0270015001e016851d0a4a003c003402d805a14743d7402d805a147429187b303ce0d8c3cc402d8a3a025a013c1e1004d00a60028272804f05bc0f08006803710141b686550c5204541f981408033006c4e8801915f6098c01d81928037264c255803f0e260064003865880330064013800d095e1c4c06b801b0982115432b81ef0095009e00c84ed169d006e00c845508ae119400d80bd12a9006e00c801b0e26075c23284af137611540f0802700de08344c9804c804f006400684ed03262d1c0f0899301ce057a00dc01909e613b400d871303aa1ba45a380030796103a00dc05f0035006625783950c06264c014802700320784257839514260b1c0bd804b005a18d45a782d1050e13bc28f89bb1782003419785fd00720c6410180fd06820ebc1424039969e0c7c2998116805b14fc063850301061ae459c82df05f22dac28e89bb0e2600b4093806f020d00a601380190006103c25781e10032264c01487d5018616ba014cb4f010205e2013c4af004e05e40e14027942604ec18284af14e60784001838f072604944518b47026a10ac2908287060e0d7c0ac8af0803312bc0638a130a06264c02980190a7a147431a86868033000c509805305b2264c257865303c20e54163804b08560a1c0148027003226ec258871303ae1f0410180f506820ebc0db86170f49006650982d1095e031c2608018804f0494013402993260f4c01e8027860a078414384af072a134c10a8029004e00e2029c9b30fc9012e00187448037006c3a680030e8a0784392868302a6078439280030e8a26ec38984b1041e0a642f88b150205006e0f0800d002a1d2c0018745098220ec0fb874f126e254c13787250d06054c389820f0c7a0574141817b0b6e1b9200ac1e1001614a400684af002a1d2c00181e1001e05fc3a2864d0a86) (q (ReplayFast.packedGroup 4 0x12e401880250ab21f7400f811b0fb204cc0438b7916dd00e601c84a3099500f601e84b30f5900f601b803b8446138a01bc4b3006e1c6c00dc0170e2a00ac00c870b02e2006a01bc4b30e0a004600b802b00320b640dc400f802200dc3844001801e0002008c00f002100de007836a8063003c01840078fca001a01acb47000d00ce28f8006805f0f1c003402d801e1c92014c00f0ed1009e0078286804b003c3b9401f801e1dd451e877280330f2c0034017965e001a00ac993000d003e0038263000e0064455817711560634556400d800e007c20488a305722d1c290851f09de14ec4e7800f001a03740128287005100360138007168e13bc00a800d001e006429d840d05c2063c00b4027804e001a00ac0070aa2273c00a802d009e265c457402d800e0054013cb470a3e1544265831f06a2118a00ac007168e147c2a8836f004e15445c280148057049400340178aa2003400b822509a5005e2aa855103c6003c00b8a6f004d005e00385510272003c092801f0812002415c89cf059e005c1b384cb17820c7c06e8028802f001c0928016805301ac0038009139e0dcc05440178aa2005a007c007036a14ec5a3851f0642038c007400d85ae00a40da8033001900a601b8027800e2d1c28f800e801b01040064005801e038c00240238332) (ReplayFast.packedGroup 3 0x98009000200543af80090006088c016800b000d0006008800900021ed400a802d001600140018223000f19ac59481ab12bd001600a803b00021c12001c0010e36006c38e4001800a000c0004005802600540018007096600143814007800600243d84005844609d4011400380061d0400a86e506c6079a001c009002a001400b8435001a0ae40018007004100360028017004e003c0178202800b0064006803509de00cc0028324802f2d7c3a2400b806e12c401e80330056005c00583ad00320b6400f803905b200a400e8363167614dc228841a803f00f400b802b00320b641d68559006e12c401c80290976))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20103 : (runProg 6 (evenMask 217) (s20103,get4 s20103 0) p20103).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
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
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h20 h26 h28 h29 h30 h38 h43 h52 h64 h76 h80 h84 h90 h93 h102 h104 h107 h116 h117 h120 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4377 u29 29) u38 38) u93 93) u102 102)
  have u67 := (R (R (R (R Z4378 u29 29) u38 38) u93 93) u102 102)
  have u5 := (R (R (R (R Z4379 u29 29) u38 38) u93 93) u102 102)
  have u69 := (R (R (R (R Z4380 u29 29) u38 38) u93 93) u102 102)
  have u53 := (R (R (R (R (R Z5538 u29 29) u38 38) u93 93) u102 102) u117 117)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u62 (R u57 (R u53 Z3129 53) 57) 62)
  have good : Claims4 f s20103 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z6002,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z1165 71),(R Z6933 u80 80),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u62 Z2367 62),Z3647⟩,⟨⟨(R u7 Z340 7),(R Z6196 u28 28),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1597,(R Z7353 u28 28),Z1597,Z1597⟩,Z2652,(R (R Z4966 u29 29) u93 93)⟩,⟨⟨Z629,(R Z6382 u104 104),Z629,Z629⟩,⟨Z1822,(R (R Z7828 u52 52) u116 116),Z1822,Z1822⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z5457 u38 38) u102 102)⟩,⟨⟨(R u26 (R u20 Z875 20) 26),(R (R Z6596 u52 52) u116 116),(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,(R Z2157 u58 58),Z3333,Z5670⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z6044 u80 80),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1235,Z7055,Z1235,Z1235⟩,Z2431,Z3735⟩,⟨⟨(R u65 Z421 65),Z6242,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1643,(R (R (R (R Z7481 u52 52) u80 80) u104 104) u116 116),Z1643,Z1643⟩,(R (R u53 Z2744 53) u61 61),Z5014⟩,⟨⟨Z686,Z6434,Z686,Z686⟩,(R (R Z1870 u104 104) u116 116),(R u121 Z3048 121),Z5502⟩,⟨⟨Z961,Z6672,Z961,Z961⟩,(R u43 Z2196 43),Z3386,(R (R Z5727 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6092,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1364 u28 28),(R Z7133 u28 28),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R Z2477 u64 64),Z3854⟩,⟨⟨(R u76 Z481 76),(R Z6294 u80 80),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u65 Z1700 65),(R Z7648 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u120 Z2858 120),(R (R Z5227 u29 29) u93 93)⟩,⟨⟨(R u7 Z723 7),Z6484,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u7 Z1993 7),(R u62 Z3191 62),(R (R (R (R Z5532 u29 29) u38 38) u93 93) u102 102)⟩,⟨⟨Z1076,(R Z6733 u80 80),Z1076,Z1076⟩,Z2259,Z3471,Z5773⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u102 102),(R Z6150 u104 104),(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,⟨(R u76 Z1430 76),Z7262,(R u76 Z1430 76),(R u76 Z1430 76)⟩,(R (R Z2581 u52 52) u58 58),Z3880⟩,⟨⟨(R u76 Z582 76),(R Z6334 u80 80),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R Z1761 u102 102),Z7778,(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R u121 Z2949 121),Z5305⟩,⟨⟨(R u1 Z817 1),(R Z6546 u28 28),(R u1 Z817 1),(R u1 Z817 1)⟩,Z2083,(R (R Z3234 u61 61) u64 64),(R (R Z5580 u29 29) u93 93)⟩,⟨⟨Z1127,Z6887,Z1127,Z1127⟩,Z2310,Z3568,Z5964⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z6014,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z1172 71),(R Z6939 u80 80),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u126 Z2386 126),Z3665⟩,⟨⟨(R u7 Z344 7),(R Z6214 u104 104),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1602 u93 93),(R Z7398 u80 80),(R Z1602 u93 93),(R Z1602 u93 93)⟩,(R Z2660 u116 116),(R (R Z4973 u29 29) u93 93)⟩,⟨⟨(R Z647 u69 69),Z6392,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1829,(R (R Z7838 u52 52) u116 116),Z1829,Z1829⟩,(R u57 Z3019 57),(R (R Z5463 u38 38) u102 102)⟩,⟨⟨Z909,Z6632,Z909,Z909⟩,Z2164,Z3352,Z5686⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6052,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u121 Z1277 121),Z7061,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2443,Z3763⟩,⟨⟨(R u65 Z428 65),(R Z6254 u28 28),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1657 u80 80) u128 128),(R (R Z7499 u52 52) u116 116),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,(R u62 Z2790 62),Z5036⟩,⟨⟨(R Z701 u80 80),(R (R Z6444 u52 52) u116 116),(R Z701 u80 80),(R Z701 u80 80)⟩,(R (R Z1893 u5 5) u38 38),Z3071,(R (R Z5513 u29 29) u93 93)⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R (R (R Z6684 u52 52) u104 104) u116 116),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,(R u43 Z2212 43),Z3417,(R (R Z5733 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),Z6104,(R (R Z163 u3 3) u12 12),(R (R Z163 u3 3) u12 12)⟩,⟨Z1372,(R (R (R Z7165 u52 52) u104 104) u116 116),Z1372,Z1372⟩,(R (R (R Z2505 u80 80) u104 104) u128 128),Z3861⟩,⟨⟨(R u43 Z512 43),(R Z6304 u80 80),(R u43 Z512 43),(R u43 Z512 43)⟩,⟨Z1726,(R (R (R Z7695 u28 28) u52 52) u116 116),Z1726,Z1726⟩,(R u120 Z2908 120),(R (R Z5247 u38 38) u102 102)⟩,⟨⟨(R u71 Z746 71),Z6500,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u71 Z2016 71),(R u126 Z3199 126),(R (R (R (R Z5537 u29 29) u38 38) u93 93) u102 102)⟩,⟨⟨(R Z1102 u30 30),(R Z6782 u80 80),(R Z1102 u30 30),(R Z1102 u30 30)⟩,(R u76 Z2283 76),Z3503,Z5788⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z6164 u52 52) u116 116),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u126 Z1542 126),(R (R (R Z7285 u52 52) u104 104) u116 116),(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R Z2607 u116 116),Z3885⟩,⟨⟨(R u76 Z592 76),(R (R (R Z6342 u52 52) u80 80) u116 116),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1765,(R Z7788 u104 104),Z1765,Z1765⟩,(R u121 Z2953 121),(R (R Z5423 u29 29) u93 93)⟩,⟨⟨(R u65 Z843 65),(R Z6554 u28 28),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u57 (R u43 Z2097 43) 57),(R Z3259 u128 128),(R (R Z5598 u38 38) u102 102)⟩,⟨⟨(R u7 Z1135 7),Z6894,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2336,Z3579,(R Z5972 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z6022 u52 52) u116 116),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z1193 20),(R Z6992 u28 28),(R u20 Z1193 20),(R u20 Z1193 20)⟩,Z2401,Z3692⟩,⟨⟨Z387,Z6224,Z387,Z387⟩,⟨Z1606,(R (R (R Z7421 u52 52) u80 80) u116 116),Z1606,Z1606⟩,(R Z2664 u116 116),(R (R Z4991 u38 38) u102 102)⟩,⟨⟨Z652,Z6404,Z652,Z652⟩,(R Z1839 u52 52),(R u57 Z3029 57),Z5486⟩,⟨⟨(R Z915 u90 90),(R (R Z6646 u52 52) u116 116),(R Z915 u90 90),(R Z915 u90 90)⟩,Z2177,Z3372,(R (R Z5709 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6070,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z7069 u80 80),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,(R Z2452 u107 107),Z3789⟩,⟨⟨(R u26 Z446 26),Z6268,(R u26 Z446 26),(R u26 Z446 26)⟩,⟨(R u1 Z1666 1),(R (R Z7562 u52 52) u116 116),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2825,(R (R Z5208 u29 29) u93 93)⟩,⟨⟨(R u7 Z707 7),(R Z6456 u28 28),(R u7 Z707 7),(R u7 Z707 7)⟩,(R (R Z1923 u69 69) u117 117),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R Z5519 u29 29) u93 93)⟩,⟨⟨(R u20 Z982 20),(R (R Z6702 u52 52) u116 116),(R u20 Z982 20),(R u20 Z982 20)⟩,(R u43 Z2244 43),Z3427,(R (R Z5742 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z6118,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨Z1379,(R (R Z7186 u52 52) u116 116),Z1379,Z1379⟩,(R u57 (R u53 Z2512 53) 57),Z3866⟩,⟨⟨(R u76 Z525 76),(R Z6314 u80 80),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1741,(R (R (R Z7746 u28 28) u52 52) u116 116),Z1741,Z1741⟩,(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),(R (R Z5261 u38 38) u102 102)⟩,⟨⟨(R Z754 u80 80),Z6520,(R Z754 u80 80),(R Z754 u80 80)⟩,(R u71 Z2022 71),(R u126 Z3207 126),(R (R Z5549 u29 29) u93 93)⟩,⟨⟨Z1108,(R (R Z6837 u52 52) u116 116),Z1108,Z1108⟩,(R u76 Z2287 76),Z3521,Z5845⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z6176 u80 80),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1558,(R Z7294 u80 80),Z1558,Z1558⟩,(R Z2612 u116 116),Z4930⟩,⟨⟨(R (R u76 Z597 76) u80 80),Z6360,(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨(R (R Z1813 u67 67) u107 107),(R (R Z7794 u52 52) u116 116),(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,(R u121 Z2957 121),(R (R Z5429 u29 29) u93 93)⟩,⟨⟨(R u65 Z851 65),Z6572,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u121 Z2119 121),Z3318,Z5631⟩,⟨⟨(R u7 Z1143 7),Z6919,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2346,Z3614,Z5980⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z6034,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u120 Z1223 120),(R (R Z7025 u52 52) u116 116),(R u120 Z1223 120),(R u120 Z1223 120)⟩,(R u43 Z2413 43),Z3713⟩,⟨⟨(R u1 Z398 1),(R Z6234 u80 80),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z7457 u80 80),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u53 Z2732 53),(R (R Z5005 u38 38) u102 102)⟩,⟨⟨Z663,Z6416,Z663,Z663⟩,Z1859,(R u57 Z3033 57),Z5492⟩,⟨⟨(R u20 Z926 20),Z6660,(R u20 Z926 20),(R u20 Z926 20)⟩,Z2186,Z3380,(R (R Z5715 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z6082 u104 104),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1355,(R Z7075 u80 80),Z1355,Z1355⟩,Z2461,Z3830⟩,⟨⟨(R u76 Z470 76),Z6284,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u65 Z1692 65),(R (R Z7616 u52 52) u116 116),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u53 Z2839 53),(R (R Z5222 u29 29) u93 93)⟩,⟨⟨(R u7 Z716 7),Z6472,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u7 Z1986 7),(R Z3120 u128 128),(R (R Z5525 u29 29) u93 93)⟩,⟨⟨(R (R Z1072 u69 69) u117 117),Z6713,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,(R u43 Z2250 43),Z3445,Z5761⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u38 38),Z6136,(R (R Z270 u5 5) u38 38),(R (R Z270 u5 5) u38 38)⟩,⟨Z1390,(R (R Z7246 u52 52) u116 116),Z1390,Z1390⟩,(R u121 Z2542 121),Z3875⟩,⟨⟨(R u76 Z575 76),(R Z6324 u80 80),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1754,(R (R (R (R Z7761 u28 28) u52 52) u104 104) u116 116),Z1754,Z1754⟩,(R u57 Z2941 57),(R (R Z5267 u38 38) u102 102)⟩,⟨⟨(R Z783 u12 12),(R Z6536 u28 28),(R Z783 u12 12),(R Z783 u12 12)⟩,(R (R Z2053 u38 38) u56 56),Z3211,(R (R Z5567 u29 29) u93 93)⟩,⟨⟨Z1115,(R (R Z6867 u52 52) u116 116),Z1115,Z1115⟩,Z2297,Z3550,Z5956⟩⟩,⟨⟨⟨(R u7 Z335 7),Z6184,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1579 u29 29),(R Z7300 u80 80),(R Z1579 u29 29),(R Z1579 u29 29)⟩,(R Z2635 u52 52),(R (R Z4952 u29 29) u93 93)⟩,⟨⟨(R Z621 u5 5),Z6370,(R Z621 u5 5),(R Z621 u5 5)⟩,⟨(R (R Z1817 u67 67) u107 107),(R Z7818 u104 104),(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,(R u121 Z2961 121),Z5449⟩,⟨⟨Z859,Z6586,Z859,Z859⟩,Z2136,Z3323,(R (R Z5655 u38 38) u102 102)⟩,⟨⟨(R u7 Z1149 7),Z6925,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u62 Z2354 62),Z3620,(R Z5990 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z6008,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z1167 71),(R (R Z6936 u28 28) u80 80),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u126 Z2377 126),Z3651⟩,⟨⟨(R u7 Z341 7),Z6200,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1598,(R Z7358 u28 28),Z1598,Z1598⟩,Z2656,(R (R (R (R Z4968 u29 29) u38 38) u93 93) u102 102)⟩,⟨⟨Z632,(R Z6384 u104 104),Z632,Z632⟩,⟨Z1823,(R (R Z7830 u52 52) u116 116),Z1823,Z1823⟩,(R u126 (R u121 Z2996 121) 126),(R (R Z5458 u38 38) u102 102)⟩,⟨⟨(R u26 (R u20 Z879 20) 26),Z6600,(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,(R Z2159 u58 58),Z3339,Z5671⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6046,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z7058 u28 28),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,Z2435,Z3737⟩,⟨⟨(R u65 Z422 65),Z6244,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1654 u128 128),(R (R (R Z7484 u52 52) u80 80) u116 116),(R Z1654 u128 128),(R Z1654 u128 128)⟩,Z2772,Z5015⟩,⟨⟨Z696,Z6436,Z696,Z696⟩,Z1871,(R u121 Z3055 121),(R (R Z5509 u29 29) u93 93)⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R Z6678 u104 104),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,(R u43 Z2198 43),Z3388,(R (R Z5730 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6098,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1368,(R (R (R Z7135 u28 28) u52 52) u116 116),Z1368,Z1368⟩,Z2481,Z3858⟩,⟨⟨Z484,(R Z6296 u80 80),Z484,Z484⟩,⟨(R u65 Z1701 65),(R (R (R Z7650 u28 28) u52 52) u116 116),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u120 Z2859 120),(R (R Z5230 u29 29) u93 93)⟩,⟨⟨(R u7 Z725 7),(R (R Z6486 u52 52) u116 116),(R u7 Z725 7),(R u7 Z725 7)⟩,(R u7 Z1995 7),(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R (R (R (R Z5534 u29 29) u38 38) u93 93) u102 102)⟩,⟨⟨Z1079,(R Z6764 u80 80),Z1079,Z1079⟩,Z2280,Z3472,Z5777⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u102 102),Z6154,(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,⟨(R u76 Z1439 76),(R (R Z7263 u52 52) u116 116),(R u76 Z1439 76),(R u76 Z1439 76)⟩,(R (R Z2582 u52 52) u58 58),Z3881⟩,⟨⟨(R u76 Z586 76),(R Z6336 u80 80),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1762,Z7779,Z1762,Z1762⟩,(R u121 Z2950 121),(R (R Z5419 u29 29) u93 93)⟩,⟨⟨(R u1 Z823 1),(R Z6548 u28 28),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u57 (R u43 Z2086 43) 57),Z3254,(R (R Z5586 u29 29) u93 93)⟩,⟨⟨Z1128,Z6888,Z1128,Z1128⟩,(R Z2318 u61 61),Z3570,Z5966⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z6016,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u71 Z1174 71),(R (R Z6941 u80 80) u104 104),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u126 Z2390 126),Z3689⟩,⟨⟨(R u71 Z361 71),(R Z6216 u104 104),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1603 u93 93),(R Z7400 u80 80),(R Z1603 u93 93),(R Z1603 u93 93)⟩,(R Z2661 u116 116),(R (R Z4974 u29 29) u93 93)⟩,⟨⟨(R (R Z649 u69 69) u93 93),(R (R Z6394 u52 52) u116 116),(R (R Z649 u69 69) u93 93),(R (R Z649 u69 69) u93 93)⟩,⟨Z1831,(R (R (R Z7844 u52 52) u104 104) u116 116),Z1831,Z1831⟩,(R u57 Z3020 57),Z5467⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z6634 u104 104),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,Z2167,Z3353,Z5691⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z6062 u28 28),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z7063 u104 104),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,(R Z2448 u107 107),Z3776⟩,⟨⟨(R u65 Z431 65),(R Z6256 u28 28),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1658 u80 80) u128 128),(R (R Z7520 u52 52) u116 116),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,(R u126 (R u120 Z2809 120) 126),Z5040⟩,⟨⟨(R Z702 u80 80),Z6448,(R Z702 u80 80),(R Z702 u80 80)⟩,(R (R (R Z1920 u69 69) u102 102) u117 117),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R Z5514 u29 29) u93 93)⟩,⟨⟨(R u20 Z971 20),(R Z6688 u104 104),(R u20 Z971 20),(R u20 Z971 20)⟩,(R u43 Z2213 43),Z3422,(R (R Z5737 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u76 Z178 76),Z6108,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1373,(R (R Z7168 u52 52) u116 116),Z1373,Z1373⟩,(R (R (R Z2506 u80 80) u104 104) u128 128),Z3862⟩,⟨⟨(R (R Z514 u3 3) u12 12),(R Z6308 u80 80),(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,⟨(R Z1734 u38 38),(R (R Z7716 u52 52) u116 116),(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),Z5251⟩,⟨⟨(R u71 Z748 71),Z6508,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u71 Z2018 71),(R u126 Z3204 126),(R (R (R (R Z5540 u29 29) u38 38) u93 93) u102 102)⟩,⟨⟨Z1103,(R (R (R Z6791 u52 52) u80 80) u116 116),Z1103,Z1103⟩,(R u76 Z2284 76),Z3509,Z5830⟩⟩,⟨⟨⟨(R u71 Z321 71),Z6168,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u126 Z1546 126),(R (R Z7288 u52 52) u116 116),(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R Z2608 u116 116),Z3886⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R (R (R Z6344 u52 52) u80 80) u116 116),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨(R u43 Z1770 43),(R (R (R Z7789 u52 52) u104 104) u116 116),(R u43 Z1770 43),(R u43 Z1770 43)⟩,(R u121 Z2954 121),(R (R Z5424 u29 29) u93 93)⟩,⟨⟨(R u65 Z845 65),(R Z6558 u28 28),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u57 (R u43 Z2099 43) 57),(R Z3260 u128 128),(R (R Z5600 u38 38) u102 102)⟩,⟨⟨(R u7 Z1137 7),Z6897,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2342,Z3609,Z5974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z6024 u52 52) u116 116),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1206 u56 56),(R Z6997 u28 28),(R Z1206 u56 56),(R Z1206 u56 56)⟩,(R u43 Z2402 43),Z3696⟩,⟨⟨(R u1 Z389 1),(R (R Z6226 u52 52) u116 116),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1614,(R (R Z7444 u28 28) u80 80),Z1614,Z1614⟩,(R u53 Z2720 53),Z5000⟩,⟨⟨Z653,Z6408,Z653,Z653⟩,Z1846,(R u57 (R u43 Z3030 43) 57),Z5487⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z6648 u52 52) u116 116),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,Z2180,Z3373,(R (R Z5710 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6076,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R Z7072 u28 28) u80 80),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,(R Z2453 u107 107),Z3803⟩,⟨⟨(R u26 Z459 26),Z6272,(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R u1 Z1668 1),(R (R Z7564 u52 52) u116 116),(R u1 Z1668 1),(R u1 Z1668 1)⟩,(R u53 Z2836 53),Z5210⟩,⟨⟨(R u7 Z710 7),Z6460,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1977,Z3107,(R (R (R (R Z5521 u29 29) u38 38) u93 93) u102 102)⟩,⟨⟨(R (R (R u20 Z996 20) u28 28) u52 52),(R (R Z6704 u52 52) u116 116),(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,(R u43 Z2245 43),Z3430,(R (R Z5745 u38 38) u102 102)⟩⟩,⟨⟨⟨Z247,Z6120,Z247,Z247⟩,⟨Z1381,(R Z7193 u80 80),Z1381,Z1381⟩,(R u57 (R u53 Z2518 53) 57),Z3868⟩,⟨⟨Z531,(R Z6316 u80 80),Z531,Z531⟩,⟨Z1746,(R (R (R Z7752 u28 28) u52 52) u116 116),Z1746,Z1746⟩,(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),(R (R Z5262 u38 38) u102 102)⟩,⟨⟨Z774,Z6524,Z774,Z774⟩,(R u71 Z2023 71),(R u126 Z3208 126),(R (R Z5550 u29 29) u93 93)⟩,⟨⟨Z1110,(R (R (R Z6846 u28 28) u52 52) u116 116),Z1110,Z1110⟩,(R u76 Z2288 76),Z3522,Z5846⟩⟩,⟨⟨⟨(R u71 Z332 71),Z6178,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1559,(R (R Z7297 u28 28) u80 80),Z1559,Z1559⟩,Z2613,Z4932⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R Z6362 u28 28),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨(R Z1814 u67 67),(R (R Z7801 u52 52) u116 116),(R Z1814 u67 67),(R Z1814 u67 67)⟩,(R u121 Z2958 121),(R (R Z5430 u29 29) u93 93)⟩,⟨⟨(R u65 Z853 65),Z6576,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u121 Z2126 121),Z3319,Z5632⟩,⟨⟨(R u7 Z1145 7),(R Z6922 u28 28),(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2347,Z3615,Z5982⟩⟩⟩,⟨⟨⟨⟨Z35,Z6036,Z35,Z35⟩,⟨(R u120 Z1224 120),(R (R (R Z7029 u52 52) u104 104) u116 116),(R u120 Z1224 120),(R u120 Z1224 120)⟩,Z2425,Z3715⟩,⟨⟨(R u1 Z401 1),(R Z6236 u80 80),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1633,(R Z7458 u80 80),Z1633,Z1633⟩,(R u53 Z2735 53),(R (R Z5006 u38 38) u102 102)⟩,⟨⟨Z665,Z6424,Z665,Z665⟩,(R (R Z1865 u104 104) u116 116),(R u57 (R u43 Z3034 43) 57),Z5494⟩,⟨⟨Z935,Z6664,Z935,Z935⟩,Z2187,Z3382,(R (R Z5716 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z6084 u104 104),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1358,(R (R Z7077 u80 80) u104 104),Z1358,Z1358⟩,Z2463,Z3833⟩,⟨⟨Z473,(R (R Z6286 u52 52) u116 116),Z473,Z473⟩,⟨(R u65 Z1694 65),(R (R (R Z7625 u52 52) u104 104) u116 116),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u53 Z2840 53),(R (R Z5223 u29 29) u93 93)⟩,⟨⟨(R u7 Z719 7),(R Z6476 u104 104),(R u7 Z719 7),(R u7 Z719 7)⟩,(R u7 Z1987 7),(R (R Z3123 u116 116) u128 128),(R (R Z5527 u29 29) u93 93)⟩,⟨⟨(R (R (R Z1073 u69 69) u93 93) u117 117),Z6715,(R (R (R Z1073 u69 69) u93 93) u117 117),(R (R (R Z1073 u69 69) u93 93) u117 117)⟩,Z2253,Z3452,Z5766⟩⟩,⟨⟨⟨Z287,Z6138,Z287,Z287⟩,⟨Z1391,(R (R (R Z7255 u28 28) u52 52) u116 116),Z1391,Z1391⟩,(R u121 Z2547 121),Z3876⟩,⟨⟨(R u76 Z576 76),(R Z6328 u80 80),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1758,(R (R (R Z7764 u28 28) u52 52) u116 116),Z1758,Z1758⟩,(R u57 Z2946 57),Z5272⟩,⟨⟨(R Z784 u12 12),(R Z6538 u28 28),(R Z784 u12 12),(R Z784 u12 12)⟩,(R (R Z2054 u38 38) u56 56),Z3231,(R (R Z5570 u29 29) u93 93)⟩,⟨⟨Z1116,(R (R (R Z6876 u52 52) u104 104) u116 116),Z1116,Z1116⟩,Z2299,Z3563,Z5958⟩⟩,⟨⟨⟨(R u7 Z336 7),Z6188,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1586,(R (R Z7302 u80 80) u104 104),Z1586,Z1586⟩,(R Z2637 u52 52),(R (R Z4955 u38 38) u102 102)⟩,⟨⟨(R (R Z623 u5 5) u29 29),Z6374,(R (R Z623 u5 5) u29 29),(R (R Z623 u5 5) u29 29)⟩,⟨Z1818,Z7820,Z1818,Z1818⟩,(R u121 Z2962 121),Z5452⟩,⟨⟨Z864,Z6588,Z864,Z864⟩,Z2141,Z3324,(R (R Z5656 u38 38) u102 102)⟩,⟨⟨(R u71 Z1158 71),(R Z6927 u104 104),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u62 Z2358 62),Z3635,(R Z5992 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z6010 u104 104),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z1169 71),(R Z6937 u80 80),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u126 Z2380 126),Z3656⟩,⟨⟨(R u7 Z342 7),Z6208,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1600 u93 93),(R (R (R Z7360 u28 28) u52 52) u116 116),(R Z1600 u93 93),(R Z1600 u93 93)⟩,Z2657,(R (R Z4969 u29 29) u93 93)⟩,⟨⟨Z638,Z6386,Z638,Z638⟩,⟨Z1825,(R (R Z7832 u52 52) u116 116),Z1825,Z1825⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z5459 u38 38) u102 102)⟩,⟨⟨(R u26 Z882 26),Z6620,(R u26 Z882 26),(R u26 Z882 26)⟩,(R Z2161 u58 58),Z3341,Z5680⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6048,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z7059,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,Z2437,Z3754⟩,⟨⟨(R u65 Z424 65),Z6248,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1655 u80 80) u128 128),(R (R (R Z7486 u52 52) u80 80) u116 116),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,(R u62 (R u53 Z2777 53) 62),Z5019⟩,⟨⟨(R Z699 u80 80),Z6438,(R Z699 u80 80),(R Z699 u80 80)⟩,(R u53 Z1885 53),(R u121 Z3057 121),(R (R (R (R Z5510 u29 29) u38 38) u93 93) u102 102)⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z6680 u104 104),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,(R u43 Z2207 43),Z3390,(R (R Z5731 u38 38) u102 102)⟩⟩,⟨⟨⟨Z87,Z6100,Z87,Z87⟩,⟨Z1369,(R (R Z7156 u52 52) u116 116),Z1369,Z1369⟩,(R (R Z2503 u80 80) u128 128),Z3859⟩,⟨⟨(R Z491 u90 90),(R Z6298 u80 80),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u65 Z1704 65),(R (R Z7671 u52 52) u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u120 Z2860 120),(R (R Z5234 u29 29) u93 93)⟩,⟨⟨(R u71 Z742 71),(R (R Z6488 u52 52) u116 116),(R u71 Z742 71),(R u71 Z742 71)⟩,(R u7 Z1996 7),(R u126 Z3197 126),(R (R (R (R Z5535 u29 29) u38 38) u93 93) u102 102)⟩,⟨⟨Z1082,(R Z6779 u80 80),Z1082,Z1082⟩,(R u76 Z2281 76),Z3475,Z5778⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u102 102),Z6160,(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z7276 u52 52) u116 116),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,Z2596,Z3882⟩,⟨⟨(R u76 Z587 76),(R Z6338 u80 80),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R Z1763 u102 102),(R (R Z7780 u52 52) u116 116),(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u121 Z2951 121),(R (R (R (R Z5420 u29 29) u38 38) u93 93) u102 102)⟩,⟨⟨(R u1 Z825 1),(R (R Z6550 u28 28) u104 104),(R u1 Z825 1),(R u1 Z825 1)⟩,(R u57 Z2089 57),Z3257,(R (R Z5587 u38 38) u102 102)⟩,⟨⟨Z1129,(R Z6891 u28 28),Z1129,Z1129⟩,Z2322,Z3572,Z5968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6018,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z1175 71),(R Z6942 u80 80),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u126 Z2393 126),Z3690⟩,⟨⟨(R u71 Z363 71),Z6218,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1604,(R (R (R Z7409 u52 52) u80 80) u116 116),Z1604,Z1604⟩,(R Z2662 u116 116),(R (R Z4977 u29 29) u93 93)⟩,⟨⟨(R (R Z650 u69 69) u93 93),(R (R Z6396 u52 52) u116 116),(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨Z1833,(R (R (R Z7846 u52 52) u104 104) u116 116),Z1833,Z1833⟩,(R u57 (R u43 Z3021 43) 57),Z5468⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z6636 u104 104),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,Z2171,Z3355,Z5692⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z6064 u28 28),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z7064,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,(R Z2449 u107 107),Z3778⟩,⟨⟨Z436,Z6260,Z436,Z436⟩,⟨Z1659,(R (R (R Z7529 u28 28) u52 52) u116 116),Z1659,Z1659⟩,(R u126 (R u120 Z2813 120) 126),Z5045⟩,⟨⟨(R Z704 u80 80),Z6452,(R Z704 u80 80),(R Z704 u80 80)⟩,(R (R (R Z1921 u69 69) u102 102) u117 117),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z5515 u29 29) u93 93)⟩,⟨⟨(R u20 Z973 20),(R (R Z6694 u52 52) u116 116),(R u20 Z973 20),(R u20 Z973 20)⟩,Z2242,Z3424,(R (R Z5738 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z6112 u80 80),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1375,(R Z7173 u80 80),Z1375,Z1375⟩,Z2507,Z3863⟩,⟨⟨(R u76 Z520 76),(R (R Z6310 u28 28) u80 80),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R Z1735 u38 38),(R (R Z7728 u52 52) u116 116),(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R Z5258 u38 38) u102 102)⟩,⟨⟨(R u71 Z749 71),Z6512,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u71 Z2019 71),(R u126 Z3205 126),(R (R (R (R Z5541 u29 29) u38 38) u93 93) u102 102)⟩,⟨⟨Z1105,(R (R Z6804 u52 52) u116 116),Z1105,Z1105⟩,Z2285,Z3512,Z5837⟩⟩,⟨⟨⟨(R u71 Z322 71),Z6172,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1547 u90 90) u93 93),(R (R Z7290 u52 52) u116 116),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,(R Z2610 u116 116),Z4922⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R Z6348 u80 80),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R u43 Z1773 43),Z7791,(R u43 Z1773 43),(R u43 Z1773 43)⟩,(R u121 Z2955 121),(R (R Z5425 u29 29) u93 93)⟩,⟨⟨(R u65 Z847 65),(R Z6560 u28 28),(R u65 Z847 65),(R u65 Z847 65)⟩,(R u121 Z2115 121),(R Z3261 u128 128),(R (R Z5602 u38 38) u102 102)⟩,⟨⟨(R u7 Z1139 7),(R (R Z6899 u52 52) u116 116),(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2344,Z3610,Z5976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6026,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u120 Z1212 120),(R (R (R Z6999 u28 28) u52 52) u116 116),(R u120 Z1212 120),(R u120 Z1212 120)⟩,Z2404,Z3708⟩,⟨⟨(R u1 Z392 1),(R (R Z6228 u52 52) u116 116),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R (R Z7451 u28 28) u52 52) u80 80) u116 116),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u53 Z2723 53),(R (R Z5002 u38 38) u102 102)⟩,⟨⟨Z654,(R Z6410 u28 28),Z654,Z654⟩,Z1848,(R u57 Z3031 57),Z5488⟩,⟨⟨Z917,Z6652,Z917,Z917⟩,Z2183,Z3375,(R (R Z5711 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6078,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1341,(R Z7073 u80 80),Z1341,Z1341⟩,Z2454,Z3805⟩,⟨⟨(R Z462 u12 12),(R Z6276 u104 104),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u1 Z1672 1),(R (R Z7586 u52 52) u116 116),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u53 Z2837 53),(R (R Z5211 u38 38) u102 102)⟩,⟨⟨(R u7 Z713 7),Z6464,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u7 Z1981 7),(R (R Z3118 u116 116) u128 128),(R (R Z5522 u29 29) u93 93)⟩,⟨⟨(R u53 Z1027 53),Z6708,(R u53 Z1027 53),(R u53 Z1027 53)⟩,(R u43 Z2247 43),Z3441,(R (R Z5746 u38 38) u102 102)⟩⟩,⟨⟨⟨(R Z268 u5 5),Z6128,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1384,(R (R Z7225 u52 52) u116 116),Z1384,Z1384⟩,(R u121 Z2535 121),Z3873⟩,⟨⟨(R (R Z545 u67 67) u107 107),(R Z6318 u80 80),(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,⟨Z1752,(R Z7755 u28 28),Z1752,Z1752⟩,(R u57 Z2939 57),(R (R Z5263 u38 38) u102 102)⟩,⟨⟨(R Z779 u12 12),Z6532,(R Z779 u12 12),(R Z779 u12 12)⟩,(R (R Z2051 u38 38) u56 56),(R u126 Z3209 126),(R (R Z5559 u29 29) u93 93)⟩,⟨⟨Z1113,(R (R Z6854 u52 52) u116 116),Z1113,Z1113⟩,(R Z2289 u107 107),Z3525,Z5852⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z6180,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨Z1560,(R Z7298 u80 80),Z1560,Z1560⟩,Z2632,Z4935⟩,⟨⟨Z599,(R Z6364 u28 28),Z599,Z599⟩,⟨(R (R Z1815 u67 67) u107 107),(R (R (R Z7810 u52 52) u104 104) u116 116),(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,(R u121 Z2959 121),(R (R Z5443 u38 38) u102 102)⟩,⟨⟨(R u65 Z854 65),Z6580,(R u65 Z854 65),(R u65 Z854 65)⟩,(R u121 Z2128 121),Z3320,Z5642⟩,⟨⟨(R u7 Z1146 7),Z6923,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2348,Z3616,Z5984⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z6038,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u120 Z1228 120),(R (R Z7032 u52 52) u116 116),(R u120 Z1228 120),(R u120 Z1228 120)⟩,Z2429,Z3716⟩,⟨⟨(R u65 Z415 65),Z6238,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1634,(R (R (R Z7472 u52 52) u80 80) u116 116),Z1634,Z1634⟩,(R (R u53 Z2740 53) u61 61),(R (R Z5007 u38 38) u102 102)⟩,⟨⟨(R Z676 u30 30),Z6428,(R Z676 u30 30),(R Z676 u30 30)⟩,(R (R Z1867 u104 104) u116 116),(R u121 Z3045 121),Z5498⟩,⟨⟨(R Z943 u3 3),(R (R Z6666 u52 52) u116 116),(R Z943 u3 3),(R Z943 u3 3)⟩,Z2188,Z3384,(R (R Z5725 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6086,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1359,(R Z7078 u80 80),Z1359,Z1359⟩,Z2472,Z3835⟩,⟨⟨(R u76 Z477 76),(R (R Z6288 u52 52) u116 116),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u65 Z1695 65),(R (R Z7628 u52 52) u116 116),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u120 Z2856 120),(R (R (R (R Z5224 u29 29) u38 38) u93 93) u102 102)⟩,⟨⟨(R u7 Z720 7),Z6478,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u7 Z1990 7),(R u126 (R u121 Z3151 121) 126),(R (R Z5530 u29 29) u93 93)⟩,⟨⟨(R (R (R Z1074 u69 69) u93 93) u117 117),(R Z6716 u80 80),(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,Z2254,Z3469,Z5768⟩⟩,⟨⟨⟨Z290,Z6144,Z290,Z290⟩,⟨Z1393,Z7258,Z1393,Z1393⟩,Z2560,Z3878⟩,⟨⟨(R u76 Z580 76),(R (R Z6330 u80 80) u104 104),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R Z1759 u102 102),(R (R (R Z7766 u28 28) u52 52) u116 116),(R Z1759 u102 102),(R Z1759 u102 102)⟩,(R u57 Z2947 57),Z5276⟩,⟨⟨Z811,(R Z6542 u28 28),Z811,Z811⟩,(R Z2055 u56 56),(R (R Z3232 u61 61) u64 64),(R (R Z5571 u29 29) u93 93)⟩,⟨⟨Z1124,(R (R Z6879 u52 52) u116 116),Z1124,Z1124⟩,Z2300,Z3564,Z5960⟩⟩,⟨⟨⟨(R u7 Z338 7),Z6192,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1588,(R Z7303 u80 80),Z1588,Z1588⟩,(R Z2638 u52 52),Z4956⟩,⟨⟨(R (R Z625 u5 5) u29 29),Z6376,(R (R Z625 u5 5) u29 29),(R (R Z625 u5 5) u29 29)⟩,⟨Z1819,(R (R Z7821 u52 52) u116 116),Z1819,Z1819⟩,(R u121 Z2963 121),(R (R Z5454 u38 38) u102 102)⟩,⟨⟨(R u20 Z868 20),Z6592,(R u20 Z868 20),(R u20 Z868 20)⟩,Z2143,Z3326,(R (R Z5661 u38 38) u102 102)⟩,⟨⟨(R u71 Z1161 71),Z6928,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u62 Z2360 62),Z3641,Z5994⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z6012 u104 104),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z1171 71),(R Z6938 u80 80),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u126 Z2384 126),Z3663⟩,⟨⟨(R u7 Z343 7),Z6212,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1601 u93 93),(R (R Z7381 u52 52) u116 116),(R Z1601 u93 93),(R Z1601 u93 93)⟩,Z2658,(R (R Z4971 u29 29) u93 93)⟩,⟨⟨(R (R Z646 u69 69) u93 93),Z6390,(R (R Z646 u69 69) u93 93),(R (R Z646 u69 69) u93 93)⟩,⟨Z1827,(R Z7834 u104 104),Z1827,Z1827⟩,Z3018,(R (R Z5462 u38 38) u102 102)⟩,⟨⟨Z897,(R (R Z6622 u52 52) u116 116),Z897,Z897⟩,(R Z2162 u58 58),Z3351,Z5685⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6050,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u121 Z1276 121),Z7060,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2441,Z3762⟩,⟨⟨(R u65 Z427 65),Z6252,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1656 u80 80) u128 128),Z7494,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,(R u62 (R u53 Z2781 53) 62),Z5035⟩,⟨⟨(R Z700 u80 80),Z6440,(R Z700 u80 80),(R Z700 u80 80)⟩,(R u53 Z1888 53),(R u121 Z3059 121),(R (R Z5511 u29 29) u93 93)⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R (R Z6682 u52 52) u104 104) u116 116),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,(R u43 Z2210 43),Z3415,(R (R Z5732 u38 38) u102 102)⟩⟩,⟨⟨⟨Z141,Z6102,Z141,Z141⟩,⟨Z1370,(R (R Z7161 u52 52) u116 116),Z1370,Z1370⟩,(R (R (R Z2504 u80 80) u104 104) u128 128),Z3860⟩,⟨⟨Z493,(R Z6300 u80 80),Z493,Z493⟩,⟨Z1712,(R (R Z7683 u52 52) u116 116),Z1712,Z1712⟩,(R Z2877 u117 117),(R (R Z5236 u38 38) u102 102)⟩,⟨⟨(R u71 Z745 71),Z6492,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u7 Z1997 7),(R u126 Z3198 126),(R (R (R (R Z5536 u29 29) u38 38) u93 93) u102 102)⟩,⟨⟨Z1088,(R Z6780 u80 80),Z1088,Z1088⟩,Z2282,Z3501,Z5782⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R (R Z6162 u52 52) u116 116),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R u126 Z1541 126),(R (R Z7281 u52 52) u116 116),(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2605,Z3883⟩,⟨⟨(R u76 Z588 76),(R Z6340 u80 80),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R Z1764 u102 102),(R Z7787 u104 104),(R Z1764 u102 102),(R Z1764 u102 102)⟩,(R u121 Z2952 121),(R (R Z5421 u29 29) u93 93)⟩,⟨⟨(R u65 Z840 65),(R (R Z6552 u28 28) u104 104),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u57 (R u43 Z2095 43) 57),(R Z3258 u128 128),Z5593⟩,⟨⟨(R u7 Z1132 7),Z6892,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2334,Z3575,(R Z5970 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6020,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1182,(R (R (R Z6944 u52 52) u80 80) u116 116),Z1182,Z1182⟩,(R Z2396 u102 102),Z3691⟩,⟨⟨(R u71 Z366 71),Z6220,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1605 u93 93),(R Z7412 u80 80),(R Z1605 u93 93),(R Z1605 u93 93)⟩,(R Z2663 u116 116),(R (R Z4978 u29 29) u93 93)⟩,⟨⟨(R (R Z651 u69 69) u93 93),Z6400,(R (R Z651 u69 69) u93 93),(R (R Z651 u69 69) u93 93)⟩,⟨Z1836,(R (R Z7849 u52 52) u116 116),Z1836,Z1836⟩,(R u57 Z3022 57),Z5471⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z6644,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,Z2173,Z3359,Z5707⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6068,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z7068 u80 80),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,(R Z2450 u107 107),Z3780⟩,⟨⟨Z440,Z6264,Z440,Z440⟩,⟨(R u1 Z1663 1),(R (R (R Z7559 u52 52) u104 104) u116 116),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u126 Z2816 126),Z5049⟩,⟨⟨Z705,(R Z6454 u28 28),Z705,Z705⟩,(R (R (R Z1922 u69 69) u102 102) u117 117),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z5516 u29 29) u93 93)⟩,⟨⟨(R u20 Z976 20),(R (R Z6696 u52 52) u116 116),(R u20 Z976 20),(R u20 Z976 20)⟩,(R u43 Z2243 43),Z3425,(R (R Z5741 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u76 Z185 76),Z6114,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1376,Z7179,Z1376,Z1376⟩,(R u57 Z2509 57),Z3864⟩,⟨⟨(R u76 Z522 76),(R (R Z6312 u28 28) u80 80),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1740,(R (R (R Z7739 u28 28) u52 52) u116 116),Z1740,Z1740⟩,(R (R u120 (R Z2928 u104 104) 120) u128 128),(R (R Z5260 u38 38) u102 102)⟩,⟨⟨(R u71 Z751 71),(R Z6516 u104 104),(R u71 Z751 71),(R u71 Z751 71)⟩,(R u71 Z2021 71),(R u126 Z3206 126),(R (R Z5543 u29 29) u93 93)⟩,⟨⟨Z1106,(R (R Z6816 u52 52) u116 116),Z1106,Z1106⟩,(R u76 Z2286 76),Z3519,Z5841⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z6174 u80 80),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1553,(R Z7293 u80 80),Z1553,Z1553⟩,Z2611,(R (R Z4926 u38 38) u102 102)⟩,⟨⟨(R (R u76 Z595 76) u80 80),Z6352,(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨(R Z1788 u3 3),(R (R Z7792 u52 52) u116 116),(R Z1788 u3 3),(R Z1788 u3 3)⟩,(R u121 Z2956 121),(R (R Z5426 u29 29) u93 93)⟩,⟨⟨(R u65 Z849 65),(R (R (R Z6562 u28 28) u52 52) u116 116),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u121 Z2117 121),Z3317,(R (R Z5606 u38 38) u102 102)⟩,⟨⟨(R u7 Z1141 7),Z6918,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2345,Z3613,Z5978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z6030,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u120 Z1217 120),(R (R Z7020 u52 52) u116 116),(R u120 Z1217 120),(R u120 Z1217 120)⟩,(R u43 Z2407 43),Z3710⟩,⟨⟨(R u1 Z396 1),Z6232,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z7456 u80 80) u104 104),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u53 Z2729 53),(R (R Z5004 u38 38) u102 102)⟩,⟨⟨Z657,(R Z6412 u28 28),Z657,Z657⟩,Z1853,(R u57 (R u43 Z3032 43) 57),Z5489⟩,⟨⟨(R u20 Z922 20),(R Z6656 u104 104),(R u20 Z922 20),(R u20 Z922 20)⟩,Z2185,Z3376,(R (R Z5712 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6080,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1352,(R Z7074 u80 80),Z1352,Z1352⟩,Z2459,Z3823⟩,⟨⟨(R u76 Z467 76),Z6278,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u65 Z1689 65),(R (R (R Z7595 u28 28) u52 52) u116 116),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u53 Z2838 53),Z5212⟩,⟨⟨(R u7 Z714 7),Z6468,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u7 Z1984 7),(R (R Z3119 u116 116) u128 128),(R (R Z5524 u29 29) u93 93)⟩,⟨⟨(R (R Z1044 u5 5) u29 29),(R (R Z6712 u52 52) u116 116),(R (R Z1044 u5 5) u29 29),(R (R Z1044 u5 5) u29 29)⟩,(R u43 Z2248 43),Z3443,(R (R Z5752 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u38 38),(R Z6130 u28 28),(R (R Z269 u5 5) u38 38),(R (R Z269 u5 5) u38 38)⟩,⟨Z1389,(R (R Z7236 u52 52) u116 116),Z1389,Z1389⟩,(R u121 Z2541 121),Z3874⟩,⟨⟨(R u76 Z574 76),(R Z6322 u80 80),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1753,(R (R (R Z7757 u28 28) u52 52) u116 116),Z1753,Z1753⟩,(R u57 Z2940 57),(R (R Z5266 u38 38) u102 102)⟩,⟨⟨(R Z780 u12 12),(R Z6534 u28 28),(R Z780 u12 12),(R Z780 u12 12)⟩,(R Z2052 u38 38),(R (R u126 Z3210 126) u128 128),(R (R Z5565 u29 29) u93 93)⟩,⟨⟨Z1114,(R (R Z6861 u52 52) u116 116),Z1114,Z1114⟩,Z2295,Z3528,Z5954⟩⟩,⟨⟨⟨Z334,Z6182,Z334,Z334⟩,⟨(R Z1574 u29 29),(R Z7299 u80 80),(R Z1574 u29 29),(R Z1574 u29 29)⟩,(R Z2634 u52 52),Z4936⟩,⟨⟨(R (R Z620 u5 5) u29 29),Z6368,(R (R Z620 u5 5) u29 29),(R (R Z620 u5 5) u29 29)⟩,⟨(R (R Z1816 u67 67) u107 107),(R (R Z7813 u52 52) u116 116),(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,(R u121 Z2960 121),Z5447⟩,⟨⟨(R u65 Z856 65),(R Z6584 u104 104),(R u65 Z856 65),(R u65 Z856 65)⟩,(R Z2131 u107 107),Z3321,(R (R Z5653 u38 38) u102 102)⟩,⟨⟨(R u7 Z1148 7),Z6924,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u62 Z2351 62),Z3619,Z5988⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z6042 u80 80),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1229 u84 84),Z7054,(R Z1229 u84 84),(R Z1229 u84 84)⟩,Z2430,Z3722⟩,⟨⟨(R u65 Z418 65),Z6240,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1637,(R (R (R Z7477 u52 52) u80 80) u116 116),Z1637,Z1637⟩,(R (R u53 Z2741 53) u61 61),(R (R Z5010 u38 38) u102 102)⟩,⟨⟨Z683,(R Z6432 u104 104),Z683,Z683⟩,(R (R Z1869 u104 104) u116 116),(R u121 Z3046 121),Z5501⟩,⟨⟨Z958,(R (R Z6668 u52 52) u116 116),Z958,Z958⟩,(R u43 Z2194 43),Z3385,(R (R Z5726 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6090,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1363 u28 28),(R (R (R Z7080 u52 52) u80 80) u116 116),(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R Z2475 u64 64),Z3840⟩,⟨⟨(R u76 Z479 76),Z6292,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u65 Z1698 65),(R (R Z7630 u52 52) u116 116),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u120 Z2857 120),(R (R Z5225 u29 29) u93 93)⟩,⟨⟨(R u7 Z722 7),Z6480,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u7 Z1992 7),(R u126 (R u121 Z3156 121) 126),(R (R Z5531 u29 29) u93 93)⟩,⟨⟨(R (R (R Z1075 u69 69) u93 93) u117 117),Z6732,(R (R (R Z1075 u69 69) u93 93) u117 117),(R (R (R Z1075 u69 69) u93 93) u117 117)⟩,Z2256,Z3470,Z5772⟩⟩,⟨⟨⟨(R Z294 u69 69),Z6148,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u76 Z1426 76),Z7261,(R u76 Z1426 76),(R u76 Z1426 76)⟩,Z2570,Z3879⟩,⟨⟨(R u76 Z581 76),(R (R Z6332 u80 80) u104 104),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R Z1760 u102 102),(R (R (R Z7768 u28 28) u52 52) u116 116),(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z5301⟩,⟨⟨(R u1 Z814 1),(R Z6544 u28 28),(R u1 Z814 1),(R u1 Z814 1)⟩,(R (R Z2056 u38 38) u56 56),(R (R Z3233 u61 61) u64 64),(R (R Z5576 u29 29) u93 93)⟩,⟨⟨Z1126,(R (R Z6881 u52 52) u116 116),Z1126,Z1126⟩,Z2308,Z3566,Z5962⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z6194 u28 28),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1589,(R (R (R Z7305 u52 52) u80 80) u116 116),Z1589,Z1589⟩,Z2651,Z4964⟩,⟨⟨Z626,Z6378,Z626,Z626⟩,⟨Z1820,(R (R (R Z7825 u52 52) u104 104) u116 116),Z1820,Z1820⟩,(R u121 Z2964 121),(R (R Z5456 u38 38) u102 102)⟩,⟨⟨(R u26 Z873 26),(R (R Z6594 u52 52) u116 116),(R u26 Z873 26),(R u26 Z873 26)⟩,Z2151,Z3327,Z5665⟩,⟨⟨(R u71 Z1163 71),(R Z6932 u80 80),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u62 Z2364 62),Z3645,Z5996⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20103 ok20103)
