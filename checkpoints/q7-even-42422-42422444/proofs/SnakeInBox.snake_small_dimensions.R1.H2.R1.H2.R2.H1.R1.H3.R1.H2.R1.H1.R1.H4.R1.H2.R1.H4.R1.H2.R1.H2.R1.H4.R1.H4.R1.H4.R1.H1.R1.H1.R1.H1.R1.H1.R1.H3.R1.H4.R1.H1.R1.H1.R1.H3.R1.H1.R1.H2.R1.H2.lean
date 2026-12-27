import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s42341 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 9060171787) (lf 882806693846089776) (lf 90117)) (node (lf 1026915284114751620) (lf 125355869110316) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 58829979607107) (lf 15435874390) (lf 58829979607107) (lf 58829979607107)) (node (lf 1900720) (lf 138004682702958) (lf 1900720) (lf 1900720))) (node (node (lf 1400971) (lf 1035944471588290644) (lf 1400971) (lf 1400971)) (node (lf 846773498580123788) (lf 16643981364) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 6376054807) (lf 1130534357481406472) (lf 6376054807) (lf 6376054807)) (node (lf 1007725) (lf 8559964864919107715080) (lf 1007725) (lf 1007725))) (node (node (lf 14295474325) (lf 8043600157037493141532) (lf 14295474325) (lf 14295474325)) (node (lf 135802102669463) (lf 1026937269984591930) (lf 135802102669463) (lf 135802102669463)) (node (lf 1008928926708908190) (lf 134702523662358) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3326245) (lf 8559955859918876213260) (lf 3326245) (lf 3326245))) (node (node (lf 103914386137229) (lf 94561892728876) (lf 103914386137229) (lf 103914386137229)) (node (lf 14161584323) (lf 8412670170690432434248) (lf 14161584323) (lf 14161584323)) (node (lf 1108016365787996386) (lf 1103486373316771876) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3277139) (lf 972878684917268506) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1138823) (lf 1116978478823964700) (lf 1044957171689521246) (lf 1138823)) (node (lf 3288653833) (lf 116553870164020) (lf 3288653833) (lf 3288653833)) (node (lf 1605772) (lf 125359358771296) (lf 1605772) (lf 1605772)) (node (lf 2056439) (lf 1130525565817438282) (lf 2056439) (lf 2056439))) (node (node (lf 385055) (lf 1053962168901124186) (lf 385055) (lf 385055)) (node (lf 12819243183) (lf 8486367065097252634678) (lf 12819243183) (lf 12819243183)) (node (lf 123709622493385) (lf 138001058463756) (lf 123709622493385) (lf 123709622493385)) (node (lf 3326211) (lf 828752500516749320) (lf 3326211) (lf 3326211))) (node (node (lf 12416376981) (lf 7379562406379015110684) (lf 12416376981) (lf 12416376981)) (node (lf 136352328261814) (lf 1035951066443415610) (lf 136352328261814) (lf 136352328261814)) (node (lf 6913040483) (lf 1103472078994309146) (lf 6913040483) (lf 6913040483)) (node (lf 3522861) (lf 7969786150348663422988) (lf 3522861) (lf 3522861))) (node (node (lf 6375858207) (lf 8412535047308448284716) (lf 6375858207) (lf 6375858207)) (node (lf 15369543875) (lf 123158724870216) (lf 15369543875) (lf 15369543875)) (node (lf 8121032777) (lf 101166210785318) (lf 8121032777) (lf 8121032777)) (node (lf 3408225) (lf 972885277557686304) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1409392645) (lf 5771788299) (lf 1409392645) (lf 1409392645)) (node (lf 90068884532267570048622602) (lf 954873077803057204) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5839151171) (lf 1130480481410842632) (lf 5839151171) (lf 5839151171)) (node (lf 2007269) (lf 630578716770140168) (lf 2007269) (lf 2007269))) (node (node (lf 7600842271574581133446) (lf 774704901304713244) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11879686289) (lf 116560447045686) (lf 11879686289) (lf 11879686289)) (node (lf 52232909840411) (lf 1130493676355878932) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293453) (lf 7969786148149640167432) (lf 3293453) (lf 3293453))) (node (node (lf 32437539397651) (lf 954848888681562140) (lf 32437539397651) (lf 32437539397651)) (node (lf 96111964126363120197550110) (lf 109964048269376) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 59930162520133) (lf 1130525562596212762) (lf 59930162520133) (lf 59930162520133)) (node (lf 3440955) (lf 828753600833699860) (lf 3440955) (lf 3440955))) (node (node (lf 2617548835) (lf 8265006130714777223212) (lf 2617548835) (lf 2617548835)) (node (lf 179227241021506) (lf 14227783764) (lf 179227241021506) (lf 179227241021506)) (node (lf 61030076604459) (lf 138001058709546) (lf 61030076604459) (lf 61030076604459)) (node (lf 3457387) (lf 7969849213937586257956) (lf 3457387) (lf 3457387)))) (node (node (node (lf 7231862348606289805445) (lf 123154631229498) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11068262641749675245580) (lf 125351037157428) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 102762974708232082422267924) (lf 1130500272620437512) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1693419988264583256) (lf 828743704423596040) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 12013723795) (lf 864776894657495068) (lf 12013723795) (lf 12013723795)) (node (lf 34638307680295) (lf 126456051843126) (lf 34638307680295) (lf 34638307680295)) (node (lf 6510321749) (lf 1130525562193559572) (lf 6510321749) (lf 6510321749)) (node (lf 3162395) (lf 8191327221019652587528) (lf 3162395) (lf 3162395))) (node (node (lf 981870491076804746) (lf 8486484144393913319452) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 106115691421881) (lf 8486484164185122619456) (lf 106115691421881) (lf 106115691421881)) (node (lf 9003056068993060733092) (lf 134704670638112) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3342661) (lf 1044936278686892054) (lf 3342661) (lf 3342661))) (node (node (lf 1351717) (lf 1008900880974135340) (lf 1351717) (lf 1351717)) (node (lf 57730333745221) (lf 128657088397396) (lf 57730333745221) (lf 57730333745221)) (node (lf 61030076833839) (lf 1130522265537675312) (lf 61030076833839) (lf 61030076833839)) (node (lf 3408249) (lf 1071957877524906022) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 155659) (lf 85770967089180) (lf 7969876242132420296752) (lf 155659)) (node (lf 6912663591) (lf 136350985551916) (lf 6912663591) (lf 6912663591)) (node (lf 12175328519691862294538) (lf 8412724223781565628506) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 974899) (lf 1130522266477199422) (lf 974899) (lf 974899))) (node (node (lf 1206980094170578948) (lf 14227767307) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 3288719403) (lf 100061329965110) (lf 3288719403) (lf 3288719403)) (node (lf 53332287348821) (lf 1130485979237498892) (lf 53332287348821) (lf 53332287348821)) (node (lf 2007229) (lf 7453178234893030866952) (lf 2007229) (lf 2007229))) (node (node (lf 1237015) (lf 8633895967397272535068) (lf 1237015) (lf 1237015)) (node (lf 135802505322647) (lf 14227767354) (lf 135802505322647) (lf 135802505322647)) (node (lf 6510338137) (lf 1103489670912180246) (lf 6510338137) (lf 6510338137)) (node (lf 3408169) (lf 828747003226963980) (lf 3408169) (lf 3408169))) (node (node (lf 846763051944411276) (lf 94563771777068) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1017928978064244931) (lf 981894675970048072) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 1108016365787996326) (lf 1130514568150859812) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3490133) (lf 792723697592205344) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1204363) (lf 94567328596012) (lf 8560289153779092930622) (lf 1204363)) (node (lf 7046832165) (lf 125351036928052) (lf 7046832165) (lf 7046832165)) (node (lf 130856783569098) (lf 136354475212896) (lf 130856783569098) (lf 130856783569098)) (node (lf 2056419) (lf 1130525566756962392) (lf 2056419) (lf 2056419))) (node (node (lf 1302673) (lf 15033491552) (lf 1302673) (lf 1302673)) (node (lf 16040452267) (lf 8265042165009354391606) (lf 16040452267) (lf 16040452267)) (node (lf 14564368585) (lf 1103500665357533196) (lf 14564368585) (lf 14564368585)) (node (lf 3514795) (lf 6494001586253917896712) (lf 3514795) (lf 3514795))) (node (node (lf 14564139159) (lf 8265006121918684200988) (lf 14564139159) (lf 14564139159)) (node (lf 11585104749883086422042) (lf 1053967664244621370) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 7181459523) (lf 1103475377529241626) (lf 7181459523) (lf 7181459523)) (node (lf 3375413) (lf 8191327223218675843084) (lf 3375413) (lf 3375413))) (node (node (lf 12819095703) (lf 864785690750566444) (lf 12819095703) (lf 12819095703)) (node (lf 13490495621) (lf 8634112164368642523208) (lf 13490495621) (lf 13490495621)) (node (lf 16712016103) (lf 1130507971215212582) (lf 16712016103) (lf 16712016103)) (node (lf 3375461) (lf 8191102056431446442020) (lf 3375461) (lf 3375461)))) (node (node (node (lf 4630683653) (lf 136348770959412) (lf 4630683653) (lf 4630683653)) (node (lf 783720904639398026) (lf 1035937872303685684) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14295916739) (lf 1130485978969063432) (lf 14295916739) (lf 14295916739)) (node (lf 8121147479) (lf 6493884492663606050824) (lf 8121147479) (lf 8121147479))) (node (node (lf 96766755176584) (lf 7379472334386467536924) (lf 96766755176584) (lf 96766755176584)) (node (lf 3691421747) (lf 1116992771199778870) (lf 3691421747) (lf 3691421747)) (node (lf 122610245066955) (lf 1130496974890811412) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244303) (lf 909828288926007304) (lf 3244303) (lf 3244303))) (node (node (lf 50031738707987) (lf 8486457122796149047324) (lf 50031738707987) (lf 50031738707987)) (node (lf 106115691372703) (lf 8412670166292385923136) (lf 106115691372703) (lf 106115691372703)) (node (lf 57731139018789) (lf 137999715434528) (lf 57731139018789) (lf 57731139018789)) (node (lf 3244351) (lf 8191327227616722354196) (lf 3244351) (lf 3244351))) (node (node (lf 6644097059) (lf 105564659515436) (lf 6644097059) (lf 6644097059)) (node (lf 598085) (lf 8412724220483030745172) (lf 598085) (lf 598085)) (node (lf 109412288167125515646877738) (lf 1103500667370799146) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3285391) (lf 8560262117887677497380) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1122313) (lf 475147) (lf 1122313) (lf 1122313)) (node (lf 11068532859376786243596) (lf 1008926169741606964) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 119311307530389) (lf 1130507969201946632) (lf 119311307530389) (lf 119311307530389)) (node (lf 136904835801273) (lf 8559955857719852957704) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 7748434236364146507923) (lf 981870486713958428) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65425170161687) (lf 954868679756480570) (lf 65425170161687) (lf 65425170161687)) (node (lf 1826911) (lf 1130534358286712852) (lf 1826911) (lf 1826911)) (node (lf 3293467) (lf 5682263784414951669772) (lf 3293467) (lf 3293467))) (node (node (lf 18143888236557) (lf 8486511165991677591580) (lf 18143888236557) (lf 18143888236557)) (node (lf 869299194305118384) (lf 8634085138372831739968) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7047274595) (lf 134705744511008) (lf 7047274595) (lf 7047274595)) (node (lf 3260743) (lf 8560262110191096102934) (lf 3260743) (lf 3260743))) (node (node (lf 6778363941) (lf 11543429164) (lf 6778363941) (lf 6778363941)) (node (lf 7047028745) (lf 1053962166686400598) (lf 7047028745) (lf 7047028745)) (node (lf 16040943847) (lf 134702926594110) (lf 16040943847) (lf 16040943847)) (node (lf 3506553) (lf 8560262118987189125158) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 548883) (lf 85770967367708) (lf 999903583229689918) (lf 548883)) (node (lf 819750800901554310) (lf 100061329932340) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 15772246211) (lf 125358956118106) (lf 15772246211) (lf 15772246211)) (node (lf 811059) (lf 1130531062570352702) (lf 811059) (lf 811059))) (node (node (lf 95118293082253) (lf 126452897726550) (lf 95118293082253) (lf 95118293082253)) (node (lf 3154468903) (lf 1035927976698921014) (lf 3154468903) (lf 3154468903)) (node (lf 66526963769431) (lf 1103472078054785036) (lf 66526963769431) (lf 66526963769431)) (node (lf 3195139) (lf 792708304429383688) (lf 3195139) (lf 3195139))) (node (node (lf 1252047979033059346) (lf 900805692213379100) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 9076653869361651925142) (lf 136347495612474) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510288929) (lf 1130522263792844822) (lf 6510288929) (lf 6510288929)) (node (lf 3195179) (lf 747674506507845644) (lf 3195179) (lf 3195179))) (node (node (lf 2214846487) (lf 1035922479140732972) (lf 2214846487) (lf 2214846487)) (node (lf 55531042021381) (lf 1117002666804428872) (lf 55531042021381) (lf 55531042021381)) (node (lf 57731273498697) (lf 1103509463061299236) (lf 57731273498697) (lf 57731273498697)) (node (lf 3359067) (lf 792724797103849504) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1597587) (lf 11543830572) (lf 1597587) (lf 1597587)) (node (lf 1333122666856742920) (lf 954868679756480564) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 22549364808) (lf 136354743648356) (lf 22549364808) (lf 22549364808)) (node (lf 1859763) (lf 1130534362850115672) (lf 1859763) (lf 1859763))) (node (node (lf 1433739) (lf 1117019160485757030) (lf 1433739) (lf 1433739)) (node (lf 1450033) (lf 109963377180726) (lf 1450033) (lf 1450033)) (node (lf 16711950553) (lf 1103512759985618956) (lf 16711950553) (lf 16711950553)) (node (lf 3211529) (lf 7453232278088559411208) (lf 3211529) (lf 3211529))) (node (node (lf 14564139145) (lf 105563585773596) (lf 14564139145) (lf 14564139145)) (node (lf 105565801250972) (lf 15435874362) (lf 105565801250972) (lf 105565801250972)) (node (lf 15369789635) (lf 138001058578458) (lf 15369789635) (lf 15369789635)) (node (lf 3506485) (lf 6125012668180596998164) (lf 3506485) (lf 3506485))) (node (node (lf 35736342749213) (lf 981879282807029804) (lf 35736342749213) (lf 35736342749213)) (node (lf 15369674949) (lf 128656283091016) (lf 15369674949) (lf 15369674949)) (node (lf 15638241481) (lf 1130522264866586662) (lf 15638241481) (lf 15638241481)) (node (lf 3506533) (lf 828759099465662500) (lf 3506533) (lf 3506533)))) (node (node (node (lf 11074084997) (lf 900819990092513334) (lf 11074084997) (lf 11074084997)) (node (lf 1053937981793255562) (lf 981901273039798324) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 981901281160872082) (lf 137997836353544) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 7986667575) (lf 8190984947447971807240) (lf 7986667575) (lf 7986667575))) (node (node (lf 5570207763) (lf 8264916049926136627228) (lf 5570207763) (lf 5570207763)) (node (lf 3691405347) (lf 119858981978166) (lf 3691405347) (lf 3691405347)) (node (lf 1126021967331868874) (lf 138001058529300) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3178773) (lf 1071957875511640072) (lf 3178773) (lf 3178773))) (node (node (lf 85232590957989897410068490) (lf 981870486714236956) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105565935485086) (lf 116561118134336) (lf 105565935485086) (lf 105565935485086)) (node (lf 107598678058756990325784612) (lf 138000118136864) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3375425) (lf 855766396733489174) (lf 3375425) (lf 3375425))) (node (node (lf 12013838499) (lf 9150485875051465343020) (lf 12013838499) (lf 12013838499)) (node (lf 729161) (lf 123159530176596) (lf 729161) (lf 729161)) (node (lf 1126030764498763978) (lf 1130531061228175402) (lf 1126030764498763978) (lf 1126030764498763978)) (node (lf 3359091) (lf 828759099599880230) (lf 3359091) (lf 3359091)))) (node (node (node (lf 900799099506311300) (lf 12885426187) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 95119232770189) (lf 1035951066443415604) (lf 95119232770189) (lf 95119232770189)) (node (lf 1098997070630109332) (lf 1130514566271811592) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 9187586568371679461560) (lf 6051207670890045292552) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 46732801122323) (lf 1053928081825628188) (lf 46732801122323) (lf 46732801122323)) (node (lf 105015777091763) (lf 1035933474257109050) (lf 105015777091763) (lf 105015777091763)) (node (lf 12913153249393756520478) (lf 137998775877654) (lf 12913153249393756520478) (lf 12913153249393756520478)) (node (lf 3522845) (lf 6272559594774731063308) (lf 3522845) (lf 3522845))) (node (node (lf 18143888187405) (lf 8634103132980131954716) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115490054320) (lf 125357211287616) (lf 106115490054320) (lf 106115490054320)) (node (lf 108203214782563847118798886) (lf 1130494776941264932) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3195211) (lf 855768595756744730) (lf 3195211) (lf 3195211))) (node (node (lf 55528894341157) (lf 119858310889516) (lf 55528894341157) (lf 55528894341157)) (node (lf 128107668906121) (lf 1053965465221333078) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040911023) (lf 138002266783818) (lf 16040911023) (lf 16040911023)) (node (lf 3375485) (lf 882806693443436586) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1138821) (lf 1035913685262712860) (lf 972888582535184458) (lf 1138821)) (node (lf 8486322024707295297670) (lf 1035927976698888244) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1654980) (lf 136354072559706) (lf 1654980) (lf 1654980)) (node (lf 2056437) (lf 1103509465208782916) (lf 2056437) (lf 2056437))) (node (node (lf 10537246853) (lf 1138774) (lf 10537246853) (lf 10537246853)) (node (lf 7449468967) (lf 7379562420672666271798) (lf 7449468967) (lf 7449468967)) (node (lf 66526426865737) (lf 1103475376589717516) (lf 66526426865737) (lf 66526426865737)) (node (lf 3260675) (lf 972852292208558088) (lf 3260675) (lf 3260675))) (node (node (lf 12282159251) (lf 1026906483658801180) (lf 12282159251) (lf 12282159251)) (node (lf 12953526455) (lf 1035947767908483130) (lf 12953526455) (lf 12953526455)) (node (lf 1843422) (lf 1130531059885998102) (lf 1843422) (lf 1843422)) (node (lf 3326251) (lf 7969732107153134878732) (lf 3326251) (lf 3326251))) (node (node (lf 4228112411) (lf 7379517379178834346028) (lf 4228112411) (lf 4228112411)) (node (lf 13490495683) (lf 119860189937736) (lf 13490495683) (lf 13490495683)) (node (lf 7047274569) (lf 1103475378334548006) (lf 7047274569) (lf 7047274569)) (node (lf 3539291) (lf 118759604551712) (lf 3539291) (lf 3539291)))) (node (node (node (lf 872488965) (lf 105557411659787) (lf 872488965) (lf 872488965)) (node (lf 58827831877675) (lf 1026926274868150324) (lf 58827831877675) (lf 58827831877675)) (node (lf 6107603027) (lf 137999045009434) (lf 6107603027) (lf 6107603027)) (node (lf 958565) (lf 1130534363923857512) (lf 958565) (lf 958565))) (node (node (lf 1695879) (lf 15704580202) (lf 1695879) (lf 1695879)) (node (lf 11879702701) (lf 8412670160794827784246) (lf 11879702701) (lf 11879702701)) (node (lf 52233044189211) (lf 1130488178797658132) (lf 52233044189211) (lf 52233044189211)) (node (lf 3178765) (lf 828755799051681800) (lf 3178765) (lf 3178765))) (node (node (lf 972878684649324680) (lf 8486403079600620503068) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 35738356244511) (lf 900825484362317888) (lf 35738356244511) (lf 35738356244511)) (node (lf 15504007331) (lf 1130511268944838682) (lf 15504007331) (lf 15504007331)) (node (lf 3424567) (lf 747678904554356756) (lf 3424567) (lf 3424567))) (node (node (lf 10625756967207516225564) (lf 1116987273641410604) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 8412670170696942895236) (lf 1026937269984608340) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925227) (lf 1103512761730449446) (lf 1925227) (lf 1925227)) (node (lf 3457383) (lf 972878685588357156) (lf 3457383) (lf 3457383)))) (node (node (node (lf 13221601413) (lf 109955995090955) (lf 13221601413) (lf 13221601413)) (node (lf 24741897609229) (lf 1117009263874179124) (lf 24741897609229) (lf 24741897609229)) (node (lf 48933972254741) (lf 1130494775062216712) (lf 48933972254741) (lf 48933972254741)) (node (lf 136356019617974) (lf 5682263782215928414216) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 10403094675) (lf 9150359765465805717532) (lf 10403094675) (lf 10403094675)) (node (lf 1387172460461703188) (lf 123157516910646) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 9224371956382669815962) (lf 1103492969312894996) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3211543) (lf 8560145008904202862600) (lf 3211543) (lf 3211543))) (node (node (lf 120407194820755) (lf 1116978477548617756) (lf 120407194820755) (lf 120407194820755)) (node (lf 35738356162593) (lf 1053947873035206720) (lf 35738356162593) (lf 35738356162593)) (node (lf 125909316706469) (lf 134702925594656) (lf 125909316706469) (lf 125909316706469)) (node (lf 3547567) (lf 7969741119849947774998) (lf 3547567) (lf 3547567))) (node (node (lf 15235080355) (lf 8412670155297269645356) (lf 15235080355) (lf 15235080355)) (node (lf 7047028745) (lf 125358553464916) (lf 7047028745) (lf 7047028745)) (node (lf 7315742821) (lf 138001058758704) (lf 7315742821) (lf 7315742821)) (node (lf 3506547) (lf 909828290939273254) (lf 3506547) (lf 3506547)))) (node (node (node (lf 352267) (lf 13422878792) (lf 352267) (lf 352267)) (node (lf 103915728511117) (lf 1117018059967332404) (lf 103915728511117) (lf 103915728511117)) (node (lf 52232775720983) (lf 1130525561388253192) (lf 52232775720983) (lf 52232775720983)) (node (lf 1007707) (lf 828744803935240200) (lf 1007707) (lf 1007707))) (node (node (lf 10537312403) (lf 7084369465202851627036) (lf 10537312403) (lf 10537312403)) (node (lf 105015777091735) (lf 1035937872303685690) (lf 105015777091735) (lf 105015777091735)) (node (lf 123710025195679) (lf 1130494776001740822) (lf 123710025195679) (lf 123710025195679)) (node (lf 3277089) (lf 7231790286609372577804) (lf 3277089) (lf 3277089))) (node (node (lf 10478164982626875817996) (lf 126454307012636) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 5570601027) (lf 136352327729216) (lf 5570601027) (lf 5570601027)) (node (lf 131407277777063) (lf 1130500274499485732) (lf 131407277777063) (lf 131407277777063)) (node (lf 3211601) (lf 8191102050933888303130) (lf 3211601) (lf 3211601))) (node (node (lf 94569074278532) (lf 9150593961442522431532) (lf 94569074278532) (lf 94569074278532)) (node (lf 1044953874296242312) (lf 1053967664244621398) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1949928) (lf 138003608961118) (lf 1949928) (lf 1949928)) (node (lf 3473789) (lf 8781505956480817807402) (lf 3473789) (lf 3473789)))))) (node (node (node (node (node (lf 155653) (lf 123154362793995) (lf 972878686393663536) (lf 155653)) (node (lf 125355869642884) (lf 8634112148975479734316) (lf 125355869642884) (lf 125355869642884)) (node (lf 1486237360089219082) (lf 1117021358502264918) (lf 1486237360089219082) (lf 1486237360089219082)) (node (lf 1007735) (lf 1130511271360757822) (lf 1007735) (lf 1007735))) (node (node (lf 1663115) (lf 1117009263874179083) (lf 1663115) (lf 1663115)) (node (lf 846771849111306380) (lf 864791188308705334) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7986667543) (lf 1103463281961631756) (lf 7986667543) (lf 7986667543)) (node (lf 893021) (lf 693629111553441800) (lf 893021) (lf 893021))) (node (node (lf 14295408773) (lf 8264961085922410414108) (lf 14295408773) (lf 14295408773)) (node (lf 100617327796375) (lf 1035944469373550650) (lf 100617327796375) (lf 100617327796375)) (node (lf 123160269275294) (lf 138001058545686) (lf 123160269275294) (lf 123160269275294)) (node (lf 3227943) (lf 8781316788803793485836) (lf 3227943) (lf 3227943))) (node (node (lf 86321998758028) (lf 864785690750517292) (lf 86321998758028) (lf 86321998758028)) (node (lf 15235326147) (lf 8486457146985404858440) (lf 15235326147) (lf 15235326147)) (node (lf 9076870068535266394278) (lf 1130507971080994852) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3391829) (lf 999900282681540634) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1204359) (lf 10470088732) (lf 7969876249829001691198) (lf 1204359)) (node (lf 7046832167) (lf 5771837492) (lf 7046832167) (lf 7046832167)) (node (lf 14966972619) (lf 126458870415456) (lf 14966972619) (lf 14966972619)) (node (lf 2023651) (lf 1130531063375659082) (lf 2023651) (lf 2023651))) (node (node (lf 148437157003274) (lf 14630838362) (lf 148437157003274) (lf 148437157003274)) (node (lf 16040468655) (lf 105565330604086) (lf 16040468655) (lf 16040468655)) (node (lf 136904298930389) (lf 1130507969470382092) (lf 136904298930389) (lf 136904298930389)) (node (lf 3350935) (lf 7969732104954111623176) (lf 3350935) (lf 3350935))) (node (node (lf 14563860629) (lf 7822284264148849655836) (lf 14563860629) (lf 14563860629)) (node (lf 34638576050203) (lf 1117015860944044090) (lf 34638576050203) (lf 34638576050203)) (node (lf 7181475939) (lf 1130493676758532122) (lf 7181475939) (lf 7181475939)) (node (lf 3178801) (lf 855785093665898508) (lf 3178801) (lf 3178801))) (node (node (lf 10671579287) (lf 8486322023603420708908) (lf 10671579287) (lf 10671579287)) (node (lf 125908377182403) (lf 8486529204579442917448) (lf 125908377182403) (lf 125908377182403)) (node (lf 15638257893) (lf 134702523793446) (lf 15638257893) (lf 15638257893)) (node (lf 3440993) (lf 999917870841004064) (lf 3440993) (lf 3440993)))) (node (node (node (lf 2483134469) (lf 125351036878859) (lf 2483134469) (lf 2483134469)) (node (lf 90068884532267569981440010) (lf 109956934729780) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5839151123) (lf 1103463281693196296) (lf 5839151123) (lf 5839151123)) (node (lf 2007253) (lf 6051162634893771505672) (lf 2007253) (lf 2007253))) (node (node (lf 9731940489) (lf 6715389547731715719196) (lf 9731940489) (lf 9731940489)) (node (lf 12953460881) (lf 981884780365398070) (lf 12953460881) (lf 12953460881)) (node (lf 104576584825608357357961290) (lf 1103473178103300116) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3326221) (lf 8191147077034557440008) (lf 3326221) (lf 3326221))) (node (node (lf 50029725442067) (lf 8043735265026314502172) (lf 50029725442067) (lf 50029725442067)) (node (lf 11732417495893667069982) (lf 954868679890862144) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 59930162520101) (lf 1130531060154433562) (lf 59930162520101) (lf 59930162520101)) (node (lf 3473723) (lf 882806691967041556) (lf 3473723) (lf 3473723))) (node (node (lf 2885984291) (lf 8412580083304722071596) (lf 2885984291) (lf 2885984291)) (node (lf 179227241136200) (lf 8265123246295321624660) (lf 179227241136200) (lf 179227241136200)) (node (lf 109412288176133265261609034) (lf 1130507971483648042) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3539307) (lf 8191210142822503530532) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1122439) (lf 125351036928011) (lf 1122439) (lf 1122439)) (node (lf 11068532859376786292772) (lf 126450683002932) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 102762974726246480931749908) (lf 134702523547656) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1693419988130267224) (lf 7231790284410349322248) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 14161207443) (lf 900805692213329948) (lf 14161207443) (lf 14161207443)) (node (lf 30239992635415) (lf 128655075131446) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510321693) (lf 1103509461987557396) (lf 6510321693) (lf 6510321693)) (node (lf 3195163) (lf 8560262102494514708488) (lf 3195163) (lf 3195163))) (node (node (lf 981871590588432522) (lf 9150566931048665137180) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 106115691421873) (lf 119859653066816) (lf 106115691421873) (lf 106115691421873)) (node (lf 1099004218327990436) (lf 138003205521440) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3162439) (lf 7969849206241004863510) (lf 3162439) (lf 3162439))) (node (node (lf 3557072931) (lf 1026915279752052780) (lf 3557072931) (lf 3557072931)) (node (lf 48933166948361) (lf 136353669906516) (lf 48933166948361) (lf 48933166948361)) (node (lf 1648378493627318318) (lf 1103503966308384816) (lf 1648378493627318318) (lf 1648378493627318318)) (node (lf 3424633) (lf 8191210143922015158310) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 286731) (lf 85765396856843) (lf 8191327243009885143088) (lf 286731)) (node (lf 10847144912193109418018) (lf 100059450884148) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 14698537163) (lf 9150593986731289870426) (lf 14698537163) (lf 14698537163)) (node (lf 1007715) (lf 1103503967247908926) (lf 1007715) (lf 1007715))) (node (node (lf 1206988890263601156) (lf 119855827861590) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 3288719399) (lf 981884780365168694) (lf 3288719399) (lf 3288719399)) (node (lf 48934106603593) (lf 1130488178260787212) (lf 48934106603593) (lf 48934106603593)) (node (lf 16779215036) (lf 8191047997842755108872) (lf 16779215036) (lf 16779215036))) (node (node (lf 47832447049751) (lf 9150404801462079504412) (lf 47832447049751) (lf 47832447049751)) (node (lf 135801968320663) (lf 119852807929914) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332690018337) (lf 1130511268676403222) (lf 53332690018337) (lf 53332690018337)) (node (lf 3457321) (lf 7969687071156861091852) (lf 3457321) (lf 3457321))) (node (node (lf 103364630315148) (lf 981879282806980652) (lf 103364630315148) (lf 103364630315148)) (node (lf 1613893) (lf 1008916274136924232) (lf 1613893) (lf 1613893)) (node (lf 1108016365720846502) (lf 1103500666968145956) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3539285) (lf 101166075904032) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1335435) (lf 981879286095626284) (lf 8191327254005001420868) (lf 1335435)) (node (lf 7046733833) (lf 126450682773556) (lf 7046733833) (lf 7046733833)) (node (lf 22549364808) (lf 9150621013826612281444) (lf 22549364808) (lf 22549364808)) (node (lf 2056403) (lf 1103509466550960216) (lf 2056403) (lf 2056403))) (node (node (lf 1433745) (lf 15033171979) (lf 1433745) (lf 1433745)) (node (lf 12819226791) (lf 8486403093894271664182) (lf 12819226791) (lf 12819226791)) (node (lf 16711885013) (lf 1130525561656688652) (lf 16711885013) (lf 16711885013)) (node (lf 3547567) (lf 828753600028393480) (lf 3547567) (lf 3547567))) (node (node (lf 12416360585) (lf 8412580074508629049372) (lf 12416360585) (lf 12416360585)) (node (lf 12953559213) (lf 1117018059967332410) (lf 12953559213) (lf 12953559213)) (node (lf 7181459491) (lf 1130496975293464602) (lf 7181459491) (lf 7181459491)) (node (lf 3391797) (lf 8560262104693537964044) (lf 3391797) (lf 3391797))) (node (node (lf 14966579351) (lf 900814488306401324) (lf 14966579351) (lf 14966579351)) (node (lf 125908377215173) (lf 9150620998433449492552) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638257865) (lf 1130511269750145062) (lf 15638257865) (lf 15638257865)) (node (lf 3391845) (lf 8560036937906308562980) (lf 3391845) (lf 3391845)))) (node (node (node (lf 4630814725) (lf 1105972) (lf 4630814725) (lf 4630814725)) (node (lf 8633859947400709554314) (lf 1117002666804314164) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14295916691) (lf 1103466580228128776) (lf 14295916691) (lf 14295916691)) (node (lf 8121147447) (lf 828739306377019400) (lf 8121147447) (lf 8121147447))) (node (node (lf 1204243) (lf 7822194192156302082076) (lf 1204243) (lf 1204243)) (node (lf 3959857203) (lf 12214517814) (lf 3959857203) (lf 3959857203)) (node (lf 122610245066907) (lf 1103478675661520916) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260687) (lf 972878683709308936) (lf 3260687) (lf 3260687))) (node (node (lf 85231410240267290920763402) (lf 8634031075386093895708) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 864796144030826654) (lf 8486457142587358347328) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 59930162274341) (lf 134701314785312) (lf 59930162274341) (lf 59930162274341)) (node (lf 3277119) (lf 693636808134836246) (lf 3277119) (lf 3277119))) (node (node (lf 87650737709102135901454371) (lf 7822320301741961707564) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 5973286981) (lf 8486511196778003169364) (lf 5973286981) (lf 5973286981)) (node (lf 131407411962027) (lf 1130522265135022122) (lf 131407411962027) (lf 131407411962027)) (node (lf 3309935) (lf 8781623046772594769956) (lf 3309935) (lf 3309935)))) (node (node (node (lf 145140366778372) (lf 1035933476740448320) (lf 145140366778372) (lf 145140366778372)) (node (lf 97318390292645) (lf 1035947767908483124) (lf 97318390292645) (lf 97318390292645)) (node (lf 117112149942421) (lf 1103489669972656136) (lf 117112149942421) (lf 117112149942421)) (node (lf 1121531563521933528) (lf 8781316786604770230280) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1220629) (lf 1008892084880834588) (lf 1220629) (lf 1220629)) (node (lf 11437512784544503578662) (lf 981890277923356730) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53332690034775) (lf 1103466581167652886) (lf 53332690034775) (lf 53332690034775)) (node (lf 3375389) (lf 666609712812425228) (lf 3375389) (lf 3375389))) (node (node (lf 51129505521691) (lf 9150593952646429409308) (lf 51129505521691) (lf 51129505521691)) (node (lf 106115624304824) (lf 9150593972437638709312) (lf 106115624304824) (lf 106115624304824)) (node (lf 7449944167) (lf 138004279394336) (lf 7449944167) (lf 7449944167)) (node (lf 3293511) (lf 738675003700281370) (lf 3293511) (lf 3293511))) (node (node (lf 3557072901) (lf 8265123224305089069100) (lf 3557072901) (lf 3557072901)) (node (lf 128107668906181) (lf 1117012562409111638) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040943823) (lf 138001461477438) (lf 16040943823) (lf 16040943823)) (node (lf 3539321) (lf 8560289140584953397286) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 548899) (lf 1008892087498440732) (lf 1044939579503476798) (lf 548899)) (node (lf 1035923583015338118) (lf 981884780365135924) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15772377291) (lf 8634112174264247173210) (lf 15772377291) (lf 15772377291)) (node (lf 679987) (lf 1130534361105285182) (lf 679987) (lf 679987))) (node (node (lf 10537279629) (lf 126450683002891) (lf 10537279629) (lf 10537279629)) (node (lf 4228243499) (lf 1053942375476838454) (lf 4228243499) (lf 4228243499)) (node (lf 66526426882121) (lf 1130493675819008012) (lf 66526426882121) (lf 66526426882121)) (node (lf 3219847) (lf 101164196823048) (lf 3219847) (lf 3219847))) (node (node (lf 1252047979033116695) (lf 954848888547131420) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 9076626847213796245654) (lf 704570) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12986944728738600517664) (lf 1103503964563554326) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3244331) (lf 101164465258508) (lf 3244331) (lf 3244331))) (node (node (lf 4228128799) (lf 1116987273641361452) (lf 4228128799) (lf 4228128799)) (node (lf 11953868501719538221060) (lf 13422477384) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 7047274597) (lf 1130531060825522212) (lf 7047274597) (lf 7047274597)) (node (lf 3391835) (lf 101166210138144) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1597603) (lf 11543085067) (lf 1597603) (lf 1597603)) (node (lf 1333122667527831560) (lf 105558888153140) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 22549364808) (lf 128658296356966) (lf 22549364808) (lf 22549364808)) (node (lf 1728691) (lf 1103509466953613406) (lf 1728691) (lf 1728691))) (node (node (lf 1695883) (lf 15436144742) (lf 1695883) (lf 1695883)) (node (lf 4362477615) (lf 954863182332723254) (lf 4362477615) (lf 4362477615)) (node (lf 16711885001) (lf 1130534357749841932) (lf 16711885001) (lf 16711885001)) (node (lf 3227913) (lf 7969741112153366380552) (lf 3227913) (lf 3227913))) (node (node (lf 101165137297544) (lf 7822320292945868685340) (lf 101165137297544) (lf 101165137297544)) (node (lf 1564735) (lf 15704342586) (lf 1564735) (lf 1564735)) (node (lf 15369789603) (lf 1103486372645683226) (lf 15369789603) (lf 15369789603)) (node (lf 3522869) (lf 828747003763834900) (lf 3522869) (lf 3522869))) (node (node (lf 53330676293661) (lf 1026915279751823404) (lf 53330676293661) (lf 53330676293661)) (node (lf 14295801989) (lf 136352864600136) (lf 14295801989) (lf 14295801989)) (node (lf 136904835899593) (lf 1103503965637296166) (lf 136904835899593) (lf 136904835899593)) (node (lf 3539301) (lf 7969786163542802956324) (lf 3539301) (lf 3539301)))) (node (node (node (lf 13221568645) (lf 12214919222) (lf 13221568645) (lf 13221568645)) (node (lf 1417261) (lf 1008922871206674484) (lf 1417261) (lf 1417261)) (node (lf 1744981) (lf 1103472077786349576) (lf 1744981) (lf 1744981)) (node (lf 16712130791) (lf 8559919828922833928200) (lf 16712130791) (lf 16712130791))) (node (node (lf 1812127763) (lf 8412490002516081475612) (lf 1812127763) (lf 1812127763)) (node (lf 12282388643) (lf 8412724203990356328502) (lf 12282388643) (lf 12282388643)) (node (lf 1126021967331868826) (lf 1103486372243030036) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3227925) (lf 7231979435594699227144) (lf 3227925) (lf 3227925))) (node (node (lf 87421711769747) (lf 1008892084881113116) (lf 87421711769747) (lf 87421711769747)) (node (lf 864796144030826654) (lf 981890277923536960) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 107598678076771388835266596) (lf 138000520839200) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3408193) (lf 828752501456273430) (lf 3408193) (lf 3408193))) (node (node (lf 15235063971) (lf 109962706092076) (lf 15235063971) (lf 15235063971)) (node (lf 860233) (lf 8486529211176512684116) (lf 860233) (lf 860233)) (node (lf 1126030764498763946) (lf 1103512761998884906) (lf 1126030764498763946) (lf 1126030764498763946)) (node (lf 3391859) (lf 7969786164642314584102) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1138699) (lf 109960223178824) (lf 1138699) (lf 1138699)) (node (lf 103915460059277) (lf 1117015860944044084) (lf 103915460059277) (lf 103915460059277)) (node (lf 1098995421161226388) (lf 1103500665089097736) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1121530463204868280) (lf 6124994647185017716744) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 46732801187861) (lf 1116978477548339228) (lf 46732801187861) (lf 46732801187861)) (node (lf 101717107957927) (lf 1053947873035026490) (lf 101717107957927) (lf 101717107957927)) (node (lf 1576312652513886238) (lf 1103472078725873686) (lf 1576312652513886238) (lf 1576312652513886238)) (node (lf 3178785) (lf 6493920523659648335884) (lf 3178785) (lf 3178785))) (node (node (lf 51129505521685) (lf 9150611967044938924060) (lf 51129505521685) (lf 51129505521685)) (node (lf 1597507) (lf 8634112159970596012096) (lf 1597507) (lf 1597507)) (node (lf 131407277777123) (lf 1103475378200330276) (lf 131407277777123) (lf 131407277777123)) (node (lf 3244363) (lf 972862187813208090) (lf 3244363) (lf 3244363))) (node (node (lf 88255274414894044026257412) (lf 8412724198492798189612) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 127557845983428) (lf 1117015860944044118) (lf 127557845983428) (lf 127557845983428)) (node (lf 131407411994831) (lf 134704671424600) (lf 131407411994831) (lf 131407411994831)) (node (lf 3391869) (lf 972878685991010346) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1204357) (lf 1053928081825431563) (lf 999917876880851032) (lf 1204357)) (node (lf 3288653861) (lf 1116992771199516724) (lf 3288653861) (lf 3288653861)) (node (lf 13557596300) (lf 8486529217773582450784) (lf 13557596300) (lf 13557596300)) (node (lf 2007267) (lf 1103512763743715396) (lf 2007267) (lf 2007267))) (node (node (lf 11610988677) (lf 1008926172627337306) (lf 11610988677) (lf 11610988677)) (node (lf 7449600047) (lf 7822284278442500816950) (lf 7449600047) (lf 7449600047)) (node (lf 66526963769417) (lf 1130496974353940492) (lf 66526963769417) (lf 66526963769417)) (node (lf 3285391) (lf 999873890375434248) (lf 3285391) (lf 3285391))) (node (node (lf 12282224791) (lf 1053928081825677340) (lf 12282224791) (lf 12282224791)) (node (lf 136902151184567) (lf 1053962166686400570) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101313240) (lf 1130534358420930582) (lf 15101313240) (lf 15101313240)) (node (lf 3375405) (lf 828753600296828940) (lf 3375405) (lf 3375405))) (node (node (lf 6375596059) (lf 7822239236948668891180) (lf 6375596059) (lf 6375596059)) (node (lf 117111478853827) (lf 8486511190180933402696) (lf 117111478853827) (lf 117111478853827)) (node (lf 66527500738633) (lf 1130496976098770982) (lf 66527500738633) (lf 66527500738633)) (node (lf 3178845) (lf 122058139484192) (lf 3178845) (lf 3178845)))) (node (node (node (lf 1409359877) (lf 109955995041803) (lf 1409359877) (lf 1409359877)) (node (lf 58827831894059) (lf 1035933474257109044) (lf 58827831894059) (lf 58827831894059)) (node (lf 5704933443) (lf 138001460928574) (lf 5704933443) (lf 5704933443)) (node (lf 958549) (lf 5460866824533992112136) (lf 958549) (lf 958549))) (node (node (lf 1433759) (lf 15704342539) (lf 1433759) (lf 1433759)) (node (lf 12953460911) (lf 8486457137089800208438) (lf 12953460911) (lf 12953460911)) (node (lf 51133398278219) (lf 134700106776596) (lf 51133398278219) (lf 51133398278219)) (node (lf 3195149) (lf 7231889363602151653384) (lf 3195149) (lf 3195149))) (node (node (lf 118759605059720) (lf 8633977032190565351452) (lf 118759605059720) (lf 118759605059720)) (node (lf 35738356211759) (lf 8265042170506912530496) (lf 35738356211759) (lf 35738356211759)) (node (lf 15772442819) (lf 1130514567479771162) (lf 15772442819) (lf 15772442819)) (node (lf 3522871) (lf 101165002129428) (lf 3522871) (lf 3522871))) (node (node (lf 1297089473536073758) (lf 11543199788) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 6912811075) (lf 1035944469373567060) (lf 6912811075) (lf 6912811075)) (node (lf 61030211084331) (lf 1130534359494672422) (lf 61030211084331) (lf 61030211084331)) (node (lf 3539303) (lf 999900283352629284) (lf 3539303) (lf 3539303)))) (node (node (node (lf 11074183301) (lf 116553870163979) (lf 11074183301) (lf 11074183301)) (node (lf 59926403964965) (lf 14227767348) (lf 59926403964965) (lf 59926403964965)) (node (lf 51132995510293) (lf 1103475376321282056) (lf 51132995510293) (lf 51132995510293)) (node (lf 2039929) (lf 666607513789169672) (lf 2039929) (lf 2039929))) (node (node (lf 12013707411) (lf 94568469331996) (lf 12013707411) (lf 12013707411)) (node (lf 11363716796102272647188) (lf 8486529194683838267446) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 6510321755) (lf 1130514567077117972) (lf 6510321755) (lf 6510321755)) (node (lf 3227927) (lf 7969876220142187741192) (lf 3227927) (lf 3227927))) (node (node (lf 711654513434574986) (lf 10469687324) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 175926223028272) (lf 12885606464) (lf 175926223028272) (lf 175926223028272)) (node (lf 128108474179749) (lf 138001460477984) (lf 128108474179749) (lf 128108474179749)) (node (lf 3178821) (lf 7969786155846221561878) (lf 3178821) (lf 3178821))) (node (node (lf 12013887651) (lf 8634031084182186917932) (lf 12013887651) (lf 12013887651)) (node (lf 5973286981) (lf 9150621005030519259220) (lf 5973286981) (lf 5973286981)) (node (lf 7315742765) (lf 1130507971886301232) (lf 7315742765) (lf 7315742765)) (node (lf 3539315) (lf 972878685722574886) (lf 3539315) (lf 3539315)))) (node (node (node (lf 614411) (lf 116557292945492) (lf 614411) (lf 614411)) (node (lf 103915460010125) (lf 15301640244) (lf 103915460010125) (lf 103915460010125)) (node (lf 5973401623) (lf 1103509461182251016) (lf 5973401623) (lf 5973401623)) (node (lf 1007675) (lf 7231799291609604079624) (lf 1007675) (lf 1007675))) (node (node (lf 14295408787) (lf 7379517370382741323804) (lf 14295408787) (lf 14295408787)) (node (lf 135802505339063) (lf 1117002666804314170) (lf 135802505339063) (lf 135802505339063)) (node (lf 123160269373646) (lf 1103475377260806166) (lf 123160269373646) (lf 123160269373646)) (node (lf 3293473) (lf 7453151215494289850380) (lf 3293473) (lf 3293473))) (node (node (lf 10478164980977407000588) (lf 128653330300956) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 614467) (lf 954873077937373256) (lf 614467) (lf 614467)) (node (lf 135805324288167) (lf 134702523777060) (lf 135805324288167) (lf 135805324288167)) (node (lf 3244369) (lf 828759098794573850) (lf 3244369) (lf 3244369))) (node (node (lf 125355869642914) (lf 123156845821996) (lf 125355869642914) (lf 125355869642914)) (node (lf 127557845983368) (lf 1117018059967332438) (lf 127557845983368) (lf 127557845983368)) (node (lf 15973810352) (lf 134705745166440) (lf 15973810352) (lf 15973810352)) (node (lf 3506557) (lf 7969876238833885413418) (lf 3506557) (lf 3506557)))))) (node (node (node (node (node (lf 286725) (lf 774704906874748956) (lf 1044936280431722544) (lf 286725)) (node (lf 1368103) (lf 126455380754476) (lf 1368103) (lf 1368103)) (node (lf 1486246156182241290) (lf 15704342614) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 974947) (lf 1130514569895690302) (lf 974947) (lf 974947))) (node (node (lf 1155085) (lf 1117009265149542484) (lf 1155085) (lf 1155085)) (node (lf 846773498580074636) (lf 900819985864540214) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 103367511432038939215151126) (lf 1130484879725854732) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1711434936395595868) (lf 828747002958528520) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 117108525670533) (lf 8412535038512355262492) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015642742935) (lf 1053958868151468090) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610177917086) (lf 1103486372377247766) (lf 122610177917086) (lf 122610177917086)) (node (lf 3260711) (lf 6051225687487578062860) (lf 3260711) (lf 3260711))) (node (node (lf 103364630364308) (lf 900814488306352172) (lf 103364630364308) (lf 103364630364308)) (node (lf 14161633475) (lf 9150539933640156676168) (lf 14161633475) (lf 14161633475)) (node (lf 1071984270166999206) (lf 1103489671851704356) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3424597) (lf 8191327230915257237530) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1335431) (lf 10469212171) (lf 8191237178713918963774) (lf 1335431)) (node (lf 7046750217) (lf 119852807700532) (lf 7046750217) (lf 7046750217)) (node (lf 16040714443) (lf 9150639026026098540640) (lf 16040714443) (lf 16040714443)) (node (lf 2023635) (lf 1130534361910591562) (lf 2023635) (lf 2023635))) (node (node (lf 1187979) (lf 14630469643) (lf 1187979) (lf 1187979)) (node (lf 11745452199) (lf 7822320307239519846454) (lf 11745452199) (lf 11745452199)) (node (lf 15101272277) (lf 1103489670241091596) (lf 15101272277) (lf 15101272277)) (node (lf 3416479) (lf 8191093033839028895752) (lf 3416479) (lf 3416479))) (node (node (lf 12416376969) (lf 864776896133988380) (lf 12416376969) (lf 12416376969)) (node (lf 11585104751532957909034) (lf 15033172026) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 7181492323) (lf 1103473178505953306) (lf 7181492323) (lf 7181492323)) (node (lf 3309873) (lf 7969876222341210996748) (lf 3309873) (lf 3309873))) (node (node (lf 12819095707) (lf 8633895976193365557292) (lf 12819095707) (lf 12819095707)) (node (lf 14295834821) (lf 9150611991234194735176) (lf 14295834821) (lf 14295834821)) (node (lf 136904835916005) (lf 101166210834470) (lf 136904835916005) (lf 136904835916005)) (node (lf 3490145) (lf 828753601907441700) (lf 3490145) (lf 3490145)))) (node (node (node (lf 4630618117) (lf 126452897726516) (lf 4630618117) (lf 4630618117)) (node (lf 96218878664867) (lf 981894675969933364) (lf 96218878664867) (lf 96218878664867)) (node (lf 102157552558725185994768402) (lf 1130484879457419272) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2023543) (lf 6124949611188743929864) (lf 2023543) (lf 2023543))) (node (node (lf 11879456909) (lf 774704901707366428) (lf 11879456909) (lf 11879456909)) (node (lf 864788446912544912) (lf 1008906378532274230) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 104576584825608357357961242) (lf 1130494775867523092) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3162383) (lf 855785093397463048) (lf 3162383) (lf 3162383))) (node (node (lf 50031738724379) (lf 8265096193911231774748) (lf 50031738724379) (lf 50031738724379)) (node (lf 11732412989545260630046) (lf 8043735284817523802176) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 55531981545509) (lf 1130534358689366042) (lf 55531981545509) (lf 55531981545509)) (node (lf 3506491) (lf 1044936278552674324) (lf 3506491) (lf 3506491))) (node (node (lf 2886000675) (lf 8486367059599694495788) (lf 2886000675) (lf 2886000675)) (node (lf 179227241136194) (lf 9150566961834990714964) (lf 179227241136194) (lf 179227241136194)) (node (lf 109412288176133265261609002) (lf 1130511270018580522) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3162479) (lf 7969903257133114802212) (lf 3162479) (lf 3162479)))) (node (node (node (lf 1237127) (lf 136347495383051) (lf 1237127) (lf 1237127)) (node (lf 11068532859376786292748) (lf 136347495612468) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 102762974726248130400518164) (lf 138001058430984) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 136905775456441) (lf 7453151213295266594824) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12013756563) (lf 954848888547082268) (lf 12013756563) (lf 12013756563)) (node (lf 34638307581975) (lf 136351656640566) (lf 34638307581975) (lf 34638307581975)) (node (lf 6241820701) (lf 1130531059751780372) (lf 6241820701) (lf 6241820701)) (node (lf 3244315) (lf 8560289124092278980616) (lf 3244315) (lf 3244315))) (node (node (lf 1286173) (lf 119857237147676) (lf 1286173) (lf 1286173)) (node (lf 106115691389105) (lf 8412724209487914467392) (lf 106115691389105) (lf 106115691389105)) (node (lf 1099005867796758692) (lf 134705073340448) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3211591) (lf 8191210135125922136086) (lf 3211591) (lf 3211591))) (node (node (lf 55528894275619) (lf 1035922479141011500) (lf 55528894275619) (lf 55528894275619)) (node (lf 7047159881) (lf 1008926169741606998) (lf 7047159881) (lf 7047159881)) (node (lf 201218077835310) (lf 1130525564072607792) (lf 201218077835310) (lf 201218077835310)) (node (lf 3449251) (lf 8560145025396877279270) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 548875) (lf 85770967138332) (lf 8560262124484747264048) (lf 548875)) (node (lf 127005875298467) (lf 864791188308672564) (lf 127005875298467) (lf 127005875298467)) (node (lf 15772278987) (lf 123159932829786) (lf 15772278987) (lf 15772278987)) (node (lf 1007667) (lf 1130525565012131902) (lf 1007667) (lf 1007667))) (node (node (lf 1206988891270258692) (lf 123154362794070) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 4228259887) (lf 1008906378532044854) (lf 4228259887) (lf 4228259887)) (node (lf 66526426882133) (lf 134699569905676) (lf 66526426882133) (lf 66526426882133)) (node (lf 3162371) (lf 738665108095631368) (lf 3162371) (lf 3162371))) (node (node (lf 1252030385236402194) (lf 100066027552796) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 7010591510958326464662) (lf 123151745466426) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510338081) (lf 1130514567211335702) (lf 6510338081) (lf 6510338081)) (node (lf 3522857) (lf 8191048000041778364428) (lf 3522857) (lf 3522857))) (node (node (lf 1302559) (lf 1008900880973856812) (lf 1302559) (lf 1302559)) (node (lf 55531042021443) (lf 1026930672914841672) (lf 55531042021443) (lf 55531042021443)) (node (lf 1908841) (lf 1103503965503078436) (lf 1908841) (lf 1908841)) (node (lf 3359063) (lf 972867685371379744) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1597579) (lf 1008900883591462956) (lf 8560289168072744091736) (lf 1597579)) (node (lf 7046832137) (lf 475188) (lf 7046832137) (lf 7046832137)) (node (lf 2752584) (lf 126459138850916) (lf 2752584) (lf 2752584)) (node (lf 2056371) (lf 1044953869060997208) (lf 2056371) (lf 2056371))) (node (node (lf 1695889) (lf 1117018059967332363) (lf 1695889) (lf 1695889)) (node (lf 16040452263) (lf 8633977046484216512566) (lf 16040452263) (lf 16040452263)) (node (lf 136904298930377) (lf 1103509461450686476) (lf 136904298930377) (lf 136904298930377)) (node (lf 3383707) (lf 7010510420318724866056) (lf 3383707) (lf 3383707))) (node (node (lf 14563844233) (lf 8486367050803601473564) (lf 14563844233) (lf 14563844233)) (node (lf 12953559197) (lf 15301640250) (lf 12953559197) (lf 12953559197)) (node (lf 15504023779) (lf 1130500273828397082) (lf 15504023779) (lf 15504023779)) (node (lf 3424565) (lf 8781650055176219508748) (lf 3424565) (lf 3424565))) (node (node (lf 14966841503) (lf 954857684640153644) (lf 14966841503) (lf 14966841503)) (node (lf 117111478853765) (lf 126457259802696) (lf 117111478853765) (lf 117111478853765)) (node (lf 136904835915977) (lf 1130514568285077542) (lf 136904835915977) (lf 136904835915977)) (node (lf 3424613) (lf 828755800930730020) (lf 3424613) (lf 3424613)))) (node (node (node (lf 9463472261) (lf 425995) (lf 9463472261) (lf 9463472261)) (node (lf 1053937981860438154) (lf 13422362676) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 14698569923) (lf 1130488177992351752) (lf 14698569923) (lf 14698569923)) (node (lf 7986798679) (lf 7231754255613330292744) (lf 7986798679) (lf 7986798679))) (node (node (lf 1543675923) (lf 774704903586414620) (lf 1543675923) (lf 1543675923)) (node (lf 3557187603) (lf 8265123229802647207990) (lf 3557187603) (lf 3557187603)) (node (lf 122610245001371) (lf 1130500273425743892) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293455) (lf 999900281473581064) (lf 3293455) (lf 3293455))) (node (node (lf 85232590831888008332066826) (lf 9150539909450900865052) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105565935550638) (lf 8634031095177303195712) (lf 105565935550638) (lf 105565935550638)) (node (lf 107598678076773038304280644) (lf 137999849668640) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3309887) (lf 7010456384819777716246) (lf 3309887) (lf 3309887))) (node (node (lf 11208532131) (lf 8265042159511796252716) (lf 11208532131) (lf 11208532131)) (node (lf 7047028805) (lf 8634085149367948017748) (lf 7047028805) (lf 7047028805)) (node (lf 131407411765419) (lf 1130525563669954602) (lf 131407411765419) (lf 131407411765419)) (node (lf 3342703) (lf 8560289139485441769508) (lf 3342703) (lf 3342703)))) (node (node (node (lf 13490004101) (lf 1116998269764829248) (lf 13490004101) (lf 13490004101)) (node (lf 103915728511147) (lf 14630469684) (lf 103915728511147) (lf 103915728511147)) (node (lf 119311307415701) (lf 1130511267736879112) (lf 119311307415701) (lf 119311307415701)) (node (lf 1121531563521933496) (lf 5682272789415183171592) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 29139004465171) (lf 1026906483658752028) (lf 29139004465171) (lf 29139004465171)) (node (lf 11437512784544503578646) (lf 1008911876090232890) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332690034719) (lf 1130488178931875862) (lf 53332690034719) (lf 53332690034719)) (node (lf 3391773) (lf 6051198665889813790732) (lf 3391773) (lf 3391773))) (node (node (lf 15944730714125) (lf 123155772080156) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115624304816) (lf 123158187999296) (lf 106115624304816) (lf 106115624304816)) (node (lf 7047274535) (lf 138004682096672) (lf 7047274535) (lf 7047274535)) (node (lf 3342663) (lf 747682203089240090) (lf 3342663) (lf 3342663))) (node (node (lf 6778429477) (lf 8486484153190006341676) (lf 6778429477) (lf 6778429477)) (node (lf 119310502109321) (lf 14630469718) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040943791) (lf 134703329247300) (lf 16040943791) (lf 16040943791)) (node (lf 3187075) (lf 828759099868315690) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 9518817198302440800260) (lf 1026906486007955484) (lf 972885284000301124) (lf 9518817198302440800260)) (node (lf 1035927981061849222) (lf 1008906378532012084) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8634058124478159274122) (lf 126458467762266) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 111830139851395718072385586) (lf 1103500669115629636) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 11611021453) (lf 1106006) (lf 11611021453) (lf 11611021453)) (node (lf 7449468971) (lf 1116992771199549494) (lf 7449468971) (lf 7449468971)) (node (lf 53332287332425) (lf 1103473177566429196) (lf 53332287332425) (lf 53332287332425)) (node (lf 3227907) (lf 882780298318970888) (lf 3227907) (lf 3227907))) (node (node (lf 10256777044239291965458) (lf 981870486714007580) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 9076653869361651826838) (lf 1008926169741606970) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101313240) (lf 1130525562327777302) (lf 15101313240) (lf 15101313240)) (node (lf 3260715) (lf 972854491231813644) (lf 3260715) (lf 3260715))) (node (node (lf 6375612447) (lf 11543150636) (lf 6375612447) (lf 6375612447)) (node (lf 11953940559313576148996) (lf 8265123239698251857992) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 66527500755017) (lf 1103512761596231716) (lf 66527500755017) (lf 66527500755017)) (node (lf 3440987) (lf 1044926379994693664) (lf 3440987) (lf 3440987)))) (node (node (node (lf 7158066364012550996100) (lf 100059182432267) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400875) (lf 981890277923356724) (lf 1400875) (lf 1400875)) (node (lf 1728595) (lf 136354877866086) (lf 1728595) (lf 1728595)) (node (lf 9224480056518695862450) (lf 1130531064717836382) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1302663) (lf 15435874315) (lf 1302663) (lf 1302663)) (node (lf 4362477613) (lf 8043735279319965663286) (lf 4362477613) (lf 4362477613)) (node (lf 1117015867454554312) (lf 1103464382010146836) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3260681) (lf 8191102041038283653128) (lf 3260681) (lf 3260681))) (node (node (lf 118757323341960) (lf 900805693153017884) (lf 118757323341960) (lf 118757323341960)) (node (lf 35738356244535) (lf 16643981370) (lf 35738356244535) (lf 35738356244535)) (node (lf 15772475619) (lf 1130507970409906202) (lf 15772475619) (lf 15772475619)) (node (lf 3359031) (lf 7969687075554907602964) (lf 3359031) (lf 3359031))) (node (node (lf 1297071879269629980) (lf 1035922479140782124) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 15369543813) (lf 981901273039814740) (lf 15369543813) (lf 15369543813)) (node (lf 16712016073) (lf 1130525563401519142) (lf 16712016073) (lf 16712016073)) (node (lf 3359079) (lf 855785095276511268) (lf 3359079) (lf 3359079)))) (node (node (node (lf 10000375941) (lf 12214255627) (lf 10000375941) (lf 10000375941)) (node (lf 26941055131685) (lf 1026937269984591924) (lf 26941055131685) (lf 26941055131685)) (node (lf 51132995625029) (lf 1130493675550572552) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712130743) (lf 8781280757807751200776) (lf 16712130743) (lf 16712130743))) (node (node (lf 3422740499) (lf 8486276978811053899804) (lf 3422740499) (lf 3422740499)) (node (lf 12282388627) (lf 8486511180285328752694) (lf 12282388627) (lf 12282388627)) (node (lf 1126021967331803290) (lf 1130507970007253012) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3277077) (lf 7969849198544423469064) (lf 3277077) (lf 3277077))) (node (node (lf 120407194837147) (lf 1026906483659030556) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015575691422) (lf 1008911876090413120) (lf 105015575691422) (lf 105015575691422)) (node (lf 107598678076773038304034852) (lf 16443179040) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3440961) (lf 7969732112650693017622) (lf 3440961) (lf 3440961))) (node (node (lf 11476983971) (lf 8043735273822407524396) (lf 11476983971) (lf 11476983971)) (node (lf 598025) (lf 8634103163766457532500) (lf 598025) (lf 598025)) (node (lf 1126030764498567338) (lf 1130534359763107882) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3424627) (lf 855785095410728998) (lf 3424627) (lf 3424627)))) (node (node (node (lf 106507) (lf 1008916276754251848) (lf 106507) (lf 106507)) (node (lf 103915728511141) (lf 15033172020) (lf 103915728511141) (lf 103915728511141)) (node (lf 1098997070629994644) (lf 1130522262853320712) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 2056315) (lf 6272568599774962565128) (lf 2056315) (lf 2056315))) (node (node (lf 46732801122309) (lf 10469408796) (lf 46732801122309) (lf 46732801122309)) (node (lf 101717107957911) (lf 12885426234) (lf 101717107957911) (lf 101717107957911)) (node (lf 1576312102422495262) (lf 1130493676490096662) (lf 1576312102422495262) (lf 1576312102422495262)) (node (lf 3211553) (lf 828743704692031500) (lf 3211553) (lf 3211553))) (node (node (lf 51129237020685) (lf 125354795368476) (lf 51129237020685) (lf 51129237020685)) (node (lf 565315) (lf 126456722931776) (lf 565315) (lf 565315)) (node (lf 128108608643239) (lf 1130496975964553252) (lf 128108608643239) (lf 128108608643239)) (node (lf 3342667) (lf 7969732114849716273178) (lf 3342667) (lf 3342667))) (node (node (lf 125905692565667) (lf 8486511174787770613804) (lf 125905692565667) (lf 125905692565667)) (node (lf 118760746287240) (lf 15033172054) (lf 118760746287240) (lf 118760746287240)) (node (lf 1076488969238724782) (lf 138003206307928) (lf 1076488969238724782) (lf 1076488969238724782)) (node (lf 3416479) (lf 999900283755282474) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1335429) (lf 1116978478555529244) (lf 1044953873154637912) (lf 1335429)) (node (lf 2617548809) (lf 12214255668) (lf 2617548809) (lf 2617548809)) (node (lf 1654924) (lf 8634103170363527299168) (lf 1654924) (lf 1654924)) (node (lf 2007251) (lf 1130534361507938372) (lf 2007251) (lf 2007251))) (node (node (lf 11611119757) (lf 1035947770123173978) (lf 11611119757) (lf 11611119757)) (node (lf 11879702699) (lf 864791189785149494) (lf 11879702699) (lf 11879702699)) (node (lf 12691792317210438565960) (lf 1130500272888872972) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3293443) (lf 1044909887320227848) (lf 3293443) (lf 3293443))) (node (node (lf 819742003734659206) (lf 1116978477548388380) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 16711622839) (lf 14630469690) (lf 16711622839) (lf 16711622839)) (node (lf 1843416) (lf 134700509429786) (lf 1843416) (lf 1843416)) (node (lf 3391789) (lf 8191102043237306908684) (lf 3391789) (lf 3391789))) (node (node (lf 4228112407) (lf 819749695953223724) (lf 4228112407) (lf 4228112407)) (node (lf 125907571876035) (lf 8634085142770878251080) (lf 125907571876035) (lf 125907571876035)) (node (lf 8121032805) (lf 1103478676869480486) (lf 8121032805) (lf 8121032805)) (node (lf 3277151) (lf 972881979022753824) (lf 3277151) (lf 3277151)))) (node (node (node (lf 2483101701) (lf 116553870114827) (lf 2483101701) (lf 2483101701)) (node (lf 90067113590792198824411146) (lf 1053947873035026484) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5704933395) (lf 138002266234954) (lf 5704933395) (lf 5704933395)) (node (lf 958517) (lf 5534653800828964536328) (lf 958517) (lf 958517))) (node (node (lf 1695903) (lf 16644104312) (lf 1695903) (lf 1695903)) (node (lf 106114751766673) (lf 8634031089679745056822) (lf 106114751766673) (lf 106114751766673)) (node (lf 51133398278171) (lf 137998641659924) (lf 51133398278171) (lf 51133398278171)) (node (lf 3244301) (lf 828759097586614280) (lf 3244301) (lf 3244301))) (node (node (lf 118759605043336) (lf 9150485866255372320796) (lf 118759605043336) (lf 118759605043336)) (node (lf 35738356211743) (lf 8412616123096857378880) (lf 35738356211743) (lf 35738356211743)) (node (lf 15772442787) (lf 1103500666297057306) (lf 15772442787) (lf 15772442787)) (node (lf 3359035) (lf 972858889278324756) (lf 3359035) (lf 3359035))) (node (node (lf 1297089473536073756) (lf 7822284272944942678060) (lf 1297089473536073756) (lf 1297089473536073756)) (node (lf 6912925769) (lf 1053958868151484500) (lf 6912925769) (lf 6912925769)) (node (lf 59930565173323) (lf 1130500274902138922) (lf 59930565173323) (lf 59930565173323)) (node (lf 3359083) (lf 1044936279626416164) (lf 3359083) (lf 3359083)))) (node (node (node (lf 13221666949) (lf 5771837451) (lf 13221666949) (lf 13221666949)) (node (lf 26941055082509) (lf 119852807929908) (lf 26941055082509) (lf 26941055082509)) (node (lf 102762974726248130400632900) (lf 1130496974085505032) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13872496543863466164312) (lf 6124985639985762959368) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14161191059) (lf 819740897712701468) (lf 14161191059) (lf 14161191059)) (node (lf 1387172460461588500) (lf 8634103147273783115830) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 6241869909) (lf 1103500665894404116) (lf 6241869909) (lf 6241869909)) (node (lf 3277079) (lf 8191237149027105013768) (lf 3277079) (lf 3277079))) (node (node (lf 8043492070650799079562) (lf 8265123215508996046876) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 175926223028256) (lf 8265123235300205346880) (lf 175926223028256) (lf 175926223028256)) (node (lf 1099005867797004484) (lf 134703328296992) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3195205) (lf 8191147084731138834454) (lf 3195205) (lf 3195205))) (node (node (lf 15235113123) (lf 9150539918246993887276) (lf 15235113123) (lf 15235113123)) (node (lf 7047028805) (lf 126458065109076) (lf 7047028805) (lf 7047028805)) (node (lf 7315693613) (lf 1130514568956166192) (lf 7315693613) (lf 7315693613)) (node (lf 3252619) (lf 999900283486847014) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1155211) (lf 116554004594699) (lf 1155211) (lf 1155211)) (node (lf 846773498580123812) (lf 15435874356) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 52232641470487) (lf 1130531058946473992) (lf 52232641470487) (lf 52232641470487)) (node (lf 2056427) (lf 7453160220494521352200) (lf 2056427) (lf 2056427))) (node (node (lf 117108525670547) (lf 7822239228152575868956) (lf 117108525670547) (lf 117108525670547)) (node (lf 101717107859607) (lf 13422362682) (lf 101717107859607) (lf 101717107859607)) (node (lf 1008928926708908190) (lf 1130496975025029142) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3326241) (lf 7969660049559096819724) (lf 3326241) (lf 3326241))) (node (node (lf 86322065875085) (lf 136349911810076) (lf 86322065875085) (lf 86322065875085)) (node (lf 680003) (lf 8043735289215570313288) (lf 680003) (lf 680003)) (node (lf 131407143526567) (lf 101166076616740) (lf 131407143526567) (lf 131407143526567)) (node (lf 3260753) (lf 7969786158045244817434) (lf 3260753) (lf 3260753))) (node (node (lf 1026915284114751620) (lf 8486529189186280128556) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1044953874296242312) (lf 15301640278) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1949872) (lf 138004280049768) (lf 1949872) (lf 1949872)) (node (lf 3539325) (lf 8560262121186212380714) (lf 3539325) (lf 3539325)))))) (node (node (node (node (node (lf 548869) (lf 774704900767711243) (lf 7969849220534656024624) (lf 548869)) (node (lf 3691372583) (lf 128654404042796) (lf 3691372583) (lf 3691372583)) (node (lf 1486246157188947978) (lf 16643981398) (lf 1486246157188947978) (lf 1486246157188947978)) (node (lf 974931) (lf 1103500668712976446) (lf 974931) (lf 974931))) (node (node (lf 9887652997285959254020) (lf 14228185172) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1433647) (lf 954863182198292534) (lf 1433647) (lf 1433647)) (node (lf 1777753) (lf 1103464381473275916) (lf 1777753) (lf 1777753)) (node (lf 2056381) (lf 7231817306008113594376) (lf 2056381) (lf 2056381))) (node (node (lf 954848892909928580) (lf 8486322014807327686684) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 135802505322663) (lf 1117009263874179130) (lf 135802505322663) (lf 135802505322663)) (node (lf 1843297) (lf 1130507970141470742) (lf 1843297) (lf 1843297)) (node (lf 3309863) (lf 6125012663782550487052) (lf 3309863) (lf 3309863))) (node (node (lf 103364630364300) (lf 954857684640104492) (lf 103364630364300) (lf 103364630364300)) (node (lf 15235375299) (lf 116561655005256) (lf 15235375299) (lf 15235375299)) (node (lf 1108013067185963174) (lf 1130511269615927332) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3473749) (lf 747687700647411744) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1597575) (lf 94561490010123) (lf 8191327250706466537534) (lf 1597575)) (node (lf 3288637449) (lf 123151745237044) (lf 3288637449) (lf 3288637449)) (node (lf 16040845519) (lf 128657893703776) (lf 16040845519) (lf 16040845519)) (node (lf 2023603) (lf 1103503968992739416) (lf 2023603) (lf 2023603))) (node (node (lf 1187975) (lf 14630871130) (lf 1187975) (lf 1187975)) (node (lf 12819226795) (lf 900819986804178998) (lf 12819226795) (lf 12819226795)) (node (lf 136903762026697) (lf 1130514566540247052) (lf 136903762026697) (lf 136903762026697)) (node (lf 3449251) (lf 8560027915313891016712) (lf 3449251) (lf 3449251))) (node (node (lf 14563860617) (lf 8043645193033766928412) (lf 14563860617) (lf 14563860617)) (node (lf 11585104751532957909018) (lf 1035953265466703930) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6913024035) (lf 1130494776270176282) (lf 6913024035) (lf 6913024035)) (node (lf 3326257) (lf 8191264172823892541452) (lf 3326257) (lf 3326257))) (node (node (lf 14966579355) (lf 100067101294636) (lf 14966579355) (lf 14966579355)) (node (lf 15369576645) (lf 125357748158536) (lf 15369576645) (lf 15369576645)) (node (lf 128108608659657) (lf 138001058676774) (lf 128108608659657) (lf 128108608659657)) (node (lf 3514795) (lf 7969741127546529169444) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483200005) (lf 136347495333899) (lf 2483200005) (lf 2483200005)) (node (lf 129204227498147) (lf 1008916274136809524) (lf 129204227498147) (lf 129204227498147)) (node (lf 14698586323) (lf 1103464381204840456) (lf 14698586323) (lf 14698586323)) (node (lf 8121147495) (lf 6272523563778688778248) (lf 8121147495) (lf 8121147495))) (node (node (lf 11879456905) (lf 7084324429206577840156) (lf 11879456905) (lf 11879456905)) (node (lf 1466419) (lf 1026920777310191670) (lf 1466419) (lf 1466419)) (node (lf 104576584816600607743361050) (lf 1103475377126588436) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3211535) (lf 882806691161735176) (lf 3211535) (lf 3211535))) (node (node (lf 50031738740763) (lf 8412670146501176623132) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115691372719) (lf 8265096213702441074752) (lf 106115691372719) (lf 106115691372719)) (node (lf 59930430971973) (lf 134701180551200) (lf 59930430971973) (lf 59930430971973)) (node (lf 3522875) (lf 7969876226739257507860) (lf 3522875) (lf 3522875))) (node (node (lf 3422871587) (lf 8633941012189639344172) (lf 3422871587) (lf 3422871587)) (node (lf 1646665) (lf 119860995244116) (lf 1646665) (lf 1646665)) (node (lf 109412288176133265261412394) (lf 1130514568553513002) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3244399) (lf 8191327236412815376420) (lf 3244399) (lf 3244399)))) (node (node (node (lf 1368199) (lf 1105978) (lf 1368199) (lf 1368199)) (node (lf 11068532857727317475340) (lf 704564) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 119311307530437) (lf 1103486371437723656) (lf 119311307530437) (lf 119311307530437)) (node (lf 136905775325369) (lf 8191020976244990836744) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14161240211) (lf 85767678754844) (lf 14161240211) (lf 14161240211)) (node (lf 65425170161703) (lf 900825483422728250) (lf 65425170161703) (lf 65425170161703)) (node (lf 12839366271999406669852) (lf 1103512760522489876) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 3277083) (lf 5534689831825006821388) (lf 3277083) (lf 3277083))) (node (node (lf 18143888236565) (lf 8412724189696705167388) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115557171377) (lf 8486511185782886891584) (lf 106115557171377) (lf 106115557171377)) (node (lf 1892455) (lf 138003608223776) (lf 1892455) (lf 1892455)) (node (lf 3227975) (lf 8191327228716233981974) (lf 3227975) (lf 3227975))) (node (node (lf 3557138469) (lf 1116987273641639980) (lf 3557138469) (lf 3557138469)) (node (lf 5973286921) (lf 1035947767908483158) (lf 5973286921) (lf 5973286921)) (node (lf 201218077802542) (lf 1130534360165761072) (lf 201218077802542) (lf 201218077802542)) (node (lf 3473785) (lf 8191327237512327004198) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 286739) (lf 954848888546885643) (lf 972881985465417790) (lf 286739)) (node (lf 127005875364007) (lf 954863182198259764) (lf 127005875364007) (lf 127005875364007)) (node (lf 14698504387) (lf 8634103167064992415834) (lf 14698504387) (lf 14698504387)) (node (lf 811091) (lf 1103509464806129726) (lf 811091) (lf 811091))) (node (node (lf 9731940485) (lf 123151745466379) (lf 9731940485) (lf 9731940485)) (node (lf 7449485359) (lf 1026920777309962294) (lf 7449485359) (lf 7449485359)) (node (lf 53332287348809) (lf 137998104789004) (lf 53332287348809) (lf 53332287348809)) (node (lf 3187075) (lf 747672307484590088) (lf 3187075) (lf 3187075))) (node (node (lf 1252047977422446610) (lf 864776894657544220) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 9076653869361651925158) (lf 125351037157434) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332555800609) (lf 1103500666028621846) (lf 53332555800609) (lf 53332555800609)) (node (lf 3162411) (lf 738667307118886924) (lf 3162411) (lf 3162411))) (node (node (lf 2214846491) (lf 1026915279751774252) (lf 2214846491) (lf 2214846491)) (node (lf 55531042054213) (lf 1053952271081717832) (lf 55531042054213) (lf 55531042054213)) (node (lf 66527500755045) (lf 1130525563267301412) (lf 66527500755045) (lf 66527500755045)) (node (lf 3277145) (lf 1044925280483049504) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1335443) (lf 1116987273641295883) (lf 1335443) (lf 1335443)) (node (lf 1333122667527847972) (lf 900825483422728244) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 2752608) (lf 128658162139236) (lf 2752608) (lf 2752608)) (node (lf 1859795) (lf 1103512765085892696) (lf 1859795) (lf 1859795))) (node (node (lf 1302667) (lf 15301927012) (lf 1302667) (lf 1302667)) (node (lf 16040583343) (lf 9150485880549023481910) (lf 16040583343) (lf 16040583343)) (node (lf 15101272265) (lf 1130531059214909452) (lf 15101272265) (lf 15101272265)) (node (lf 3178761) (lf 7231871349203642138632) (lf 3178761) (lf 3178761))) (node (node (lf 14564139157) (lf 8633941003393546321948) (lf 14564139157) (lf 14564139157)) (node (lf 12684992669) (lf 1053968763756265530) (lf 12684992669) (lf 12684992669)) (node (lf 15772459235) (lf 134702523695130) (lf 15772459235) (lf 15772459235)) (node (lf 3473717) (lf 6051225691885624573972) (lf 3473717) (lf 3473717))) (node (node (lf 999903581552459926) (lf 94563771826220) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 125907571875973) (lf 9150639012831959007304) (lf 125907571875973) (lf 125907571875973)) (node (lf 16712016101) (lf 1103500667102363686) (lf 16712016101) (lf 16712016101)) (node (lf 3457381) (lf 7969759141945038684196) (lf 3457381) (lf 3457381)))) (node (node (node (lf 10000343173) (lf 1138740) (lf 10000343173) (lf 10000343173)) (node (lf 1053936882281627786) (lf 116554004594740) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 14698569875) (lf 134699301470216) (lf 14698569875) (lf 14698569875)) (node (lf 7986798647) (lf 7969624018563054534664) (lf 7986798647) (lf 7986798647))) (node (node (lf 1812111379) (lf 8043555121041219354652) (lf 1812111379) (lf 1812111379)) (node (lf 3959873587) (lf 8412697182392592056374) (lf 3959873587) (lf 3959873587)) (node (lf 120410684874907) (lf 134702523645972) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326223) (lf 1044936277747367944) (lf 3326223) (lf 3326223))) (node (node (lf 85232590957989897477251082) (lf 116558702215196) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 105565935550622) (lf 9150539929242110165056) (lf 105565935550622) (lf 105565935550622)) (node (lf 107598678076773038304280612) (lf 134701583253536) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3350935) (lf 747680004065984534) (lf 3350935) (lf 3350935))) (node (node (lf 11476967587) (lf 8486403088396713525292) (lf 11476967587) (lf 11476967587)) (node (lf 4899512329) (lf 9150593983432754987092) (lf 4899512329) (lf 4899512329)) (node (lf 129207851638955) (lf 1103509463463952426) (lf 129207851638955) (lf 129207851638955)) (node (lf 3482023) (lf 828755801064947750) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13490069641) (lf 12886007872) (lf 13490069641) (lf 13490069641)) (node (lf 97318390292621) (lf 1026943867054456884) (lf 97318390292621) (lf 97318390292621)) (node (lf 1098997070630109380) (lf 1103492968507588616) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1121531563521802424) (lf 675614713043927048) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 46731190509587) (lf 1035913683047710748) (lf 46731190509587) (lf 46731190509587)) (node (lf 11437512780695877238806) (lf 1026926274868150330) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 53332690001951) (lf 134700240994326) (lf 53332690001951) (lf 53332690001951)) (node (lf 3490077) (lf 6124985642184786214924) (lf 3490077) (lf 3490077))) (node (node (lf 51129237069845) (lf 8486529180390187106332) (lf 51129237069845) (lf 51129237069845)) (node (lf 106115624272048) (lf 8634103152771341254720) (lf 106115624272048) (lf 106115624272048)) (node (lf 7449927719) (lf 1103473179177041956) (lf 7449927719) (lf 7449927719)) (node (lf 3162443) (lf 101165404782618) (lf 3162443) (lf 3162443))) (node (node (lf 29140078338053) (lf 9150566939844758159404) (lf 29140078338053) (lf 29140078338053)) (node (lf 128106595131529) (lf 1026943867054456918) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040911055) (lf 134703731900490) (lf 16040911055) (lf 16040911055)) (node (lf 3219847) (lf 7969786166841337839658) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1106053) (lf 1026906483658555403) (lf 1044942878038360132) (lf 1106053)) (node (lf 1035927981531652230) (lf 1026920777309929524) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 13624713357) (lf 128657491050586) (lf 13624713357) (lf 13624713357)) (node (lf 2023669) (lf 1130525565414785092) (lf 2023669) (lf 2023669))) (node (node (lf 95118293049477) (lf 704523) (lf 95118293049477) (lf 95118293049477)) (node (lf 4228243495) (lf 12214288438) (lf 4228243495) (lf 4228243495)) (node (lf 66526963769429) (lf 1130494775330652172) (lf 66526963769429) (lf 66526963769429)) (node (lf 3252619) (lf 909801896485847048) (lf 3252619) (lf 3252619))) (node (node (lf 10671546515) (lf 1008892084880883740) (lf 10671546515) (lf 10671546515)) (node (lf 9076653868811560468630) (lf 1026940568519524410) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101313240) (lf 1103509462121775126) (lf 15101313240) (lf 15101313240)) (node (lf 3309867) (lf 828752500785184780) (lf 3309867) (lf 3309867))) (node (node (lf 2080595991) (lf 819749694074175532) (lf 2080595991) (lf 2080595991)) (node (lf 11953940565910645915652) (lf 9150566955237920948296) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8121032807) (lf 1130534359360454692) (lf 8121032807) (lf 8121032807)) (node (lf 3490139) (lf 104465953177632) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1089541) (lf 105562176487476) (lf 1089541) (lf 1089541)) (node (lf 58827026571307) (lf 1008911876090232884) (lf 58827026571307) (lf 58827026571307)) (node (lf 5839167571) (lf 136355146301546) (lf 5839167571) (lf 5839167571)) (node (lf 991349) (lf 1130534363252768862) (lf 991349) (lf 991349))) (node (node (lf 1433735) (lf 1117021358502264843) (lf 1433735) (lf 1433735)) (node (lf 1369129474381430828) (lf 8265096208204882935862) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1794139) (lf 1130485979774369812) (lf 1794139) (lf 1794139)) (node (lf 3326217) (lf 6494019600652427411464) (lf 3326217) (lf 3326217))) (node (node (lf 118759605059732) (lf 8265042150715703230492) (lf 118759605059732) (lf 118759605059732)) (node (lf 35738356244527) (lf 7822320312737077985344) (lf 35738356244527) (lf 35738356244527)) (node (lf 15504007363) (lf 1103489671180615706) (lf 15504007363) (lf 15504007363)) (node (lf 3408183) (lf 738671705165398036) (lf 3408183) (lf 3408183))) (node (node (lf 1297089471455674396) (lf 1053936877918699564) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 125908377182341) (lf 1008922871206690900) (lf 125908377182341) (lf 125908377182341)) (node (lf 1117020816129425608) (lf 1130531060959739942) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3408231) (lf 882806693040783396) (lf 3408231) (lf 3408231)))) (node (node (node (lf 11074117765) (lf 105562176487482) (lf 11074117765) (lf 11074117765)) (node (lf 26941055131661) (lf 1035944469373550644) (lf 26941055131661) (lf 26941055131661)) (node (lf 46734814781461) (lf 1103473177297993736) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577781943) (lf 5534689829625983565832) (lf 16577781943) (lf 16577781943))) (node (node (lf 10134659219) (lf 8633850931400998748188) (lf 10134659219) (lf 10134659219)) (node (lf 1387172460461703204) (lf 9150593966940080570422) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1126020317460381850) (lf 1103489670777962516) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3162391) (lf 8191210127429340741640) (lf 3162391) (lf 3162391))) (node (node (lf 120407060603027) (lf 1035913683047989276) (lf 120407060603027) (lf 120407060603027)) (node (lf 1581121) (lf 1026926274868330560) (lf 1581121) (lf 1581121)) (node (lf 128108474425541) (lf 16845832224) (lf 128108474425541) (lf 128108474425541)) (node (lf 3522881) (lf 828753600967917590) (lf 3522881) (lf 3522881))) (node (node (lf 12013854883) (lf 8265096202707324796972) (lf 12013854883) (lf 12013854883)) (node (lf 5973286921) (lf 9150611997831264501844) (lf 5973286921) (lf 5973286921)) (node (lf 1126029114627145898) (lf 134702523875376) (lf 1126029114627145898) (lf 1126029114627145898)) (node (lf 3473779) (lf 882806693175001126) (lf 3473779) (lf 3473779)))) (node (node (node (lf 221195) (lf 1035937874518523976) (lf 221195) (lf 221195)) (node (lf 97318390243469) (lf 1035953265466703924) (lf 97318390243469) (lf 97318390243469)) (node (lf 6376071255) (lf 1103503963624030216) (lf 6376071255) (lf 6376071255)) (node (lf 1007723) (lf 6493929528659879837704) (lf 1007723) (lf 1007723))) (node (node (lf 10182981046450943836164) (lf 819740897981153308) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 105015777091751) (lf 981894675969933370) (lf 105015777091751) (lf 105015777091751)) (node (lf 123710025195727) (lf 1103473178237517846) (lf 123710025195727) (lf 123710025195727)) (node (lf 3244321) (lf 7010429357724455305228) (lf 3244321) (lf 3244321))) (node (node (lf 10478164982626875818004) (lf 8634112140179386712092) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 5033730115) (lf 128655746220096) (lf 5033730115) (lf 5033730115)) (node (lf 135805726957799) (lf 1103478676735262756) (lf 135805726957799) (lf 135805726957799)) (node (lf 3178833) (lf 828753601236353050) (lf 3178833) (lf 3178833))) (node (node (lf 125905692565637) (lf 8634085127377715462188) (lf 125905692565637) (lf 125905692565637)) (node (lf 127556839309448) (lf 1035953265466703958) (lf 127556839309448) (lf 127556839309448)) (node (lf 16040927409) (lf 134705074077790) (lf 16040927409) (lf 16040927409)) (node (lf 3441021) (lf 7969849217236121141290) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 1597573) (lf 1116978477548142603) (lf 1071975470918910040) (lf 1597573)) (node (lf 7046750245) (lf 105557411708980) (lf 7046750245) (lf 7046750245)) (node (lf 13557596300) (lf 9150612004428334268512) (lf 13557596300) (lf 13557596300)) (node (lf 2007219) (lf 1130522267282505802) (lf 2007219) (lf 2007219))) (node (node (lf 6346382602072256233604) (lf 1035947770391609434) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11879702695) (lf 8412580088802280210486) (lf 11879702695) (lf 11879702695)) (node (lf 12691900407449987498056) (lf 134702523580428) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3318163) (lf 6493992579054663139336) (lf 3318163) (lf 3318163))) (node (node (lf 10134659209) (lf 10469457948) (lf 10134659209) (lf 10134659209)) (node (lf 16711688377) (lf 1026943867054456890) (lf 16711688377) (lf 16711688377)) (node (lf 1859683) (lf 137999044313114) (lf 1859683) (lf 1859683)) (node (lf 3457325) (lf 7969759128750899150860) (lf 3457325) (lf 3457325))) (node (node (lf 6375596055) (lf 8264961094718503436332) (lf 6375596055) (lf 6375596055)) (node (lf 14295802051) (lf 9150593976835685220424) (lf 14295802051) (lf 14295802051)) (node (lf 7047258185) (lf 1130500274633703462) (lf 7047258185) (lf 7047258185)) (node (lf 3318163) (lf 999903577189629984) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630585349) (lf 9060401204) (lf 4630585349) (lf 4630585349)) (node (lf 90068884478223274941366282) (lf 12885426228) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6107619411) (lf 1103458883646619656) (lf 6107619411) (lf 6107619411)) (node (lf 2040053) (lf 5682227753418909384712) (lf 2040053) (lf 2040053))) (node (node (lf 1695919) (lf 16643981323) (lf 1695919) (lf 1695919)) (node (lf 12953460909) (lf 9150539923744552026166) (lf 12953460909) (lf 12953460909)) (node (lf 52232909905947) (lf 1103472078591655956) (lf 52232909905947) (lf 52232909905947)) (node (lf 3260685) (lf 7231916385199915925512) (lf 3260685) (lf 3260685))) (node (node (lf 1269787) (lf 109961632350236) (lf 1269787) (lf 1269787)) (node (lf 34638576148527) (lf 9150485886046581620800) (lf 34638576148527) (lf 34638576148527)) (node (lf 1876069) (lf 1130522264061280282) (lf 1876069) (lf 1876069)) (node (lf 3391803) (lf 828752501322055700) (lf 3391803) (lf 3391803))) (node (node (lf 1335331) (lf 864785692227010604) (lf 1335331) (lf 1335331)) (node (lf 179226167279682) (lf 1117009263874195540) (lf 179226167279682) (lf 179226167279682)) (node (lf 61030076801067) (lf 134702523826218) (lf 61030076801067) (lf 61030076801067)) (node (lf 3391851) (lf 1071957877390688292) (lf 3391851) (lf 3391851)))) (node (node (node (lf 13221798021) (lf 119856096297018) (lf 13221798021) (lf 13221798021)) (node (lf 59926672416781) (lf 123151745466420) (lf 59926672416781) (lf 59926672416781)) (node (lf 102762974726248130400632852) (lf 1103478674856214536) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1693419988264583272) (lf 6493920521460625080328) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10403111059) (lf 85765799706652) (lf 10403111059) (lf 10403111059)) (node (lf 1499191) (lf 125356540198966) (lf 1499191) (lf 1499191)) (node (lf 6241869853) (lf 1130522263658627092) (lf 6241869853) (lf 6241869853)) (node (lf 3326231) (lf 8560172030501967134728) (lf 3326231) (lf 3326231))) (node (node (lf 981871590655615114) (lf 8412697168098940895260) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 175926222913568) (lf 8412697187890150195264) (lf 175926222913568) (lf 175926222913568)) (node (lf 1099005867797004452) (lf 138002265882656) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3227973) (lf 972878684648833046) (lf 3227973) (lf 3227973))) (node (node (lf 8338730055520019054755) (lf 116559775957036) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4899512329) (lf 9150639019429028773972) (lf 4899512329) (lf 4899512329)) (node (lf 1957999) (lf 1103500667773452336) (lf 1957999) (lf 1957999)) (node (lf 3375481) (lf 1044936279760633894) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1269899) (lf 1008922873824018516) (lf 1269899) (lf 1269899)) (node (lf 792728653582860428) (lf 15704342580) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5839151127) (lf 1103512759717183496) (lf 5839151127) (lf 5839151127)) (node (lf 2056411) (lf 7969669054559328321544) (lf 2056411) (lf 2056411))) (node (node (lf 10537312389) (lf 819740899860201500) (lf 10537312389) (lf 10537312389)) (node (lf 135802102669479) (lf 1008922871206674490) (lf 135802102669479) (lf 135802102669479)) (node (lf 123160269373598) (lf 1130500273559961622) (lf 123160269373598) (lf 123160269373598)) (node (lf 3359011) (lf 8191020978444014092300) (lf 3359011) (lf 3359011))) (node (node (lf 103914386186381) (lf 819749693805723692) (lf 103914386186381) (lf 103914386186381)) (node (lf 13624713411) (lf 8265096218100487585864) (lf 13624713411) (lf 13624713411)) (node (lf 135805726941351) (lf 138001058660388) (lf 135805726941351) (lf 135805726941351)) (node (lf 3342673) (lf 855785094605422618) (lf 3342673) (lf 3342673))) (node (node (lf 125355399856260) (lf 9150611975841031946284) (lf 125355399856260) (lf 125355399856260)) (node (lf 1663051) (lf 1117019159478976598) (lf 1663051) (lf 1663051)) (node (lf 15973810352) (lf 134706147819630) (lf 15973810352) (lf 15973810352)) (node (lf 3383707) (lf 855785096081817648) (lf 3383707) (lf 3383707)))))))
set_option maxRecDepth 524288 in
private def p42341 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a6c36e810c869f1a4c86b827104ee37546f3807905121a3c0c681ad0352069471b8d1b1a8a35b4051834f21f236ea87ec35705be0d3287cc2211902380487c91108d1f1a3c0b291131a8a1a4c86b82771bce0d3c6dd82211902380487cc12b1ada059c674434f80ce0aac0e6834f042143460cb810c8d1f35b433f90fd220a02fc89b8c8122360b7c70082f90262346c71890d1021a1b5c34786f3036e141c28590f8a2371a4c86b82771bce43f41388dd5051201e488d834ca2731a3c36280a2a26f1a4c86b9105055636ec13b91338442379a882c69321ae09dc343835506a243ce18c83708d271a4c05791048d2732cc86b91311ada0a8403a8687226637548799105016a06b40d481a51c6e346c6a2818702d2034c87e867d2222028c1488dbb04220b7c08686d90d261b8c0a5823b12f5441686b913105424412879d0d722620a848799105a20a0d42879ccb321ae35b401791091a8a05a48998dd50d0e0a0c0e68dbb052200cc87e80750cfe19f405e81ad0352105471b8d1b1c4a034c26090f2a26b1fbc37151339966435c8988d6d21fa0a8403a82530cfe19f413582511b2e00bc0198043221235140b480870d721a3c370913306a202f40d681a9082a38dc68d8e2501a613040a65133a1ae4414898c6870cfa0a041428081054e44b2895d0d70d0e19f405280a901560d4415e912b050244be142912d839e0942895c09521ad44a633f84171c3a0dd41e491251c6e108c28251278fda1d8a892c19b01461b14364868f0d2e1ddc3b3842b09d60efa891c7ef0d8d435e86b8e00a2431a3c88fc6f3036d44460699110a1b71a1c86d511d86a2446e1ab9119836a445e0519115a1ea1bca889c67f221f01fc0af50eda1da05a403e8cb2a21b0d541508370a20f18b4310806500ce0c4c87450d7a20e435c6f3836506a2442e05482c4a1af44046ea90d704aa365c12b8cb300ae01f48838d6d221632048878165013e4434873510fa1fa0a2403c910f035a06a40d28e371a36351406980a322231b1436386c90d1e1a4c34b86f30dc61b6c0db814d09d6043a887c355221b0bdc1108dbaa217015c03e8687018607e404f802f02560614884c1a5219d441e05580b12202375486b82a11bce09546cb82571966015c04f82ab1b7602ec02b81f9005e433c883822102563202382c6dd0f921c12883c6870309440e36b87ed0d5d435e8848e0106ca379c88190d703f6365c10d8dbb220e0bdc1aa5109a2060d44883d0d705560a846dd8de7043607ec6cb5103835a06a471b91031a3544161b28e00a20712044f451018cfa43fe04090fea1a3032c06990d0a0db020c83647bf8fea1efa383c70701461a7c36650f78cfe43da87fc2a7049907ee0fd801d040543f60c6867f031e06446a28d1b21f701fc87b50f98a0238da87bc0df02c543d63f686c4a1e7053437190f18d2643be36380a2a1db05940b3816919d232cc875c055013d43a605a80b706a9439e05480ab06a9439603382ab21c7073410850dd80c64372870c0670556073410950d7a1ae17e286ec68721b9437e32489e8a1bb01c409880a921b702ac06390d986e20d4286bc5b113a620c41ea8c81079217f470e80c700a601c286ac01f21a700cc0fc50d1a19e35123f8c7f10d09433e33f90cd80fe058a1a7c2f71c010d361a780bb06991cee33e82af0bea02f41a846ad8c860e9423746ab8d561cea352c3270e7a1cfc35686a50e521f7c39b82d70cbe087c175509da13a1cf20ecc1d703b218d27acc2091eb1432e31f831f0cdd1aa635487e8a1930cb4863c6430d1543160498420a1870e2c21050c18c8e165432e50bf81d604d284ad0950e7942f63f0872b8fea1caa353c7e30d4e1d541ad50bb8d1e42e63bb842ca16f195485ac63f063a19ba854c1ad21520d42859c6550c7e0c6c33750938c7e424a858c1d3006942be3568750a15b0d7417690ab8ea21cd63ff8734a15302fc28150a789664242852c1b306b9428e0808184a14312444f1509f8e5a0d743538754a13b1ffc394509b85b241c634290710e59198631b8660a1330b2410482ea8fab1f5430a47858fca1e123c8c7910ffe1baa84bc7ff0f2142563ff87dea12716a433550918c7e16d4335478d8ffe1e32847c7e50e59423616182bb0181422e314861b20a542261538248a10f0a94125508587621062841c393002a1d6c3f6868ca103104c20c47a38fc61f943d1507f8c82157283ec63b091610dc22e507b86561a2a83cc00700060f4423d83bf021e41de3b490758f921b72839c6850f5a41c63f287f683a707440e98634a0df020c33e8c7920db108c20a506b8bf218041519069884e0302833c0dd08a119ce31f8672a0cb19f4599506380c6031c038506180c6417e1f78070a0bb10ac82dc76320b31fb43bb44ff98e2130463c44fb89fe02f427d5057865e1a2a82ac62b0c3a414e196868aa0a3130c3428791209f1ffc3f8504d85520932825c1d50491412631b865f0a9e411e3f087ab8fea1eaa822c62b0c3a1a2a821c6330c4a068c0d28310a083039c0ae503f8c6e168424d8662a07b18dc3258660a07711242258034a07318dc330860905ad40de33d82cf066a0c9281ac1d5054a0862819c4db0cf213ac21f84c2a06340c42488493167540c659c849b16a940be8178aa709362b12817c49109262aa232ec6370cb9) (q (ReplayFast.packedGroup 6 0x5949018cc51b6a03340da833f0dee4524087520385ca0b3c34391d123b20ccc1b682b106d630e430c86290cfa47cc53f863d2406475c0f382d70e5e0c7c8f687cf0e1608bc2c6859d0abe30ba901d1d1057e4762900c7cf0e15473e3528c3923a2476419986870cfa473c1b68d1f21ee33c41728d4d23e635248ffca7f23fb079c15f8a06a1eb028c87a806aa3f7006c02691f783160582174c6a50cfe0ba403f80d902c2433c0d391f6a3f319f4602433f8cfe19f419f8c1709d6445c0dc51f78d0e47448ec833306d619fc33e8101063e04bc28b8c1717c230dc6028c27091a13ac714519f88f2142c5f842e98d4a47448ec83330d0e0db4352833323a247648fb8c4d23ea33b40758c391a620c7c1744c398cfa22e2174c67d15c630e483286a50cfa0b3c17482e514fe30dc69382d923e61ccc69187590456467a8fbc68702560daa8fac68702420daa354c6a90f1147ce14f90e2a3e31e8c28946a58d4a41923a8c687017602a43a882c4a3df0d941a646a58cfa1a945714c3b80fe19fc0b1815f0d0e00bc00d80d90ea207e23c9c50b08f213a428b8bf08ea309dc0c547398fea1e4a352c2cf0cea19f439c8c370c6e192c3528a7e8e730b3c33e8a7f0c7a19f439c8b770cea0c9c39e87ff0e520c7c6f58d31034a0d5415582a114fe369c6ec821b05ad1ce630c86290cea19f41ab834d1876473c16783270e7a1d043ff87e50e521d443ef873923d647b453f82d703c207b461785af0abd47b633e8c36a3d7192c32f82eb04460d6a8f4c2b10b1a177c2fd51e786320c423f1c7e50fc5479636680a2a3c734d487b8d06a3c343dc69847838fea1e0a8efc63d05960b628eec4151c09476e1288dc2a3a30d5c8e89064a3b319f48e88af2a3af19f450351d59a4e34d431686210cfa33b418b82e523a22a4a8e9c3651a61474633e91cf066a2dda8e7c67d15c542be1ad90af0e79473616582d6a39301fc33e91c8a39706941aa51c9849e093401780bb219d471e8d28ceca38b163c82450f7834643da8e0c07f0cfe47028e1c07f0cfe00e401d8ca319aa470606c817d02c146fe31b82cb064e1cf43ff87df0cbd46ee69585c11a7527be4f790d8a1b702a486d50d9856217f24f7c9ef05621a1c15791bb21b113fe27f8c4ca37b15e430051bb93de44041588687031a06940d481ad227a0dc41a682df139237e41598d031a6246e624080d3231146de144828b1b35453e6e6914f2257067c89551b586f600528d9c1a905f20d528d8c2271ae146be0619166995f036488449ef856227bc2fe82af0d0e19f48d680bd034a17d4657818501fe04ac15885fd055e19f48d680bd0bea46bc8d8822718fa15e462c51b1855e19f48d680bd0bea46c46b88db70b46080a8d8c2af0cfa46b405e85f5016a0bdc2bc8211039a364a8d7c229045a316462a81cd03f132be46d80bd015202bc8d7812b21d632bc8d881691a9a31442bc822d1ad546c66938c4d0af208b46a14caf992e31042bc822d195d43ae05480af21d546be33f867d22f6027c00f8059082a10628bdd17b235e32140b38c8aa35f05c40b48cb8a2f732f468f816d191d27be343917b055e46bc09591b1235a06940c288db066619fc33a821b236627bc4dc8993028a461631e9184a36718dc33f8675043626ec4f88995028a46128d8c31f063a0d328d7d17b055e46b40d481ad044231446248c790a32120428689e0a35b0d5418c8350a357357c0c88d0ca30b0b2c8c251a9a2f233b40c78cf0a34f06346a8818f032234ac87b8cfca34b043406980cd1971468e11f91a18146448c388519d8fda1c3a8bdc34f066626ec10d8223233a269c1a682cf063e28244ca86370c9645ea8cfc7eb0cbd467633e8a0713760ac433a831d1412265431b82cb05ae1ccc39485fb0eb21ffc3d987eb0e7a197c19286050c8e16ec502854f0b4628028cdc1c5233315bc10551978fba1c0a8cac10d19f9464e10d822118a9464612e82571ae9463e37b918d8fba1aca8c5c5c11b59462605191450229461e33f84810a0a36d28c2c2d7213a0c9a8c1c7ff0e7946061bf8420a2ff02f41aa517d8c7a45ee16b90bd0cbd45e60c881971a3d45de2b78daca2eb1fbc35d51738ade349a827c6150d0a413c3e8517180ae027a8b7c7ef0e2145b60c7816922d7028c04491698d8a1fb435c516780fa013404f51658d0e458e08f81848d471db405186a30d9d1a5e34b91618d92028a8afc0a307821b248aec7dd0ecd456e1bd84810789456633f8504a2af15bc1e05155805e09428a9c2a704a145462e0837b0982102287bc07f21ed453e06580d3221234aa8a6c0d30d1d452e8a280a28d1f1a3c05151498fba1b6a8a3c4811a05451636d87dd0d911a3e34786ca8e4b028c36682b70d3f1a7c3925143a28235040cf8ceca283065c0cd8d14a27f1704686513d80ee01e4695513b80ae07e289bc7ed0dad43d687a86aea257120408a50d78556019c17b82108dcf1f243734e018d0e02a486c4d879b0e0f3c62a46938cfa44aa1a7c6870cfa435c349807d069e1a6c1558e0104fa44ae0ea82509c031a6c7188e00a2370d5c0da510583da2fba87cd1270de538c61b282f706991a6e1a78d970d2644ac31586191b76087410f8c811c0238e4031804d00e20fbc1f88125025635b470e8e3108de346c674851d08f6144422c8bb68d1f) (ReplayFast.packedGroup 6 0x470465180750145446e6ed82e519fd1d460b290f7031a33d4678911b0ea148c60c680a901761a1c1418d4922360b12917c29100f248b636580a2a4570a848e5512d81a6065c03c832305ca052c8f391490dc9448e00a80a322461a4238bc79f0e2d35e633e8d791b7a0204896522985f247ba913c2a30be948969128d44a417073c9055225864637523afc7dd0ebd488e0fd81ff2443073c140476d8e9e1db23a6c287243e366c14a874ca43f01f433e826f04991d362fb8dba8dd31d343cf86e8a2d345a4051521d80ae09c490dc1cf03f14166051843120b21b1290cc2a30bf1485e06780cd1a4e43dc67c51a58cfe4694086807f0196058290acdbd0646376a909c08105d14846352835ea41f0314162520d82ca05a461c8ca0a41719f4040826b049d482615685faa3ff05940da51fda31e06d28fcc2bf0501435e0e690d6a3ef00e401d8cc1190a30e466651f5810e01ac8f6d18d0d79479e069810ca3b30c8c11e51d789b610fc27584c4a3ab13ac61051d180ce47ca8e7c1a505420d428cfc09d0505461603c823c82bf01fc343867f053e0b1405480c502be45e686780d9031532e615a835e917301fc343867f0036016c02b91f68e7b1634396c5ef0bf11c2e14e825085d319f4174455d840606c40348b59063a0c6487b867d16662ddc53f8c370c7a0b2c2ae870b05b20b5c0758227045604d41af84870eae198c3ac87ea8e17157433a8203036201a45ac867d16660c645bb8a7f063a30dc165863d21ee1a1c39987290e5a1d643ff87e50fd61cf43aa832906be08d4158822d056a198c8eb84870502470409a455d8cea080c0d8806916b219f4599831916ee29fc18e8c3722f243dc316862119720c5c10282cb0c7a22e433f8c1700fe18643148359233e0b5c399872f0eb21f3c3c5870b045e16342d085970b3a2ec46198c2f041a157c2ae838b00be0eac1ce8be1006a10e426e80d9230a11728cfc675040606c40348b590cfa2ccc18c8b7714fe0c7461b917903260cdc87b82cb117608ac0f181e7233e1ffc39e91a30651467e31e87290fbe0b6433180eb230b121c09a5179859646141938227215d32e633a833305ee06948c291ad044e08741508d9e96b343dc3168621026632bc188473f8fea1cfa391c191036a0434387d1490ded06c60d88cb90e1e45e4626470f840606c465c870f1a3e34b433e82211a62349c18c812f02420bdc6768d350e460d645ac5179825634c2387c1b119721c3c096811f1a7e347c67687931a821c5633f87148f2719f43c9470f989a1c3c8e9870f040618b431091e70e1e06c48fa8cb8a2e31dfc3a786c28e1f1c3c0d88cb9025e34c2387cd3f22e20f9c38751719a7e19f41508d1f06a206a40d68ced1a82145c8cf470f8e1e350c0d88cb9040618b43108d3522e20c3c09091d48d831c5c3cf86c0a2e30a7c8b8806b0d5e1fb43e285f71a8a0a6c2f25171807200f464590659a4623c6062827705891c8e69f867f08f2350438ac51d09f51c3e0d88cb904060b7c11582251a62348c693805b039a0bf417b81f919da34d4129827704d645e46458d2b227a00e4149806b0d5e1fb436b870f0d270434007823e836334c41018d1f0362064c8d482f91a6906c60d88d2d0d0e03ac0c28d3104060c64391917b1872348c062807d05be23c469a906505fa0a7c6768693058a4694695913d04a61b7414981c30f921c52832c2031a620c6469391d5043a28f60928c4c91e306c4696868701d60614698820306321c8c8bd8c391a46031416f82f705f20a846938ced058a07048d2825304de1b74695913d0f920a4438ac715047d1c8e33e897a83631a1c07581851a3e080c69883190cea19f40d888f1125e246c1ac91851a6a086c17b8d268363347c07582031a620c6416f86190cfa18ac8bd872308e228f41ac81b3036234d417c8ced026a4694031804d01861b5c03887ed078e30ee3bb8432947b30ec51e472381d645ec68f82031a620b7c094813119da46a462691a5044e088436b8d231a4e1fb402b82f7039a1c8c69a81f9051a0d6412982b6987703cc5a64c3980fa031413b91708d4b1f8c3aa42e983aa0a9412842038d0e0ba410181850cfa25ec33f8c17197218643158a7f01e62f8423884a5184e13ec8fc84eb1a810cfe28384fa84071a9483282e9239e19f457190f70d0e47448ec833306da30e433e833f040633e48f991ff19e9080e87b833f187602a403f868723a24764199836d187219fc33e8209186648240b0818b040633d48fe821d009a3122101d0f70d0e47448ec833306da0dac30c86290cfa015c13b831f23da080c2d1855d074e34642d08bb0a41302a487b8cb700fe19f400d815323fa25ec0b88c8904ee027a61dd0f7067e01fc34391d123b20ccc1b68c390cfe19f40af90cf031600bc00d80c5240e33e41048c33187647f633e8cf514fe08740f6821f189230bc68c85a700e10cfe34391d123b20ccc1b68c3905ca0cfc867802f23fa481e14f8210a3fb19f453f8c3b23fa35c2902c65f24071a143f087f50fe50cfe172807f18721a1c33f867d01760cfc0c5897b02c200bc1088cc502e2325a19fc1a7015202ec172807f0d0e47448ec833306da30e430c867f0c5219f419f897b02c200bc00d8211013e331413b8d7114fe07b40798c2f17c20ec42b1433f85ca19f445d91d10326))) (q (ReplayFast.packedGroup 6 0x1fb43e487dd0d5e1b2c372814b029a0d0c6d684171b561aee1ea803f00d50d0e03b818d098236d40d68da9066e028a06ac18d017a02ec057867f0c5a188433e90f7034a069c3a883430d76035418b8da91b6a3534921923d1b3647241288253005e00cc0b0841502ca36b403d888f06b249346cf924b243e1f2464b86bf010d223e92181b50e461be490b87c9198a1afc8e08087192d03561a181a72426438c06a80791aa2120428c850d111d03568718343034e03549098d510a3214342408bf481ab1aec1a181a5031a035400191c311730434149914a81ab438c35d8343034a063405e80bb016a02bc33f867d01aa058401780310196105408686dd0f921b2c3b480a30526084c6448e0481ab069445c923102ca438c35d813f0aba063405186cb01aa1f24919874b04ae08e41a28ddaa4630a4c1448dda917305948718343027e15740d381a5031a22e406a80a3052608ec6ad8b0d8a3214342408b0c81ab1aec1a181a521ee063433f862d0c421b1436486cb0fda1f743e486af0de61b6c035810d019a0354918924b036e2b44188831d14da306431e82d9217a40fa918cc8f238232f245cc165242604fc2ae818d010a48cc129823704b2028c36287ed0de648c40e688b903f148ce87186bb0686063404386bd0fba1b6c2408112a1c7484c35d8343034e06940c680a9017602bc33f8e0d1ace373403c829301461b1436487ed0fba1ae437986db246e04341ab83590196000c0668de502c2338416281652382094c0438caa8d771aec0d382df0ea236d48718d8f2426373409f855d017a02ec05a80af0cfe19f411582111c6a00cc65b84151c6e170471046bb8ea206940c680bd017602bc33f867d246636a46a69243247a366c8e4825104a600bc01981cf02c210546b881651b5a01ec92387ef0d76021c64b921f044e367a923c6c70dea028c19d81b4a47b1d441a181a51b5204fc2ae818d017a02ec33e80790526028c36487dd0ece48f46d685c11b7632242fa5243807200ec64b91c1198948f63a88343017a02bc33f867d082a0dcc1bf8481077e0f3c6d55233a4260d0c0d2923d0ece1da43ee87c90d921b7492392431b8648cc14a8e13045632dc7085243a48e48f43b387dd0d92484c0c6924f0456490c6e8807b196e028c928c29b1ba9493e91e87670fba1b240c6924ea48f48f43b387dd0d920b7c0d2818d21c6491c6c1924f80f20a4c0515247a426438c6ba523da47a490e90982df068606940c680bd017602d4057867f0cfa0844017803302c210540b28d5f1c0a371c03c829301461b143f686f3036a0cd42408b12a1c702ec05a90e2a47b0b7c1a180bb016a085c644c56722b50d0e3a8813f0aba069487b818d19f2341c9098cfd00f20a4c05186c90fba1d9c1a182df247a34342e08d1b196e3464644822d19fd48f605e80bb016a02bc33f867d082a00cc1b9837f0432342c2b39239879e0f0288ac56704250d0e87b81a51a0e1d4467c921319fa0a4c678818d00f2028c36587c90e96445467f83590685445687b81a71a2a0694683875119f2484c67e829319e2063403c80a30d9a1e7c3e586c50fda1ddc05d80b5222a33d40e682130ace179c68d85791a3248be1ec91998a1a10c288ad0f7034a341c3a88cf9242633f4149818d00f2028c36587c90e9604fc2ae80bd015202ec05786870cfe19f40f0822b1a3232dc68d85c1068634341ab8415058a00c4141809d02c132de05e80bb0cfa15e42fa4c89a1ee1d4467c921319fa04fc2ae80bd017602d4057867f0cfa47cc903821719ea00cc11584151a3234342bc85c11a351d4609f855d034a43dc0c680bb015e19fc3168621040a0c5c88a91991a0e0a5c91792390ea2028c64486c500721fb435c821d19ea482c67e8cb702c205940438239152d48be87b9199044233fa8ccd199222a43dc0d2862d0c42081418b81a7031a02ec110821d1bca354c6bc922f0f92492c9265199827e15740d2821d044a48f48cc8d83248638428ccc21d044a445487b81a50c5a18841028317034e0634923922f0f9249348cc81a71ad6492c71b92458bee38d26b5d2451ad5493633f8ad0a33308740d3911521ee06943168621040a0c5c92381c500f20a5c88a818d01461b243ee87032331492e37c86dd031a02bc33f810d0226032c275816102ca06da923d249249a492c6c7523d843a445487b81a50c5a1884102831706ae48f49239249249e35d415f91c8a49f069c926d20b1b9a492e28c850d15b149266a8920b1a91491e14b9115031a48bc3e4874b068549162fb8d6ca46f0634057867f246d48f688a81a5031a02bc33f8d5b1b06482c6e1922f0f921b7437c9237821a06d40659236a22b04fc2ae81a7034a063491e82e51ab63834110821d044a081c6ed8d831c22482c6e1807924860d5c28680a3222a06ea921d20b1b8602f405d80af0cfe19f447885f71c2617047029241a302105291ec1a521ee48f491fc221223548f687b8751191200e40d28d07052e33c40c680bb2472028c36287ed0de61ae405480af0cfe32dc0b08165036a021c1ab923b84a60b1265bd0f719e2036465b817101111d4687b81a51a0e0a5c0c680bb2472028c36287ed0de6470410e8cf50ea230e291cc07900ea33f490f8c88a46f05940b05233834a069c706818d2466335406692358902043a919c1a5031a) (q (ReplayFast.packedGroup 6 0xcc1b9837f04a237146cd856f2471455e05780bd0cfe19f41a181a9031a01dc05186c70fde1dc436587c90e96490420a83730d921f743b3924b1a9a0f548ab524b831a01dc921c0a30d8a1fb43bb9242a48f143459252438a1a0f54215524180ee06342dd9151a2a23812203c5c1080d16ee33f86750cfa0c8c58e83451666130425f84b90b7e16ec6d68c3d05cf0b9c170904e86870d0c057867d0176490467e825119f2073c10e8cf4a4830d0c67c92411a3608841128cff0bee3462920c34319f20a4491e8d1501aa33b433f867d2482343426085c1182d490606a8ced00ee063405e80af0cfe19f420a837306fe15bc68583cf22bd48f61a180d50c5a18840d681ab062e341c6768cf90442087467f8cf5241633f4191923d04122a5a91ec343035633e41108cff044a34642fb80d519da06b4683821d19ea482c67e8323247a2cc291fc6290c4219f42c58b2ea47b18a4888c6210b151d462fa85f70b0d0d0e316862102120d0c3a8911106660c5c06a8d1f043a08841728d5324920c8c54b51118686356c1a191110ea148de15f9100a223035468f8077031a088410e8d571aa6492488891eea29b06b46ad511185be0a448a647d38fea1f4c30a4cc581461b14650c7ed09f61ddc447c50708611d461a18d4c8e9319fc926833516391ace33f8b6286870d0c35987490ea2223c16f91ef1b4d223e1a186b30e9206b46da80d51a4e06348f386d70fda1bcc44747518d6606b41a18749017a02ec33e85fd0bea18046da85ab0a32143424083d517151d2606a818d0e921d4465086f90f921b2c11082071a5a01dc0514ca1831a06d40dd874905be0d34343875106e206b406a82211a5a37940b3850b199a04bc6f04c8984a643aa3a8c74905be06b48f78df90ea208746bf488f8a1a06ea3a8c0d51a6201dc0c6920b241a37048888c888e93035411087491a5a34c41b2888e8e930634110807701a6479c39186dd02ca05a43e4888f0d9608743a88365194230e46bf46b3868603540c686b3198a08843a48d351bb6034c8f387230dae05940b487ed07aa328c357806b187200f46c14749831a1acc6628221068602ec05786870cfa0a5c10e8225246e093491e80d323ce1c8c36d816502d21f74447874906da0d041918c9b187235d291ec0d50cfa02ec057824d227a06346968d431a5607142fb8d45014645cc3649197041548de66286b30d0e223c896c2bf06d93316359810901aa06bc1a1818d0176349c6d480d323ce44b439186db192e05940b387dd198a1d2487592371b360a4c6c3c32306811ace08480d5035e0d0c0c680bb1b0e349c6d4807701a6369c8968c97247a05940b38cc521d6094c91b8d9b05260c8c91f8c391ae204bc01e81c31b6208f438987110fba1fbc35986db0dea01ac087848f037548fe06a8d271b52366c191868706da2bd291bd21f04e248da91ed12d192e0354693818d017602bc33e8dab0646366c128921f039e48de8d88d9ea25b035469380770686063405d80af0cfa05a40da8dab0df20c8c3e48d9b0d7e09341298039010d36ae0698077225a052a6c3c0d5031a02ec34382e51a6a01dc6d58165030e361c0da836d0df2487c3e48dc30d9632226d5c2e523b604241ea9236868704241ab834305be0d346d582e51b0e0f548ed9237a46600e401e8ca31b0630e491f523381aa34d40698077017a02bc33f867d00d61abc3f6868d002a485e1b9841506f638128edc0bb015e19f40df81c523b5361e0c68165242e06dc37b87dd0d660f546c3521781aa0b7c1a68109035e19fc19f4d878d0e03540c3816505be0d341728d35021206bc274806b007a08846c3911aa25b19fc37187ef0dea438e19f81b69b570d5c1a182df069a03540c686871a4e36a403b80d3066a369c6d58165030a052c080812f0dca1b8c5848db10fba1fbc36d86f5021e12240db4dab81aa349c48f816703663314592874d825e14721a1c35701aa063405480bb0686223c693807723ce1b5c36e87ed0f921ae436580a31b5635c401e822b044e36dc6cf82c50e9a094c8718c969b570354693807706ae02a405d82b31b3e30e41628c9704a6364e01c90e2911f035405e80af0cfe19f444782211b2634b42ae821d1a46482c1128d430bee351492091ba9b270634110807723ce1b743e486cb1b2608743a84d93831a479c36e87c91b56364a869c5670be9364e10e822521a60a6483285f71ba2482c6c950e382d2021a869c6cb00ee063405150659baa482c6cb4dab831a479c36e87c90d9601dc644488f831a02ec447807723ce1b743e486cb044208743a8921f11e232246ba4751831a02ec6448d7886870d5c06a8687030e0d0c44780770d0e03540c3818d111e479c10e82210db61f7437280d302ca02ec3a8814d029613046c38d791bca08d40d692149b0f02ec90f88f11b1e35d40d6912d1b05223e06a80bb044208746c3475182ca03540c6867f0ea21f2436e86f923ce044c0db850709f612046a047518d6a223c3a84d87a0ca34b2447c6cb0d0e03540c3818d017602bc33e803f111e105c04e824d1b8a322614880a2911f00f405d8d890442223a3a8c68701aa061c0c280bb00d201ac110821d0ea23624447c8f11bb91d4602a80bd015e19fc33e8415082e361c04e90d286871a1c06a818702ca0634693807701a6479c36b86dd0db6) (ReplayFast.packedGroup 6 0xd3a6c9d151000a364c06a8343242644f40c686c70fde1b8c0a680d324ba341a871c14122a2001465080d50686484c89e818d0292438c05190fd250f06b4933cdc3052a384a87ec343242603540c680bd015e19fc33e81af069e0a5467e8dcd090213040878dc70dba10543e4837306fe1da41df83cf1b89438e002818d0cfe1b143f686f31a16438c8a64d0b8d921f7436d86c50fda1bcc8a88d93068603540c681af1c62355c68581b521fa479a685d151068602f405d80b5015e19fc33e8d150982343420a926706fe342a8a8c005194203541a19213227a063408481a9247a370c709829501461b1c3f7877122a203541a19213227a06340028ca11c26370c14a80a3017a02ec05a80af0cfe19f4701c41524ce0dfc7014141828a05048ee81ad194247741a781a90686484c33f9271250b0a5493fccfd1b9a49e62408beca4e347740d48d93068638c406a9213227a063405186c90fba1b6c681810f090237e28eec165000a32846c980d50686484c89e818d1b86384c6ad829502ce05a40518cd519461b1c61c90eb0fde360c12986910e224772002cca101aa0d0c909913d031a4944051800524d513d633f8b1d064633f46e6848109e949ae650834301aa02f405d80b5015e19fc33e9271082a499c1bf8d38800b49ac00280d50686484c89e818d1942494405186c70fde1c44371832324f2052a935c00501aa0d0c909913d031a328492880a30d921f7436d86c50fda1ddc3798d5107aa49ac8cc8dcca4fb35440b38cc8800b001406a8343242644f40c68ca124a2028c36387ef0e221b8c93e832302a249e6008800f047a094c1ea9278a4fb059406a8343242644f40c68ca124a2028c36287ed0d5e364c6a883d502d2326c61c8d75191300f4035400582ca03541a19213227a0634650925101461b1c3f787111b260ac40a2927d24fe4a14002803d23ee35d46498c8904794a1606a8343242644f40c68ca124a24a0e05186c50fda1abc940c3d500d549fe0b48d511a92070c12c823ca4fb05941a180d5017602d43148621039a30e4109917b0b02016c93dc5a303fd49e606a8343242644f40c68ca124a2028c36587c90e961b243ee87671b2602a405d80b50782159c93bc217058a0b7c1ab8340a4eb19fc58e8b13098249ce2408d0ca4e30d0c90980d524df1574936d1bb1a8949ae06a8343242634ac0c681ab19fa479c6d58335036949a633f84c112c949461499250a4cf1b243ee876706e600cc1e791150781499616f8210994302f433e80bb0bea159c1a180d5242644f40c680af19420f54931d233085949868cc92338cfe19f43bd877f0fba1d3c3b386cf0782028c1b9837b0526485e20a8dc6a0b344f46958293196f143482c4ca19b260d0c06a8ca11a6a38c46984ca1817a19f405d85f50ace0d0c65b818d194238440d481ad07aa34649308e349943328490b8d5a8ec742ec3b152179b260d0c7188d5699430f6405e867d017617d42b3867f242e13a40d6923d24660f046508762867f0cfc2185233800e004c91952179b260d0c90b8e0d24bf38c46fc521787b202f433e80bb0bea159c0c692170352497c930c0d324b1485e05e80af0cfe19f428684310ef61f743b392170781497e6c9834301aa06bc92ece311a05496e8c6877aa4b3120408790770785495e2e08404a4ab0a4c1918011002605442008242a48b0c8c57a5241890246228eec3432426370c06a913d017a02bc33f867d007a070c00a823f06e617048ee4d939b2617f291ece0d0356341a6c9cd93068548be1ac83231351364e65b86009ae348c41468dc2868703540c680bb015e1a1c33e923d068606a46b892411a4e35346d48db500ee364c1b68d9f06b21c94129824d1b3614646dbc3230a1a2bb26c9d2411a9a035469380771ae2063491e8db501461b143f687771b2617dc9178db6a48349046c9923d044208949228de4a483088411280d51b26494c03b85df248235c40c69242a4a734b4927c5f71a8549066b58d52a47317dc7084d719b260d0c0d48d71052e0a2c6ed85f7044a38426b8cd93068606a46d48293051a366c6cf85f7241636dc1158d709b270d0c0d48d931c3b387414c829b1b5138766dd82971c25364e1a181a9247a02ec057867d1b2636ec6b68e131c6e38746ea8251039e08746cb4e1d81aa351403b818d01461b1c3f787110dc602f405480af0cfe19f419181c5047a094c876814b029e00442608e25082a0dfc70e83cf2249364e1a181a9247a03546c98db51c1a35049208dcd064649046e681c501aa350403b818d017a02bc33f867d01461b1c36487ef0fba1c443b382430b82388420a837306fe15bc91c8e16a48302ec057867d04a2455e0e7821d1b1d364e1a181a9031a1a1c33f8d9306da455c927807701461b243ee8767248249546a68da91b5a494c6cf5255817608846bcc21d1af1494e1ac84c116c5493e06a924ca2af364c06a9157249b349c1108d2c9b2703540c680bd015e19fc33e8d930aba349c926913d2376028c20a86c922e60dcc1bf87dd1a721d9c91c524d81aa4926905821d1a45364e8ab8d931a9a08749244d93831a01dc05186c90fba1d9c8ab92410d961f243ce86c50fda1ae405d80af0cfa49342608dc7049a487c1298d93194d49360c6850d09e5492e33f8dc709823052920c0bd017602bc33f867d082a)))) (q (q (ReplayFast.packedGroup 6 0x19fc33e91288d9b00842fe80210d2e30f4709807703360a5405186cd22a30014659cda922a20d42366c6cd0f3e1f2c14a8cb2a48f0b7c1aa4c3d8d2e066c03b83230526028c36287ed0eee30f270bc0c5084130f61ea9247086124ee49d84148d2f001461e86972426370c155835506a20b7c182835719fa354406984810e4605145894697987a1a5c70b82a7053a499e6d492598442376a70bc697004230f470982e7000a385c70e828f05320d446cf915186ca369a70bc67d010609440e7824d04a6066c03b80a30d8a1fb435c8e169c270d3c7094697987a00840cd80771baa366c6e1829922a21a5c92c5151804237546cd829905ce020c33f867d017e454292cc6db000a0d5416f914f19fa46cc6e0524789d62c4a61ec2e7010619fc33e8c3d225302fc20a837324e130f60108c3d1c03484c1ea80770336494485d4c3d80420ccc70e867d05ce020c0cd807701461b143f686b9187a3804126825104a6073c70bc5fd243e385c82dc0390115385e64b821d19253806010807703360ccc70e80a30d9a1e7c3e58d9b196715bc2f34c3d810601dc002867d1baa09341288253039e365c894803d011632ca2ddc0a30d9a12fe3cf87cb0bcd12e671286290c4212fa173c0210982066c03b82e7050e028c36587c90e9612e46e385bb1c0a0aac15081488b7716ec33ac29f0bf916ee26085bb1c4912fe2c59177166112e614e85fc85cf13040108e25097212fc0cd8077000a38046e3829501461b1c36486cb0fde1f743e487110db61d2c17385bf1c0a0d5416f92588b7f0c8c28c92471abd0b9e0028dad05ce3814430835085cf36b40e28295187a066c03b8675064608f412183450bb616fc1734e018cfa02047004861844237c41b28ddc8b77066c14a85ba804319fc33e802110c2020c212841506e60dfc70b83cf24ce19f42fa8567085a416c935486180422184933c2a3055a485e6f282211b692186010921710c237349339289831e359a933c67d0bea159c0108e21000a4a14706835524ce4a1e1bd926aa50b19f42fa856700ee0a4c05186c70d921fbc3ee86e30e221d9c92a926b87aa0f02430c67d004202044305217804202cc90b8e0d21fa3734942926b22814a16002835107aa008403b90bb0512379493ac3651bf1499e16f80770ece1da43ee87c90d921b7405182911b6a496618291e70685485e01083d5016601dc0cc90fd1b9a455e14990bb814642ec36250fd8cfa2186174825122ae36d2010c021055a0a8c14380bf0162130433f867d22a205268a68ddc80430084002867f0cfa43f42fa814901061054013837f0182108406286010b560f5457e41498cfa43f42fa8021029213040028e0506a2485c89285191abe143443052178c0237742bc914d844236b2892d08d06ca441a87ec02102921304212926724e9380617490fc829319fc33e914d052649648a68293224a13040cd802100ee19f41a180d301461b1436386c90fda1fbc3ee87770dc61c443b3814b242e02cc05c80ad07aa38040a4823ca29b130433f867d23ba45340418425004e105293fcca7050248be12b922ea24b0194010867f0cfa4534149912524b3020c2129151882a0dcc8a85125833601dc33e80a30d8a1b243f687dd0eee1d9c89292178bea159c8dac3d5086213ac1e1512580ee13040cd80a30d921f743b386c70fde1c4437186c50fda1abc03280b3015a0f54700823d0292052c88ac00300d538060df8013038a0f0488a8dac82930594129841d013e016420c4021828e05140a48e010042449415791b51c19449668a8005236a38341aa835105be0d5c3918d669277009c060402180ee19fc33e80210106109420a837312760a1c892493b8cfa0084041867f084a10541bf842106e6009c92e8e010292051c00285f50182159c06280930c0216ac49d9216a4af09544f7521799fa0f5492c4021804213047008149028a00141a18e05055e0d541a882df06ae1c8c6af4021898219fc33e832324ae00940108027016e02e412892169c0305240a38e01236a3834157926ba36637e28dac0770cfa0c8c6e6808105d20aa492e82511b6a38840df81cf052e363c01e80a30d8e1fbc34891b49c03130403292571c0219fc33e92670106109420a837324d649c61439150a4d719f42609267010619fc212841506fe10841b98065000a03042fa80c5012618042d5893b828a0f548a8823b1275499e70282af24cd380603280050cfe19f49358083084a497420a8dc306fe0abc8d9842101820314700526b9b8e38141539267a36637c292ec0810cfa0aa412880330cfe109420a52578646453626080050cfe19f48a691dd8cfa371c04082e9055243f28a6c083084a1054019837306fe10848a6915180ee44961ea9124a29b19f4143828d018209440628dbca1fb09446d681cf043a3622871c67f24fd36ae003806a9b2738c46e04d0ba4263702650c67f06462c72367c6cf01450d0e68a84c11a190506928926681ab495492b400581aa0d0c909913d031a32840028d451a5649ac14a80a2800b19fc0a08b1d02824544002818d1b26342c0d6914d1b56341a685d151194203541a19213227a06340d7834f1a16028c14a90fd01a633f2685cd0b1b274544650814323ba06b487e9270828305048a88005194203541a19213227a06348718d9301464a1c33f81af250a) (q (ReplayFast.packedGroup 6 0x544008800f24d608f42b3825324ed324e9098c931b9938063b28013004200147009271241b48346f552718cfe49e46834e019c02004a906c06705fa481c017811c8ecb109c3b291e78332066c70649ed8a1a14644f647658eca004c9098dc11bd600846504765884a109c009829f2426019c03b8765014617bc2fb8213039a479c1498e110456360a8f3cdd1045635d258ccd5b052635423b2c76500260f5414f806709ea159c10b82fd1ab6359c678848125511d960099213004201dc28c8765014627b42868e0d052637324f6c67f18191d9600983d5053e019c36286c90fda1f743bb86db09ea159c10b82df05fa46648f38d1489eb1b243ee87670d8e1fbc371928724d64a7c7024013802613d4150800506a2008433f88a72249004e27a800505420d441b28013031e355a009c01309ea0d3c150800506a20d943b28da6913f14346064765800a13d4150835106ca0d5c03b829901461b1410e87ed1aae35fc379920d0369004e213801303364a22009c4f5054200141a883651b4e109c27a82a1000a0d441b28df909ea109405982a1000a0d441b2807700260a4444f8df106f61d94943489f8cfa15b42fb82bf049a37423b2c02100ee1d92009c3d5000a0a841aa82df01461b1436487ed0fba1ddc3b38703113e49ac009820a913f177c2b691991ad522767098da90cfe18a4310867d0ade162c44e889f18262c64060829d1b860ae411c89eca4d305a493444f5a4e236a427a80050cfe14140108077084e108c7098e050ade0dec3b29286a5571fbc3b8527189ea001433f92710a094a96040829d018147de1ea91f6a4e3066427a8077084e38749385115a22a0542950c2c1018113d6010867f0c52188427a87510b164a846d492391c254a8627a87511c3a01dc0cc9128992f366c90f8c96a3ef0efc1e1837306f641748bb8e2489eb008433f86290c4213d46d491f71c26162c91cc56f182947de0108077084a38141bd8765250e15b491c47658eca43f63f78771080533d6651921f1b8513d61ea82b100ee06649528e1d01461b1436387ed0fde1abc37192ab09ea02e4010813f000a1a1c316862125420474187812100d6061401e91f689eb01dc0cc80a30d961f243ce80bf0166008427a90fd2416120467a821d19f14aae36487dd0ece1b143f686af253b0f5494e52a98d8e1b243f787dd0dc61d9c94f83bea54b10940cc8077254a028c14982971b364a9e90f841ca54b10941ea8021000a01a433f86c70d921fbc3ee86e30ece4a7c1df926b0bee346495183fb1731346668c856d1b6a120467c4d199c6a120468c52a3817218b431092a1023a04a418752a1833202fc05980770cfa00bc06580d704a205440a6832324f94a7e0cc802100ee00441bd8151064647720a1c0a3228a043a010c0210cfe00140a18504a53b01ac00383bea5370ab41745297827e063c8d48d5b248f0c141aa5065818a4a42174c67d0bea159c174505d8cfe19f4659c08308290ba682e83c28287008421385fd05d200842118cb3028638147188df0828741941748021084e384c0a1867d22a31704599506580ee0ba401084271c26050c14a814724e132ce17480210286108c05f800520ca32cc702835106ca37c2659c021084e1884314858b05d2384c05f80050cfa1704597856f196541961748021084e384c0a18295084602fc03b8005028e028c36487dd0ece1c0c8a881c50ade4a1c10592471c09050e0108427028617f26c9c28f0532367a0a1c2e90286484c6c98dc282870ba401084271c26108c05f80b300ee001494b92990286487c6cd829920ca469c35141438286063c6475299810a107294bc67d1b8e381412682bf06a1050e1748021084e384c2118c9b192e0a640a1529585ca4a4e2e08a92a523019c14f80c081ab1b8c388877101a946f615691bca51f0f7c215528d810619fc33e8e17882a0dfc013829f1c2e0302579c35915e51d4631486210cfa1d4206ac19900ee03528ded1bd0be91d46151875085d30ba4149928c85d30ba414d928d8332008403b92718146324e36287ed0eee19fc6495133800a4562649c3d5067d050e040867d053a482c90f824d04a2094c0df807701461b1c3f786910d8a1fb435c8c93007a08746d68c9706f6050a649c6c70fde1a4436287ed0d7201dc6c48c9306f600e40a1c143010d41962b7928685d300849388dd501020ba46dd91331baa02041748dbb043a4192945c28d052e367a938c67f000a0b9a34bc67f05cf109c282402180420b9c34b8c3d1c1a497e938925e987b01dc0cc83d51c6e0a5485d469785ce1a5c6e6808305d236d461e8083053a43f293ac56f165d487e14e921e8d2f00841738e210d2e383493a925f9b6a497c2fe527585ce49c661e8005054249d41a8469780420b9c71b807703320a6c05186c70fde1b8c38887710d2e484c06a8dcc8d2f00841738e3700ee066414d80a30d8e1fbc3888db50d2e37342e08323038a090a34bc2e71b6a008471b807703320a6c0518697187b08846f2469781021b143f686b905ce01dc33e829d243e0934655825320b5050e0a1801485cf008403b819b0d2e0b9c61e8e13052a44a605186c50fda1ddc1ea842c987b066c03b83230cea0a4c05186cb0f921d2c033834505be1b342b382168d9b028c36487dd0ece1b143f6877723690b9e17386cd0106) (ReplayFast.packedGroup 6 0x37542b78d9aa0b31884314858b24a2380c03c86cc9c07366c67e8d1985ca2b8261ec3d5002615746a2829b187a484c89e91bb0846453a61ec0131a8a157433f86290c42162c693856f1a3246ec2118c3d182934660099248987b004c6a28d270ade1884314858b05362c2c6a088b50d99100600980050d0e19fc15184011a6a01fc88981630046036487e801323c634d48e18425084e3814706837b1c051006200914707aa1d4489980131616484c033800525224234160815f1a82416468f44018026109c21284010cfe30f469d8e2121ee49e46864c3d987a484c0098427161602e405982a3000a19fc68c90f702c600bc06582130ace4a1c415876905261f246e68cfd0dba48d268ccc3d2426004c2138b0b1a560a4c4304c3d8026109c585842501660a8c002867f187a36b46098d3b1c420a5c03c9114987b004c2138b0b01660a8c002867f0cfa30f487b8163005e094468c829322ab0a5c6cd4d1986f601ec1ea882b01461b243ee85f70ece34641df4c3d8026109c5858d27052e20ac2b6924e88030a8c00980050d0e19fc61e8d3500fe444c0b1802301b243f400991e31a6a470c2ae8425084e38142008e0ca28301fc88981630046036487ed0fd018130f68a08c3d052601e400983d52266453e58590baa283004c2138b0b084a02cc61e829300f2028c36487dd0db6004c002867f10c234ec71090f702c634340659234a22b43dc0b18d0d019638c61729240987b0a8c00980050d0e19fc61e92131a5601fc889816301b238c494890fd818a062a718c0131a5643dc67e867f00fe00140b180d9199200ec2ae8425084e304c6e684018802380e1ea84811b2701ac1df8d0ba24e1aba5f4c013000a19fc33e8d351b8601fc5f44c3d8ea20a8c00980b3084a109c61e8c1316160a5c4304c3d8026001433f867d1a4e2fa46cd4c138026001433f867d1a76371c5f4d15502c52c2e0ce81a11a2a43dc6a0486180f644a2415c07b0d464a1a3a4cda91c2619fc31486210cfa162c2b78c128d670d6457544f58e921aca010d18b1b75004e00985fd10c20f5400980210cfe19f427a82af0bea18042d58b9889eb004c430889b000a19fc41584f4913719f48de44f587aa004c03b84f52462028c36286c70fda1fbc35786e311362c2c19182211b512c2e01080772229226e03b80132462028c36387ef0dc61b143f686af046a008490a911489eb004c44d84f525160a2c6d444f59136218403b867d0146342c92e82a921a613d244dc0131bb636f492e8c3c90c3004c2fe8861017e0014213889b23ce491c8a0489b884a109c4309213017e0f540098021000a19fc33e889b06a20d541ab82df05ee0c146c98e03051237645f4823b1615380e1ea801300ee028c36487dd0ece1b6c9388dd91bf2380c9394dd99bca120467f4d939b9a371c67e837b229e120436f876d077d226e1ea801300ee226c21288612426004c01080771b8636f46e3828d09e5218600988610bf935e670e8d930d352186009842710c2066c90b4861884e004c90b80131af208d443088a1a36e0a446cf48619af2001405f88a106a20d5c21283d5002601dc05186c90fba1d9c6ec8e0310c236b2701c07701461b1c3f7877100420dec2048725047248326ecc0bf1bba0dec1df8dd9090246cc67f4d79817e2284059801300ee19f47008251039e380c6bc828b236135e605f80131af1380e33e80bf016600141a883571c0209341298725017e35e66bc8d9e9c0336f4685c2211b35228621280131142499c61ec013004201dc94591dd09e7028c1bd84f291430f540098077113748c485d485fa546372a279d0fd0d8d004e009829f000a13cc0cc9296905714148f347658a1a226a279c4f31a16004c002829f06a21d94010867f0cfa483489282bf114208e441544f38eca004c909802100ee0014279885f0282028c36387ef0ee230f46e18e13080e4a347024c3d8026484c002867f0a0a30f46e6485f87aa004c14f92130bee44cc706802100d219fc33e8dcd250a0c8c42f8e2089e71d94009829f2426019c01080770cfe19f4700814101461b1c3f7877109e6370c70984071c0a020c70144f38d961f243ce8013242600842794e01804238047188d5aa28f01f4041841c9c6313a44f64e0180260a7c3b2867d0bea159c2fb921309d20f54010807700d219fc33e85191c022c646a880a3064613d442fc85f15ee10541cc83f69c0319fc2869199113648ca387c70f03751d963b28013000a0a7c1aa830506a20d5c19992971c62008403b867f1c020d3c8a3925f0846342c14a80a30d8a1b1c3f687ef0de61dc427d8507080e06ec6af5271877e00441bd81151a19342e0098e311a15451e01091470cfe2fb2700c765002638c42138df90eca004c002829f06aa0c142138333252e484c01080770cfe19f46498e010146483411d8c16a41b19fc58e4e01884a1d940098005053e0d541828333252e1b243ee86db1c02343406992349c031b1c3f78771004201dc9384c938a3219fc6a88cfd0a1a12045f244f38cfe2c7427983230a1a35423b2c013000a1d940cc8197241a341a3b2c01324261d940a0802100ee028c70086c70fde1dc46498e0d08463814938c37b0805324e00992130eca050403b80a30d961f243a586c90fba1d9c36387ef0e221b8c70080ad053e019c0108c930646))) (q (ReplayFast.packedGroup 6 0xaac1aa830505be0d441ab92132282004c3518427069d10560108e0108030084002867f0cfa1b54041840102c600c420a80bf08460d441aa835705be1a8a36ac021000a19fc33e840100fe058c0179153080243dc010872300260d3a2aec7c90da9004e0a480130aba469c2e091aa8e470084002867f055e0d441aa835705be0b9c351c67f00fe00140b180cb2226059487b81490d461c8c0cf8d668d4733c40ca8d14846f109c3a84149846e05246668021046e052400282ab06aa0c1416f835106ae484c041867f0d46444c0b18cf9228205940658425228a0a541a746a3800a00846f38149846e020c002867f0cfa052420081630062105405f84251af21a8a11bc021114200141558355060a0bdc9098e17046e0014010835500d22d6211bc021000a0d44009855d236634ac144823b046e34b45869125057e20a2586cd1f19da109c5868d409c2f228470b8cf98cfe01fc0028163019600bc889816500420aac1aa830505be0d441ab921300ce451403c911d014633e46784e1780422284700c0051bcf0aac1aa82f7002634c25f4d1cf24560d9418948a18042001433f862d0c4219f45f4828706a20d541ab82df1bce01fc87b911302c60c4c0b2802f01960d9412888a12289379e0108005050e0d440098d270516474c6964be9802615740a4802108021a8c15382af11260d3c70085c122991a8e33f807f000a058c065802f2226059487b80210cfa0d441aa825106ae0b7c8a2807901461b1436487ed0fba1bcc36d81b5021a33c2200c6a30293008400980050c5a1884150835106aa0d948f083128043004c002867f0cfa008469a91e300fe058c01780310292381420a80bf084a108c5f482510282383403c819f22510526009802123c634d433f807f000a058c0658023005e10042ae807b029236a49098dc3187a170470982ad1a72067c7068d71884e226a69cc0a319f31b243ee86db24ca04320a4c40124b200862008149004233362fe86cd884a226a010c40102921b3433e867f0106001435181630062008420a486189022b2a366c013000a109482e8031219e49320a4c1490802004c2ae86cd242646cc87b8893236246cc33f807f000a058c06c925110c2371c66d807900764a0a430d25100f6028c36287ed0de61abc009855d0cfe01fc002816301b2444c0b288610b8235b4664c3590369304e8998d1a912737746de85c11bcd1b360a484010d461b340108d388d9b10040a48e1d0d4619fc03f800502c6032c01790f70d9a14140a48e1d08021a8c03f90f70cfe00140b1802f01961b3444980a30d921f7436d8cf90292100470e86a321ee19fc03f800502c6032c1108c1291271884314858b00f638946868e2122ee12044494c139bba446c67f8dd900f64622366c67d017e094460946a3802649320a4c6a30802226c35186cd1a72100466482a9199a052269cc013000a19fc2828b0a999b0dec03d928b0cfe01fc0028163019643dc05186c70d921fbc3ee86910db638046668cf999f2461c0874ccd8cfe01fc002816301b2032c0e28015007608846664cc98cfe001433e85f50ace14149458013161620ac0a446cd8d46004c69d8401002634b4002867f0a0a004c03d828d161644a2351c401017e19f4059867f000a1a8c0b1802f04a230f406c8013084e2c2c05c86cd0426159c82c4c3da46235c46de4861999200ec94046cd88020524200928b0026109c58588608d47004c2138b0b1a5a34ec14688608803004c2ae80050cfe19f420086a31a6a478c709807f02c6470c01886cd00f20a542e08e05082a108c70683d5033e43d2366c6a317d20a746e146a38802001433f867d0d9a1a8c909829f228246cc0418e168d471b34002867f0a0a188420086290b1638743668013000a19fc33e8b0b187a020c20a803106e60dfc8678d391a8a45cc1e783c1116a1a8a61ec40100262c2c70e86cd0aba001433f862d0c4246d403f90f702c6450418b80cb053a380c88a807901461b243ee87670db647dc61e8481227d46d60098d451a4e34ec2b7882aa2831a1c33f9140a367004c937519580f246228a2ccfd0e463542701c6210c52162c6ea8e02a1c70b943474c1380261574609807901461b243ee86db187a17046d6918b1a1930f668d918b1b75304e05f80b31826366c67e807b05ca028c8a291948d9b02fc05c80b30802004c2ae80050cfe19f461e90f702c600bc06c825124a2008410985670d9a108c8d8905987aa02fc059882b1826336c03c803b21e91b362008c3d21ee008405c867f016600140b1802f017e084c90382df0ace19f4128925107aa004c58590e300262c2c05f867d016619fc0028c3d02c600bc1289251019643dc366807901461b1436487ed0fba1ddc3b386db236a043468a46cd817e19f4059867f000a30f40b1802f04a249440098b0b21ee373467e8481112e1b32010c0bf0cfa02cc33f800502c600bc12880cb21ee004c2ae862d0c420c5c82c8423004246c60ce8d1b1a1a44ce2e08cfc80434944009855d2266375403c80a30d921f7436d80210ade346c8c5c2e5021944ce31086290b1620ac6d68d199a32343282cd0f70c5a188418b80bf0cfa02cc33f800502c600bc128925107aa004c585911520b2438e87180792175445631086290b1638dc6da8d150ade346282cd25120b2375403c91289bab) (q (ReplayFast.packedGroup 6 0x12e405480bd0bea1d944b089148ecb009400e800512c2318225cc6870cfa0204154824d04a2073c1428025000a12e421380c10186245463044b98d0e0db433f8765122a146425c8d4d10be36d225cc68706da18b431084b9062e13d42608976897325dc2608125097125de10d8d8e922b00148c98c588ecb19fc6a98de50982146444f434380260d0c3b28dad1bba0014638867d017a02ec2fa80a9016a1a1c1b68d5f122a2a441118e228ecb19f41a180bd017617d405480b500261a1c316862106da28f40d58317083a1d941918977000a31646308c5118920d641728a82952301344934a3d8d0e004c1b686b310c225de02689618c02249e2d580708687004c1a18dc706463774343836d1abe0d6457a49159b8e3774343927e9143049418b48618d0e0a040c388610646228448a84c11ace48bc65549158cfe2bac4d8835904ae323a450c67f1aa632746f2816909822452430c67f1b7a326c6a88dcd02d20d6426089268d67001433f8c5d18c2314427f83230d650d0e1a18d9b0646004c6cf86870cfe0db46a6835915d613041738db489731a1c3168621061e0da427a4343802612e494586870cfe0db420e82e70186066403b88610646071405186c70fde1b8c388823d04a6459c4508165029e052c06983429143030c343889da2c6459a430c5190cfe36f46a88dcd10bf0d64260850d16b912e60028c5d064619fc17386d4802719f400980af0176063425c8d351a76349c03d829710be1c8c905921f049a348c64582530291217e69382b124a6217c905821f1a45217e69d80bb017a19f42fa856700f6349c0c68d2b038a0a5c0028c4d01461b2469887dd0e06049410582e519d920a60ef80348f3b001434384ff18f231446508c5d243e061c9348c408ecb02a405a80050cfe317402684fb00e21d26257851c8dab1464002867f09fe31e462884f18a1a2c5225cc0770026063405e87511c3a12e47028da91c26476c1bd84f11a0e034c36a85c11b8633d49058d830086448a36ac6211b5202f43a88e130ade001463486290b161a1c33e8749165e05144bb8deb02560612278cda9017a1d44709856f0c4218a42c586870cfe042491e8d5b09821d242e08dc319ea487c0b4818712c112e63108013017a1d44314858b0c5a12e46d68e2522ee13c418b8d1889e306ac6af85191c42143461144b9802602f43a88e1d0c4218a42c58077031a18b42788317083a021490f86d509721d9406a8c968ecb0b943ce832319f912e633e84b906464a4a36ac6210c52162c03b8005190236ec68d922505ca034c54891890ada0ef471c8a850d470fbc20c44f1802602f43a88e1d00ee1a1c316862103561a8c3b284f124160494187836b09ea13046c78d67243e1b5465544f189e2373236ac04322d91a8e31086290b16001433f8c59190213fc91c4013a54e004a0a4c043028f45a404540138c52188433e801302921c8c0cc8e051b52370c70985c10b161d242b78147165d05260a48d35046e2c2a0a4c23723cd004e35181490e4600140098c691c0a384c2e08749098238346f581310e29004e31081490c52162c35187230c5a004c18b83230daa36b46868e2522ee0b9454846d58d460524391862d0c42004c18b8021227a1d9436a91588f3b19f41728d1b182649d236ac3230daa1e7441480d51b7520a61728d1b182615bc91f479d815a02e431086290b1619f45498a910b8236ec2b6841d083238e4026905e8dab001433e8c5918924a5464046a3829218b43108013062e380c6e144b98c5218842c58dd515c10526316862100260c5c0a48d351a4e33b4172823710c235020a4c013029218b43108317004244f433f8751046e12e47028da91c1a341c24084c1158608242f78be6897308dc191920d068612e40698dad1c62388225cc4c1068636d406990e2829318b431083171b86371c6cd8cfd05ca33f433f82371b9a12042608ac28027052400987230daa1884314858b0d46031c343867d097238146d48e13113a15bc2e08b2f028a458c4bb44b9864612e433f85050ecb0c8c33e91510d2e38da391d26d03611b560a480130d461b540928df08dab18840098629227a0524351858b004219f436a8da91c2615bc2e08749165e05148b289768dab0c8c06a80ad1b7635b40e280a30d8e1fbc3718711047a094c876814b019e047c67440d5a1e20352351c0050c52188433e8c5918d231c464083230b82162c93a40138ea2008400946978646130490644f18c5218842c58dd5249505260a4913d1b8e0084051800518ba1b243ee876706f637541e083d1024e372a0a4c2a3000a31740638d2b1b8e0194010867f1aa2004c34b80c10a32373426087648043008414982911b5100868aa8dc28027109c89e80a30d8a1fb43bb80130042052468f8d41082b14342174401898237e20a4c0a30d8e1fbc38886e30d8a1fb43bb8427015a0a8c16285f704a605241918d5b1c1a38441a7c3d32331052611e800f038a05446d684c11b69008621380050d0e0dac51e800500420014191812509fe4832010c12518d1004e36587c90f3a1b1c3f786e31b86371c6958dcd1aa2130428684f108ee217a002c0050042052420082ab06a20d541ab82df060a004c1a791a90d46108c8a0434f8026333420040138042100400282ab06aa0bdc1a8868706e210540108401000a) (ReplayFast.packedGroup 6 0x84c05e802f02c5052633e870a81ab0014632402180260354702800518d201fc343867f0cfa008490f829d04a200bc0b0818b025637aa010c00518d21acc03180c700e20f1c03d8d5b027e478c0c8802101461b143f687771bd6001463481311c120506288842a81ab004c87b862d0c420c5c06a86b302923874063806300fe1a1c33f867d00e20f1c0a0921f053a09440178161031604ac2788df08283004c87b862d0c420c5c06a81491c3a050436386290c5a077c2fc8063018e1acc03890f700fe18a431583f107de04dc1c480d900691ace02786b28d8f035406380510bf2418420c46b380fe1a1c33f91fa8283035409586b3018e018c0a046a38d4617e2359c6870316444c0c6813f040643dc03f86870cfe062c0b080cb0d6636b46af8d0d19b6329c172817112191ace03d8c1301461b243ee86db021a0b946cd85c11b750526953814889e301ec2784149802643dc3168621062e00840a4469780e218661f68418846f1c3c086414981aa031c151814900f2018c09f841d009a01c41e38237229d13c6681819d2175052687b8dc71b36469c67e807b05ca028c36487dd0db61c0c086867d0196003c867820b017a434a06ac13f040643dc03f800518b231c46288c49052e01ec0c982e5011a32042e08c5d2392482c90f825318aa0524620408d80f6001433e82a301461b243ee8703011a082c0df81c504a23172046c0050bee15b463e40138026484c0468d3b0e460dec06a9213227a34d468f81931a560a4c69680a30d921f7436d87670d8a1fb43798359055a001462680670c5a188430c81cd09e2084410983110ace06ec09383c1078a123c69f46199a5a484c695913d1a46095439244f1855a00146268067039a0844095812505be471a06ac08d1a76004c909872306f60ab469a8d2b052644f42fb8d4307a6347c33e819301461b1436487ed0fba1ddc3b383c10ace17d421391991a81023606a8e050026484c89e808d0bfa356c0c79213187a028c36387ef0ee20dec44d84271c1a130420140d58d0e02341b68013242603546ee8d5f1b8e0d6492244b9839a07fa19fc11901d1035604680d50bf9090605480ad0a090356009808d0d0e0db4120921300ce226c056842710c2013406a86008483484c0028c610d6635c425c408d811a004c278800518d2031c033841d028317e402680d58d4601c2046c08d000a31c4063801309e2484c6e3819902820a7c89e85f901460354063829f0d8e1b2c3f787c90e221d2c8ec8619247503569098dc7000a31c403381bf0386084c6c48051124d02360099213227a023427880d50332050419f85f901460c8c063829f00ce1b1c36587ef0f921c443a58619058a094c12091d9037e070c109892700a217046cb46198646031c0cc829f00ce0d5c15f8d8724ee0b7c493801d240d0cfe9098141018e19fc05186c50fda1ddc19f921300ce0f1c1e4807100a6371206ac199242605040028c8101aa3172278c08d00260a7c33e84270bea17dc2b386191c0a13c47084619802602342fb9213227a19fc0cc86191b8e388c14983d3198918660cc8013053e19f404684270bea159c2fb85df242644f411e80c70d2e0b142df829304a6066405186c50fda1ddc30c842d07a635aa30cc3230526066430c80a30d8a1b1c3f687ef0eee1b8c38891d9001e052c0d9842e8d2f004c909913d0cfa0a7c04684270bee17d42b38199047a0d5c2df86198526031c0cc806701461b1c36486cb0fde1f743e486e30e221d9c3a592551b0e0b7c903801d00e20f1c1e045bfa4263744278c3d306f60d3e3b183c0847b001462e8c7d05260dec1e9915e811b02344b08e04811b004c909808d1c4216fc6e3408da3ce004c14f9213227a02343ce80c72426019c11e85f900a207344938212847b146492884f1047a38dc6e683230b82070c1a0d1a1048508f628c867f09821a5c44f8d50811b479c009829f242644f404680c7068208f416282530bee186405186c70fde1c4437186c50fda1ddc6fc84c10daa35441a78dd08c33484c1a091e701461b143f687770c311b5619191d9001e054230cc6191c6a0f4c2164619a426130427a82fd241a0c8c649423da42608f41a0c293163224546e6423d8d0e0dac1a080c723ce484c89e85f7057e18a430c855f01461b2c3e4874b0d921f743b386c70fde1c4437186c50fda1ddc28c921309e208f414f921300ce373471a832324aa49dc2b383d3078108f633f84c10daa0c8c0e1823d03d22c5a36ac67f1aa2374428691990b3e3022278c67f1aea363c6a48323098213c21a0c067063247ca046c00518ba0c8c36a4013811a34ec0098d35251634b4343836d1a3e17f469a8d2700f6064c05186cb0f921d2c1ac867d0e4a094c1a08d2b0687020482643418446350c0028c4d00c606c411c82570682322c10480c315222bc2046c343002638142fe808d12c127b615485f492ef018c0288070811b109c6ed8d5b031e36a4145800518d2018c03b867d01461b143f686b922b202ec05485f50c022a444938ca3006e01440b4808d0eca46424b0cd5b1c1a245626089ec90bf141c0dd476581021a1c33e912f04990d0e00983430bf912e6002867d1902317462885c106462bca1a1c343055219f40408251039e004c25c8dad1bba086c6c444b9802619f41a18081055209440e78025003a))))) (q (q (q (ReplayFast.packedGroup 6 0x19be31f866e8e2301fc820415d80fe05720adc07f02b5058603f816089b319fc26c402187fe00820a4c08102911c3e32990928e170144831470380ce40d2371c00519011b860028c788dbb001463a46db800a31c236bc00518d91b560028c608d97001462e46c9800a3162362c00518a91ace0028c508d470014624469b800a310234bc00518991a4e0028c688c33001463e45e580ee033c0b3814a89eb14ec01a440184ce0e2639782e98f9e1c7a11ec32b04f906c61ac82b681471ddc2174021802618b4310802121ee2fa2010c01300420d3491b80a30362004c150802123de19fc33e8c1700260d540d684008147004c01091ef1a62008400980a323de0d346e082bf0cfe483411c89f08147004c1508355035a47bc200402180260a84316862100420c4c0d48351246e028c010841d018e004c310862d0626441c343889d018e01f4026862d0c5218ac13b807103be046401a83990711058e3a7877481470354010d2a700260a841b28351015202d405792290c5a18a43158021083a013447880710256077c074803507321062010c2df0042004c150836506a202a491491a900f6001462c8c5d052207141628253234500869538020811b1fb4370402180260a841b28351245246a40578021035a02f404685c10ea21a6a046c6870cfe34ac6a88dcd098204c409585171b96061493e850b12b900860028c5918ba0a442e0808d1901004e01080d500261acc031802121ee028c0548071083a470430c81368147004c3598063004243dc03f86870cfe444c0b180d9031604dc061869680430084009813f000a08f49098c3d0146478c6348e051ab60644095807b19aa03340988e090daa004c09f91e31ab600847028191242630f4351911281471a1c010836d002643dc00280a318e237746af8d0d02560d640988e1f05d2069c710851708f2142c5aa42e99c3e43dc6868cdb019a357c8d5911302ca06d437b87dd0db6043c23c87151c41028e010823d242630f4343836d0026028c095813105d2067427a80bb034e179465e8d631ace033423c86c68bcb145c0ce85e506b201ec03f867f0d261b5c0b045e59bc217946f2469380ce00bc065821105be1a4c08644f5802600849098c3d05d2067403f867f02c6032c27a86c50d8f043c349c6dd0f921b2c34946c59ac611e438a8d6689eb004c889816500421a1c1b69213187a028c174819d00f613d41ac911889eb004c34391130316030c33f807f02c6032c017807b0042484c61e90f71bc213d444987930e2a379227ac067055a0304108842705be37648c442e980f600849098c3d05d2004a051c07b21ee00146308c4918a206741ac86c7188a033437181a718f2028c36286c90fda1f7437986db0376043408782df09d613d2371c07b22261b5e0b291188d8f001462e8c610d0e4704620828104ae272211ec021002604fc002823d23c631a47028da91ab6376c0c8812b00f60a2c66a80cd0262382436391130dab069c706847902851b1e7048d5b1b520a2c0c886a382ca13c603d80a30a224484362423d802643dc0108005047a31c46d68ddd2356357c686812b05ca0d6466d815f02621b5c70f87ed0de614440dd423d80260084945807b047a04c4174819d09e202a435180a289e3004c010823d025604c4359806300e20f1c945807b05d2067434986c50d921fb43ee87770db61a8c0d386c702ca13c40668cdf19c2142421546c7833a01fc33f8161234a032c172810f1b6211e46da46a380fe19fc889816302ca032c278469380f6028a278c19d0d8a1b243f687dd0de61b6c08682e51b3e33246a642e9a1ee33c467f819306b2028c36287ed0de606ec0da8d110a16059468a81a7222508f603d928b21ee01fc002867f18b231846248c5105ca06741ac80a30d8a1b243f687dd0de61b6c0af8c4501b247fc0b0415f819a0432010c0210026057c7028deb027e478c0028c690d66019c063812b19aa03340988e0900e20f1c6ad81912426370c288823d0406481c2e0802f1c26433c05e81a71c1a120494d423d85be043436b87ed1875057e010829f2426019c00990f7027e1a1c316862105d20dac188815f040647cc9038217050608f400e802f0ace031403890cf078e02f40c681a71be201fc03d8d5724c237e2174c0130042019c1749207005e433c0d390f7027e080c11e801d015204c40c680bd053e085c2b3851909e2357c6868e1f1c421796285847917e913c603d806700e20f1c909807f24c508f60109213002600146388c5d047a170464042e98042484c00990f705be13c409582e92356371c6868cdb0526033408686dd0f921b2c87b92131b8e01e48d580a28b7f15245f742e9804213c406380130d66019c03886a309e2004c359802100ce031c098851d063204ac03883c705be04fc33f84fb16160ba433f801321ee13c4010813109f617dc18e921305262c6467e8dd11b9637342df850b08f2165c5f942e9a1ee01ec14f815f0d261b1c05e82e9013a01ec2f246c7813a444a349d0f70d0e062c88980bd05d217968a591a485d319fc28e84fb19e2344468a850b08ee0ba2278c2df0042484c00990f7000a31c46288c4918ba01ec0c98293047a32042e0831902be094c2f287c70f9a1f743a786db0e321a4a11ec00518a2064c03d829f2426019c03f867f0cfa17dc11e85670bea) (q (ReplayFast.packedGroup 6 0x38e2825c5db04721fc4820d1830649076e0ed81dd0c6940d603c828923c938e60e682129c6f01ec89c4e35834a056a718c3df2029389614e826b039e0922711d0470cbd154e29185529c4318dc901903c9c3f13042014e1d8b82101270bc2a10695384692d842c8ffb01243fe4e0d819a034c7744e0981ca4332702c05f0ab607fa701c05f0069380632b86349bf315ac1e04df18346037c08e4de78322452c0894de5834a0a9c1a54de1a11e1d526eec09d0315376e15083549bb314842a74dd5886e122422f4dd18caa16bc3364dcd81b2056a6e5c3a508e9371e317907e9b8b111c3564dc3888e11ba6e0c4a31b3d36f633f868a9b7718fc82b4db58c521a2a6d8c66b0c46157a6d6c7890f3936a626d85129b3f111c2384d9b8bb233c26cbc7830f561534307845c9b1f111c2394d898cfa1a2a6c3c5b120fd360e2238d75876211ca6b8c5db0fe21ef42e34d6d875611d26b5c7930f82172238dc7bd0e35359e1d885629ac71d0484791de9abf13a42694d51891a354422f4d5b8a5e17426abc41309a1354e29980349aa31e243f486609a9b1e543c2845e9a93176c2e44d41854e0d4269fc7e10cc134e608284729a6b14cc298803499d3138c6744d31892e430c22e4d2d888e1342691c2b92541335626e8cd49a3f1a941ae4d1b820211c20bdc0f302f5346639082669a2b12346764d11825e0612686c6850c061982685c52f0abd341e3f882cb23060ca2681d2030cb933fe15f85fc99fb0b2c1944cf9894e424267ac1cf049533c603d807919b533b6901866099d301dc03a8ce1836605e266fc74b0f2a1f8c3304cdb8a46172266ac439098d333615391ca998b006c0fc4cbd8ae21ee437f434586460d12655d1811965328e02d81fe994312048ad907702293276020808702be44dc35c408782e2021a64bc64103fd324e29a85d0808b01140a34c8f807e0f3c1e08d0b00d51c460d180df02b5132e2658710991715ac2f14c81895e146a63ec08715e606da63cc0c718eb014c8304c71833a462a360c291038a1b02636c15b221e039c2684c6980a20fc403844f58a7a13d21a0c07905260c8c1a04c6584f206048d74c618712098a62ec0650352030262cc3670d1531561f3806b18a328f435b4c4d807205a40444c49a1560d6a622d137223d3106297907e987b136c3c04c1385460b125f4c3f1026d0c5618a806a97cf14842a94b5d852a45820a5c3230332052a5acc2790d152cbe0d68af096330dd41df4b158bd60302586c0d702392c2e0db808915e745d437a4af1855e41a2561c52f0bad1b4e36986bc952702340a64a9185960c9251ec77f0865258601981fe924f1d4c1ad49158a2206da44fc10f113b41d434c489b815602a41a8489384f61a2a430c2df06411ffe31f868a8ffb116407b47fb835a13f23fcc0f70abb157434c47f786ea0f023fac3a7211641fa3f9c55b07711fbe1f381408d83021c360823e8fdb1a143ab835c87070e0c1c086348fcb440c3b847dd85d61cd439443158d6245d4044430d861a189c18a47db80ce34e20a3c075028d1f6632591be8faf01e48ec440780f6101a3eac07523e9057e0c8815e8fa3018c54847cf80c6249a3e6c191021d1f2e03a905a89ff001427f47c980b607e23e2c67f20dd171e33b85c68b9319dc2e445c58cee17122e1c6770b85130e33c84c28aa318e42a845538c72154a0a5c0770295022e03a808a847f01e411f414d80ee05320a8c07702a1021e03a8086880b01ec202414f80ee053a201c07b0805022603a808885b718f416d42d98c7a0b6216ec63d05b9118631d846088cb18ec23244638c76118a22fc63b08bd0b5e31e82d6848701e4121440980f6102232fc6370cbd0c9633d8324898f19e426344c58cf21312194c67b06510c9e33d83268cc718dc331445d8c7611722aac6390aa9153631c854c8a9f18e42a747ad8fca1f523d3c7e50f591e6e3fa879a8e3b1fd438e46ed8fea1bb234ac7dd0d291b4e3ee86d28d1b1fb4346476f8fda1f123acc7ed0edd1d5e3ac87568e8f1d643a347338eb21cca390c7590e411c363ac870c8de31d6437847a58f4e1e923cbc7a70f2d1e263d387888ddf1e9c37747c18f9e1f023dcc7cf0f711ebe3e787ae8d431ffc35041cb8ffe072a3dec7ff0f791ed63ff87b48e9f1d3c3e6477f8e9e1dfa3b0c74f0ec11e7e3cf87ca888b1f24222478f8f921e3a37cc7c90df11a463f786908ebb1fbc3ae46858ffa1a123cec7fb0d091e6e3f986848f271fe434247818fee1a1230ac7db0c291dd63ec86148dff1f5c30a46a18fa21852273c79b09cd11163c0844483971bfc0e540158d42005234ec69d00291a6634c80148d2b1a5400a46918d220052346c68d00291dc606990d08bcb063c2f2476780ce481a3a8c63d23991d2e33c91d68e470204843471f810242222afc6410abd084603382108ba719f42e9421980ce086210ac0670429084e0338212842f019c10b425181020942124c0810491092e040824a849b020412647158102412a127c081049d19ae31f866a88e3190c23844d38cfe134a2ebc67d0bad135633f84d489af19fc26b44d18cfe134208ec0650239027e03e809e8acb19042b245618c8215822b1c6410ac511d6321847488df190c23744738c8611ca2eac67d0ba9174633e85d080e3018c038466d8c7e19b2338c63f0ce1) (ReplayFast.packedGroup 6 0x47360318e9587923a5276fc06307a60f2476f4ebfa46e4732726c3c91c993ade1e48ebe9cd30a2c7344e7980ca018c1e48e7a911713a405c80b500ca018c01380230cfe1a8c82e90cf090213fc4454e6985223ada732c25d01153976296907e9cb71f9c33148099cf248a409788089caf02dc0538c5916b20b12404c3d507a6202472d80631cd239740328e57033e10bc3bb8e372272399403a84171c75396e03183d51012143472d52398efe10ba91bc12f245148ce3548662a46302d401190cca44b1ccc16e4e799012018c27483d51d26143428c806300ca489473c522f8c921982915c65f217a0b62914c80909d214541ea83d100ca018c74c8e7f0a1a4896240888ca43f17740f882dd112344fc2aa4809912214744045207a0b644f28e5c027002e190c32083b8912322441ea9207016e029c0338063025e03547558c631d261a2c8e58291052e0a2c75c8ec51d7a09b41b182c4a3970f240318ec72396019473c92178322028e89c80a2a3eb495c36551e38172019c031802720ba008601086daa233137488c514ba296477a404c80910a222441e391f507aa018c8f1921587923b1a8f1c809025e2242416c32f105939ae30482d89ccf1f8472fc72b227922461ea88909cbb018c0338e5d05320a2c73585f71cbd22c632e86a10fbd2246733806300ca04d48e684a5078e478c013801707720f241e984b1090e395c44a83bd0b4622c4440889108fe120c230920d8d521972733c0632382399a905c76922ba41d48b08009021d481e2838804a3ff1cbc9008230a3f7148c2ec854ea3f314b42af51f78a4215322c4c72b05b916162c486230b091fce01380170fe547d623684b4a3e7019403191ed81d604ca8dac55b2369479e266841c8da705c436951d980ca018c09a50b7882617427a7c27905893b0e04e8420900b42dc1e483d507a2214405c80b500c6201476d8ec71dba3b0c27e8447025e11ca761c06307920f541e88edb078e12d2745c37b080520161e38851100a12d44044837866e0c92406c17f02b520261e8880c900b0f444048805101b47047a74809817202d4031867f0a021b82402c46d07920f5424386430b1a2144345880510120cbc406481d8fc2205639582d6901b02e405b80b5014e005c01282c503f2140c03380631d6a3a9410d8ec2901321442c6848708da2014321868b106e207433183b10fc220543958809101a215e0f68750906f02d4233846d090e2144033806300460cc40ad88371c7e09e420b827b09ae215c747886d9d1a086c7484857817202d4031816709fa3a2a41bc0631cb606cc436883710ae453e8a78662900b190c34580b5014e018c011801706560cb404f815b100a396671f8e5b1c7605a472c4e3f9c7e39040b68e829c7f05c40b38e3e900b207440488050cc60ec43f088150f56475e0f885dd0aa91b4e04486d301ed472e031807500f6392c20b8ec890a321448ec866923ae12ac1e38063004e005c1ea83c92395478e03183d31cd1478627085129d03019403183d31d01477603183d31d39476e1628600a3b3475c85bd1c1216d475e43c84b310a1474e01f806b072a1d74358515f8bba457a8e7c32b057e0dc28e5d1cb1d8d47361ea80631cc70f2473151b38caa0c6c33650b780c640b61ea83d31dc93d3e03183d51dc121468e0885090eb10dc22e485190a2019c0318017004a3b847f3821d044a3f1c8d9902c90a342dc0318f4f10ea0f4442851cb8b5e0ee2647c375191d21d603188751e9f16d41fd487587a221d4288806700ca21cc23d8f4ea38f086c10e8ec0a38744fc16b4877865a36f2428c8510e1e21da8e0c0b9016a140a08ac20b0e0a04528dfc32f013a0a126eec32f1bb946f688391dea377088410e8fb090ef082443b51b78a5a161a8dac017004a07fa8d9c5af03fd46c635a8769253942b60cb8199215946ae317863303bd46a61ba83cb077d469e1559246a34b02b405585f4a34307641085193898205428c8c3870c69462e148820aa30f030c038474f847e1c643a785e2a303347c33151778f261f042e151738f7a1ca23c8c7e10f5615320bcc79102f1129e25386aca2db0e3c88ac5230a99181e30386092229365e1c78d96a2d3104c20f45a78a5a169a1d7c32f013a0a021cec39d075e00d28b3c4a51b3d41c631e90708e1b1ecc386822ea2cb3f3c7ec85c11fc1458e1048fde90931e0484782d68b4f169c83f4821909203cc410515f83d215528adc6530cd94566258866ea2ab1dd48a9c78908b945462f485fa9e770e9c83f4f339e763ccc0b48ef4a29f1f8439591dea29b0b648a5c7330fd619828a2c4a108dd45062a7913f8f5e1cba843c32b210d44f616482d8a2670cb403e807f030d44be79b81691dd9449686c8262a243079c838d0710ea1447e320868aa23b1f843958750a237148c2a751198872117a878c08300fe43c288ac45f22270b64883c7330f1543c622384d6a1db006401581f88ae715cc31a50e38f261ebc2a650d38f821712868c2832127006401581fea11341a432f508780fa02048fc4f7f8cf61e6a791cf231efd0bb632582eca0b71ccc82d42ed85da41be33090698d561faa831c2cb21351f2e01c806b23da1f2a830c6a908bd36b66d6845ca0bf1eac3cd860b0a9d416e3f5865e9e2b05b478a4f239e4605a47cb5059854a0754109504d853e))) (q (ReplayFast.packedGroup 6 0xb726b5c6391ad505de0d98176a21f01c40995103896a04da7a7c1d5054a09425c8c495092e12245c84f49864204da78acd690a1a38ca74bce971e1714242888d649ad719dc2ec8d6a9dbf3cf42868f489d77117c758c61305b1341e33d8d069ad7148c6b54eada406198a754c64b14393a6e24b848914c93a5e6b0850d1c4d3a261908df29d0f19dc53f4e83892233b2740c81b0d1539f60d5811c868306641a047d98cf61f62051c58f014539e62cb91629943067c650434585260d12578c07d15e139960218e649ce7066c8c94e358bb245b2043c041010d1f5e14987d69bab0a548cd47d580721f526a2c05f1c6920b60d3882c9a77010491d45538bb2154a695c1a9234d349e2708dd48fa3030c3e847c5800a1f12678c07700f634ec03c8d2b2426349c92e8d450c521884739488b8cfe0584018867d221e02f465981a50025206e05a80630cfe02e444585050dc120362ba880c902f01348c344cb834e132a38ac2a50e29201e03a80791036201c67888169cef01dc03c8cfc9ceb109c15480c09ce715bc2c588b49ce307c41334d19839a0842678ccf103e234643e14e6f8c4a19ba736c59303d217746ec4e57853e085a384c7ab0e113956017801b03fd19d610b82ad0ce9394e0e682149ca318c42c34e4d8c660c4a724d10300d52c36586813c8ff7109c3fd4e47838a462a722c05b020d390e7858f151ee5390632b852d0b0138f61ea83d11dc52bc603180c315e138d6135855b1b9b073c0fe4c45888e134a585c1a71b99223631a838310ff14e401a487b86ee100a391c1d50e4521b607384cf219920fe0cb8c450ee120b621184cd0a01206629d84110ba1204e40988c103da234a409c1e703d223b2181c08300ca0c2c18181d90c6a0e1c01a481190222d1c2468b6a902312242488b4e901b188c30d86290c5e0764404c29f04251fce02c809e8f2301dc06981972245028e32385210f22197a013c02710fe124443d4027892e123444640178146005c1ea806500c60f4473f4017802e019403180a30d460f1c01383cf0fe61a2a013c06301460194623880d002f028c00b838b079e39e200bc01700ca018c05183d51cde39ec03180a300ca019c73991f310123a0491e91b51ce2011c0e088111cee0a2c40980271c79204e91e880902e20974416924090231a2403280630d46395c91f8e3d065e05c4409480d8d461a2a3f9c06523963422013c02700ca018c4068e6d082e033c73e8e6f06f6063c8914027816e0194031802500f201d473a8e3d04e6092200bc0a307aa47cc40c88091d020f1c8e5806500c61a8c0138017094a0ee43f98e71107e39dc62c8810907f018c0328067043639ca40cc3d51cf120161b386629007137421c845c86cf1f8426e843910310d2e0208b0a8147028c94c880923e60f541b380a3107e0f1c8e5806700c6200c7478eb11c8a48f403d834b1cae3aa21a5c3c700c6019c74791cb016e02d41a5828d1d5a1a2c1b0835086970644066806700c6445c34781bb05be0d5c1ac834b1d59200e8f9924707aa0d9c051883f078e472c0318803094a107440291dd0fe6395c4364805878e0d9c40191f307aa028c20e8507107e472c0318805242e01ec03b8e89101a1a2a402c8091006201436f820702bd20162839238900720248f983d506ce028c41f83c7239603340318e351d2e390403d8803100a067c24081430516395c748480387aa018c05c80b5111a12044014e35a47a22a2401c5031d35028e1e38367004e02e482e91cb07aa47cc20b88031c86028c4048041078e0d9c8e583d5248e47cc71a91dd0322393271ac04118b202dc05a80a700c6008c334868b058a094c197808b0642056c35e82df2292327471a40a387aa019c0318e411c8a0f4c91e81911ca617dc05182991ca9390e62c80b7014e018c03c80751c8e1a2c71fc26d0589200e1b38417078e491c1ea806700c638fc03a8e411c8a39241e9923d1ca6200c25287f30436390a71fc367082e0f5440480631c7e3a4472091dd1ca2067c0cb8e9b1d0613349184e518082018c0338e8f0516051c12e91b51d1938fe1b3841707aa202406680b500ce018c01181911d0e3914724923d051631c488b8481036e39440b28e3f1d5f13340ae4e87832220240208e4da47a2c2a71ac7711d0531c60c8814290c307e42b1483f816e02d48d6801286cf0f54430806306ce3adc14591cd032220240668023079248f4638835706b23b4c41f81b702ca059c71a8e8698e30a2c0c88063004a06ec37b86fb222e452434f807918e20adc75d8ed304a61c7a440d1850e2e40d241fc19100c61bdc88b914900f201dc0af8ebb1d0e0b7c6f2436787aa491c8f98809239a3b7c334888123c6018c34483671e9e48fc41f8e4c9103018c1ea91e3079231ac345435386ca0d4a430c06700c621161e48eae907f094c43048198f061172408c0b7014e1a2c2d182c5065e20fc42280f310220ef440c484590f60ef4440483f907e0ef4422524988a218d2785c17102ce3c2a923c80901d64762922c19f246948f6283923ca48348f4409434b816e02d41a551f3a3e62022406c0b500462032430c86119393d3e05b80a71e9d48fe05b80a718b20b1291ec50d100948ee0b88088961705c458546d380821b4a91bd07f245318bc2394ebf87623972404c3d51012018c90a88091d7d) (q (ReplayFast.packedGroup 6 0x182490653a78b422e0a9d2c64b0c8e2aea9d1c53303f1462e04c918a96f72dec5e8523395ae12545574461a46611829d0c2c90c960baa9cdd39b168d4e7e0f38bc2a73b0ad41ad539b89362cda9cccab709322aa297ccb5b16820ef45ba4b9f9f723b2c10e8fda97232e7c5c88b7b27312e7e9cd92f9173d4e6e5db8bcf09262dfa5cfcb9f09162fca9cccbbf091e2e129cbc64b0c8e2b82430c033003e14c44304a438922290a52ec49114b94e5653684eb14cd3ab631b8eac9f3f14242888f9e9f3b3e742869026a72701fc03e81889f1b3e341ac8fb2a723192c3248a9ca13718f484d4d0d8fd634329c7c6490c962b129c6c4ab27170c7c33953898922126c5c95387820212a423a53858202062a9c1c48708e949de21a861324ed4e063248493256d4dfe0f382d6a4ef49dc239537d83a607e29bdc13f098d4de633c8c16a6ef079c97153758c964ada9b9c0a314054dc63238d02a6df41243f0861110294db630491c2a6d7015404f536981d6121c925d24b0cc54d9e0808474a6cb44fc6ec417789c605da5c7c49109362e3a9b1c5dd01454d864b885dd11ad4d7e21f84c2a44f489c2fc50b58caa12ac85a535d8cae14e431a4c0b80aa031404f496392c6302c26f896a92c7136c271896294d729c426d8a6aa6b729b426d8a74a51702649455359a6b223ac26f8a68a6b3136c27188e8a6af0b248a6535595a6136c56753538c6e33b29a8c64917d94d3e24d8b8ca69b191c3248c00a69704042394d038c6e340a9a4c4e318194d1e8d784208d4b06cc3525345a3e219829a1d0470cb94d06075913ca67f138c47a533d8a5a168c83f533b89262fba97fd2ff0aa54ce62498a5ea66f17642ed88d2a6271764989533583e227ea999c4250bfd223632b888c977b12445de4ab5956a136c55b4bc393aa136c4eb49458bb61e6a4a1c94309b6137c4a249439786138c4a146a78d4e197a998c595170d4cbe2ec8e2322294cb621f8bbea65717743cd5153a22a454c3d84beb886e2faa4aec4e512b94a8e951865ca0e741cc88a53298422162a98fc733263d4c9e24a838f08b9257626e84e112b94c963d38754a647017c1dc53218c8e4ada69fc2c90fa634fa98fc60905ad4c7626e84e114d14c6e26e84e118194c662468bf4a62f16d43395315892e2b4a96ec4e525b94c4e2ed89c2a623185c30d8580a61f4864959530d996610942fc530b8bb62652424c63d1091444e8898464a613138448147b58f6a1f7a8e2c5210c8e4712983c2c90c9e1a82982c5d90bb6263a981c6471431354e2b2855f076a354a980d2d506bd49c69388bc8a5ff44fc16e5219a4321802913d2270c0147368e68d26a5fb349c5ad52fb886e495e92b913c9ba30c746e852f9891a12645c54dad8c7636b2976c65525d94bde0f8881d903a40f297ac4e112d94bce079913d134d49be07984e5259a49bc92c52f18b3638d2977c5a925db0c7433652eb891a2b1a95cc64725714ba62ef85fca5cf16ac2fc52e583e24b8e16482d6a3230e148c85225a44a1a12970c5af0bf14b7e2d192bd0b0a17fc72091d0a5bb4b344fd52db891a125c5f752d983e20b721c3c033003e0e1a96bc0bf015a4b4296ac2b10c014b4e21280c0a5a30b1491c52cfa476162a1c3c38706fe2182966c497259703cc92c52c997a2138c4a747ed83661fb2963d13f05b54b0e3d887b30e661e2496182da902320445aa52598c0e4962962c48d14bd4b0e3098462a58316342fc52bf8c8e165c90352bd8a5a168c2af52bb83da376295cc58f0cbd3ac67588462a56f18f4676526da4da307a95ac3f300a60fea959c4250be94ac62ec879aa55f10e492952ad8cee148c2ec92a9a0e6153a40ec2c910394a9e15785fca2ef19dc29185d922ed35ae6b58842a5471f8439c9032a543477c16c82c9151d4a7e9258660a53b192c565529b84e2108269cc3b31a714a6619587fea52f18dc31c8a7897e3126c2498bf0a52b0cd48da5293802e21e2946c4a90d594a2e1d98420a513051467e4e838c923a0a942c02f0062094405f8cb2a4c302ec05e9260a4ff06941a8527d827e33f2698c4971a62198a93cc02f219949de07582d8a4eb0b2416d5273874e3b0a908d2110cc149c62488bb8a4df12345f74cdb8bb2336a936c48917f549a632090569a631f843c18d30a4a719dc29286470fa6494a831c67b0c7a418a933c7890f61499621282a924c1498e0ee81cf0abd498612880331965497e2468bf08b4f0e9c2d3525d8346037c0ae52598cc23aee3f0872b0f063aea92bd10708bd495640e8662a4a71f8432f525186664292735c79b0f021f848478e6b0cbd493e2d2852d249d39762d28e5c8cd319a4749524f8ca61602926c72905ad2dee248849b16f5492e2c487e09c7b0f4c71e5247986a2ecc920c3bd180d1a961af86a50cbd484e21b92129c6338c4765523f8bb22d9291ec01f03fd48ee30b868aa47310942fe4d51886e3542586cb0d02751e8e3d18662a13b33f484e8750a46316bc2af5217871e41f2909c0f31aa14836906845ca4070e9c2b14d518c9235428f9c05f0841478e1d48420a3bb1ccc16c4e679cce40f28e6c78b0e6644f28e5c1b3236b347c81e51ad876a469e0fb8562a33716c41d383f6a32718dc31d8a58a3170ed4210518786320c328b6c7e10cb9458e09b83ed0265445e0798465220e) (ReplayFast.packedGroup 6 0x156c2ab881700fa4a4c1308ac30bea02ec15683a128690986949942d04a6190428e84870a32109c80f85570b1a01f411a8307055200bc01983b10126030427c845103b6191413087e106cf197492342618e3a1e0c949838b00fa021404980c109f20d9c1308f7594b6200c53642f1882e0bc239dc1e721390bc61d882f10642156c40b8b91096a400c7dc82271d950c1e12794451ab50bc61d882f084c3079c15a826085e3155c02c807d0c820bc403383a128563dd4183873b055618d493f8351042606b401784d508a13dd60098059285a094c17883a100fa019ca158715158608142ad85570716190425a8b911fe63f0417f82fd0c6a10d47c6858d102e3fb43f08783201e3dd485f84609eeb1fac3ab87e724023dd45a883591fef079c1174fc1a00e3f0412a8ff69eab079c3a84e9fa7be4f9217dc31301c618d2178cf5500fa0164a1685570ab6094c1d0873b096a2e44199858d0716205c32090191fe64a4c17882fb03be18d401a844f1d3d406640b86411a8243fc80c8d5b030250ea39dc73b0bf93a7e1b3931b0cc62ecc54082b503ce3a7a98dc7eb0eae4e727aac059285a163425a83a10126156c2ab8253102e01f4320944d1eaa4a4ca1581df006a03e4a184f5587162e447aa8f8d97c630a427093b1180e30dc21b85db1b593d5640b86630fc21cfc3c18b9f102e094c12680bb017e140c127802f046a004c7aa845109aa04fc8078cfd03ce3f047c68af4a01f296c53a8a4d14ce138483e4f5584a6093415480bb017e140ca13824f005e076c2688645060243347aa813501d6403c9ad931b273d513640b807d0c82356c2f585ed287651140c0802520320302a25d1a50bf93fce8018fb904aa3fca74fc3d51d3d512661b823916693ec6a1581df1f6200d2a23c595141151162eb85ed0491510e4e684971395510629785d72436157aa1fc4d3287b05fc345542b85a650aaa1dd01f0d1550e64ef942f086e27a224ac9d113f212544ee5437835604eaa1acfb1006a077c16983211d793ec6a0b85049d7b3af47d85433864250c608c8134a85f26ec5048a07132a281416592538c6e494aa16c09d2253274c4f483bd140940660c684b517224e6c765901920063f6c03d828b225150964fd89f109d627a275ed4251d7950ae16a8034a41b0ab4109501f8e76004a807cb91248e18dc330920d0fc21e0c2328bc709d62f02415d0191fb6403c765901f1f020a642b78199105550a69cd813ca84f3f1c805821b1fcd4abe57e9037156148366138bd118463034614920d255d5096113821b1d55508e81b8cfd143950860aa8184a83f22a445184eb11295076443848911294016767900504423f7aa0dcb750b322d02a0cd03b006a03f423850c1a1822ecc2cc8c34a1834cc481c88030b2e305281cc78b0f121ccc3f4903914ea40fc5264b7ba1822dea9cdc321023604d2919c2cb24a946ee584875114b5341e04e841c969f18f46834b3fa4662afa59dcb3b167e2d3c24a8b6a96774e6c24c84971675430624c849717410d9e5bc8b7516822d445b1836721813e66807900306b23e6275ecfd123763af2a0bc44f09ad505633187e10e561e0c06e846523be296a06ecafd162641f458440db81b6037431a5413896619aaa08cf7b1fa2089475e540f863a0c3aa06c2cb05922a32a05d2e3152d50261978d889feb140c2694f83a0223f747c18ff5068307141a054078122061aa02c44f09a53fb69a6865e9ef7088c1168eaa94573fb47e88fff1ef60c8c51582091415500e0758182a7f702441404fcb8cfa41ea5dad3fb08392e2659b849316852df65be8499091a2e225becbb509262df27e2c38f20e53dd665c8b509123224416b4e7b87aa39ea2e4c2350b913d567d38fcb1f8a3dd47aa8ea31f660a2c2b78197105517261ff85c88b87148c2e1493b884a24ea7d8cea11f4a08847d8540189d214629ffc67717c12d4e21c843716a54ff68838802a7974f2c13453fb884632aa2d6c5ad0cd512b6256851ca19712c4865532d88724cb29fac2c927ea4dd2741c6371d054fe626e8acca7eb121c9fa8470a7ef0a5491653f581d6426a9b6d36d0a9d21fe29b887ea7e70e9420c53f1873e11ca9f7c77f0df94fb631c93eca387396c2a74553a386154a9f4c5d927d1337e2488cdea7db07c46764e5b8f5e396a88dd11b0cc522060e28289110134fe3258d3ea7d717742ec89daa7d3197488dd04722354f9e32985a90cd94ed69da8728a7cb4c6c5e853e38132062a49dc08312754f860f893daa7bf138426d8bc6a7bb16d49c553db83da26529ecc31f06d54f5e29087d2a7ab07c415a8262a5df194c97753d389c22f0a9e8c101095611c29e7c5230b894f360f693c6a0e719dc839426783e2475c13393cb8e421eca9e4c4e109b629429e3d2e3227e446a9e2c1f12787470c88d53c18e1208ca607c6790cee303a869c7930a46434a9dfc2090ae14ef61d29386a32310948c88cb2a55b18e495653bb855a46829dcd07f00be07e266fc64919bd4ede1ff838b08314ed684b84c4a71712cc9c553b3815a140a9d8c677186d4ebe1568210a75b070c34a93ab8e2646129d4c68d0eb60e529d3c52d0ac134563248d14a6f30e2c99e459593a616545024e018c8214b47004d0d8cee4de2676cd0d0e660b5c306860919d94cc699893a68803100416b520d8c26)))) (q (q (ReplayFast.packedGroup 6 0x19ec11c8d70a217223419084b52039406681c87c916da2bd4a0d8b5109c219ec80c5109a1fe134c8d58034860f511c2d08306a1ff055ca0250c1853a0932851c68b22f2061a84fc50309a93ae605f8eb8a07303e43e4852f08420e2c20e84131fe6389474f909f0abe078466290c1207243347ba818301d6492a84fd04b1fe616342fb85d3049200bc86694032829412e14e82a30ba5389629792bd0bd238942e950078a5e157ca208ffb80be41fa7fac5a322a13fce05d910a9fe346946094fad93be33544f84eb9815a0b124f7d10113de095c36547c9865a03e43208eb90d161f2415f913106d93e0e0e7824e8f930cb40c3818b04c21f220e8c63103a24ee27bec1a5219933160178cc49ee708848054eb9865a03e4320868b0c52158c657c81b030e062c03f826101b232bc02e80131b6b0dfc01a4d79868a0abc8bf474d84122f2a1b3c0cd021d06e615f828481f303e4320832d03721a2c851862b02fa35d20dcc0f906ce06e236ec2a704a106e695e832d06ae205c03e81650c821a2c314881b01aa1b142b1841700260d9436a86b30e9a061434b8121031e1a8c06986dd0a0e06e437a86fb226a1a7c0a684ff1456094c048827d056e2cbc82c8d78945719f487f91f48e9b105c009867d04c2027412791f486cf03e419688170c8228ac34580d50e9a0d9a5f5c5c1047d28ae07c832d102e1904515868b01aa1b760978b910db928ae1b380f890534ff43a8436780ae0cb4320868b06ce02740fc4367865a0614130c033005e19fc8669109017a05fe82e801281f303e4080817f01f20984252847482ff03e4130817f10520d9c319934a905319046da856286cf027402b80f904c207e401781cd079e20a440b817d219a11cc23a81a5034618941b38132905303e40bf90a2879f111c9a5417f81f2098499e881702fe0604197847308ea18943178633088e112c243856320fe078402b81f9243a16340e683cf0b72174c2fb88290666491c331932125f120a627d848706ce3e0c187882918522ecc2868bea9053198c3f0872b14564be21e7c58d1a1a20a41e7833318522a0459a8c371412306426d863d0596412a1e7c05703f2073490e881706ce4dc45d98ff1079e3ae2414c1e1090e198c3f0872b1ee60ccc99088289ee7121c33187e10e56015c0fc81cd243a078440b836702660c3c08e80bb11e220a4515ca2b0ea2502a1b3c36706412a969cc849b1549052e84f82d681f303e40a58401890e14720a5c0f9013a098499e86410296158c2b286290a6214cc297868b02fe06042004edfa0da10620a5c09d00ae07e4019814a9c6318f48c94401849e1634318862f00fa026428e9293006a03a40948119042a10045048a8126e2079c7d64401869a205c0429397080244a432e8de10fc21cfc2678e3103ce28fa718c2f11d723fc41e792ae9bc33b1410e8fd488a30c3c1b3c129062d052e07c809d04c24cf440b864100ae07e4017853303a241fc2c6814b1c62015c34381f9005e078422881d30c8a37841b34e318d16035436e8ff30641052e02b858d03f20784042867f0d1605fc28c814b0c4a38c20a5c67f0296074a718c4d70c8a104c200d1291bc2197461b8a81166a4dc42ed82cb080137863f0872b099e1d44557ca6714fa1ba61de8a4c899f2cc457e83bd1625052e264841881f32e4496f92d10cfe0274130933d0c8203e40f0805703f24874299907f0b1a024c20c840b02960ac4162868b017605fc7fa8085086a12d4a1783071ff64dc433187e10e3a09a42ed8a7f24662cca0a5c58d00ae07e40e681d1243a078440b8165155e490421a8625099e12d40a54345855e17d20a5d42f060e38c41908ffb26e2198c3f0872b10520b7c6f08333062e048480381a1068a0c8c0a58edf16490d167be83591ee5052e067814b0dd20d127fdc3c91ff5490633f943e955f07340f084b50a062abc9cd80eb28720c1c9ef924118694f7e9258a7d10c30ef453340f984c24a4c968886100fa19042b1862f0a6602649ef840b006a18bc0ab84d30c62140c0d580f901d14f7e33f943d09ad4e7e0a98184a6e3512450452d1a5be218404e82610126106465980bf25a14c6e59a833515c928ae98d8a2aa6b70314a2552df813a0984320852f0ac641fc6ad8093081a015c33e881700fa07e490e80250ba617b42fb868b0182060496f4de197224c843318a0915022cd49ce8de10ea14c863f087eb0e561d5c1ad931b0ea20ad44dd531b856a265296fc1cd096a4e6c5c88aae9ab714bc6ad85d7039e5112430c09d04c2218285fc40f083140665bb89c916f22dd42ed9370a00f3e8c813835920152fae1ea8e92978b4cb45f58bc49fe7188468881292212433c18b80bb1c713f060aa84d2955f3b2c80182211fb52a965528aa9092e2aba130c09d04c2168c04991db0be24b7a7d8c6250b0d3e3632b942b0c6939f6526881d15610986a16825304c2180490c920e905700ec0354829947e1d4457a4307970e2ec45d68ba1149a138433b85db26422eca17ac59717590986a16825300b2205c03e86410aae156c13080c50bee0b1420b83b1074202dc05d80bf053a0a7c15080210d1605fc0c082f50a323ec419081330a0a505c73e42f580b2205c03e84b5172220ac190813505ea046441442f1866a08e45714261882e0bc42fe80590c8250ec28c842702fe) (q (ReplayFast.packedGroup 6 0x18dc44a88871146349c21b93210cf240cc3a580f51a7e12140c8837b027e3de40e482070f2115a643986450cae0c6478c8637112a221c4598867086e47b416587890eea1fa42b44f6780ca018c7b38853063204ea7b3c0631dc2019c7f38f672036409c1b28f7290e71894946929282174f3c999402791524ccc08584870922126c0138dc3074a21ca085c10b27be02d403280630046005c0ad8101026a12a443c4f6780ce01947f382e51ecd1eb639f939a82174f7c09f881b109622a4999865b06ae191444a888709c210dc3d691870cb24a4c4298567078e198499087e10fbe1e0c3c68d2710ea12140798375021606d487c83c08f5b10dc31b8645066643a432b88b310ce19ec165939b0e821f8c3d685698ad219729efc0b9016a140c31284d2a30f019c0329186a3fb05143a54f7980ce018c75a8f7900d6059c8fe53cf91524d9e2489366a77317dc1fb53b181e644f2400ce7710014d9e00b88730c4a4d9a9cdc2cb064d22be2b188aea73312a48f6c8a900ca018c44391ed1a4d4d9e24386ad004d4d1616782eaa31f06d48c7806aa66722f4428881ba382507c30b86251036134a995c3ab1b0d206e40d80b500461a2c196815aa643138424b9344a637139423252f983c2492a96fc06700ca18c43118312a5af19ec16586a0a5a31cac33d82cb24ee1a82957c56f1d554186830865ca52f12043e65279859e0cd4175526592ba078411a827ca4830afc30052338fc21e0c43a52298cae2cfc3188316a3eb48a42b151eb835a0d528e9c2a92363076c128441f813a107a2e1c5d90b8525762ec93ce928725744a151938b9a499288ac5d922292bc60d68af0a2f318f494b51598caa0c748ac50ad8c6e47aa6c9c18f21590d9e0c883668f9b46c41ea90750f9a00440018d92a2e718e4995505f8c72417a8a8c0f323bd44a625284709a3f347c32f512185424a9a885c1b309c6144a884c5d30e2a162a861c07d0106107a806c07f0106135a7fec5f10bfd3fde312862701d13fc629883a320fd3fbe6038bb309162f8a5bbcb750a4a2dda7f4c6310c460c42771c1831be204ca657c57f0c693186196818a971306b41a84b3f8cae161a552caa5167d2ce640282808897111c22590cc911b14cc0fa855e900b17a42f882508f9312d409d40f9a6362de2053c0f90842029c07c832f0c8232bc34544cf9f923b8c10e8fe8870f0a0c14282b904a103761808634814f037420080a685e317b482585fc84c708e413141d19712123424c8b3881bb029c2438b9107624d9a053c7c901f2190406e838705e24cf495e85a30a5a017c0f091470742107430092d7014e32ac82e8519198a07e40e884c9099a07342c3888d0306191407584cf0cc24a7c51f8a2d143a0cd499043878f9203e44028421083a0ec41ff8ff10b1a0e1c267ca09186e176c6304387870e133c33187e10f7e35241658fee9fe33ec42fc4fef83ce49521c3c38728713ec67f8860098c32de45048a81166a4dc415a81e718c23d527bac2391eaa27be8b985c490531b544f7869a900b03e47d787c901ba03e4210841d0716104c2068f750b1a20145f18a0915022cd460c81e710513dd63008f2b9fe63caa402c8050cc61f8439587831fee3d547ba480593be20144f84faf876210827c1c1eb0ea13cae282851884ab09541ad4f218cf619dc59940dd81f210841d880dc9e3f19ec5164f198cf219ec58e4e7d874611242394e0187624cf26dac5e90ba50bc629785a30bd2174c38a858481bb037471882f1276230dc5408a0917c630a459a85db09c24482178c0dd01f22a045048be31852079c270841d166a0ffc209875118321ca43988439212e1e2466a845f027e500a12dd279049109668d285fe84af020c6da40dd85e21f2407c825b01ba095c12c841c870f16844e94259a57a4cf41da81f9039a00ac0e88cc503c214b4949864104b219fc7d88e0122160c1e1e98e7c84af037412d82f101f20c1ca1c84b5201a3cac12e82571f923e0c7fe4259870e4ccc65940dd84b603e42c685a30cc61f84395878304b2107ca1c838b01ba403a12cc25b0b1a198c3f0872b0f7e168c1ff8d4901f21e0ca1c82f101ba09640f0875105ae2ccc5848b251626183488442598ac612d4299824f1e323fbc79082591f6503761c58f5516122c9427080dc9e333c6412a825d1e3d3c6678c82571f5d3eb61ba91d294571b540098a2b0d89096e178860101f210742c686630fc21e0c395863701f2104c74f825b21863eb281cc75116493eb67ba8ff72806477a12dc41307fe1ce43c1873f0e5604fc7d6842107163dd47fb867b0ea233f412d879a9fef2c744018b089ae319f488f40a7814e02dc16242f18f923ae407c864105e24cf495e85a30a5a0e841da81e1198a1c2c0e881f9004a00ac0e6841d20ba3ec444684b51c7a39f2178c0f9083a1f2417890391fe217e26a4ca2d14fa29fc4ca852504723522178c7c91d720e1c81c92931ae243047f982b101f21634331842123161f843f387eb0716155c2ad872b0e7e1e0c900875706b60bc410294391fee403a884c4e10bb63a0a178ccb30106140c1785019866a2872178d0ff221200d409f81df05a6406419a942305e2269a80cca2d1376079ca054d718f9240e431b80f920324cf495e85a3076a07e40e685850bbe10741ff8b6d15ea2ddc5a889c909c2) (ReplayFast.packedGroup 6 0x117a84ac0f321353cc681e9095206d390e7218f30a8c3128428e51778756371c8a2512f8762430a84fc08300fa0e9c20d40af816602bc041807f213d3dae31c91769e6f189c31885808fdb138c3f64f2fa25e3cba787cf0f1ed605b479b545f816602bc87884a309f9131621f84c49e2305b47884e518c4e3942a2eceed0a923be2a2dc31f0cd9516604180810bad515e23683b8a8ab45741e051ffa3fe0b6aa29c3a70b6210842b293cd987218028eec3b123e92bfe2ec93cc922f445499787b30c124772489caff122e13844894aff89c6139457f545180621134a27c4d71f3a1342491cb4709c6248a9a1d343222949462cd9250a89b1a0c9b6c59d26d9512627184e1128d4d269a48964a88f102c27b84d0a34f02040418ac2876f0edc8d354418a6607d46b340ed859a03b416c543fa0b220342e9543d89c61e6aa13c641284d50ee1ea8c7a86cf1eec68783671ac150e615785d2a86b10342e85431991e3422a17c7ab102b20543088550a66b18fc3219335149d071e0e081c705ad50b631f8643172150760f68bd6a82b108c21385d0a807192c82d92e2a66b3a6c52f49e194de07a44c647bb8f765074243863f1d36147452f496180be25841dc4935a66a079c4f947bba83a03cc3dd94150932125c49a874927c91eee075941d0c8218fc4f0849717f607b46ee87ba93c303ac243940313c219046ee851d266a2fba4f0c4870a3a190431f8bef17e6228c2ee8ddd13c1509e13b81faa8471544a0fc61105ad50763218bc08f7707ec2888d468d571aac3dd541b8c8201440ff81cf03f61a2440b870b0501505e3208643179207b4529536f8bba4dba4b9c19506952216320863f110a25caa0ac63f282941ce2ec9072a82b299431f8643177e03cc4ac4d1f8c96347a5e7c96b01e62f3aa05c0bd20d54e4e2138580910b19043218947092e259a410c0eb0d1218fc321939310422212a01d4030c7e301ca02c4870c82125c2ce851d17dd500e31f864328062efa87ec68921f9500e32086430b3a2ee2085c04902154ff630e80b3201a13f29f2c64312a6297c0798bb6a7bf0b2c11c8328a77f193c9df53cf9152395c2fd509b89ca426a9ccc64320ad13260f491fa870b0e142648cb2a6fb036c01a4b0b89ae2c2c268536f83e2228a9b6c1ed11454d9e1d8846e9927109c2118c92a68b08249a253338d0e09f45154ca3839a328a990c6431b794bc64d981ed13014b1e0bf837f00254946978849926853dbe02e846e9b6b14d46da4f09a4a23dbc78452798bd2324a932c689030949460b88f089e0f05c40b38f06a3db15b47ea51d983261b3a857c2a904a13cf6327820924f13ce681b8335215d3cd631d84e50f353c4e7898eee9e633bf479a81691e793c4e79881691e713c2678981671e113dbe0b68f6e94f3079c0f48a78a383470450b81e7134147060f681e912fd2bce028937c837b05c469d8af30379463e10b821305fe07620e9c1d31945461e1968186a17b124c32485a10cba42f49bf514d947a1bf28a5c191231d44b60ea85790425057625b815ca1f315d431a4f4d83263d32874c88b0d2d434e14b91389f3f00e40354aa78c9619245534327859e0c9a7cec1a702b53de6252851c8deb44d437a4237832208da7b9d2c723ad3d9e028907f03fd3d6672a811c9d033e7c7ce4e49920608244b44da98a5a16942af4d3f83aa0a9410848bd98362f4c24b8c2a82830f440a0489d913a21ba459c41309ad22be5ec84a5184122a615682169147228c302936c91474dbc32f489581e6221e272925890f313ac6d446a98d5248ba439c63d1a7d080602f820090df0bac177819d021d219e33f87fe8b0714d42c14853a47217ac2e8485186920dba425c1ef0ea120c626f879a9047148c3d787c124ca153a40dc32b2259200631c90d28f5b076410a4727885a1dfc393479188f646a2103c37b077d0776126824903ba17420e4c50b032a06da085c375079611641c940b98a5e174a05bc7ad0ea502d68ef8065a20e349a013c6492295005e4258207004e02e408588950392121c454922f0fc21e0c3958017016e02d4033806510a621e418c84a9110e138443a838b06a2219c18b87510c6207840f688ae8ad3057c01d8e48840f02e40858895090e005c43c84a91152221c2708867245e1f843c18875071610dc39586370cf61d4469f81e103da147c45741c9890e48bc3f08783002e4e6443c410b917a02e4259929281734764013884b0172042c44a81c901d622a403380650202208c10388bd0c92453491782c705921fac429875706320c5c928886e840f005c8488878839322a424888bd08ee2142085c06500c604ea05cc895109603ac45488871a4e1e2c39991df10cd009e31280b902164f44454941d004d042e05c8851283e470431280b50046056c26940b99152009c9b388bc804f009c05c8851117902e644a80b9004e22f205cc6550ca6214c00b8879096622cc033806509023d62013c02710de22a4425810b036602e2085c10b0392212a05cc645017219820e4c6450cc21fac3ab835f06ba0a340d087e10e7e200400b90ba821722a4013886f1096191433087e90f4a442c05cc8230fc21cac30b88671eaa20c41978e80804f042c01380b9016a140c40d884b11524ccc32d83570c8a21cc7b384b5078e15a442986610fbe1e343f087390f06))) (q (ReplayFast.packedGroup 6 0x5c465f8d2180ba041a65ac7e504ee361402c80a10c863844035803b197e027408347e5807e0f7ca4343678ef610b209cccb5010e321a088c6410d120b0469192a500fa4342050c6410c7e0afc72a83670142035c06c8139064204bc16f81111b1633cc6908d470ee21b7c1f1c77f0fdd044632186410222006c0189417077104461b382bf0c7e04e419082df0142036406b87e5022234dc684877120ea1ad41f38c8882230afc31f813906420b7c050812f01ae0d9c06587e507c6322435786b7226e1dfc28e8e1902221fbc67747e5857e18fc09c832105be028409780d901ae0d9c69e941d1a1e1f9464441398142035c1b386411caa35ec0348031003618fc321813b282e0ee4a188dec814304e41b386411caa00bc15c80a1023204a410885499af608746d140a18c8239541b381390062006c0508cbf00761524320863f0c860ee46c2943187be50c435d40a1819619041b38139057200c400d802f0c7e190c01e9417077202841f2806b28631adc3bf888f09690286320863f0bee16dca1880a126531abc70dc3d51911028631f86410b6e44dc3b78e1b0ace186c30b932905be043405085e69c37159c6478e1aa863159ca18541786ce00f42a4c3c7290d04e62a4836700d2190472a80cb057e362c01e8e8905be046409c8d0f282e043483a86b500d650761b380310036190432183c707720f7c70a5417833a087470382f71b5d3a2631f8e888a930d9c15f84870a3a152262ac03b18a915260348548a7cb35ec6678d2f9c321eea2a4c4870c82395431f8d2f1c3250cc6bd43678c82395400d802f05820ae415f836700e215242fb85ab07e2084ca0b8bff023e037c3a48d5524ca35ec6f98ccf0a2238649f254178c823954065863f064204ac09282df0e924e7c6878e2f1b5e35842b78299032222d4347539f9a5e386423d8cf29c3318fc3218e19273e12242488a58a73f386431f9489282d3866320863f1c32505c24681ed183d3866320863f0c861224248941c9a5f19043dd9335197e32ec288910497ff19046bd8dff1be634046d1847b0ade298c0f68bf68a930b041b382bf004600a430d8617057217e42a485ef0182161c00d80710bf2045c5ff802f0c2e187c34487671a5e147470c8311025652149cf8bb71a1e33747138e9709024f925dbcf0b176e501623d84771a2538660178767004600a459782f71be63c2c5db8d01090237da5dbc63f0c862edca028bf29a5f045c30b861f0c3a04c40968311034a03a25ffc18d0ace0f1c065943b1a2e0b7c08686df0eda0f0c1e0847b06ea38ac1f68e188a930afc15c82c106ce17e40118029005e185c30f82130a9250ec08c83170626345c597812b026238cc6718e2b08f311e43dd4549857200bc10986411caa15245ff8c6f8ada35ba5ffc549057200bc10982bf06ce185c30f8bff18de0464098831298df0afc15c802f042615241b38bff0c2e187c28e8d2f062604ac2b68cf71b5e330c63787ba97ff18fc190856d1b4515261b386411caa15245ff81311af52ffe3208e550a920ae4017821306ce18fc321851d1b1622f46978cf308f62ffa2a4c2c106ce152428e948c8a93006c038864107da04c4093812d290a37b46fb8d010a9212045fb548d857200bc1098367291a34be08f8119024a037c6ee8d2f1aaa368c6f98ccf02ce1444724548da91a18fc5ff8c6f043e33da637c47b18dd2ffe2ce8bfea91f15b42b58db8a91b190431f8643117a31be10f8dae971b12345c6436780361904018864306ce0f1c1dc8c6b879231aa1b3cc4f057e522c16f80cb06ce035c06c8c471896065c08686df0efe31baa45c63f0642318a637c4330a2231cc0978c6286cf313c3208e5518a60afc16082b906ce52142fb8c6f0ef210b2637cc7f188600c401180290c36187c30e825322de45d40438c3f04de174c62d8295038608fc2e08c6f084641b406084cd022e03a21b3cc43189e146463b91990a1a1dec3be91490df2065406581b702ce0d9c69780df248a34021b3c6411caa18fc19082df0232057c6798c47282e04c407983671a1e52262468a72a90f38440355485804600a430f861d20d606ac0d380e8a90745c42165481a0b24134141543b8c7e0c846fd43e587ca0f741ed83df1c5631ec0988dfa87cb0f1c1f2881707a650ea1f2c5f9078e1904344864305720f94a40841d050617341bf83b9003a09421f2ce1907d20f946358e15026237b2a40c6410c86017ca3fc41d06fe0ee22c1c5e90b0551f60a1920b28f700441df5479a8f23ef47ef821d1d9d51e6a3c8225043e3a82a3ccfa504563aaaa08ce571a7e36d2802d411200951de50a899f03e22b4aa3acf87044a3a32a39c22b043e3a3a6a6c4391a9a130a280c501015e0302a38c0e502b551a65608b09066a2d42a2fcb1315960cd45ad40198bf217ac00c866b0c4a147427d8503034e22ca71fc67b15f900662588019210213ea00cc5f90bd648643009293003238fc0d380c1018a517c416841ca8bf38fc0d380190bf217aca3485049c7f17e4a358413096217ac90c86010cfa38fc3ff4019803200b48d3945f077151be063946d80a601c2a35c4b109f551a6300929309f241ac0628413083938fe26b85030c4a18bc054866d0bae0c7c71f4201877200cc1005467803a00cc1dc5465896219aaa31c65b213e029a84dc437091a) (q (ReplayFast.packedGroup 6 0x6440668de906ea0a4c891405580d20afc129813907ca06fca458c47032201540998c4305ee32740668c67187e09bc45c8c5a80ab185c30f83e5057e01a40df948b04d604bc1888c470272019c050868905820154a40820d0222016c64b411182720afc03481bf29161a24a40820d04d6019c14188050bf216ac44281ad0222324c7a740558322190c03e826f00aa05f462d8165189601e406987710d1e452414a86f718fe06dc597850d18ed06fe135812d02721b04135813107ca1a246438d3f0ece34046bd8ccf050636fc0df80cd02be011c40b80790db20fb434883751bd9321e09c86c104d604c41f280670c2e187c16083110b7e01345dbc0530841221631f8643107f146425a45bf826201c43a483ed07e217e46bd883f1bf616fc2868df68b7f19046808ded1bee12042df483f965e06b49fe46c180a208fa1f2c26b00d2049c189426b8a3a0f9413581390d82047c6f9942d00da08fc9f246c187ca09ac09c80a10c8604dc0278107013a08fc34482c129020a0c3e781d5100a17e2135c26b02750f9609c80690c8218fc15f832105fa0f9463981351946314c28e8e190a22441499a43e5825604e415f863f06420bf41f286c119b90f96095863f057e04e419082f705fa094c41f8d0f07ca381c0c880cd04de22e46e4483f82560afc31f832105fa1b0631f86430a3a2e44036939f047f190425c413980d204e462b823f1b5e368c0958125198632c467b423f8262368a09cc069027208fc13583138252318a135c0690c7e190c1298c730a3a2e441e385110862318c3bc812122ea310c0438d2f187e09dc629423f8272047c0928ccf02720afc08f81270a3a049403482b91be61a2415882531a5e35ec478826b0316327c6df8171010e010436088850d7a465c7238593278247ea09cc253047e20fc09c83130262340464e812d0262333a189c131193d04e641f823f01420afc1298313176e05043bd8779229245d409c8bff832211ec0894bb78c8604ac027810702ca327c68081910a2241e463e43138c2e187c74483e502560c4a41fc23f00d2185c30f82bf04a6522c6238c3f0626064464e8c43025e31cc23d81130faf1b7c3e8c77f02811c1e14c814687cb32a46878c9d19b908fe11f861f04ee09bc03486170c7e0afc2fc83e506420c5c383821f18a6205c0988af10e922edc6c5470798f6373c68b812b00f20a440c887d519c50f9630b861f062650ec10f8d7a847f09dc13780690bee08fc3e8870707ca314a3e8c5f704ee01a430b861f057e0c4ca4588170fa20fc45ff4707847e09bc2fb883f04ee01a438383e598f20f92383cc4718b61f5c03c812f1bce34dc63943e5907e190430d86170c7e162c2db874907ca1f5c1f8939f0e0d1f5e6238c5b1886064403c87d5819a1a3a383cdc91a1e01e46ea81910e0d0f96095812f07e908fe2fb827700d231fc40b87d107e21d247178bff02564e7a034c0a10c7e0afc3ea8c8704de323419082df00d20bdc17c823f07ca17dc10e87d6907f0a4414c8dd28faf366467b87d71b7201e40c8907527ed0f9611f8c8d057e18fc190806905f20bdc16f8c870faa02841f28c890d5e44dc10e87d78c8633dc0af8771198634940be8054847f323415f863f064201a417b87d5043a352a034cc8d0c7e0afc0348129047e33bc0978cbb019a35640ce87d706420b7c45c423f8fae01e4646806902521f5401e823f1a0a064c149928287c74634940423f8faa1f5c0e18c8d00d204bc643825303220f8c6698293047e08ac671423f80f217dc67390ef22c245bc8c6823f0d76170466b841719b10f8e3ea82bf0c7e323419082df007a0f8a3ebc2bf0c7e32341908069025204bc16f8c8704de1f5401e8cfb198e353c1f1c15f20ea1ad49404069857e18fc646832105be321c13787d500d202843218d5d196a04d402a816502fa0f8c6948cfb1b9220fc6a743e3990e01a431f82bf191a1f541908d5d196a04d432180a100aa05f416f825303860f8c6ac8cef0fae34721f1cc8700d218fc15f8c8d0faa0c846ae8cb5026a190c050805502fa059416f83e31a0a34cc703883f8a2220fa1f1c7d50386321c034863f057e323409a8643014201540be832105be094c1f18d0f1a7a1f5e64a877087c71f540e18c8700d204d432180a100aa05f41298dab19d61f5c1f187189b57064c64380690c7e0afc64681350c86028402a816506420b7c3ea8511036e1bdc8a48d37022532d609082fd1969357615f863f191a0c843ea806901d604d417e8d5d043a36ba45cc079117132d610e8cc2992b1b648b787d6991b35543ea8c8704de36fc0e1822b043a37ec6d185f700ce37fc994829500f2094c8ce9139047e06340ca85c1022237dc2118dee990f1f5401e82bf07aa01ac3579137192a327c31f8321196a0b7c6418dab025232340af8c869b5732d46418ca91abb1eec69bc51d1c3132d631f832105be04bc0908ca9190e147465a8c8c992b0f5464a4cb59c3206440894cb188f61eea652cdab24d5325612987ca80ab015408347d587aa1f94050864304a632d469b8c951aba32943ea816502e2391466b4c958c82017c0ff81cd0c8609ac0508253192a39143e58c83193300eca434c958c7e0afc12981650faa326464a842d0ef6465c1128cad193e17dc1908cb105be375269bc6431a8e361464887d502ca) (ReplayFast.packedGroup 6 0x328c1ea829500f248b436790750eda2fac5ff856f1dde395c16f8cf71dce1204a3d912a97ff01e414a86cf0eda44e435783d519492fae367876d22721abc1ea8567194922e614a8bea8b77482c1df43d982260a1c1478c951de50f1635b877f233106a67798c8b1e01044e0898eef031a0f1477381a9034606ac77b8ee91dfe3bac14b807707b2490c71d43d9878a3b9c1ec81270b751f5e1e48b188b770f147738eeb03563bfc2868efd0a360f4423b8b8a87b30f1477381a31dd201dc0c681131dde3bac0d48ef7052e06ac77f83c7196d0f160898eef031a0f142408eff035a069c77b8ee91c1a0a5c1728d32878b3bac3e68e3b187e3bac3eb81131dde2ffc1e283d88a6f16fc71d43d985ca3bda1e2c18d035206940d68ee71c1a48d477f43c398b63bda089c3c31dce16fc08943c387860f1408943c38176084400e80a9022601c41e38d3f1de201e410b8567031a3bd40988efd08f60f0ca3e8769052641d477b810f034a38321e2c2df1dd63bd40988cfb1df9044e05d8e3b022638e410b8eed11723b9c77a82f70789044e1ec8f01031a159c2bc8f0302263b9c0d481a31dee3ba414d80770b75044e1ec8f010af214dc0898eff035a0f1229bc3d91e0202ec10881cd1dda3bd429b85a9064114de71d8ef5044e3bcc1b283c59a4a3baa089c4811e06159c0c682df02261b7c3b683c5001a0044347829b052a14dc77b43d99c7602ec1158eed1dea346417e8ee707b23baa694c4810785349671d8ef7031a02ec69282df1a3234fc7768ef1191a463470d4d2587b23c0471d8ef71a4a3bb41138ef30bee3c0c0c6829b1a52120477f81a71dd23834699c0770d1d34a69058de700f2003477883c50ace4162692c3d91e0238ec05d81cd1c72159c6478e051df10f6671d80bb1a4a08ac7768d19209a0b7c2b383d9252e3bfc0d38ee90ee21b7c83a876d0d6a3292692ce3b045a3bca68ec2df0421341677384811dfe083415591ea870b174c1c24c678352047229bcc671de10f867738eeb19a6031c14f914705be019c10985670cae0f8403883c71a0a458c77c837507821da483a877102260434774848101963bfc01a81a70a6e4e4c64a4d0585be04c477e8eeb19f71f5c5ff43e19dea3c040298ef902623bf41f08051274e51740368ba699ef0a7c826821711723bb2675c377080912fe02583750ef61dfc8ae879123520f0477384770ace3bfc82c81ab1de201e40e182950d2a1b3c0658cd30239082e2b382a51de20a7c77982ad1e060a1c25f9034822b0c8c0a8400f833a0b9400591612312465c007820a80170024005811499cf0aac66cc8851ddd334e0c881931dce0c1477b4cb58af23c0405680a90156029465a8e3b192a331e1148ef2996b15e41158f0099633bac0638e3b015a02a41ea87cd0902322477f86b70efe223c2814ca3832a3baa64ecef521ae3bb264ac063018e0302649c193051a44e2646c0790526458245cc21d1dea0bf4777476f8706380a2f0c3c906cd0d3e3e3834f11723bca1a7c37b00c6031c3b78eff069e064c0c8818f1dee3b9c774812700fe3bf459781411e061dec8ae83c10ade37c41828eee869f0dec1a78c3f06f601ec0a087790eee4aac89c84050bc2322e2fb8f028edf1434215877b22ba081c24084770edd321e3bb9198917322e40c885bf1dcd22e663f807b22721ddc45c81411df931fe143828905160a3c7788eef225a3c0a3e3c3d1187d1dbe77381271df907560ea81cd1dd61dbc19582828edf07540e6827f0056031c00e8071078e0a7c778807900ce41ac77f835123323bdc3bf829323b11b664428eef039a1dbc3bb87c722ba1e7c1ea84310db2159c82c8e391de20aac81a8ef7033a3b9c10a872785fa3bd236cc3d524d64a1c1e187271df613bc36c8efe8e9f0a543a74c7d88460e12633cd3f18b70bdc77a4c4b85be3bc46f28ee8910b15bc1108e3b1dea04c477e8eeb02820f443bd915d07820f0c1bd872708ee3bec4428efe987f3bf445cc1311de922160c68191031e3b9c77480df099a433236cc6d9051e178c2dc834f06e641b4266876b9dd2063c7754727801a0a3c85d46c1a0b23bc215bc28f07a6088c1148ef51dde3bb486b8eeb1dee064c15b8df9001a42ea15bc6c10e4e08a47768ef51dd6088c77790d71dee064c14782b704a61dac8ae879f22c2322c03c85b90e463bc2393c22304523bd47778eed21ae3bac1ac8ef68db31dbc85c46c187a61c9a35fc125025238ec1eb8efc8b7f049477a45779ac64e6a2b9c5770ae50246197809103150f961e483d51db509ae7848f32837f2dd4598833515c104e656f8b71066a2cb2088c9c9134e0cd44dd4087a07a2b7a034ca0913f6125c4ef405580d20154627808700aa04440988125197635846588cee822301546aa40a19b1633cc6588cbe810f01540958d5480ab01a4050863f0c860b0415f805505be0c84a458087009e047c0388107025a34041e381651d120644288914d1229021e15f863f00aa0b7c1908ccf04a6044464f80870d7e1be40b880692916190409c8d01024e3a2428e93e5122a06347ac4139810e1b0c3bf86bf0df205c4020863f0c86064463e89150a0e3a2425a83c70859044615f863f00aa0b7c1908ccf00d2522c03182c104de09dc40b804d1b7e35ec3a48079038634bc0238e89024e0fb468085bf1bda)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x325421186c71df503860718cd8801f008c0718eef01be3b9c11b80e11e0615bc0078ef70542339c77940e18046038c77780df1dce08dc06582af05523bdc778819d05ca4652011c0df1dce2ffc0718eef01c23bdc01182a1055e3bcc4428f028047037c77380e31dde008c77a82df01c23bdc23d8efd0226090c11084f281c3037c77380e31dde0b94011c0e501be3b9c11b80cb0d1e002c77f80e11dd2008c014811300f63bec21184cd04820302072c00b1dfe03847748113017e039403d8efb01cf133428240e581be0bec77340e380163bfc07182a51de20ab47818079046e0a7c77980df1dce0aac77b819d0d9e058c07291390de602fc0898eeb06b2067442f84fc81cb038477484b7099a101c77d40e381c23ba407380e501be3b9c11b80cb005e321464181151c763bac0c881511e060c2412880e3043105460708ee901ce037c018801b004600a40178c85190608441098f8d0aea3c041f082b71de5045606f8ee7046e032c01781150fb6067477b802f02a104561ea800b1dfe0384774811300f6000477d806b0846133435b84fd0efe223a005c0cb01be3b9c005819f090208dc44b91888017002c77782df01be3b9c0cf802f042a082c108400b8b963bcc2f98f030ade045406f8ee7033e120411b81130af6002c00782df1dee0d4c77a411581be3b9c065829d05423bc477b82e5022a44aa2f9c5cb1de6037c773819f090208dc06582a302860946017807900f63bc41288efa8b97037c773819f090208dc06588851e06050c017807900f63bc477d85818b9a42ba128c5cd04a115ee06f8ee7046e067c24080cb028514de25b824089e704c471d40e181be3b9c0708eef09e60b9477b82df0a6e044c1aa45378a6e3c0c0708eef01be3b9c15785808a6f0384777857b0a6e038477780df1dce0a842c0cef705ca13ca29bc0e11dde14dc2bdc8851de514de06f8ee701c23bbc2798ef505ca3bdc29b811306a514de06f8ee7032e01dc11b80cb01c70b7c34740e181c600bc07084f281c700bc07182ab02a3316c10840e39dee038c78085750af20544279c0df1dce01dc0cb82fb819608dc347415181be3b9c0cb8077046e032c018802f02260b7c1088d3f21de02fc77891350646054425b85d319663bec73982fa81c7037c09f858d09e60ab42be8ee7032e01dc11b80cb0062006c0118029005e044c6428c83245a41d4071912b1dfe109c282844f1f1a0842279cff71e6e160431780e884870d4c77941158e0a391a071c02f1a39038616f821481bf045406f8f0305463bcc1568eef044214da06fc0e101be3ba42798077046e43ba070c0df1dd204540708ef305423bdc14e8ef106460a7c77781c509e602fc11b80cb006245bc89a824302a216e42e084b719663bea070c8851dde16fc71d802f01c2038c6428c83045a3c0477a82fd042a15ec87c44f381be1daa08ac1151dee044c1aa840985f23bd21e1c19b098213ca185c4231df5045606f8ee900ee08dc065802f03320f0c2e586e7022a109c21286cf1dfe3bec0b186be822b0f0c1858eef01c603840148c85190604542b98f010683044c11182251de6325471d41158b961b9c1e180df1dd206641858eef019600c401785f308123bec1a0825120da3bc425b811488130f0c2f980df1dd201dc11b81990d9e058c1bd85f5022616e4204871f896e14122f9c3c301be3ba403b823703320c2c777803101c61b3c0b185cb0dce032c0178eff0be63bec35fc4c11ce60c8c77882510b720dec20445f39dd20d042698cb2868316e42e683411de1172e06f8ee9033201dc11b922c87873c0c77a830b1dde15bc06f8ee900ee08dc0cc9161231a457409286bf194a38ea185c727078508de143802f046e08442e58f03061608dc0658113190a320c16f82d50e3e159c2bc85f306123c04071844f1dce141477f912b0dbe1db41e98d288e3f08dc143802f0425172e11b8287005e084414d8ef718b608da1e1c02f04210c2e11b8287005e084411b830b1e060a6c1e1430b846e0a1c065802f0b96109c2128eff1df61c7c10c82df193a0c2c7738481225641dc103430b805e08dc143871f0432321464180e306160c1477b91d3101932761ea87c71c751c7e2e58567084a3bec2138eff046e0a1c065802f0226094477882931dee0d5469582df19423b9a2e5c237050e008c014802f022603041288ef105263bdc1098cb519390c262be8cae85f7141477f42379dde0a2c779811300520a1c11b82971dee008c06082911de200bc38f82bd1a8108de77782911de20a2c77982971dee0a647818287019600bc0898c851906109c77f835506a2094416f82d51dd60d5c1b285cb0a1a0bec18482371dcd322e0ca8cb697ff0644775480d85263bc2360c19d101a4a04357918d224e44dc086801124d632342b386c0901b06740038003007a043477686df209a1db42b3926a897f0a6c8b04385878e0e142b3856b0ade3c0477783f1209a3bf477684bf23310e161ba83c706070f048ae877b2331018677c837501060f1c089842317fe3c0c775806100c6031c64a9291254a0a847778ef11dee15bc0c9945519190186041842317fe3c0c77c8113190a320c71d83f7191e159c2b78eef209a0a7c948880d1dda018482c8e57042600bc658838506063b9a5ffc42302260a8c64a93b881bb0b5407180dc97d7) (q (ReplayFast.packedGroup 6 0xc9a3a7d0ab05d51c9e32587098c6e4812382c1ed0d8d1b9e33d82cf0fa51b669e884ab1cdd1b1e31e87930d0a1ebc39986c68d9f17740f887ab0e561b1ea0f854e8d83032431788b28d7f1244917444b97662e842488b928307112c0c1468fa11a002a338c4f50bad009615781ad0ce2009434791e7048100960d684270a060abc0d686710d7e0cb40c580250bee1474097837080cf10dc3249060804b06b4213850500ce009419681ad055e109c266835506320dc496f8b3f068a0afca2246bf855e2e22355c191036d1a3e0d682af165e01fc338d18706a11856290864d0c29182e16588908be7111c2098b0b08e5179e2ec8fc480c314bc064802322d2073c02b827100c117862bc88a88b970e9c2b2458f8b1e191c8be429d88460a722dfc15b02c2069c26845bb89ca445a2bfc31906d515ee2d88d0a8aeb0cd45a0451b8f02182c2a644fda68a1aac9df44f386564c82204c59d174d101e27c8fc087c700cc124824f055220621f0c1ed05fe0b721edc4971a050f6629e80c8870b0e141ec8e91043a3e421ecc22704363a3a1c2cf891d1a08847c34377805e006c0fe4373a796153a115c67b26a5087e1b9821f28ea14347d482251d49087ea39822b043e143475a437386e63e3c2868fcc86e70dcc10e8f950a1a3faa1b9ce9d0a1a3b921a9c4b30caa19c21a7c5ed16290d063059048861717a49734303865e061217fd13f0aa10bee38491fa856f09fc8c9841c854b108420e829d86fe32ca128c08300ce0ab496942438c4a18cc1884237865a0daa0eac06703a9086627280f3237a11920d4c3c7014d044e0f08d6681cb167461040df835a140a064c4130bad018604f80ab2102092a01ed053058900a661c905311e1002e196836c80130ddc70e40038006037c05680ab014a0024777828b05320d040d440098006018471d80091dee0a3477980290079000e06480031dde002662d800b1dce037c05580611c76084410b8eeb1a0a1f32001c0c900163b9c06f80ad015602940308e3b04420d0410e8ef31e023bb477a83651dd60644004913922c21abc8ae80e5000e000c347820924d500260058ee71dd6064403c807718960022072c061250238ea064c00b1dce018471d8ef7033a044c77980c91dde0b94112821d1e02039477640c982263bcc0648ef7007b018471d91d11dda00f40058ee7033a34fc77883e31919044e06480611c76089c11081131dda0734777411581560842089c0df0156018471d822104223bba064c1131dde018406f8115019107560e6876e822b01840148e3a82270b7c0058ee71dee06740308e3b043a08941108eed1e023bcc072c00922721a3c3578003250100260058ee700c238ec03c80091de204346a290751df21ad435d400b81ca002c089811d022a102477b41158016044c08e82df04323bbc08a80611c7608747768eeb0326323c1128ef91e0235140ea8ef08433002c089872702390766248849716850396779806101be0ac406440df81be03947778061044238ea072c0df01ca0ab486c40e581be018471d80e5045a3c02072c0df00c238ec07285670af23c0c14782271dda1b642f340e581be018471d8e39044e3bb206fcef301be018471d83d501ca076477d41d5991a465c72340e583aa044c04192911dde018471d80e51e0208747768c8519061a2c13a81fb0417156c21041d98ec64a1a0eacc85190607640ea8eb883b3094c07280df1e02018471d8c85190617dc781868b04da09d47788eed03862fac3a78eff0b820c2a0eacc591de9037e06f8eef022b039478085f70ade3c0a06fc56701bd03960308e3b022a159c0ea80e481bf018406f8e3a83ab15b408ac0611c76045403382251ddd04568a380611c76002c6428c83044a08ac7778eed1dea47440e682ff05e61dbc6478ef881cb037c77740e183b2084a030c11300c6451c0728f03022a07540308ef3054617bc060406183aa04542b380e51e060184780914700c6044c1e9820b055a030421280e11df61dec1bd945483ab04542b380e51e060184780914700c6002c6428c830156031c77983d303aa3bbc2bf82291dda3bd40288d19039a0bcc01a876f06e63be41e0915d0bc107560308f01015a02ac8a38340822b0184780914703aa3bbc08a80ab015a0d0208ac0611e020754777856d01ca3c0c8a38eeb00c6044c1058ef3054604540608efb07a6109c1bd83031dfd082e777806104463c020eac0e51e0601848a38eeb00c6044c15688a920b2483471c8cd31de20074776820b018201c41e381d51dd6039478184271dfe143403c8431196e1df414486f91de606ec1ab8eb88417018478080c7198d0546147916081cb177c2fc806180c23bcc63f85bf1dce3bac61f800d83220f4423d80e5001a51f2072c3d101c901868a381511e06018477a41519dd6044c08a834f1df501868a3815118f23be47758385069e3bfc0308efa82a331e477c85bf1dce04c477e847b1dfa0f6c77585110b7e3b9c0c88b8b0a360d3c1ba85bb1df6108c1ec4115884a0a8c64a40e5832211ec2dd40e387921fda070ceeb084e3bfc3e3919881bf395c014cef505be0bf417b8ee70d823bda011c52f0ac5003e0ca8e3680173bac007800b1e06094401180df1dce08dc0658c708017002c77f800f0046037c7738237019600a408980e11de63bac0c887cd1c76) (ReplayFast.packedGroup 6 0xd3e00b834e9f1b005c7c64d35802e34d2280c0170a0143f600b90fca22f005ca054257802e095a846c017283141ae00b942a9aa7005c6a94d23802e348a597c017165d40ee00b908c9b27005c83540c1802e030201ac017006931c600b903a926f13ac63844e78f12426a176c4e509c224da0b5cc6d09a905361ad823505620eba046c2cf1bfe0cd41768d9306ba034c0b5814d011a139a884c32d0ffd44160f6852105924c1c92650fb90ae44fc73650f98962147286cc32f013a107c0c483ff26f5434604f801f20d942fe29a9108897312e48fd45418dce150440144b989721eca42fc85f210142c62468b92a15f18d427ac01709e942ae2098d5709aa4154227815aa0a319e48285079873e11ba83bc3750725163e165858ea0eb0cb41b84017802e4a4a839c4370dcd3f9e7e38ee1043a3f9a7ddcf8b0a1a3eea834c21b18ad3a4e749850d1d99005e3a4801686fb1f5c1df837d08b9419e21b8d329ecf13a49af4255866a095481b4f659ece3d92832c49118e141861c58dc29d1f0b2474750358a420f827adc4811eb51aa624686a91e6f139479b501989ca426a7fbc6530cdd3d8e2b78fbe916310dc4584f37891a21d2615c2271d652eae7b38f62974b2e94615859f17552e962cc85931749189e31886270c5a18cc2c393bb1e6d35761538d5c900b20142db4feb876248da2b0c5b30cd6188c2b04db18b5e12ac6d84fcd8a6607342af4f2f866a4d148348e729e1f0b2c39587510fa6078428f855e9c83013c03849e1926a278259ccf2f1e1e05c40b38f04910b4e5453a47218d120dc225cc72104c50b6e8fc83b882bf221407982da822b01440e684b900e202ac71c81150e1607fc0fc881702bd022e045842e82bf3bcc59c40e381c6057a08ac051097201c40558e39039a04547208051097201c40558e39039a49ea071c0e30dbd003e286800e9f8b192494e408ba2e2022a7cad03b08e53d9e240847b204d12e625c8f95039a3d9c0e68808897316c425c4b45887e2d127d4c67f0c6a1136227844d00693d9e02881ff0a5a3d9a701c62f1c052026404920d0bfd39060e68e4103fd3e560e68051074e07fa7c8c05103fd12e602884b89f1f11ac8334f719c8a34842b14f5180ae07fa7a6c67b166914f629e82470ba53d2e7a58197032206747b84f4b9e96063c0cc8f509e973d347a54f898c7a1394079922481d3113c0744e75810239d2007c00f18753e1e5548ad5077a2b126f7cdef123d3bb629081ed1dd93d662758b929e67447432e410989d610fc3a58485027e04240d74f098932125c4e64115822a01c2031c063009e4df2781c1e927b53c0615394389dff299c2468a5a9dfb109c2fe4efb873242fa77cc0790512458270ec601083a03143f9439d8b623874446839c86e7177415a81e906e53bde0d38423219e00c482e47f3883a1fcc20c4ef583da215c2c993649de74af42d18ef184ea1802777c1e10ea13bb62c985509dd74d9c3178d66867f0b5419f4ee9865e25f2773c4a91b951d3e3a7835c9dcb441c88c4edb8cf219ec5124eb5828a37fa624c33518923cf2752c63920e53a46139827b0ac6105c2eb4e8f8c9648aa5cac93709be2e52735c6371cd53a3615b85fc9d13165c2d08a489ce7191c2cb865e9ce33ee4801821b1fb539be4b68497129d39362ce8974816f02dc1ae4e47866a0b3c16c87290e661cac39a87eb0ea642b271dd12106a108a611487509c6f2f1c0798a6c8427084c82c829f04fd387670e907e820f00c400f81069c5f383416e4e1d9a6a07dc2b24e1b828a4ed48ef42ab84860aac66348f7941623dc0798a869c1b28b448f80f3161137be6f789309c0b40645164e0381d221fa6ffc335064d37be19a890c9bcf13844754de5859624a60f68d289247248c27284e1125137566b68a7a9ba729bc47681b314712da691f8b689b7f29fc48d80f3160936e64f6827e9b57033436945cf8b9e18d26ccc29705263f3a16dd10705b535b65ec926f12e9357e09f8d5e965728a45808b1f123233dc5954d5d8c4e187c316863323612b963288ae49ab303ec08180349a9f13849934d4d89ba35326a5c40f28a1098e2ed8262836b06440da417b89ca05ea670c4e319c10d4e18e83529a8b19f494c4829a26220a26a0c07d20c934de33e8dba847b0afc11e4d1588ee46a2428c31910a1068e0d190fa8c7718ec68a4d338c764552694c5d9278533b631e8cec9a4b17648a94d1d8bb64f1268cc5d9278d099e2ee82669a0b177473841b9865606e2681c50727a533ee169935c99ef13949664ce7811e478a66cc05b21611336266906c99a70aa42e68cf4998f189472643e587a20f9265bc10501fa21fa65ac2ab042d32c69338874995f04040538ca3895235b2650c88f0985129e253862519f132762d983a720fe188ca094c958c9e4d12642c5af2365320e109904d0a66157a63fc5a9063e456a638d1f1245d316e0e790ae98970afc91181b8987f194c92791b723f20ab468c4bff89c61e025f5c4a91b892e2e196932081c71db4071457f865a15fa58ac20d03bd23c61cd846e915314849df4891866a0c9c0b391b4911f0ffc20c488581e64c6a42fc3b900b21072051c0a307164ae43f092d10fbd20665a880f312612036857827e8fef14bc05387db874e361a3e3c07923451dbe02e94568ed7138c4644763828a))) (q (ReplayFast.packedGroup 6 0x2bce3ed86230c5218bc2e5864124822bcc8cd4b83973624e45c192cd14912cfe5ee889512f120a61d88dc726cd1f262b283a11aa51e362c692408e7b451c2c6872d9fe20ec47f5907f0be314cc6ac42f58b420bd22c1d05d1c76180420e82771fe515fe2fc930f1c390ff62ee822a87bb0e6c3f942d5a0b238e413e406380c6075e2ce81d6854b0cb49c241dd848603820ebc597185904262ce85a1232d01b60ee85d480c701b42c68063069217c2031c58d00da490c92091470c0215fc16180630bf214642138d9309f20ff415240638cae01b418c858d0212180416182bb0afe196c8a382d50e7a030408d836b1fd20c4418686870d12075c1ee810700c61f221eec11b0cb6440a16ac06d02121cf418c91470b1a180481d811b0cae0c4416982d506d61a243438fe90afe0f740838d2100c60fda1eec58d00da1cf418c91470c0240ec08d92410afe458c9a3813282131634036924324820c642c180bb01520d2408d824d06d6090c7f486870e5a040c084807107b9042625481088e5b04cc09b8473095251b22f8c72d228e163481d86008b07451c036858d0c021cb481d457d971e2e721eec58d0bf217bc30082c3081e0d240c69241228e15f421090eb02fa432434986d70d9633c41ee91568afb190c32b805d08d60e7c963906b18b20c241874485888e2c2a207d1470b1a40ec7fe80c087fb434470e43ada4164d4a1cdc0a927650c161958c4a811f204c27189e080db0eb4204808f0952451c2c6806d041a0c1417b83f30736356409b406d8812023c1d692e70be217bc25491470b1a01b41fd8b3f1ca221fc037811901f6380c06043f9804220a21d6c409011e12a48a3858d258217bc1d6811b256a0fcc914839b258e08342be80e2875b102404792c10bde17c425491470b1a030403783a507f901b6254806d075a0fe21ccc3a507e508a62ce8c108213190c8a3858d07e64ad41cd8f8c81c7190c6388f8c811f023c27484090ace0b7c3a4922f2416198490287e10fbe1fa491b80e50f061e343d291e1086e1384693887501c61212047c4092416160c33087eb0eae023c199858d25aa48d2047c109011e14d42f490b6841f19ec706408f82121024114820d041e451c207808f073110a644a89748733102479085831902163430082b1246e03942708e36811f0e64047440f881610a2047d0ff0182023c673840f006938de90586610fc21e0c902921301ca484443a93530366151c4ba4399823648fa084c4090616102408485ef25cd04262048c810732250c114820f0b06451c86280c11286482c33087df0f1a1f8439c8783240a48dc072909b021238dc4b250c5a416160c33087e10f061634037920507ee48dc1c5887487331cf411484092416160c64086610fc21e0c1078399240a48dc74f909b22aa16348ed43998126431420e8399196548469089212a48717a42fc44298bde10a291fc155035d160e640922e8453102490586570b1a160c640922f1e4219843f087eb0e561e0c3ab923f0666481491b923501ca10dc2708e8308ba151c53d8229165948fe32b858d247e3944450c8a1061d48fe20486570b1a394422883faa46f16745ec522fa45e1674938523586b6484a917c59d25b548962ce8a00a42716745b8520b8c9248162ce8bfca3f308348f8847108de0e7c6ac51f1889231c46ac83b308e9479e28181a709ad478e3178cb708e1023e26a815501821074268808f0899474e13e8f51050110262d08408a3a301547f94e03834a380a8e5d30514fd3dbe7b784709bcf13946f3493789b624da70dc4df1c3546f62729212a36b12846e240e982ae03a283ac677185d3cce1a480c0971b512427289668607138c52342ed85da0c0c4994b7f804e2eca225c67d27310c0e17684e316fd009e558864b0606009c71f8ba7127e112c7bc8ba109c62e3432185d90bba2ec47e589d2889724fc3258b871e662e44330844b0fc1150621c85409e672e9c2008b87127e192c22587e10b3a1972225c72b27622932181c0270aea3ccc5588f7908960c0a5c6c59d0e112e065c68b809a3742c45c34303927e2d048e58ba0846f41d411b8ddb035a1462013c027065a0c0c79991b5090e346c31590c6a36b0cb43218d890c6e38fc57e8ba715622e845d8864b0bb2148c33087e10dce10d452692f727ea274c26d84f317313cce1818ab1174e2e4452681ed1039208e2ec882286070c0c5584327846a08f2181c64b15fa2e9c200859d149a07b479940278aea2ac40138afd174e3de4225903d0fc21cfc1938101027e0c0c4e992f71499009e5588afd174e009c5c351b3813a061a013ca4d1726123401392f701d637744e945859a7e161254cc0f3245515d68d88a99236215d457351b195fa0cd4558424f83b6093a8d4c63921c5468e16185fca33f138c3844937892224da8cec3310d15028e29086470c6e028a8cbc597174505e60bc84c692bb0e2c07593828f531ea43de895ca32b31c423848fb91f6138c55451898472336a8b8c2cb1a3945be89e915581d637728a9c38b226b49dc4394a439486291a896d11b14fd44ae197919ea24318bc2c5511d834a06127cad13f1dd9005e00b8f949ceb005c73a4fa9802e3ea2226c0170899380e00b8e0299b3005c66c4d59802e35621cec017073932de00b8cb68ce3005c338487f802e21fa347c0170d1d) (q (ReplayFast.packedGroup 6 0x192c1648455256d1a7697284ba897b2d244de92e5146112ee0258d9b0a4619dc89e81e510e60de4068869d0d321c5c22284bb097a170c66d8dff052a46128cbc5d9232d466e5078ab926de266a8cbd3e90a464d0c8b1c1e10716107a8abc5d91e69454e21b925297ff23745ff8a14a273176ca1e51359b1e28d288bcac726de2672881c1e101d647722a2c81d0716151489a50ff8c7a4b5a7c7c32b280d2e960848ba49e5f191c7974ae58c922b921a0c6030681379e1c08f8e816702b405945318a62379a875c44927e14366343804d009e062a650c4db1941434631e92d09a631384698451b8c72146a27ec64f09f90f6e27083da900f1fc44034c3f8b4a30fa641c29f1905185631c861486831a041a050c9832a44e2838c63d260d275e33d9070892b275c24a50c58bba4f52059c0b3222d17263d5863726de148c88a899d132e0e2c32492d0804f196c013441fa256172420f50b1866a26da68ec2c91a39418633187e10e561eac33b852322a64452784d06126b1275ea218f090936275a850d013213704e42ee811088ab18dc291932f08aa1a8268dcd1b092612645e05073923e137c58e506f984e13845f0501f97b213846104ffda692136c26f896c92bf136c271895e9fd324ac26f8b5e9f532ae42708ad29f2f230c271899e956b2ad427093f89f132d0c79a8924968b2d145a14f6d8c6e1e0438487a70c0a1924325854d158d3dae1c590d89e532af4507899b27be2a1a789c1ad1bb504ee09d854718cd14ae295852927513c460758d8e9e0f42844f94e8991fa123447f4e4d942a125c5074bcb97961384272896897972f2c27189489c6f03cc84d4deb892e4b126accad309c62412556d2eb157123c6324864b158d151e09e80d702750bb61a681392542374c7cb40e581ca0bb42c684a90731054e2548471095223c46ac40e585da151c072927300c61634920834d155a196c1908deb1bd2415a08bc153022e06ba710c75125c62a3a676c52520e52ef624b8bbc971f2e3c24b93188a8f03942c685830a8d24e602a868a8a8f0bb43a4893900c63f1491786610fc2393491b9205112a3cd4354854714f5189e30f8626983b3c4c7838f111ed92f2696d9270884b192c98140e581ca1094176858d0b962e368c593a30fb5039607281d697072f7424b8c2295772b5424b8aba884b0394176858d0c02489c2fc81d7084a2e0a12cc05704b12e0e2e583a71872106a1d6c81d146d03961d680e5277a0bb2072c2ed0b4e03925b9c64120a50396176874901c910265b684e116a1039620480e509c248da204c4090e920bb2400cad9092e2b022e3c0ab015202b41aa868e88130bb42d392e70bbe10243258f21244a039491b84970cc238843f08e372395102679080630b8e10244d2880115bd2b767948ab709c623f2567c5d9140d269656789a10bb22692567c5db0bba2b72556c0630b3a04e23dec5db185d10263de85c7047210223f8d33726c11ef6031859d151d1cf62548dc289434fac4ec85db17a9103e33b897a875b0bb42d382ed075a103c2ce88d309ca138c4ec946113e5103e176859d081e1cf4243903d0fc21cac9bb88ed09ca138c52a84a114dd1cf62c683990a3a51245c68bc8881f018c48284e509c6137c39e8ad3236a2b3a1d6c2ed075a472c20784090c96167446987bd090e4d5c96580eb1dce27623dec2ed0b1a14741cc89f3259a2762207c2ed0b1a176c2ee85c712e2079c40e84870a3a0e6460e92cd17a90eb61d684090c960bb42c6893926a6121c28e8399245d1026031859d13410eb61d682ed0c6e163449c879b0f021d4c8478409090e14741cc840f0b3a4ddc51c8dd31971103e2e3840f0e7910269a9864b0811103e33b80630b3a470450b8f8912091026031859d238233b450b43ad875a163449c82ed25ce17bc30082c3081e1d24710922f074a3b9c8758420875b171c49c82ed25ce177c03186370fe21ef41d693f307fe102249cc59d20e90eb6176874900c61cf41d684970b3a2b4a39ec0630b3a2ae21d6c5c70cee0eb22e3c0630b3a2b72204cf6b0b8e08e45474307955a176c4cc42ed85da1cf420442ed96e60c1c49c82ed266124e61838e8885db165c2d082ed060e24e4200889485db168418382ec96e7196c0538408938b2dcc2ed89c485db0bb42cb8b82890b12146cf4ebfa0de4e82183c58d08123afc18385a1170d0c1e183849921610c1e20492bd03c2018c1834fa394b620745604f8594fe176c4c34f3189ca4bd2794c4e52611139e8a880f309ce1cc2779c49309322ee2728c2391e6138de39593769c0704bc1b54d03876215925e1cd03178613744f54de7874241fa6e3c0950839364e02b805b0315354e6f388e509c6294a579c3a708410d861d8907e85eb0d84345406380c616342c180630b1a0bd42fc92190c022bcc16285a7234a339e29787da95e716340318af305e932ae6ac912889f313e428c42f580c6163417a85838c8217e43008583195610949138d0b04ea3622655c2bf083a407c5ac45838c020afc2fc8641267a4af42f78ef307421a2c2c1817e85eb018c32d80a705ea4af486a933d257a017c29686570c82451c2c6858720d608342fc86011c3a3ea42f485ef187232aa625cf291f0a05a47d14b9d86320d2408d830c971f2f442488bc083b307645aa848d168d096604f8c3904b1) (ReplayFast.packedGroup 6 0x78e7bc80ef01ca16f42a281e31ba64a5451441e38c96039432f87df0e6a1f8439581e30d4e0cd458741e38c96039432f87df0e6a1f8439581e30d4e0cd458f41e38c96197c3f0872b227a500c02387df0e6a0b243f587570fd21e9437686770c6e1a6407686a5214a442c67482b30436078c19e82ef224611f429486a08d33192c32f87df0e6a1f8439586a7066a24622a2c0e501de16f4325865f0fc21cac33b93430a8a0e649ac933f096e114c32580e50cbe1fac3ab87e10e7e023451345bd8c96197c3f0872b236a45bc53d44bd866a37fc0b38d1e86070c0c47144458c96121c1d6932f002a3c241cc43ad875a4d3c5f743ad89262e9a1ccc6770bb21c9a1c9c1010c96197c3f086370a464d0c830838b2696363c21a86e7144e136c512422b8716363a0ecd12f288247c49b340ef81de07641d686770c96039432f87e10e5608ac1cc84450bb60e4c79a937711c111164c188c7276226f21cccf7903b108ae325865f0fc21cac32d832104560e4c222839914651116325865f04560e4c3f086770c6e10dc2468445125a13944708921121e168c7874445895e16c480e43938fc21cac5188b4325c6078495e85cb124908ae325865f0fc21cac25287fd088a08ac2498393146511163958a2f07271a64971422b943e129480e85a3045610d43179253076e21aca208c70845712949b341d196a62d12077c393075a0394325865f0fc21eac395822b088a03bc0e889c5146107460e891da888b19dc325865f0fc21cac11585bd265e176422284bd08b618ea115ca3912564ec45a440ef84a60f1c325865f0fc21efc3d587df0cee18dc2ec85231b364cbc8fd838b009616f44df88e1146628c4077848d08b610dc1c6841904561a841ff82d119b6170c34a8295275526fe325932f0cbe1f843d591fb00961efc6cd85230bb21f7c33b86370592079439387d31f1211540688441210516f63c18e5f11c228cc80c8a30872707641d680e5137e192c32f87e10e72129433b839301d6459c2388475086a0e2c9978b5714722cf45af8fe909264dd443985bd1ece14521c9c64b0cbe1f8439586770c6e0e4c89e85d9265e23843cd838b09be370c51a49bf81ca3b9c325865f0fc21cac0758393143e4512492c925166d248e33b913883b307641d680e5206226fc4e18923125b192c32e87e10f0624b45198a2f146228ec83e492d8c9619743f0872b25c6078495e892127622cdc5a18925877a2d2a490c921124a0ef449649c3937e2a4c5198a2f0762270a549c0e50c9640c432e920b0fc126fe072864b206219743f089bf152628bc51c9251146126fe072864b0cee2d944708a371472138c4df4b6581ca40c48308b7083b30eb4a2981d887334ec449241d9875a19dc32580e50732076432e87e11526238451c915714612a4e4918a93168f19dc31b92b08733039425486ad073210d42d58a1f24a62dd2549cb65169233dc49549bf8bb21c221d6c3ad138226fa51dc38b13870ef499e8a3a93831d244d449bf937e03941d689c30e92192c22981d11381270e07589c2938b38d451749c38cee192c07286370cbe1f8439589c3227a111451c84370a46287c3e949c38c961cac3df913d147228cc2469196937f03941d68749137e3de40e849bf8c9626fc4e0cddd0cba1f843d5872b138526fe32580eb0202481c51843ad875a27044d4c65b014d1b4654986d0875b2704072864b075a076432e87df0cee26a45a38b55086e169c5b3852520e228da4d4c9c101ca192c1d681d90cba1f8433b86370b4e2da41ed92730bb627144df8ced13512da62e581e1103a28c24e0c3ad1382039432581d90cba1f8431b8b4716aa2d9421b85230dce2bb24e0c0e50c960eb40ec865d0fc227045b44ca1813a34c25b4c0e50c9619dc5b48b4907b637749894b698c9619743f087bf0e5619dc2ec919707b612f24e0c78301d6399c5188d2714650eb61d693bd20610eb64e0810116d247740f083ac96d30394325865d0fc21ce408083b123ba4d2c6c781e1086a207451a8a3309d632824e0c0e50c9619743f087bf0e561eac89a8b6516d2148c88a91fb0716078420f89c0a26b03940808b710cee192c2ec9061265e4d4c1c584db22694936a268a0ea2ef367c6e180eb0716245a5f2c0e50c9619dc384469983c23baa2aec95309be2f92222ca33137e34745ab4393a27a28e200ac64b0cbe1f84395913d2806011c16487bf0cee18dc2ec85231b364cbc0f2855d1e6a1c9c3e980ed09be0de434c8015088a1d8424983928ffb16c48bb455d808e197c3f087bf0cee18dc2918d9b265e07943e980d106f215743fe523f8cbe1f843df85d90a464cbc8b19048a46f07d42b14a1f8592287a8a2c65f0fc219dc31b8523265e1f4c1c59144a46b0f1c85d50b181ca1a9c9bb90b097ab2f54912c1ed25c52ffe33187e30cee18dc5ff8ead244a3562917d273014d48a629191c322c64452912c5230bb207b48e146a78c964b8c353921384364e828a2c435228948460f091dca4171cac97191032279172e2d885ca81fb041407e8d34a40b08847ff51e189c63ab28edc64b0cba1f843d581ed23f5270e8ed89c326ee28e28edd1fb03da07a44c151b58c9619743f087bf232d3e5e0728637134a1e6c6ac8f9726de2ffa81ec4e128ed287e1678a1e938328dc97289c08e2f176481e87df0cee)))) (q (q (ReplayFast.packedGroup 6 0x146e248851b0bb22b1a34ac0150cee039475685d915bd1a361c58f6c8a834c5455c451b8c6e19dc3c087e31f8a197a214c65f0c92445c75440158852005453f851b002a29fc16480e50c96197c3f0872b08524dfc4e3451b8c96039432f87e10e561f7c39a90b088fb197c3f087e30f56146a222c7830a8110a621480150c96039453f82c908fa1a3434a922b1b7e192c32f87df0e6a1f8439584448d2b005453f842908fa1a34164864b01ca1a54497468d8592192c07281d9090e48ac881881c88fb005453f82c90852192c072868d0cbe48ac3f0872b08fa1a640798bd48d3325c432580e50cbe1f84395922514fd11f632580e50cbe1f8439f87ab14fe0b2491580eb0fc6500c32d86371dce1a6434e84a522ce44a423a843507163c843e98b7f0d4e11f42a18bf916521b9e24988908d4f137c0b78dff16351a7653f82c90c96039432f87e10e7e1cac915865b16fe2fc4448922516511a66072864b0cbe1f84395922512e11a3653f868d16dd1a5654c8b4c8d1b192c072865f0fc21cac912447d81ca11f47b6450f902e0a1223ec51b181d118e30784628853005432580e50cbe1f84395916f14fd0e760fb8016872f1d24170c09d0842377428e8d0706fe1dba0f9d119100603ac7b540ef8a464cbc8b191fa81a3366c2e18cdb052a4eb2047cc0909be259a00ac015011e03442008487072603bc41485b1148503be24d933881a3023c00a80e5280607842438eeb0b96346a047c01501de023c06882e10c96039432f87df0e6a1f843c18397038207cc99e838b11ea296c79b8a6683e7192c072865f0fc219dc0f984291e6a176c2878988872f160c51685a31e7a29f2170c0ef01a2005404782e085c74ddc4ef42e18c96039432f87df2806078495e87e10e5644f439a8b3f1e7a383206bc749014d034632d80d10e92029c00a40d1811e005432580ef01ca197c3f0872b0dda19dc32d869501ae070425a82e1280644f40f08047257a0342170c64b01ca197c3f087830cee354c39385db1f0a2624287937910e907063ed85cb0a6644ec57940d78d2a023c00a864b01de039432f87df0e6a1f843c186770cb6094c1cb8d5301ae12d4190901d0b460b8480a81c11ca63f6c10483c914910b861c581f310ea298c79e8a2283e7293c52083bd14ad07067dc85a31bea190429f8563202a18bc311804b0f5a3f6c1ba81c103e61c043b083c90729035e32580e50cbe1fac3ab87df0cb618dc2d885a70fb60e9c84f85cb0642147c80b839d1ca640747ef80d71e8a11f422b86a105c20b8c1ad8f610442049c767447d9cf2295a06bc0d7025a3d8476782e504420d6a1cbc64b0cbe1f8439586ed0cb6500c89e81e1008e4af42e584b501a30c84068838b08fa0e5c1048bca88fb192c75f8fdb0666395c7cc43978c96197c3f08783072e225443a820912ad0e5e32594030e9a0de410d86a486f325044a483bd126503466fa913d0c8214fc2b1847d202a18bc28f862310e61eb406883791fb60e5c0e3874d0eb61a34674880e885310a44714695802a16f632d85458976029a294c98709c22632287c5db13220ef44c244bb8fb6172c299918b245e07e223ec563202a147c22b88728733205c63c8284811f3de4047801501de039432d8caf073110a647383bd11dd0e6647a839914be06cc94a8a2287330ec499e864b0cbe1fa43d287e10dda18dc1cc842914e229a4292843f0dce289a214d10b036613ac94a8a2487330ec499e8beb088e363c0758177148e0ef45384177a216357c0bb408f81ca0054046c64b0cbe1f84395913d01d64844a01401581ca023c04680151dfd0e4e6f58a4f0922294a00ac01506772f243a482ed9de62e02046c08f01de03941cc8393011a29ec325865f0fc2176433b864b0e92296c79a925111c5023607285070852192c32f87e10e5644f4a0180470fd61d5c3df873f0cee176429193431b360bb468e81e50e2e4adc43980ed09be05cc25d8441011a460434a833b0e261dcc8c2840319b50e4e1c98a7b07260e6404780ef0e92192c072865f0fc21efc8cb802724a2261c7288a208727192c07780e50cbe1f84395816505da0e4a1ccc08f01de039432d847d0a1e354c1cc8dd3252a2caa287c47d011e03bc072850f085310a45ec450f8c96197c3f087eb0eae1cfc1768717168e138c26f808d122511f623e808f01ca143c5378a6114aa10dc2948ca1260914a653784e117c9143e077847d0c96039432f87e10e560e4e8b7839288fb0594047864b01de039433b85d905da1c2432580e50cbe1f843df87df0cee465c22182cf1ca211544c344439442138451342ed8c964fa49a1804b0cbe1f843df8d9b0a46176439f872b0cee44f40f292b710e61c5c34e844108861fe20f1c1011bb9023e07781e3011e3de432580e50cbe1fac3ab87e10e5619dc1768f070bb632e49bb87270a1e29ba176c4870cee192c2ec8523265e412400a87270716278426d8dc314b9023e7bc81e301de039417683930cee192c2ec93e9011e1c9a176c0e505da0e4e1c9898f1ca228a21c9c64b0cbe1f7c39a87e10e56500c1c98445866a1a9a1c9d37725e10bb633b85d907261c9a0f1cf7901ca196c19081e308fa192c32f87e10e5611147738beb01d644f49ac839905d911f6243864b02023de423a8d9f09f60e2c09e932f075a0fbc81085091841) (q (ReplayFast.packedGroup 6 0x12244ac495f8b1a3104072408f92be023a4c6c3d51d6d0e0e1c185629307007404f4971977e2f6c1de8b8487070e0c9244967a6b6027a4a4c34f0ba50f8e27a83e30069134e93f8b8909a5212e302884a9283147c2e848ff9e624b22192c32509ca23fa496c92d09ca137c4ea49139bfe244c81b493387d64202497c6470c962aea496c8cb09ba233a495c4e1163d249657684e115d124861c585f2922708d409f86c0921f0f5474a4901874a1082203c407018123fe26e896491f70f5472748f98916253241ad4371619150639385408a7714ec1f1c3e3106923de5928b6d066a2b62471c4bb0ae920a64148c2291c319e45e348c787aa3b62435c3d51da9212e31c92a88ba351142e848458cf219ec58b4837a3aa304241ac4110bad20a660a84eb1801203e6148c1909d6301a3fed2c708410f6e32583da8d2f063c0c8869721ee1a8a3fcc29f23411d363a68e588f6b0f241ea8ed28f5b00c41dc477387aa3b022c2c5e90b0a36d23b0c5e9217d1d6e29985628e9b2ce410e8c1c8d4f0f4435347178bd2162a05ccd3f0bc202e2389c3d51d551c061e48e7a86d3438482683688ad715b42b58fe08da336d405c85b68d4f0f54765469d87923b72124c2a904911a662e985d5010613d234ac695238e3a8c1108fb28d2b3f4c6158fa68d1b0f54751466980ba0ee2100c55b040118ee1ea8eb285230a4414c82971ff118261ea8844827704ec1b545e797323d645d045c987921b5a2e1c3d307aa3b3a2dec5a522b512ee1ea921488ab02fc8bf4429835a037c05f8354873b3a743348e98871b19fc88f43398f6a197a00bd1dd225e0ec473e842100ae005ca20809f015a32cc8424325929e137c5e34307936213744d6423b91ea137c53641ef83de23a426e88e483df139426f8a50838323d42728a5a82ef1eac3df9115276e170a089cbb50a2903de6a5906a809708ec41b401580960054571404b81ee044c00a80d11f8a039400a8677022603dc18385db0096230c4cd897f237a2672025c015022603dc072865f0fc21e0c395804b0cb60c842c18ac102ee284447f9151151105de2d88641091a21d41c58421102e0354345889304f217f42f08ebc81ef03dc4e0804a82273de407b40d195821394486404b82ee0054072804b08521f843d591c123f5012e08986830cee005407281c1064a012c32481ef1d522acc44a88fe80970704089801501ca0c9412985230d0619dc32f932f20921f843ef838b00961cac3df924d09ca116c1c6845511ba477c166888f01a10c967e2923e83833f1407280f7094a4cbc1c5846f1b86112476f85148227039400a81130cee070418385d9142e241455c8aad25950c1e38481ef1d590706072801501ee044c33b81c1142e2b1c55c8aad24b218ec0758ddd1349070633b85d90e121d240e041ef8c9218247448ea9212a2aca0e0c6490c6e2a9c2f38ab28227005407280f7094a19dc08985d902ef005456f41138e1219245088e6b01d61a3423a40f782ee044c00a865b01ee070456e84bb1549070624383b103820c1c6e1890309be2b3207bc1770226005407286630fc21cac19c80f703de13841ce41ef941e1d4454340f7822600540bb833915ba03942de8ab5096e059433187e10e7e1cac07b84e1142a079c4cf40f793362a6c5078a871e5207bc16591df04720c9406780f68b7b2b7432d922e8673039400a86630fc21cac1d883390a3607842de8a151206492c26f80eb1b1e2b322dec4e309b623744808f112495146e89791dd1ace03ec0818d3486730ec408091dd1b1e078419c84db073b28543a88a8c8673284c3a88a8a845707a415a84b882ef044c341801501ca05dc115839d1f5239348cd903d114508ae0bb81130d06005433b80e50cc61f843ef87e31f2e0ce41158fa92336148c81e91c284570594080822b0a350ce634184b709b64d54a3b911a8457114c39f872b0456285c4d08a8f25424f7c4258239019e2a4407bc0f706721b42115c7ab0b9244541158a128a372a7c2e48a0c82ef044c341801501ca05dc1ce8fa926da39321cec48703820c1c6ac8a151206137c8bb8acc860f126c26d84e3038224045f588fa83834ef481741778d062ffc0f186630fc21efc3d5868315ba48a47d441138226146c00a867701ca196c40086631d5a1f843ef8783038205dc55b8a15158a46f42a289028383176c00a81131002146c4cd897f133a10dc43a864907164cf44cb89a30a4a43fa0bbc8010cc61fac3ab87e90f4a1f843c181770b7a070441a8a0f1422237443a81b322160e2c8c0835f09de4cf41468a19077a42ea0e0c5bd03822acc67b88fe838316f440086630fbe1f843c18649158246f46a8843710ea0e2c99e89070a4a43fc47b4177941a2a6c54e8cf7086e328447c4113802a146c0898487205e16c44144113802a146c89783b10cee039475685db02ee28544cf9441073a03ac07d8103249634d4089417781ca005433b851b1d5a176c1d88177133a4cf40e089a3077a0c1a0bbc0e5002a198c3f487a50fc21cac37687df225e0ec4a2081d90d2a1a641ce80eb01f6040c0bb8d3514224be46b3439d873a47d20bbc649225e03ac07d810308d234d46b381e1253e23740d98177126e284a34cc015141a4e4493b933d1542149487f8a828d2b0ec4761451b802a19dc07286950a362b4c2ec938f0e11) (ReplayFast.packedGroup 6 0x11f45508bc1077a2f7223ec53f004e3c6432f87e10e7e07045be8ad11d1e28845e3832511d64e02220c5b70c010cf63f0878314da296c5508a4c8653451c20983292102107402c809504f209cc2fe86c10ce205641a741e5930e2a844c540478382005431c88b10e4e197c3f087eb0e561d5c23e854d13f6236c4e48995134e20cc35290a509c603b4747940305920a3419e8605008e150c0f286810fa627a422091228a9b197c3f087ab0bba1534454447d838222c4393801511ba42041c588e10bba2974798847c91c327ec4ef88db19ee2652458c64b07fa3aa2393c1c1002a1c9c1988a929153197c9b787e1047622c2393c1c1002a196c29f872711522376192865f0fc21cac45889df11b64bcc4ca48b1a6de3b6c8b948a9861622a2393c1c1002a22c439385e90a6a49e42fe90b7081a3caa458c51d090e293449f8895170d1c9e0e080150e4e0c9432f87e11162238424c917313bd22c645889951187277c44a88da916317749b78d9714b51c9e32d853f115107062ce81c0894b0c2c0eb420f9cde23a20f7c65f0fc2196c31c8f190e1245cc4ef8069134e26ec22289f08383070433b85d903de083c25287270c962b6448684e312b91c9e10781ef0382129429185d90cee4cbc1c5865f0fc21cac31c895d24ee3ff43e98dc30592121c56c91e11219129610781c10bb219dc53a88f51d52467a107c1ef0c8607042ec8677041e0cac6de84a50bb219dc4ae90730e4e192c9a884df12191c9e2918a710cbd1296754823b0e11083e10781ef03823aa42ec8677265e1c241c5823b094a370a167c5df02ed07be0e081ef0bb24db20f7c2cf0e4e192c0e085230cee07bc52d47278382176433b8a0f09ca28c2167c1c10a4619dc75488df11ba239447382cf116107be51682cf1162299a0e0c1ef03821c9c4bd864316660cac83d8dbd0406051460b47278382190c7e581ee864f257423e89211e3107060f781c1064e2aec571432791860cac84383291e32250c400864b064e1c9a400c90d1002181c56043279286197c3f0872b064e23ac40093b11cdd23ae30388e8864f1cfc39591bb1476078419348e98c72247c4a7890d088a2592194c4131b7a187430d84d109ae42dc0d38dc7069d07060f78a7f065607047548a1d14b6230c53a84970cbe1f84516873f0c723dfc167844514da36f430e861b1166032409f82350651230e67f85ed103647ac28c454d888e104c2f9944f071600bc4a0854c87b73b6c31c88df11ba23a447788e7059e268a0f7c1ef041f0ff49f0940283df07bc53f820f14ea23d475489951e3e138c2ee8708841f3aa44ca85dd1e3e1c2411d89eb0be617a41c5936314f907be0f7820f07b64dbc96e89de87fb4dbc4d343db83de083c6a983db0c9629d4516899514b6125c1fe43db92fe39345058a150bba19ec8f0420f87b62ab44a7890d1e62083a1edc8c111be237447288eb0bba19ec1ed41ef8a7e07bc3a4851d004e121c4618a7f15c6192c32e87e10e561b3c9d889da9187196c29f8ab3064a3f1432e87e10f06230c5018a889187296c90b8a6683df14fc32d8ab503de177446088c3157707b4a0141ef83de14fc4098340956f18e43cd905f1db6263e0f8898e956b25ec559c9eb0bd222a2556c5dd11b529a619582bf14d127ae27c9147234617f43f9840b2075234604d83a922d1233e46784db09be2342467c9eb09c6233a454c4132102387451985b683df22a40f74aa7884640ea550c38f13a92576756847d12ba24b254ed1df0ea203ac2a190ff086a44a254dc0f305ba152c758460588fa0e2c49680eb1b1e4dbc4c78604953314d47c64605a6de437c384447d8c6e11f4302860321c50a9e05d82a7129124b673586030c1a48aa454d36f125914e62c988a885a714e41694a938c863622224c44920f105e626f8178951b14bc74844e789ca139a545c63d220900a6a13802895131b3c4ef45418a823ab2543c2392081280e24c86068b1f26dc2c78a02950725fc4c089911312261c1678521116318dc24688b094e34cbc3f087df07164342203d133288e101a537cc731bbe089c6c54a6999fe177c411484b8c863f2a1a0c34110961c2252fd13f23ad29769b78a5a938329744f08497138129766ec8b8294a34fbc8cc4a4fa7c229321c6c32f0719291e32086350be211c22becbf10af9290e21b90fe94772c2452d8bc72512253a40cc819147d03f631780fd08e51c8e9c48a3b17410416082818a81b7036c7b842d385a62c52127c6570e460d0c890824e94833bf42814a3b89262fd251cc4fb20363b2c1ea85e694670fac28e492f94fe19dc497460781e6181c75d865c8a8f0fbc1f5813d0a8e3482107c64b0cbe1f84395913d041e1c22518cea90e112666a2f8575077a06fa470c8e1093238fa464c8c913324ec44c24a2387d612d2510cacb16b6256c4488b12943f480c0534a1998f22846a25946c941b416475e49f79d963ee410e82271fb6400c2fb943e93ab126440149c78b1a342c07249c59bc23ed24e0cbdd13822f624e1c67d215d270673689de937f27dc2ec89f2933b2694956899c937b14d42c547a98f5247ea497cead125e1c223a7c2cf0e9d26c611a83ff158526969368bd6934710fc9eb40179b06005a4cfd25f179926766018c2509122f7a4cbc21501723f324c7c6790cf626c24a6c96b129a))) (q (ReplayFast.packedGroup 6 0x44602a9056820316342c28ba480d308dc29f865b004a005408080690642009c08b834d116207ec7bc851d090e19743f0833d0d9e04449f08fb482031d24034c53f00d2009c0128015069a196c19081fb022e040424d89e111ee3ed208bc413083a49e440b85b70b8504060128047002a22c432d8321022e09546da85e924f2161469f89bd0c4a07bc080934b082e17f463c8ee283df3a7c0f74069808e4ef4012865b06420a94193825b0bba01a2152c025022e1f8400a85350bd216ac85b82a4864f196c0128321002a045c3f087ab04aa0d3429f908107160c9c80981bf213647da193c53f03f624cc1f789f684ab00941a684fb064e09548084327910a4dbca1242559e32009429f909b02220c9c756936f04a90f8e02983b8854b009429f834d21420a921edc09923e50d56209885e864f3ab48e288a314d509563f587570fc21cfc19384db1426289412a8a34864f1fac3ab87e10e7e28dc50a8255144d0b6e0978ddc854b2adc5e1936f05274c749e48a5284cb2ef44cf4025804a08de072859b0a7e1294013420f889242320dad10d06d500960da8025008e0cb4863905500260404152841708e5077e63889c2836b011c1968025020244741aa8ddb254d053e9b68392822f198c32f864b041d00960238025013a461c15f881b199a0eba012c047211600940239055046e045c0d68fc107fa3a7c32581ee822f011c19681b5004a045c11b80bb049a063405e81df03ca14fc0fd800b029e09942fb85870ece00cc0bf8cb30d1610647078dcf05b601e4149923484cb06d429f92e70b161d9c0198cb3077210620dac6212475053e023832d06d606341ab8165096e21dca108155171e04847018d3d1a1e35847038dc90646053c37a81b4846f011c08b802503be14fc8a385c7046e0d5415792e716f60ff4781864b07b645b211bc32d03ca415432d836b00161a3c2f785f925ce1f3c013823704ca1d9c0178033219a0ee468883e484cb444496742378816107426b8df1096a05f409a41df808e41540128117065a196c29f83e304ca21dc0ef872106d6376c2148fc083bf21dc19681e503f60c9c0058e5703be50840958e03046d0f8e29f825b0bba26fc24b93ea864f11541b283450bf9077e0fd914700161a3c8608e5703bd09969cb865d0fc21eac132832683bf415420581df09a216dc0594327a3f629fc9b7858e84cb14fc4f091c103da0c9c9e4892e83bf415420584d710ee3bec0ab861f03be00d212dc53f272e388c4e041e581fe4f8a0bbc41302aa135208bc047004a422c08b817728b2171c82a8407034e22cc27d4117808e14fc01281fb065a362408b8df71aaa09946bd4117822e011c84594590b8e0a9c1aa81a5065a00946c4853f1a222e3c23e4117808e422c12d8025001650441588099010a51642e3853f03f60cb46c4861f20aa05941b58407031a045c1f181df046a07945bd8f0b078e27846c68d4714a224520f2c0470a7e11f468881e5027e198c3f0873f0d9e33f44dd447d83f635846c58e2704cb14344f041e58cc61f847548d571e3214fc0fd81e506162a0c44281e91b1907963c1871d0a7e009c0f285dd04c9101e8459459069e50d4347425b808e422ca2c85c704b60a9c1aa81a5230d096e023832d1b12002ca08853f03f60094023832d03160dac0958e03171e08de6c58daf043a31ca0bbc1ad1e020d52012c0470a3a1464243802502ee198c3f087ab0e561b3c12d93e123f61d444db4025813a206c0128cfe82ef011c28e84871d5219743f087ab0a3244cc196825b14fe08dc0bb91151a22177c1c581a70bfa2a9c20c425b8a3a4154845851905e244cc19685c7046e101c68881a704b62522222c03324790ff61fe8a1c87b71eac39591fb15c64b8c53f43278c9618e42ee865d130e26044c584450fc1083e56c8491159507068d783f482a715bc7f240b7895247c40a940478b3a0704023848507b6083c00a86391e323ff4193847d0baa18140d980b70c96500c1648d1f0cbe150c19a87e10fa62c7439f843f0dcd02de0d98ad1152e24dc0a2945f016d181655d890c8bab2d8c551893115ea051466f945f0fb111f656c88f712da2c9460681450fb10f6e754865f0fc21cfc51f8a6d145a23d475a8a1c841f011c242894303823c647e2865f0e121f8439f87830baa2e3c23e820f07b623ac7478891161117560e08fc50cbe1fa43d28885147e29d447a8eff221512160e08047002a02bc2099279272e197c3f087e90dda1cfc3d28605088e34b424288b309d2121c09f81a707360d3c20e85d5010a08d43608cfd15ea247c6708b248d8329d451f910b11e918160e08047002a104c93c93970cbe1f843c1873f0c0a00545168a3f12262872302c01507b611f474789131c1911f656e880087b72db45a8881925f9011e23e9461008e070400a854d272e0ca432f83db038200542a693970cbe1f8439f83291e3214fc01386050d82500c3738493087e21cc2a1852112ba137c4bc46e7a8be2c4c3b1895a8d832b2c1de8ae08c0b4e5c32f87df0fc21cfc39581c115a23a3c302896517da1b9c58e460596c22bac54e80a287b71f8439f939714da28fc1ed8a1d1d6a28b223ec1c1002a011c2a6939703820054023854d0e9211f22a6c67d0bd236d42fe805504da1a2a23ec1c1002a011c194865f067a1f843c1853f004e) (q (ReplayFast.packedGroup 6 0x156c21086290062242c10540318ffa30e4018809504a607d42ad8419035e0abc2e483230da91726314890a864743a436586930d920c8c44042af8d9a045437141f58ab610640fa8c390bf9082e34b86b283eb19fc33e82af127506be61c92e88063156c33f867d017a06bc0188cb3083106be2ad90c30c521ff434381f5041630e40d7836d069222420d7c55b187202f405480bb2186222c67886290b9222e40d78c5d121643a436586d50d261b8435983591b6d06be4458c391172063431481af069a0b7c351890b8fb6205a351c88b19e243a436586d50dc21a8c14491b8917319fc27d45c9815202ec283851d0a3231a45c486d50d2617243598c93187522463ed80048ffb1904197809d1bba46cc06c9057071a428c7be80bd0ff921ae43585458b5e151243fd261219d21ae8438531065e1f246ee80d923650cd68a88729212e460c66a89b119f9053619a8ddd01d6477c394872b23061d4c0a68a908f7b49a41cb4719814e16c444844638f12118a36ec28919151b5e3208762860b0cb40dc8d93060918ee07c8069027118661e8886a8b3715e41568e38893f242c0798abe88cf24c45d543cb88ee0f2c68a87690f1e127a1fec4670771084603c8b5c84070f541e88e98838b0f4431d4163896e13ea0a4c59b132500b60fd8d91004f009c53c81ed1325009e53c89fe80131ef45004005803e00c401680330cfa19fc002868d004e0524364820300261b6c010834d21ce115436e8f7d00f61b541ab86cb1cd24ccc0e2844521aa094c00482af165e31748a187248013094c36586e30bf622e42ad87190dae058c0044203803e00c401982570b9105263b38211055a17f2013c01f0d1a0354013858d003e1a3401986190d9205241fe887e8293007c3468033004e163430c86c90c52188449e91ef02921a4c36585750646161c2b682bf040608e44e7493d804e007c34682230da918663b3920904210ff62c686290c4208142c34027804e007c34683fd16fe18642d48ab1003e1a3401982150d9219f41048ba317522bfc524487f950a082457c468d902e01c405690e70ff90ff633f887f172e029c49e83fd0d1921fe31085af0cd61864098866c804f19f400f865b004e0394053868d15fa196c01380a710fe051449f487f8cfe2e62346c88b0c5219f48748d43049e01c42d191a48c4f1a1498f87088bdf1e0c3958f3509ca2a6a2c5c5db1ee915462ed823913de477a1c4c2b503ce098e13183891ea914f623b84811ed110461e8868c873f29343a88afc8613197c3238bac85a73f540fbd2051d8907d60fb81f500690956737894c849f16c4127856318f217f2127c70b0bf9083e156918f061215e41798626841b1dfc4a140e393b2079c52a40978b3a025c074865701c507f6451912c81d3009400a40e3812e190c071867f088e2e2c8788d39002a0b4c07190f1012e2e2c00a84471a7218c443f8cb701d1038e071862f0a3e451c8f18cb708e60e2c04b84871cb644542a881ed14fd038e1278d39012e14fc8a3806901c6083c1cf820d04aa16ac0098d0721ba07f406a8a2b05ee00821cfd147049e34e4034864305a73e341cf90eb0842060434542558d0e4d2c20b9384841b18640988dfc81c7190c0198cfb041a038c65985ef0b15038e0098d072202038a127c0970c8614fc31586332516451c0348c71041a093c8c8858a849f4a2c8a38c710c56190c683824f01c707ec169409780d214d4a2c85e924f236d420880970e2a268c3218d3904a9025e29a867d0a7a0cbc04b80e2934718944de44c19d923b342608e84906f20dc5fe499f89224a8a4c5c5a30b0926067ca885692ff17dca3c42cf8c0217f42c682ce92bb07c45f3495183e20b2c2a949499a363fba4a1c3c90859250689b9127090251ec9224937a01624ce23d84771eb924c623b8f64925f0d344cc8692924334fc72b827e8f5b006c3d642259fc63b5c112902891d73ec497048e987aa3962473c6550cdd2386399861491bb416c16e48d988d2379c1fa48b18b9a17d2454c5ab0b0d22461d580fd20fd21ce5f481328f93223401a81f70f911a761ea869c90cf14cc91b43b78c5e0edc638485f8cfe4a62214c5190afe259c00f83b5083210a4836480189ca38da3ecccc51a691f3e209900680db17dc036442993d610a42fb834506dd1d8e33e90528be316c49958ca31fe217c2036c2bb287e01b45ce903a8e9716cc1a943a3888e370c7b783a320d6291a37ac9750dea29ea393c3a1076a41aa37ac0f317b11b9e12b841c8d83108460586008d1f10fc8284605a58615522f6c34f0bf117ae1c591688bab2f7c2708c248b37277407988d88b1f0cbc43345439dda499c90b452983da4ab227bcdad0c1e46a225cc1e903da14a20eec6550c7e077418644a587aa398a242cc2909c22f8a1d4c0ad081a1fca04cc3a9013245a223eca7309c22962214c4f70a31079619681e4880f29cc74d8a5887fb051457d40c99aae42dc06488b30736069c73a40e9823203a20aad0b71166355c2f585ed02aa0e6c28043db961212e45f0433d82ce1d2a193c4e309b612444a8406d881a01b2152c9fb09c2277a12dca7509c2296a12ac67d153108de40b81ef976e01c2082c8170841025e04b8104822f02ec05e85f482234034a2380c080d300940348047002a19f429f8111013a0cbc8df83db2445) (ReplayFast.packedGroup 6 0x2e441e88b93040e239c41a41a3839e3e4c0918f57025a3aac25a87130f9a12047ee828f0cd20dfca358fd9096e068c745428f896a08b62d792e10032109c2de922682d32e4c1eb8168839f073c7ed83d1045a3e4c2888ba0845b073c7ed83a507ea081c1d28fd7078e073c7ed84530fae1da43c7849d045714447c941cf88da3f5c0bb8453025a3aac01f86bb0d621d7483b417787be04b4755416980e23aaa06cc80f00d220da044cda31b4e1a2a007d483011100061158f1b02d23f6c06c8eab1f2603147e8800f02ee02b40e7806b000205547ea851d01bd0556649815484573e4c06c8eab007205a47ed81770a2201ac35b877f045503667c980c31e3605a47ed800f02ee05043bd877922ba4aac8ba8d3b1e82036400383bf040f11ec100c11f1ead03660618f1b1f2614dc06c4169840e080478d800f1f2605dc1cd850708561de48ba8168840f080478d8eab02ee38447cf40d9815234ec0448e8b01b108060bb80c3018a3aac7e882071fae01640e78ebd00d608b401d8fdf1e820fac23680950401081e0618eab02ee00fc03581cf8d6e1dfc0bb842c801f3f74007850d1f25068e3ac90b8801f3f740078f1b1f2601d40bb8c8b051e05dc1528eab018e3f441448fcf04561dec3bc915d255645d40e78fd906f6081c70f840309023ddc25b81a31ead073e7328fa5039e1602147cfe1051e3f440638eab1f2605dc8cc877b231a3e7a147c07502ee0a3c6458f92801f3f740bb80c51fa23e4c1578fd900f6003c7f0828f1915003e7ec837b1f2603147e880c31d563f740bb85df001e0ebc7eb400f807e4a3c3bd8779001e3dec113875f25560a241ca87a919d50ebe7ec807b1f2603147e88177075e1b747e743af80b2031406180ab1d7a09c467a8dcd0ab6401a157c17708623e4c0618eab02ee096c0628fd105123f3c1478fe1018602546698ebc854b05dc62881771f3d096e3bd8777231a4324000806a845710c40bbc17703eb0f447ed40d99e8203647ec41778e26031c06183d31fa23c6c7c98fdf00ea05a48ba81771fc20a3c1154177818e3f447c980c31e3601d40b486b919263f54361877f0eb245d40fa8fdd02ee3f6474584b70ff6141c2174177818e3f447c980c31e3601d46498fd51b46369c0bb8fcf051208ae877819103fb049c7ab41f581863c6c7c981690d861dfc20a41778b9a357463e8573234905a669d812d1e8103660b281691eee036475741579f9a4eba0aac7770fdd02be215877b22ba4634652409999ca338c345409382ae07f412988ff01263a7c209901f0a5e2b0c2e892630b5e1fda049ce9f012605540fe841324f202bc204809912261d043d38e6c8127024c1574099984613845ee40939d3e026404992ec82af05540fe906f0812096c1c480af964a138458440998132018c242409983fa094c47f8099014e2e342e5409983fa121480f936f04b5024e47f81f5050616340fe8155012641bc1158409203e138415a81e907b5024e0fa88ff050602bc0fe825302aa14ec209815724f216dc04c841d0ce241ac27a80930e2a42dc1a780c902ee046c31290a9062d08ae0aa81fd08122c94115901e850716c405341f58b1a16a42da85af075e07f40aa8461124a110c15282830a4239b40fa837288c31a0c80f825b1dea182c5ee838f17590fe69928e6c869708d486241c3856a079c34187e10fd61c7439581c304d1055674f88ff065a07f41298155069636f40fd83af063235ea1d7c1fd04a612e44f084e101c505560aa802511fe3a7c33f832d223e407a1a5c8ff1d3e19fc5b9415582aa0d2c23e43998e1a39b20aac8ff1d3e19fc5b98155075e0d2e47f8e9f059b19fc884415591fe0cb474f867f0ffe07f41cc81f1211641540aa858d22e203242ea41559d3e23fc82a908b02aa23fc1968e9f0cfe1ffc6de81fd04a60e642ea8239069617ec86082cc869707f412983990baa08e41a182cd83f635ca152cb0309c22c82149c06326dd0a0e4958b008313062411a927c83fb0a0c24283f905060a9416688ff013a0d2c197846103fa07848df80551b7a1a0c14941fd8d06228c0fe93c888c31a0c14988ff065e19fc230868311460e4a0fec663208e07f21fcc28307f21212149d36d052511860f08939237d0fe615282cd0d060fe49b6844287f30a0c1fc82a4889f03ac23041fd8d0615542f581fc87f323fc1a58b8f14ea0f0e8aa914e875f2f5c2708c1e86970d2c2424399960e1384591434b80c623fc3fe8069203d055e0ab844f11650c8e32a940e859b23fc3fe901e855f2b042708ad8852b46fc62d83ae850718fc141829511fe36ec33f8e9e852b36f45e1428391fe0cbc152428183c2271a0fac7b30e66070e9bf82dd059a1d5c9ce8cb903261b4c270834a835f194c335419b89ae46ac2264081977e2c4410c8a648063103420e40218c5246b43fe80210a62157c83f83a7279a1a1c018807128de02ac3b28280806319fc33e930d00260fe486b80d4804300c4010855b2535008633e80311e9e1ff44458cf10d0e19fc31482530ac60e9c1d0839921d21b143648081050a1a6c010804323261f14371819b0e0d020633e8f4f0d92020420b809504de004c36d86d505164ba43718b2f07861b82018c6290d0e094c01882830ac609f420b8c7900261b2c36d86c504160ccc2fb81c31c26170414a87c68063))))) (q (q (q (ReplayFast.packedGroup 6 0x362429780571ace1f6c54686010b5e0a0c2b184170a3219f428e85d70bfa09240178f9d1fea416440b838b0b1a141c198835701023af409482f51e960e148a681ba8103121c103822b04960ef4040424ba69a19743f0872b077a2c4c5339151178108ae61a8b3114fa30042738bdc840f25e41de895a80af18042d782830a3219046c4855b2102108413d80570482027a100cbb306121f84395839e83fb051419a41f5869a238c16941f39c4a3fd20e7c55b0b46108402b8966839308747b141b19e0628040f38a7a8347009c6bd418f804e3ef20c4c41d26b61fca0bbca7b02d3139430341559886314c6978c7282a32cbc2fe413787a6231a022c145221606cc67084ed06ba0d7c19b825f0089043e32a90a6821710e40f940cf865e02740c4912a815f191c19c8570809f19cc2da80710036013c633813681134abc768406ba79e3eaa026c5a3248101060f48988807748cc35f403996d630944fc8b23071229ca008cc3501f2003e8f69012800300047c94007884e0d12000c03b1eae0004003871307a20042003c00f1fb20dec8c6915d000e3d041df803910563aaa000c0010a1a1dec217403b800e3d0406680010a1a10bc3bd9149248900e604480008023049c7ed4001808207d40678fe1015e3f540c980411fb63f740078fd900f6001c7a0800100723aac01d806b21ea1ad46cc86f91cea14440084039819e3f840578fd500823f7400380010072366473a81ab026d00e67ee80cf1fc2109c0578fd5032601047ed800f1fb201ec0038f410002479434f80391e3601f4026810b02ca059c04f8f7704a6069c06082a303623f42085c193001e13c47ec40cf808207d40578fd5053601047ed800f1fb201ec2888a3d23b102be0208fdb000e3d0428880af18aa3aaa057c0411fb6001c7a080af1fae043c08540af80823f6c0008fdd00723c6c03e8b2f1fc207d40078fd906f602bc7ef83ef019d02be0578df8819f00e40a840afa2ba02ba020cfdd019e010401c871302a3205c78d40419fba001c7a0804119323aaa020c041019e0004a3640cf80820f1c0078fd906f601ec0038f4100020fb41f58eab1fbe00ec035914703461abc3729127226e0f042b58b2f1faa064c6498c8d1f9e39d40d381ab1eee3d5c06781670bca452c79c810c81cf479c27d40418832003e0038f411f2601040078f1a80833e4c0208fd701ce3ddc03b818f02aa05dc0a881690106000414380c1035a3f5414d8d99051a3f847e885cd04de260c12541779f26039c7bb818f00ee05440b480411fae020c0008ec302aa0a1c06081ad1faa0a6c6cc8fe10b9a0d0a0aac3c92175039e0b48151034e039a0a8c0411fae0f247c98fdd02aa065428681b7085605943bd817722ba0544755416980823f5c1e48f93000e3d04211840b1fba05540ca850d036e10ac0b281670eee3ddc4a0925d1ead05560208fd70dee463435d8eab22ba3f740a8c0890fad05061e4924509021b7c3b68b188083001c7a0841700823c6a087c75f015f1dec0a04041801e3e4a01cc0071e82003e0b880391fb6001c7a0804107a2003a01cc0071e82010401c8fd70792003a01cc03900020fb4a36408988ee12040fe8fda80bb1804385855e8023001c7a081ab034e3d5c7c98f7702ce1aaa003c0070a3a00040038011025a3aac2838da701121c4c02e8fd7015e10ac2b3877b231a068c7cf8c891e363e949b5855b04f61ffc2db4089895e001a02ec0070a0e05a2008c0111e360604044401182ca004401cceab0e2600e2008cf93000e04b47ed81650a0e0f4410081910d5611ec00886f2807f0e4c2034007807e3f6c115803f1fb601741e38f93000e047c7ab847b032200443bb81408023449c89b83bf0022043a003cf9303923f740a88fd7007e3f6c02e83c71d56073c0038f1b18a23e7a003c00100fa4dac20b8fd900f610ac3bd8779231a4aac0358c89000e3e942028c3904e245947e88b2f02aa3f520e7ceab1f2601741e3816500723c6c0b2803f1fb605f47bb818f122a1f4437e41c9807e3f6c02e81cf02ca3e4c1e38a510391073e7c9805d039e3d5c1e38941190d073e01f8fdb0a1201741e3811f1d5646640bbc1950ef61df412d918d0df23e7c64481bb1e360acc7d28c391fa105a635d86b70efe4a3a0a8cf93071600fc02e81511eae047c1fa4151807e3f6c288805d078e05443bd843282a300fc7ed915d0f2100fe7c981231eae06440968eab00ba0f1c3e684811fba00fc1f5914702ee3ddc03b81a30d7a45840a88fd102d2313478d4151800205441468fe1165e3f520b4c12d1f26048c7ab819100ba00fc1f581771eee01dc1e381a322c20a1c6d3816883473f7c7558da722ba46347cf806b1e36001c802947924d615ac151802882ef3aac02e83c706ce46347cf8f1b200a51e40be8c38807f048c7ab8f93025a3aac3e684811fba01746d08da51fae0fdc01f86bb06ea323c2c686af0d62463489b81771eee20b420c41778f9a11fc241819100ee034c3b8869105a2149c3e98cbd0e6e12fc1754169805251e201cc039062901760b4812d1d5601747eb81771fae384435d41699fb6073c5c8805d1fae00040b48e4109f612dc75586bb0d5e1d6443d8fd9084650dc28141699fba196c7ed805d1fae3e4c28583ca80bb000402e81a31fb6081c7ee847702d1081e0d181cf1fb6) (q (ReplayFast.packedGroup 6 0x29dc1c7804f11de139483e87870f5e457c8e78990867b3fdc18a8327009e0ce64bc80f317b90cd618a80eb1fee0ce419a8bba86733fdc18a8a6301e6013c4ab43278cde03ac1934315862a0cde7fb90b30412000465a8e5706dd04ee10481ed0002394c7dc404fa1660cb49ec813b06e2031c02743358cde0c9e3128470862b19bc07586210c4a42cc50e8471158203cc884890c8613285c079890485eb39fc2408ee085e72cbc1b64265803e07ea0a7c40105e6053c5e4865b1722121c1d385b107e5053e17982650bb2053a179c72305e6121c356862b1b8a0e9422493f3218e240465983f518ca48e2179c48705e6039418a83091dce15f417a8ea5071611d218ac49b09223b9c5c9430d83ce278a184c487076211d2179c40105e50c162498bfc85e7121c179830909361244193830517250c261798093090e0394184855d0c92124c53a8b951b9603ac91582cb16490c26049848701ca19fc8788d9f1b8603ac1c583050afa29d4747902f122e0bd477583a303c2191446e43059b8a024a17ad33b174d0bce39193bd01250bc68ef8b2481af005c07580d705b90bae275896485cf29fc07291fa85a7305421f8c0085a30b243ee913c856f194c2d642b5867a21e2157c0630cbd0a06325908f0fc64b8c140865e854f148491281ed0b264502152c593056a07a41cc42a387f24e7214ec31b01a90a3e079828783da0b741f084630e610a0e20980e71aad09d63d581ed102909ce297836084e331642e1426f9dca44f212fc1931991096e33f887e82af17840ab425187020ff2125c649133d09262ee895c8473394c49040b181620a9a116d231143d08ae3249250807b191c01e420fa25e1cb2103c641070507d633d8f0e80cf123403341d5814a171a0e7ca870e5106be31b8626835b007c5d340ef8bb203ba0a9cbb3174224fc67b8b86811b0afc0dc823d102e2832026c09d0609003e64e8c3f184602340268a75001e0c840d681530c9a193c5624153964a06bc44682151f0e0d340ea81cf0b32054a0eac67b0c7a183c78787371929073e2cc84fc835f19ec31e8aa917262e6c3278c950e6e1cac7878751086e07846d88bd0835b013447b400f911a08541a688f7001e308a046c04d14ea16342d785a3064202344338215000206b400a802303c2500c56a86470cbe1f84395940d05ad02362d885a30b5e0e2c2ab855b0cea000404681ad95ae082461a408d9ace2f443fe8b251c9208640798aa51c8e2cea026c2bf2482168c026881b035a023453a41ad8cfa35e42fe408d8b4616bc61a8ad70c9e0824164833305d61cdc395808d10d625aa046c32b2762431c5e8404d809a49042c681ad011a191c53a881b066615144818e4921124e820d6d24114ea02342d8858d0c8e0cac01090c717a2066c079920715510236920808d12d216c44d4408d8b622e6c2c68a7515aa02340cdc09314062f420a2c145164906662d4924282fb0a0c3fa80a682db111c6c791690be605f4459404983e2148c2ed82cb04721d4484e85530e5e1ca402482e90f82460c68285c5152205b414d819922d502460488f8f01d604fc2bb41899b864da46c741118a621f22076c65519f1035e0f0851a813f194ca0940818756257a02bc5a5035d00de69f90e504f900c67fd855e803f147428c91470062190400f85af095a4b8411686012432109c33385f5236e36a472e8c3f21ae0bcc0408cc5258e075200fc0d70a3200c432081cf257a007c6de868b0c5200842b1829d0311007e0188519039e4af40cd818918fa015c9ad8423013e007c65984f90222172c9b591dd0a3a0ed42b1851f099a0ffc2bf858d006e46bc34384870c820cc421482bb13d60c6417a8129041e177c7a580ed186a06b44c687b50c121c0411082e51cc6071e24f8a1a81db4d3432e87e10fce1cac3c187bf0f723524103822b01da15c40e381f5172620045c341f5877a1c041dd8897113d066e01881cf257a015c9ad80850d0e172c28e8519090e451c320907b04f2026c13988170b0617f42c684270bea045c5978505055a07d41c583b1082e155c0cd813f099651c431a8645049219743f086ed040e08ac125817b17820ef45c3424b90c22932124cee9166a2f8c10c8a8083eb158c318862308a20c840fa4057839e4af428c9147006210745da842309f2015c6918db90bf9015e0e785cb0842147428c8031176a4af420e8423244e286427c837f099a451c12585fd28960944597805706de04bc3a68207840e24fa0e7c519228e00c412481cf083a10845da84230ab613e43008081049740ec19841cf849200c413d81ce8493146401886411b7a1a2c5da8021039f30e40e78600835b2bec5d789d1149614942c5408184ea01b6010911e80af190417383311b7900f63268c068063015c29782f10c82362433e803104f200a4062803d0ac60ed404f403180ae14bc1788641234e19f404081ad058a31640f98031042e01b464141ad8c823624297858304da17dc2e940318a3200c48d3852f05e2020406081ab035a10841d880570fb651bc33e8641045a0c343fb898b0cb2036c0994081883a104c120851880af17f402b8081083a104c15b852f0ac618042d782830fb6146428e8ff510a619046c491a70482141463a8b2f034e0924198836f10a204bc4cb874d127d0926198836f025e23a410340818c82) (ReplayFast.packedGroup 6 0x10dc0fa8b1c845301ec4f8859d26dd01ee03d82670ffa08a2133c07b00c606a45cc8965008e30444af808107162f1c3548bec80f701ec6088267178e1ff44b2816905c312345f6429581e60b749a8905a84cf01ec60881a91732229c1d58867076e4a3203dc1ed03522e6411a9403178e2b449a882af0fc201ec2c441a9852a099c60c85a10cc61f8439581a9182229b40f682e08353099c60c85a1052a29b419281a912ca05a428d8bc68353099c0d4432584ce30642d082950cc61f843958a6d03c20b863a88b1c84cf0b3413384ab178e4bbc61f823518210b3660a83bd17d90a5614a8c1909262fb214ac48704cf2fb438783bd182908d65368453046a099c87c8092846b29b40f684530a7e306411a936d0b3a17744f8809d059a1d24606849705290b3604e8b9905c212646068295a4aa184c698426784ce2e641c7829515a24bbc60a854317d90a562cf81ed244a34643978c170f5e06647768c1484cf16d45f684370e920d4c85384b3181a2b443298489182a164c7168a8a846b2f1c4b28a6d01e60c9460c804700c64d44496865f0d0217bc3f0417b89662e620bcc35f1f21019603282dc819f15b481040b187aa3a9a048d44f0c5e175a03dc0eb1dcd012602b804880f317747368c351b6a17a411a912480ef164c95d407581d6033a039c2bf19fe362414a405780ae01cc3f08075055e192444b407580ae01d4325885480eb01d402b865f1ce616340728585116901d63f080738e7e0244434405780f2015c03b807b00ea22944128073111233543cc86f1016101ce0398f79115501ce02b882500e601e403b807b00ea229443881b302f210fc44b407990d2015c41288bf00f205ec4558dc101d6099a0bdc07700ea222404887450dde02c60bd884c80f301e467486eb2306024203cc07310e1015e45f8057016220cc434807700f21cec426425b8a223e6a058c58f013a02c4166807b00ea0dcc79340b1813a02c403a8079193636ea058c2cd0b1e027403a91930162195432988b50e060dcc12d40b18b1e18fc1bd83811c1221b4058867d0b9d0e06166858f013a01dc03a83731e190dee2c78d3724c10dce44b88ab09d62292166c58f09f5099e1c0884c812339dc426405780ae34dc0488dba84b73c742b78f2c8163498494290cc812301ec03a80790cfe33c404e8c9b0122329a02bc073095a12c402b88391076209c03a801f10861c3c45a85210b220dca02bc4b100ea01e47bc88330162216c42c825b0ca6015c33588630b1a0e3c133425b90b221741de88b4816301dc03c873a80e70b3487c807281234a1412d4073859a0e6403988b71b361f0c3a3809080e7211c039882f059a01d403c88651cee1d0c1748d05073101ce425888300e61d14048c38310c901ce039881f00ee01d4377817b108d01ce1c28395116e3f2c30d884706f60ccc1968073057e214c4328381012203ac058911d01810e564238395115a366c3e187471cee21921cac01f05990e164178385116e211c16683950733007c456439580ea01e46cd871b1a090e1641786d7115a07a403b8079108e4274432437b908e219473b8741211e206c7aa882e859b0b34455837b117d0e0e73b88468703358c73b437b914a013c25584b3063e0dec3cc8747070239dc1c1438186f61e543c28841107620f421f8d4f077a0e04421438386f61e543c2885b10ba216421c8d4f077a218c1c0c5bd11690dee03b807b19aa40cc43e42cd917e0b3442f863f10ee104c3f980a907ba42aa166c2cd115621a433f837b07020e0c2719299100e202a1c1c07b00f20e0c6b58a7e870701dc03c8b4e870316bc03b8075109a209473b87450dde083c0bd888886f722ec2ed885f10650d061a0806900c60dec9b793bd14ce293404b83bd14f90d06034806306824dbc47a437b812617745c793ed0126177453a8a671e3e3a0a1a0c1e902ca011c031936f0bba0d042718a74868f0d1c79942f185e229d21bac41316150d9e1e8869486bf4884142407181aa436c038415382a629321aec5691a2d072681c8a74811307240444343999e3344345433788ea014c8ca433595ca301a0e6c1cd1ea10bae175896c809f0c7c027431583ce07b449a92f1016a2762186ca5f25c90b4e1dc80590509010609d804114c104ee0f6830c809f013c53386730b6a013c37482d2809f19cc2d7804f05a642cc19b8ade809f19bc312833521f20c5433985b505a6013c2c68ff72166473c0f6813b1cda1ec43d987890e6649d45588acb242e0d0a09dc9a70276274a1a1c46f158104ee0f682c9041204ec1eb91fe866b42cc33983350b6a16bc1a186a7174d0d0e16985210716013c339858d07c10cf619693d8866b31e463a90e706dd0b4e33985af05a50c56237809285a73fdc8598ae121f23fdc6118315067a07b402792750e621e2419a90f90cde18947fb83431a4e2f749e88dc312f220a41698c151c362cc21a1cff718010cf67fb8c2c866b43e418a804f0ce616347fb90b307160cd42da85af067a07ec1a189fd13ca273c0f6848f1f710d0e18a83350ce616bc0fd90b31fee163402790f907160cf42da81e7243e2e9c7dc848f17ed0cf656a8c1b13ea0b240f88f72866b19bc3109298864f30045708bdd12f22eb421b84e50916495a18acff714f9013e18a8ff7064e0cf452b83350ce616342da85af1492))) (q (ReplayFast.packedGroup 6 0x2ecc11487e10e563d5457e420793a62ecc10182290fc21cac297802b0abe07841cf42038a5e2ecc55882071ace07841018357149a0b2414092e30eaa1ca439987350fd615d485642038406084c51783c11309084e5d9852f040e359c0f082031562500c10983c11681084e2c685850b29081e053801f02a5080e1018bb31562192c2c6865f0fc21cac9bb8a4c84072ecc1018ab1149a14bc2af81e1003e2e4440e4203956214bc6b381e106c216341df420186560afc87941eb99ee03cc56992bf183507463408677073229fa036c06900d9071624c8306835f41d43cd418f84521f8403186370f36063c76d898f1089063e31b879b035e3b6a0c6ca8b0d020a9a0acc1fb031d055e33c8830827b192c32393a5084a241c5558137893205a209ac7a30a25045e4f081c8819f4c8c169408b91a64ddc476406d81261502018c91b0bb62312014c2cb26fe053c1c088cd1196454c46a40198cfe19048ce400f9ba2327401885af005200640078c3f11d500c618f8029003e00c427d402980da022c64285af1be24e34007938b063e19b43119231198a41fc31091091a420ebc15d8029006230fc9e7801f000209ac01080cf064e23ba045c06d0b5e4e34007938b063e19b43119231198a41fc31091091a420ebc1c1813280db16bc97683af001e3ae42d78c3f244e0ebc00785af187e32741c193cf1fe6385c00f806d026e08943e785e680db16bc1d7800f187e32741c1801f0f9e517c2ba88f7205a13ac166402185d6256a007c0210a5e00ac64e808b0c020e0c036888d0a5a202410f800e80db00842ac86290a5e1904318862300da4b848c8802b0c0209dc20d406d804218a4320868b004214bc317806d09a20084296852f00564c3c97040218056157c77880210ffd02ce3268a42801f007c6e8800e802300ac446801102ae1d9c2ff401187820c8400a802b069a03e400885a70a5a00ac1e0832120262ecc059838507d23b12059c3212026000416082231ffd00461a68010811701b400f86411b7a13ea036c02b00da4af4059922680db00ac7784067864e29f2015c06d0056156c13d84208087082450d402b8b46045c021875b03a2019c63c85b1008600cc2d185af022e146c00f83d303a2019c1e08533005e00ac3fe8253083a3dc40ac80bd081604d409e808b05fa04720acd4291a45019e13f82450bfa4acc20e4043822e10842d781170a3616c400f8b9107a6168c109809307821634129855707420ed40e883870796093c10082b904da451c20e80350116102c22684d31a4606340ac8b9f06420cfc075804317262ecc0338b86808723ec20881c500860a440a3408b972241b47f385e7110a23ec208820303d614340454201822e07441e585fc83a316c42d7841d082635c474685f704da1b4208bc51b022e219c2d88817004216bc2d1801f04020f4c5c881d0840319045ac41d18d2a48342fe41178b620f6c1eb881700fa1ff401085af0b4616341e0801f07161c9c2ab83b1082e01b413c85fd07a62e4408b8a411c7605ac1ee81d11472190418080dd040d07465c882010ee6080c1ac813516a207442278b7884032e4c10085e7126e089c17a43dda04e18642f343db80421904546868a87af16c440b80210c822d642d186750b5e007c2d883d31dd62e4434a43d38a3612d21e5c5f71019011611487eb0eae1fa43d287e10f061cac376809306e602048dd837b14ea28fc51688f5092e011440143c1865601b20dcc81703710efea018a4c87770aa491c88b0875f16bc30043a383e20c7485a8d7d012605ea1ccc063035d0e5633c8c3c864f0ce4193417b83e205ea133c4b10e1d097e0c9828d04be1be4133438592ee51b42b143838e1651bc2b241f583ea0f921c0c8d702d2276a1bdc7511c5d0dce11487e10c6e1e6c33c8080855f0abc52d430789362f42157c4dd010108a60318663090e0abc32386490c8a196c0a7889918020c2c4a491f9045108ae4d58307045626e2183d2ef135e0ef44da422b80c626bc4d58499071e114c29f8649045619744db87e10a761e0c1aa830710e906be0d786030c1a45f206dc64101b5015e02b90d286a7015c3ea432580ae324a170c057097d0a5602b889c8287015c0a1429380ae42ea133c057245908d602b8724845314d438b41f9803e16da0a8c1510a3107d609784ba80634f9c31f85af0cda490443b86250c4648c40188cc503f2486c1ec944f0816489a0d4c4ab009d05ee2ee86c681eb0b74341872f01e31ebc03b40ed8fd639ca03dc07b183206a45cc84a7178e08d4608801f178e29b40408ad1181a024c5f68489239a03c407a80ed00ae10dc0408ad10ca201ec60c81a9173208d460885b314da0b2431e87290e621e2443a838b1882343460b852b0d4103b60408ad10ca201ec60c81a9173203b411a8c110b6629b416492e303c21584685855f0716343428f906681db01ec60c81a902f5020603d8c1903522e640768081182103b603d8c1903521d2c5cc4081846a03b45e3407b94da01ec4f8808103ea3044149804683eb02044b281a91732229c13381f5052a17c45e341f583522e641d3895e810306a45cc82291822099c0fa806301022b445e382e11039099e03d81e713e107d61148c110cb6229c00f8719181a2f1c24b86630fc208a4608865b114e1c645e381a9173216c431b8bed26a2) (q (ReplayFast.packedGroup 6 0x190431f8c890d7620ac16e82870e66307c07688bc829b190c2848bd114ea311c6318121189e310c0ca80f3122903c6284842e81df0c2455c40df891a1eea02ac05501be314c1108d6e81bf089c8344055805a317c6bb821d1b3900b6016805501e219040fd80df01dd03c6063823681df06c462940df805a03161ea80e8805b451c344802d018a03c4077831906d634ac439815b01be0c641e3874902a60fc41f58c631f5a37b206fc0ef018a0c64078802d0d120dac695887302b635ec07583491aaa0f1c0a682290fc21d24395815300760d0417883f107d6143406f84191bee108c6a0414d81de031418c80550299056e02d823e81df00b407880ef0b56085a0aac2fb045d03c60aa864100aa07ec078854918c503c601680c50c8201540fd85f7078e0d940d88d6f1a8e36040788d9482ab0314016864107e21d2402a81fb02a60554320802d00aa07ec1f88125025606c405041558c82190c0a68df3004a2f220a9c3191be600ec6bd41139a1e36bc7038cdd05ca0a5c1a940fd97922692077c2bb0189037e31f86430842288c65487cb18e5031601680c5053e0f1c32080550bee07ec07e82c5241e031c0d88d471af6314c6488d9505fa0bdc7cf8cf31b0246340c882e0818b015406291d10c8207ec07e82c5241e031c3a486170c3e1a2431f864311360c3c2288317023204840c5815502b6054c3a68254818b00b42c686410c36185c30f863f0c860a84825805503f603f4187845111420c5c3a48121012605540a9803b029e267201dc6410c7e190c01f8e1903da2f245fd402d878e00ec01680c707f60b0c08982df00aa190431f81fb004e05346298d47025e04a4077402d8076190430d86170c7e031406f802d00aa07ec01381ad042650442c381a2805b00ec01641a38c7e30d49e78c6e81bf00ec10180c5807618fc8e8802d00aa3ae460992912622523c61a402d80aa00b201dc3c70d12031401d82df00c6081c6fd80df034604c4097812918f635a41ae809881bf47442f6403b818a1d243218fc50c8201a45e486610fc21cac01d8a7515a64ddc02a89f2807700ec1c5861b0d120fdc1f981311bf63554072850d209637dc0e780df0a020dac8e8403b8c8619040348bd90c8619040348bc91f8a19843f087830446024c01d8bfc818b190432183c7015602a405680c7018a1d241cd83fb07ee024c243838b043e3f1403486610fc21e0c1118bd90c8200ec2328a6101d603cc87e89548447190c049864117a221d45f7421f8c86024c031822918f632b478a87e11f3e2f443c186af10ea449c1be42138d120c640a682bd068e0daa103c3191bf5080e320863f00aa009c0fd82bb049a4dc46b941cf8c3650520d6c0bd015a17b20d1c14f01ca38aa0b6c6410c7e18ec6f441539b5e08746c5414d8c8218fc0fd81a28227015407ec63f064219040fd81b11af500b6320863f005903c614c8193052503be6798569197d03a60778bad01d2099c07480f1063a03bc5d693e701d103c607480f118fe2d045d080f101d238fc526863d001e06645d38bb10bb203f449f91b10fd903f607480f103322ec4074800f174e2ac452682c906ae15d457e814d13a6073c10940f1975a03be07480ef149a18f40898bb101fa38fc2ec80f10f25044e5268afd0596044c5d385211c7e260442b838b0e521ccc5c980b30c2a2e1c21f816d00f5044e00780e881fb03a407e815300f6137426f84db170e24fc5d084a3013a34dc0894153949a03a433f81530ffe0cbc57e893f09ca2e1c22384a31b864d9c1c58981174d054e33f80e91742138c6dd893e81fb054c4e98a4d05be03f20a9cab10d0603a452682a701dd03f6074800f174e39b43d987330b26094c7aa81fb150a195407e8ae721960e8a07ece6d0f661ccc9bf82c701d20a8c1528333040a0c8a077c00f174d03a65d9820301de03f40d686371c7e03a411487e1040e1e6a07eca4d176603f4a268ba681fb007c077c0ef174e054c07e821f0ffa0c0a10fc0ef174e029c5d9820301ca03bc5d38153012603f400b912f288203ac0a783b72496088c9b340fd840603bc5d3815301262ecc11282290fc21f8c395824501fa087c00b80eb03ce0b7207ec0930d06039431b912f0762093c07e83951ace3bbc592424fa25e0ec407e8d6703c21d440c48af6848b054c04980ef174e29d418184db07620f3c5224225840603bc5d3815317660394558864b0cbe1f8439580a701260c0c9a0801682a72ecc101815301de18dc71f824504521f84112879a848b2ecc1018ba701ca38fc0538ab10c961c2432f87e10e5609142ed937714fd09164c288c925c644f488189ca844b2ec42ed89d2844707841e9415381de2e9c01587fd041e054a077c203176618dc71f80e904521f8c0778781040f17645d840ef97660d044e98bb3040603a411487df0fc203945c9864901de513453f40ef81261efc3d580ef222a148c181838b21a22c9427189108407080c5d38bb3040e01a210fc76b1399081e1018bb31c7e081c49f8ba704521f8452685ef170e087c5a087eb0eae1fa43d280631ef22e4c3248ba10e46429488586a503420a34149421f9766080c5d382290fc21cac18c91cf0427293c1cf42079766080c10389d301ff0cbc04e940900aa46fc1af818b01fe325a103c2290fc2018c5d386cf1499080e1018207149a) (ReplayFast.packedGroup 6 0x2ff4262808b056a0512073c00303ca0cb401d81fb0d161a340d886c481bf2b7c0d8940280770134012803b018203a406f80e709362b7c4ba864b0592168481f922b0fc21fa439c87a517fa0ad4279807a81cf00ec0128c2081bf00946b6403b807644cc15f881b03aa054201dc32b0182009406680e515be0b24325922b01d600ec37a40cd80063f2a060c02514f502860018762813303a42cc80e90b4230d2040c4bb01d101be18d804f065a0a7486c90dd06d50146447918880933de41a040418a4607c4024917104c647a42a8403f871e03a201dd045225100b62d885cb0fb6169c1d3852f04b21082006c2df008e2dc416f8047001a3cbc596400d85be0054006858d24860b7c0238c2c801b003416f8e8f0c96011c32f87e10e7e25d425e8b2c801b0b7c0238a7a800f306c1a089f4800703c4003800d00060494098802d00760fbc01f80411a1e385471380cd028100fe0068007026204940168517007e18fc785940517e500ee037802d000e0034344812b0262049404c8e2b1a2e11e4719402d800e0034344803b0c8207ec0288c97025600b41af81250186424c08a80030c2e187c597831701d900ee0018007005a00ec1f88600807700ec05080810f750286037803f007620840758003001a001c01686410d1218fc6c58e2b07de3854013828504fa030c09282a91ac2343c0c880cd0282389c59781130af20b52040c0eb00060034003812501421d2470c406f8b1a020201dc00d00760106003813101f900ee243800d000e04ac65f851d0075000e003802d0d12010428780028083506c0034003800e205c003800d025604c4074803f0d1218fc321818b0082000c0378d471922362c0b888f90f7501be01f86410c7e009a001c02d197e332c12e8002808303a431f864313ba052466e848b13cd00fe8a3803f008203ac07380ed04521f84395800d0632001c03781250262109c32186170c3e2cbc18b82ad0182069c93288190a3a042406f8d2f237504260168e071bbe0d646b040ed800e01bc0068125026200b4344863f1e92451c17940e78c82039c07285e90211039e02080e901ce0034003802d0c8218fc0988ddf1c5616dca0d85791b16086c6d740e789261eea020c00d000e190c02080e9026204ac66e851d03890106020800d01da3374321851d171d010600383f1010100fe0068007007e010409880e681fb04ac66e40418216001c34480eb0316205c006800702620f1c08580eb02ca00fc02080fd1ac2389c0ca8e97229a06da085c00d000e04c4006803f0c86039c74b8bd114ea03cc4b640fd8c8611647858bd081cf03b43218b8f19b9010632180e71e162f4402080df19ad03b609580068083001c016804081cf001c0168e1500830fbc300403f801a001c0988516801b00b401f80410c02001c1f78ded07e237cc0168dd70d12190c6aa87210a222f4422c8343023e3404006847b05662d52020c0e900820f246f64041800e1904321805307720dfc40b841c807f00b430080070a3a0fc40748dd70a0e190432183c91bda014c1dc85191aaa0dfc217841d0eee2bc41928de8800f1874003803f005a17f421380410e92039a003c10b005a17f4020861b0c2e03b4454803f01fa104c00340fd81fa00fc01680ed0c2e187c344863f14820db40d58317064205b2085c03f09f603f63a4804081e300b42fe40ed80820f1c01686890c0217f42d5859b0cea416413e80ed1aee35cc6bd828905fa0bdc6798d81033a0a4a076c64103610206016860080ab0f440744041818a03a463580c50082190431f8ba50b6e31ea020c6410c8603140208961005a19043448c53050a06c2020c6410c8600b462f80590c0217f41dc8579088a315c10d8c52807f010401f802d0c02015404080ed1a1e0fac3f28d0881db0204016860100aa0f1c07683eb025237b46fb8d55078a1aea076c08100aa0f1c01f8df302423a5c66e843124b620aa040c041007e311c1898c7280ab00fc31f8643018a20fc6394041807e00b42fe86010b1a1904020909303f639542cd80ed00aa020407880fd0c7e29943218bbf005a39144ac80f31886332c1108cc281fb00b42fe85e90d1218fc30e8519101e3f04268834f07764fea078c63f0c822fec5328c031bca2c42040c64117fa177c3218a67289a01a41148bc102d2256c01686890c3a1f843f387830e72208c6028d570216020202ac02d00a903b601686010bfa01042cd848100ab31dc0ad8de2808300b42fe86010c821a2402080550af2416413e81b109023632020c02d0bfa1804020857900a9010601686010c7e19042db803f0d12015482c827d01da0fac0208d8d1aee35cc6c2819f1df245743eb40418c820102076c02d14dd00fe24380ed0c86145431f802d0c022e442d5803f0c8203f42c683f508f60e2c60087bb206903b6243851501da31dc078877d0df20532076c0ed005a18041f380e902a61424078877b0efa463437c86bb19123e7c41581a3035a32ec0908cee835b06540dd41a38c82190c6f68d7b193e151c04e81fa82a700b430083e701d216ac243851502a637dc0168de3063219d40adc2211b65054e243863f0c863a5c40840ed805a18fc1ab80ed1bc6344c6fb832105f235941ac8e0a81db121c28a802d0c0216342848a7501e21dec3be918d0df205341f380e90b560f9c3218bd10126)))) (q (q (ReplayFast.packedGroup 6 0x9e430087490b6d01260038051014601a419480490d0608a420e83ff00f650043f0873926be299a076c24707b1028e00380ff00a1025e028867d0132001a028c05100d208a43f087ab05ce07843df8a7f0bb2001c2918063222a0e2c20f80dd00910146034806304521f843d58a7f222a0e2c003842104f20b3a024c2290fc208ec028402591ea28b48fe8a66800f001c01282290fc21cac29f8049137606c43a88994808f134403d4007808e04540248acf009226ec00380ed009218dc08a8f210f3601a4031872b0f5626548ef8a0713be116c88a404981da01a403186cf022a1eac2648a7e800f01247bc8097022a01a411487e300c603b44ca853f0c6e2b3c08f807b072a2c940518006823f1eac08f838b1b86363c24380eb229e26ea08fd11526e5045608a83411376045407683410251045608f811501da04a639588571329047e7bc80ed022a19ec03480630d9e45cc29d87490a7e0d54157411580d21d2403180ed022a1b3c516411584563de44d640ed8fc208a403440518c6e3c7c3cd40478662011c2ec85dd01da281a023c331008e08a43f0811500a207c406e863700f6055c46d40518662011c11487e10f56018c028911501da29fa028c331008e08a43f087bf0a7e18dc1c5811f14fe037403d815711be0144460411fa10208ec0c74115808e08a43f0872b0f56018c31b91fb0a9e1554308838b05ae29fc840807b02ae23d2089d42513f61c8c46d910b1391043625b84dd06e5042e33e838704c2061a026c3c10099042624580e88207123c15a410187ca0fd407440fd801a024a07cc07b0cfe039a03ac229002101ce3a891df03c201d2001c00300e503c60018b5881c3000c07040dd800636f206cc0030ff1034e00180dc8173000c66c40b78006074a057c00319f50266001907a811f000c0ed405d80061a2a006c4a7001a0262010ca8105962cd2006c02117d651841d290c3016e219c06c9179095211bc3158435277a240420c83ff00ba033404780690019023e001834d09f601ec4b180f918624144812854b11263f0a02ec3a5083224045f584a908de1124659862b218e09e491c400d801a023c41b890515a62b1c54f81b320c9008600183a509524e1c77380fb08de040c312862f0c660174a2c81df1202008412381c08043240477384a9074a11bc39e9387004246bc46c402180ba3b9c07d81030d32177c1d28419081a0ffc48084a908de18bca2c86250c6610d4075873d270e076404a8db507ea0fcc095811f0b1a0c4466382ab068e2e2410281cd190233e401080d301720bc47dd80af272a096a057c07b05b2184405781ed186102be12580af1801034e4b19359289a023a05cc07b0e521ccc84b87eb098608a4407405d80ba02661d2938709520704480405d89520e9423784491dce1cf420c83f5196604ac08f80bf017a090c8e7835080430e949c38ee701f61cf4254816105be0084095811f1f0240547af819701a6043410686de80430e941fa4019876207d40744011810e196c074801f0042071404980a700320394008805d14fe3a1c75685db0131017607281c50cc61f84395809301720174072840f1d5a03c44849377070103c62ed88da817303940cd896c80bb225402e40998cb600444ca405d8fc218dc04c805d14b5026655e88fd1246266a02ec7e10e560b8a00cc0870cb600641e0802b13160c841a680991332404a00cc0870032168c02e80230cb6008405381e101d2007c0e2858d027a19743f392010fc21cac05c80f101fa29f450e820907aa08c207ed2e319ee243205cca7525c6066c481405d81d2021c00f8021038a00642d1865b014e163409e865d0fc21e0c395838b017201ec40189df00ba03c652d92e3158102e604380190a5e156c05c865b0042007c0748413216e107451185f7102e0d9a02ec1e714b50066043898b0006021c297867d0cb6008405380e9003e071400c860100ba09c200cd3971a160784620838b0032198403d87e10f06200c7d14021810e040407e85a301e214bc6b3855b272e163432d80a701d201840828659021211d42398487086a19743f08739004248747d74021803e13ec03d8ac307fe1a74252890f0042059c0b984c68213000c66290d5234e19f466c846907c9040604380f10cb6029c080801726d63eba080c015010e03f42d191a5234503f600180871fe2196c07880a71a0643b4662827301fa18bc314862319b2005a07ec361010d03c6043865b002200ac139408780d200ee074803b15be29ec500830503ce207201dc03b010e03be0068ade810f021c01d844b0029021e01d80e916e2021c53d40ed80063622043cef30272021c3f087df0fd61cac39a87571c422b7c909835a81cf000c82b40c1800621da045c00320a500ee0768f7901de022c076844708a6009401d80e7018218dc0748fc501e2399c33080eb0fc211c44ba8a01115e248c61783a9050503c601289a1158e2a3c16590bc81df022c076844701ce121c6cf8375029d03b601282ed018203b407380ef0cb6040407240ef804a192c32e87e10e561bd495040ed804a039c0608905157203bc443408b804a030404580e71ada039c012808b0076030417686f500f6009428c84e904821fcc1ff8d4d1cce2ae2045cf79004a039c01d80c11f8a2b7c41b83ad011e01ec73386610fc21fa439587390f4a) (q (ReplayFast.packedGroup 6 0xb601480110012005400f8fed0fc21ce453a8d5b0826009403d40298022005400380630b2e012453b4011802a001c32d8011005200b40318597174a25bc5e9874903d500b6008804b03f600b40f3865b002a16dc7de80e90052001c1768fc9026202c2025c749005200440038d6c807725540798bb8805b00a40088015000e27f446989d90b2e05a424689e2805300440148007140100a6008800d00ea1f843958015000e3d5400680e9164e0ef458740118022079c02482290fc21cac00f81c905ba1d4401680e906f61fa43d287e10e72012c48f8b13020601ea008c029001214bc00f801104521f8439587390076359c1d88d5b00c249dca1283ff00f6233c261403b805a03a402888db026e277a014c01f00a2002429780150fb63fb43f487a500520ec403081128053196c24a88c2802b00a400a800700120c2c01d403581c603cc40940298012195c3b0854d001100560f98009801200d4014805f00da01ec00a82290fc21ce439580290012005c28d80eb03c20bc416e802480630eac6c3805b0fb100a60148015802a00241e080118022012484587da8053005400482290fc21cac03680930cb601cc0148f5503ce07440be83c104521f84049802d006203a2014c073001200541e082290fc21cac036809301ca196c03e802d01d212541c0867700621d440f092bd13be454401440318c6e00c43cd407d8cb605f2039c01500120f0411487e100da024c31b8a7f1d0e25144ca401580da0024039807d0122021c00a802b14ea08a43f5875711ea027451f4091801201cc03e80910056083c036807d01362c9448f8cf71611026e004806d00e601f4048802b002a08a43f587570fc21cac072875103c2172c074809b22a2066c5a8809d83664c0204dc00900e601f4048802b002a08a43f0872b0ea207842af851f257a477c3ef8339129e02cc4ad4091802a08a43f0872b005a03a404880311eaa236c3f0872b22a2277a018c0e5006204dc4d685db1609024600a82290fc21cac06b4087a61629fa03ec009006b151432d80a728c601f42e58f3b0a623314299918b006901f63fe800880e7005432d806d001201f405380fd04521f84395863706e61e6c1c6807280fb005411487e10c6e01f4790879a80fb0024036801504521f8439587e30c6e024c00b80eb05e20e5402f807a80e7183433b8a0726fe3a1a036c01f0011017e004804b801a111c6ba83b1020a0062004c00700be25d4036804b01ca001c039808703f608a43f0872b00fa024403d8009140229ec22384d703ce0b740c4817502de105c7824009809601cc04382290fc6001c83a86370011024611487e3000e41d431b84df001300243c0407d80e6021c11487e1009601f403d80070c6e00240ab407d80be352c036844700e6021c11487e100be012c003865b0c6e01f46178a011246308203ec88b00fe32ac05785b70afd01ce006806d8096017c072814f00da01cc3f884a102d2472a039c2290fc21cac0a7800720ea0394039807d02d2234c7aa891880fb001c3f0872b13b23d54580406d8096017c036407391da3cd452a406d81ca053c00388f10cba1f8c83a863712ea30bc5008bd90bb613943c0404b80be0394003897500962f640a781768097017c7bc814f000e25d40368c21001a021c02581b304022dc2025c00717fa29ec0728c21185e198c3f0873f0e561bb42718253026a13a441b84ef188a13cc596813f16e23e0c1658ce10096051a036c0071ba9017e039806d00fa02441cb805f045102460038073012201ec03e806d009a026c0868f79160101ce039804d00fa08a43f0872b000e025e5008f5514f501ce03e82290fc21cfc395800700e6001c034409180da001c33f87bd01ba0cb4034405f8fc2001c31b809b00be06ba034cc2f14022cb40348b7080fb01b40038749007501ce0398a7a80db01b40a7800701ca2cb41e18a7a80db001c31b807d012601b400a82290fc2025c0d7406d80fa024c00380c100da08a41b987e12396026c39581b10ea101b6003907501ca01b406f91ca80fb001c03e800d007501f6003863704521f843f1872b022e01f45c5807b072a472c048809a80fb08a4003807d012f472c04b809b9652176c4d9409784521f84395800701233d54500407d8fc2001c83a86370f36017c03e8b7080bf001c4d9805f145101f60038c2f140201a61c48a7a80bf1f84395800703863d54577405180c601260168010808b363c03d4007809201a411487e10e56215c02481ed00d2018c11487e1000e1eac8fd8b32800f19f4024806904521f840318007008a017413c805e808b0114003853f0cb6153422040458136001c048809500fa0144006804900d208a43f08063012e50bc1c59081014602743a48044814719f4078409d8bfa21441a7409b812e0144006804900d208a43f0872b0f56018c8fd87511b7e162204bc1ed00910246024806904521f84031805f88420e2c13a4051800e3774003804900d208a43f0809d065e03ac2c481e10216039a024c0970092028c028806900c6001c29f865b109e045420980ed24f202fc00d809b11a202448b485b720b2017c02983b30cb60e4c25a84ce817f19f407b844d1166355c06482830e2242a431180bf01c20c5a08ac0690146012403d8a7504521f8439c80248093014433e80070a7e196c2a6805d0092) (ReplayFast.packedGroup 6 0x84001803903ce021a01cc0390126001c4eb8074807300e400f81291afe00840058f3f00a2007c09480210006038c00582dd0e5e1ebc01e801125fe47ec1c5858d01161b0201ec007003e038c010800b05ba1cbc3d7807701960c2c066810b007e181201cc01f02520084005800301c6025c0488039007a004201cc01f01c60084001809100164b6439787af05d201e2014c0b10d0a1ccc0534021805201d401080630126001c718867b0f3a1e240398875091201b2014c06300a20084718800700521cbc39987af00ea19ec34280bd09ba03943de801f01c6021c4a891d7049200442c69243019500a600f80e310ae01d2010c06300a2004c010838b1d850086009838b000e008401480e3007e1d240038093012900a600f8545188200e2010c0b109c20e2c0148021109100a60f080270a8a1592009c063016238c402880bd000e00a43c087850026012c693809c8027001c05e80510026418a014ce3100a2001c02480130051012605880bd000e012c5928781003e423c07181ed05b9008e07185dd010d001e00380e30bba021c03a800701c61764008867d0d02153402e80cb015e01440398063059610dc4709150800f008c00885db000e1ff4043400780c6007c036801f00a201cc341848900c610dc003804901e602d403a402b8006021a011c0630056007c3fb805119ce2e442978061013a008c0fe821901da0e2c6ad856280c301443418437000e004c03280b503ce0182003c00708be441c178402b8a5e1ff400f802b19ce07cc83f855f01960e2c0f080c1005a0262053c75100960b7204dc5bf01ed020e02a839c80e30314260401b80363d0a02dc10b0e09015e06b80a7209d004e0098062809b07b4119404b809603cc02d4041810603da014c0bd20c5006e0888e6080270144079804880171d2487c801f01c6042c28e801300ba43e4001801f01c607ec01383570a0e002c0708f8b003607e415883630bee159c7da8fbf03260a6c0dd86fb0de61e7c02b81550bc5002e243800b21f23de400180d3003e038c05e831901be00a401f8062805317741868555012e32c404d401b81d60d5c1b78f8b0036205c0de8f16803704cc6958ebc8027007c00d800b111618847bc80eb2196000c071917b0026034a00dc621003e1d2440b90cb000607ec01386c4802719f4008804b008200a2005c0eb065a06140268c610a32004c005805d034e007c86791c91dee0ddc9998af10bf9004e1968185034e44cc81d84270846022c86780130bf2006c1b28419146601c2094c0e303da014208fc05f05ad045e0048470822b04340858ada822701b4275807280f703b403d40e9879203a2088c3df01d104362cc80e88217167c0744103879a03a2080c48f01d103f625b90cc80f7135403d40f789ae01ea077c4d900f503b6209807a81cb19fc03d40dd8c9e4262067c01f072d033605e84dd065a02fe06e807a817b02fc7bc80bc817f018c2728048817b01b427180488133026c04e82cb0136008c5c8815e812b29d459289e113ad021671e80e880bf0b2c164805e807b07c42ec92ff25b20e2c39784210f5e0ba404291fb04d2163496a4003857e421c0018099103644c404a81508007000c01280bd007a040205ec03700060cac15f83c1019e00cc8e985fd100a180201ec037000612d2012c32b078200940dc403784020cac863800310360cac15f835704a644c401b88170daa1b24145820b0469000e00180cd0021000e195800301da02f415f92390bfa109c0b582bf0782038c300858d14d2003407280cb0a4618e433b803d017e008437f40ed857e17f407285b913da0f04072832b057e17f42dc8345047a11140bf805c81cb16ac9204007800e2f3a071c0071861008600380208087001c02140e1800e056203cc00700f1037e00381c681af001c19a4039800e00e2069c0070291032e0038c34804f001c01340c9800e491a060c00712e102fe0038bc48163001c7a640af800e3ba2053c0072659028e0038ac8813b001c588409b800e299204bc00714b1024600389dc810f001c504407d800e2de203ac007166901ce0038c0680db001c6144063800e2f8a030c0071371017e0038a9480b7001c5834051800e2a02025c00712390126003897c8053001c4794023800e256200acb8b00f500460038c368013111c03d40078022001c07f8008800f00a40118015000e29ec0eb80de8053196c00887f70011008e00880090cb61fdc11487e10e56001c04b80071659004600480230a5e1f6c01180110056008c00f802300220f0407485a10012008c13980151fda1f843c181c5012631041c5852f00922f4407485a10012008c13980151fda1fac3ab87e90f4a1f843c181c50126469c0088111019614bc620838b0cfa196c024934d096a2d4480e83790642034c35290a522163da415981a10a7a050a011c0230012033400840238046001c0148063009625d45ec833b02d1012e00a8007185a2ff4006802d877a03a2014c00701dd009640b870b02f1008e0118011078200a400a801f14ea0024008802b111a14bc8d691a704521f8439c8025017e01ea014c0150012004401189970cb6287453e820900020f041904023800e29ea008c0070046004453d40238052002400880150a5e007c7f687e10f0600b4011857b1ace0e2c807404993aa117403d84350191))) (q (q (ReplayFast.packedGroup 6 0x31476540298026028404f808a8027015400940199c0a0132009c0c51da900160198085018e030c008809b21ce0014095801307c601e2009c085015a0014092812b0136439c06180a9005e11c47bc81170306140c0ae80a3010e119c7408952800b007c0568085018e02ac04d821721ce030c054802f000a00a47bc85030bfa17d4009815d011a00640008f231c910016042801f0136439c019801107c6001204dc05700d6012a002c005014d01e60538079013602bc084808a815f3d1c8048fa11e4a05c412f40a780aa03a481140a380aa390a042c0850a3a02a405685030142000c286800e811b022c043851d0e3e027c62581010119000e2c680c50005028606280551dc1027e275800e813b156c05b4041820e0104334409b80f200fc03f408380a201ca002c0051331000e041800281334bb40014069800a01a204bc2b7000502560cc800281230014497408f83ba000a046c00511ed022e002945e810f00146f7407f800a04e203ec005037d01eea32800280f30014a344077800a3ae203ac005113501ce853800280df4244001406d8ce6000a035c31d00050196259800280c712c400140618cd6000a02fc6650005015e32a800280a3194c001404f800a0d32026c005147d012e33780028093027c00140458036251a01dc01b11f900d600d88e480531b6400140258842014ca3f400780060044016800d004a42d4003402580060434085870f1859001e0148035004a00440168117001203ec04d846f001a03b47b78257082e0dfc1c5800701ca00ec15880eb008a0014075803105b21cac3a9872f2402012409c80c50099012600180050e1e0d6c5bb4025804a23d2022c00500620b641f0872b16e204e4493403b80060e2c07580450ca608e4508803b0109011604780b904fd00ee0018653000600141a6858d0cca00040fb8def027206fc81a802480734c5c001403580520394001800506621ffa016c4ab000500a6001800927a1003e001800f1842042c001802917ea12ac387802d184500a6001800f18422f4401f8a75164a000c0078c21130237946118199184d00960018005147e299c7bc8a75036612ac85a870f143a29f43288209145a38143a7401b800600145a8802517a206cc00d8ac114b60b240078bd903da51a40a54025800a006c52d946900062b0401280dd04ce2f72012c0030e6e1cac912800f17b1006e001801b22b22f4200dc00500062f04012810116a2006c18e800f25de4bb42c6802922161e843958bd914b6215c0168b028053000c00784e909d6296c5ec852917c203b403d8047208631b2012c10f0005006e001915901250016001831f0006003c001804527ba00ac0028039009e121c014801b0092009401a838b0f5a348479f803b005a25bc2dd8bd2806b000c00d93dd01d23eda012c003007243e4014813b062a00e401480348037000c01493dd000a07ec72a8961004a391437a801a808b000c9ee802b007200a40f68045009607ec4b0832b004a0afc763836920020884000404b800600e40f693dd008a00a47db87ad28ce03147508053102e1b9a022c00327ba013c1c5803f008a012c0968817024e3e2c79f8f171b563d4a025c1111d410126015808c808b000c9ee81fb004a0202021c03f050d00ee01c8029007501062ab80da80630b2c1648a96804700fc889400580060cb4018910900de0cf40f2837100060c7c027800521ba008a018c003221216d4018403d802229ea01cc0030072003c53d4039800643e40148093007200f401f804f090e01043c68d45253229fc07284391a490106001803f009e121c53388750f0e1ebc4ca803f0216457a01ec02914b500e69ee8002806f0314730403180061884a2d402ba7ce000a011c00306c61ffc22a8f130046039482e84fe805306a40014027842e085405d802f0239008e0d281b4804316a4001401f8e1e000a00cc003009e266474040178256021200ac5b5000500460078002800f01fc02040038006001c0068e010191000e003801503c601d4003800d00a20b2c071808703e2000c0088553020634a2001c0c9000601f402880e3010e07c43a8872f05d20d2c6da40158162005c00a80bd01c601440bd8086802b005400bc0e3000e00340854015800e0034071805100ea03246f2854d0021000e0038f790056000c0038e0101c617748bc8015002249e405083ff01da02f403981130d1d005600380370006380401380e3001a005c00a806c802f042c9564015800e02f426d8014802703b401040038006004c00383b1003e43b400b8031020a0064003401f8026146c0034017800e004c8ee8017000e004c00f80230ab6011408985b103c2151405e8d5b07fe35d4082843509861e548478051023e0c640404017800e004c0118545002d008e0098feb000d008600480468027038c06585930026001c01b80228027004c0038037001a032c0718521004e153c3d9873303f616dc065806b008600b497180a28027001c01b8319001a16dc5d280e0801700fc27b40078026008419680bf00a2002c009802900420c6402f80b1012638c400180070f02423c16b81e1004e08b428f80568017007c0108003005207ec013800b00260cb402e851d025e3302014c049007a014401c81e11c62001c014404980720084001817d03f500f601c802100060994049403980a2) (ReplayFast.packedGroup 5 0x43ec584400b800203fc58485931bca2f82001c025000a000c079800b121a164c005800500622a5c4948ef515c6177407f89a680070014005800d03da000c16e87290e621e2400780251595003e29084370166117c243806f00ae2a5a006c1ed01e9002e00285210b2607b400b818d086e10ec21e820903da193c16485210722115c93a85890e521cdc3db80dd10de0bbc14a85392292067410881ca800b00f40128a1d001629f40268019145a312400282b125d1002e02880730042014403d810b001a007c24380951d0e003c000809314fe17640058986801f000400f801d0126042c04a8a7f1d4a00fc6ee8034801b000404a8a7f003e07a4041810b00c6024c95640098002012a003c00118020ce48e640058b26148427e40038216010a000c025001a00b400180610c4a00042384003801e141c0278003000a058c7404005809e045c01380128007001c007808b0012141c0b184eb0006008ca3680a5000a0cda011c00f0a0e058c02780288007003c04581011c52008c015802708d63b8404e8fe71f8e036411380028013003c283804f08de11d4004802702c63a04045810109d63b84088902a801f3de4006800e8067006c4a5401785fe4b8a000c017000100be16d800080570484000402782560002012c06b0001008e02f8000803b04bc0004003926e24cc7ad4001805e018c01580230002046c00e80d5004a000c2118a41083a03c403b4003805e008c09180650002007401b80810232046c00140258002008c08d8503005e048c032801d006e020408c80038022000c20b805904a20092001c001005e019404c8003018a3b3474989731c95009601280fd008d008e0178065003a0204000802f00ca007404c80d5005a015c099804100ba06040178065003a04cc20e837f00221dba00ec001005e049c032881700ae0074188862d011e02ac0f7401d80ea00bc0328236800300bc032802b003a00bc01381270122048c0168011006e000407381fb0045009603880ee803b00ac00e802501aa004407381fb0cea008e75e897f00450096017802d00ca004440b8024803b00bc016801c8047013c019401d802200e4049802b00aa007401d80230097006c4a74023805e121c55782c900964734011805280973004086804317f900ee08a804a803b015401580eb003a0006000806d00762874079890c80db0824033401d842e0854055801d221d0156032802e80a72b4c97d8bee809700ec50e8adf01a2010a01cc063005d00ce00089c5011201f2017c03900aa004401c806d0096015c01985fd0bc200bc074901518ea014c00281ff1ce100ce01c802f28de03a480a402f80aa)) (q (ReplayFast.packedGroup 4 0x1d246114005800a00040088003010630b2002c001000600140128065012e2b82002c001002a01240008003001601cc00286210012001a005c0010006020c0094009802613840738a050bba07c44eb8b308003004400b8095000201a400b801f005e0022000c005001600fc00b801f090e002400080f910061e1c3d7878b0e66042c0f694228003005c00f80951e420014006806300010036085817b0a52281a005c017000a0254006800f0216379400540178006004c0048005000600946168ae1007e0b240858929061a30cc07f8a0480030004049401380022f72007c00117c100360008bd8801700045844009801225d401280010012011400280f309ca000c0058adf27621cc43c4845f086e2ff2005c487003e30b2004c0090002000c01280668013007c0318001012a0014049800900664ffc2ec805a801302540028001007e024c085828f0a5225ea001c011001a002c0048003019e25d2006c00b000625d40018c210002000c5ec800d09122ff2006c00100062f640128005001218f407c8adf04de0b2407580ff0002193c5ec84390cf2024c61785250eea34cc3cb8f6a801700040b2801b000a03cc0018011004a2b7c327820900fe0b42004c0250006001400881b115be4b8c394873500fe0372001c003000a0024005800113be) (ReplayFast.packedGroup 0 0x2020c00180050002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42341 : (runProg 6 (evenMask 217) (s42341,get4 s42341 0) p42341).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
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
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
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
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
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
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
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
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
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
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h8 h20 h28 h30 h35 h40 h63 h64 h76 h80 h84 h90 h93 h99 h102 h104 h107 h110 h120 h127 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u38 := (R u102 Z1924 102)
  have u39 := (R u40 (R u35 (R u7 Z1984 7) 35) 40)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R u35 (R u7 (R u1 Z101 1) 7) 35)
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have good : Claims4 f s42341 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3919 u93 93),(R Z7689 u28 28),(R u1 Z4 1)⟩,⟨(R Z915 u90 90),(R (R Z5302 u63 63) u127 127),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1888,(R (R (R Z5810 u63 63) u107 107) u127 127),Z1888,Z1888⟩,⟨(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),(R Z6568 u28 28),(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4570,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1126 u118 118),(R (R (R Z5417 u63 63) u90 90) u127 127),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u35 Z2207 35),Z6028,(R u35 Z2207 35),(R u35 Z2207 35)⟩,⟨(R u62 Z3181 62),Z6762,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u76 Z479 76),Z4958,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1377,(R Z5545 u93 93),Z1377,Z1377⟩,⟨(R Z2451 u127 127),(R Z6194 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3496,Z6899,Z3496,Z3496⟩⟩,⟨⟨Z695,(R (R Z5194 u90 90) u93 93),Z695,Z695⟩,⟨(R u65 Z1694 65),Z5666,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2660 u99 99),Z6366,(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3703,(R Z7358 u28 28),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4116,(R Z7766 u28 28),(R u65 Z24 65)⟩,⟨(R u20 Z976 20),(R (R Z5330 u90 90) u93 93),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118),(R (R Z5842 u63 63) u127 127),(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118)⟩,⟨(R u121 Z2954 121),Z6664,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z314 7),Z4636,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1163 71),Z5438,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2279,(R Z6064 u28 28),Z2279,Z2279⟩,⟨Z3327,(R Z6796 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R u76 Z575 76),Z4979,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5567 u93 93),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u57 Z2509 57),Z6238,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3534,Z6988,Z3534,Z3534⟩⟩,⟨⟨(R u7 Z725 7),Z5216,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u102 Z1744 102),(R (R Z5692 u63 63) u127 127),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u20 Z2686 20),(R Z6409 u28 28),(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z3759,(R Z7464 u80 80),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4279 u90 90) u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1047,(R Z5353 u90 90),Z1047,Z1047⟩,⟨(R u57 Z2097 57),Z5956,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6716 u80 80),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4921 u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u120 Z1224 120),(R (R Z5472 u63 63) u127 127),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2310,Z6116,Z2310,Z2310⟩,⟨Z3378,Z6835,Z3378,Z3378⟩⟩,⟨⟨Z605,(R Z5012 u107 107),Z605,Z605⟩,⟨Z1574,(R (R Z5597 u63 63) u127 127),Z1574,Z1574⟩,⟨Z2566,Z6284,Z2566,Z2566⟩,⟨Z3593,(R Z7097 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R u1 Z814 1),Z5240,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R u35 (R Z1788 u3 3) 35) u39 39),(R (R (R Z5760 u63 63) u107 107) u127 127),(R (R u35 (R Z1788 u3 3) 35) u39 39),(R (R u35 (R Z1788 u3 3) 35) u39 39)⟩,⟨Z2735,(R Z6456 u28 28),Z2735,Z2735⟩,⟨Z3806,Z7535,Z3806,Z3806⟩⟩⟩,⟨⟨⟨Z87,(R Z4396 u93 93),Z87,Z87⟩,⟨(R Z1097 u30 30),(R (R Z5384 u90 90) u107 107),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2160,Z5988,Z2160,Z2160⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6738 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4939 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1352,(R (R Z5502 u63 63) u127 127),Z1352,Z1352⟩,⟨(R u62 Z2360 62),Z6160,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3441,Z6878,Z3441,Z3441⟩⟩,⟨⟨(R Z650 u93 93),Z5031,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1633,Z5627,Z1633,Z1633⟩,⟨Z2610,(R Z6334 u80 80),Z2610,Z2610⟩,⟨Z3641,(R Z7255 u28 28),Z3641,Z3641⟩⟩,⟨⟨Z864,(R Z5278 u107 107),Z864,Z864⟩,⟨Z1832,(R (R Z5785 u63 63) u127 127),Z1832,Z1832⟩,⟨Z2838,Z6520,Z2838,Z2838⟩,⟨Z3859,(R Z7596 u28 28),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4058 u90 90),Z7708,(R u1 Z12 1)⟩,⟨(R u20 Z926 20),(R (R Z5312 u63 63) u127 127),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R Z1897 u39 39),Z5817,(R Z1897 u39 39),(R Z1897 u39 39)⟩,⟨(R u57 Z2941 57),Z6588,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R (R Z4587 u63 63) u127 127),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u7 Z1132 7),(R (R Z5422 u93 93) u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2243,Z6036,Z2243,Z2243⟩,⟨(R u126 Z3206 126),Z6773,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z493,Z4962,Z493,Z493⟩,⟨Z1386,(R (R (R Z5550 u63 63) u93 93) u127 127),Z1386,Z1386⟩,⟨(R u40 Z2459 40),Z6202,(R u40 Z2459 40),(R u40 Z2459 40)⟩,⟨Z3509,(R Z6922 u28 28),Z3509,Z3509⟩⟩,⟨⟨(R Z703 u110 110),(R (R Z5199 u90 90) u107 107),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R Z1706 u99 99),(R Z5672 u107 107),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R Z2664 u99 99),Z6380,(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3713,(R Z7400 u80 80),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4200 u93 93),Z7794,(R u65 Z28 65)⟩,⟨(R u20 Z983 20),(R (R Z5334 u90 90) u93 93),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R (R Z2024 u99 99) u104 104),(R (R Z5852 u63 63) u127 127),(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R u121 Z2958 121),Z6692,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4670 u63 63) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1171 71),Z5447,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u76 Z2283 76),Z6086,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3337,Z6807,Z3337,Z3337⟩⟩,⟨⟨(R u76 Z582 76),Z4984,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R Z1472 u30 30),(R Z5573 u93 93),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u57 Z2524 57),Z6246,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3563,Z7031,Z3563,Z3563⟩⟩,⟨⟨(R u71 Z748 71),(R Z5222 u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u102 Z1751 102),Z5698,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u120 Z2697 120),Z6416,(R u120 Z2697 120),(R u120 Z2697 120)⟩,⟨Z3775,Z7498,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4308 u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1070 u93 93),(R Z5358 u90 90),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u121 Z2117 121),Z5964,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3021 57),Z6720,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),Z4925,(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R u57 Z1239 57),(R Z5479 u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2332,Z6124,Z2332,Z2332⟩,⟨Z3385,(R Z6842 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z618,Z5016,Z618,Z618⟩,⟨Z1585,Z5611,Z1585,Z1585⟩,⟨Z2576,(R Z6296 u80 80),Z2576,Z2576⟩,⟨Z3609,Z7167,Z3609,Z3609⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z5246 u63 63) u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u40 (R u35 Z1819 35) 40),Z5768,(R u40 (R u35 Z1819 35) 40),(R u40 (R u35 Z1819 35) 40)⟩,⟨Z2744,Z6478,Z2744,Z2744⟩,⟨Z3823,Z7562,Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z141,(R (R (R Z4419 u63 63) u93 93) u127 127),Z141,Z141⟩,⟨(R Z1102 u30 30),(R Z5390 u90 90),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2166,Z5996,Z2166,Z2166⟩,⟨Z3117,Z6746,Z3117,Z3117⟩⟩,⟨⟨Z436,(R Z4944 u90 90),Z436,Z436⟩,⟨Z1360,(R Z5511 u93 93),Z1360,Z1360⟩,⟨Z2401,Z6168,Z2401,Z2401⟩,⟨Z3447,Z6885,Z3447,Z3447⟩⟩,⟨⟨Z654,Z5037,Z654,Z654⟩,⟨(R Z1654 u128 128),Z5634,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u35 Z2616 35),(R Z6342 u80 80),(R u35 Z2616 35),(R u35 Z2616 35)⟩,⟨Z3647,Z7288,Z3647,Z3647⟩⟩,⟨⟨(R u20 Z877 20),(R (R (R Z5284 u63 63) u107 107) u127 127),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u40 Z1837 40),(R Z5792 u107 107),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u120 Z2852 120),(R Z6534 u28 28),(R u120 Z2852 120),(R u120 Z2852 120)⟩,⟨Z3863,Z7628,Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4086 u107 107),(R Z7738 u28 28),(R u1 Z16 1)⟩,⟨(R Z964 u84 84),(R (R Z5318 u90 90) u107 107),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u102 Z1903 102),(R (R Z5827 u63 63) u127 127),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u57 Z2946 57),Z6596,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z287,(R Z4602 u107 107),Z287,Z287⟩,⟨(R u7 Z1141 7),(R Z5426 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2248,Z6046,Z2248,Z2248⟩,⟨Z3319,(R Z6782 u80 80),Z3319,Z3319⟩⟩,⟨⟨(R (R Z517 u3 3) u12 12),(R Z4967 u93 93),(R (R Z517 u3 3) u12 12),(R (R Z517 u3 3) u12 12)⟩,⟨Z1390,(R (R Z5557 u93 93) u107 107),Z1390,Z1390⟩,⟨(R u40 Z2472 40),Z6220,(R u40 Z2472 40),(R u40 Z2472 40)⟩,⟨Z3519,(R Z6933 u80 80),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z710 7),(R Z5203 u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1732,(R Z5678 u107 107),Z1732,Z1732⟩,⟨Z2669,Z6394,Z2669,Z2669⟩,⟨Z3733,(R Z7412 u80 80),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4250 u63 63) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R u20 Z994 20) u28 28),(R Z5342 u90 90),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨(R (R u40 (R (R Z2055 u8 8) u39 39) 40) u56 56),(R (R Z5862 u63 63) u127 127),(R (R u40 (R (R Z2055 u8 8) u39 39) 40) u56 56),(R (R u40 (R (R Z2055 u8 8) u39 39) 40) u56 56)⟩,⟨(R u121 Z2962 121),Z6700,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4702,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1182,(R (R Z5453 u63 63) u127 127),Z1182,Z1182⟩,⟨(R u76 Z2287 76),Z6098,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3352,Z6812,Z3352,Z3352⟩⟩,⟨⟨(R u76 Z592 76),(R (R Z4990 u63 63) u127 127),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R (R Z1547 u90 90) u93 93),(R (R (R Z5580 u63 63) u93 93) u127 127),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R u121 Z2541 121),(R Z6256 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3569,Z7055,Z3569,Z3569⟩⟩,⟨⟨Z761,(R Z5227 u93 93),Z761,Z761⟩,⟨(R u102 Z1755 102),(R (R Z5704 u63 63) u127 127),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u120 Z2704 120),Z6436,(R u120 Z2704 120),(R u120 Z2704 120)⟩,⟨Z3782,(R Z7512 u28 28),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4322,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1075 u93 93),(R Z5374 u90 90),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R Z2131 u107 107),(R Z5972 u80 80),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u57 Z3034 57),Z6728,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u1 Z396 1),Z4930,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u57 Z1250 57),(R (R Z5487 u63 63) u127 127),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2342 u110 110),(R Z6132 u28 28),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3412,(R Z6847 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z625,(R Z5021 u107 107),Z625,Z625⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z5616 u63 63) u127 127),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2584,(R Z6304 u80 80),Z2584,Z2584⟩,⟨Z3614,(R Z7193 u80 80),Z3614,Z3614⟩⟩,⟨⟨(R u65 Z845 65),Z5256,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u40 (R u35 Z1823 35) 40),(R (R Z5773 u63 63) u127 127),(R u40 (R u35 Z1823 35) 40),(R u40 (R u35 Z1823 35) 40)⟩,⟨(R Z2766 u118 118),Z6488,(R Z2766 u118 118),(R Z2766 u118 118)⟩,⟨Z3833,(R Z7578 u28 28),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4467 u63 63) u127 127),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1108,(R Z5398 u90 90),Z1108,Z1108⟩,⟨(R Z2185 u110 110),Z6008,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3121,Z6750,Z3121,Z3121⟩⟩,⟨⟨Z450,(R Z4948 u90 90),Z450,Z450⟩,⟨Z1368,(R Z5516 u93 93),Z1368,Z1368⟩,⟨(R Z2423 u39 39),(R Z6176 u80 80),(R Z2423 u39 39),(R Z2423 u39 39)⟩,⟨Z3458,Z6889,Z3458,Z3458⟩⟩,⟨⟨Z663,Z5043,Z663,Z663⟩,⟨(R (R Z1658 u80 80) u128 128),(R (R Z5642 u63 63) u127 127),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨Z2635,Z6352,Z2635,Z2635⟩,⟨Z3663,(R Z7298 u80 80),Z3663,Z3663⟩⟩,⟨⟨Z882,(R (R Z5291 u63 63) u127 127),Z882,Z882⟩,⟨Z1864,(R Z5798 u107 107),Z1864,Z1864⟩,⟨(R u120 Z2858 120),(R Z6548 u28 28),(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨Z3873,(R Z7644 u28 28),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4102,(R Z7755 u28 28),(R u65 Z20 65)⟩,⟨Z969,(R Z5322 u90 90),Z969,Z969⟩,⟨(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118),(R (R Z5837 u63 63) u127 127),(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118)⟩,⟨(R u121 Z2950 121),Z6622,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u102 Z291 102),(R (R (R Z4620 u63 63) u107 107) u127 127),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u7 Z1148 7),Z5431,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2256,Z6054,Z2256,Z2256⟩,⟨Z3323,(R Z6789 u80 80),Z3323,Z3323⟩⟩,⟨⟨(R u76 Z522 76),(R Z4973 u93 93),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u76 Z1426 76),(R Z5561 u93 93),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R (R (R Z2504 u80 80) u104 104) u110 110) u128 128),Z6228,(R (R (R (R Z2504 u80 80) u104 104) u110 110) u128 128),(R (R (R (R Z2504 u80 80) u104 104) u110 110) u128 128)⟩,⟨Z3525,Z6955,Z3525,Z3525⟩⟩,⟨⟨(R u7 Z719 7),Z5210,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u102 Z1739 102),(R (R Z5686 u63 63) u127 127),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R u20 Z2676 20),Z6402,(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3741,(R (R Z7449 u28 28) u80 80),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4263 u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1032,(R Z5346 u90 90),Z1032,Z1032⟩,⟨(R u57 Z2089 57),Z5890,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6712,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4718 u63 63) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u120 Z1212 120),Z5467,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2299,Z6108,Z2299,Z2299⟩,⟨Z3372,(R Z6819 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u76 Z596 76),Z4997,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1556,(R Z5589 u107 107),Z1556,Z1556⟩,⟨(R u121 Z2548 121),Z6264,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3575,(R Z7069 u80 80),Z3575,Z3575⟩⟩,⟨⟨(R Z782 u8 8),(R Z5233 u93 93),(R Z782 u8 8),(R Z782 u8 8)⟩,⟨Z1762,(R Z5755 u107 107),Z1762,Z1762⟩,⟨Z2719,Z6446,Z2719,Z2719⟩,⟨Z3789,(R Z7527 u28 28),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4375 u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1082,(R Z5380 u90 90),Z1082,Z1082⟩,⟨Z2151,Z5980,Z2151,Z2151⟩,⟨(R (R Z3069 u107 107) u127 127),Z6732,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u65 Z418 65),Z4935,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5493 u63 63) u127 127),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2347,Z6146,Z2347,Z2347⟩,⟨Z3424,Z6854,Z3424,Z3424⟩⟩,⟨⟨Z638,(R Z5027 u107 107),Z638,Z638⟩,⟨Z1614,(R Z5621 u107 107),Z1614,Z1614⟩,⟨Z2596,(R Z6314 u80 80),Z2596,Z2596⟩,⟨Z3620,Z7223,Z3620,Z3620⟩⟩,⟨⟨(R u65 Z853 65),Z5271,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u35 Z1828 35),(R (R Z5778 u63 63) u127 127),(R u35 Z1828 35),(R u35 Z1828 35)⟩,⟨(R u62 Z2777 62),(R Z6496 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3840,(R Z7591 u28 28),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4510 u63 63) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1116,(R Z5406 u90 90),Z1116,Z1116⟩,⟨Z2196,Z6020,Z2196,Z2196⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6754 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u76 Z467 76),Z4953,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1373,(R Z5527 u93 93),Z1373,Z1373⟩,⟨Z2431,Z6184,Z2431,Z2431⟩,⟨Z3472,Z6893,Z3472,Z3472⟩⟩,⟨⟨(R Z676 u30 30),(R (R Z5050 u63 63) u127 127),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u1 Z1668 1),(R (R Z5652 u63 63) u127 127),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2646,Z6360,Z2646,Z2646⟩,⟨Z3690,Z7329,Z3690,Z3690⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5296,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1868 u99 99),(R Z5803 u107 107),(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R Z6560 u28 28),(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128)⟩,⟨Z3877,Z7659,Z3877,Z3877⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3947,(R Z7693 u28 28),(R u1 Z5 1)⟩,⟨(R (R Z916 u84 84) u90 90),Z5303,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R Z1893 u38 38) u39 39),(R Z5812 u107 107),(R (R Z1893 u38 38) u39 39),(R (R Z1893 u38 38) u39 39)⟩,⟨(R u57 Z2938 57),Z6572,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4583,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1127 u118 118),(R Z5418 u93 93),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u35 Z2209 35),Z6030,(R u35 Z2209 35),(R u35 Z2209 35)⟩,⟨(R u62 Z3191 62),(R Z6764 u80 80),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u76 Z481 76),Z4959,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1381,(R Z5546 u93 93),Z1381,Z1381⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z6196 u28 28),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3501,Z6900,Z3501,Z3501⟩⟩,⟨⟨(R (R Z700 u80 80) u110 110),(R Z5195 u90 90),(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨(R u65 Z1695 65),Z5667,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2661,Z6368,Z2661,Z2661⟩,⟨Z3708,(R Z7359 u28 28),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4118 u63 63) u127 127),Z7772,(R u65 Z25 65)⟩,⟨(R u20 Z977 20),(R (R (R Z5331 u90 90) u93 93) u107 107),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u71 Z2018 71),(R (R Z5846 u63 63) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2955 121),Z6668,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R (R u7 (R Z317 u3 3) 7) u8 8) u39 39),(R (R Z4646 u63 63) u127 127),(R (R (R u7 (R Z317 u3 3) 7) u8 8) u39 39),(R (R (R u7 (R Z317 u3 3) 7) u8 8) u39 39)⟩,⟨(R u71 Z1165 71),(R (R Z5442 u63 63) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2280,Z6068,Z2280,Z2280⟩,⟨Z3328,Z6802,Z3328,Z3328⟩⟩,⟨⟨(R u76 Z576 76),Z4981,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1461,(R Z5570 u93 93),Z1461,Z1461⟩,⟨(R u57 Z2512 57),Z6240,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3545,(R Z6992 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u71 Z742 71),Z5217,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1746,Z5693,Z1746,Z1746⟩,⟨(R u120 Z2693 120),(R Z6410 u28 28),(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3760,(R Z7483 u80 80),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4291 u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1049,(R (R Z5354 u90 90) u107 107),Z1049,Z1049⟩,⟨(R u57 Z2099 57),Z5958,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6717,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z361 71),Z4922,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u120 Z1228 120),(R Z5473 u107 107),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2316,Z6118,Z2316,Z2316⟩,⟨Z3380,Z6836,Z3380,Z3380⟩⟩,⟨⟨Z606,Z5013,Z606,Z606⟩,⟨(R Z1578 u63 63),(R Z5608 u107 107),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2567,Z6288,Z2567,Z2567⟩,⟨Z3594,(R Z7129 u28 28),Z3594,Z3594⟩⟩,⟨⟨(R u1 Z817 1),Z5241,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R u35 (R Z1790 u3 3) 35) u39 39),Z5761,(R (R u35 (R Z1790 u3 3) 35) u39 39),(R (R u35 (R Z1790 u3 3) 35) u39 39)⟩,⟨Z2740,Z6460,Z2740,Z2740⟩,⟨Z3809,Z7536,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4399 u93 93),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1098 u30 30),(R (R Z5385 u90 90) u107 107),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2161,(R Z5990 u28 28),Z2161,Z2161⟩,⟨(R (R Z3097 u28 28) u64 64),Z6740,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4940 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1355,(R (R Z5505 u63 63) u127 127),Z1355,Z1355⟩,⟨(R u62 Z2364 62),Z6162,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3443,Z6879,Z3443,Z3443⟩⟩,⟨⟨(R Z651 u93 93),Z5034,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1634,(R (R Z5631 u63 63) u127 127),Z1634,Z1634⟩,⟨(R Z2611 u118 118),(R Z6336 u80 80),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3642,Z7261,Z3642,Z3642⟩⟩,⟨⟨(R u20 Z866 20),(R Z5279 u107 107),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z1833,(R (R Z5788 u63 63) u127 127),Z1833,Z1833⟩,⟨(R (R Z2848 u39 39) u56 56),Z6522,(R (R Z2848 u39 39) u56 56),(R (R Z2848 u39 39) u56 56)⟩,⟨Z3860,Z7602,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4059 u90 90),Z7727,(R u1 Z13 1)⟩,⟨(R Z943 u3 3),(R (R Z5313 u90 90) u93 93),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R u102 Z1899 102),Z5821,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u57 Z2942 57),Z6590,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R Z4590 u107 107),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u7 Z1135 7),(R Z5423 u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2244,Z6040,Z2244,Z2244⟩,⟨(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128),Z6776,(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128),(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128)⟩⟩,⟨⟨Z512,Z4964,Z512,Z512⟩,⟨Z1387,(R (R Z5551 u93 93) u107 107),Z1387,Z1387⟩,⟨Z2461,Z6204,Z2461,Z2461⟩,⟨Z3512,Z6928,Z3512,Z3512⟩⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R Z5200 u90 90),(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨Z1712,(R Z5673 u107 107),Z1712,Z1712⟩,⟨(R Z2665 u99 99),Z6386,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3715,(R (R Z7401 u28 28) u80 80),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4224,Z7812,(R u65 Z29 65)⟩,⟨(R u20 Z986 20),(R (R Z5335 u90 90) u93 93),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u40 (R (R (R Z2052 u8 8) u38 38) u39 39) 40),Z5855,(R u40 (R (R (R Z2052 u8 8) u38 38) u39 39) 40),(R u40 (R (R (R Z2052 u8 8) u38 38) u39 39) 40)⟩,⟨(R u121 Z2959 121),Z6694,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4671 u63 63) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1172 71),Z5449,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u76 Z2284 76),Z6092,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3339,(R Z6808 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u76 Z586 76),Z4985,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u126 Z1541 126),(R Z5575 u93 93),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u57 Z2525 57),Z6248,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3564,Z7032,Z3564,Z3564⟩⟩,⟨⟨(R u71 Z749 71),(R Z5223 u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1752,Z5700,Z1752,Z1752⟩,⟨(R u120 Z2698 120),Z6420,(R u120 Z2698 120),(R u120 Z2698 120)⟩,⟨Z3776,Z7499,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4310 u63 63) u90 90) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1072,(R Z5361 u90 90),Z1072,Z1072⟩,⟨(R u121 Z2119 121),Z5966,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3022 57),(R Z6721 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z387,Z4927,Z387,Z387⟩,⟨(R u57 Z1242 57),(R (R (R Z5480 u63 63) u107 107) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2334,Z6126,Z2334,Z2334⟩,⟨Z3386,(R Z6844 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z620,Z5017,Z620,Z620⟩,⟨(R Z1600 u93 93),Z5612,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2579,(R Z6298 u80 80),Z2579,Z2579⟩,⟨Z3610,(R Z7173 u80 80),Z3610,Z3610⟩⟩,⟨⟨Z833,Z5248,Z833,Z833⟩,⟨(R u35 Z1820 35),Z5769,(R u35 Z1820 35),(R u35 Z1820 35)⟩,⟨Z2758,Z6480,Z2758,Z2758⟩,⟨Z3824,Z7563,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u3 3) u8 8) u12 12),Z4452,(R (R (R Z163 u3 3) u8 8) u12 12),(R (R (R Z163 u3 3) u8 8) u12 12)⟩,⟨Z1103,(R Z5392 u90 90),Z1103,Z1103⟩,⟨Z2171,Z5998,Z2171,Z2171⟩,⟨(R Z3118 u128 128),Z6747,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨Z440,(R Z4945 u90 90),Z440,Z440⟩,⟨(R Z1363 u28 28),(R Z5513 u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2402,Z6170,Z2402,Z2402⟩,⟨Z3451,(R Z6886 u80 80),Z3451,Z3451⟩⟩,⟨⟨Z656,Z5040,Z656,Z656⟩,⟨(R (R Z1655 u80 80) u128 128),Z5636,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u35 Z2619 35),(R Z6344 u80 80),(R u35 Z2619 35),(R u35 Z2619 35)⟩,⟨Z3649,(R Z7293 u80 80),Z3649,Z3649⟩⟩,⟨⟨(R u20 Z878 20),Z5285,(R u20 Z878 20),(R u20 Z878 20)⟩,⟨Z1858,(R Z5794 u107 107),Z1858,Z1858⟩,⟨(R u120 Z2854 120),(R Z6536 u28 28),(R u120 Z2854 120),(R u120 Z2854 120)⟩,⟨Z3864,Z7630,Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4094,(R Z7739 u28 28),(R u1 Z17 1)⟩,⟨(R Z966 u84 84),(R Z5319 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u102 Z1905 102),Z5828,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u57 Z2947 57),Z6600,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u102 Z288 102),(R Z4603 u107 107),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u7 Z1143 7),(R Z5427 u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2250,Z6048,Z2250,Z2250⟩,⟨Z3320,(R (R Z6783 u28 28) u80 80),Z3320,Z3320⟩⟩,⟨⟨(R (R Z518 u3 3) u12 12),(R Z4969 u93 93),(R (R Z518 u3 3) u12 12),(R (R Z518 u3 3) u12 12)⟩,⟨Z1391,(R (R (R (R Z5558 u63 63) u93 93) u107 107) u127 127),Z1391,Z1391⟩,⟨(R Z2477 u64 64),Z6222,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3521,(R (R Z6936 u28 28) u80 80),Z3521,Z3521⟩⟩,⟨⟨(R u7 Z713 7),(R Z5206 u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1734 u38 38),(R (R (R Z5679 u63 63) u107 107) u127 127),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u20 Z2670 20),Z6396,(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3735,(R (R Z7413 u28 28) u80 80),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4251 u63 63) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R u20 Z996 20) u28 28),(R (R Z5343 u90 90) u107 107),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R (R u40 (R (R Z2056 u8 8) u38 38) 40) u56 56),(R (R Z5865 u63 63) u127 127),(R (R u40 (R (R Z2056 u8 8) u38 38) 40) u56 56),(R (R u40 (R (R Z2056 u8 8) u38 38) 40) u56 56)⟩,⟨(R u121 Z2963 121),Z6702,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4706 u63 63) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u20 Z1187 20),(R Z5464 u107 107),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u76 Z2288 76),Z6100,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3353,Z6814,Z3353,Z3353⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),Z4992,(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨Z1553,(R (R (R Z5583 u63 63) u93 93) u127 127),Z1553,Z1553⟩,⟨(R u121 Z2542 121),Z6258,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3570,(R Z7058 u28 28),Z3570,Z3570⟩⟩,⟨⟨Z774,(R Z5229 u93 93),Z774,Z774⟩,⟨(R u102 Z1756 102),(R (R Z5707 u63 63) u127 127),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2706,Z6438,Z2706,Z2706⟩,⟨Z3783,Z7518,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4366 u63 63) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1076,(R Z5375 u90 90),Z1076,Z1076⟩,⟨Z2136,Z5974,Z2136,Z2136⟩,⟨(R u121 Z3046 121),Z6729,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4931,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1276 121),Z5488,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2344 u110 110),Z6134,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3415,Z6848,Z3415,Z3415⟩⟩,⟨⟨Z626,(R Z5022 u107 107),Z626,Z626⟩,⟨(R Z1604 u127 127),(R Z5617 u107 107),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2585,(R Z6308 u80 80),Z2585,Z2585⟩,⟨Z3615,(R Z7205 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5257 u63 63) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u40 (R u35 Z1824 35) 40),Z5774,(R u40 (R u35 Z1824 35) 40),(R u40 (R u35 Z1824 35) 40)⟩,⟨(R Z2767 u118 118),Z6490,(R Z2767 u118 118),(R Z2767 u118 118)⟩,⟨Z3835,Z7584,Z3835,Z3835⟩⟩⟩,⟨⟨⟨Z194,(R Z4478 u107 107),Z194,Z194⟩,⟨Z1110,(R Z5401 u90 90),Z1110,Z1110⟩,⟨(R Z2187 u110 110),Z6014,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R Z3123 u128 128),Z6751,(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨Z459,(R Z4950 u90 90),Z459,Z459⟩,⟨Z1369,(R Z5517 u93 93),Z1369,Z1369⟩,⟨(R (R Z2425 u39 39) u63 63),Z6178,(R (R Z2425 u39 39) u63 63),(R (R Z2425 u39 39) u63 63)⟩,⟨Z3469,Z6890,Z3469,Z3469⟩⟩,⟨⟨Z665,Z5045,Z665,Z665⟩,⟨Z1659,Z5643,Z1659,Z1659⟩,⟨Z2640,Z6354,Z2640,Z2640⟩,⟨Z3665,(R Z7303 u80 80),Z3665,Z3665⟩⟩,⟨⟨Z889,Z5292,Z889,Z889⟩,⟨(R (R Z1865 u99 99) u104 104),(R Z5800 u107 107),(R (R Z1865 u99 99) u104 104),(R (R Z1865 u99 99) u104 104)⟩,⟨Z2863,(R Z6554 u28 28),Z2863,Z2863⟩,⟨Z3874,(R Z7648 u28 28),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4107,(R Z7763 u28 28),(R u65 Z21 65)⟩,⟨(R u20 Z971 20),(R Z5325 u90 90),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),Z5838,(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨(R u121 Z2951 121),Z6626,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u102 Z292 102),Z4624,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u7 Z1149 7),Z5433,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2259,Z6056,Z2259,Z2259⟩,⟨Z3324,(R Z6790 u80 80),Z3324,Z3324⟩⟩,⟨⟨(R u76 Z525 76),(R Z4975 u93 93),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1427,(R Z5562 u93 93),Z1427,Z1427⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),Z6232,(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩,⟨Z3527,(R Z6961 u28 28),Z3527,Z3527⟩⟩,⟨⟨(R u7 Z720 7),Z5212,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1740,Z5688,Z1740,Z1740⟩,⟨Z2680,Z6404,Z2680,Z2680⟩,⟨Z3742,(R (R Z7450 u28 28) u80 80),Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4267 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1038,(R Z5347 u90 90),Z1038,Z1038⟩,⟨(R u57 Z2091 57),Z5918,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6713,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4719 u63 63) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u120 Z1217 120),Z5468,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2300,(R Z6110 u80 80),Z2300,Z2300⟩,⟨Z3373,Z6821,Z3373,Z3373⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),Z4998,(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨Z1558,Z5591,Z1558,Z1558⟩,⟨(R u121 Z2550 121),Z6272,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3579,(R (R Z7072 u28 28) u80 80),Z3579,Z3579⟩⟩,⟨⟨(R (R Z783 u8 8) u12 12),(R (R (R Z5234 u63 63) u93 93) u127 127),(R (R Z783 u8 8) u12 12),(R (R Z783 u8 8) u12 12)⟩,⟨(R u35 Z1768 35),(R Z5756 u107 107),(R u35 Z1768 35),(R u35 Z1768 35)⟩,⟨Z2723,Z6448,Z2723,Z2723⟩,⟨Z3792,(R Z7528 u28 28),Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4383 u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1083,(R (R (R Z5381 u63 63) u90 90) u127 127),Z1083,Z1083⟩,⟨Z2154,Z5982,Z2154,Z2154⟩,⟨Z3071,(R Z6733 u80 80),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4936 u63 63) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1312 u28 28),Z5494,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u62 Z2351 62),Z6148,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3425,Z6859,Z3425,Z3425⟩⟩,⟨⟨(R Z646 u93 93),(R (R (R Z5028 u63 63) u107 107) u127 127),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5624 u63 63) u107 107) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2602,(R Z6316 u80 80),Z2602,Z2602⟩,⟨Z3632,Z7244,Z3632,Z3632⟩⟩,⟨⟨(R u65 Z854 65),Z5273,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u40 Z1829 40),Z5781,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u62 Z2781 62),Z6500,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3841,(R Z7593 u28 28),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4554 u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1119,(R (R (R Z5407 u63 63) u90 90) u127 127),Z1119,Z1119⟩,⟨(R u35 Z2198 35),Z6022,(R u35 Z2198 35),(R u35 Z2198 35)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6756,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u76 Z470 76),Z4954,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1374,(R Z5530 u93 93),Z1374,Z1374⟩,⟨(R (R Z2448 u107 107) u127 127),Z6186,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3473,Z6895,Z3473,Z3473⟩⟩,⟨⟨(R Z677 u30 30),(R (R Z5053 u63 63) u127 127),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u35 (R u1 Z1672 1) 35),(R Z5663 u107 107),(R u35 (R u1 Z1672 1) 35),(R u35 (R u1 Z1672 1) 35)⟩,⟨Z2648,(R Z6362 u28 28),Z2648,Z2648⟩,⟨Z3691,(R Z7343 u28 28),Z3691,Z3691⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5297 u63 63) u127 127),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R Z1869 u99 99) u104 104),(R Z5805 u107 107),(R (R Z1869 u99 99) u104 104),(R (R Z1869 u99 99) u104 104)⟩,⟨(R (R u120 (R Z2926 u118 118) 120) u128 128),(R Z6562 u28 28),(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R u120 (R Z2926 u118 118) 120) u128 128)⟩,⟨Z3878,Z7663,Z3878,Z3878⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4054,(R Z7695 u28 28),(R u1 Z6 1)⟩,⟨Z917,(R (R Z5306 u63 63) u127 127),Z917,Z917⟩,⟨(R (R Z1894 u38 38) u39 39),(R (R (R Z5813 u63 63) u107 107) u127 127),(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨(R u57 Z2939 57),Z6580,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z247,Z4584,Z247,Z247⟩,⟨(R Z1128 u118 118),(R Z5419 u93 93),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2212,Z6032,Z2212,Z2212⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z6769 u28 28),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z484,Z4960,Z484,Z484⟩,⟨Z1384,(R Z5547 u93 93),Z1384,Z1384⟩,⟨(R (R Z2453 u107 107) u127 127),Z6198,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3503,Z6918,Z3503,Z3503⟩⟩,⟨⟨(R (R Z701 u80 80) u110 110),(R Z5196 u90 90),(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨(R u65 Z1703 65),Z5670,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2662 u99 99),Z6370,(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3710,Z7392,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4119 u63 63) u127 127),Z7773,(R u65 Z26 65)⟩,⟨(R u20 Z980 20),(R (R Z5332 u90 90) u93 93),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u71 Z2019 71),Z5848,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2956 121),Z6672,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4647 u63 63) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1167 71),Z5444,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u76 Z2281 76),Z6070,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3331,Z6803,Z3331,Z3331⟩⟩,⟨⟨(R u76 Z580 76),(R Z4982 u107 107),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R Z1469 u30 30),(R (R (R Z5571 u63 63) u93 93) u127 127),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u57 Z2518 57),Z6242,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3550,Z7012,Z3550,Z3550⟩⟩,⟨⟨(R u71 Z745 71),Z5218,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u102 Z1749 102),Z5696,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2694,(R Z6411 u28 28),Z2694,Z2694⟩,⟨Z3762,(R Z7491 u28 28),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4294 u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1050,(R Z5355 u90 90),Z1050,Z1050⟩,⟨Z2105,Z5960,Z2105,Z2105⟩,⟨Z3018,Z6718,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z363 71),(R Z4923 u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1229 u84 84),(R Z5474 u107 107),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2318,Z6120,Z2318,Z2318⟩,⟨Z3382,(R Z6839 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z609,Z5014,Z609,Z609⟩,⟨(R Z1579 u63 63),Z5609,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2570,Z6292,Z2570,Z2570⟩,⟨Z3595,(R Z7135 u28 28),Z3595,Z3595⟩⟩,⟨⟨(R u1 Z823 1),Z5242,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R u35 (R Z1791 u3 3) 35) u39 39),Z5766,(R (R u35 (R Z1791 u3 3) 35) u39 39),(R (R u35 (R Z1791 u3 3) 35) u39 39)⟩,⟨Z2741,Z6464,Z2741,Z2741⟩,⟨Z3818,Z7553,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4415 u93 93),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1100 u30 30),(R (R Z5388 u90 90) u107 107),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2162,(R Z5992 u28 28),Z2162,Z2162⟩,⟨Z3106,Z6742,Z3106,Z3106⟩⟩,⟨⟨(R u65 Z430 65),(R Z4942 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1358,(R (R Z5508 u63 63) u127 127),Z1358,Z1358⟩,⟨(R u62 Z2367 62),Z6164,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3445,Z6881,Z3445,Z3445⟩⟩,⟨⟨Z652,(R (R Z5035 u63 63) u127 127),Z652,Z652⟩,⟨Z1637,Z5632,Z1637,Z1637⟩,⟨(R Z2612 u118 118),(R Z6338 u80 80),(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3644,Z7262,Z3644,Z3644⟩⟩,⟨⟨Z873,(R Z5280 u107 107),Z873,Z873⟩,⟨(R u40 Z1835 40),(R Z5789 u107 107),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R (R (R Z2849 u39 39) u56 56) u63 63),Z6524,(R (R (R Z2849 u39 39) u56 56) u63 63),(R (R (R Z2849 u39 39) u56 56) u63 63)⟩,⟨Z3861,Z7603,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4066 u93 93),Z7728,(R u1 Z14 1)⟩,⟨Z958,(R Z5314 u90 90),Z958,Z958⟩,⟨(R u102 Z1900 102),(R (R Z5822 u63 63) u127 127),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u57 Z2944 57),Z6592,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R (R Z273 u8 8) u38 38),(R Z4594 u107 107),(R (R Z273 u8 8) u38 38),(R (R Z273 u8 8) u38 38)⟩,⟨(R u7 Z1137 7),(R Z5424 u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2245,(R Z6042 u80 80),Z2245,Z2245⟩,⟨Z3317,(R Z6779 u80 80),Z3317,Z3317⟩⟩,⟨⟨(R (R Z514 u3 3) u12 12),(R (R Z4965 u63 63) u127 127),(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,⟨Z1388,(R (R Z5552 u93 93) u107 107),Z1388,Z1388⟩,⟨(R u40 Z2463 40),Z6212,(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3515,Z6929,Z3515,Z3515⟩⟩,⟨⟨Z705,(R Z5201 u90 90),Z705,Z705⟩,⟨Z1720,(R Z5674 u107 107),Z1720,Z1720⟩,⟨Z2666,Z6390,Z2666,Z2666⟩,⟨Z3716,(R Z7407 u80 80),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4226,Z7849,(R u65 Z30 65)⟩,⟨(R u20 Z989 20),(R (R (R (R Z5339 u63 63) u90 90) u93 93) u127 127),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R (R u40 (R (R (R Z2053 u8 8) u38 38) u39 39) 40) u56 56),(R (R Z5856 u63 63) u127 127),(R (R u40 (R (R (R Z2053 u8 8) u38 38) u39 39) 40) u56 56),(R (R u40 (R (R (R Z2053 u8 8) u38 38) u39 39) 40) u56 56)⟩,⟨(R u121 Z2960 121),Z6695,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4687,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1174 71),Z5450,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2285,Z6094,Z2285,Z2285⟩,⟨Z3341,Z6809,Z3341,Z3341⟩⟩,⟨⟨(R u76 Z587 76),Z4986,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u126 Z1542 126),(R (R (R Z5576 u63 63) u93 93) u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u121 Z2535 121),Z6252,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3566,Z7035,Z3566,Z3566⟩⟩,⟨⟨(R u71 Z751 71),(R Z5225 u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1753,(R (R Z5701 u63 63) u127 127),Z1753,Z1753⟩,⟨Z2700,Z6428,Z2700,Z2700⟩,⟨Z3778,(R Z7502 u28 28),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4311 u63 63) u90 90) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1073 u93 93),(R (R (R Z5362 u63 63) u90 90) u127 127),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u121 Z2126 121),Z5968,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3032 57),Z6723,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4928 u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1245 57),Z5481,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2336,Z6128,Z2336,Z2336⟩,⟨Z3388,(R Z6845 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z621,Z5019,Z621,Z621⟩,⟨(R (R Z1601 u93 93) u127 127),Z5613,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2581,(R Z6300 u80 80),Z2581,Z2581⟩,⟨Z3611,Z7179,Z3611,Z3611⟩⟩,⟨⟨(R u65 Z840 65),Z5251,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u35 Z1821 35),Z5770,(R u35 Z1821 35),(R u35 Z1821 35)⟩,⟨Z2761,Z6484,Z2761,Z2761⟩,⟨Z3825,Z7564,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4462,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1104,(R (R (R Z5396 u63 63) u90 90) u127 127),Z1104,Z1104⟩,⟨Z2177,Z6000,Z2177,Z2177⟩,⟨(R Z3119 u128 128),Z6748,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨Z446,(R Z4946 u90 90),Z446,Z446⟩,⟨(R Z1364 u28 28),(R Z5514 u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2405,Z6172,Z2405,Z2405⟩,⟨Z3452,Z6887,Z3452,Z3452⟩⟩,⟨⟨Z657,(R (R Z5041 u63 63) u127 127),Z657,Z657⟩,⟨(R (R Z1656 u80 80) u128 128),(R (R Z5637 u63 63) u127 127),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u35 Z2623 35),(R Z6348 u80 80),(R u35 Z2623 35),(R u35 Z2623 35)⟩,⟨Z3651,(R Z7294 u80 80),Z3651,Z3651⟩⟩,⟨⟨(R u20 Z879 20),Z5287,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1859,(R (R (R Z5795 u63 63) u107 107) u127 127),Z1859,Z1859⟩,⟨(R u120 Z2855 120),(R Z6538 u28 28),(R u120 Z2855 120),(R u120 Z2855 120)⟩,⟨Z3866,(R Z7633 u28 28),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z4098,(R Z7744 u28 28),(R (R u1 Z18 1) u3 3)⟩,⟨(R Z967 u84 84),(R Z5320 u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1923,(R (R Z5831 u63 63) u127 127),Z1923,Z1923⟩,⟨(R u57 Z2948 57),Z6614,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u102 Z289 102),(R (R (R Z4618 u63 63) u107 107) u127 127),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u7 Z1145 7),(R Z5429 u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2253,Z6050,Z2253,Z2253⟩,⟨Z3321,(R Z6785 u80 80),Z3321,Z3321⟩⟩,⟨⟨(R Z519 u3 3),(R Z4971 u93 93),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨Z1392,(R Z5559 u93 93),Z1392,Z1392⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),Z6224,(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,⟨Z3522,(R Z6942 u80 80),Z3522,Z3522⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5207 u63 63) u90 90) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1735 u38 38),Z5680,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2674,Z6398,Z2674,Z2674⟩,⟨Z3737,(R Z7421 u80 80),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4255 u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1023,(R Z5344 u90 90),Z1023,Z1023⟩,⟨Z2083,(R (R Z5868 u63 63) u127 127),Z2083,Z2083⟩,⟨(R u121 Z2964 121),Z6704,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4707 u63 63) u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u20 Z1193 20),Z5465,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R Z2289 u107 107),Z6102,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3355,Z6815,Z3355,Z3355⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R Z4993 u107 107),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨Z1554,(R (R (R Z5586 u63 63) u93 93) u127 127),Z1554,Z1554⟩,⟨(R u121 Z2544 121),Z6260,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3572,Z7064,Z3572,Z3572⟩⟩,⟨⟨(R (R Z779 u8 8) u12 12),(R Z5230 u93 93),(R (R Z779 u8 8) u12 12),(R (R Z779 u8 8) u12 12)⟩,⟨(R u102 Z1757 102),(R Z5753 u107 107),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u120 Z2709 120),Z6440,(R u120 Z2709 120),(R u120 Z2709 120)⟩,⟨Z3784,(R Z7522 u28 28),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4367 u63 63) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1077,(R Z5376 u90 90),Z1077,Z1077⟩,⟨Z2141,Z5976,Z2141,Z2141⟩,⟨(R u121 Z3048 121),Z6730,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u1 Z401 1),Z4932,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u121 Z1277 121),Z5489,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2345 u110 110),Z6136,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3417,Z6852,Z3417,Z3417⟩⟩,⟨⟨Z629,(R Z5023 u107 107),Z629,Z629⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5618 u107 107),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2586,(R (R Z6310 u28 28) u80 80),Z2586,Z2586⟩,⟨Z3616,Z7211,Z3616,Z3616⟩⟩,⟨⟨(R u65 Z849 65),Z5269,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u40 (R u35 Z1825 35) 40),Z5775,(R u40 (R u35 Z1825 35) 40),(R u40 (R u35 Z1825 35) 40)⟩,⟨(R Z2769 u118 118),Z6492,(R Z2769 u118 118),(R Z2769 u118 118)⟩,⟨Z3837,(R Z7588 u28 28),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4486,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1113,(R (R (R Z5402 u63 63) u90 90) u127 127),Z1113,Z1113⟩,⟨(R Z2188 u110 110),Z6016,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3124,Z6752,Z3124,Z3124⟩⟩,⟨⟨Z460,(R (R (R Z4951 u63 63) u90 90) u127 127),Z460,Z460⟩,⟨Z1370,(R (R (R Z5520 u63 63) u93 93) u127 127),Z1370,Z1370⟩,⟨(R (R Z2427 u39 39) u63 63),Z6180,(R (R Z2427 u39 39) u63 63),(R (R Z2427 u39 39) u63 63)⟩,⟨Z3470,(R Z6891 u28 28),Z3470,Z3470⟩⟩,⟨⟨Z670,(R (R Z5046 u63 63) u127 127),Z670,Z670⟩,⟨(R u35 (R u1 Z1663 1) 35),(R (R Z5646 u63 63) u127 127),(R u35 (R u1 Z1663 1) 35),(R u35 (R u1 Z1663 1) 35)⟩,⟨Z2643,Z6356,Z2643,Z2643⟩,⟨Z3670,Z7316,Z3670,Z3670⟩⟩,⟨⟨Z897,Z5293,Z897,Z897⟩,⟨(R (R Z1866 u99 99) u104 104),(R (R (R Z5801 u63 63) u107 107) u127 127),(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨(R Z2877 u127 127),(R Z6556 u28 28),(R Z2877 u127 127),(R Z2877 u127 127)⟩,⟨Z3875,(R Z7649 u28 28),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4114,(R Z7764 u28 28),(R u65 Z22 65)⟩,⟨(R u20 Z973 20),(R (R (R Z5326 u63 63) u90 90) u127 127),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118),Z5839,(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118)⟩,⟨(R u121 Z2952 121),Z6628,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u102 Z293 102),Z4630,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u71 Z1158 71),(R Z5434 u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2264 u12 12),Z6060,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3325,(R Z6791 u80 80),Z3325,Z3325⟩⟩,⟨⟨(R Z545 u107 107),(R Z4977 u93 93),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u76 Z1430 76),(R (R (R Z5565 u63 63) u93 93) u127 127),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R (R (R Z2506 u80 80) u104 104) u110 110) u128 128),(R Z6234 u80 80),(R (R (R (R Z2506 u80 80) u104 104) u110 110) u128 128),(R (R (R (R Z2506 u80 80) u104 104) u110 110) u128 128)⟩,⟨Z3528,Z6968,Z3528,Z3528⟩⟩,⟨⟨(R u7 Z722 7),(R Z5213 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1741,Z5689,Z1741,Z1741⟩,⟨(R u20 Z2681 20),Z6406,(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3754,(R Z7457 u80 80),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4275 u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1044,(R Z5348 u90 90),Z1044,Z1044⟩,⟨(R u57 Z2093 57),Z5930,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6714,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4730 u63 63) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1222,Z5469,Z1222,Z1222⟩,⟨Z2302,(R Z6112 u80 80),Z2302,Z2302⟩,⟨Z3375,(R Z6829 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),Z5000,(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨Z1559,Z5592,Z1559,Z1559⟩,⟨(R u121 Z2551 121),Z6278,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3589,(R Z7078 u80 80),Z3589,Z3589⟩⟩,⟨⟨(R (R Z784 u8 8) u12 12),Z5237,(R (R Z784 u8 8) u12 12),(R (R Z784 u8 8) u12 12)⟩,⟨(R u35 Z1773 35),(R Z5757 u107 107),(R u35 Z1773 35),(R u35 Z1773 35)⟩,⟨Z2725,Z6452,Z2725,Z2725⟩,⟨Z3801,(R Z7529 u28 28),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4387 u93 93) u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1088,(R (R Z5382 u90 90) u107 107),Z1088,Z1088⟩,⟨Z2157,Z5984,Z2157,Z2157⟩,⟨(R Z3092 u64 64),Z6735,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4937 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5495,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u62 Z2354 62),Z6154,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3427,Z6860,Z3427,Z3427⟩⟩,⟨⟨Z647,Z5029,Z647,Z647⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5625,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2607 u118 118),(R Z6318 u80 80),(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3633,Z7245,Z3633,Z3633⟩⟩,⟨⟨(R u65 Z856 65),Z5275,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u40 Z1830 40),(R (R Z5782 u63 63) u127 127),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u62 Z2790 62),Z6512,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3854,(R Z7594 u28 28),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4555 u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1124 u118 118),(R (R (R Z5411 u63 63) u90 90) u127 127),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2202,Z6024,Z2202,Z2202⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6758,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z473,Z4956,Z473,Z473⟩,⟨Z1375,(R (R (R Z5531 u63 63) u93 93) u127 127),Z1375,Z1375⟩,⟨(R Z2449 u107 107),Z6188,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3475,Z6897,Z3475,Z3475⟩⟩,⟨⟨Z683,(R (R Z5056 u63 63) u127 127),Z683,Z683⟩,⟨(R u35 (R u1 Z1674 1) 35),Z5664,(R u35 (R u1 Z1674 1) 35),(R u35 (R u1 Z1674 1) 35)⟩,⟨Z2652,(R Z6363 u28 28),Z2652,Z2652⟩,⟨Z3692,Z7349,Z3692,Z3692⟩⟩,⟨⟨(R Z913 u84 84),Z5298,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1870 u104 104),(R (R (R Z5806 u63 63) u107 107) u127 127),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R Z6564 u28 28),(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128)⟩,⟨Z3879,Z7683,Z3879,Z3879⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4055,Z7701,(R u1 Z7 1)⟩,⟨(R u20 Z922 20),(R (R Z5309 u63 63) u127 127),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R (R Z1895 u38 38) u39 39),(R (R (R Z5816 u63 63) u107 107) u127 127),(R (R Z1895 u38 38) u39 39),(R (R Z1895 u38 38) u39 39)⟩,⟨(R u57 Z2940 57),Z6586,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z268 u8 8),(R (R Z4586 u63 63) u127 127),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1129,(R Z5421 u93 93),Z1129,Z1129⟩,⟨Z2242,Z6034,Z2242,Z2242⟩,⟨(R u126 Z3199 126),Z6771,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R Z491 u90 90),Z4961,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1385,(R Z5549 u93 93),Z1385,Z1385⟩,⟨Z2454,Z6200,Z2454,Z2454⟩,⟨Z3505,Z6919,Z3505,Z3505⟩⟩,⟨⟨(R (R Z702 u80 80) u110 110),(R Z5198 u90 90),(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨(R u65 Z1704 65),(R (R Z5671 u63 63) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2663 u99 99),Z6372,(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3712,(R Z7398 u80 80),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4191 u90 90),Z7791,(R u65 Z27 65)⟩,⟨(R u20 Z982 20),(R (R Z5333 u90 90) u93 93),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u71 Z2023 71),(R (R Z5849 u63 63) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2957 121),Z6690,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4648 u63 63) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1169 71),(R Z5445 u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2282,Z6080,Z2282,Z2282⟩,⟨Z3333,Z6804,Z3333,Z3333⟩⟩,⟨⟨(R u76 Z581 76),Z4983,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R Z1470 u30 30),(R Z5572 u93 93),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u57 Z2522 57),Z6244,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3551,Z7024,Z3551,Z3551⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5221 u63 63) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u102 Z1750 102),(R (R Z5697 u63 63) u127 127),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2695,(R Z6412 u28 28),Z2695,Z2695⟩,⟨Z3763,Z7497,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4307 u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1056,(R Z5356 u90 90),Z1056,Z1056⟩,⟨(R u121 Z2115 121),Z5962,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3020 57),Z6719,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4924,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1235,(R Z5475 u107 107),Z1235,Z1235⟩,⟨Z2320,Z6122,Z2320,Z2320⟩,⟨Z3384,(R Z6840 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z615,Z5015,Z615,Z615⟩,⟨Z1584,Z5610,Z1584,Z1584⟩,⟨Z2572,(R Z6294 u80 80),Z2572,Z2572⟩,⟨Z3596,Z7148,Z3596,Z3596⟩⟩,⟨⟨(R u1 Z825 1),Z5243,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1818,(R (R Z5767 u63 63) u127 127),Z1818,Z1818⟩,⟨Z2743,Z6472,Z2743,Z2743⟩,⟨Z3821,Z7561,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4418 u63 63) u93 93) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1101 u30 30),(R (R (R (R Z5389 u63 63) u90 90) u107 107) u127 127),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2164,Z5994,Z2164,Z2164⟩,⟨Z3107,Z6745,Z3107,Z3107⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4943 u90 90) u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1359,(R Z5509 u93 93),Z1359,Z1359⟩,⟨(R Z2370 u38 38),Z6166,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3446,Z6884,Z3446,Z3446⟩⟩,⟨⟨Z653,Z5036,Z653,Z653⟩,⟨Z1643,Z5633,Z1643,Z1643⟩,⟨Z2613,(R Z6340 u80 80),Z2613,Z2613⟩,⟨Z3645,Z7287,Z3645,Z3645⟩⟩,⟨⟨(R u20 Z875 20),(R Z5283 u107 107),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R u40 Z1836 40),(R Z5791 u107 107),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R (R (R Z2850 u39 39) u56 56) u63 63),Z6532,(R (R (R Z2850 u39 39) u56 56) u63 63),(R (R (R Z2850 u39 39) u56 56) u63 63)⟩,⟨Z3862,Z7627,Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4083,(R Z7737 u28 28),(R u1 Z15 1)⟩,⟨Z961,(R Z5317 u90 90),Z961,Z961⟩,⟨(R u102 Z1902 102),Z5824,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u57 Z2945 57),Z6594,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u102 Z286 102),(R Z4595 u107 107),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u7 Z1139 7),(R Z5425 u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2247,(R Z6044 u80 80),Z2247,Z2247⟩,⟨Z3318,(R Z6780 u80 80),Z3318,Z3318⟩⟩,⟨⟨(R (R Z515 u3 3) u12 12),(R Z4966 u93 93),(R (R Z515 u3 3) u12 12),(R (R Z515 u3 3) u12 12)⟩,⟨Z1389,(R (R Z5553 u93 93) u107 107),Z1389,Z1389⟩,⟨Z2467,Z6218,Z2467,Z2467⟩,⟨Z3517,(R Z6932 u80 80),Z3517,Z3517⟩⟩,⟨⟨(R u7 Z707 7),(R Z5202 u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1726,(R Z5676 u107 107),Z1726,Z1726⟩,⟨Z2668,Z6392,Z2668,Z2668⟩,⟨Z3729,(R Z7409 u80 80),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4247,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R u20 Z992 20) u28 28),(R Z5340 u90 90),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R (R u40 (R (R (R Z2054 u8 8) u38 38) u39 39) 40) u56 56),(R (R Z5859 u63 63) u127 127),(R (R u40 (R (R (R Z2054 u8 8) u38 38) u39 39) 40) u56 56),(R (R u40 (R (R (R Z2054 u8 8) u38 38) u39 39) 40) u56 56)⟩,⟨(R u121 Z2961 121),Z6698,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4690 u63 63) u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1175 71),Z5452,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u76 Z2286 76),Z6096,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3351,Z6810,Z3351,Z3351⟩⟩,⟨⟨(R u76 Z588 76),Z4987,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u126 Z1546 126),(R Z5577 u93 93),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2538 121),(R Z6254 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3568,Z7054,Z3568,Z3568⟩⟩,⟨⟨(R Z754 u80 80),(R (R Z5226 u93 93) u107 107),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1754,Z5703,Z1754,Z1754⟩,⟨(R u120 Z2703 120),Z6434,(R u120 Z2703 120),(R u120 Z2703 120)⟩,⟨Z3780,Z7508,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4312 u63 63) u90 90) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1074 u93 93),(R (R Z5373 u90 90) u107 107),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u121 Z2128 121),(R Z5970 u80 80),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3033 57),Z6727,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4929,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1248 57),Z5482,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2339,(R Z6130 u28 28),Z2339,Z2339⟩,⟨Z3390,(R Z6846 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z623,(R (R Z5020 u63 63) u127 127),Z623,Z623⟩,⟨(R (R Z1602 u93 93) u127 127),Z5615,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2582,(R Z6302 u80 80),Z2582,Z2582⟩,⟨Z3613,(R Z7189 u80 80),Z3613,Z3613⟩⟩,⟨⟨(R u65 Z843 65),Z5253,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u35 Z1822 35),Z5772,(R u35 Z1822 35),(R u35 Z1822 35)⟩,⟨Z2764,Z6486,Z2764,Z2764⟩,⟨Z3830,(R Z7568 u28 28),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),(R (R Z4466 u63 63) u127 127),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1105,(R Z5397 u90 90),Z1105,Z1105⟩,⟨(R Z2183 u110 110),Z6006,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R Z3120 u128 128),(R Z6749 u80 80),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z447,(R Z4947 u90 90),Z447,Z447⟩,⟨(R Z1365 u28 28),(R Z5515 u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2408,(R Z6174 u80 80),Z2408,Z2408⟩,⟨Z3456,Z6888,Z3456,Z3456⟩⟩,⟨⟨Z659,Z5042,Z659,Z659⟩,⟨(R (R Z1657 u80 80) u128 128),Z5639,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u35 Z2632 35),Z6350,(R u35 Z2632 35),(R u35 Z2632 35)⟩,⟨Z3661,(R (R Z7297 u28 28) u80 80),Z3661,Z3661⟩⟩,⟨⟨Z881,Z5290,Z881,Z881⟩,⟨Z1860,(R Z5796 u107 107),Z1860,Z1860⟩,⟨(R u120 Z2857 120),(R Z6546 u28 28),(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨Z3868,Z7639,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4099,(R Z7746 u28 28),(R u65 Z19 65)⟩,⟨(R Z968 u84 84),(R Z5321 u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u102 Z1957 102),(R (R Z5834 u63 63) u127 127),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u121 Z2949 121),Z6620,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z290,(R (R (R Z4619 u63 63) u107 107) u127 127),Z290,Z290⟩,⟨(R u7 Z1146 7),(R (R (R Z5430 u63 63) u93 93) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2254,Z6052,Z2254,Z2254⟩,⟨Z3322,(R Z6787 u80 80),Z3322,Z3322⟩⟩,⟨⟨(R u76 Z520 76),(R Z4972 u93 93),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1393,(R Z5560 u93 93),Z1393,Z1393⟩,⟨(R (R (R Z2503 u80 80) u110 110) u128 128),Z6226,(R (R (R Z2503 u80 80) u110 110) u128 128),(R (R (R Z2503 u80 80) u110 110) u128 128)⟩,⟨Z3524,(R Z6949 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z716 7),(R Z5208 u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1737 u38 38),Z5685,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u20 Z2675 20),Z6400,(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3739,(R (R Z7444 u28 28) u80 80),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z35,(R Z4262 u90 90),Z35,Z35⟩,⟨Z1027,(R Z5345 u90 90),Z1027,Z1027⟩,⟨(R u57 Z2086 57),(R (R Z5871 u63 63) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6708,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z328 71),Z4715,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1206 u8 8) u56 56),Z5466,(R (R Z1206 u8 8) u56 56),(R (R Z1206 u8 8) u56 56)⟩,⟨Z2295,Z6104,Z2295,Z2295⟩,⟨Z3359,Z6818,Z3359,Z3359⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),Z4995,(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨Z1555,Z5588,Z1555,Z1555⟩,⟨(R u121 Z2547 121),Z6262,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3574,(R Z7068 u80 80),Z3574,Z3574⟩⟩,⟨⟨(R (R Z780 u8 8) u12 12),(R Z5231 u93 93),(R (R Z780 u8 8) u12 12),(R (R Z780 u8 8) u12 12)⟩,⟨Z1758,(R Z5754 u107 107),Z1758,Z1758⟩,⟨(R Z2716 u84 84),Z6444,(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3786,(R Z7523 u28 28),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4370 u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1079,(R Z5377 u90 90),Z1079,Z1079⟩,⟨Z2145,Z5978,Z2145,Z2145⟩,⟨(R u121 Z3059 121),Z6731,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4933,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5492,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R Z2346 u110 110),Z6138,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3422,Z6853,Z3422,Z3422⟩⟩,⟨⟨Z632,(R Z5024 u107 107),Z632,Z632⟩,⟨Z1606,(R Z5619 u107 107),Z1606,Z1606⟩,⟨Z2589,(R (R Z6312 u28 28) u80 80),Z2589,Z2589⟩,⟨Z3619,(R Z7217 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R u65 Z851 65),Z5270,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u35 Z1827 35),Z5777,(R u35 Z1827 35),(R u35 Z1827 35)⟩,⟨(R Z2770 u118 118),(R Z6494 u28 28),(R Z2770 u118 118),(R Z2770 u118 118)⟩,⟨Z3839,(R Z7589 u28 28),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4494,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1114,(R Z5403 u90 90),Z1114,Z1114⟩,⟨(R u35 Z2194 35),Z6018,(R u35 Z2194 35),(R u35 Z2194 35)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6753,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4952 u93 93),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1372,(R Z5524 u93 93),Z1372,Z1372⟩,⟨Z2429,Z6182,Z2429,Z2429⟩,⟨Z3471,Z6892,Z3471,Z3471⟩⟩,⟨⟨(R Z675 u30 30),Z5047,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u1 Z1666 1),(R (R Z5649 u63 63) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2644,Z6358,Z2644,Z2644⟩,⟨Z3689,(R Z7322 u28 28),Z3689,Z3689⟩⟩,⟨⟨Z909,Z5294,Z909,Z909⟩,⟨(R (R Z1867 u99 99) u104 104),(R Z5802 u107 107),(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨(R u120 Z2911 120),(R Z6558 u28 28),(R u120 Z2911 120),(R u120 Z2911 120)⟩,⟨Z3876,Z7656,Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4115,(R Z7765 u28 28),(R u65 Z23 65)⟩,⟨(R u20 Z974 20),(R (R Z5327 u90 90) u93 93),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),Z5841,(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,⟨(R u121 Z2953 121),Z6660,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z294,Z4632,Z294,Z294⟩,⟨(R u71 Z1161 71),Z5437,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2267 u12 12),(R Z6062 u28 28),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3326,Z6795,Z3326,Z3326⟩⟩,⟨⟨(R u76 Z574 76),(R (R (R Z4978 u63 63) u93 93) u127 127),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u76 Z1439 76),(R Z5566 u93 93),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2507,(R Z6236 u80 80),Z2507,Z2507⟩,⟨Z3531,Z6978,Z3531,Z3531⟩⟩,⟨⟨(R u7 Z723 7),Z5215,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u102 Z1743 102),Z5691,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R u20 Z2682 20),Z6408,(R u20 Z2682 20),(R u20 Z2682 20)⟩,⟨Z3756,(R Z7458 u80 80),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4278 u90 90) u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1046,(R (R (R Z5351 u63 63) u90 90) u127 127),Z1046,Z1046⟩,⟨(R u57 Z2095 57),Z5954,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6715,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4731 u63 63) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u120 Z1223 120),Z5471,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2308,Z6114,Z2308,Z2308⟩,⟨Z3376,Z6831,Z3376,Z3376⟩⟩,⟨⟨Z599,(R (R Z5001 u63 63) u127 127),Z599,Z599⟩,⟨Z1564,Z5596,Z1564,Z1564⟩,⟨Z2560,Z6280,Z2560,Z2560⟩,⟨Z3591,(R Z7085 u28 28),Z3591,Z3591⟩⟩,⟨⟨Z811,(R Z5238 u107 107),Z811,Z811⟩,⟨(R (R u35 (R Z1787 u3 3) 35) u39 39),(R Z5759 u107 107),(R (R u35 (R Z1787 u3 3) 35) u39 39),(R (R u35 (R Z1787 u3 3) 35) u39 39)⟩,⟨Z2732,(R Z6454 u28 28),Z2732,Z2732⟩,⟨Z3803,(R Z7530 u28 28),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4392 u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1092,(R (R Z5383 u90 90) u107 107),Z1092,Z1092⟩,⟨Z2159,Z5986,Z2159,Z2159⟩,⟨(R (R Z3093 u28 28) u64 64),Z6737,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4938 u90 90) u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1341,(R (R Z5498 u63 63) u127 127),Z1341,Z1341⟩,⟨(R u62 Z2358 62),Z6156,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3430,Z6861,Z3430,Z3430⟩⟩,⟨⟨(R Z649 u93 93),Z5030,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5626,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2608 u118 118),(R Z6328 u80 80),(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3635,(R Z7253 u28 28),Z3635,Z3635⟩⟩,⟨⟨Z859,(R (R Z5276 u63 63) u127 127),Z859,Z859⟩,⟨(R u40 Z1831 40),Z5784,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2825,Z6518,Z2825,Z2825⟩,⟨Z3858,(R Z7595 u28 28),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4562,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1125 u118 118),(R (R (R Z5414 u63 63) u90 90) u127 127),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u35 Z2204 35),Z6026,(R u35 Z2204 35),(R u35 Z2204 35)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6760,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4957 u107 107),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1376,(R Z5544 u93 93),Z1376,Z1376⟩,⟨(R (R Z2450 u107 107) u127 127),Z6192,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3477,Z6898,Z3477,Z3477⟩⟩,⟨⟨Z686,(R Z5193 u90 90),Z686,Z686⟩,⟨(R u65 Z1692 65),Z5665,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2657,(R Z6364 u28 28),Z2657,Z2657⟩,⟨Z3696,(R Z7353 u28 28),Z3696,Z3696⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5301,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1871,(R Z5809 u107 107),Z1871,Z1871⟩,⟨(R (R u120 (R Z2929 u104 104) 120) u128 128),(R Z6566 u28 28),(R (R u120 (R Z2929 u104 104) 120) u128 128),(R (R u120 (R Z2929 u104 104) 120) u128 128)⟩,⟨Z3881,(R Z7688 u28 28),Z3881,Z3881⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42341 ok42341)
