import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s36939 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 94565113888779) (lf 7231916392896497319958) (lf 90117)) (node (lf 35736342749209) (lf 123156845821996) (lf 35736342749209) (lf 35736342749209)) (node (lf 105565935583414) (lf 8486529211176512684116) (lf 105565935583414) (lf 105565935583414)) (node (lf 135805726941383) (lf 138003608961118) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 9740205143287027277830) (lf 123152819290123) (lf 828753601907441700) (lf 9740205143287027277830)) (node (lf 12416589991) (lf 8265123228703135580212) (lf 12416589991) (lf 12416589991)) (node (lf 113263053914246) (lf 1130493675550572552) (lf 113263053914246) (lf 113263053914246)) (node (lf 1859763) (lf 7231799291609604079624) (lf 1859763) (lf 1859763))) (node (node (lf 5570207763) (lf 864774698855563288) (lf 999903583229689918) (lf 5570207763)) (node (lf 11879702699) (lf 9150620988537844842550) (lf 11879702699) (lf 11879702699)) (node (lf 15034073292) (lf 1130512368053829652) (lf 15034073292) (lf 15034073292)) (node (lf 3227913) (lf 5534689831825006821388) (lf 3227913) (lf 3227913))) (node (node (lf 48930482233353) (lf 1116978477548503068) (lf 48930482233353) (lf 48930482233353)) (node (lf 101717107957911) (lf 1116998268758130752) (lf 101717107957911) (lf 101717107957911)) (node (lf 120410684874907) (lf 1103489671851704356) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162443) (lf 8191210129628363997196) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1138823) (lf 12214951990) (lf 8191246163922941165590) (lf 1138823)) (node (lf 11476967587) (lf 9150611975841031946284) (lf 11476967587) (lf 11476967587)) (node (lf 140750441922736) (lf 125359358771296) (lf 140750441922736) (lf 140750441922736)) (node (lf 58830449360938) (lf 1130534361507938372) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 81000834017446539126980612) (lf 702645109585575960) (lf 828755801064947750) (lf 81000834017446539126980612)) (node (lf 828759099600830600) (lf 8043618185729653817398) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 99740291179273090748661770) (lf 1130514566271811592) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16577781943) (lf 972852292208558088) (lf 16577781943) (lf 16577781943))) (node (node (lf 29139004465171) (lf 8412670144302153367576) (lf 8191237178713918963774) (lf 29139004465171)) (node (lf 62125695672337) (lf 8265096210403906191418) (lf 62125695672337) (lf 62125695672337)) (node (lf 48933972254741) (lf 1103486372377247766) (lf 48933972254741) (lf 48933972254741)) (node (lf 3178773) (lf 6051207673089068548108) (lf 3178773) (lf 3178773))) (node (node (lf 1269787) (lf 1008892085552283676) (lf 1269787) (lf 1269787)) (node (lf 106115288719541) (lf 119853881704520) (lf 106115288719541) (lf 106115288719541)) (node (lf 14967062734) (lf 1103486373450989606) (lf 14967062734) (lf 14967062734)) (node (lf 94567060045835) (lf 6272586620770541846548) (lf 94567060045835) (lf 94567060045835)))) (node (node (node (lf 1409392645) (lf 105560230330375) (lf 7969885237237047148570) (lf 1409392645)) (node (lf 12148056227) (lf 864790089333997620) (lf 12148056227) (lf 12148056227)) (node (lf 14161633475) (lf 8486529214475047567450) (lf 14161633475) (lf 14161633475)) (node (lf 7449927727) (lf 1130534363252768862) (lf 7449927727) (lf 7449927727))) (node (node (lf 253963) (lf 8264916047727113371672) (lf 8191327237512327004198) (lf 253963)) (node (lf 837764100167843978) (lf 100063074910262) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 42336164282380) (lf 1130496974353940492) (lf 42336164282380) (lf 42336164282380)) (node (lf 2056411) (lf 7969741112153366380552) (lf 2056411) (lf 2056411))) (node (node (lf 117108257235077) (lf 1008889886931681304) (lf 117108257235077) (lf 117108257235077)) (node (lf 3959873587) (lf 1116994970223198266) (lf 3959873587) (lf 3959873587)) (node (lf 66526963769429) (lf 1130507970409906202) (lf 66526963769429) (lf 66526963769429)) (node (lf 3277089) (lf 8781343810401557757964) (lf 3277089) (lf 3277089))) (node (node (lf 981870491076804746) (lf 8043600165833586163756) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 12953526425) (lf 954875278302806092) (lf 12953526425) (lf 12953526425)) (node (lf 15369789635) (lf 1103489672254357546) (lf 15369789635) (lf 15369789635)) (node (lf 981868290979348504) (lf 7969741118750436147220) (lf 981868290979348504) (lf 981868290979348504)))) (node (node (node (lf 7231862348606289805445) (lf 15033171979) (lf 107764488110112) (lf 7231862348606289805445)) (node (lf 10846928735012479320070) (lf 918833287546896436) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 125908377247941) (lf 1117018059967381604) (lf 125908377247941) (lf 125908377247941)) (node (lf 811059) (lf 5682263782215928414216) (lf 811059) (lf 811059))) (node (node (lf 1187857) (lf 8412535036313332006936) (lf 972878686393663536) (lf 1187857)) (node (lf 792728653582860428) (lf 123157516910646) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7449731147) (lf 1103464382010146836) (lf 7449731147) (lf 7449731147)) (node (lf 17249018081) (lf 999900281473581064) (lf 17249018081) (lf 17249018081))) (node (node (lf 100615582834835) (lf 8486313007608072929308) (lf 100615582834835) (lf 100615582834835)) (node (lf 29140413874196) (lf 125357211287616) (lf 29140413874196) (lf 29140413874196)) (node (lf 136354476007636) (lf 138001460477984) (lf 136354476007636) (lf 136354476007636)) (node (lf 3211569) (lf 7453250294686092181516) (lf 3211569) (lf 3211569))) (node (node (lf 10537353364) (lf 9150449846254446313516) (lf 10537353364) (lf 10537353364)) (node (lf 1126004372998078634) (lf 119860995244116) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 61029808365607) (lf 1130512369932877872) (lf 61029808365607) (lf 61029808365607)) (node (lf 981870490002604060) (lf 828747003898052630) (lf 981870490002604060) (lf 981870490002604060))))) (node (node (node (node (lf 155659) (lf 1116987274916986924) (lf 882806692101259286) (lf 155659)) (node (lf 53330676293657) (lf 11543642156) (lf 53330676293657) (lf 53330676293657)) (node (lf 1581121) (lf 1035944469642133588) (lf 1581121) (lf 1581121)) (node (lf 9076870067985174806694) (lf 1130511271360757822) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 106507) (lf 126450951569419) (lf 7969759141945038684196) (lf 106507)) (node (lf 1515687) (lf 1008905280094470196) (lf 1515687) (lf 1515687)) (node (lf 1035941177349128326) (lf 1130496974085505032) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2007269) (lf 693629111553441800) (lf 2007269) (lf 2007269))) (node (node (lf 3422773267) (lf 10201137176) (lf 999906881764573252) (lf 3422773267)) (node (lf 11745452199) (lf 7822284280641524072506) (lf 11745452199) (lf 11745452199)) (node (lf 15034073232) (lf 1130534358286712852) (lf 15034073232) (lf 15034073232)) (node (lf 3178765) (lf 6124985642184786214924) (lf 3178765) (lf 3178765))) (node (node (lf 101715094462601) (lf 8412670146501176623132) (lf 101715094462601) (lf 101715094462601)) (node (lf 135802102669463) (lf 14227767368) (lf 135802102669463) (lf 135802102669463)) (node (lf 1126020317460381850) (lf 1103492970386636836) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3342667) (lf 8191237151226128269324) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1204363) (lf 12483387450) (lf 792718200034033690) (lf 1204363)) (node (lf 12013854883) (lf 94565517049900) (lf 12013854883) (lf 12013854883)) (node (lf 5033730115) (lf 136354475212896) (lf 5033730115) (lf 5033730115)) (node (lf 130307430383788) (lf 1103503967784779846) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 95118293049477) (lf 8412417942723020161048) (lf 882806693175001126) (lf 95118293049477)) (node (lf 58827831877675) (lf 9150422830154240180278) (lf 58827831877675) (lf 58827831877675)) (node (lf 120410416455883) (lf 1130525561388253192) (lf 120410416455883) (lf 120410416455883)) (node (lf 991350) (lf 6493992579054663139336) (lf 991350) (lf 991350))) (node (node (lf 46732801187861) (lf 9150539907251877609496) (lf 8191327250706466537534) (lf 46732801187861)) (node (lf 11216124835161333678096) (lf 119859250413626) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 48384216432660) (lf 1103490770423824406) (lf 48384216432660) (lf 48384216432660)) (node (lf 3211543) (lf 7231799293808627335180) (lf 3211543) (lf 3211543))) (node (node (lf 50031738724379) (lf 9150611967044938924060) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953526455) (lf 123152819290184) (lf 12953526455) (lf 12953526455)) (node (lf 53332622901280) (lf 1103490771497566246) (lf 53332622901280) (lf 53332622901280)) (node (lf 702645113813434392) (lf 7231817312605183361044) (lf 702645113813434392) (lf 702645113813434392)))) (node (node (node (lf 4630683653) (lf 1116998270033264704) (lf 972867685371379744) (lf 4630683653)) (node (lf 12148121765) (lf 8486367063997741006900) (lf 12148121765) (lf 12148121765)) (node (lf 46734143692867) (lf 1035947768579670106) (lf 46734143692867) (lf 46734143692867)) (node (lf 131407076245678) (lf 630578716770140168) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 647215) (lf 6715425574329711493144) (lf 8191147095726255112234) (lf 647215)) (node (lf 26941055131661) (lf 918834386655871030) (lf 26941055131661) (lf 26941055131661)) (node (lf 13758980237) (lf 1103486371706159116) (lf 13758980237) (lf 13758980237)) (node (lf 2105589) (lf 7305676339897124077576) (lf 2105589) (lf 2105589))) (node (node (lf 117110136348821) (lf 1026904285441196056) (lf 117110136348821) (lf 117110136348821)) (node (lf 12550840499) (lf 8412634137495366893632) (lf 12550840499) (lf 12550840499)) (node (lf 66526426865689) (lf 1130514567479771162) (lf 66526426865689) (lf 66526426865689)) (node (lf 3162407) (lf 882782497342226444) (lf 3162407) (lf 3162407))) (node (node (lf 1286173) (lf 9150404810258172526636) (lf 1286173) (lf 1286173)) (node (lf 9150449853405433594008) (lf 13691125836) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 1035953273856082082) (lf 1103500667370799146) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 1116976279532273688) (lf 882806691967041556) (lf 1116976279532273688) (lf 1116976279532273688)))) (node (node (node (lf 319495) (lf 15436177510) (lf 122058139484192) (lf 319495)) (node (lf 88859811120685952352403462) (lf 8412670159695316156468) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1026937276964839618) (lf 1117019159479058534) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 2056437) (lf 6493920521460625080328) (lf 2056437) (lf 2056437))) (node (node (lf 2214731785) (lf 9150404799263056248856) (lf 7305793455477668479024) (lf 2214731785)) (node (lf 1062946280693858444) (lf 12214730806) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1695947) (lf 1103472078591655956) (lf 1695947) (lf 1695947)) (node (lf 3162371) (lf 7969849198544423469064) (lf 3162371) (lf 3162371))) (node (node (lf 100065759912070) (lf 7084369465202851627036) (lf 100065759912070) (lf 100065759912070)) (node (lf 101716973625493) (lf 136352327729216) (lf 101716973625493) (lf 101716973625493)) (node (lf 136354476007576) (lf 134705073340448) (lf 136354476007576) (lf 136354476007576)) (node (lf 3277119) (lf 828759097855049740) (lf 3277119) (lf 3277119))) (node (node (lf 2214846491) (lf 94565114118188) (lf 2214846491) (lf 2214846491)) (node (lf 9224227823600260169882) (lf 14227947604) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 65427854647335) (lf 1103503966308384816) (lf 65427854647335) (lf 65427854647335)) (node (lf 810742499986800684) (lf 891795194289324054) (lf 810742499986800684) (lf 810742499986800684))))) (node (node (node (node (lf 548883) (lf 918833285130780683) (lf 999900282413105174) (lf 548883)) (node (lf 87046201075363972919787536) (lf 981879283881033772) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 35738289045536) (lf 1117009263874359380) (lf 35738289045536) (lf 35738289045536)) (node (lf 2040037) (lf 1130525565012131902) (lf 2040037) (lf 2040037))) (node (node (lf 1155211) (lf 136347495776267) (lf 1071957877390688292) (lf 1155211)) (node (lf 1450149) (lf 1035926877858742324) (lf 1450149) (lf 1450149)) (node (lf 48933166948361) (lf 138001058430984) (lf 48933166948361) (lf 48933166948361)) (node (lf 991351) (lf 738665108095631368) (lf 991351) (lf 991351))) (node (node (lf 12013707411) (lf 83570400493592) (lf 999907981276201030) (lf 12013707411)) (node (lf 16040452263) (lf 8486367067296275890234) (lf 16040452263) (lf 16040452263)) (node (lf 14698586323) (lf 1103472078725873686) (lf 14698586323) (lf 14698586323)) (node (lf 3293453) (lf 7010429357724455305228) (lf 3293453) (lf 3293453))) (node (node (lf 119307280490633) (lf 9150539909450900865052) (lf 119307280490633) (lf 119307280490633)) (node (lf 135802505322647) (lf 14630469704) (lf 135802505322647) (lf 135802505322647)) (node (lf 6510338079) (lf 1130525563267301412) (lf 6510338079) (lf 6510338079)) (node (lf 3211615) (lf 8781559983183671934988) (lf 3211615) (lf 3211615)))) (node (node (node (lf 1597587) (lf 1035930177937129530) (lf 891797393312579610) (lf 1597587)) (node (lf 8338730055520019054755) (lf 7822239241346715402292) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6644392003) (lf 136354743648356) (lf 6644392003) (lf 6644392003)) (node (lf 7584211047) (lf 1103503968053215306) (lf 7584211047) (lf 7584211047))) (node (node (lf 6346382602072256233604) (lf 9150287705672744402968) (lf 999900283486847014) (lf 6346382602072256233604)) (node (lf 90068884532267570048622602) (lf 8043645207327418089526) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 927853687049044106) (lf 1130484879725854732) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 141303956299993) (lf 7453223270889304653832) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 117108257235091) (lf 126454038577176) (lf 7969885260326791331908) (lf 117108257235091)) (node (lf 11879686289) (lf 8486484160886587736122) (lf 11879686289) (lf 11879686289)) (node (lf 119311307415701) (lf 1130525562327777302) (lf 119311307415701) (lf 119311307415701)) (node (lf 3162395) (lf 6272586616372495335436) (lf 3162395) (lf 3162395))) (node (node (lf 85232590831888008332066826) (lf 1116978477548781596) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16711622839) (lf 1117018059967332424) (lf 16711622839) (lf 16711622839)) (node (lf 17248821471) (lf 1130522264866586662) (lf 17248821471) (lf 17248821471)) (node (lf 774702701744422923) (lf 101165002129428) (lf 774702701744422923) (lf 774702701744422923)))) (node (node (node (lf 11074084997) (lf 112157300195339) (lf 792726996127137824) (lf 11074084997)) (node (lf 15369412773) (lf 12080185396) (lf 15369412773) (lf 15369412773)) (node (lf 55530505183301) (lf 1026943867457142880) (lf 55530505183301) (lf 55530505183301)) (node (lf 925806) (lf 6493884492663606050824) (lf 925806) (lf 925806))) (node (node (lf 1433745) (lf 810731503327019032) (lf 1071957877793341482) (lf 1433745)) (node (lf 26391299309580) (lf 8043735279319965663286) (lf 26391299309580) (lf 26391299309580)) (node (lf 15906480325) (lf 1103490769752735756) (lf 15906480325) (lf 15906480325)) (node (lf 7986864223) (lf 7305703361494888349704) (lf 7986864223) (lf 7986864223))) (node (node (lf 7822230220957885309074) (lf 1116976278525575192) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12282388643) (lf 116561118134336) (lf 12282388643) (lf 12282388643)) (node (lf 66526426767385) (lf 137999715434528) (lf 66526426767385) (lf 66526426767385)) (node (lf 3309863) (lf 7305649320498383061004) (lf 3309863) (lf 3309863))) (node (node (lf 18143888187405) (lf 837764095804915756) (lf 18143888187405) (lf 18143888187405)) (node (lf 32439015923739) (lf 1008918473831350348) (lf 32439015923739) (lf 32439015923739)) (node (lf 55531914428452) (lf 1130534359763107882) (lf 55531914428452) (lf 55531914428452)) (node (lf 810733703893778460) (lf 999900282278887444) (lf 810733703893778460) (lf 810733703893778460)))) (node (node (node (lf 1368199) (lf 16643981323) (lf 891820483057057824) (lf 1368199)) (node (lf 12282355879) (lf 9150539922645040398388) (lf 12282355879) (lf 12282355879)) (node (lf 1026937276964839556) (lf 1103463281693196296) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 2056439) (lf 7969660047360073564168) (lf 2056439) (lf 2056439))) (node (node (lf 11879456909) (lf 8486340027006813945880) (lf 8191246178216592326704) (lf 11879456909)) (node (lf 4228259887) (lf 981884781841825846) (lf 4228259887) (lf 4228259887)) (node (lf 13893198023) (lf 1130496974890811412) (lf 13893198023) (lf 13893198023)) (node (lf 3227907) (lf 7969876220142187741192) (lf 3227907) (lf 3227907))) (node (node (lf 13745439023113) (lf 8043618171436002656284) (lf 13745439023113) (lf 13745439023113)) (node (lf 1098977826827436180) (lf 1008911876761583680) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 52232909840411) (lf 1130494776941264932) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227973) (lf 891813890684928012) (lf 3227973) (lf 3227973))) (node (node (lf 2080595991) (lf 8043735273822407524396) (lf 2080595991) (lf 2080595991)) (node (lf 4362592311) (lf 981901274113589332) (lf 4362592311) (lf 4362592311)) (node (lf 16577847527) (lf 138001461477438) (lf 16577847527) (lf 16577847527)) (node (lf 864785690750451723) (lf 7231862349700968775702) (lf 864785690750451723) (lf 864785690750451723))))) (node (node (node (node (lf 1138821) (lf 98963160465419) (lf 7969876227838769135638) (lf 1138821)) (node (lf 2885984291) (lf 1008900881645305900) (lf 2885984291) (lf 2885984291)) (node (lf 141300197744817) (lf 126458467762266) (lf 141300197744817) (lf 141300197744817)) (node (lf 58830516477995) (lf 1103500669115629636) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1155085) (lf 136348770959472) (lf 7969876235535350530084) (lf 1155085)) (node (lf 12416589961) (lf 7084387493895012302902) (lf 12416589961) (lf 12416589961)) (node (lf 58829979623499) (lf 1130511267736879112) (lf 58829979623499) (lf 58829979623499)) (node (lf 974903) (lf 855758700152094728) (lf 974903) (lf 974903))) (node (node (lf 14161207443) (lf 8412634115505134338072) (lf 1071975470918910040) (lf 14161207443)) (node (lf 35737416622125) (lf 12482838586) (lf 35737416622125) (lf 35737416622125)) (node (lf 14698569875) (lf 1130496975025029142) (lf 14698569875) (lf 14698569875)) (node (lf 3244303) (lf 7969660049559096819724) (lf 3244303) (lf 3244303))) (node (node (lf 972878684850667668) (lf 10469851164) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 9076653869361651925142) (lf 868424) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123160269373646) (lf 1103478676869480486) (lf 123160269373646) (lf 123160269373646)) (node (lf 3252619) (lf 7231799298206673846292) (lf 3252619) (lf 3252619)))) (node (node (node (lf 872488965) (lf 954868679756480519) (lf 972878684917268506) (lf 872488965)) (node (lf 55528894341157) (lf 819754095744565300) (lf 55528894341157) (lf 55528894341157)) (node (lf 15235326147) (lf 917610) (lf 15235326147) (lf 15235326147)) (node (lf 61030076833839) (lf 1103503968992739416) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 7527046286980775231620) (lf 774702703623634968) (lf 7305793449980110340134) (lf 7527046286980775231620)) (node (lf 102816082649251) (lf 9150449851752004452406) (lf 102816082649251) (lf 102816082649251)) (node (lf 1679437) (lf 137998104789004) (lf 1679437) (lf 1679437)) (node (lf 17249018041) (lf 6494001586253917896712) (lf 17249018041) (lf 17249018041))) (node (node (lf 86321931657349) (lf 8412697165899917639704) (lf 8781650096957661364312) (lf 86321931657349)) (node (lf 1466419) (lf 9150611983537613340730) (lf 1466419) (lf 1466419)) (node (lf 1098995421161226388) (lf 1130494776270176282) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3293467) (lf 7305604284502109274124) (lf 3293467) (lf 3293467))) (node (node (lf 120407060603027) (lf 810742498443296812) (lf 120407060603027) (lf 120407060603027)) (node (lf 136902151184565) (lf 136347495776328) (lf 136902151184565) (lf 136902151184565)) (node (lf 6913040483) (lf 1130534359494672422) (lf 6913040483) (lf 6913040483)) (node (lf 954846692946640920) (lf 972858889278324756) (lf 954846692946640920) (lf 954846692946640920)))) (node (node (node (lf 13221601413) (lf 1008922871206674443) (lf 909823886718533664) (lf 13221601413)) (node (lf 8412526040113556504708) (lf 1116991671688036404) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926090784102505085681668) (lf 1035953265735155812) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 974947) (lf 7453115184498247565320) (lf 974947) (lf 974947))) (node (node (lf 1433735) (lf 819738699897421848) (lf 7305793452179133595690) (lf 1433735)) (node (lf 95119232770189) (lf 954863183674900534) (lf 95119232770189) (lf 95119232770189)) (node (lf 1062962225558880396) (lf 1103503963892465676) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7919747166) (lf 882806691161735176) (lf 7919747166) (lf 7919747166))) (node (node (lf 84022336846697872777953286) (lf 9150359765465805717532) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 6863008549520194945170) (lf 954868681233039424) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 136904298930389) (lf 134701985955872) (lf 136904298930389) (lf 136904298930389)) (node (lf 3244331) (lf 7305658327697637818380) (lf 3244331) (lf 3244331))) (node (node (lf 15944663597068) (lf 8043645201829859950636) (lf 15944663597068) (lf 15944663597068)) (node (lf 32438948806682) (lf 1035940071595622476) (lf 32438948806682) (lf 32438948806682)) (node (lf 15906676901) (lf 1130507971886301232) (lf 15906676901) (lf 15906676901)) (node (lf 918820090991050763) (lf 8191237155624174780436) (lf 918820090991050763) (lf 918820090991050763)))) (node (node (node (lf 40133852274697) (lf 119855827992666) (lf 909835981346619424) (lf 40133852274697)) (node (lf 11879637157) (lf 126455917625396) (lf 11879637157) (lf 11879637157)) (node (lf 12027628456416746422278) (lf 1130488177992351752) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 2056419) (lf 6124994647185017716744) (lf 2056419) (lf 2056419))) (node (node (lf 1450129) (lf 105563317338136) (lf 882809992917844030) (lf 1450129)) (node (lf 7449468971) (lf 8486529194683838267446) (lf 7449468971) (lf 7449468971)) (node (lf 16040714439) (lf 1103486372243030036) (lf 16040714439) (lf 16040714439)) (node (lf 3293443) (lf 8191246156226359771144) (lf 3293443) (lf 3293443))) (node (node (lf 48929945346057) (lf 8043645193033766928412) (lf 48929945346057) (lf 48929945346057)) (node (lf 34638307581975) (lf 1035933474525855808) (lf 34638307581975) (lf 34638307581975)) (node (lf 51683154018330) (lf 134702523777060) (lf 51683154018330) (lf 51683154018330)) (node (lf 3227975) (lf 1071957875780075532) (lf 3227975) (lf 3227975))) (node (node (lf 6375596055) (lf 954857686116761644) (lf 6375596055) (lf 6375596055)) (node (lf 106115691405487) (lf 8486511196778003169364) (lf 106115691405487) (lf 106115691405487)) (node (lf 15503777959) (lf 134703731900490) (lf 15503777959) (lf 15503777959)) (node (lf 11543830572) (lf 7231871356900223533078) (lf 11543830572) (lf 11543830572)))))) (node (node (node (node (node (lf 155653) (lf 94567328989228) (lf 7305703369191469744150) (lf 155653)) (node (lf 35736342732825) (lf 125355869110316) (lf 35736342732825) (lf 35736342732825)) (node (lf 105565935583406) (lf 1026937270387376212) (lf 105565935583406) (lf 105565935583406)) (node (lf 135805726941351) (lf 134706147819630) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 10268844169) (lf 1117015861950873696) (lf 7305658340891777351716) (lf 10268844169)) (node (lf 11879637129) (lf 981883682330198068) (lf 11879637129) (lf 11879637129)) (node (lf 1035941177349128326) (lf 1103473177297993736) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1728691) (lf 7305586267904576503816) (lf 1728691) (lf 1728691))) (node (node (lf 1812127763) (lf 9150449835259330035736) (lf 1071961177267748926) (lf 1812127763)) (node (lf 11879702695) (lf 1116992771199942710) (lf 11879702695) (lf 11879702695)) (node (lf 123159128408208) (lf 1130514567077117972) (lf 123159128408208) (lf 123159128408208)) (node (lf 3260681) (lf 5682263784414951669772) (lf 3260681) (lf 3260681))) (node (node (lf 84122774184073) (lf 8412634117704157593628) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015777091751) (lf 954875276826345544) (lf 105015777091751) (lf 105015777091751)) (node (lf 1126021967331868874) (lf 1130511269615927332) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3195211) (lf 8781505939988143390732) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1204359) (lf 1116992772475125814) (lf 8191327228716233981974) (lf 1204359)) (node (lf 12013838499) (lf 1035922479409578028) (lf 12013838499) (lf 12013838499)) (node (lf 140750441873584) (lf 126458870415456) (lf 140750441873584) (lf 140750441873584)) (node (lf 15906676941) (lf 1130514570432561222) (lf 15906676941) (lf 15906676941))) (node (node (lf 112709673787525) (lf 7822122132363240767512) (lf 828759099599880230) (lf 112709673787525)) (node (lf 1400875) (lf 8412553067204515938358) (lf 1400875) (lf 1400875)) (node (lf 99740291233317385855918090) (lf 1103500665089097736) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 136356019617974) (lf 999873890375434248) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 29139004497941) (lf 8486457120597125791768) (lf 7969885257028256448574) (lf 29139004497941)) (node (lf 62126769446929) (lf 8412670162993851039802) (lf 62126769446929) (lf 62126769446929)) (node (lf 48384216547396) (lf 1130507970141470742) (lf 48384216547396) (lf 48384216547396)) (node (lf 3195157) (lf 6272568601973985820684) (lf 3195157) (lf 3195157))) (node (node (lf 32437673631771) (lf 1008892085954936860) (lf 32437673631771) (lf 32437673631771)) (node (lf 12416639157) (lf 119854284357704) (lf 12416639157) (lf 12416639157)) (node (lf 1843297) (lf 1130507971215212582) (lf 1843297) (lf 1843297)) (node (lf 112159246352395) (lf 6493947549655459119124) (lf 112159246352395) (lf 112159246352395)))) (node (node (node (lf 2483134469) (lf 105560230330379) (lf 8191327230915257237530) (lf 2483134469)) (node (lf 15369281699) (lf 7822284277342989189172) (lf 15369281699) (lf 15369281699)) (node (lf 15235375299) (lf 1026940568922259546) (lf 15235375299) (lf 15235375299)) (node (lf 110620845065368920025317422) (lf 5460866824533992112136) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 385031) (lf 8412490000317058220056) (lf 828759099868315690) (lf 385031)) (node (lf 837765199679471754) (lf 1116992771199664182) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 5167939596) (lf 1103478675124649996) (lf 5167939596) (lf 5167939596)) (node (lf 2056379) (lf 8191102041038283653128) (lf 2056379) (lf 2056379))) (node (node (lf 117110136316053) (lf 9150593950447406153752) (lf 117110136316053) (lf 117110136316053)) (node (lf 3959840803) (lf 12885491776) (lf 3959840803) (lf 3959840803)) (node (lf 53332287332377) (lf 1130511268944838682) (lf 53332287332377) (lf 53332287332377)) (node (lf 3178789) (lf 765688905285763084) (lf 3178789) (lf 3178789))) (node (node (lf 981886983818403978) (lf 8264961094718503436332) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 16711688377) (lf 9150539935839179931724) (lf 16711688377) (lf 16711688377)) (node (lf 15369789603) (lf 1130511270018580522) (lf 15369789603) (lf 15369789603)) (node (lf 1008889888743620632) (lf 828759098391920660) (lf 1008889888743620632) (lf 1008889888743620632)))) (node (node (node (lf 1105927) (lf 15301640203) (lf 108863999754272) (lf 1105927)) (node (lf 10847144907794593103878) (lf 9150503893848021368884) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 117111747289221) (lf 1117018059967430756) (lf 117111747289221) (lf 117111747289221)) (node (lf 679987) (lf 666607513789169672) (lf 679987) (lf 679987))) (node (node (lf 1140957193) (lf 8486322012608304431128) (lf 1071957878195994672) (lf 1140957193)) (node (lf 1062946280693907620) (lf 125356540198966) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6375989319) (lf 1130485979774369812) (lf 6375989319) (lf 6375989319)) (node (lf 17249018049) (lf 1071957875511640072) (lf 17249018049) (lf 17249018049))) (node (node (lf 819738705199775878) (lf 810733702350274588) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 3557064724) (lf 126456722931776) (lf 3557064724) (lf 3557064724)) (node (lf 123159866671256) (lf 134703328296992) (lf 123159866671256) (lf 123159866671256)) (node (lf 3244337) (lf 7969759128750899150860) (lf 3244337) (lf 3244337))) (node (node (lf 10537353356) (lf 11543314476) (lf 10537353356) (lf 10537353356)) (node (lf 1126004372998078618) (lf 123159530176596) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 56631493189671) (lf 1130514568956166192) (lf 56631493189671) (lf 56631493189671)) (node (lf 85769020735499) (lf 101165136347158) (lf 85769020735499) (lf 85769020735499))))) (node (node (node (node (lf 286731) (lf 819754097556504628) (lf 891813891356016662) (lf 286731)) (node (lf 87045020344130017658339344) (lf 136350985551916) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 35738356162593) (lf 1035944470044786772) (lf 35738356162593) (lf 35738356162593)) (node (lf 16711999717) (lf 1130512370872401982) (lf 16711999717) (lf 16711999717))) (node (node (lf 221195) (lf 7517061127) (lf 828759099465662500) (lf 221195)) (node (lf 1368201) (lf 9150593965840568942644) (lf 1368201) (lf 1368201)) (node (lf 48933166964805) (lf 1103478674856214536) (lf 48933166964805) (lf 48933166964805)) (node (lf 2007253) (lf 828747002958528520) (lf 2007253) (lf 2007253))) (node (node (lf 5570256915) (lf 1026904284635660312) (lf 1071964475802632260) (lf 5570256915)) (node (lf 12819226795) (lf 105565599039546) (lf 12819226795) (lf 12819226795)) (node (lf 15034056848) (lf 1130488178931875862) (lf 15034056848) (lf 15034056848)) (node (lf 3195149) (lf 6272559594774731063308) (lf 3195149) (lf 3195149))) (node (node (lf 119307280507017) (lf 8486457122796149047324) (lf 119307280507017) (lf 119307280507017)) (node (lf 105015642841255) (lf 981901273039798344) (lf 105015642841255) (lf 105015642841255)) (node (lf 1826911) (lf 1130514568150859812) (lf 1826911) (lf 1826911)) (node (lf 3178841) (lf 7453376395475658784780) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1335435) (lf 981886982408585274) (lf 101165404782618) (lf 1335435)) (node (lf 15235080355) (lf 1116987273641803820) (lf 15235080355) (lf 15235080355)) (node (lf 5570601027) (lf 126459138850916) (lf 5570601027) (lf 5570601027)) (node (lf 1957999) (lf 1130525565549002822) (lf 1957999) (lf 1957999))) (node (node (lf 112710479093893) (lf 8486204919017992585240) (lf 891813892429758502) (lf 112710479093893)) (node (lf 32438747488291) (lf 864791188845625398) (lf 32438747488291) (lf 32438747488291)) (node (lf 120410282221763) (lf 1103512759717183496) (lf 120410282221763) (lf 120410282221763)) (node (lf 8121139288) (lf 828752500516749320) (lf 8121139288) (lf 8121139288))) (node (node (lf 83417800140907063963435012) (lf 119856968712216) (lf 8781623061066245931070) (lf 83417800140907063963435012)) (node (lf 11879702701) (lf 125356808634426) (lf 11879702701) (lf 11879702701)) (node (lf 119311307530437) (lf 1130512368188047382) (lf 119311307530437) (lf 119311307530437)) (node (lf 3227927) (lf 7305586270103599759372) (lf 3227927) (lf 3227927))) (node (node (lf 50031738740763) (lf 1035913683316555804) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115288719513) (lf 1117015860944044104) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510329888) (lf 1130512369261789222) (lf 6510329888) (lf 6510329888)) (node (lf 702645106632753163) (lf 7305604288900155785236) (lf 702645106632753163) (lf 702645106632753163)))) (node (node (node (lf 4630814725) (lf 116553870278663) (lf 101166210138144) (lf 4630814725)) (node (lf 11611185285) (lf 864790091615698996) (lf 11611185285) (lf 11611185285)) (node (lf 55530505150531) (lf 119854284488794) (lf 55530505150531) (lf 55530505150531)) (node (lf 16040706222) (lf 6051162634893771505672) (lf 16040706222) (lf 16040706222))) (node (node (lf 81605370723245044590002182) (lf 98966247473176) (lf 891813892698193962) (lf 81605370723245044590002182)) (node (lf 24741897609229) (lf 918834387058524214) (lf 24741897609229) (lf 24741897609229)) (node (lf 130305886871749) (lf 1130507969470382092) (lf 130305886871749) (lf 130305886871749)) (node (lf 2105581) (lf 8191120055436793167880) (lf 2105581) (lf 2105581))) (node (node (lf 117110136283269) (lf 9150611964845915668504) (lf 117110136283269) (lf 117110136283269)) (node (lf 12148170915) (lf 918839884214009920) (lf 12148170915) (lf 12148170915)) (node (lf 66526963769417) (lf 1130525562596212762) (lf 66526963769417) (lf 66526963769417)) (node (lf 3211559) (lf 891789696731185164) (lf 3211559) (lf 3211559))) (node (node (lf 18143888236565) (lf 7084387488397454164012) (lf 18143888236565) (lf 18143888236565)) (node (lf 1531963) (lf 136353133035596) (lf 1531963) (lf 1531963)) (node (lf 1876069) (lf 1130522265135022122) (lf 1876069) (lf 1876069)) (node (lf 1116976279800709144) (lf 891813891221798932) (lf 1116976279800709144) (lf 1116976279800709144)))) (node (node (node (lf 581639) (lf 1138794) (lf 130854232637472) (lf 581639)) (node (lf 11745419427) (lf 8486457135990288580660) (lf 11745419427) (lf 11745419427)) (node (lf 954875284410613892) (lf 136347495825514) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 2007267) (lf 828743704423596040) (lf 2007267) (lf 2007267))) (node (node (lf 3288473609) (lf 7084387477402337886232) (lf 7969876242132420296752) (lf 3288473609)) (node (lf 1433647) (lf 136351656640566) (lf 1433647) (lf 1433647)) (node (lf 1695943) (lf 1130493676355878932) (lf 1695943) (lf 1695943)) (node (lf 3187075) (lf 8191210127429340741640) (lf 3187075) (lf 3187075))) (node (node (lf 100065692762246) (lf 7822239228152575868956) (lf 100065692762246) (lf 100065692762246)) (node (lf 1098979476296319140) (lf 981890278997311552) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1117015867454554264) (lf 138003608223776) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3309887) (lf 7969786150348663422988) (lf 3309887) (lf 3309887))) (node (node (lf 2214846487) (lf 1116987273641525292) (lf 2214846487) (lf 2214846487)) (node (lf 1564735) (lf 14227996756) (lf 1564735) (lf 1564735)) (node (lf 531485236082262054) (lf 1130525564072607792) (lf 531485236082262054) (lf 531485236082262054)) (node (lf 810742494416699403) (lf 972859988789952534) (lf 810742494416699403) (lf 810742494416699403))))) (node (node (node (node (lf 548899) (lf 954862086109429812) (lf 1071957876451164182) (lf 548899)) (node (lf 87046201075363972785569808) (lf 981879284283686956) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 4362469408) (lf 1117009263874408532) (lf 4362469408) (lf 4362469408)) (node (lf 16644882660) (lf 1130534361105285182) (lf 16644882660) (lf 16644882660))) (node (node (lf 1269899) (lf 136348770959466) (lf 7231979450987862016036) (lf 1269899)) (node (lf 12416491657) (lf 98963563561012) (lf 12416491657) (lf 12416491657)) (node (lf 48383411142724) (lf 1103486371437723656) (lf 48383411142724) (lf 48383411142724)) (node (lf 8121147495) (lf 747672307484590088) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161191059) (lf 1116976278525247512) (lf 1071965575314260038) (lf 14161191059)) (node (lf 16040583343) (lf 864793390150582330) (lf 16040583343) (lf 16040583343)) (node (lf 14295916739) (lf 1130493676490096662) (lf 14295916739) (lf 14295916739)) (node (lf 3326221) (lf 7231790286609372577804) (lf 3326221) (lf 3326221))) (node (node (lf 119309428007061) (lf 123155772080156) (lf 119309428007061) (lf 119309428007061)) (node (lf 135801968320663) (lf 15033172040) (lf 135801968320663) (lf 135801968320663)) (node (lf 6376087631) (lf 1103512761596231716) (lf 6376087631) (lf 6376087631)) (node (lf 3318163) (lf 8191327223218675843084) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597603) (lf 102261695397895) (lf 972862187813208090) (lf 1597603)) (node (lf 1351717) (lf 100067638165556) (lf 1351717) (lf 1351717)) (node (lf 13356277955) (lf 15435907174) (lf 13356277955) (lf 13356277955)) (node (lf 62129856897071) (lf 1130525565817438282) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 7526974222789667537028) (lf 6641602569237720039448) (lf 1071957877524906022) (lf 7526974222789667537028)) (node (lf 90068884532267569981440010) (lf 8412580088802280210486) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 981897982156300426) (lf 1130485979237498892) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 16712130777) (lf 7969732104954111623176) (lf 16712130777) (lf 16712130777))) (node (node (lf 99516339626131) (lf 10201415704) (lf 8781541999571487998020) (lf 99516339626131)) (node (lf 106114751766673) (lf 981886980462428218) (lf 106114751766673) (lf 106114751766673)) (node (lf 1098997070630109380) (lf 1130534358420930582) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3195163) (lf 828747003226963980) (lf 3195163) (lf 3195163))) (node (node (lf 85232590957989897477251082) (lf 1116978477548830748) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 136901614297241) (lf 126450951569480) (lf 136901614297241) (lf 136901614297241)) (node (lf 17248821465) (lf 1103503965637296166) (lf 17248821465) (lf 17248821465)) (node (lf 810731504870522904) (lf 855765297221861396) (lf 810731504870522904) (lf 810731504870522904)))) (node (node (node (lf 13221568645) (lf 112157702848523) (lf 891806189405683744) (lf 13221568645)) (node (lf 125906229502117) (lf 981883680853655604) (lf 125906229502117) (lf 125906229502117)) (node (lf 55531042054213) (lf 1035951067114553440) (lf 55531042054213) (lf 55531042054213)) (node (lf 7584202800) (lf 828739306377019400) (lf 7584202800) (lf 7584202800))) (node (node (lf 1695889) (lf 9150395792063801491480) (lf 7231979454286396899370) (lf 1695889)) (node (lf 24741830492172) (lf 8265096208204882935862) (lf 24741830492172) (lf 24741830492172)) (node (lf 13758931085) (lf 1130512367516958732) (lf 13758931085) (lf 13758931085)) (node (lf 7986864191) (lf 7969786148149640167432) (lf 7986864191) (lf 7986864191))) (node (node (lf 7822230218758660702340) (lf 6641602571436743295004) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12282388627) (lf 8043735284817523802176) (lf 12282388627) (lf 12282388627)) (node (lf 12691792317210304249880) (lf 134701314785312) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3326247) (lf 7969732107153134878732) (lf 3326247) (lf 3326247))) (node (node (lf 144131132739452940) (lf 837764096207568940) (lf 144131132739452940) (lf 144131132739452940)) (node (lf 34088820293674) (lf 9150593979034708475980) (lf 34088820293674) (lf 34088820293674)) (node (lf 6778552356) (lf 134702523875376) (lf 6778552356) (lf 6778552356)) (node (lf 810733698323546123) (lf 1071957876316946452) (lf 810733698323546123) (lf 810733698323546123)))) (node (node (node (lf 1630343) (lf 16644137080) (lf 909834881834975264) (lf 1630343)) (node (lf 15503646887) (lf 119858847760436) (lf 15503646887) (lf 15503646887)) (node (lf 1630279) (lf 1130484879457419272) (lf 1630279) (lf 1630279)) (node (lf 2023651) (lf 8191020976244990836744) (lf 2023651) (lf 2023651))) (node (node (lf 1187981) (lf 837753100688637976) (lf 8191327243009885143088) (lf 1187981)) (node (lf 7449485359) (lf 9150566945342316298294) (lf 7449485359) (lf 7449485359)) (node (lf 14966972619) (lf 1103478675661520916) (lf 14966972619) (lf 14966972619)) (node (lf 3252619) (lf 8191237149027105013768) (lf 3252619) (lf 3252619))) (node (node (lf 48929945346069) (lf 9150422815860589019164) (lf 48929945346069) (lf 48929945346069)) (node (lf 1098979476296204436) (lf 1026926275271098432) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 50033349713947) (lf 1130496975964553252) (lf 50033349713947) (lf 50033349713947)) (node (lf 3342661) (lf 909828289194442764) (lf 3342661) (lf 3342661))) (node (node (lf 4228112411) (lf 8265096202707324796972) (lf 4228112411) (lf 4228112411)) (node (lf 4228341815) (lf 981901274516242516) (lf 4228341815) (lf 4228341815)) (node (lf 16040911047) (lf 134703329247300) (lf 16040911047) (lf 16040911047)) (node (lf 94567060275244) (lf 7305649325995941199894) (lf 94567060275244) (lf 94567060275244))))) (node (node (node (node (lf 1204357) (lf 98963563118603) (lf 8191237156723686408214) (lf 1204357)) (node (lf 2886000675) (lf 1008900882047959084) (lf 2886000675) (lf 2886000675)) (node (lf 106115624272048) (lf 14630600794) (lf 106115624272048) (lf 106115624272048)) (node (lf 60480320979018) (lf 1103503967650562116) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 42334217805837) (lf 6346382606463792283672) (lf 8191237164420267802660) (lf 42334217805837)) (node (lf 1515697) (lf 837769591081353270) (lf 1515697) (lf 1515697)) (node (lf 58829979639883) (lf 1103490769484300296) (lf 58829979639883) (lf 58829979639883)) (node (lf 7986798647) (lf 882780298318970888) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013756563) (lf 9150503878454858579992) (lf 1071978769453793374) (lf 12013756563)) (node (lf 62126769446959) (lf 102262098165818) (lf 62126769446959) (lf 62126769446959)) (node (lf 981901281160872082) (lf 1103478675795738646) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3260687) (lf 8191020978444014092300) (lf 3260687) (lf 3260687))) (node (node (lf 7969822186296669536392) (lf 136349911810076) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 9076626847213796245654) (lf 917576) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15034212570) (lf 1130500274633703462) (lf 15034212570) (lf 15034212570)) (node (lf 3187075) (lf 7305586274501646270484) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1409359877) (lf 12886007872) (lf 999900282681540634) (lf 1409359877)) (node (lf 55528894275589) (lf 9150404814656219037748) (lf 55528894275589) (lf 55528894275589)) (node (lf 13624729795) (lf 16643981418) (lf 13624729795) (lf 13624729795)) (node (lf 7449960527) (lf 1103512765085892696) (lf 7449960527) (lf 7449960527))) (node (node (lf 253969) (lf 7822194189957278826520) (lf 7969876236634862157862) (lf 253969)) (node (lf 6862972516324592599178) (lf 12214403126) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 42336231399437) (lf 1103472078054785036) (lf 42336231399437) (lf 42336231399437)) (node (lf 141303956054201) (lf 828753600028393480) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 99516339658901) (lf 8486484142194890063896) (lf 99516339658901) (lf 99516339658901)) (node (lf 3691421747) (lf 1035930175990972474) (lf 3691421747) (lf 3691421747)) (node (lf 1098997070629994644) (lf 1130496975293464602) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3178785) (lf 7453178237092054122508) (lf 3178785) (lf 3178785))) (node (node (lf 120409073885339) (lf 9150395803058917769260) (lf 120409073885339) (lf 120409073885339)) (node (lf 12416622745) (lf 136347495825480) (lf 12416622745) (lf 12416622745)) (node (lf 7181475939) (lf 1130500274902138922) (lf 7181475939) (lf 7181475939)) (node (lf 954846689523597323) (lf 828752501322055700) (lf 954846689523597323) (lf 954846689523597323)))) (node (node (node (lf 11074183301) (lf 116555749425159) (lf 972874282441244704) (lf 11074183301)) (node (lf 1368103) (lf 112162266251316) (lf 1368103) (lf 1368103)) (node (lf 117111747289283) (lf 1035953266137808996) (lf 117111747289283) (lf 117111747289283)) (node (lf 974931) (lf 7969624018563054534664) (lf 974931) (lf 974931))) (node (node (lf 1695879) (lf 7822239225953552613400) (lf 7969876238833885413418) (lf 1695879)) (node (lf 97318390243469) (lf 954863184077553718) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695823) (lf 1130525561656688652) (lf 1695823) (lf 1695823)) (node (lf 7919747134) (lf 891813890416492552) (lf 7919747134) (lf 7919747134))) (node (node (lf 10256524826167014998022) (lf 6715425576528734748700) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1482805) (lf 9150539929242110165056) (lf 1482805) (lf 1482805)) (node (lf 123709622493337) (lf 138000520839200) (lf 123709622493337) (lf 123709622493337)) (node (lf 3309867) (lf 7453232280287582666764) (lf 3309867) (lf 3309867))) (node (node (lf 17594132365324) (lf 8412580083304722071596) (lf 17594132365324) (lf 17594132365324)) (node (lf 105015911276699) (lf 9150621000632472748108) (lf 105015911276699) (lf 105015911276699)) (node (lf 15369543845) (lf 1103489672657010736) (lf 15369543845) (lf 15369543845)) (node (lf 954848891969896476) (lf 7969885233938512265236) (lf 954848891969896476) (lf 954848891969896476)))) (node (node (node (lf 9739988966106397196292) (lf 119856096428122) (lf 972886377069330464) (lf 9739988966106397196292)) (node (lf 12416508069) (lf 12080463924) (lf 12416508069) (lf 12416508069)) (node (lf 98531217785703672605851654) (lf 134699301470216) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2056403) (lf 6493929528659879837704) (lf 2056403) (lf 2056403))) (node (node (lf 1204243) (lf 8043645190834743672856) (lf 891817192172601406) (lf 1204243)) (node (lf 4228243495) (lf 1026920777712959542) (lf 4228243495) (lf 4228243495)) (node (lf 16040845519) (lf 1130507970007253012) (lf 16040845519) (lf 16040845519)) (node (lf 3318163) (lf 7969903241739952013320) (lf 3318163) (lf 3318163))) (node (node (lf 18143619751945) (lf 8265006121918684200988) (lf 18143619751945) (lf 18143619751945)) (node (lf 65424633159703) (lf 9150620994035402981440) (lf 65424633159703) (lf 65424633159703)) (node (lf 50033282596890) (lf 138001058660388) (lf 50033282596890) (lf 50033282596890)) (node (lf 3260743) (lf 7231979437793722482700) (lf 3260743) (lf 3260743))) (node (node (lf 6375858207) (lf 954857686519414828) (lf 6375858207) (lf 6375858207)) (node (lf 106115691372719) (lf 1008922871877861460) (lf 106115691372719) (lf 106115691372719)) (node (lf 131407143526599) (lf 138002266783818) (lf 131407143526599) (lf 131407143526599)) (node (lf 11543863340) (lf 7305658333195195957270) (lf 11543863340) (lf 11543863340)))))) (node (node (node (node (node (lf 286725) (lf 94565516541963) (lf 7969786155846221561878) (lf 286725)) (node (lf 53328528777241) (lf 126455380754476) (lf 53328528777241) (lf 53328528777241)) (node (lf 105565935550638) (lf 1026937270790029396) (lf 105565935550638) (lf 105565935550638)) (node (lf 131407143297191) (lf 138004682702958) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 684626317392527492) (lf 125351439925259) (lf 828755800930730020) (lf 684626317392527492)) (node (lf 1450151) (lf 9150566944242804670516) (lf 1450151) (lf 1450151)) (node (lf 126457193447558) (lf 1130494775062216712) (lf 126457193447558) (lf 126457193447558)) (node (lf 9224480056518695862450) (lf 7969669054559328321544) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3422740499) (lf 918817891968155672) (lf 891820490707484740) (lf 3422740499)) (node (lf 12819243183) (lf 1116992771199991862) (lf 12819243183) (lf 12819243183)) (node (lf 13826097296) (lf 1103503964429336596) (lf 13826097296) (lf 13826097296)) (node (lf 3293449) (lf 666609712812425228) (lf 3293449) (lf 3293449))) (node (node (lf 101715094462613) (lf 918820093004709916) (lf 101715094462613) (lf 101715094462613)) (node (lf 105015777091735) (lf 1008918473160097864) (lf 105015777091735) (lf 105015777091735)) (node (lf 1126021967331868826) (lf 1103490771363348516) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3244363) (lf 7305793435686459179020) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1335431) (lf 864793387331960839) (lf 738675003700281370) (lf 1335431)) (node (lf 15235063971) (lf 1035922479812231212) (lf 15235063971) (lf 15235063971)) (node (lf 1597507) (lf 15033253984) (lf 1597507) (lf 1597507)) (node (lf 15906676909) (lf 1103500669249847366) (lf 15906676909) (lf 15906676909))) (node (node (lf 112710479126669) (lf 85772107743256) (lf 7305703377987562766374) (lf 112710479126669)) (node (lf 25841543503907) (lf 8486340043499488362550) (lf 25841543503907) (lf 25841543503907)) (node (lf 99740291233317385788735498) (lf 1130522262853320712) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2039929) (lf 6125057697579801018376) (lf 2039929) (lf 2039929))) (node (node (lf 46731190542357) (lf 954846691000483864) (lf 8191246185913173721150) (lf 46731190542357)) (node (lf 11215908654132681342992) (lf 954865383100809274) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 48384216547348) (lf 1103489670912180246) (lf 48384216547348) (lf 48384216547348)) (node (lf 3227925) (lf 6493929530858903093260) (lf 3227925) (lf 3227925))) (node (node (lf 32437539397651) (lf 9150593952646429409308) (lf 32437539397651) (lf 32437539397651)) (node (lf 101717107974297) (lf 1117012562409111624) (lf 101717107974297) (lf 101717107974297)) (node (lf 53332690018337) (lf 1103489671985922086) (lf 53332690018337) (lf 53332690018337)) (node (lf 1105931) (lf 828747003763834900) (lf 1105931) (lf 1105931)))) (node (node (node (lf 4630618117) (lf 105560632983563) (lf 101166075904032) (lf 4630618117)) (node (lf 125905692565667) (lf 105565196386356) (lf 125905692565667) (lf 125905692565667)) (node (lf 8338874188302428700867) (lf 9150612001129799385178) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16040902862) (lf 5534653800828964536328) (lf 16040902862) (lf 16040902862))) (node (node (lf 385055) (lf 774702706307989528) (lf 7305703380186586021930) (lf 385055)) (node (lf 1417261) (lf 7822338321638029361206) (lf 1417261) (lf 1417261)) (node (lf 13758980293) (lf 1130500272888872972) (lf 13758980293) (lf 13758980293)) (node (lf 2105595) (lf 6494019600652427411464) (lf 2105595) (lf 2105595))) (node (node (lf 99516339626117) (lf 8486529178191163850776) (lf 99516339626117) (lf 99516339626117)) (node (lf 3959840787) (lf 1116998268757803072) (lf 3959840787) (lf 3959840787)) (node (lf 66526426865737) (lf 1103490770692259866) (lf 66526426865737) (lf 66526426865737)) (node (lf 3195173) (lf 101164465258508) (lf 3195173) (lf 3195173))) (node (node (lf 8043618171440365453450) (lf 819749697295401004) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 136902151184537) (lf 125358016593996) (lf 136902151184537) (lf 136902151184537)) (node (lf 15504007363) (lf 1130512369530224682) (lf 15504007363) (lf 15504007363)) (node (lf 1026904286984699928) (lf 7969786154746709934100) (lf 1026904286984699928) (lf 1026904286984699928)))) (node (node (node (lf 73735) (lf 15301959780) (lf 111063023042592) (lf 73735)) (node (lf 10847144912192639614982) (lf 116560312827956) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 125907840311429) (lf 126451354255462) (lf 125907840311429) (lf 125907840311429)) (node (lf 64877763379250) (lf 6051198663690790535176) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 2214731789) (lf 819738702179123224) (lf 7231979457584931782704) (lf 2214731789)) (node (lf 1062946280693907596) (lf 126456051843126) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 7449731143) (lf 1130488178797658132) (lf 7449731143) (lf 7449731143)) (node (lf 17248821441) (lf 7231979435594699227144) (lf 17248821441) (lf 17248821441))) (node (node (lf 83573018345606) (lf 9150395794262824747036) (lf 83573018345606) (lf 83573018345606)) (node (lf 101716973740181) (lf 12885770304) (lf 101716973740181) (lf 101716973740181)) (node (lf 1117015867454554264) (lf 138001997414432) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3260721) (lf 8191120057635816423436) (lf 3260721) (lf 3260721))) (node (node (lf 86321998758028) (lf 981879282807144492) (lf 86321998758028) (lf 86321998758028)) (node (lf 1126004372998013082) (lf 125358553464916) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 65428391780391) (lf 1103500667773452336) (lf 65428391780391) (lf 65428391780391)) (node (lf 85769423388683) (lf 855766396733489174) (lf 85769423388683) (lf 85769423388683))))) (node (node (node (node (lf 548875) (lf 837768496066019380) (lf 909828289865531414) (lf 548875)) (node (lf 87046200935750735069642768) (lf 8265123224305089069100) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 4362584112) (lf 9150621005030519259220) (lf 4362584112) (lf 4362584112)) (node (lf 1892581) (lf 1130514569895690302) (lf 1892581) (lf 1892581))) (node (node (lf 352267) (lf 7517061131) (lf 7969786163542802956324) (lf 352267)) (node (lf 12416589989) (lf 1026919678603984948) (lf 12416589989) (lf 12416589989)) (node (lf 40136939708425) (lf 1130500272620437512) (lf 40136939708425) (lf 40136939708425)) (node (lf 2007221) (lf 7305604282303086018568) (lf 2007221) (lf 2007221))) (node (node (lf 10134659219) (lf 1035911484024619032) (lf 909835988728627270) (lf 10134659219)) (node (lf 16040452267) (lf 8043645209526441345082) (lf 16040452267) (lf 16040452267)) (node (lf 1728595) (lf 134700240994326) (lf 1728595) (lf 1728595)) (node (lf 3244301) (lf 6493920523659648335884) (lf 3244301) (lf 3244301))) (node (node (lf 119309428007063) (lf 954848890023739420) (lf 119309428007063) (lf 119309428007063)) (node (lf 105015642841239) (lf 116555346772040) (lf 105015642841239) (lf 105015642841239)) (node (lf 6510338139) (lf 1103500666968145956) (lf 6510338139) (lf 6510338139)) (node (lf 3227993) (lf 7969885229540465754124) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1597579) (lf 981886982677020730) (lf 855768595756744730) (lf 1597579)) (node (lf 12013887651) (lf 1116987273641852972) (lf 12013887651) (lf 12013887651)) (node (lf 5033746499) (lf 15301689444) (lf 5033746499) (lf 5033746499)) (node (lf 62129856929895) (lf 1130534361642156102) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 112711552835717) (lf 702645111867277336) (lf 909828290939273254) (lf 112711552835717)) (node (lf 90067113590792198824411146) (lf 7822284278442500816950) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 120410416439491) (lf 1130534357481406472) (lf 120410416439491) (lf 120410416439491)) (node (lf 991320) (lf 7231862342004387381256) (lf 991320) (lf 991320))) (node (node (lf 83418980732527781374738436) (lf 123155503644696) (lf 8781650082664010203198) (lf 83418980732527781374738436)) (node (lf 12953460911) (lf 12483117114) (lf 12953460911) (lf 12953460911)) (node (lf 119311307530389) (lf 1130514567211335702) (lf 119311307530389) (lf 119311307530389)) (node (lf 3277079) (lf 7969669056758351577100) (lf 3277079) (lf 3277079))) (node (node (lf 50031738707987) (lf 1035913683719208988) (lf 50031738707987) (lf 50031738707987)) (node (lf 136902151184567) (lf 1035953265466703944) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510280736) (lf 1130514568285077542) (lf 6510280736) (lf 6510280736)) (node (lf 702645114081869848) (lf 7969687075554907602964) (lf 702645114081869848) (lf 702645114081869848)))) (node (node (node (lf 9463472261) (lf 1105992) (lf 882796790993436704) (lf 9463472261)) (node (lf 15369347237) (lf 864790092018352180) (lf 15369347237) (lf 15369347237)) (node (lf 55531042021443) (lf 1117012562409242714) (lf 55531042021443) (lf 55531042021443)) (node (lf 131407076245678) (lf 6124949611188743929864) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1187979) (lf 8412526029114077249560) (lf 972878685991010346) (lf 1187979)) (node (lf 26941055082509) (lf 9150503894947532996662) (lf 26941055082509) (lf 26941055082509)) (node (lf 112713566560397) (lf 1103489670241091596) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007277) (lf 828759097586614280) (lf 2007277) (lf 2007277))) (node (node (lf 6641530511650192507012) (lf 83570400772120) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12148170899) (lf 918839884616663104) (lf 12148170899) (lf 12148170899)) (node (lf 53332287234073) (lf 1130534358689366042) (lf 53332287234073) (lf 53332287234073)) (node (lf 3227943) (lf 972854491231813644) (lf 3227943) (lf 3227943))) (node (node (lf 18143888236557) (lf 7822257251347178405932) (lf 18143888236557) (lf 18143888236557)) (node (lf 34638576115739) (lf 981896876067078220) (lf 34638576115739) (lf 34638576115739)) (node (lf 6778798148) (lf 1103503965905731626) (lf 6778798148) (lf 6778798148)) (node (lf 774704900767711243) (lf 909828289731313684) (lf 774704900767711243) (lf 774704900767711243)))) (node (node (node (lf 1122439) (lf 1106032) (lf 891817184522125344) (lf 1122439)) (node (lf 12282290339) (lf 954862084163272756) (lf 12282290339) (lf 12282290339)) (node (lf 1026932878448541828) (lf 1103458883646619656) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 2007251) (lf 7231790284410349322248) (lf 2007251) (lf 2007251))) (node (node (lf 3288604689) (lf 837753098406936600) (lf 7453376415266868084784) (lf 3288604689)) (node (lf 3288719403) (lf 8486484158687564480566) (lf 3288719403) (lf 3288719403)) (node (lf 1827023) (lf 1103473178103300116) (lf 1827023) (lf 1827023)) (node (lf 3195139) (lf 7305793433487435923464) (lf 3195139) (lf 3195139))) (node (node (lf 1253401) (lf 100066027552796) (lf 1253401) (lf 1253401)) (node (lf 1098979476296319124) (lf 981890279399964736) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1794139) (lf 138004682096672) (lf 1794139) (lf 1794139)) (node (lf 3350935) (lf 855785093665898508) (lf 3350935) (lf 3350935))) (node (node (lf 4228128799) (lf 112161729380396) (lf 4228128799) (lf 4228128799)) (node (lf 35738356244535) (lf 136353669906516) (lf 35738356244535) (lf 35738356244535)) (node (lf 16040911075) (lf 1103512762401538096) (lf 16040911075) (lf 16040911075)) (node (lf 819749699241558060) (lf 6272631657866327261206) (lf 819749699241558060) (lf 819749699241558060))))) (node (node (node (node (lf 77978150488493595035746308) (lf 954862082686615563) (lf 7969849206241004863510) (lf 77978150488493595035746308)) (node (lf 1335331) (lf 9150566939844758159404) (lf 1335331) (lf 1335331)) (node (lf 106115691389105) (lf 123159932829786) (lf 106115691389105) (lf 106115691389105)) (node (lf 61030076801099) (lf 1103490773510832196) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1400971) (lf 136348502524016) (lf 7969849213937586257956) (lf 1400971)) (node (lf 1515685) (lf 1116991671688314932) (lf 1515685) (lf 1515685)) (node (lf 1663051) (lf 1130507969201946632) (lf 1663051) (lf 1663051)) (node (lf 8121147447) (lf 792708304429383688) (lf 8121147447) (lf 8121147447))) (node (node (lf 10403111059) (lf 7822338305145354944536) (lf 999910180299456586) (lf 10403111059)) (node (lf 8781505959783715651750) (lf 864793390553235514) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14295916691) (lf 1103473178237517846) (lf 14295916691) (lf 14295916691)) (node (lf 3162383) (lf 7305577262904345001996) (lf 3162383) (lf 3162383))) (node (node (lf 828746454143238280) (lf 125354795368476) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 7010591510958326464662) (lf 15301640264) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12913153249393756454942) (lf 1130534359360454692) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3244399) (lf 675621310113693716) (lf 3244399) (lf 3244399)))) (node (node (node (lf 7158066364012550996100) (lf 102261695397899) (lf 828753601236353050) (lf 7158066364012550996100)) (node (lf 29140078338083) (lf 8264961099116549947444) (lf 29140078338083) (lf 29140078338083)) (node (lf 13624713411) (lf 15435956326) (lf 13624713411) (lf 13624713411)) (node (lf 7584211023) (lf 1103512764146368586) (lf 7584211023) (lf 7584211023))) (node (node (lf 7527046280383705464964) (lf 6715389545532692463640) (lf 7231979452087373643814) (lf 7527046280383705464964)) (node (lf 102816082665643) (lf 8486367065097252634678) (lf 102816082665643) (lf 102816082665643)) (node (lf 981896882577490058) (lf 1130488178260787212) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 16712130745) (lf 8781388844198808289288) (lf 16712130745) (lf 16712130745))) (node (node (lf 117108525670547) (lf 10201464856) (lf 7969903274725300846660) (lf 117108525670547)) (node (lf 12953460881) (lf 8412724206189379584058) (lf 12953460881) (lf 12953460881)) (node (lf 1098997070630109332) (lf 137999044313114) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3244315) (lf 7010456379322219577356) (lf 3244315) (lf 3244315))) (node (node (lf 85232590957989897410068490) (lf 6715425585324827770924) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953526453) (lf 126451354222664) (lf 12953526453) (lf 12953526453)) (node (lf 140752589668568) (lf 1130525563401519142) (lf 140752589668568) (lf 140752589668568)) (node (lf 819738704393715736) (lf 882786895388737556) (lf 819738704393715736) (lf 819738704393715736)))) (node (node (node (lf 10000375941) (lf 14228185172) (lf 882802288551657504) (lf 10000375941)) (node (lf 125905692565637) (lf 1008905279020531764) (lf 125905692565637) (lf 125905692565637)) (node (lf 55531042086981) (lf 1117015860944126048) (lf 55531042086981) (lf 55531042086981)) (node (lf 7584202800) (lf 7231754255613330292744) (lf 7584202800) (lf 7584202800))) (node (node (lf 1433739) (lf 6863008534118911098904) (lf 7969849217236121141290) (lf 1433739)) (node (lf 97318390292645) (lf 8412670160794827784246) (lf 97318390292645) (lf 97318390292645)) (node (lf 15906480269) (lf 1130514566540247052) (lf 15906480269) (lf 15906480269)) (node (lf 7986733119) (lf 8191147077034557440008) (lf 7986733119) (lf 7986733119))) (node (node (lf 7822230220957683957892) (lf 7822194192156302082076) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12550824099) (lf 8265096213702441074752) (lf 12550824099) (lf 12550824099)) (node (lf 12691900403601361141784) (lf 137999849668640) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3162411) (lf 6272640659568023879692) (lf 3162411) (lf 3162411))) (node (node (lf 17594132414484) (lf 7822284272944942678060) (lf 17594132414484) (lf 17594132414484)) (node (lf 34088820293658) (lf 1026932872743518284) (lf 34088820293658) (lf 34088820293658)) (node (lf 15369789637) (lf 138001058758704) (lf 15369789637) (lf 15369789637)) (node (lf 837755301926486044) (lf 7969849205141493235732) (lf 837755301926486044) (lf 837755301926486044)))) (node (node (node (lf 1122313) (lf 1035947770391609434) (lf 972885277557686304) (lf 1122313)) (node (lf 127005875298467) (lf 123157382692916) (lf 127005875298467) (lf 127005875298467)) (node (lf 56629748359235) (lf 1103464381204840456) (lf 56629748359235) (lf 56629748359235)) (node (lf 2023635) (lf 675614713043927048) (lf 2023635) (lf 2023635))) (node (node (lf 11879456905) (lf 9150422813661565763608) (lf 8781623053369664536624) (lf 11879456905)) (node (lf 3154468903) (lf 8412724203990356328502) (lf 3154468903) (lf 3154468903)) (node (lf 16040714443) (lf 1130500273425743892) (lf 16040714443) (lf 16040714443)) (node (lf 3260675) (lf 7453376393276635529224) (lf 3260675) (lf 3260675))) (node (node (lf 18143619768329) (lf 864776895194464284) (lf 18143619768329) (lf 18143619768329)) (node (lf 1499191) (lf 1026926275673751616) (lf 1499191) (lf 1499191)) (node (lf 51683154083914) (lf 1103478676735262756) (lf 51683154083914) (lf 51683154083914)) (node (lf 3162439) (lf 972878683977744396) (lf 3162439) (lf 3162439))) (node (node (lf 6375596059) (lf 8412670155297269645356) (lf 6375596059) (lf 6375596059)) (node (lf 96111964126363120197550110) (lf 9150566961834990714964) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 16040911015) (lf 134703463465030) (lf 16040911015) (lf 16040911015)) (node (lf 954857684640038919) (lf 7969732112650693017622) (lf 954857684640038919) (lf 954857684640038919))))) (node (node (node (node (lf 1335429) (lf 837769595577647158) (lf 7453376400973216923670) (lf 1335429)) (node (lf 3422904355) (lf 9150593961442522431532) (lf 3422904355) (lf 3422904355)) (node (lf 1153027620231119024) (lf 14630649946) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 60480320978986) (lf 1130525565414785092) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 80999653353768227677749252) (lf 6715317487938654404632) (lf 7969885242734605287460) (lf 80999653353768227677749252)) (node (lf 1450121) (lf 7822257256844736544822) (lf 1450121) (lf 1450121)) (node (lf 58829979607107) (lf 1130512367248523272) (lf 58829979607107) (lf 58829979607107)) (node (lf 16712130791) (lf 891787497707929608) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161240211) (lf 116558433779736) (lf 7305793463174249873470) (lf 14161240211)) (node (lf 35737416605713) (lf 7822338323837052616762) (lf 35737416605713) (lf 35737416605713)) (node (lf 1744981) (lf 1130500273559961622) (lf 1744981) (lf 1744981)) (node (lf 3293455) (lf 8781316788803793485836) (lf 3293455) (lf 3293455))) (node (node (lf 972878684850667656) (lf 8486484144393913319452) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 9076653869361651826838) (lf 16643981384) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123160269373646) (lf 134702523793446) (lf 123160269373646) (lf 123160269373646)) (node (lf 3219847) (lf 7969669061156398088212) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483101701) (lf 12885426187) (lf 8191210137324945391642) (lf 2483101701)) (node (lf 10773132750418740527108) (lf 8412553066105004310580) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 14161600707) (lf 16643981424) (lf 14161600707) (lf 14161600707)) (node (lf 7449960495) (lf 1130534362850115672) (lf 7449960495) (lf 7449960495))) (node (node (lf 385041) (lf 94568200896536) (lf 7969885243834116915238) (lf 385041)) (node (lf 783720904639398026) (lf 981884780365283382) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5167988804) (lf 1130493675819008012) (lf 5167988804) (lf 5167988804)) (node (lf 16711884985) (lf 7231871349203642138632) (lf 16711884985) (lf 16711884985))) (node (node (lf 117108525703317) (lf 9150566928849641881624) (lf 117108525703317) (lf 117108525703317)) (node (lf 3959857203) (lf 1035930176393625658) (lf 3959857203) (lf 3959857203)) (node (lf 1777753) (lf 1130500273828397082) (lf 1777753) (lf 1777753)) (node (lf 3211553) (lf 7969687071156861091852) (lf 3211553) (lf 3211553))) (node (node (lf 120409073868947) (lf 7084369473998944649260) (lf 120409073868947) (lf 120409073868947)) (node (lf 16711622837) (lf 116561923440716) (lf 16711622837) (lf 16711622837)) (node (lf 6778806339) (lf 138001058709546) (lf 6778806339) (lf 6778806339)) (node (lf 10201653272) (lf 828753600833699860) (lf 10201653272) (lf 10201653272)))) (node (node (node (lf 13221666949) (lf 14630838362) (lf 1071953475719790624) (lf 13221666949)) (node (lf 56628540137507) (lf 8265060178308352278580) (lf 56628540137507) (lf 56628540137507)) (node (lf 125907840311491) (lf 9150621013826612281444) (lf 125907840311491) (lf 125907840311491)) (node (lf 974899) (lf 8190984947447971807240) (lf 974899) (lf 974899))) (node (node (lf 1695919) (lf 100065759117336) (lf 882806693846089776) (lf 1695919)) (node (lf 130304007577741) (lf 9150539923744552026166) (lf 130304007577741) (lf 130304007577741)) (node (lf 5302214727) (lf 1103512759985618956) (lf 5302214727) (lf 5302214727)) (node (lf 7919616062) (lf 909828288926007304) (lf 7919616062) (lf 7919616062))) (node (node (lf 10256632915856673923078) (lf 7084360458003596869660) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 3557179428) (lf 119859653066816) (lf 3557179428) (lf 3557179428)) (node (lf 136903762026649) (lf 16443179040) (lf 136903762026649) (lf 136903762026649)) (node (lf 3326251) (lf 828755799320117260) (lf 3326251) (lf 3326251))) (node (node (lf 86322065875085) (lf 864785693569187884) (lf 86322065875085) (lf 86322065875085)) (node (lf 105015911211163) (lf 1117004865827848268) (lf 105015911211163) (lf 105015911211163)) (node (lf 9003074083391570215076) (lf 1130511270421233712) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 954848888546885643) (lf 8191246162823429537812) (lf 954848888546885643) (lf 954848888546885643)))) (node (node (node (lf 79791760533807327459983364) (lf 1117012562409111559) (lf 999907975236206624) (lf 79791760533807327459983364)) (node (lf 11208532105) (lf 12080513076) (lf 11208532105) (lf 11208532105)) (node (lf 12027736542807803314182) (lf 137997836353544) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 2056371) (lf 828744803935240200) (lf 2056371) (lf 2056371))) (node (node (lf 1543675923) (lf 8412580072309605793816) (lf 909831590682116158) (lf 1543675923)) (node (lf 7449468967) (lf 1026920778115612726) (lf 7449468967) (lf 7449468967)) (node (lf 15101190349) (lf 1103489670777962516) (lf 15101190349) (lf 15101190349)) (node (lf 3178761) (lf 8191264170624869285896) (lf 3178761) (lf 3178761))) (node (node (lf 48930482233365) (lf 864776897476165660) (lf 48930482233365) (lf 48930482233365)) (node (lf 531458844581576742) (lf 105560633327680) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 122610245066907) (lf 1103486373316771876) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293511) (lf 7453340366678639755276) (lf 3293511) (lf 3293511))) (node (node (lf 18144022470681) (lf 9150539918246993887276) (lf 18144022470681) (lf 18144022470681)) (node (lf 105015911309487) (lf 1008922872280514644) (lf 105015911309487) (lf 105015911309487)) (node (lf 131407143526567) (lf 134704671424600) (lf 131407143526567) (lf 131407143526567)) (node (lf 1008900880973791243) (lf 6494019608349008805910) (lf 1008900880973791243) (lf 1008900880973791243)))))) (node (node (node (node (node (lf 548869) (lf 1116987274648551468) (lf 855785094336987158) (lf 548869)) (node (lf 53330676293661) (lf 11543593004) (lf 53330676293661) (lf 53330676293661)) (node (lf 105015844192430) (lf 9150611997831264501844) (lf 105015844192430) (lf 105015844192430)) (node (lf 135805189808295) (lf 1103489673596534846) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1138699) (lf 125351842578443) (lf 7305676355290286866468) (lf 1138699)) (node (lf 12416508041) (lf 1008905279691817012) (lf 12416508041) (lf 12416508041)) (node (lf 126457663250566) (lf 1103475376321282056) (lf 126457663250566) (lf 126457663250566)) (node (lf 2040053) (lf 8191029983444245594120) (lf 2040053) (lf 2040053))) (node (node (lf 5570224147) (lf 954846689523990552) (lf 972885284000301124) (lf 5570224147)) (node (lf 16040468655) (lf 864793387868880954) (lf 16040468655) (lf 16040468655)) (node (lf 123159128408208) (lf 1130525562193559572) (lf 123159128408208) (lf 123159128408208)) (node (lf 3326217) (lf 6051198665889813790732) (lf 3326217) (lf 3326217))) (node (node (lf 119307280507029) (lf 116558702215196) (lf 119307280507029) (lf 119307280507029)) (node (lf 101717107859607) (lf 1117004865827602504) (lf 101717107859607) (lf 101717107859607)) (node (lf 1126021967331803290) (lf 1130512369127571492) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3293515) (lf 7969876222341210996748) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1597575) (lf 12482723851) (lf 765696601867157530) (lf 1597575)) (node (lf 11476983971) (lf 9150620983040286703660) (lf 11476983971) (lf 11476983971)) (node (lf 4765294659) (lf 15033303136) (lf 4765294659) (lf 4765294659)) (node (lf 15906480301) (lf 1130522267014070342) (lf 15906480301) (lf 15906480301))) (node (node (lf 112711552868493) (lf 8043483061248158040088) (lf 855785095410728998) (lf 112711552868493)) (node (lf 32438747504683) (lf 837769593363054646) (lf 32438747504683) (lf 32438747504683)) (node (lf 113813212455107) (lf 1103503963624030216) (lf 113813212455107) (lf 113813212455107)) (node (lf 8121139288) (lf 6272631650169745866760) (lf 8121139288) (lf 8121139288))) (node (node (lf 46732801155093) (lf 954846691403137048) (lf 7969903271426765963326) (lf 46732801155093)) (node (lf 11216124826914795126800) (lf 9150539925943575281722) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 46734747664404) (lf 1130511268676403222) (lf 46734747664404) (lf 46734747664404)) (node (lf 3162391) (lf 828744804203675660) (lf 3162391) (lf 3162391))) (node (node (lf 50029725442067) (lf 1026906484061798428) (lf 50029725442067) (lf 50029725442067)) (node (lf 136901614297269) (lf 123152416637000) (lf 136901614297269) (lf 136901614297269)) (node (lf 6510329944) (lf 1130511269750145062) (lf 6510329944) (lf 6510329944)) (node (lf 136348502523915) (lf 7010456383720266088468) (lf 136348502523915) (lf 136348502523915)))) (node (node (node (lf 2483200005) (lf 1116998269764829248) (lf 891802890870751264) (lf 2483200005)) (node (lf 125906229436579) (lf 8412580087702768582708) (lf 125906229436579) (lf 125906229436579)) (node (lf 1613893) (lf 1035947768177016922) (lf 1613893) (lf 1613893)) (node (lf 16040902830) (lf 5682227753418909384712) (lf 16040902830) (lf 16040902830))) (node (node (lf 647199) (lf 9150359763266782461976) (lf 7969786166841337839658) (lf 647199)) (node (lf 26941055131685) (lf 112162400469046) (lf 26941055131685) (lf 26941055131685)) (node (lf 15906480331) (lf 134702523580428) (lf 15906480331) (lf 15906480331)) (node (lf 2056429) (lf 828755799051681800) (lf 2056429) (lf 2056429))) (node (node (lf 117108525670533) (lf 1026904285038542872) (lf 117108525670533) (lf 117108525670533)) (node (lf 12282405043) (lf 7822338327135587500096) (lf 12282405043) (lf 12282405043)) (node (lf 48933972287513) (lf 1130512368456482842) (lf 48933972287513) (lf 48933972287513)) (node (lf 3227941) (lf 855760899175350284) (lf 3227941) (lf 3227941))) (node (node (lf 981886983751221386) (lf 819749697698054188) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 16711622809) (lf 13691076684) (lf 16711622809) (lf 16711622809)) (node (lf 15504007331) (lf 1130514568553513002) (lf 15504007331) (lf 15504007331)) (node (lf 83572212711448) (lf 855785094202769428) (lf 83572212711448) (lf 83572212711448)))) (node (node (node (lf 188423) (lf 15435874315) (lf 118759604551712) (lf 188423)) (node (lf 10847144912193109417990) (lf 8265096207105371308084) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 125908377182341) (lf 1117019159479009382) (lf 125908377182341) (lf 125908377182341)) (node (lf 2023669) (lf 6124985639985762959368) (lf 2023669) (lf 2023669))) (node (node (lf 3288473613) (lf 819738702581776408) (lf 7969849220534656024624) (lf 3288473613)) (node (lf 1062944631225090188) (lf 12214681654) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7449862223) (lf 137998641659924) (lf 7449862223) (lf 7449862223)) (node (lf 141303889002688) (lf 7305766411889671651336) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 819738705199775878) (lf 6863008536317934354460) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 99517816152213) (lf 12885819456) (lf 99517816152213) (lf 99517816152213)) (node (lf 136354006204568) (lf 138002265882656) (lf 136354006204568) (lf 136354006204568)) (node (lf 3309873) (lf 8781415867995595816972) (lf 3309873) (lf 3309873))) (node (node (lf 10537304204) (lf 1008900880974020652) (lf 10537304204) (lf 10537304204)) (node (lf 1126002723126591642) (lf 126458065109076) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 61029808136231) (lf 1130522265537675312) (lf 61029808136231) (lf 61029808136231)) (node (lf 1116978478823964700) (lf 882787994900365334) (lf 1116978478823964700) (lf 1116978478823964700))))) (node (node (node (node (lf 286739) (lf 864790088797028363) (lf 972878684648833046) (lf 286739)) (node (lf 87046201075363972919820304) (lf 8486484153190006341676) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 4362584096) (lf 116555749605460) (lf 4362584096) (lf 4362584096)) (node (lf 2040039) (lf 1103500668712976446) (lf 2040039) (lf 2040039))) (node (node (lf 614411) (lf 136348502524010) (lf 972878685588357156) (lf 614411)) (node (lf 11879620745) (lf 1035926877456089140) (lf 11879620745) (lf 11879620745)) (node (lf 48933166964745) (lf 134702523547656) (lf 48933166964745) (lf 48933166964745)) (node (lf 2023543) (lf 7969687068957837836296) (lf 2023543) (lf 2023543))) (node (node (lf 10403094675) (lf 83569997840408) (lf 972886383511928902) (lf 10403094675)) (node (lf 12819226791) (lf 8412580091001303466042) (lf 12819226791) (lf 12819226791)) (node (lf 6107603027) (lf 137998775877654) (lf 6107603027) (lf 6107603027)) (node (lf 3260685) (lf 828743704692031500) (lf 3260685) (lf 3260685))) (node (node (lf 101715094446217) (lf 954848890426392604) (lf 101715094446217) (lf 101715094446217)) (node (lf 105015642742935) (lf 1117009263874179144) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510338127) (lf 1103503965503078436) (lf 6510338127) (lf 6510338127)) (node (lf 3277145) (lf 8191264172823892541452) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1335443) (lf 1008908580441292858) (lf 882790193923620890) (lf 1335443)) (node (lf 15235113123) (lf 7084369478396991160372) (lf 15235113123) (lf 15235113123)) (node (lf 5570650179) (lf 15301738596) (lf 5570650179) (lf 5570650179)) (node (lf 7584211051) (lf 1103500669518282826) (lf 7584211051) (lf 7584211051))) (node (node (lf 112711552966797) (lf 702645112269930520) (lf 972878685722574886) (lf 112711552966797)) (node (lf 90068884478223274941366282) (lf 105565330604086) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8043708269824413548682) (lf 1103463281961631756) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 17249018103) (lf 7305649318299359805448) (lf 17249018103) (lf 17249018103))) (node (node (lf 99516071190675) (lf 125354526933016) (lf 7453376426261984362564) (lf 99516071190675)) (node (lf 12953460909) (lf 12483166266) (lf 12953460909) (lf 12953460909)) (node (lf 117112149942421) (lf 1103503964563554326) (lf 117112149942421) (lf 117112149942421)) (node (lf 3293463) (lf 693631310576697356) (lf 3293463) (lf 3293463))) (node (node (lf 85231410240267290920763402) (lf 85769424027676) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12416639129) (lf 125351439925320) (lf 12416639129) (lf 12416639129)) (node (lf 15101321433) (lf 1103500667102363686) (lf 15101321433) (lf 15101321433)) (node (lf 774702707851493400) (lf 765693303332274196) (lf 774702707851493400) (lf 774702707851493400)))) (node (node (node (lf 10000343173) (lf 13690830859) (lf 891803990382395424) (lf 10000343173)) (node (lf 12148056197) (lf 9150449850652492824628) (lf 12148056197) (lf 12148056197)) (node (lf 46734412161093) (lf 1117012562409291866) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407076245678) (lf 6272523563778688778248) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1187975) (lf 8486313005409049673752) (lf 999900283755282474) (lf 1187975)) (node (lf 26391299309604) (lf 116560447045686) (lf 26391299309604) (lf 26391299309604)) (node (lf 130305886871693) (lf 1130511268005314572) (lf 130305886871693) (lf 130305886871693)) (node (lf 140754267570412) (lf 7231916385199915925512) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 7822122132367603810436) (lf 1116976278525526040) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12550856883) (lf 9150503900445091135552) (lf 12550856883) (lf 12550856883)) (node (lf 66526963769369) (lf 134701180551200) (lf 66526963769369) (lf 66526963769369)) (node (lf 3260711) (lf 828752500785184780) (lf 3260711) (lf 3260711))) (node (node (lf 15944730714125) (lf 8043618180232095678508) (lf 15944730714125) (lf 15944730714125)) (node (lf 34638576050203) (lf 981896876469731404) (lf 34638576050203) (lf 34638576050203)) (node (lf 6778798116) (lf 1130525563669954602) (lf 6778798116) (lf 6778798116)) (node (lf 774704907143184412) (lf 972878684514615316) (lf 774704907143184412) (lf 774704907143184412)))) (node (node (node (lf 1237127) (lf 16644104312) (lf 972881979022753824) (lf 1237127)) (node (lf 15503515811) (lf 954862084565925940) (lf 15503515811) (lf 15503515811)) (node (lf 1026937276495052932) (lf 1130480481410842632) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 2007219) (lf 7305577260705321746440) (lf 2007219) (lf 2007219))) (node (node (lf 9731940489) (lf 102264782405656) (lf 7969885249331675054128) (lf 9731940489)) (node (lf 3288719399) (lf 981884781439172662) (lf 3288719399) (lf 3288719399)) (node (lf 1958095) (lf 1130494775867523092) (lf 1958095) (lf 1958095)) (node (lf 3219847) (lf 7453367386077380771848) (lf 3219847) (lf 3219847))) (node (node (lf 18143619768341) (lf 7084387479601361141788) (lf 18143619768341) (lf 18143619768341)) (node (lf 9002839869819446395028) (lf 9150566950839874437184) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 52232909905995) (lf 1103473179177041956) (lf 52232909905995) (lf 52232909905995)) (node (lf 3195205) (lf 882806691430170636) (lf 3195205) (lf 3195205))) (node (node (lf 6375612447) (lf 116559775957036) (lf 6375612447) (lf 6375612447)) (node (lf 4362592315) (lf 8265123246295321624660) (lf 4362592315) (lf 4362592315)) (node (lf 15504007367) (lf 1130534360165761072) (lf 15504007367) (lf 15504007367)) (node (lf 819749693805658123) (lf 6493992586751244533782) (lf 819749693805658123) (lf 819749693805658123))))) (node (node (node (node (lf 1106053) (lf 1026919677798285323) (lf 7305793441184017317910) (lf 1106053)) (node (lf 2617548835) (lf 8412724198492798189612) (lf 2617548835) (lf 2617548835)) (node (lf 141300197744825) (lf 125358956118106) (lf 141300197744825) (lf 141300197744825)) (node (lf 61030076604459) (lf 1130512371275055172) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1663115) (lf 136347495825419) (lf 8781505953182282924068) (lf 1663115)) (node (lf 1351817) (lf 1116991671688364084) (lf 1351817) (lf 1351817)) (node (lf 50032947060803) (lf 1103489669972656136) (lf 50032947060803) (lf 50032947060803)) (node (lf 974951) (lf 101164196823048) (lf 974951) (lf 974951))) (node (node (lf 12013723795) (lf 112160387203096) (lf 999917876880851032) (lf 12013723795)) (node (lf 1450033) (lf 9150449853951027707962) (lf 1450033) (lf 1450033)) (node (lf 14698569923) (lf 1130494776001740822) (lf 14698569923) (lf 14698569923)) (node (lf 3211535) (lf 7453151215494289850380) (lf 3211535) (lf 3211535))) (node (node (lf 972861642219094152) (lf 126454307012636) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 9076653869361651925158) (lf 15435874376) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123710025195727) (lf 1130496976098770982) (lf 123710025195727) (lf 123710025195727)) (node (lf 3285391) (lf 828744804740546580) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1089541) (lf 1116994971498381370) (lf 855785094605422618) (lf 1089541)) (node (lf 55528894275619) (lf 819754095341912116) (lf 55528894275619) (lf 55528894275619)) (node (lf 14161584323) (lf 136354877866086) (lf 14161584323) (lf 14161584323)) (node (lf 7449960551) (lf 1130534361910591562) (lf 7449960551) (lf 7449960551))) (node (node (lf 7527046286980976582794) (lf 6862963498122637312024) (lf 7969849215037097885734) (lf 7527046286980976582794)) (node (lf 102815948431523) (lf 864791191127326774) (lf 102815948431523) (lf 102815948431523)) (node (lf 981897982089117834) (lf 134699569905676) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 17249018073) (lf 6272640657369000624136) (lf 17249018073) (lf 17249018073))) (node (node (lf 117110136283283) (lf 136349643374616) (lf 8191327254005001420868) (lf 117110136283283)) (node (lf 864788446912544912) (lf 1026922977138868282) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 9002984002601856041108) (lf 1130493676758532122) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3277083) (lf 7231817308207136849932) (lf 3277083) (lf 3277083))) (node (node (lf 102814874558611) (lf 7822230229749414133804) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115288703129) (lf 7517061192) (lf 106115288703129) (lf 106115288703129)) (node (lf 1859683) (lf 1103512761730449446) (lf 1859683) (lf 1859683)) (node (lf 837753102903230488) (lf 891794094777696276) (lf 837753102903230488) (lf 837753102903230488)))) (node (node (node (lf 11074117765) (lf 1008922871206674439) (lf 891809487940616224) (lf 11074117765)) (node (lf 125906229436549) (lf 98963160629300) (lf 125906229436549) (lf 125906229436549)) (node (lf 55531042021381) (lf 1117015860944175200) (lf 55531042021381) (lf 55531042021381)) (node (lf 925744) (lf 7305541231908302716936) (lf 925744) (lf 925744))) (node (node (lf 1695883) (lf 7084369463003828371480) (lf 8781505956480817807402) (lf 1695883)) (node (lf 97318390292621) (lf 8486457137089800208438) (lf 97318390292621) (lf 97318390292621)) (node (lf 130305886822541) (lf 1103500665357533196) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449862207) (lf 855785093397463048) (lf 7449862207) (lf 7449862207))) (node (node (lf 7822230220957885309060) (lf 774704904928591900) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12550824083) (lf 8412670166292385923136) (lf 12550824083) (lf 12550824083)) (node (lf 12691900407449987383320) (lf 138000118136864) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3195179) (lf 828753600296828940) (lf 3195179) (lf 3195179))) (node (node (lf 17594132414476) (lf 105564659515436) (lf 17594132414476) (lf 17594132414476)) (node (lf 34088820228122) (lf 9150611993433217990732) (lf 34088820228122) (lf 34088820228122)) (node (lf 15906676933) (lf 1103486374122078256) (lf 15906676933) (lf 15906676933)) (node (lf 864776894657298443) (lf 8191210134026410508308) (lf 864776894657298443) (lf 864776894657298443)))) (node (node (node (lf 40133852209157) (lf 119853881704455) (lf 999906875724562464) (lf 40133852209157)) (node (lf 8486322024707295297670) (lf 125356405981236) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 56630151028807) (lf 1130485978969063432) (lf 56630151028807) (lf 56630151028807)) (node (lf 2023603) (lf 6051207670890045292552) (lf 2023603) (lf 2023603))) (node (node (lf 1187977) (lf 7822284261949826400280) (lf 8781650074967428808752) (lf 1187977)) (node (lf 4228243499) (lf 1008906379606097974) (lf 4228243499) (lf 4228243499)) (node (lf 14966972615) (lf 138001058529300) (lf 14966972615) (lf 14966972615)) (node (lf 3285391) (lf 7969885227341442498568) (lf 3285391) (lf 3285391))) (node (node (lf 48930482233367) (lf 7822284264148849655836) (lf 48930482233367) (lf 48930482233367)) (node (lf 34638307680295) (lf 9150611986836148224064) (lf 34638307680295) (lf 34638307680295)) (node (lf 51683154083866) (lf 1130500274499485732) (lf 51683154083866) (lf 51683154083866)) (node (lf 3211591) (lf 999900281742016524) (lf 3211591) (lf 3211591))) (node (node (lf 4228112407) (lf 8486457131592242069548) (lf 4228112407) (lf 4228112407)) (node (lf 106115691405495) (lf 8412724220483030745172) (lf 106115691405495) (lf 106115691405495)) (node (lf 16577781959) (lf 138001998348358) (lf 16577781959) (lf 16577781959)) (node (lf 954857688331354156) (lf 828753600967917590) (lf 954857688331354156) (lf 954857688331354156))))) (node (node (node (node (lf 1597573) (lf 864791193341919286) (lf 7969885235038023893014) (lf 1597573)) (node (lf 6644129827) (lf 1026915280557473836) (lf 6644129827) (lf 6644129827)) (node (lf 140750441922744) (lf 136354072559706) (lf 140750441922744) (lf 140750441922744)) (node (lf 60480320782378) (lf 1103512763743715396) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 81000833945388945089052676) (lf 7084252369413516525592) (lf 8191327236412815376420) (lf 81000833945388945089052676)) (node (lf 1515657) (lf 102266795671606) (lf 1515657) (lf 1515657)) (node (lf 99739700883462732043010058) (lf 1103492968507588616) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16712130743) (lf 909801896485847048) (lf 16712130743) (lf 16712130743))) (node (node (lf 1220629) (lf 8043735262827291246616) (lf 7969876249829001691198) (lf 1220629)) (node (lf 62126769446957) (lf 116560715481146) (lf 62126769446957) (lf 62126769446957)) (node (lf 46734814781461) (lf 134702523662358) (lf 46734814781461) (lf 46734814781461)) (node (lf 3326223) (lf 5682272791614206427148) (lf 3326223) (lf 3326223))) (node (node (lf 972878684850651272) (lf 8486511165991677591580) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 9076653868811560468630) (lf 1008926169741606984) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15034212558) (lf 138001058676774) (lf 15034212558) (lf 15034212558)) (node (lf 85771235328007) (lf 6051225691885624573972) (lf 85771235328007) (lf 85771235328007)))) (node (node (node (lf 4630585349) (lf 1026926274868150283) (lf 7305793443383040573466) (lf 4630585349)) (node (lf 10773348923200854310916) (lf 9150422829054728552500) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15235342531) (lf 9150593986731289870426) (lf 15235342531) (lf 15235342531)) (node (lf 7449927759) (lf 1103512765488545886) (lf 7449927759) (lf 7449927759))) (node (node (lf 647185) (lf 8043555118842196099096) (lf 8191246172719034187814) (lf 647185)) (node (lf 837765199746654346) (lf 100062672257078) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 5167988748) (lf 1130494775330652172) (lf 5167988748) (lf 5167988748)) (node (lf 9445854497302812229816) (lf 7305658325498614562824) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 99516071190661) (lf 1008889886529028120) (lf 99516071190661) (lf 99516071190661)) (node (lf 3557187603) (lf 102262098444346) (lf 3557187603) (lf 3557187603)) (node (lf 53332287332425) (lf 138001058578458) (lf 53332287332425) (lf 53332287332425)) (node (lf 3244321) (lf 8191048000041778364428) (lf 3244321) (lf 3244321))) (node (node (lf 837755303000948874) (lf 100067101294636) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 136901614280857) (lf 8265096220299510841420) (lf 136901614280857) (lf 136901614280857)) (node (lf 7181492323) (lf 1130507971483648042) (lf 7181492323) (lf 7181492323)) (node (lf 981868287690473483) (lf 7305658332095684329492) (lf 981868287690473483) (lf 981868287690473483)))) (node (node (node (lf 13221798021) (lf 14630469643) (lf 104465953177632) (lf 13221798021)) (node (lf 56628540203047) (lf 8412634130898297126964) (lf 56628540203047) (lf 56628540203047)) (node (lf 125908377182403) (lf 125351842627684) (lf 125908377182403) (lf 125908377182403)) (node (lf 811091) (lf 5534689829625983565832) (lf 811091) (lf 811091))) (node (node (lf 927837190414745734) (lf 8264961083723387158552) (lf 891813893100847152) (lf 927837190414745734)) (node (lf 130303739076749) (lf 119858981978166) (lf 130303739076749) (lf 130303739076749)) (node (lf 6375989323) (lf 1130534357749841932) (lf 6375989323) (lf 6375989323)) (node (lf 7382745150) (lf 972878683709308936) (lf 7382745150) (lf 7382745150))) (node (node (lf 10256632915856606773254) (lf 8412526031313100505116) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 3557179412) (lf 123158187999296) (lf 3557179412) (lf 3557179412)) (node (lf 136904298930329) (lf 16845832224) (lf 136904298930329) (lf 136904298930329)) (node (lf 3178801) (lf 7010528436916257636364) (lf 3178801) (lf 3178801))) (node (node (lf 86321998758028) (lf 864785693971841068) (lf 86321998758028) (lf 86321998758028)) (node (lf 102816351084699) (lf 1117004865827897420) (lf 102816351084699) (lf 102816351084699)) (node (lf 1892455) (lf 1103490772168654896) (lf 1892455) (lf 1892455)) (node (lf 10470121500) (lf 8191327227616722354196) (lf 10470121500) (lf 10470121500)))) (node (node (node (lf 9740205138888510980100) (lf 123152416636939) (lf 999917870841004064) (lf 9740205138888510980100)) (node (lf 1368229) (lf 136351522422836) (lf 1368229) (lf 1368229)) (node (lf 12027736546106338197510) (lf 1103472077786349576) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1859795) (lf 7010438362724686807048) (lf 1859795) (lf 1859795))) (node (node (lf 1812111379) (lf 864774698452910104) (lf 972881985465417790) (lf 1812111379)) (node (lf 7449600047) (lf 9150611981338590085174) (lf 7449600047) (lf 7449600047)) (node (lf 15101173905) (lf 1103490770289606676) (lf 15101173905) (lf 15101173905)) (node (lf 3211529) (lf 8191327221019652587528) (lf 3211529) (lf 3211529))) (node (node (lf 48929945329673) (lf 981870486714122268) (lf 48929945329673) (lf 48929945329673)) (node (lf 531458844581576726) (lf 1116998268758081600) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 122610245001371) (lf 1130507971080994852) (lf 122610245001371) (lf 122610245001371)) (node (lf 3342663) (lf 7969849200743446724620) (lf 3342663) (lf 3342663))) (node (node (lf 35736342749213) (lf 119858310889516) (lf 35736342749213) (lf 35736342749213)) (node (lf 864796144299327662) (lf 9150593983432754987092) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 127008828350631) (lf 134705074077790) (lf 127008828350631) (lf 127008828350631)) (node (lf 1026915282369413164) (lf 828759098526138390) (lf 1026915282369413164) (lf 1026915282369413164)))))))
set_option maxRecDepth 524288 in
private def p36939 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bdc16d86c50d86069418791df880e100c1c18422834b35b491086f705b637bc9178cad01d60b646e88db9043601a490581c9241a353402b8333012202cc176808d058a1b0c8ef840108120c943af86eb09a6132437487551c4238dc156803f0852069400a51ffa3fe1d22908c1f102b1482e6b6920b245e32b2905d2210dee0b646e89229061e36e410d80d905b637bc176808d0d86477c20084092421477e91086f705b637bc16c8dd104360bb41ba920b23bd48be1498e04a45b0c948bf8260a4571e6c3a45229a4421bdc16d92278d8a1b0c912c40708060ea421151c5860a1b0c8e28402a4471e7439952218dee487418286c308061bdc8e2921d8d8e1b0c17282e9012a0c2c90e43338dee1b1c36180cd01a2100c19980f305ca487e174921d84420b0a90dc4f30b4148663cd87748def1bdc70252178e76083290ac6c30806037c20484db0416483e06591d70e75483636186c12413024c0e151d3880e0c1421151cd8cfa19c403780710736473237bd1b31ba21b0c37b8021004601b406780d9237632b42018d4d082a35b48e9920f1bdd1bde8d98dd10d8635b437b8def082a10041ba8385070634cc6dc806704360bd4146829904c236546568749007a03a40ba91e78dd61bf403d46f7a366374437b82c71b2a0b2466f805701220bb490686c30d8235b48f38293195a483c0e480b12396070c1ba8385070635346998db90206086c904521381961c64379872b02b5483e176808d0d86101c2018385070610246998db902ea086c907520d8dee46cc6e8808d0d86034406a82eb061e0c146dc8def04360b1c1648d9519be015c05881c9241a10042048d6d24220a4c6565211a41e05b40bd81751a1234cc0868162a41f03b48f3806904161cec39f86eb0de61c543a487010196098c040807b0bbe11dc01f8e2d22c23882906d1b31ba21bdc1828def058e36541878db904360bac1ba83851a660a4c6568d6d241701a413087490dd61bf407591e7241205d4001807aa41301a40ba8159240f0984902c72d0f2e1d3a901c15900f6480639391ff8f361bf28fdc73d23db1e7439146f78dee1b044ff51eb8972127a37bd1b30dee37428e2c4151c0946ce36187cf812a47aa37bd1b3081247148f4808d23da39043e780d101aa0374175830f060a36e46f780690ded1f3e03786c3080e0e148fd83350f9e47f627680de8f9f35b4048809319be078c6a681cd0f9d47b604691b30812471403791e90d8647448f6840706ea0e3c6dc806904360bd4130874d0de61c6406580e11ada039466f809123ba037c6a684e90ae238da8fdc6c5084547b68e886c101aa0374175830f060a47746dc8def1a9a01a48ed857101ce47b471b51f9899212ca8d9d1b3238947b625984c919bd471636186c1238a39048f6840323ef03742d051ed9a66019c8f4840923da034406a80dd05d60c141858def1ba2023437b51ed8d8647ea8e2cd3300ce47a436186c1238a023c2b88d4d0126071c8f680fb1ba247dc20491f923f7101c1d48e04a3f3024c8f480d101ba0bac1828def0def1bdc6b651f780ce1b0c200840306ea0bac187815f1b7247d6397821b04c247ce37d8750a38b47145018a0723e316ec30d51ef8ea2032c37d871ca3671b0c8d98400a3bb1b0c36091dca3db1b0c8f5c30b057d47a66b691e78d861b040f481eb1a9a34cc8f2c09323b9478e10d8260a3c3168472051dfa36634ca8eec115038d476e19291d981961d7c8ebc79b0e291bde36186c101da0c943af87650dd61bdc38a874101964744720859d0b46083c0e491d3038635328eac2910845474e0e481cb039a342466f80550161474636084e309be473e71691871c6d473636180d9080d472e36191c981a2101a8e2c6112389471e2988152a38b47141f5860d144d47161f591b4a387108c20151c18a7a1a9a513ca27237f1a5c36d51bd84a246128ddc6c30d8246e604981c6a36f13dc2d046938d261aa28dac6910db546ce1c28e04a3631b0c8d7c313080546b62a586a6845708a41158684a3570cd421151a98d221b728d3c68d068e0db28d2c40301ba167a8d1c69f0d0e1b8c1d686bea34345d401a43bf82760efa8cfc209081d0efe3438349077e0db28cec13d03c1466e103840ea32f0eec8cb51998d321b728cbc68b0692050c1b651958d860f8c1f283550579464e3429191805e00c42e4518f814a078a8c6c30b0575142e18482bc8a031404069850a86fb1a641f8837ca317006c018846a8447088c11083e6a3130f8c1f3809504420c2c15e5169887645a28c3c09709e210ec25b51858d1a0ed41b55183821a05328c0c32722ff1d243cd875e87cf1b0c1f3459981a61662240c073090145f63bd917b8f2e1cb22f7c4830bde17dc342517986920daa8bbc0d701b600d28bac223044a1a128b9c07309e212028b8c4fb01bd45be089851aa2db04340a7516b89da14228b4c09709e212ba8b3c5b10d9d459665085711951458e37286cea2b3025c21a9158a2c313ac8afc0730866120a8aec4eb0a11456e03680f70109456626284e9095d455e27584808d571a542a786aaa2ab12642ba5153861a0afa8a8c2270575453e24c861ea29b189c367514b893215ea8a4c6910d51451e08e81c0a28b1a5435551438a26145401a5141863e195a89fc34107da0f4a89ec227061209da89dc31f059d) (ReplayFast.packedGroup 6 0x7d410d84e725150c8604689ad0d82461c92c82f3058a0b1c1648635063e0c844458d491b5a38cc0fa806924ca139c8f74a25a4761d32445c6c109c2185c4458dcb00d2289443b4dcb89c2185c445808d0d8a1b046e586f30e9a499469c8d710ae20a542118b6a9b971c6406581f503de34d2445c08d19b636446da809100ae01a407980b524ca12e4269874b1c3a1bbc21492308c6b26b492c82f30c6a138430b86430f2a1bcc3a6888b1b6a3196034926491171b044458c4b24ca28962b88d388c6b0234360918705e636b403492650e9a1bcc38c8634935b13dc92b46358d82461c92c8d4905e613ac92b8e3309ce07d494480ca834749640d291dd23be19e433886090346372c4d68a25058e0b14046926b05e61b143609283063e0c841548b79188e18d407991f918ca032c0d58d37052a108a632c091011a49ac38b87190dde1bcc3c1874d24ca36ac6d68d71085a128402b9260944b1b0c92a8c64935b372c0d1808d23be49ac92c81a523ba0bcc4d68d39043649943a586ef0eae0abc30b91f91a9126b636381a3054628941718233049a372c04691df24d619c433c860924b206948ee82f301e647e49468dad043649943a586ef0eae0abc31789ad25024602946c6c30d82185c5d98b3b188e31640d485d3135611440578bd8a30336b4650926501d64602512d1df0ce219e43048a2503494a2e914928981da359a6e5c1a323be49ac33886790c1249640d291dd05e648749448dcb011a32fc65a8cb924ca03b40f491eea51313946698dcb85922896511899d8c5e28920d1d1df24d619c433c860924b206948ee82f30d82068c93b8d971b8a322427280eb1b96330401c8775091a370c8ac8dc7198234ec91a86c103c6355c0e69287135612644ce528783d20734942c0cb013e49f638a879b0e11372e6e581a323be49dc6448dc5012249f42468dc301e6134c02c80b49b97068c8ef92771912371492c86c7243a0b8c126809124fa015c247848d1b96370c07984d308e202cc29881e0a4ef1b0c04a830b057e49dc90e41a38d8a1b0c0d1830b0806101c1c284228347477c93586710cf2182492c81a523ba0bcc36392351b2e34ec6e284e501ee4a040d1829705c635cc10b82630e921bac3af8a0f1982039c1668326941f024402680b083470bcc36386c1052e0b8c6b9821704c61d3437987192506068c31789aa8347068c0d480cb0642283a941c6c30c5e2cea4d6c6c30d82312459e81a913594a060379281010a060c0f05281809a013c0f2477580721bec03f82630dfa004c375877508f547e627491f8a4ff03b40758c7ca46f13842728e228df71d243a886eb0df61bf43be9236a4fb477c93b809124d606948ee82f31b2e371464484e501d603cc93e80dd23f2371c216847b0eea1df437586fb0dfa1d4403f800504c549f692c8d3b246a01bc361840701be0dd427682671b9e1d340fa927b8de649e638c80caa4ef0244361830b057e101c16c8385054149d606587150e321bac37986fd0ef248de91b807ea4e7032c23d871924e31e643bc526f861636f2936c7510f261df2935c06900d636aa934c26324cf085416152658436098a930c4b9016947e604886c123f147768ee9261191a498e0748d5aa4c30a7c6ea525585522cf2929c6c50d8619f4338839b08461002912c42d08fd477692a809123be366c0d29261244a36ec91380d901ba498c8ee9252a4c7086c92e82fd00d21b0492c8d3d24ca098c2ef85e71bc2461c9318de30196185c38b86ef0f06495c6f58571094a10942415265a4b234f492e82fd00d21d343798719019607d492b8deaa44b1b14361830b24494986361808b011a34f46dd91bb0616497e01782c2a4a7497417e8dd5052a0a7c92951dd8122477292ac1a524ba477c6cd82fd00d21b0c90e8cc5236602246dd925524be4984065840701aa47766ad81e903d634f48ee8d1ca4c71b0492c8d3d03ea16846f552618436022417e80690d821c5c38c86ef0de61d5c3a682630bce37848c38de30c2e0abc1658d77052a375292fd25f198949568ef81a51b3648748d98dbb04360bf4034837504c21d343798719198a022492e92550196497e0728d5aa4bb1b0427084e524b7378c8c38de0a4ab495492c8d3d03d2356a92cc09323b9495e36085a0a4ab34740f58d5a944b289431b8a28a4a7356c6bb8c8d24423472928d1871c55493e07d8103237634ea926cd47230e3522925c07b00060562924c6171bf5491e04e9245864a1c2c3b0c79d0ec1490e04b924189d2037a91fc7990e5548f6395923b8f321c623b3c6fb0ecd48e691c8d4b03f2342a91cc1f103ea34c291bc00708f548d6045808d1a75477e18786c50d86477a919cd3b03e234626bdcd7b058e36f2918c783094148be3cd8726a443019c01e80e902ea475e03d91c58196475c37e47378f2e1cda6c1cd83190212346c346f78d8648ba0d2c6c70d861bdc9108091034a0ccc18791c505c648be11382c2a3d31b0c20a838308010cce8f48332a45b0dd4204922c86671bdc1998def060a1b0c1978402866706946ca8db9042e488404886f7058a1b1c361831705c60c2c161802f237635340458333245203b46b643338d860c2c91080910586009419984db01bd48a617780690d86032c8ed871908121bcc200874d06ea0982905d1e308120dd420041a5a442)) (q (ReplayFast.packedGroup 6 0x1bbe27184df0ddd494e3618385080d283e0778a0ea467043c8dd4ceb99d605bc6895231a4520c4c375c6c30dd5482e037920aa4530c5c0d1521d9ace07ac696520b870a058a8e5c33d06b9361e9468d0b03d2343a6c1cd5703d207ac69d92591a311d563cd875496f32de49308cc09ae71b046e391871b89349e04a830b0d860afc16182c5042a48a2667c06923c6099c2f38dc4997b1e643a64c999a3233c46448c8182e205625bcc2cd059235ca444c73f10ef1e64380479580d248c23bac6171b591bce0ba820a8ddf36b48c38daa8c87019c065923d02bd068e32191df239636b40d291dd0346494c3778d97011a1b048c38dab09ca345c17988771aa9190e0d191df24a60a5432146ef8d860c2c375d21d0805190e03486432396068c0d291dd05e61b0414f86ef230e34b46c58ca1042e03ac01e87750de60c9c31686ea8de701a43b186f30e022de23bac2c5058e46cc6e346ef853e472c0d291dd05e61bbc6c58d87111213942f38c811b0e01a436091f922b232f46c187748ddf06948ee81a323961bbc03482f323be085c3ca8ca10c6a03ac01e86eb84c61d2437586fd16f301ec0ba8d668f2b06948ee81a323961bbc321863723ba222410b8069034a0bcc13187490dd61bf43ca8c9d007a01ec0ba8d64911303ac07391f918dd1e560d284e50e921bac384809723ba1b0444491f909d2456463784b31932022416680450f2922263a486eb0e1200f437d848d012e1b048fc84e922b2333c2598089059a1e5625c80a08ddf01a417986c11a5a344c63b8d2b042e03ac27285e704c61bec24691591a4d190e8ef867123ba472c361920b080219f40d1839b0dde1b0c93786432476371a321c0670d8610041ba81a505e61b0433c8671012e461c304928901ba0c2c25b8d971b8a00c427285e723762de4444826724661d3437987190f2a032c1918642a5131b0c201526f8d86346491dc30b0805482e0d191df0d86482c937923b1a3149be90591cb034647748ef81a50d864a24937923b1b2d49be33e8671251e0e6c937928aa51f1b048c3809700ce0bcc1d4928b01ba0c2c25b8dc51aae00c421284e50bce03b40f591bb08fe1de491a927aa5171b0c20352898d86371c91dc30b24a648761d48406a417477c0d186ef24a5334e3608097230e12cc2648cd28ddf02348e581a3034a477417991df0d821bbc6d68d171aaa461c43b84e51b551bbe8ee829f24fe0a5404691cb0346069417986c10dde0b1c6898d8b2416461c0f58d8709ca48ea8e5d1dd25124a3c0d2921d0c2e4a2c94491cb09c2023c8ee82f3247607ac37782c724170a546a846ef843601a436182af0eaa1d5c37586ef0ebe1d2c9058324a5231b0c1e083af080148ee03482f30d86032c38a87190dd61bcc3af874d24ca48ec8f1521da5164a240d284e1011e4774179921d2366355c948829f19114a460f59221052a35ca90ed2890d8e487414a82e2a43b487404882c525164a248e581a509c2023c8ee86c306160b0c017821523764a34914928f81da03ac14f8c7ca51b07ac0f88d34a5174a248e581a509c2023c0d191dd0d864a2c68c809506160afc16182c5005e085468791bb01da342c0f49228a517023c179861704360a7c14a8c771a2603ac1639181055e18c43ab8761064d4a268ef81a324a549861638cbca397477c8e58d9ea46300ec03d51cba3be35540d291df23ba068c68b84e1011e0bcc43bc1eb053e0a5464292211ae1068e8ef8877034518d66d685e71c45068e0d19259034a477c91a91cb24c249dc31a8dad0c6e48c2935c79d0e1547668ec8326a463477c8ee926b034a18c4918526b81ce47e465f5231834a477c36091871b56139493591dd05e64a24193875f0dd648c46255289858e35c414a8d9e8c6b06948ef9259034649848e5923523ba1b0494491870c6a0b1c6c582951bf54a260d285e7043601a48ee82f30d86388c945928d055e1d543ab86eb0dde1d7c3a591e306ea1004204832501ce4a22946c63703494a2e0d285e723ba0b24944d1f919a54a061ba91e2a4ef1b0469c8d490bce461c6a35261a396068c0d2861724ab18c461c52318e2a1d5415782b1043206ac6b880cb052e03ac64251cba4b248d40d181a523ba0bcc8ef86c30d82365c69d80690bce37148c389ad2396371c6e784e103ea15c406587150e2e1c6437586ef0de61d7c3c1874d2462098491dc375080210243188328a4631b042f38dc5230e371c27080130c6e12928e1c0f30643015c05841a3a4b206948ee82f323be1b040d19187135a0c8443b8d971b9e34ec6e384e7011e472c03489ad1b9e1b0c0fa91c30196476c38c84090de610043a6837504cd472e0768d56a38726b46e7857103ea023c0349259058a470c06580e101d6039c6448cc12502283a8e1c2c5011e01a436187170e321bbc37987330f061d34133826306ea003c00991cb080e06c424f80d5039212e404d80b7198121de361809506160afc93b86c70d8a1b0c14b829f05c60c2c8e14321834626b492c81a523ba0bcc8ef83210c6a185c8c08d3910ee36d28c0c08d00d2086c9328dcb855e1d2c445c79d0ead21de0d291df23ba068c19086350c2e1384151808d05e61b1c36081f50ae221dc50882e3052a0a5c44580cb0e321bcc6cf874d24c9222e0758c908c6b02344d686c1230e49646a48dad1c66) (q (ReplayFast.packedGroup 6 0x1b0c961c305080d1c9e3938b12a583043495e42d584420b5295fc0dd0a114af603781648ee31e643b852bb84420b9295cc10d24151dfe3b6877ea56f024436182d7057d4ad6183864a8e731e4c39c527da4fa032a959c71701954aae6dd83cf1bb14aa604a89d085ab1b0c04a82d505814a86444820aa53b21dc386529982060562944c6c3235b0c142014dcb811a0ab24e8c6c313a135fe03280e903d6082c0ac8d23a47e1cfa3add1bb021e496494c8ce302f6343a388c75b0f261c42547c69123590c8604880f105b60c824e8c22706120b0a37cc7930df11bde38e80ca854f350492c8d2284f3496469f425b867a0d7a0e1c279054e2a3c12d92590dee348c6b081eb00ce376494e86c10d86071c0e1802f0062043c0f389d11b7e35fc94a8e131b96136c27084b71c19372e176808d01da032c38b8df10f3a1d5c14482af0436368a6bfcdd91b7e0bb406e8d7f0622368c95691809aff0c54514c2891be1274692c8d2303d61b04361834505860b6405780dd05d60c346bf84b31c26383404784e1244223ce6f88833853e325237bd2590d8a20cc479929d0cfa19c4363839f073209c437b827b07520b8c4e84833a53a19f433886c708122744393839f073209c437b8a288e4f1024361872684b72a3c3618d4104b6372c20487278e4e20ca6e5c6c5054e2a3c6a0825b11e71084361928884b7096c1538d3d151e350417882790cfa19c41ba82711a720e5c03483a911e60c346a68d3503da102c076884323b61b5c2728d4b135a351a1ecc33d07b1274636189d107de2772479c0691a7648d410d8dcb23c5096e54782a704f223cc12d8d3891e7350494e86c50d861bdc47992a113a20fbc4ee83a908394a8636392a091e7350436388f325430b8c13d8d3ea5131c9c58948f38d8623cc4e8425b854e2a3c362825b08424a2294ec6c7012a02441728802a523353436b8d4aa51334d45478d3900d20a9c69e8d4105e209e436181ed081603b45898843064a476c1f9876309b61e643a682670c9618fc6a64a8f854e4aa2514c27b05c50a9e13c867d0ce21b0c153929f151e496439186eb08060e6c19782731452191c94e8a22954f105469f4a8f84f20a9c94f8a8f065e46cc5148d3b050a34e417a91810bbe18c43238332951f09e41538701a53e4a22153c2a70cfa19c43808d41154e0cbc393829b151d2ade14d8396954f1c046a082a70cfa19c41f783f313ba27141d48a8e91e70fcc4e2472787e60fbc55b470185364964153867d0ce20e64380832f0e4e2712380c67d0ce20e641538701156e1c9e1f98df08e030a9c1f78df0854f19f433886c313a20cbc1958b1325121c9c92c829b07324ae213cc67d0ce21b0c13c8701253e0a9c92c87230dd60e6c1398b3f1676191c94e42a78e020a9c13c8d3f1a6a4a7c36192910532494c95588f28e030a9c13c87010e4d20ce1f88aa68e0319f433886c324b20a6c1cc8aa70e024adc58947018d8a107a153c2790cfa19c436192a9256a496495d87011bb220cc1538b1290671b1421047018d861b1495992bb24b219f433886c30e020a9e1f882a7154d1c0618e8319058a0d1492c86c3106a20cc6918dbf25420b1c1648da31afe332c10d8293254a0acc64a8cfb0eb24a9c0b887990e0201ea95dd2590cfa19c436286c3083a0e6458992b9954e4ade1f88df0a56b34f413c92a90d861b1459f831f2567108458952b185661d643cc874d255f4994956c5df0c894aae685817518f14aa694f9226a54309ec1408d7f058e37623c3ce0d09c2384a1a2c0930d860d12391c6c30cd34a7c203434585820d0e01791ba84f319f4338827907d60d141ec834306820cf43c3925907de19a4391827b25420e7c55b4723a4b219f433886c50e4519a633e86710cd24a848c28399146d19a6334867d14962adc1d1836a8f0f0b1436086c31a76025416082bf003a00cc110822701a203741758301061a12dc69b8d391a7a35346a482cd00d2098404784e1196a1d4405a879309721e1c250842909a6350a547c285072d0d161a28a8f25470a5469f4a8f9a6e0b1c69e8727853634fa1a2c3f307d60fbc92c867d0ce21b141a287238732107c55b4345a4b21b141a28ab70e430a6c21043458cfa19c4153c289073d09e61ea83d7068a0d0419e82a704f21c845478c791a7e0a641498d3d058e34da390cd41192a4964691872319964a9467d8d6102de49646918d6103d64a9467d806702b21c9c396879b0f2e1c843a792a923c6011c6d1827d1afd1c8e16582c91afe0a3c6ec4279a54635046b092591a4603a40ba92a700ca01ec37e86ff0f361e743a4872323c6368c9548ccb05960b246bf82791bb14aa604986c10d864a9467d812b0392070a952c0930d821b0c95252a781261b0436180390076332c67d92a5821e07740e252a38d864a7c54784031a7e4a861d483b5146d2a3e94f86c323622a3c201529f8626477618281a2951f496491986690cfa19c436191dd065a1054203836d073609cc5498647151e4a7631881a4a3bb1b148ee83130dd6108a94dc34107e60f5294cc17502e2339a94bc313252b13bc32552938e461e7437f528f867a0f52946cd3b0c2e3522918c50f0cc945968b28c78a36348c48d8528b8be6193a937c4ef01bd498617682ef1b2d46c618b81a30d8a108c8d8524f80ce373c92781f902bd) (ReplayFast.packedGroup 6 0x37bc97f82c9086a337c26684b4a49f13a407c9337096d2cb614d8e048b27120c0d691d103ea022c36185931c26493c9548dbf061e101c201924106ea0e3c2048d191aae040c97d8643035218f4596524f835a164c7098483012e47440fa808b0d82493c93d80dd05d60c2c18084b7262a368c6ec84350bce03ac9898e08a4f7493c24186c1012e1b0c161803324a713a425b4e13834a384a927c593090606b48e881f5011601946e88d971b7e0bf4929924124f6493a929c1ad1ba2365c17e8483012e1b0406e84b7086a4c3a927c72b0d86101c1ba924f1a32494c6de45938906164c06e82eb25d20c0499e9335a3f24cd299ec1ad0d82120c8c38097096e10d48e881f50116019406587150f361bf436b92ff80ca38b497f8e20a5d306b49744593890606b4920859325524ba2920c0970d86038407192d9058600949204593835a0fac976848323a207d4045806501961c543cd87090dae164a99dc0390141164e04b808b0d821b0c6e882bf05860b140198221096a365425c84c9007a028466f44838ae2120c99e8571035a4ac2241c1ad0ae238dc2418dc705f247440fa808b00ca164c065931781d2359a2c9c1ad0ae238dc2418dc705f207d403286c30e321e64395874d25623834203837526764c5c6d64483835a15c471b91d103ea022c99f859309054cfe07580e31bc64adc66a533da53e383298bc38f262e4a646b3448380ca1b0c04a89d1058636b40128033042a0bf421885df090618d299dc06523c54ac636b8e368b27036c06b81ad0ae238dc8e881f50116019436189d1058636b4017821504420bf46c580cb007a1c5438c879b0f321bf43a6807b04c205b41ba8163080e4c5c1bc8e0c835b022c03286c1035a164c9588097230e13d499784b71c56373c21a8e1d007e12348fc8cdb01c61c2c1758307062237ac6da82c904360ab403f88770eb14ac62c981ad0116019471984ef252a0bac183831106260c346f58db51c22373c075821b03e64cec24d92b0a67713bc99cc06526634ab4218532b882a38022c9d295061a0c4418382eb01ba03542b881f501161b049959187096647e426284b7084a4c3c99a80650c8a177c99885931b554cc603284e324f64cc299ac0eb01c63312998c0650ef21d3423d848d24ca369a987c57103ea022c03292d91ae6370c071803909c64c3a995c30d06220c1c17580dd00ca371c6f18dad01d6164e10d86450bbe164c218530f891a4c3a989c48d24e90aae36180950586009415549cb8592272a155c6c70d86025415f82c301be0884998416582da05920d6c1a9035a0aac989933506264cac70853359a621b0c9958e11080e100c1ba840925f635aa989c1a90356022c0329313266a0bac1838313061a4bdc6df92f11bb2038c01c82c924fa027299bc02701bd4cd638593130ae20aac0d681a90d864c5c7068313080e100c1ba840925f6359a155c2ab2656384418992531c014cae1e793271b9d0aae98982ab262a0c4c2b8932b0e1713d432542aba62615c40d681a90356022c03286c109c64cd4277929725ee38340718039012e12cc25b84b9084a027c386870b0f321e743788717002a0aac065532b9c1a0c4c995533589de4c9c6df93338626192a995d2531bf54c4e2b883cf26564c4c186932f1c4613ac325533181e60ba2997c6c3012a0c3416180330d8213d425b532d8bbe10c2995c3cf09c615c404580650d8213bc9938dc71aae4b6404b84b301d200e425c928726530bac325532789de4c96186864aa64717e424353219b7e4c7e9748dcea63b47e466d52f79c22332c2b892f6a5b3373c660857125b14c6e6998e1302060f3c0da53199aca48dc0e68cd2a5a71b5c969471f8e3e032a10ec3cf0c2e15cc10e82b2a62f34c42b88d2ca6234b4498851cf8d82473a98ac6c11c1638448c385711c194c4e6b985711b9d4c466df82f91c254c3e06587150f361bf403f530d897212ca985c17102b54c26032817502b54c060329300843b1b4c10e530783864a346a6530599aa337c2b893038c2e1292968c2f725a14c0606587150f361bf403292ff807e123403f51e9a3d2380297ec2f7079e004400981b5093a0aca93ac06524e9087e8c38e32843b087c10e8664a5f705d46bf529982ea4a6291bd2371c5a137471b52f98e2a032a97bd1f91c19272e20583cf13954bd696a82f11b7d4bce10d8430a49b1b0426f84e324994bc636084df09c63834977d1871c154bb697682fd05fe368a976cdb905f6384a975d1f919bd49469288e32a59b1b5c6df46d18bce4992217c5e725990f4630b8b33094a0f44368842e86ef0ddc33251ef8c2e2cca218d1ef04c510be21784310cc94ba636b8dd0a5cf185c6df52e58536380254fc3f1153d2a861f88aa095631b043618ab107e62c32970c06525c14b8e43b87628103019404052e1807a01ea96fc17501d20bbc90142d59ba20b546ca52dd811a022404792db99824b668fc8dc6a5af01948eb52d585ee0bb46ec51e780ca479a302c6050c9d4b4e30b8e32a54b00e401d8cbf254a33ba377c6c10ddd4b4617f8dd0a59f102c19452cd891a11ea965c5f50c9d480e032924b0f261d44130800f000a480a925c0650e0a1cbc92551d189ce4742512ca2504cd2a8636086c307de2a82964c06502ea05723b4c7970ed1479e8f38714a58f37641bc8d1ca58b)))) (q (q (ReplayFast.packedGroup 6 0x1b0c1828403082a28942758df69c2f0c143618403082a357a512c4ef043e06943618305080610546cf821f060a1b0c20383750116019417e85e70f0f2894065421d83ea08721e8c2f523c5087e0d386c1043e0f4426d92b50f0e389c97743d1843e1b041e8927b1c210f4610f80f9034e022c03286c10d8607d470b92b525da384c06587170f3a1e0c7138e0b00e6461c706926701be0c041e88dbea4cf1b0404a92e710f5389e7098da30d8219e4338847325f9385e10f8da3034e1b0433c867109d613bc7058609269a384a10fc6c124ce136c2d0821e92ff1b0426d859d034e068491b91f922b216bc0f18e172632389c248897e843f1b049a591d11c821394270821f26794d2e26d92b4a4cf4adc93352fd8c124d32933d267256a4cfc0f9808b00ca499c95a92ed0196069c36086c3269611cc8c392fd26a20f3c9698b32a6a301cc36b8dcf269f03e49a152fd83e6022c03280cb0e2e1e743c187570e66069c36086c305aa473c07c83cf04364bf424f882d03660ab425c809b03920b1405b8cdea697069c36086790ce2182499e934b269b179c623862f18914d2e38b879d0e6607cc0d3808b0d821b0c72082d5079e06d459886d5021604242f18664a4cf13bc976926709d64cf2933c6790ce211cc304933f03e6022c03280cb0e321e643a680dd01ae069c36086c32696179c59883cf07e61b5c6e7926704d14d2e0f9808b00ca032c38b879d0e66069c36086c31c820b5427492b1079e4d2659981b50c321b5408581090cc94d1e3bb93458f3a1e0a9a1c0950602037a259c09709654d0603280cb0e2a1e6c37e807f000a10c299fcdb50dae36e299ece2b0dae38b299bc1f3034e022c008842d036a0f3c24b53359c26489e1899226a65b032c38a87190f361e6437e877900fa001c23c532b83421b0c0f48d871ac20e3c203531d860a493a98ac6c12627025c25b4b3d8c621b0c59e530f85e60bf46cd4b3da5062cf2986c0710606037a97bcd57090632e2302c3110c094bce2058b12a5d70194996437783e6022c1bb52e98c6a4bca972c3112595471e27d864a92eb025c36084f3096e10d424a83eb03421b146b98dc309ca12346e891f90e1633040f183071aae10840e68dbb081625d20d3d2b7034d36c636091b71b55369e04a87170f3a1bb438a879b0e861bf404580650d860afc16182c5003a00bc10a82211ae200f400a807b047a01fc07f816d06b6123c2468cef1b62471c6d3471d80ca1c7295bc6c124f713b42d0527589da16bc2ce42d58e321e643a687150f361bf46e8809513a236e41f592ed00ca1b0c16a8301042e4b84161826102da0094017837506f2058c699526986f2480a920d1e9264e37128f4c4dd092d387617882fb1b352cee186928a906301943618dab1b8a025418692688c2b1b042174497a64e371a217c4fb0b410dde08181ad86f2190a0d3c6c1035a10bc0d391871c560ddc30a85e51c220874720849705f21394045806504361c762f384308bcb185404581f3079e179230ac0e32639179672082f90d82461c71584e5012e019406587150f361c242f28deb23f213a48ee8cda8bcb1b048c385e51c8238ac27282f900ca032c38a879b0dfa1c643cc87790e9a0a1472082f91c56139403286790ce21b0c6da86090436179c134883108f60dd41bc80071a6201f40b6816886ef06b42178e410d82069c8c38e2b09ca025c0458dcf13a236d417e85e70e3a0ddc70881f30c291c762178dcf034e03ac92083011bd518562f286c1230e49d471545e58d82461c715848d22b238720d3c42f034e03ac9728dea8bc3179c59d448386024ada0d3c42f1c66069c2418e10892f36d48f491de890706b421781a30d860c14995840286ef022c03286c3012a27441858db50586101c17e821506ea09843a887930e3a032c10ec1e91ad5069e0d6842f1c821384045806503e60bfc06587170f3a1d5c0d392a9043a373a0d3c1ad085e3904270808b03e6019417f80cb0e2e1e743ab8db5034e373c30b83cf04360aca0d3c42f1b6a06b472084e1011607cc03282ff019615cc0d38deb06ee120c06880dd0a0a12e424b45938c2a199224bc4e101961c5c3ce87830c5e18c425080130861120e04a80650d860b0c155821509d610c42f38e2a86ef025417f80cb0e321e643a686c323b20b141608215086209842f285e106ed069e04a87170f3a1bb438a879b0e1210bc04580650d860c0495b82bf0586336c162821500724cec04e8497034e0052217c1ad090610bc974859301c64bdc187924f23bd164e2c981ad090610bc9748e1305f2025c8e881f50116019436080cb0e2a1e6c38492eb23be376493d92f6a3bb0b248ee52eb890610bc181924ea5d31b5c1448e04a4f70b2427491dda61a4cea217c593090606b493d92e9085e038c97b8305266910be0d684830b2649ec97480970d82037425b8435084a0bac8e881f50116019406587190f321de48ee81ad1c26019498a8da3085e3822974c2a307d60c5436b8b2ca4f7120c93d924f266949ee2c981ad24f61b04241918725d24bac8e8808b03ea384c17c806501961c643cc874d0da2068c6d152eb8346382a974c483249f025c360924ea4f706b4241859303ea022c1e786d724f6038c975527b9b72086c17b86c1230e025c8e8806501961c5438b879b0f3a1bf43ab82ad165a) (ReplayFast.packedGroup 6 0x384c8c38e0d24ca4c0c2ef842922c238220b1c1a705463884976887b01161b0436183cf166606d400782ad0592334c0b187751b71058e43d808b034e0f3c0da800301f61b0c360882b00ca478c932807b06ea369c0b6816326351b56368887b0116019424b92ed0212069c36088311c161b546d18dbf00e6461c1558e0d01a2121c06587170f3a1e0c2ef8dc3086120c63688497106236e46d8929890631b4443d808b00ca125c97680cb0e2a1e6c3af897f034e35c44188c4901b203742ef8d7f1b4f1b0436186370c624ab45994d7f890e38b26b8c6d1092e069c6e892b71bed312604a80cb0e2a1e6c3af86c30f0e10c41ba821515420b041628324906302544bf86c318911b4643d808b00ca125c97680cb0e321e643a687170f3a1d5c39987150f361bf44bf8473106235c41e78da30da2384a6b8c6710cf218240d3808b0d821b0c599882d036a06cc598800f01fe072431b82ad1a124bfc16282c900ba337c667c0f3016120c633884970cf211cc30492ed10f625fc0d3808b00ca1b0436188311b4636fc70980950bce311c21882150c5e21d616082c523b120c624b887b0116019497680cb106236e46cb887524ae4a6243ac0dd09d2369c2168dac9063069c08484970ce219e4239860910f6022c03292ed01961c643cc874d1062333c15580d10ce219e42398609034e1b046b885e71afe21d26b8c1a708e6022c03280cb0e2e1e743c187150f361bf436092ff22b238dc2168de0999f11cc36086c31ba2333c2f383f3166120c624b887b0116019497680cb0e2e1e743c1897f0d86035c06e84ed106231261618c49057d20c66e892cd0bc9125e43d8109011613bc24b92d5106247346d148318116019406587170f3a1d5c39984ef12fe069c36086c3079e20b40da81b3001e072415682c505920b1c99c8d70892f21ec24b84ef1062382c59d8dbe906321ec24b84ef12fe022c03282f101961c643cc874d106235cc6cb808b00ca032c38b879d0f0613bc0d3864b0c8a03449758dc38a0a004c8f5487b83e607a46b04497892e042496a897f034e022c03286c10d86032c38b879d0e661d5c43d8da3079e20b40da81b3001e072415682c505920b1c6b8ccbf238635c243dc7190f321d342778065255d125e0d3808b00ca1b042779327265236fc0f980cb10f61c5c246879d1b861ccc3c19159266e192c24b80d11bc3127c6eec4b90a09312610a82c523dd25fe084897f03464a5c4bfc10912fe4adc624497f89de4b9408484ef1bb207cc0d3808b00ca1b043618e1d01961c5c3ce873312fe378492d8b3b24ae36ec95593491bd525fe0848dd903e6069c04593271b764aac4bf81b50366123c24680fb01fe040c0e48de71bba33d468e818700ba14c40a7525b8d82496a956c3ef06514a6636b8db4a3df022c03280cb0e321e643a681a723b609841ba8aa0a39b086c99c4831861a2cec32785df106135fe3178c46989337646f786d71bd525fe045806502124b5406587170f3a1ccc38a879b0dfa0a8c0d386c10d864aac41581b501f6000c081807d02ca347243dc08b1b2e4ab49a048758d82312c31b8c4886674bb498783328c33498417a8d9a843b16fc30e4109834e1b0410e807125520c0c08484db0c32192c43a8e1301f2037c31d887a90eb47440d38e270fc326b44bf461989b60c0c239924f256a48da084c21d06064a6410e8303255201c40d381a10d821b0c08486190806101c2048375071e21d432581a51afe03e492780df012221ec0f186170fc2359c0e68cd49aff355c68c80f902ea040c06f8d7f01220734660487581160194085821f05f2032c38c87990e5613ac43a46198212087418192a900e2069c710864b23de473430c92e6a3df384c07c924f23de037a30cc6c10d861862973d2cd1ba1388627684ef043e1b546fbc6d71c4d1b562758e0a843f13bc2758e2c821713ac6e24109843a0c0c0d386c30212101c1ba821f256a042a10fc109043a0c0c361840706ea069c277810b834a042c084821d06061b0c203838f2552069c04580651a32493c17c8d2d01960b549a287168217022c3608103183618f43214109843a0c0c95481a701160194084864b2622032c38b879d0f06042c6fb808b00ca087495483030212192c98880cb00e2069c36086c3043e18661e7882d1449042610e92a90116019408484ef2622032c30c84ed1c21186638b879d0f0613bc10e92a909da1792084c21d06064aa40d3808b00ca13bc98880cb0e2e1e743c18109021736fc709924f05aa3832084c08b00ca032c38b879d0e66069c36086c3043e0f3c5999301036a1b5c36a8e21021604248ac92b10c32199294cc1f3265547be9338e0ca39b4aa40d386c10b42389e36086c31c56373c7209187079e47bc7194df78e2e1e743c1821d25521b046b2c5a10bcb069c0458e411b9e179416a8e3290eb34ac94c8d6485ab10b4981421f8dae0b5210ec21f043a136c95a8305034a4744270924f246e26b4719421d843e1b0c1828403082a47340d386c1043a21d407c924f256a037c6d681a5012a21ec30b8d9690eb087c0d3821d256a06943618305080610548e686c110ea37dc8c380f91bf6037c04a887b0c2e36f243ac21d043e1b0c1828403082a47340d386c10cf219c423992b5034a18242f38875144b03e406f421d944a13b410e4a25843e)) (q (ReplayFast.packedGroup 6 0x311c04692e890571b0c06e82c310552cee2399237016e35346a48d39167607b469a4b3b8bce023c05b8d3d01d601942188217254634da377c4ef25ca13bc65a84ef0d82168408584ef19322cec049925902121b0436181c7021e34041868e1d00ca338c6cb92a51a2e33bc6da808d02e21bbc8eb4ce3821613bc64c8b3b0126496408486c10d86071c011810f1a020c340188e1d1a96334c2448ce30436023403285df25d6499426f87511a62341c3c9837902e2492a680ce1d0c9e17cc6d58cb519a734ac6698d009a9733c46698d189677387405b86c11a9234e42d080b71a8e2cec69d821b011e34f407581a71a96493499c4c9989de4b942778c9924b232d408581090d821b0c04981c7021e3874325830d036635966d68ce39a5a340c669c37902e2480a65ac0b70d8216840d341b3885a13740478e1d0d821b0c04981c7021e03ec92c806501961c5438b87190f361e743cc86fd0dda1cac3a681b3196a333e68b930b19dd32d636086c30126071c08780fb24b2019410d80150076338c1bc91e283671b043618093038e043c92c8cf11a3206cc6cb4c9989de02dc6a492e5021602dc69e86c10b4202dc69c864b061a34ec10d84dd011e0bc40758065034e4cc2640d2d525ea36ea0d9c1710f29042e05b81c30d821b0c43c810b1a82384c04981c7006206cc30b821fa4a638320d9c10b03660c046df410b90f2042c64092a9060623ec10f4c81821602dc36086c31902326404b9187096e351c01881c69933320443c92ed02161b0464c88fb0b4232d2665c0651a6637446dc81f706f247d45964cb5860202dc0d38c470e5a1b4636b86d08e5b1b043618093038e043c07d9259016e070c032808f09c2185c6cb8cf11a3205c41bc81590e5a1e5c38d80cb01d2355a623c0b7034e1b043618093038e043c07d925900ca37447208b2d011a474439687970e36311c0654c99816e1b0c6a38b3100e6025418082bf0662037a640c10b0d82168443c810b016e1b046408097096e00c48dd9290990321e423992ed021602dc0e1923713a223ec180931f011a4b4c624c6c10d86024c0e380fb24b202dc0d38d331b720de43218c4781d235b247dc6c10d8623ea598c0b7260d042e142810a8e3b023432144839a324bec6ab421f816e070c6a6924f2519042e05b84ed01ba035c0e186c10d86120c10f871d038e00bc161810b0c2e493c2758e228e3b13ac6a3448381ba493c05b81a710f24bb406e80d703861b04361848324b2071c01780fb021e0b0c41580e9263e35b430b8d668907136c06e80d7016e070c3618d4d1a723524946808f09060b0c65a821501c61c72415c4db016e070c032882b011a032c38c87990e562cb430b8dad1a5a2ac46814b2d80ca34cc6848ab11b7120ae26d80dd01ae019403a882b1b2e34640478379019648f464c4b2983ee34cc6968ab78c2e3462558c3791901274605b929091f7024c90681c70046043c47d80de92ff00ec4bac17100f523ee07881e690f7486437e487989de4ad20d9c0b70d821b0c6a08dbf012606ca415c0b70d821b0c6a48dc70367497c0e341a783ee07ec69892591a9502de05b80e901d6356c0d380b701d2385a0d3c0b701d603a46ad828511f6069c05b80eb01c606cc07480e10d8220ac6658e13012247e4706861710f221ec27580df065a10445b5487b9b46384c36086790ce2182470585e7188d20ae05b80e10d861b040d388fb079e20b441581b312ea037c33e867110f525d636186c1166619e433884eb0c122cc431b8b2c91f702dc07580e91ab602dc07180e925ed21ee1968ab70ee920c69118776836713bc95a80b7021303ac93140b7821206cc0d180b70366136c99947e188162c320d9c0b709b61b040d992f10f07168470841b383660f3c36181a70d822ca23bacaa1156106ce05b84db0212069c0d991d1092e185427284e10fc21b4236ac40b15611b4636092508c2b1b0433e86710d8a384c6e88e41012a27442ce85af084235b471e840b03022ac447d85e5875e0e5a24bd25d1bdd06ce05b81631b7e06cc6b984df0c2a373a0d9c4e323d225d46e7416389b64cbc59d9240816f042405b81a3016e042491340b792fe04240d3808b00ca1b0443d816325524bd406587170f3a1ccc3ab8783092e1b442f281b31c26382c8c38e0d24ce185c98184a30022004c25c81b1055e072416282c9199603cc05b41b39c424bd443d808b0d821b0c1e78b33105a06d40d9800f01fe072415682c505920b1c66986d50dae185c71389ad1c451796368849710f6022c032897f0212058c95492f501961c5c3ce87830e2a1e6c38481a70d82179470982d51c1a025c8fc84e923ba332a2f2c6d1092e21ec045806512fe04240b192a925ea032c38b879d0f061d5c39981a70d821b0c1e7882d036a06cc008800f01fe072415682c505920b1c2f286d50dae359236acd0919be365402d8cce8bcb1b0c36081a7079e20b404580d309da13a42f293050dae02c4684805b1b291b460b192a9034e1b447108dc500e24c8a368c6d102c6125c95486c10b424c82368c163255236fc24b8dd110f6022c032897f02124bd406587170f3a1e0c27686d70bc9125e0b1831109de4b2a0b1c87b12fe069c04580650d82125c97680cb0e2a1c5c38c879b0f3a1e6437e875f0e661d5c3c1874d0da21b540b18e0b1b46) (q (ReplayFast.packedGroup 6 0x2cc2062c165018a06ce08581a302160c4c38540c5818a059408581b3034502de08480b70386360c30b921c8367042c36086c30626100c203840906ea10bc0d3c6c10d86024c0e380fb241a072492c8109034e4bec0fc8d6a834f343c0f78d30818b059408480bb018a042c05b80650d8634e469e81a7012a46cc18582c3058a100c20382152459069e08592971661042608581a7021206cc8ef810b034e04240d986c3061e101c1c783750806102495480970d82087c90681c7092e23ec0e480fb09ea120c17c81a4843f069c0858109054e06ca084c10b263a04220d9c1a7012e1b0436181650366071c01884b701ba136c27a8333043d06ce0d38165021602dc69c8d3d05de06cc0d141a7821602dc0e186c10d86069c954830f0806101c2048375071e0c9c98b8279012648340e38109039203ec43c84830c2e0692193c10b034e1b0c1878407071e0e0c20192a90d8a0c9c21186c10d86185404981c701f648340e4810b080e0dd4201840909060be443c81a48c2b02dc5988d3b05da21e469e43278216069c361830f080e0e0c20186c5064e108c24bc6c10d86024c0e380fb241a07240859233061e101c1c7837508061024954807100ca23ec3ad848301a6136c04692150196339c01d91e6864f042c0d382a78d860c3c2038383016e34fa0d3c10b0cfa19c40d3827924b2042494492c5082a0e6a13cc0e9016e34d20d3c10b0d8219f433886c3034e0bac201840708120dd413c809324b248340e3839b039200bc07d84150586186424142798d86042c1758403016e34e41778aa71a79069e0b2810b0346069c26d93330215069e08581a7253e087e36086c30126071c07d802f241a072492c810b00ca100c20382c308120dd43ad8483011a032c38a87190f361e6439d872b0416056468741a782ca042c1f580b71a7a352469c81a709c24cd20d3c0b71a92023c08580650d86032c6938719166234ec3cc83130e9a4a042034165821602dc33e86710d860c142018407082a09e41cd410b816e1b0436181651a82024c0e38031043e02dc0b282a71a821b043618093038e043c67d81710216042495381c3011e069c6d192a91b7e320430b8e13064e4b5c0fc8e1108e713ec972432789b613743028e0a834f02dc0b282a7034e07ac6b041a7821605946ec80b7054e350436086c30126071c0878cfb02e204243ca86fd0f361c54177808f00ca032c26d84df0f05059608580b70d82059423992a9190218540d386c1230e025c24a80b70d860c9c8e78d47038e00c425b84f30da10c9e36080970d86125c05b80651a7a48d46a680eb09ca032c38c87990ef20c9c98a8425086a350c24684788c2b13d497244738d82059405b8473034f486c0d34473821638743608165230e025c24a80b70d8611cc92d8d471b5603ac92c81c7021e334a239c10b02ca1b0404b86c308e6125e0e3803124a511ce70e81b3092a02dc0328d4d1a7a34e493b84e501d60c9c98a84351a8612349a086fb0016098a193c4f313a106ce3609187016e019427a932f262a00c421a91bb1a8634f46a38d391a7600fc24680eb00fe1bf43cd8749255d059605b81c30dde05949548b3124b22ca4377816525522cc436086c30126071c087810b021249649688065036634b46818dc7007605c404691e70196136c8e885a11c6506ce377816525522cc436086c30126071c087810b021249649688065011e06cc06584db09be13848f041b3816e070c9548ab700ca1c543cd86fd0366185c4bf8cf083671c543cd86fd00ca25fc684416583661bbc08580b70d824bb40b29259064e07dc0d391b71a550c9e08586ef03664bb40b286c10d86024c0e3810f021249646b286ef25da042c0d981650126496408486c10d86071c01780fb021e20ac33e8671073e02dc0e1847305460c9c24b84df09c2126c30a4327868a023c36086c30126071c08780fb0212496403280cb0e2a1c643cd87990dfa1cac596872d064e4a9468b897519dd0c9e047806501961c643cc874d0e2a1e6c3af8709058a02dc0e1832723b618b4550843104ce1264002821706f2028468982d919651cb60328d1d19ea2ac46cd44738d821b0c04981c7021e03ec92c872d1995059605b8d4d166234f46a48d471a72023c2708165135a069a0b2c0eb012a02dc0e180650d86032c38a87190f361e6437e874d02ca342c1bc878704c218b410a887482cb03ac05b8165021a33943ca817b1a6905960398095016e01940b292e100f634dc01b803f044200d42198d4282cb01cc0b241b38dde042c05b81c303664aa4598925902122ca496884728c6b102c105447396621b043618093038e043c07d925908e648dc05b81c300ca18d404780cb0e321e643958ab71676185c9858d08967701949858cf0956f2adc699463580ca371c6968d03011a05c490941b3816e06cc0d384ed196906ce08586ef25da2cec36086c30126071c08780fb005e4964084882b0b421bbc976810b1676024c92c81090d821b0c0e380fb021e11cc91b80650c6a032c38c87990e56333c377810b25da2cec92c86350d821b0c04981c701f6042423992370366311c1a282c5189118d633884730cf218240478e370c6a219a624c4730ce219e430480651892476c8ec85e725060fb43c34c479bc64b1c68e808f0c8506ce59d810908e648dc03281b3263e) (ReplayFast.packedGroup 6 0x1cc242448780e6121a3bcc18525711dd634691788ed710ec8b9476180e244f23afc0b719511d6e05b8ca48eaf02dc6504751816e32723a6c0b719191d2605b8c888e7302dc6424733816e31f2398c0b718ed1cb605b8c728e5702dc6374727816e31e238dc0b719291c66189926e8e2f188c367471583020832385d2a100f51be604580ff039606ba377c10d02cf01bc0b346d589a61412369c0eb0f2905a603781688da3189c171461985e203b420583248c2b1d843ab448980e61222302c6bd0ad11786069859e8ae71e4c3b5449d8e721d4224dd0ad06f240320e3c76d0f11042621780850d860c1420a840281971e6c3984085838e37ec0e38df1010a04240e3842f011e068433e867124b20e640e186c5083a1dd424d80cb255209f4640849d190237546af81f700ce03b42058d7b23b5127604792591a1e3474302840b0ae5032e04281c7021210bc14b80ca8527022407382cd008602720e3c0850212071c05b8ca1050e36b41498d8b042e383470e92591a5a019c1bc82610e921e6c3af867d0ce20e7c6f181a103861b1436184211ace03b42058a99064a0aa416283451b8d071e14f85e081971b1421092590cfa19c41cf808f0342070c3ba849b093a49641078e1d0c0a024c36086c3038e03ec08780cb1aaa35446738379042e011c13080150df21d42065c6c10d86024c0e3810f241a07240fb8e1d24b2083c30a80ed0816032c8ed8715058a1e6c1a2873b041605bc67582c719e118561078d9b19ea35dc9638217240e164a302d2591a1e347468981ed01da102c8ed82c5058e0d1468c45e1816e325464682f10bc115ce954806b108234ac2b98ab68bc3496405b8c8d24fe31dc63e81f7081648cc639816f016e496463b8067011e1b0490681c904161d043cb871b0196136c26f85a11951164e07e816f02b1120e04982a688e700c400d846e885f02dc6484109810a0a740844279a4923812107c06700d2345a084c1a10386024c05b86c3194221e4656861719120c041a182c2810b02dc042810918f20a1c69f4109821228a404241098d8a04242108085255209e46f18d671b8e102c1e7820e84f3021408486c508420a2c95480b7191a10bc23984828213021405b85e1010a02dc2c98279010a0a0c05b8cad016e4aa464483cf0c2e1b143618b3f167a0a04139841f021109e60428303238e021405b82790bc30a0c64a45938506328213cc08510f20a0c13c457389f218121e6c09522a502160428d3f016e0a7c63c410b80a6456a042c08502150c9e05b883282cb1a64332410b816e23ca084c6c3079e042a062c2cd01ce476a042c109018a38740f9808b0d8202146d68de31ace102c0768327256238cc2d084db02c90c9e6f18d67081638dc36284210d86371c1e78b130c5e2c52042c109018a1b042b9927b0109059603480950d86037415f82c523b5021608480c502ca09e41938085267d0c9e1e68d6a810b03bc02686c508420c9c0f9808b01da01a470e84e101961c643cc87790e2a1e6c39d86d7081601b42c9808502da08442d1915c8b2713840348e2b085a179c23f432781da01a470e81f3011639048e8857101960c9c36a871906ea1e643a6829304c2085c6ca41658d8a10840f181651ada1b5c6b541658d821b0c20585930dae059466d45938d82390466f8571039a25e22b9c6c11bde1b5c93d8dea84c701a413144b7812a1b1c361921f057d05960e6897912de05944be4483816e1b0c6568c8918fa185c1e792f2818b042406286c7012a0c3436182bf058608841748025058a0a8c0b18e1d03e6022c25b8483016e321463e927f00d2102c8ed44b7816e3234241c0ef24dd031608480c50905125e03680848907371c1e78de30d8a10846b3840b041f1b0c58540c589de042470e81f3011602dc36086c50d8610840628c851b2e366c6aa806d01ee0f3c20580ed104a2c4c586849b0ae2032c6da87150b3a1e6c2d1873b041e08440e581cd02da33bc65f80550109031627786c10b420312199c71b0195031603486c50212108470e81f301161b0c2178483092e0f3c25b83330ae235ac20580ed1626126c06587170f3a1ccc3ab80c5058e36441498e00896f0f346f54497809a026407b806d0d8a108433e86711b76355c96c86d5064e0e7c0c4808489071b1c36182e503c6120c1e78497096e15c46b589cb19b512de36086c3161a273c20582c91971125e36086c31ab633146f581cd0ae225c2241c6c11b7633046ab8dcf039a102c2b88978885f02dc36086c31912323463e9165079e1f821e6c57106670a7c193c67d0ce21b141cb841d0ee9042e30b8726821302dc0858108855b03e427580de82171b0c085809506020b0c0128879053a09e4153c0f923f909e605b8cad0dae32a210fd27d014106ce4b383f112dd05961e685730da6164a085c10b10f2059498341a7865a037a0b2c29d016e1b0433c86710d86321464a8ca1195a0f3c30b8b3322ca26b430485e11939042e05b8c89053236f2084c29d19290316156800f043606d46d685711b6902de361810b021203141878403080e10241ba838f016e05946c381a709e623ea0b2c1b3016f042c06286c3061e101c1c184030d8a108c0b2810b018a1b0c1878407071e0dd42018409255223ec05b81a709f606920b2c10b018a1b0c1878407071e4aa4084923908e6))))) (q (q (q (ReplayFast.packedGroup 6 0xf9a8a9c31f081934ae6958478a2a315c424f4f5585da0bbc7aa514780b6054a89ec617094106be0f88103035d43f6550870ca1d34a7404e4b3d80922cf2806c0950616037a720c0eb00f538f6248852100fa4a4c0964e37823646e2719c067242538b6164821b1b9538ae02f80349c4f171435086849c47034c068864a8c2b0bb419286151b9538862ee86230c4a02e270ec2ed04320b1c1574db9822a05aa278c4f11b71385e1ee830b07fd384634f83a70d7d383604d84c29c1718741f582a307c1382632c86d885bb0b7407880b49bf70aa431790d69bef0fdc1a783e09be3332c2114def8b72173a6f5c55f0b69379e19784229bc70ef41b64de182760db26ecc24906d537560a183b706d9374637186ce82af043c0df415182ae006c0a84dcf8c5e1b6a6e3c08b011e15e26e2c30b0809370e2cb84b09b7f14442994dbb8ab2369a6dcc43b091136d636086ce9b630224046847184720b4a234c469003e11c26d6c0f3016936ae34085dc9b4f144429a4da386920f9a6cdc5110a71365e044808d05a136561a483709b2302bc0f34d8b876e0dca6c3c4610a71360e34891c09aff0cec1f8837e9af711842ee461f8c5e187a6bbc4470a6535ce0dd85848af316342bc457b8116023c2bd4d718d221a9a2d6c2090b5935b60a385389ad7170c2e080349acf14442c14d6582920dc2168c31f05a1358609481d89abf09441b54d5b8782108a6abc68b0d9d355611082bc9aa3023c04484be9a970ed43ba4d43811e023469f4d41865e10720ebc08b0112081c0eb4d3f8b7618822bdc50f0af51df6034877d24e247cc93c800b04c534f604784e10f0134de8c780df0122078a69ac059016534ce23d887b00fd34c6033884122fa057a696c04100ce03942b98593245e1c222b9c1d101390fd6178840b0dee15cc1fa4d2b90f601f2693cd2321de12448744d23891a123c8754d1d809a02ca68cc62709b1345e2be8782995b0274656820c9a27046c1a481be9a1f102c0f6870a9a170ebc0b54d0983ee0de40ac4d0781ba1412681c5af0c0313b42cf45fb8bf618043424d018ada168267dc5c90d092c361828336887f10fc21e86848937126c87e482b85ba2c323b4c769105533d60c692bc99e3085c97091ff04c133be1a3836a99d701bc06f4ce7a53a027a283c5a30a0d3396917921699c716e42e84cdf81c6336e01c807a99a70be493c4ccf880610141a783e699970c141534cc5829e055c088836a997f04340b5471980de1c6265cd2bd196b00c42404cb3841a027c656d26b0e7932a621c846e994b00e40e6870a994313ec59d4c9d89ee122264cc31322e1325627b848699231c943864c8d91120832644c43309ee1202388c0ed03a201043884c8589d631da3cec79d0df91c4616487109903056c8bd801498fb13ac2814c7981a2100a63bc433090131ce019846c98df0d041ea4c498b4a0834691815a988f1e0490b4b3f805e096259ec52102592cee189864c9667040c0ad4b3187960ffa596c74f22f6057a594d17504b12c56346868707912c4e8e5812a961b135405a4ab7805e045c1b6825895630f2c20483fe954f0014550c87700f52a660f481cb00761c2a3ced22f0f3928a607984d3016927462ed89cf886611ba4e5c0f301611c4604e8711055d10e621c84370d09209603d9201104926b6189840492ff0cec1ae497985de25d60738043059a259a4b8c50f089e148a1ceccbd07a10e561ca8677073925be133926d08f5259e0449246818b0224062421f8112087a218c06908611e1e034878691f7039494345ef80e617ba37dc06b0df523ce0f5922090f30bc49674875811e4c0a16ac08f05a90dde17d83769083137c91248338d8646222c9c1eb0b250ab603982ac82c70a8c0b1479d83d64c223cdc1eb25bd1e66044933a8f2f0bd48c0478f816e459203fc06500fd01ee032807a80fb019403e41af811606ba130c06904c1028604480a0855f023415741b1811606c20dac08b036911f6035847c88f701ac23d409d81120272250c08f094111e6035847888ff01ac23f426580d20992134c06904d1099e034826682bf019c0af415b80ce056a0aec06702b905660338158893f023c24f44a3811e128a04fc089013d0ace04682b2894b023c25242b1811a0ac2378c7990de11e363cc878c8e8f1e643a347258f321c923c0c79b25f11ba63cd86e88ee71e6c3c0476d8eda1dca3b7c7970f1d1d063cb87408ddb1e7437647458f3a1dba37ac79d0e89005637a80148de31bc400a46ed8dda0052374c6e900291c2e07480650e1520ae1e781f305ee0fd21e8c06907a12096081806724211be60f486f88dd74a7c375450b812a142a3f0c09523191e5603991568f2703dc8ae44af812e12ba05cc091017102d604880b486df1a341b743718d1a0dc2258c097096112d604b84b484ef01c413b42c3812a0b0a15dc09505750af604a82bc857f025415f4789812a4542160c09505810f8e36183e28a6b1a2c29a45858d8216122c3c6c10b0d162636085888b071b042c1416b80de05aa059c091016502c604880b08bbb1a242ee453b8d1614ea29bc68b0a6d14ce34585328a731a2c29c436d8d1a0db21b9c68d06e50dae346836a8d7f1a1c35f43e98d860fa21f2c6c307c90f8636183e08f07024c8a341c1812607020dfc093037d071604981c4890b) (ReplayFast.packedGroup 6 0x13442824107a50233f40368e1b0b5e16cc7708ea300da041c14d8ed4820f01bc0368e8703d603b406d80cf0a0a064c036875f194e041c77986cf097201b40388ec305de01cc77c80d900c600947c4862709aa3bf415e8e5d09ba3b2c0228fdd8592087a083c531020e14c49584fd98046005c3468fd89fb7481c01180171aae054a7ecc68b02a5042606d806d004e4c540844e29858e1fe270dd28119fa386c2468e290ab6156429e807300de16bc810907d02ea4b527c4c0db019e39ce26385049c53123405b80db019e01cc03785af0b664444810907d1c52064c0ba87b90d9e114c28286230f89386e9408cfd0b5e39cc29e85b31c36156c2ac92d49c3702dc06d80d9019e008c00b80251fb2386c884819302a61b3c1b4850509aa189c84d8f890f5e0af414d82cd059643227ecc0b7004e005c237846b0e2f1a2438b4e73816e009c00b8e730a6211bc23586890c463e6e2d986ce9ce701bc2d7901b02ea41da67ec06d00e633f47378fdd00de3e6c94085af1fb6065c0bc87bc99fb4a04739848d091e33f4037806d0b5e3e747dc819702ea1ef267eccfd00da1cb47ef8fd90b664bce97792f189a21b3a977c0db019e1412739ce7300da01bc72f8e6b1cc64ba473892ed8d7a452443752eb8bce0bf493c927108fe0044321837b0d4d4ba60bb87bc9ce701b4739806f032e16bc94045e98b464a022f1c2cd043d041e0118017240e054a082c2ef00c64acc93b86ed0bd2178c08281070cc923ee04588faa5cf0bec9344cfd804e005c345868908de33f2972c03923ad4b7e804817520c14b66807817520cd40c687e809e992307446484f399e7240c40e78f4a9e7307440e58f38a5ab1ab43e452d380e601bc7f481711f6d4b462bf859ca59f184c14d82950bbe3b3c75692cd842e49da963c1930a6215aa744c42d093d398628785229c8f391c7318e43039a3982723ce471c92073c7444e4783a2072c72352b98472174a648c09f192204b2699c013000a34ca95bc4530a514ad60378194a54301bc03692a0a563009c00b85d708dd4abe31286cea55b049c29452ab82ea41ea12fd2e10dfa097c3c050499fea3acc0ba9048a54f1a5c31886d8a54b3b7c0bb8e7ca5434a649508e6b00de01b4951c16f1cf94a860379299253f01b474b5299a53205d40bd8f96a5333ec40b88fe2965b2cb4134529382ea41a2948d1110bce446a946c3f123311f460dd81e08f671f443d9528980e601bc036900b1db64a1e0ba9062a50718941298dab9b560daa940c0db24fb033c284527785de10c237dc6fb04c549b633f86830461499e213848b08f1499610b926385fa098a92fc53302a5497602680ef092d14de00f8027005a00cc8a18536a4b745dc244525389f21222327c0d301a2193a928c2f301ce49e2927c57d237149362b881b4a49707c4081815ea48f019c0fc86f6a483110c342523d819e033421a805d006948e62bf916894d30bd41344989823205aa4afc1e3119b079c08791b890274af41cf47db8fb6204c45481271311204e091812912411f6e466895f024a29a23d9c7a90f7204a43d947d190261f4409387da902704940918812a46f1b0c36752358d3e0ec435f522d88a6489e2dd85cca44b0e948d352218aea197c30d451f8cbe147c2e8521f83c6078402a80b4a05316e42e65025869a04dc1b845758b1a15d27d7c627015e0b927d1c3f1081d3e8620e8f9f862e194a7aed10b1dc612348894f479d7642a424690aa9e8742848568617216520a641483d290d7024404a862504a60b9a414c091012a0cbc3fdc24905c11f1e124837287a720a43e387fb07e60f4c154886a87a70d041e94f2f86820fcc8ec4ca5859a3d72411c1e91949208606b80cd0a111f1e41088230dc61f1c06a8407083d208640e882090e70fcc6fd480b88aa17323eacfb11f4a073478747c7878621cc3e387d50ff60cbc048809505c208cc1da86a90d2a472c405481d8d2a1aa2406c33b06bd1f7e048809303c91f1e3e387d5903a0f041da87b7101a0cec8f787d502460d7a3e3d1ef0f8e1f7a78fc23923951f1e01483c100320ed40a691eb0122024c7a182a91e8e3e7c7d08f1f1e5e05bc3e34f4787820ed40148019029a3d0c06a8091079e101c7a34fa185920b2c0e89029051a40927cfc09101263c0c16482cb1f460a347cf4f43812a3e847a181cd039e3eba7a1cfa10122025478581cb1e8548762a191e8a437047c0f25027812e024c813521782520d7a90ac1e52427047c1af52118b760aa424c8620a04f14442c445ed8bda1a127d0c091012a024c798902703a23e8240fc3f307de207a900c3412401479e2dd85cea2ab0924173502d8122024c7d3cf471f4d3ece287858d22a93d1e8f38fb3039e3d1a7d3cfa72059481e34686cea40306a41ea51f58b1a15da8f7c0910126078a8f5c02902d547a628785249f4f3e9c0e88f34a3cf072c0e68f10a3c7073c7a6482d8b1a20b28f0d20102b1477e02c80b4a3bb18dc8df51d985520f4a116c22d045e1a128e8c685045e0f9a252c4dd085a11fc9a384a4a39f01a410b86e8a39b138421685e708fd471e04784df0f01470e17d81fb24f146de07380ed1c91463610b823ca31304fc1b9518181e20b5c05a517d87ba06fa8bcc4f9090d45ce2758504a2e3014424b516588a6174a8adc5bb0ba1455e80680df0126)) (q (ReplayFast.packedGroup 6 0xbbc07580630f4249e403b9271020a11fc007825d0c851e9610b82608ebf0aa489f472d8c620fc48df45e999fa01b42178e1b05563e6c9404475891a441a1bdd27708ea0412155c75f020e036c067806f00c61cb42f4928106f6123424787af0556401480c80eb052a3fd42828feb007a12e426981ef1c923cb2155c10706f61d7c39685e92502123424787af091e123406d80cf0a0a21b41558d230f4a05d483a47af81b6033c03887af21750dee3af872d0bd24a0406d80cf00e601c41bd90bd09221ebc85c437b820e1d7c39685e901b6033c039806f00c60dec80f9003092203ac1779017052a14147f98fe9098a00f40c081ef203a01ec8e386fc86f71d7c39685e92502036c067807306f6349c3d7c505055621b21bdc72d00e60dec0bc92aa86f70bbc39680eb020e07e42f4920306f61ef41e386a910dd1e96271806303f21e943d0c0eb05de1e0471986fd000601ea2f4c5e90e5b01bc03687a125021d7c083858b00e601bc036872d1da63bdc74284e303f21ebc36585b48f5f01b4651875b10da1e940388ec100de3a140398ef700c61b3c8b186b910763a84437832308164bac8da472d820e1cb43af858b00e601b43e48ed10b6a0364039806d0d721b94437883b1d3a154420587af0f791f2606780db0a0a162c038806f00da005c271848b0f4a21b41558ecf0b6a1b2c35c86e510de20ec7618e9b0a8a0c8c42a82950a660ba47408ebd03d64ba4967813d0cfe3882155c0db01b201b470d8cfd052a134c17487f90f921b3c1558b790e991f26372914110751cb63af810701b6033c039807100de01b4031872d1cd239bc7358c711cbe399c73884e303f20bbc2458e6d19fa1f2441d850510da12e42698323063e390c10f8295008639923e4c0db019e458c284475f80de01b414d87a10bd301cc037806d0bd2443c8058179033a1ef22f4c06f00da123c0ce92d90f79041e94081070ebe17a466d848d091e39543e480b725e60a6c8834cdb8ebe17a4940810719b53a4610d84309cbb08e41b14cdb891a123c72a87c919b5395670d8e1899b7123c24680b701b60364067807100de018c01286cf19fa406485d8d231f1203ac17790750a0a44d40f584b90c4e135426e82bd1f0e397486d4c6585ea31922f4c75f020e01bc0398cdb203e41ec0ba80e9221e17a472a9131007e01ec0378073203e41ec0f5817501d201c485e80d90e061d041088409053643bc3cd840b06ea10148914e5599b6111c2494cdb820e01bc0368cdb033a4a243de4cfd81b6033c67e4cdb8ebe124494081070f9217a40398e5520e2336c14d8d2699b701cc037901703d605d40748e1500e242e406780db0a0a02dc3cd837506f24474748840904221b3c39f84d510ee336c7c24e9180e601c485c82ef1c2a033c06d8505097202dc06c8063004a26b489986cf1f12189c26a912f057a3e1427090d91cbb00e47ee4e55819e036c2829281020e1d7c3e480b71c364bc2423c0eb00e601c48418f59007a0b3487e87988fd300e441247c980e61f2442387e90b620a6c8784847891e16c488b829b21e51f2606d80cf00e201bc03180eb0f92123424788470b62445c89b9023052a141484f907f0972134c01e81eb1c923e4a423c5b121811f2603980710fd21f242d890be8fd316c488847c98fd20bbc42380eb00e61f2414a909c8f9305e43e487ed83ee49a23e4c6e10dca036403987ed080a46a41d787c88fd30bbc42380eb0dc21b9406c80730fd2395483d817919e20dd41bc84050fd9395617788f322921e9a423c07300de16c481047e985de03ac37086e5018e395442387e89cab1b9406c80731caa41ec0bc926919e21fb41ba84049cab01cc0378fe8908f0bbc07586e501b201cc037840b0fda10141ba879b19e2060480f47ed8b6244923f4d149108d1ebe77383af08091d7e083806f00da1d7c3d0ce7d1dbe3a5c0ce92e88ebf4bbc94081070ebe1fb4037806d0f420a5472e87af1d0a3a847598ef103d6012c14d8ed301da1fa48b34e4985de085c166821f014211dc3868cbd04c51fa6038806d1d820bbc0398ef70972036403180251f12189c26a8efb057a396c26e8e488f5f4a04083875f0f42397414a85b10fda0364039806f00da009472a8e831d3a05dc14d8ed10d9e189c26a82bd1cae3b2c3d783bb0fd13956037806d09163a0474d81eb05363b3c076916700da01c475e82ef1d5a12e406c8063004a3e2431384d51dde0af472a84dd1d96010c10f4e5d80e601b46518c9b0916325a724cecb043d1fb606d92568f43386c26884d3098a12e494081070ebe16c42f482950fda48dc3d09167021301b4084874c8f43102418b82e91cba01b48db80d900e601bc031802505761e847248e591daa3abc73b8eb31d223ac40f58eb709ba483a76ac043248a028275bc17703d6084272cc07100da0bbc1768eb69c9301b48db807300e201bc0318e571c9239647228f5503d613748ed4e5d81b201b401282c505763b2c72582c71c9d1fb670d84d1098a4a04083875f1cba459a3f4c7e9075e20343f64ecb85920b347534ec390da20ec18f87f89cbb036436184030109386e01380170d161a24237475f81b6033c039806d1dfe3b8477c848b1de60a543af86cb0dca0a6c41d850510da3b54269831f05d21fe23afc06d00e63be477f848b1de61d7c65392f299fb) (q (ReplayFast.packedGroup 6 0x1ab2646c86f078e1ef2550c079154205cc08f806f00da0dea550c079023e01bc0368aa106f52de60768e32954301b403c816f1d4121b603c811f254201b40378079023e06543de485d81b6033c36a4847a236445430b90ce8fdb07ac07e815a8f8b07e40ad47a7898a45643a3cda708d50f26166821705de25d43d184090e1a1d1c65e918d04c20d6c1ba83c88f470b3404e415983f20562369c2ef01d61fb22f4c29506e1124e18f8412802f01cc2499063002e0a6c82b444983ee4b9a00bc07900e601bc2498fe901fa01c48279063023e17a496980230da60bbc37e8755245e342483684490392005c7a58f3922fa06fc82983cb1c59005e03c85e9092601cc8318449039201bc7f480fd023e4b4c038904f0da61bf49178d090e0a1d9c17780eb019e005c05882c5081e0c92224c07300de3fa407e811f25a601c482786d30dfa1bfc8f6926b01d600ec096851d0f4e41c42278449013e3d2c14a9047239e023c3d184c920f11e9e0398027002e11ac25c84d3013e3d2a0ffc1ff06491d460f5866d81d21e9a249c66d03d601bc03981ef204234a42f4807902f601b43a8811f2502459c2d78493032e1aec3d4c1e70f5119b606d80cf0a1217a403c817b01d200ec33687b395421cfa336c5a30bd201e40bd80e9041a124e03980790bd219b40e8806f1e5603f40388f591ee205ec074803b023e1ecc67e8f8509223e3435e8f89052a3e2c03d8f51092610a48e786fc8f6701bc0398cd100da1d4436785b306f519b60e581c902f601cc0368751023e033c0378023002e02cc2698847038219b470a87f906f519b6067801701661324039806d0ea212443d9866d1c4a1ee62d785828f67033c00b80b309aa132426980b1023e01bc03691670ff2160c0cb853b0d061ecc3dc837108a6094c3e2484780e601b43a88d45207e1fe424890408bd301cc036875100f201bc64d8e8301fa17a477b8e9d02de07ac0ad923f0e7e4a0442e80e5108d21762d1806d00e601bc74181eb02de326c3a8820d03a2211e3fc8e568f1f0744072809e8bd301b4039806f1d0605cc29e811f06f7065c3de42ab8082073c096428d8e4a1cd2084c1d11965041e02080e51921041633f853880f3036c93e80790556041c039806d020a04241468e9d00da0dec14d8e9486f71af42d9878f06f6018e36782ef00da097427180630d76211c7c491b70bbe3a7c3be8840851b042403c929e8213041403c85e90556041c039806d03de04242178c8f1db63b642718427051a21743fc8e5290bb1c4c06d80cf00da018c011808901ca011438f82fb05ea141476b8ec70972027c0e481cd22fa3a2a146c06d00e63b6c27180db01b21dfc23f85df0bce19347714109820a01e42f482ab020e0dec084807300da3bb442e8e57008a03943a881ef0b660a34367485d80da01cc3a887f98b661aec367428d81b60364067807300da018c01285050972189c26382bd1dea3b2426f82f5043e0b241658ed1051a3aba35dc0db019e1354282410980f21aec06d80d9019e01b401282950536141431384d5057a04247288e4f1c52392a35dc07905560dec083878f0d9e1aec3d7478f8b16036c036802700461b0498a91bb0f1e21721bdc06d0046005c346868b18e2064c0a9410985561af407280890bd201e4082810703de178c271806d02120a5414d8ead1d9e085c021837a8213041c1558079020a0a54072808903de138c06d80d9019e01b4012829b0ff2322c0848ea90b66085c3678505108e189c2ef82bd08620bd476247f9884e039404484e303de036c06c806d00c60bbc38f877f08fe177c2f3884705d21fe4166864d1d69211e06d80cf0a0a188c30945e381b6033c037806d00c63a04722804501ca141414a829b097239dc7248e7a820b01e42f482ab020e01cc038806f00da3afc75d8e791d7a138c0fc85b31d2601b40388c830e72036c06c80cf00c600943678505052a0a6c25c862709aa3a9475c82bd1c9a012c0768e590bc501e615580db019e01cc038806f016e01e408290ab1f7e3fec6d481930c0a16cc82781750d9e141414a829b0972135442390a4820b01e405b82ab00e6041494085b310da37d4367486d8b6602dc039886d19fe1b3a436c0b703263f6a42ac3790f351e9e0ba8c8d00f5041603c81050f4e086c10b80db01b2033c03980250a0a0a5431382bd210d0416082803f00f2041c06d80d9019e01cc0378063004a402c7c481f90a0a443494490630c4e023c26f80e9057a432c17a91d690771bf403d47a785561af4082803f00f214f408380db01b2033c039806f004a0a5414d8f890a0a12e4313862309aa0af430984930bbe1e9c8019057218a43b40fc80e905ea137c21847a780e601bc07582ef04c61d2c91591f324d61bf403d87a71fe61e8479547a7a48e05d426f90788f430b3405044938d5a1e9a082c079055614f424940798bd201bc24687a125be1e8424685e900de01e47cc81751f6901e615592810b664bbc3d0807900ee05b424680b70bd2041c7ec883b0d9e12342f487a102ea01c4826810703f2138c7c49073011e10b414d810520a920ee25c807100de018c7fc8fe703de3f6c26a8f29052a0a6c7f88e4920011e8615580db019e142429e87bd0abe1e823e4c3750f0d17a615592ed0bd11ebe29e87a18d5a21ba12ec06f00da07bc0fc8e74820b) (ReplayFast.packedGroup 6 0x163461442758cfe19d413a50c1869e430408783e6a39f0f9c1f1830b0579470e331913084eb09d430451b787d60f92898c361226217428dac4470a71463609181d8a27f14442998da7086a44de02e846ca26b047c4065133888e456a898c447023e14e2897c23323cd445607692cca21b017c02d8538a1fb0fc420650f38d0e1b0c1a7869f0d093b2e76582bca1e310141f050efa28a08e44e250ed8a1e307a874c4551cc12f365e88eef1799436e2dd807913853b2e2e18ecaa1b3113c29f8e60a0af09cc82b451f8a3e1992867ca111dde2862865cc431dde3142864c50f0a7e1492862c1a107c943061a781c107cd42fe1a78df707ee1a7c1d6850b072d42e68388e56a14b1a7c1d68396a13f06ec2c2867f0d0620cc2ee84cd03c54276350839aa13715145c95087861a0f82841c2730bc941fe11c835c99c708e4671507d80ae02e283cc23923cd41de11c897e8983115469f84c10596351283ac441248141ce2df86370c3541c67328ece9ff308e47fc506d869e0fdc1f150578d42350a524c6371491415607980b2a0a716ec405444388861722827c4951a7d2b264068ac8a09b13a42584f418466174a79fce830a4d3cd679a8f410dae3cfa7acc6e31eb1411e3048612a08313a4284503f8d3a1822819c6b70d9d40862749312915b081c4564d6d88c635b280fc3a907294076087814ca0371a2c6da5017a372078a801c02f00620b0c06e9312a003047c12d4ffb8062007c0a94c418c6e31027fcc33b06c13fd61f586dc86f71a1c1bd4f89952e3e245454ff38d323fc61f886da9fd3111c9134fe78342078a7efc5451ae13f7627a830d058600cc9894fdb8a8a2e627ecc54118493efe1f586da9f3304540e04a3787e228da7c6d145146d3e2e7778c4c9f1335345424f859dde312a7adc6bd1d2d3d567aa8c0e9eb31a1c91b4f558c6230225dac62f0c6e2ed27a8c3c5083d314e317863718a53d2e317863718153cf62c68be09d3b150c74e4f2b8c5e18dc5484f298a962e2277ec129024e227a77bc05f08dd3bce2c6928c9ddf143c2ba4eed8b1a466276ac50f23e93b4670d819c9ba31a1c6e84ecf8376078a765c2210bb93b2619782e89d8f12043044ec39a4a2eda75fc62f23693af68a48c3a9d73119412a85dc936726cc0948c129d6f18c48df4eb59a4e24b2759c5411ae13ac629f854117713abe229915a9d5b081c0ea4ea5844e0c241614ea3821e055274fc53f0a822e7274ec53f12113a6e09485289d2b349c48e4e9386620ba2743c5251d07198c1af4e818a7e150452c4cad81ca32b2624c1ef18912ade0868ab692cf039c4b3410981da042273cc08924a139de22890289c8b01a48e1471581d21c52698c1f91a611c4617687109a3b024468e42ab81fe0aaa3d0c0430f41353631792209a9307d49264d47807a463269dc0f922e515ce0208572953305ec54c487981da21e243ac4e110e90b5626e82d4908301ac420478f80821e3a415c0f31055164e03385928f33038c3cc4d3981161b040478d49230e351c0468d3b255234e49978d4d0cf219c47224e6f86920f82736c13b24491e2618487889ccb393473280b49cd3015c12c4e67896612c428884350a71399600e801f057a03742584e598376161a72bc1bb1cab161434183e69c9b034406982bd006612c2724c4fb061a037a722c5e70c12219a400c8011021390611c85ce900335444004885823e0d8a429c1bb10d92006047808d1002188c428c8510c3e214a400c801110e22146d8c08f011a187a400cdb11002189c7204d43869e0e5a400cd431001205e36588169c83350c42848119aa2204240cc5590d7d205e29986750d7d204640886231032350c40b4d2ba65a00040068d2a9c5b05d49734e298d060e6a710c34907c5386e0b48cbf033d36a616386189a6713d418686488df734cc37d4a69843629a26a2c45522b5228645188a10a8a22c2646cc8d23c640ca694d2991dbd349e94c8e7d253205dc74b4bd99bde173c2dd8bd89a4b18c43178bb297b7303422a8bda8f5f00e43d7411d823a493a68ec06d01de326267ed20502b92a860c5925c90df03bc68e486d8a22161242ec5c700691fe61f384068f7b17cc929450b844e142a3d7c0e321d201ea3d4c11d0b0246e23d1c4f325a11aee08a920a8c8f00ec72046458c8a037432346058c621b6a2f1c6f50e95097602c80b0819f014c24b407986761992031c5e724c5005e0678063002e01e4037825d091e123480c806d10ba3cb408f81971fd607440bd87a884bb01bc0368731023e31d4742848b1d0233f4940825d10de0dee37086ce84bb01bc0368e850aa20dea067c0cf250104260e887a2819f018c00b807904ba12342f1803b0b5e16cc2d1806f00da1cc406d80cf0d9e1fe467e8fe720363ca4074817b03de377408445e380de386c692425d80de01b4031873110da005c63a8f9b0b5e01bc0368e8704ba39d40388e7919fa1aec2f1406380f2018c0b887bc80c71ebc550807910da005c3de816f0c0a1af42b3868b0d7a349c038806d0b6616bc751829b1d26018c74a47bd8f5e1ef2693c06d0e65009e06d8027099612c2691c57f03812de60f58b789a131a2c343856099ff3e6c2844cdb86ea385a3d7caa12502157c3d78aa0992302240478f5a991b07440e58f3c954301e4550817110da32345508017091e)))) (q (q (ReplayFast.packedGroup 6 0x1b9c564419b812600ac8e740db8986066c12180db07573a7c9098bec81b7066c06d803115921b9c31185c10bba007c14a827f052e130c0a98561006249f40b38d291ae224da06dc24303362b2437386230986408404880ab014a497476580db1bee47ec8a7802f07c2054c0b3841707563a7c74a43ab8c46408404880ab014a036c8fd8ecb229e2b2437383e1082e130c1d5861b0d1e066c6fb802f02ce054c92e85611a521a9c49b424383362b2437384c30c46090c018801f0b82054c2ee829505220a5c75a527d87ee3afe95e83949d6b00c42b092bd08360fac75a8d291d7d090e3119021012202ac05280db048647ea06dc0db0a11090e2e182430bb93afe4a089431d7e24fa765cecb01b20ae48fd43ab8cfe1a0c28d85dd036e20ca0cdcac90dce130c2b08623033617042ee829505220a5c20d819f033a0fdc65f419b95921b9c26185610c46408404880ab014a0eac28480db01ba47ec8a78ecb005e170c1f083e702d6177420b81dd052e066a931c61b24af1834351484d802e2132261c4c3241f118428050c594a2152c53f4f898b7e18b430e4bc1a41e14ca261d0b909852a4e528854d1195130e30884c294c3163453945d994c22a0c4c68a928987176409e84c30d06431252ec0d90579130e2ec8149027a495c2618f8924c629742a788ca8bb314ec2ec856894bb2a0452e8a87179a2a222ecd2570a7219fc341919d178214ec29e84c30bb20dc4931c6ad1f132a545428a6309323e225e0c6890d861b3c2ee86e703ce015c1d580b51b72034407781951d962f0292bcac90dce495c93190c50c4619fc34185131af620cc0ee9020a4c715a429d52578c4604f429c81e10cfe35ec14b83ab1b720a540ca4bc1882e0f821d5c3ab1781490605a81e6a4430f8c1f28095229d486e049809507c9484e2a7854b121147ee8a78035236f06dc8e75157925a15445c944bd897a30fa8a7c35506ae00d2867d0cf0d4d408681084d8a29713640798508a19f1a5457050cb825a47ec10650c58ad214ca261c4c32173144442981bb1f171624279859e9d0710d4258498d893215d230dc6890d860d542e18684897b2f4c24c84bc8987263430d84c31d06395c60e4e838b1a15d424c8f8b08c22f222d6c54d0b59130e4c6861b1836111c2c690b9098602640f181e70342047c7418576a17311845e350839ae2152c5c84e0b8b7e18dc70591be931b26347fccc1d1cae306a4c6c98d0c353e2e31786d90dbe19647c2c65b07d618742bb8eef854643124c6c58d131a15dc0d085a70a7a0784299811f0d060d7c1f1865d1fe92636286866313193b1e24c90729d5b1a848414d4387ee0d3c1cf8d4307564af230dcead1849132e3178499229e132c30d82a307d6197c1f281a122953ab66138e578c5e19425e6c4990c3e0a8c1f083eb09952f066fb83f71d960c0420d4ba18c6219425a5cff315a12b263448623246d26ae1f58956933345245ff4621858e194a2bac58d0af215d40d0865f0cb6188436e82a3236d26369098538930b034495f49578d3e0d3c1f083e30a1606dc91046558aba3ab2265c62f0c36196436d44bf867611061b082d30132486a0edc4cb17d2255c25f84411ae6076c24a8655219611545e6495792ae06ec72b84a90b0a1a0c1f191cf061600948c7915692af125426581db184a2fa432a90cb08a63bbc5d0465583b6125486784952572432a305c69d0376395c25584a90b0a142c992867f1d8d12fe85c84b483b726142658495184a3e144c68c391d6612540ed89990252195485f8ac9097e281a0edc4950c1604a40ed89dd097e2d2a0edc20703b6281c04d8bc68cab28ac25f8bdc8c17255c4be89b1063e1954318860b135526364fc8bc1131a12fe04d84be9f0b188c8a486c31f0a374461d4f85a29230e461d860b16ca30cc5038d778c6226be18f8652930b26144d3ce5720e2188c84f4985899630948a48495130a269c7c5860b135d269e608860b134d26be4d38eef1835269e5f89263181126167c28c0e929b08e46f744cba4ae214c288858503421a2c24a9149129a30944d78447099618a44c284bd1aee2f724c2c4bd1309132e223868b0996269c9208d779ff235da4d3c9572572269a7fcc6e3246d26be92b85110a6614e408f8c25129a45242c281a1135e49f46bb855d217e281c0ea8205128e3fe4472527d9456397463049afa4ae214c4cc494d892a25342238461097a2f1a4a6d2570a22214c2c2914924fa14442998539023e06844a6899903b2281c2888539023e195c1668362929b31ac4d7855d03aa08144a6527d8c22315292bd27d088e495c24a92812512284495c8c42a51315d432f8c2d140e08e42e85281888e286495c8c50a4fb309493e8533183614f42c685a6a4fb125460d850d0ae9495e92b8461086a12d2934c4e90965498e2c692a6a4af309460d92570a72047c24a8e830ae9495e2899020a4a32844621907715dd0fa61c783e8a49f0154058524d8b1a1b72756c13d0a7535de756851116e649344ee82391aed493608f81231b4e157447f4d7783aa0d84102866111fe17442ae8d769d5b3ab408f81231b4e15744995247a0ee2c0a922c54b1731490663092b9145548962c68c16a4430e7c6a183b3257944c611c9130a41f14e409e85689de7278477989c8a4172bcc83b8a14a3eb1a842e38684a3c7) (q (ReplayFast.packedGroup 6 0x76c305928d15be1a7c1d3836b06da271609989b5a57a17a613f839a8af326bc5be89b505a20efc4d78b4d093217a45a8814903c206842bc45e98bd243a24dac1db16da26be0ed89af138a26d24ebc58d07c20f9c1f581a10dba196c2bb49c5a28226ac50349b583b626bc4da89fe935f2d744d58b64882716347048412935716342dd862f0dbe3e1436c45438a86049c74344138b1a1b7c76a861d07d63bba1aad13b0c2e26ba168c2d10342076c1aa89ab0826182c60e8ed50aee2fac2868ba6937b111c2e84413882626d42c68ed50aee143432d8ba70db218bc5f449b5983618bc4d749ab94722d742bb8ed50a1a2e9c5a8435583b60d544eb8a09082728bc503862f251a1b7c4d589be86ab0b440d081db06aa104c305928d183a15dc574865b1fea255a305c58d1839104e305928d082615dc32d86dd0db20fac317895715cd104e18f84131255182e18f841314b10d565b38a3916ba15dc5b2865b1d010b461aa80db1406036c0ed83550c1648945b082d107ca26d436e83f115f50b465b08687069e1a7c1f38b85054604f40f2809905a230ba4dad22507ca1b741f886d90c5e2bf21f2c69915c50d5630581db0d0e2a4c0ed859b0c160d544da83eb07c60f9419c82a3137a0fc479589c5138e18bc5df49bd94723cac4de89df22de27724dac1db0b36182c4da81db145e1b7434c89be945f16344ff49b586aa08e444281e086ab0efc3438355069e1a7c5c286551fd229ea1aac3bf14c23f641f583e307ca0d5415e8301061a28bc4da8a36945f292c517916f14993f661df8a3314c21b72519c69914653cae11c8440974f04f45c1c55d0a692a4e1a7869f233a2e1252cc58d125528e62c68b5c936b0fc44da8a591471182e30591ef069e26145ff4a598c5e0c7c87b460b8c160f8c1f580db174d182e8e78a5903c61a1c305802f03c200744198a931706497c26b86af246d2a4e52c86870d66182a52cc1db0b3607848e78033005e146c0a4852d0c1e2a4c1f183eb07ce0a8c0f1809908e22962549c6451526298453d8f2b227129665048eb71409076e0ed85e1837635cc34185e08c171b0c8e891ce83b718040dd8fd90d06144452c83bf07ce0a8c28680db0b0e125430581e1023e076c95892ab20e614fc5ca52b18376413e8278586a5571494839d0731801076e0ed8a7a94b306ec7ec8683239e007441985190a222e0c52c5071837641c42c34d7383763e2c6b952a18d0619d43658fdf07661afa8dec4ab229d436609c80ab03c93f7e0dd8dc49fb306ec2c48d730952167a7d9c1bb06923712758c4cf03c539966b6845b229d30fe11c8bef86ba2f4e33085ce97a305246f14bbf8b7618725d3cb611406454c6174abf8066146a52bcfe90ca927a655f89e920ee295a5d2c4531cc12e7e093880c970b1b0c8e783e7005e2e125c6c43f09112e16019851b04592e0e1de8774969f0d241dc8b4e92e307840f184cb80aa054a20bd2a11711036e26580db03760d24419877512e22b2435c8e21082e1b9a547d2ab172525c606d8349037617861f385e10b0e39940f145e98a8623e22d6c5e906d916a61d1836c89870eec6f04243876e378206dc61101b60d248de86110486184406d8349098616a42d68bfb17de2efc5e68bfc8b5b16a43088a8f0b5a31545e88ba71fb225c2547cb9f1fbe30fa2d6c5a90c22036c1a48b850b5a3f7c5e945ad9fbe2f3462b45a98986184406d85a90b5a2e0c5c68a8f18212e0e5c18ba509322a3c5e14ba59a9a2a3c60945a98c2216a47588ba51ae231325d2ceb11ae22ee486c8bdc8b5318442d48ba50a7e35c460f4b8ba3da1dda2d4c6110b52036a5a7c83306d516a62c68b8b0a7e43646b88b4f0b520824946891b1cda2b325c5cfb31d662e1a2d6cbf516a62e2c2a591450b5a39b45684b83931a2e0a5d2ceb317492e165d38b85179a2ea2955c54712594a862a6891c94bb0d240cd803514ba03642028e6e8b5b2e2c2d6891e96972d4c3178b4aa53f18bc7f94dc587ce37141f152898d2e2e5a18ed1cf003a296218cc31d06320cca931c30107c1132e30884caa32b1b2c21145e18bc2487a8b7c6991d0318bc36c44cb81b618042654bff880a46525d5c62f0dbd269e27984b0899706ec4d38586897b0f040cf44138412104a06dc0db22de130c5ff84bd17563a0428781e1023e1494758853f170e132c5dd4bab83423b5460f44bd97a62eac62a844f09792ffe5fa8bff182226345e15257803a00cc235516f8986427e74f8d70a13711742ee4f298d321b6a740cc4d1cae313a52cc15303c1295652a8a59151614fc5384a5594aa350e7408a6494ab29542a28a6688cb0e0c79440db81b61804311909f1cb1036e26180db0ac2119422e82431a86426c8b7926324ae45bc2ea86890d861a141ab83c102a54a0604980212441498e232845d24c64a040cd91cf23f606dc6dc806d033a054a940c35702a645dc940841b053a06740378db924414a061fc83db197e34dc036819ca1373ad406d4f2980e2142c765d14f07c13ad626981e69d2b009411882b901bd0eae1d58e949a87090c26180db0ac2111c6fb850b1d3e3ad408f8d4294bb29748fd4eb5a0da06dc1fb83a924fa106c14e819e9d3f3a5474f8f2917d93a565f1909b1851350e83681b71bee142c6a1868f0a521a9c5f6461b8126035420292208487) (ReplayFast.packedGroup 6 0xd8612181db1516090c0ed822f02920dc41b6888303360d82121c44d0aea090c28f858d0aee17862a589e28aef1a4411c86dd07d60f8c1ae81a10cc615da22bc53d04720d8c8ad811f08ad16b68a289be848715d412181db218915d66b8844c8a3f147c85c90830899147e22686910a3e15d4353854117c115d622681bb07ce0a8c2ba8d710b2315044f74575847206ec5e98f2a8a9f389c8fa91fa8a3f090c539844d048606ec1f382a307c60fac8d4858b209e29ea286c23906c60d7408f8661137a14e2226c44d045e076c1218a7f0b1a275c151851f0342282c2bb82390a1a197c8e1451f87c60fac36e8a0b0cba3caa22bc4470a75113611781db2172307a121c3bf045e3acc12144138482093c1d18a5c877f05242d643618776093c12091430ad214d2169c241049e00d2121c22f06c2090c16983bf124a1aac56c43bf86c244bc8c2436186c208bc2098e6d077e35c2209cd710a9e247c4d583f10d2249342f04361845e1a440dd883306e204ec1df86a6845f08bc168c1db01b630c2117c1db045e28741688a8b0472479c62a422f845e076c505422f95120b44117834f06721a0c83f81db152a28ec2dd86991ae648c4542422f845e2a2416881db08260d84626858d1daa068483683e315be2c0a1b0c1db03920f2c1b08df70546115c31e844c88af41b40d08ed515090d862dd81db03920f2c22082390c7a113415189d715e60cec34c851f06c1113611c915b08ae11342dd8d3f0c3a11c4167863b01ce027c38480cb0ee6127c2c68ed50b561be41b1444183b629fa209c1bb20da0f8c1f58413152a2c0c11c8440882706ec1f382a307c60fac53f8f2b1a7e197424a89dc845f076c505822f03b62a24168859106720d3c52b8a4d1daa068428785bb0cca15d420986990c2e3cac51d459183b630ec0ed8a8905a208bc2c881a11daa41e4542459183b60b4411785908c7b26346a28239150916461f382a307c60fac60f858d0dba19747958a7e845f08bc13ac6831ae508be0ed8c3b03760f9c1f183eb03b62a24117907103c2162c08f8bcb08aa1b7432d8526845f076c0cd81bb07c60f9c15191cf004a08bc2858833231e3f7c74a84a90b12396464c84f7177e09d431b8c3685a3076c1688c5703b6315450e858f8c5e28ca169c349048615e457342d195120b4c1a482d11a9618f441942d183b62a24169858f069216441a48243127a047c1684591876a0db22c7c34915250b4e54482d30b1e0d240ed8c1f1daa06842c8463d83423b522c8c83307461dd22c7ce6d03b606ec71083eb16d2467c49b42d383b63ecc1698ef314290b4e0ed8a8915d60d241698b7f07e228ba169cfb303922bec7108e6f03420a8c34c8b5d07e234fc36e8af71daa023c2c8858f046621f47f982d3059e456c6a2863d169d2d7676a8b6e969f039c022928495f73ecc1f5912f15ef0d241b8811f02761a6457b840f0dba08242c6893c95ef240c90e8b6e888306ec34c833b08821b74151858b1ca92b9e6fb83a10a1649f256fc3eb23312a4e0dd883323092a260ed8bec94af491c54a4a4da4162a1251cc7730e1128de1518bbe9467479c32982c7177d28be5bf840f0412130c4a74a1b849e0dc24d5c4c311b5247e26188f68bc32b448a2854f0986247a2ecc23922b614841b144c18a9224b21dfc54f12390b4690e8c1e83b7076c06d8c2105a2076c612435586aa47c2168c1db05a20efc85f84c1182a16ec5708a75184e1a6419d862f22de19942b791f089830efc85f86e303b60ee420f83eb15c2309c25fc6991b9d0efe0ed83bf097e255c1f584c08af300bc8db44c196be309c8a98a00897f2d7c2bc84bf0c5e3fcc57043bf86922f4416881db16be0efc260857993864a7c50d43bf86920efc343869f074e2e141b581b7136913060ed8b5f098239bc1518bbf0c5e309a260c3eb22a6309a25fcaf720ee2a221f2c0ab03cd0f1683b8ad2863b06ec25590d9229d0b460dd81db0d0e036c18e86e3246e35cc314867f0d06463c0cd83e307ce473c1fc82a30a16009406f84a91cb213ec27b903f05a10c760dd81db1ae6178433f868303360f8c1f391cf10660a8c285830b231e2ffc74a84a91cb213ec27b827505a3314c5df41db81b60c7461680db05a242fc18e81db07ca489436c862f185d0c76168831d078a42fc25f8a0720ee2b9a25fd0bf097e26ac504907715d112fe85f89ff20ee2b7a1e2c1bb1ae61a0c1f382a305a20c7485f83c5140e2b9c11c84be878b06ec1f183eb07ce0a8c69f8bbf092a18bc72c858b0bb10c7616883c5063a298485f8a330db229ec3178a7c863b0b4485f83c514660c721e2c2d1217e1b8c1dc8b4f0376107c1f585790982306a18ec6e30d0e06ec6b992370d06144428c83e307ce473c1f5801d063a0f1421181e32302133c4ee431d83760c724eece59135f162c36e492b86ae473a2bcc2d1217e1b8c1dc841f07d615e42c6919915cd15e6371841f07d616342bc85d9a3322ba22bcc58d1755130660e862f1e522b7a168c1db01b60b442608c17178a263461644c185a2076c4d784c10af227744f68bc720f217622bcc4c1135e0b440ed8b6d13fe2f3c2bc8c1b1256295c5f0492b9a8a08e453945798c164a3456f895707d6467c49544c1935e0b445178578893312642604a2f979227764c68c388af315e41df8349135e))) (q (ReplayFast.packedGroup 6 0xd84503853d05a2009c3418d6d0a66116c30d81da804f036c361837b004e1b842da85a101ba101430783e1133a28da1b0c19b01b2036c1b089ef098211921b0c0db0d860dec32d8fde8337036429e836301b61b0c1bd83f9004f14447ef83610336009c299436381b61b0c1bd835701b214f41e2854f06c61304950862c8a9f41e453e914114890f162c890790bc10d8e1e2893286af03641ab83490a7a153c26183628a9f036c27e86e11f66143e2d085b486c72fb449b83630789119645e854713c50f162a38b9886c7151c5a18b9b253e2aea1b0c6831ada06ec2bb435d9b72078206cc6ad01b10b4600b87f2833706ec2c440d985a230ec06c85bb069e066c1ae82d106c215bc331850f0c760d84168819b0b760d3c06c835d0cc6143c442435d81b614440dd91cf006617620cdc2d106c215bc06c819b14562a5411c836306ba047c33089bd0a75066e06c856f033604f475a853a833716ec1a782d10af215bc0cd854f03ce497495e8d2912a2163c463419b81b216ec1a7819b05a215bc2a785350a76078433a867f0a26118c2ba8465078a0f7435591fa8a9f036c06c836105a216ec1a78665093215bc34581470d4e07741fc8807078a153c30948078a2614bc81043f98d960fe42da46a787ce078c15180990d4d1aae14a82308d4f11c45df862f1459199606d81bb10a60f8c8e783e7231e165c012900c8cc72a5c5428bcd14c516ee1b082d1077e16ec24c465d81b61b8491a42d181b6036437086c306f615bc314868b05a216d40dd83f88bb3214c6e185888b77282c83f833b15d516a606884048aef1a0c81391bd0b1115be06c80db0ab20d8461d80db0ab2126428791e68a9f066c361854e8a1f08e45054499952e163c4dd445789ae079a1e2c895111e163c40343bf94ae28aa168c6c305a10d8606c835786920efa1aac1bb078a176206cc6ad01b10c76169836a85a30b440f1416588aa0d8206cc35508ae0d3c1a4866f06721b0c06c86290d9e0d5c18e84992416143c730845517ba2b342dd81648933298c54a89bb09322a121abc0db0dca0d3c34185a8863b304456e8c1317ea16ec0b2862f23e215bc8b742d189aa1b3a06cc34f0cde0ce434180db0d86036437286cf0c5a30ec2dd851f0aee0b4433240d9869e0d2419c865d01b20c742dd8c3a863b482c168851f0cc903661a7834906ae1a0c0dd8589012e2ffc06c831d12e119765278a95152e4a7c51d45a98376162404b8bff01a2487a22bc4570b5117865378a43228226da22bc457069e0d242c8865d0cc61784928466381b61b0c1bd83390d0606ec2c484cf242919761a48a7a8bc3143c2f0445781b60d3c1a486630cba1a9c355845710251a9e35389ff04723abc11c897f1579204e730845313c51aae5d28a508d4f48b45294663869227bc2dd8e4114c91976361837b0cb71a0c316c1bb1d6216222f0c52308a627a22ecd1cf03c600746d6435586aa16a45f685d9183e43a45e545d9987606ec1f382a317da2efc317905317bd16b63178c128b53036c36185418c520dea1aac3550a8115de50a858f189d150661d8c3d0c5e28cc505451f8d322baa260c6e11bd60fe627e85a086ab0d541fc8be9174a2e621fcc35509820fe45d28b9a89830fe4916862f1466278a1fccbeb0c5e28cc4f7435586aa0f141fc8c1a8883034c2d043f987f227c491689e487f3163c60e43c583760f8c1fc844086ab0d544ab83eb07fa110426089ff22a630721aacfdf09820d545088aef18960fc48a943559fbe13041e2851f06aa41dc7f9862f14250d564e08af1047218bc1aa451f8a3e270457882750c1e2bb228fc4c10a3e196c60e83f11b9d147e292811f1bc64a7c54144c196da2dac2c789d8878b0f144ab83eb07fa11045f989f122a62d4a220c19b01b606ec8e7918f004a037c25485971cb10f167ef8bf316962fc21b0c453170d0b462878bec84eb18b4519422f89fe13f406f41db8d06399206dc1db01b6308411781db01b635c42a58b94848705242d4422f85a2076e12183390692076c1178a8720fe2862117c1db04861a0c117836104ea14f429a8533027a111c1e284c1118215444f343c58486076c1a48a7484eb0d840ed8243069e433a117c4410a3e08bc0ed8243069e09d41e289f31386283434a850f21b50f162ec83c4888308bc2dd81db04860d3c1a48339146a299c34a827524622a020edc2430d06076c22085410aee14f429a813d248a253c2a68bb88aef090c22085770b5a0d3c19c90ef06b916b62bb844103b628ac2a082430d0614322bbc44104860d240ed8577152915062208243069e0d24117851f0a8216465368ad920ee27e22bbc34f1f19130611c915a88af0ce483f444188820d842dd8243069e0ce43418457226217842d6445786c2090c1a481db218a35c2220c44106c2090c1a790790b2216b2220c36104860d240ed8d431ae109d613a824286c3076c5058361045e16ec12183390d0644c21b0c24306921102121c243184a090c500857706c2130422b8d708c7b171442e463ba26614ea2bbc1db048630a22bac57907c2142c409451f8d5a08ba260c1db213e08ba1b0c24306c229d2209d1f500690d86260814906da0ed41b084c102920db434883710af21a9c29e85350a26104a260c24314ea130c1b082430a3e13045f1451f9ae20d82226c45b0a71) (q (ReplayFast.packedGroup 6 0x18223ccd29d0f31227646488db025222726f5c6890d0e09cc3094265842e09926f1d2190f1521ee43d8a869b87132407984e90a0935fe142841c9af70a742114d4b85fa0bbc6f64d45842e350e17782629a57134c2344d2389a634d252ad26b013d18b634686870d162954344862d047230c268cc6890d16273a667c8d30472252a4b2c991024e2592652ca7f024e24da639c8cb114a04a448e4c578d320fcc36d4c5587863502629c39b0d224af2627c1570b11312e00e8c72985b03ac9704c1b80ca03ac176833292eb102c1788974804b00cc0158025003a3b2a5b7cb6f25c12fa607e81eb219503be02680ee80af015c6d64be180ba14ca30ec62f0c3916f627d93328897306c5f08be8847f0b3400980070e9649ac37a87a1047e16f422585cc983f043c0898584983b0e8c6774c1b83a22fa2588c2fb04cd147e33a851e956b2c441f98ab4982f0c341614c1589d6121a5ffcbff039e072c7a44bff9e6e07448174bf197e23c525facf191f5a07347dc4bf39f5207347da4bf19f6e07347d54be99e8a072c7994be1839e40aa5efc03d00f91d963a0876497a74a940c08175201d2f465e8818102ea40125e8ce7b02ee3b4a23bc06b08ee1e025e7c02f02992f36016846c978f00e404e47b3877e0532109c7b304252eae01c8750974f16bc29a851525792e1e2b681c0970b0b24176832496fb08b43f04b6fa5c60c925b6c6e508412dae3d9821096c348343934b5f807201f25aec69515752d4e2748e829697252c913894e93a7006c5a549b99372096c4e94b4f811a022c798461584320b1c30a4b4b806211b258bc03300620d6421c4afb82de3c3a3b6c4ed0a091c4e3b6871295ef045495e4af3809e460a578c04f02a52bbe00d849695db1df423d800d801a2b9e009843095bf49741504ad982860dca55ec05f04b12aa632d8035025e0db24eec149234d269634689dc933f16540d892230f2125ee4cf897a934718c455e8eb6933f268c8a489a50c1e267c3188f9f15512af61f58fa0955345244d2860f07861b8c4cf841d07d63adc4d143a18742469a54fc3a119dd2a6e02f8924952b07740e04a93807603fc0e580e90362235403e4a8b89c6499a544c0f700da47f2543c4dd085a11e2542c0ff03d206c238ac5a503de1c52541c1151a452a0627484c90166007c2584a73807638f2536d0af06f243fa531c1a1251d29761a7839a8fd3038c3f44a59a0224a4c7704a57a206179c87d4a538d0219cc1cd4a4f9d76179c76d4a4d8d161a1429683709497189408285dc94931b8c7a84109808204223f6c16f0fd929160578d189487189c75c4a3f8c4635ea3d0c0e70f4128663708dea8ae703942b943b38d3e1b841d98a188793038c1e4425f80d2097a1fac1ed07e928ee3a7870300f600141314a3780a2468251ac05d2316053a519c68b145f159c6fe4a29809e125a50ec3170cad28662af86be942b01742354a13869a0db2508c55b0a69104618f8410941b156c2da4a0780b201740ef4a01a1c2423c7ba8979215d27fe1f786da93f3024404b84d893e7024c04b858893e305841cd49e98126025406a8ccf250103be07780b493cf1a04339839891ab488c37f46038c061a122ecc3ef11a9119e23385d893cb01740a949e186a646e20dbc035036e48824e4c1e703c604cc4e449dd868e389a4eccb510a8a2d0a4ebd2991d2e4a8c73549c9812600d24e1d0c3194a4212492c097124927064e090c71ed60b2c84649c193820b1c1668f6293833d4c164908887ab0fbc1ea49bd8e9a46c404249ab8b3e161a4d3c301057526768478f75059a43824c6c221058125c61a4836c92af04540b3493383c648cc0f34925886a00d248fc91f1f7239c40ba8f9c923f2254742817b1fd522560b781711d41223e18582c28cc319844dd42af8c2e0aba442d3150109220e95e839a90fb478c60f485d8d3235fa429c3ef081d204e4d38588900f403c76f90e1215e1e6c83345bb8d42186c34243c5878a16ea3f9c3ef15351ebe219865a8d57484c8ab46a7a1ce425416390d48d230e6c332c1190d09198e870908f058e4332330ca3f05522a5232ec1330069196e1a5834d0069176622f85d88c370d4430d463b80b228a2316c9eb143a14fc4fe461b86a600d22f0c4ed0a0517660a4858e8b772c5c1f98ab88b233cf45f1458fa04a0dc41a580348af32924525457782920dca2bad143006a04d429a456f9dbe1ebc7ba454f82760dca28fc683072d13061f78a9e893343fc870840b20cd119652c892c882f3a7420b43f980d634aa1e2c3f107de2aa21aac69f06a90efe08881130d090d86348851e86ab0d4c1cb4243821e078a0edc3ef1d6d009e06c853d004e036c37285b509fa16840dd835503c619bc26a9236804f452406c853d004e076c32e8c3a83b7452406c853d004e076c32e8a0a83b7076c01383c507f203620edc1db004e0d3c12141db81b20d841df81db18750d868a480d9004e0d8450583f98a7a19721b0c02701b20efc1b083c5a0f212621b0ce6d06c20f142a4858f12690f162c78bea877f036429e865d004d0d8629e80db06c239b41b1cbed126e151c5ce43618dc23842013d149004d0d5e2a2855112390b464f785491179076e7ed8be8804f0d5c01383bf03b62784516929f1391076e1df849920ee163c582419b898e1b3a013c0d90336) (ReplayFast.packedGroup 6 0x3c2c10d83071e1a3e541898f1101ba04547818119022e0a046588caf0bbe17ec78a81f3093a098a1c1c00707063c3418083031e163c242f7874b0bfe177c63245ff8bde1d2c00383831e1a0c0c78483011e16086c754800701ba00c424445ef822a3c0c00383831e1a0c1478883011e160f3c1818f0904360a1c06e828101f600c44459223056606d430b8b2c87070e0c78481151e06001c1878f1106123c2c1e785ef08163c122f7cf950c2a3ce21c1c0310bfe3e541438069022a3c0c045828124f2001c06e803109023c542f38eef0e6e1e1a143c1150c063c0a003c119022e00c46588caf0706001c2f78f14800f001c78e802900460e0c06f80e1050e3c2408a8f030502179c2728ae6800f0e0c0038f110232045c6588caf0bda2cea573c60301161e1c576873786ea3ae2303c3851e1d17f69388a86870717f41c18f0b09b6034c0038f11050e3c2408a8f03050200a4275871909da3c5478e8f1b0bce07d474845fd9d4e390c07586428707001c78883831e1e0e14757438389d20454781808b0502136c1438f0900d20ccc39b80fb005e3c5c16183cb1a9217f2003c1151e06045c07d802f07d6001c303873715ce13ec27a8f1b1e2e35241e7838295cf181c39b800709e2045478183eb050e3c2408c8117005e32c46578ae70bbe17ec78a838303e707cc14080fb00620f3c7488c9d836a1374596c56d26263c5a573c64d000d1f269298f148c0f045c00381151e0607cc0458281050e3c2403484f10666136c3a783eb005e19342ef8c65070513c6011802901c249ba003c02300523c7400380e101be13b47b5438387063c2a003cf1d0c0e001a0c4cae708fd001e7b584f10062327478a8f0f050e3c242f38069022a3c0c045828103e649e443b92710f9205a40b681891d66001c72147c9850e3c242f381151e06022c14081f30f9113c627284e109e1181e2ef8f1d022a3c0c0f983eb050e3c2408b8281005e0e0c7858e91006217fe27287951e290e0e1f182c2850f3c8408c8117005e32c46578277050e3c542ff86070d090a1e08c8117005e09dc08a8f0305023d441438e43165a0e0c0fa85fd89da3c6a1c1ccaf196217f41438e431e3a1394035808b07063ca27a8cf630052008c06f80e1195e32c408c8117005e09dc2fe8f1d09ca01ac08a8f0301160a041c186031e533d448eb460383d23c121c1c16d02d10a0617586031e3a00bc79482810bea09da140cf2905023c3417883828c073d4c79445fd8bfa180a794c0231e120bf478e84ef1e513f66183926e9f6f03a40c0807c855f0be41574cfd86f233f45884fb5a3e629a27d6c76b1e2911ee00f8496800f01f4003847a82c3138c78a84e709be058243cc65110f13eae0ba8f049f530a447834fa1845a0b0a716ce2d1e093e560758f8c87070e0c7884f8d9d4e390a7c2c2891e113dae36b8f1a9d3b13942708e9c9ec70a1c7214b2d81d62cb27a9c2f316590a061408f0e9ea300f479c4b2d850a3c32143c2871e1d190e786826985363c3a005c1f700ce0de400592790c8632f40078268801700240058b2c9e930bac18183051e123c4410d837904d248149254b6f96de0842332c1170cc913c678b84f11e293cf620a89ac96df05b40ba81671e012ac617682c716de2ac46e54f399e1e09ec7834f3783da0bc43c0406f80de3cc60c68f0e9e530bbc17a8f0d269e3c2a41dc4ef10753a7678a876b1e2d058678b8f1d0be613c2037c16100de03dc0cb406f80de05b41ba8f19196232bc74e8e43033e0e1c1c483811e123ca478a8f2b887e1e52794c0bf0192136c24784dd09ca3c5c78e809701be0c34785821b04c247fc0404f259e1e0e1c7844e2b887238aa544c4e315123c6a790c3871e1d0e0e1c18f0e9d2302347484ef383de340c78d483b8b5e167a000c2670f0e48ac000883a9ddf179c2729271197a11ec00980629dab45fc1334b53898a2d4a3cbc2c70f2d2a2626e8f17012e2a22769cf091d8b0a247874eb982d23ad67878eb383120634721848f1e313abe78281e91b723c0a754c0631e293a9e14f8f0e9d3b06247874ab58bce109c272847e8be30b6c31d45ed8be217b2559c36b234e016c0a747d586824762225c44b0fa92a8e5518ab307e62c3a551c3f107de2a8a552cab507e20fbc5524955a0ce3a5c0bc8fe292a705e40bf81811f291bce07486f2916722cc16582c71e4922ce79082c91fdd226e44d88b312aa049c4a948b3824604944db489b9176226c09488b29d2b4b7c76c4e87824e297a5edcbdb18b9346602e81549317016468c4011802211e24b0c8ab1316049c4b045d98bb2235a742c4511c193a0e08d81be9d0303dc51447f387e21fca73dc01d006611ba685c1490fbd065e0cf8d0b032d272631189c8991b024404a915497eb32345fa49c988c227e2010d027004202440168029003200ac0a789c902a526ae06b8097012626aa732c2a9177d396604880950d960b9a414c8411051394682f8175200d393e0b88fc697e33ce45f84e4b9c9e396472582c71ca1396616482cb1d5139560e6820c9b47035c2cf4841812a024c6d14831908220c46a44e4f9c9e3a9c1668ec4820b11840828a3e9c833fac35e8fe29c7b00c428b8e27837e1622710c4a90b2e160a704c2e711b703c4059433f84920b8a090c33f02420d7a464c6890cd6199c3438613050a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e00381611e36002c67a8f0080e3177c05d80f71c8609a478684ef1e1e0a2478482ef1e0a3e54315818100e2020437e870524561d9c06482670812102c1ba89ad1e2102ee7878f8504d23c347878f051f2a18ac03482ef053e0a547218f07042e03ec78c818119e24b841ba86fd0e0a1d54915876704c602ec43c85df1e2232845588f1b1e16005c6998f1681f700f41778f0509de001c28485a30b5e3c6c0b081ef01f63c0442a88f30cda3c44046808b03923c2c0afd17d1e0503ee0038cf48193194419440bb8c560c4c43c8f1080e312442478f131e2a17cc8af406388661ef2011d1b91e05005e0f791c68027102c108400d81f23f62005cf051c8605d405f80c70192002c038800d1e123c3478780131e223cf41ba9202802702fc063807125ce3c22005c01300160c1c1534013800e00ac00c802d012e3c5c26e8f150be6496a006c175017e031c00380711e121e6c42a801706ea3c4404089ad0e0610243a08b6f0b460032005cf051c863c3400584db00264b2c784401382ea02fc06380c9000e1e6c42a83751e2226b4204800d0b462dbc65087410bbe28ea006c4db0b3d002e18883131e12215478840078052008c01880071e02127478a80131e06002c26d84e509c6137478e8f1b1e2e15fc25787a31e0a08bc188830706263c247868f111d4e2154721400b80263c0c0038f01050203ec011802900c63c6c005800d1e3a062427d80df090603dc7828f0d1c8605d45bc400d893a3c5414c8f090bce018c78d800b050e001c780828107060032005c2991e12127478a80071e020a040d680bb05aa3c742f3800b1e220c2c7858c650ea61dfc8e68ab51e2e456478940bb81ba0a6478480631e36127478a80071e0203ec05d8f951e1a17bc183830102be3c74785872f0bce3ed216ac2991e12001c780828101f60c4c1868f111e1607dc1bc871c835b0a6478480631e36004c78180071e020a0407d857f1e2e023c16a83031e3a0c4c78881f703590c0e16a80131e06018c78d857f1e2e15b414c8f09093a3c540038f010502179c00584a51e22185c1858f0a85ab03740318f1b000e3c0407d80bb1f2a3c342f783070602057c78e8f0b0e524d1416a429980c63c6c14c83091e160c4478e808d05020c0c7868f95000e3c04033830f1e2207dc38f81c723ee0b560098f03093a3c542b6857f05aa3c5a14cc0631e360a1c0038f01004600a42768f0501be07ac07b8e4302ea018c78d80131e06127478a80071e020a0407d8e3307f2023c2468f171e2615fc8ac4287804600a407091fc80c73b4c78280631e1a127478a82991e3a179c0038f0105023c3c1bb80e9050d0dde0fc800c8533018c786830703120a64782418980263c0c018802f011a023c78581891e2d0a660318f0d060e13c40038f0103f20a0407d8e3302ea2bec143c2991c85018e0318f8c836b179c00640639f2a001c78081f9093a3c540098f03050200c4017800d0bce3c74031808d011e3c2c78b830d031313d416181bd2625018e0038f01050207e407d8fab1c6500363be800d08fd004e24e8f15000e3c040338281011607c47628f090c063c342208f950bbe004c78d84e30e3e1dfc0c44013850e3c4401486031e1a018c01185ff00263c747628f09000e068424e8f151e0200c400d81b51512390c782879b06ea4c941bb41b5850e3c4401486031e1a018c0118f950bfe037c0038f0103e2022c033828101f64acc911861506ea101c1e583f5036918560458ec51e12001c78081f10c063c347ca84410bbe0a043c342878c060a1c786460380263c740118029060e28942ffc01309de3c72220c0131e3a13bc0098f1d1e1a018c01480230c9e037a1bbc407229e1fe2143c0631f2a3b1478480071e020a1c1bb43f58ada1102143c0071e02008c01484db01be03dc72188551e09018e7ca80131e3a3b1478480071e0207c424e8f15050203ec06e8313061a3c447858379079e0a1c1fa81b509c615b42d08f1a80273b1478480071e0207c424e8f150502179c272801300c63c347ca873706f217fc78840638026127478a8ec51e12179c0038f0106023d247854013893a3c547628f090bce001c78080fb004600a430a801301c23e5430180df1e1a0de427684e91e223c3c78d8f17082a2cc44184013893a3c542728ec51e12179c0038f0103e2022c03382810dee1c7c8f9877f00c6004c23f4737893a3c5427280071e0207c4140808b1d8a3c242f387868c2b127478a84e51d8a3c242f380071e0207c4045828106ea1e1c301c49d1e2a001c78080fb004600a407080df09da13a478d8d311e2d0fd60038f010116019c1e783f51e0917fe182830b1e1a3c2c7ca8e908bf73c448068f0a8bdf001c78080230052332c07c8f11261a0de4784449d89d632d21c1c1eb1e090a1e39a8cbd043607ce1bc8260800f00c41c18f1d03e61f2400383831e3a0c1c78683111e1201a408a8f0306263c441868f0b079e086c7ca828701160a0407d8f0f053e390c24e816d1d66020478286fd0e061c14205875501961e043a087670652084415981b509ba353224ec00707063c741888f09093a0c3478583d106ea05a224ec00707063c741888f0900d2045478183131e220c3478583cf060e3c347ca828701ba022c14080fb00621d2c65e9223193a49e20f9c00707063c741888f09061a) (ReplayFast.packedGroup 6 0x25961f7896492d3462c68c496587e625a2469c8d312ca04940918a7091a724a4458812911a531060fb8cfc98373a0c8c981be96e303f408349a1850a3a9417042f785f60bdc85041f3842e04840f9420984122dc44d08203127d2f8e4a08901040e22ba5e9c6770cde19f43418fa0978f045c0b54b89823607120a0c131028200d2573c1e915cd1c760f4871c8b2700fc2c941f385f607ca5c2c1eb25912dbe2558e3c96bf039c5c24b4f811a306a540c0f31501009e2e5802681b3172c06c4b3389ba3a22329c66b0ca528363728a0c96631b942da4b2d832228a257dc0f900452bce0c18af2956f038c5af4a8583962a12444c02d111128de0448b4e93d303cc691406d80da28da348c3530d21225600d8ab682e705cc44a4889803227a21b1c88906c52bb602d91a095cf039472a4ab5829a054402e8dbe956307c459947078efe1c1c03d497d8062059a0c7c18f1d0123fe1648bc691d70a74870408189d2020220cc4190d9d0c361868d54915b05dc62447bd85fa23aa33cc6751c51194e33986810cf20fd2319c6e30f7908263198205041225f2319c8ad11fd0c6e18d86330ca52abe4d680da952b088460b4a938ab214d2547d2bd076605aa544c6e51be209a2539c3a904d128ee0b68878944b09cc80f49e18dae19424e5ca1d084526b63139236934b1a24957498f8c4e355a4bbd0d11ef20b24871497592ea31a431b8c6a92eb18bc3188c6692df394476b4963a0d6404c0ba8ee292c3188c255845d09b12556044806501c64b9211fc4ef0a11048610b8069059a010c044874b047e49ac37a86ed0526048411e48eb89ca179c4b743a5874a2aa409f91a6919f171c16148b38dca481a444c357121215245c44417882e2a3c5f148798a621922321c64311663c8a418c1bb239d1fe68258ff702ea3aea1e7d0a1079e429a3e4c2a1061e09da1d3c3a719dd1ef61dc87af86d619dc35f479d8b72202a3c6c0ef03291c4e02284590e26027a3bec17502ee396a39bc1eb04191c7e0be8b3c8e3b05ec54946fb8246049c4bb46f385ea17248c8801d029901ce03987ae8cdb3f547e28f9d1ce23ee442a8fc080131384004464980ba3fec2374643813222cc7f682cd1ff9185604c82c91385181e21f84808c070074017814e8bff0514099863c8bf7017465445ef92c217bc0928129119d17be491812314d502fe2a9878b0f1a486439f8479018e02fc10645d989c6169423c8de30aa516f62608b508b2b137c2d285948b27124438a88891f6d13d607f8a7289e3137c8a844a580ca0bbc8eb44a385523e22209c347134a104a24ec10f0381110602a90548863015405943f9874e469a1fac43f09090e262608aae870f00cc160438383223a021c0c3bb0a9d0dde6208c4286df196c1b8435d88c614e2194c347074a04fc1b743118406103a184c24918390c0e31382e885eb00c400f814c85ab0b54092812712c50b564c7812314dd0ace27484c909650a9e2c68c2685330d3c4f042879a4e34a2140c6750d060e62134c6e5083d099e3718d7f2149097e3138504834b16f40d2421b85ea3a420dbcbd312a906d631285dc835b0d740ca41ab84060c7c82c905d0c2e41420c4c035228611320afc6cb1396136207dc6c31aad03260b6815113ad03060878a94801703b400540bb8bb20fc41f988ea80e307444ba406f86f2164c9028b1080470c1c19b4009885244f2003c091015606da002c4cd23bd00067698f0f00020bbc14d8f0c80030324769802300023c0400280e101a23a9c721800700e23c1c10b80bb0dfa1c0c3aa922b0e8209841ba800904d23c345588f0b00de102478281eb0de623cc0e4808b02bd01be7538e4300e23c1c10b800501c2034401180bb0dfa48ac130837500121d541348f0d15623c2c13180011e0201bc70b825f03e23c0a05dc0711e0e3a9c721803d00023c0400280e11f5601ea038c2951e1d01be0008f01000a03847538e43011a022c0608f0b1e06336c90140239da600047808f1103ee00140708ea71c5a390a004c0011e023a9c7d58e428003001c0b58f2500023c5407d80091e1a0bbc7538e4300023c54003816b257a01bc00280e11d6a1bea004c00702d600243038f1080130014003816b257a05b41ba80e11d4e390c0048f0905f633c47d44009800e3c840b54001800e4af4798800702d64af4037816d06ea001407080d31d4e390c6588caf01f23c140cf8f0d070e0e141c483811e123c445c682ef03da177c0004005801202ec78a807103123c5c78e80bb1e2a13ac0398005035a403478586171d8a3c2410d80c90c860bbc0038c650e96222c9a282b30796141425c84a30ada06ac011400583123c5c04780bb1e2a13ac06480730c863b1478482ef1f2a06d474880050bf506d605d8f1500e3177c60a40058192190c7628f0905de3a9c7218f9500ca001c2188787000a0dd41bc91d700e23c020d6cf1103da3c120c4c0bb1f59032674e80c882c317cc8bc40bb82c2031c05d41619d8a3c2407d8ea71c86190c17780bb1f2a1bec2478f191de63c1207dc5e7019102ee05d80c980123c7205dc6431d8a3c241778f9509ca06d2040c4c50a0901c60b6816680170bcc93c400989de09a47868f0f017603441448f09052a002478c80710c91002607b8e431e0e3c1400582ef1f2a001c67a8f0102ea23cc97080090f39)) (q (ReplayFast.packedGroup 6 0x413619582c299531a0c1b2904c97a7376412482a124ba125c3fd80d117a51ece7ec84b102ae1eca2f1c5e304c52456229845112293286650844d0cb92c7622984511639286e05580608bf71a342fd8a1b1951095e12b8ada9e4b090412783691e4938b606a8e2ca0a349b401a504f849e01741b9504d889a40fa821cfab05a60dca81fc34b1f560d7432d4f859f0a1dd2592c3bb0cb62c92817c3b50d06145460cc513063909be1378c18835b0f040d64b25955200bc18e4257981e27ec7978b24848f05246b2853904ae091a816c3b5151140ae0b386ef0a2a14d2759c3bb1d6625c26aac3bb1da1306615b823091fb23841f888fc9807401c0bc8ed696af489461048d58ae2235256acb2315aa300c4fa875f16ad24ae60c858d184506f60de892a9a4f349c5b9c15706d91976584824f04821972584c36b06e6051432d465d8cba196c1b649d5961227525acc40516e52c265848f2f16b12dce1a487751aaa0f82301c34b0c05091e1238f08870309441c0445f88be0d2c7d54b0f84a22b624edc9db16e63cbc587502785a6365259bcf2f166d408e2a885451241407e0698336a01b14642c1500584a230727fec32f1ce13fd61a78e0a9d0b189474245c18b82170c7d54f939c4608fa3f4c1b708ca3e4c77f90230fd2410a7f7cedf1f9e05ec8334feda3220efa7f5c63b03cd15265f3854912613f8e00d80b49fb7251c49c8ec712311ece43684f31fb11bce37987b29fb314446274fb59f6a0e6a7e2c68b0d8214443424fc1809e14e2467c30b119d3ee61fe80de9f6b0d1c1c292bd021a0db27d5c14b1f5505067da85350a66116c0a04fb58a263c240a084630a753c1e1a78f0707c52f865f085349f5b186c1cb48858e0222127d5c13700693ea61fb841e9f471a8413983af13e21a34194841293e30d4c4f84e218b2e160c71084ad20993e761fb83a920ad3e56086839a8653093c1944f8d869246141da8f85849e20cc4b88f77821e053a7b5c3c10ad53d8e1e08a889ea70f047384f5186920ed46ec4f4f84063e8a5f4c16f17d13bb61f98eec97272e442c68b929e93342c6504f3b8292342c79d49af935e16d279ec0af03c53cee65085349e730ed43e34f3196ba2e72583d14917392a268f78a8916612aae0f091e503311fce3f98aab0fe60fcc5834f29a02a3ba40ba906e9c9708b416046438c8605e4725406d828601b25aecb5d0d513c9678485349a0f0344683433186560cc406f4f2380b20b72236c46d00b2079a790c14912e13c7658b846c97a32f4482d4f1b8c360e6a78cd13f1acd3c5e57b81e09e2b0a5c0d64c698cfe1a0c6344aeda4ba079a301c60306e1069e19a81a6909b21345764e29909a38a2694c84d1a5135fe4268d7e8a33213428c4ca1909a32820a0c84d02810e9642683a495132134544436f909a0dba31ec84d0c7917fe42685fe882721342094007909a001a789c84d248538ae4268e2a9537213454d400d909a00320c4c84d031116ee42685ba9ad721346b541a7909a069a765c84d1d952aa64268aa8924b21344924575909a15d232dc84d0cb5119e4268466845f2134117458f909a163a30dc84d0c350b4e42682d29e2321348a74f0f909a4882786c84d26853c2e426900c9a6f213469b4c99909a3262665c84d1995120e426848281bf213406f4035909a00d2784c84d2285241622a89049e0f2bdc1cc4f0586920eec6ec4f03935a009a780d07913c53bce426800d1ce13bbe3138dd09da71a348a64ec58c4e02bc1734abf805e2afa75cc0f30a093ad62b88b9097631a1c3094b8f87761dd20b2cb8f02ca2ec2759c12f063b213418e4eaf88b614ca32ec84d028a1972332c66525793aa61f589ae9d4f0b740f34e9d85222a7a748c42708b13a261db82689d0b094c17448b38c4622ca728ce5106d939c637284229bab37541b84d658292359272fce5106e1396e0a485389cab15b40d84d659aca375634185389b17052429d4ac7815e0c0a536ca6d201d26fe0a4896d8a721a0c1b6478d8b72114c2e647838d3a1afa34ac5110f0501b61e0868b1baa362c72d86830cfa19dc1a6869505a601b495a469587821f1c6ea8683089a1e3472a855d0d2a25b45eb8a21135246d4706496d9baa1a0c22683c10f8e1e3472a855d1336282c5ce8e8517951a561e087c71baa1a0c226878d234e397c34a8ae315762b1c4df8e8512d9397e8e08e549cb7050c1db91a7105139560a18dd51ca31a0c29a4e4f84fe411a3c6c143076e469c0f081e71b721e32576c68b077e14bc5764a6194c229d2724c6c908450b1e1638f4e93b327645b44e438112023c79d4e3da0d23ddc0e6903a9c5b21042014e29a28614e26f8c06b09ca49ca6bfc6c10d0a146628c851700693536317912a834b06940424d498e0a1d9c30c48d5950a235467a4d319c9e3b5a0b8c17112a91f3e3c487cf072d34a604a8e489a4f0f6c7414d2381d6019417984e523ad234616a88af0252234267ec04f052e331267ac03b01d205ec03d4cdb811a0bb493c4cb581f21422658cb33268e2a1a657c3a3234d328634185130a2a0b4c6b2454d8d5624dc5ce854d185132760578627204131ae04182a098d3181c3044bcd80322f32624c1a92535310e0bb8e5e94e340b43f349d1805205324b2c281061e19e202fc05f13a106ce4b281b28ecb03b419287650421) (q (ReplayFast.packedGroup 6 0x18cc37183b7077222e42b1905b077209a47388a9f105122e66858a49137d18ce16e83b90c6639c474e82dd0c660ee482d83b904d239c4414c775258518ce04d82dd0dc60edc1e985630dc60ee40a4836d0cfa481c4df904f1d4e3be216ec3d301361a341da806d23de1b947388269076e159c0a489bf13ba079c82792c522c6292416e406d8ac201b42b443d387a623b431944bd9a1605244fa43d387a6026c1da8a891df612f42ed845d10422c2225ecefb013612f41da86131752284c41488b9097a3cc40db91491657253c4a5922d12512bae5d18a2a8efb059c0db46079e5a1df47a642318d1a04cc0a283650c0e2cac06e82bf04610f4e04d902d07a60ed4280862304a236aa1e9c09b07a612f609d84bc87a70f4c30983b501362ea4414865d0b8a284c6c586e51d3e3a9413f824901b645247378a6d15d53a963728501076a1b2c8c287750d06272c26c8445014a45724e5c501006212ac6e1901687a7026c816809b1df6362c1db83630eb6481c7698613076a2ea41e9865d0c2617141da8ea5139613ac27786750d06393c1b54efb813640b428043b782760eda761d26504c60bbc87a4c578d06144c7d58370989b174c4a54bb595ee0e522fac5f505412ab68a48aeb155a2d064d88b41189231325d4c27317510f4e42083d29397140475284c709d61112489cc15098e1112487d01b16de18a2409c813121d026e8a4809a92232ed476142058cb608123c1c6e30f05026e204809b139524365ae891291b32444486863111b123b61488ef891b323b462b88d89df30ee45604b2380ba11ba1dbc3b71646107a77ac0e301d23d12760d0811eae0b2c8504e859d0a3b02747d0df21ba12347664379a20240441bc90b097bb30442278bdc96cb18945b24e8d93622d049008c4c9d1300c400f814e9d0b42ec24690bc9cdf3a848e485089aab188c22e8daa9a4b3e6c11786288bcb1a842f24c2989d632d25d4c3470d420e5c1a386a11f692e8e4fe922d14412d961b9813f0eea1a341b78e8505c602cc0688fa0965f17dc595c43f22ee181a559cab317512c8e1b6838d03292c7e01d80390001204e409891096372c6c24584271d1e3bec2788efe96373bd477c8e8d085213c2568c7c908392b063718422867f13b42da409b81360cfc556ce571879292629889f588b640fa45cd02f0a6614d422d813711673acc18e486b842e04846a1433f90d60cfa305c60b184d0cfe036860f0c220cfc61a8c2f141218dc5df91dd05460aa41f58e6f165d171e340844486431a042e285c7040b3eac1b6409b8136081437283210a7a0d8c70886330772284c35f869d0c8a0a5c4598bb520263b8c0bc8908916722cc5608ee2916718bc31b8c3486430c845ce83b50642159c5b2860d1aa9128e56891068643183c25183211a4a0ee43088aad1f1a2e5458c8e6513c5204e48688b904ea242a251c3210c1e18441dc8813155a3e34251922d15c62cac61583f323b9128e1dc8aad1f1a2c7c1dc860f155a2f9c25189ee88eb2c8c15489f486432e6c5f58611245a30ba102c3b5064211d420b8563040a419a23ac4170ac61b8c35f87af0cee1a741b6864508ea349488c4321987a105c2b186e30d7e1ebc33b869d06da191423a8bb52231081649b8c29040a266a04dca4916362e7474483b71ce20c1494a8b1b0dca2e8c6aa899b0c5e0c84702813f1166236c5e58f79134a026c5054d5597da48b46184ba3987a2c6e1db8e710dca0ecc2af87af051e3552524c3b7149230f42b08e9f1f2618bc88c4ac18922123c88591612225292637183b71492475454f4ab396362b047768ba29493292437183b715663a8437183b71d4b32d42114ea181ba101a693c36b06da016c8b64b6592ea28fa190c97106e6349c190844a95a33b7c246910e93972d944e58c3a956747543ba4253a506094c7528372955b0cbc79c8f5104922f4c6624a9d88a6148e291865f0b9911d602d814f006212148878611052e11bc23a49cb987221ae1dc86e31395204e1dc8a9f07420d1c34f8ab3021a17a22ddcf5b1d4116262888813086a16221eac63d0b7506e60dc803483532ab44b58a9d15a206a41ea436f86de21ac129928306d604fc82e506d8b9a197c29342e7812a0244173436f84a6189c1b8836f0d02426a1b7c25310d60dc41b7868114852dce6898b72971f09445c7505d88ba196a81fceb306d9204e288881310d93d8e4408efd83ae1f9237dcefd0df623da7a4c16713ad396e0a381351ad5303e62f872d18b12b7e607872d181123467f6814e85ab234416a8926947f191488c475f94061d7c59549c99e92396a123c251048d170617182e90ec22b7a082ca3f139217040824f37890a10f42994eb38d0640fa721c55b1ec523fe1a48eb288cf038c47f424788ce342c1234c558dc631525e3c08b1c850e361c68bc6889b144c2264267875a099a1e4c0390791129607584a488271a342094ab3868e2aca109c0e90425267e0fa899e8c2b0c5c30a459583de165227ac17f09e93b2e0768f368a93152461b4b7da3662df2587d21b1d9511d623a8ede80db0ed4587806ca0b70a447384ea580ba3312509c6ef1426059a19fcf51067d119e68584669d270a6c56340a78c4e029c7494bd380aa013c4d082a0867f0cbc79c83b502962f4c7529195067d41661749055a09a0b9a829cec5158e) (ReplayFast.packedGroup 6 0x1b40828205829e043c6e24105804225c4420877504820d24082824f1e1214cc7d58eaf1bb2081422388bd122e38344524205804204144b886ef036d06ae4c081ab06222d12082c567020a00840cd85af00da16a44b8813706921b0c3468f9b080a070406e8e731acd06ae5ae8b4507e22b0a082c02106920f840cd85af12e204dc420877504823eac1a48dd90d8601b43468f9b0382359c25684c71c9a1412010c19b00da100408280190052035c1028021029e06ac2ac86e10a1d06ae08280cd01ae06ac12f8c8c8357041403680cd01aa025c04a83372292224c94a87cb109220243f381ab11310416129819b020a0db433b86b10e571b8435f410584a6041403684010e56184430691490c8a0f144ba836322551cae0828e8900da094c0cd8b230d621b8430786bf090a1a3c4d780bb0fe6128c2a385bc8d6301b40828253080216761b191490d61150689390d50c2e44aa13bcc1123b22c9a129c10504ee1f1c6ec867d0d06094c29e806d0802066c2b386e10c1e1bbc769872b0b5e2dcc2c2854112de16747ed89448b8345241e2427780da14f4082840103361a342e0837306da08cc1208251049e19f41a6803504ee1b840b3860f13ae02ec395877d0f5a3a0c223837b0ba6135c7d388a88f5b059c4eb80bb0dc21a0433e86830a7a10043be891306f51df683e877d0c5236d23becb89125e3e9c54e88a28b8309dc30786ef0c2201b420085c10fe625bc40945c184ee1bbc308853d020a01b420085c10c2201b429e8aa3153a16f2395c401116d17064b7892f0b3b2a7448e454195462a942dc85cd1cee114c58e8ac507da2d1a169c3c512ea440a13bc567020b066c082824904ee0b4c22fc6e10f5d0b4e08282770f8e37643418533205606dc481844722922d2a13bc105033601b42ac87c70dde10048a483c512de24da082c1051ca2066c08281370b3a14cc0a582d308be0c84036902b036e02e413b85412292246a22fc45f1abd16763418c1885a7116c4594105833601b429e8559020a0dcc1b6896d046609441a6844702ce100435683c510e63132082c19b0a6214b40a5813705a60944082860d1ad60dac32d84a70b5e2dcc43644a7982a2c22169c19b026e156425382d30b66243c55644a783361564298852d02960dac32d861306d619f434691490d023e6c61e8629098e111450e857686cf1234831419b80da066c06688411c5a23b4102802123d6035c2ce836712de296440f882d105d0d9e3da87c30f6e3bb43e04205a3d6024404989d701763e9c3d6419b80da45241028dd904921f1c33b834b0692066c662805506ce1cac35f8bd30d9641521b3c563033708146ec834b0f8e3eac0cd868311610c8689f8fd8833708143e38dd906963eac2988dd90cfa092434183490cee03d43408501094e189c0cd85c0840b081419083491f090c86102832106ce0dcc1b68297069a01b4200829104fe1df40b38417115d0d9e67e83668e570eac20086b1878a43fa1b3c06d0802452437781b701760d9c3078645082e41bc89582090c5e2f8a1b3c8c711ea23a43ea894e864308142b1427788021c6c5b087330e5607340d9420580da1a3410286c306921dd44b88b590482094412781371f56037478481c104ee3abc2cf8f1884ef09dc83a84ab0c52406c35886e684ef167c6b3420584ee0a5c13b8241049e08141908241049e3c24458432184ee0904127820500623c240368943064211344eb80b9113e366c4928e26864309dc1288241049e0814784868d0a620c84338867306ce184c35886cf122618a21b3c69d0ad10c86298827706ce01b41288241049e250c46c82051e1208cc200868d064225f438d896f087e41d47ec860108ca3bac890848d224925f655188bf9bde2a92190c68d064222fa4a1c97d040909de1b590250d060d2c82182771161240e341845f0a6522c6299845b0a01104605d9149118e22c44a889431206081c208427784ee242607b88ec84ef0dac1a5902504ee410a46cc4010fe625bc484427786e60dac298834b11b20a840cd898504ed066e1b586810cfa1a0c036868d0aee183c22286e70336140246cc6830a621a0425348d781ba407a253c5011852129c65a40f58d1a23b492e80f501a222e245bc7f312de236244ac89502cd22be24c8a6d11ad07060e08dc4913f02ec20081c5116e3e9c44f9141115d2cd6774848d2245246e4a7893d11ea252c48d9211118d14968768524961349a42224af596de26ac01a4455a3ce174c5ec8def08aa302254fd1e70e4d29260fc903a946b14a45f64a17850e23a24c8c59b1321284e3228291034527d67c58584932321f488b48c19cae254245fc42f0d09129e2538444916f22d445b88c11dda22fa476d171092e013c1b948b99f420b82450cbb31d6e2eda439cd31200d1cc63988a1e90532bd459a8c5110e6285a398cafd166e317a393c9a9188a2ce46248afe8c673a3458145778bf20a821e9cb4116050ee60f481eb0e4e496439843b79772395c5dd43b5a58e15ac6548370874314c451a42dd9142151c2a8899085a30b4404dc9fd0a8e231a036c2dd00da0a7477c406d876a0b7404d806d151239c414785770a9e159a036c06d076e0ed416e809b07420db41a681e702d6066492e43b7876a0b7404d813b028a125c068833508360a5c54f8775080d0b7604d83d305ba)))) (q (q (ReplayFast.packedGroup 6 0x447c2298c10825f01b401085012292183c1e286e7080204bc21a808509a2481a097c60f0b8a007c0168033137e13042228519025d130630784ab025d0e0634185c6848f01b48a48401078a184c4ba8247070215ac1d5912a88bf153c20b4105804204141b7d1ef0cb90416082836f09f2183c243436f8042041421989bf087a025c036840122920f141b7812e87e717cc3094097812e10ec32e438996722bfc3d78a20820b041430786448337164436f410580da100408280850a021b9c9039149078a066c26b8021020a47bc32e81e3006210dc1b791b8833700840cd8de102761a0c34087df088a19720cdc021137e15940cd41058a02008404b865d229212ac01886450712183c0368401078a1b9c0829206871346e475841058cfa041438d436f8b0613ec2cf432b8ba6115212bca6d0d62094a014c38907e6130458540218052210401088ff006205ac12b8775052e067212bc32b04ae00a4420802111fe01b401883490382145c3dc432b84ae00a4420802111fe3c1403680310692070428b85830b3e03745ac425784ae00a4420802111fe00c41a4806d0956070212bc0290eea0a5c0108b8f0a023c143468ed1039f1b0c3148f9a827f174c6314029804200a409f87c304920dbc31281cf1bb20d2c33b867d0d0641345b2413f804200a4124813f04ae0cac053845f1bb20d2c1248ed1053a1b4495f82c28b17114c1a0445f8052376409f832b0cfa1adc7694341954640a4552432b804200a4124813f0a02095e2af845e840b2a8c2de87f30f1a2a9209fc0210052092456c8dd90cfa081476987c31cb22c945b7806d22921c9c1e287c7023e1004798825707a6440c2d68453027d095e8a483c5047b18ac3be420580521f1c08f802104922b64036840108d23cc405c91490f96184c6ec834b0cee19f434187c704921f0c0b6868d06b6177c102823d212508161028257088222e212bc0d101ba097a11ec2c50656236c1618f7b21a6010c10c823d0e861bd491586ff18ca337c85a82831dc9081622082e8839f3824171412f8ac23a7c2cd887d225102e655185bd04ae4ada014c02100da1f0c05c9149005218441288d55078a0dac5928339112620dc8ec880880530084014812f00da073c102855f08be08cc1a0855b95c6276c3af8c0e868322fc8f385d30b9e228422985b918110816036855a839f183c0368021229200a41e28341025e45241e28f31039e08cc8f38c3a839f0dcc1b5811f06721f5413b40b9804201b420087c30172073c308825106d60d2c8a482c1078a183432289751f06435c84b82cb144d073e0108029039e0814370855f0d7e1a3c0368aa30dba162c50c46218dc216d222acb3918c62ddc0ed8c5c840b01b40e78aa322920d020e7c021005204bc03681cf040a156c22f823308a9156e8a48975078a46fc3d64257878a15142de4205804200a4097806d0c1e45241e28f310f823d041b9836b023e0ce48368276839f0084014812f0abe3cc48a487c10353489c61d412f8ab604ba09fd0ed0a4d04be0a18e50805301b431986110c1e06a45518257039e18cc30881a90e6201b455180210f86140409f860f0c8a10040978241131a00a44148ad50a7e44ac2d3858d06ed04be200868d06e60dac08f812f0d0619f433b834b15ea392c414865115aa43241bb41a98c6600843e1806d0a02183c322840103521fcc488820504661962102ce130d1a0dcc1b589e3212e04bc341867706962bd47258ab30c42435a0d4c0210f86073c03686330a02183c0d48233048208120d4c37306d6047c097833906962bd40d487d588a641b23e1c24f2311095e5d691dd175d04fe319861104ae1cc403680210a02183c322853d080204fc120824f131a00a43e1413f8c66184412b873100da0084280860f0c8a14f4200868d06e60dac097813f0d0619f433b834b15ea392c3e1c82916ae169a12bc0210c6601b4280860f04ae08cc120824f040b00a410247b79726244489642059bde2a9410242578c6601b401081cf0a02183c29e837306d6047c097813f06720d2c57a81a9153a47a45c841a984ae06a44ea929f15bd19668f388a0840b173c32c82048f5b45244ba8b7b1fe62c021a0cb3915fe31841a087ac80532bd45b78029155111d688f847521a91ed66f7915b18cd18ce03687b704a23cc40e7824f048208cc0109149078a14043da836d025e2bd454f86328f6b0f1419c834d0f6a09da23acbdd0f821f0c23a47cb8f8230c23e1c44f08a62f5a3e0c45108a62f0a3dbc36b06960ce40108373027e04bc0e7806d080245241e287b70582140457a860d1aaa18cc4ba86451552435c40482a9106d1ede03683c51e6209dc28087b595ea18cc91687268f5f3cbc63047ad96724764510427784ee27f20e7c06d080200840a18ad906da0904341834d0f5a2e0c1e28a71208611343d7907d171221f42cd903d1fae3e040e7899a8f5f113471384ad1ccd1eb601081431b0639423bec3610db51ac660190fe840b1b742e785b91255066e1d590fe804324240104105852e0daa010c19b00da00841a4877512e237641208251049e041435882050dc21afc33a89710dde1dd411988411f5614cc7578447036e174c45488c31c1a2462358c021069225c43ba824f033604142ac814f021e3764419425391ce3adc471410580420d244b88775049e) (ReplayFast.packedGroup 6 0xa5414d806d077a0eec0d48e5f0171041606e8c68817306ac6ca8f31017204120d5cd951e6202e420085df06e21a0c19c834d229206ac31382e913d24af41b18253123e0daa0d5d1491e6202e420081ab025e091c3b58e26848f452413b41ab888e0b4c5b7846f00b20d8c85b90e7212a21ac7bf41a980420a2414a829b06820eec1de806d035606a42008f31048e45241e283210066312c17d432180da06a42008021077a0eec1a0829505120d9414d81ab048e45241e2871b06420f4c81281671e62052c3468b2f025e14bc49289370bda11041ab87fb1a0e0b0a1abc2c10a82190c50542fb8f2a04ba123cf31080245241e282dd048e00cc3ca812f09a2134c1748a0b187a45045b442dd812a1b4406a41c1987a1b643178b7f251a2c0a0d4c06d00420ef41dd834105360a5414481ab2292070422381a91861098e4a7862f12a1091e62b8eaf1f55075617d8372835706ac2008f310172091c0978e890f2906ae123860306ca047c346835b0dde0d5c0d582630f96110409d8dc503420d8c12990bb21d63bc484c90191f0e21540ea83c884c70d5c0d586ef048e3a242ef84b916560b7416289ad0c4e16c4174805515023ddc1b1879520922f44742821705de098c3a593450dea351c58d8ef085bb06ac37791cf1eee01541bb836f05b90dde824860717a20b345754373a092181c5e882170242098a1b7c54715ba3d3c5ad436b9296114c49441ab835624321abcb5d06ae1ab21a0c021077a184c010829f06810d9e4208fab204d070601088411e4a0d24812806d03810d062ef8021077a01b437383bb0d1a0a6c14a82890a020d041b389ad0dce1a342ef834106ce2abc6ca860306921b9c55783ab0ad645248e78f7700aa0dac1b78e1713822bac4f5436f87c23dfc85b90e7212a0af40908217087a3b0a1b5c3eb07c2261415e4367875615ac3ad86e708023cc41b381c9240e45241e290b721ce425477483c909aa3dfa1b3c401017242dc873906f212a3ba4177821704c648ac37e8cf5185a3f540ba86ef20290d06373868d06ce2abc6b28f3b158e0d021b3c6e706ce1b0c1a48d57204a15a426881c19b7e07021b3c6e708020d9c76985c10e350d9e2b484012292104406a83c519520dc42a686ef1e510d0606a83b4862b241c482890a848f3a24591412f825e091c59a412fa23a3b94247911e81ab452406a80d7025d0b4e1e992270e4d09de1e98727245a09da12bc8c1129d091e248848b1dcd041623482471e6102e60d985bd020a02e2123c401048e094e2b38363223d091e3e58247204635c2123c91508a2154440e86ad1599081682084d8820b049405d409782d60652010c247012e0d243ba824112e200846f086ef00da041408f82511bb23c84361868d16b220c406880dd11da184c370837b0b4218a42da8f030a7a24bc3228963098247a41bb413b8b52066c28240f59d2e0d9c830409780420dbc123810500421a3416986110dc2081428b8db5012e03d43e3836d0c5212ac22b838081eb091c1698611040a008409d81490a2e025c360803304a6376412483890cee11a407a8256812f025c64a858284af00b41c084ad06620a846e189a084a701b412382d3020a1a3437082051b6a145c019840105821844314802d0c8a094c1b5829104fe0c5411742538d020d02102c2d3020a0084102813b0abe2aaa102c10505a61844018806d0802091c010816704ae1f1c1b9836d03ce08cc341867d24ba2a4c1bd827f0c52081426784d7070232548dc887304a640dc24d83790ae224e46f7893a86831344489425780420414169834100da1004014803102ce37643088e810e360dec31485a30392135412b4341820a0b4c123867d06f60d0426886810d06244a1a0c2d300421a0434181490c22091c23484a685a7091c322806d2292100416942478042183c12383491e421dd44b88dd91bc2183412086ef229220c41a0443d81ba4ccc8434341852e0d8c2b381b7129624a449e8ba51219095e76b905f200e2eac7b642478042091c1b681491bb20dac3068de1112a01b4200860f052e09fc1b1856714da452420083c50d6223a2123c683004201b4306860f04ae091c32e8019019a035406b8d0b13e611bc2828c9d229204be325812e84af04ec78a854e848f183c1a6806d080200840b38247086617e42f989bf06c6159c536840122920f145818d4d1609091e1a68167003e00b4307860d0d0219dc03684010042091c3e38373052e09fc72791491c46490465083630ace29b450b42478042183c03681490802159c2ce419b81ba1012082c10500420d246ec80da820b0084082836e825f02542008893101220dc44c83c51bf50416280802100660e24097806d033611742ad81050a0200840cd812f097a111c1a0806d0802440c48884c10ba62a74119845e833700842808033020a0e24097806d048e18442ad834100da100487c8257087a008404b8105025e26fc1a0806d080232542c1819b08a61eda0cdc19b09833d2c7aa425780da100401089bf068204bc01884c107020dac6f0829704fe059c2b1841704ad13064e58020868304bc0369149078a1844260844706811306036802122920f143f98611154604bc4df858b0b790e261249052825f1404306802100da04148a484010c1e3cc41e2812f012e10cc52289bf1d3e15841c383890a82)) (q (ReplayFast.packedGroup 6 0x46e2128c05b167e0532127c9191242113c4854249922a0c52123c0f70a09090629a8be10a66274c0a6423d8a263aba119d20d183508c60108b2883ab47bc77941cfa3de388406f41c181a2101c21041b7924a40320d4c0dd0805060629a8be1203904de28881371f8905e67f1895e82930d3c1fb8df70a160522082c6a10a160afc1e681051c95057e1fb888e82870cbc0d1413f836a396c52541379d0627d2099c79919bd0306178840b0ec902ae95e81b680b310e48ba8cfa80431a340369149004202ac3618841069201641d186a104e642748d38c1d20ae401408682330482093c1f583fd11060c74209863d232e10fc11e860f0c1218ac060887d0dbd0306117865102ca04fa055c02100da1a340558059068e1a8413985e51c5a1c042018fa301ba0c4c63440ab815600845d48058804303041de802100b20d1c34f8e6d195e27141d3402180b204cc09b81430352030434f8329068e0c241de8611004201b43468cef07360e5c12081871c5a284c1d285fb1c2241d40af414380b204cc09b8179018104de060869f068e0ef409b8143110609fc1d341798d3e0ef40d481d4826703041fc80588183016480286128153146425586010b05008605580a902f20d243ba8971098604cc06081c100410306055914902f20d246ec877504a202a44b8811f048208cc2618f21106206040608548829709f40a58496830314946068def180d05e60bc80a9015645240368021068e40147368caf183a047c09982330302070634f89b4835309fc60e4179815202ac4ee8058815302a428040d9a5121b6a054c0ab01521dd41a48dd904a21b0c314837b0c2503066f78c30815302ac01081c10d3e184405486c1068e1a340d4817901b2090412788d1076626ac28c80c11afd07061189149015600840e0900500da036411981ce847b1464716851e8383050c0e04231a29208f41b1823102ca070408f8a34847b02a436080ab00420d1c34681c1026e05e434780d904fe14440ab8ebf1d521612118c0ab200a00820eac021068e349c1cd40a9846202ac01080a903aa0ecc28041d583aa0e9a118c0ab004202a434f81c1068e04dc0a1888304fe0362054d14901b20944119823101522e742288bca82cb1f2c0b242318f6a02a20c0c18108a9075634f83471a4e17a20e7c32b17b637bc22a41c1815606a68d38020830306042e8865f0b72149c60641819bde2f6a0bcc7b320ea3f620bbcbff17e600020a5cc79072d05265da83e2828b166c3f4413b81ee0a82097cc6b01bd036660e80588183110c62740b98d561ab2055c3a300b102a66308bd718ba3b1c622409b893a473a02cc05900420ef4036914901362e0458289751fe5026e036809b00420ef48a483c50151026e036914900420ef402c897501360d2405583eb02960fc41f08b0105460872055c02100da0ef4054c0591d6e1eb204dc06d229200841de8b7f00b22dec2df8ab90d3218bc1a486db07d60f84151861c80b3183402c407380e606040bb8e7e80e73a640bc8fe480b300841de861300420a7c04d80ab00b2092405c83710cee3654010806d077a45241e286810fbe0a240f380a900e608f430440b98156092404d80590042052474984688157026c02c802107760ef4036829b052a3fac346836502922c8c2348437086a26f42f6856706c61bbc8a480ab08020e1c1e285410d4e28aa055d149004e03644a5409b80da00841de809b049202ac6ca8f310802016416289c90bbe0d6c14d8289158e452405c40ab80b201b4010809b2292092416289c90bbe0ef41ad829b05122b1c05584011e6202e61e287cb1dca424c85a90e51a8e085c17785e28157008402c809b04920a6c563828900da45241de8133028a0d944e485df07761a3436188410dde3ecc2ff826f0ace0d8c597813b076e0f8c060812f1d0a0754595409b80b20d0405c87df00da45244e4802107760ef4346829b052a0a246ca837108023cc41e286830cfa19dc7258b2b013602ac32d81a91f36079c26a86288353177c097909521ce42dc86a85f3087615043cb40ab8fbe02ac50d80dd1a4a11d206ac0f9161a498c19b40b980b200840369149077a27241dd829b05120edc05c840101aa0f142ff85670e360da40d4812e81731bbc05c91491656026c06cc0d917a2318c5bb831f144106a62fb82308173452429e80d9144206a405c40ab80c202ac75c41ab8d1a1b0c7cd41a996ee0fc457f414b96fe0fc4581409b8136151c609914116b502e6631915316ed016601083bd00da1a3414d8295051202e40a58d95080206a40d583c50e36375429580590c5617b4711834b1a26305c0e08d350b121fec7d383d312e626a473289588383365422682dd1d6501666ea81c11b2a274c5e681bf1b2a0f1420083710cee1a04304807300b23e9c4cd41c19b2a113416e84630b1d06ae6c180b8835300841de83bb0ace02e20a5c02100da0ef41dd814b22920f1412b8c3d1cae2dfc18889b0829700841dd8341017201b41de82950ace14b4298813702960d9434686c3108218f452685f70352073c1378367088a12548a4813b07c20a8c0d541a980da008414a80b9077a0eec1a0856706ca1a340a58137108218f40d485b3135906ae61e861f187506a63618a4d0d1e06a48a48c3d13c207020d4d149187a282c32b8dcf063e2dfa05cc0210512) (q (ReplayFast.packedGroup 6 0x532023c28504fe2b1c14582c504e601fc2b1841720ce3f3c7f7908f1dbe43842f782d5008e03ac03d8d491d6d01fe13f828b04da01fc056823280ff09cc142827f158e0dbc309869f0d0e09b42318f0900c30ab401a40078a0209cc136826705160a1413f80610ac6105c8478edf21c203ac01e80a3039230540548ffb0c92128c4f1807f0cc6267437e8789000e077406583cb071e40e40d7900e81533c5c807814503d6419a051c1511fde3f3c8338be30fb6226c1a4831f06ed018613f828b04da02a478480610a02051c195406184ce14041368f09006e14442cd851504e6184c34f827f05161a2c1ba8463029201842968055102e3c1c860820501560e3c8be80e108ca3b8480888252075018623185110d161a7c34183f500c2028c285859b050e0e644eb864503e23ee423280f509d2211c104414984e6052414040a9815209c42804287869e2bdc1f4427181b609cc30990f304da0dbc2e4418989de1932054c50104e209b413986130d3e0a14145868b04ce0a1c6b682ad006a062422d80a9023e1a7c34582bb0d0a0ce41c581f108b6191460a8f5d1d1e03d41af859b0af22984205910085774b0420189e6855b0d4c8c9428784e209b415d82730c261a7c345836f0b921a1419c861b17c20d7435b811f1aae19143458601098e0d041af8a7b14c2211a133d14907460462119c0611c51048609087a4826f166c09b91168437333c46341b98cea0d6a0a2d00f1dbe0dd41438fcf0c8e03f48f0413788ca298409385908233046414e83a91ce2051208cc1b9075208cc350814504e60fec10d811914a64a54156860882330ea40dc83fb026e4af4960811904ce14d494a836322321ab47f7826284cf06e41d481450dca379c1fd81370ace1a2c6924233826e184a10dc3a91ce106e6539814482bf42ac27190b082930e4c1b44145826e0ea420485690a9a05140e4814907ee184c2ef86a104e60c240af925d06e642741a981e715e2051c24b8335052e28020afc3a920ce06e48578edf02be03a419789a7034e433426d821a837307ac0f4900f15ee40e20afc37506e2201a0a2c1370a9a15a41d4840906ea051492e8f7502be0fec1fb906701ca184c2ef86a104e60c2485781b9058a0cbc87082ef062906e61d4840906ea0aec8668a69197a1d8c5af88ea818b0bbc062415f8a9a15a40a4c1490c25051609b854d0ad205143094157a292234a0a2c3a91bfa0dd435082731f3a0c240a48145219a1f84467832f0cca201a0a2c3a904e642bc7ce8edf06ea0f4491586fd20ce33d47e783292582055c0a68ab500aa05120a4c3a904e642bc35083091f3a177c204837521fe289420d8b1115ee0cbc4d3874f20721da4866413787521b8c6f3869f0d0e183c1c383a90612057c32281370292073c0a88267081206e492e829d052e0a2c1b2823306ce3f0c7de8fa51f7600047d881cd12f10d9e44d832112ed06e61d4813702921a7c343860f070e0da41f581cf02a2275c49783a9039e183c0dc432185aa18c42f7427585aa2e842f741b9864209d209bc3a90d3e183c37191a30d0e158c1c383fb076a0d9409b8d572356037c1b48de7037107c62cd864512222e4c88d41b987521a7c1cd83530c1e19148d185630dc646ac1dd81c90612099c3438409037218a42cd8e3706ce07c443c838908ca24ac305863112c50e26770910920d229641c4413787521b8c6f383a9076a1a7c343860f06d20e6c1a9833904ce468c2b181372412166c20483ab066a0a741db811f249e053401b83bd06be29821dec1f11dc241a471e8a590e150eee24b80cf1f810ede2cd89d708ca3b84834903b15323f421dac28507570ea456043418a220d021c3c3a9070d0e9e91d91ad05c90e963129058870318942e182450bb90a064b28280827f118409f41cf8d3e0e020a4ca89039e05242b343a38c2218344ba865118790e2601f870a870f1b8c20f43258d420c921c0c6e110310dde54e88f6840b081428041b99b6a06e43144373a582079a1b8d2c11e2d05268d1868702910dae4ac8123118d05261b5814884eb468c2ac853d0c1e008413a8a9d06e22e6483c8a5084eb09d472e89ee86e32a744f1427594f629bc5358275136d0da6332919125790d06119834084cf0d3c1fb8266826f0da409b436f85ea11321aad075096905e61aa8ebe82931b940a48e7123560cbc0d384fd02f10dae3608e71065e0cb469243698cfe294c57b89f486cf11341ae917682930fdc6a08148839f1b947388fa9065e0cb411781ce837314446b680a913ea116c0dc41cf8dca39c48d5832d039e05e21b2c69f0d0e0d6e33f868318a50d5e57b83408153366c2888d6d026a02a401a4351847a15d423181470a750ca61a9810d06510d3600d8be10d06220a1a5c76b190a13621a4c239063e2902011c64f00450d1e91385d3205229ec11c8a22868314444fa432b88c6286a194c2732139016e02d8258864b4274086888286430b5475b85ee815b02b4714431d856e009218aced506490c4600c802d08de27e2140c40305010c26017835104da220a151c0af1b220a8c0f142fb81ca32ca16ed1d3083d0b4e26884d31266458a0fac32f1ab507c60f88a491fc107c60f881f520210a8e08789e484ef3fec4f2902084df04e41f242578ef21aec0f0425384d20a6c5b641cf8a22073a0bcd21f02f2) (ReplayFast.packedGroup 6 0x428405090810f420a4c25c81c9039a462c0bed17d2069028616785db097205f416280a086573aec03190af007216bc0b08f4700ba140425c87a10142420416282c90bb605f485040638922123c854806321550c660f78319216242bc248848f21520c3664490aa82131bfc93581d1021215cc2339081058a0c34850431983de20ec8584301830e4b02112c0f703ff3aec112904a819b03dc75d80f31eae00e482580e103fe0c647a380cd044a01f2066c3192156139418090b101f2428c17980f71d7601940798f570112412c07086fd019a1e040f4903486330c0485881ff215203e485182f301ee3aec03280f31eae00e482583190ed642b427084bb11f640d40668cde860307fc07c90a305e603dc75d806501e63d5c01c80892096038427381ef1cf221dc1808f4725ae0c6607b80d302da32e43fc43019d76412c55b822582da1fe40bd8300819b1bfc93586fd03fe42a407c90a305e603dc75d806501e63d5c01c8089209603840668ecb0f02429c0f58ff7022a089425d90ad0afe2a0c8f281c908ce0a8e1ee90a0844b028404f82c9039245f485040cd81a2033427284e1215642b491c857f045e16620ffc0f921460bcc07b8ebb00ca03cc7ab80390112412c0708d9d1b3e321485584e5054642bc2478fb70dfa1bfc3828ecb0f0249ac3b390a703de07a40f590b1206a3fdc112908105260b340ff422581ee08940cf8af6844b045407b80cd1c360e341c88e2b087208948ba884d0afa2afa151cc852156139407c90a305e603dc75d806501e63d5c01c8089209603841518e7910ee4b5c67a816d0ff20c069608fbc8547412c0f782779a0642c2126c60f17f1050e3078c550c8a050a121c00d158e2a547d741b593662a5a09fc3b90e6500d634480af006a24cc8a64035863200d43628d911e7a043c04980af0d1204fc121845d12c2291483a83df1c6d04fe56383011e7a024c09f80af03920b1414e822f0536008430882770ac23a7c0b6856e806b3cf40498675063209345638301006a06d42548330836b120c2c1403586323cf40498d91021e19cc521824d036a117401a82b7237109de6c88f3d021e02bc31282a304ee0e040dd83a486531b5c2d54325a002364218cc24d1d890c561d48de6860713148ac80810a02312c23489d3247a36ea16ac0e9188d0b3e2ed8468857f122c545877b0ede155a152c70f09be023c07285730666082c11a82a506320b3a15dc429097613c451c809e855b13b406f426b8a622792114c26b045243c214cc01d179d0a1e0468cd285030f04276828104d232d2140d1ef199509ce14e8ee30bce0a1475d42658ada166a097c1a7025d095607f8571133d091684890e3059a3de206cc255048a2e5c06c86931739036606c8611172903661228b972512036458c8265173609c61f7860484cb09149448b4304ca09149448b970dc62e6c3188def04720f0c4f18fbf1a8103665cc8f0104e22d0c5cc9149173a31541f58245172e18dc06c4271973209145cb8637251209c47f88aba84e309147fa8b9684cb1aa45ce425580422942122c60f160d090e12a82450069056607e81588467179c2729276843701ac04784dd24f1082617787a483e302b40f341af81b60afa0bfcedd1dc215c4745417d8442008412c417990f2079a0b9c40101090526372871680af015c16f9166828f039c66d414587b60d6209bc17f19bd04861ed8e36802348bc90c84e300221f12082c91f12a604140b9817d1ce904164a98c431cc503d67ef85a080e701cc79440cb8d861004014871a8173121c24280d308f502ae34f872a815301940358eda8147139c272911080c302e4003404785de0482003c00704ce0dd403080470bbe1a8430783090a9a42bc4c88dfd0372028c1948325156a0d3c0e480a90c92054c8a384cb220e00dc8478f7502ca12e40558af11dbd02ae13280e314aa1d2a054cbe101522f02051c60f0a9a26447e78da711a62bb4307854d132237f40dc8da71f9e234c6b986a106123f3c76f803b0c1e369c46981c91bfa42bc1ba85010dce12e48a680a31cd23dd4071809f020a1c341ce90cc8147423c7f7821a808f01840038267008e184c030800704ce1a7c1b2830901460544055925d015b090c57840ab81561a7c18480a3082e443c3249107084e42bc1ba84a30f7a28fa051c69f069a028c1a8850081530d5c0db91a50729028e17a814d0c363e52023c0a30a9a011c4c840a38d3e0d9435f86cb0a6a105c7e780a324ba0a7414b81e7133a0ba444d40a38a6a105c7e7813701463c5c0548d73072a46b487040a3882e3f3c1908a3e80c315a430780070ad21a7c2b1826700c202b4576804f026a125c44180d1069e028a056c0610ad21a7c0038267015a2bcc02782f51e3502b62b4856306ca1a7c18486870a72014c24b817918f20d3c87984390b91018613380070ad2158c03080f5019602b207ac69f06120d9434385391e2e0e54529839b21e61a440f091a5235a0a646b38a9b0541018613380070ad2018405685630ad2032e35b898f0a0102b634f830900b60a840bc92c114ba46b2030c0070ad20d9434f83090d0e158c280836f06ba0182055c653090e43cc06e80a3880605e2023cda71f9e32945f64007800e011c280407f82f641a2023c2730c261a7c343826d050a09fc563804702a20c0c02a8f09055a))))) (q (q (q (ReplayFast.packedGroup 6 0x140a3873a8023062c65c4003800600c402a87952155000e02a90ab009642a400890af000603642488ebb009e00840aa85330a261e5202bc03f1f6d015600890af00960d04854404b81b232148558045215a137400189e91eae0224035805d002242bc0be85a303fe123c75d819d02160a5c14e8ff70042412c84090a303d6010c1668cad039a40d4751849d0262359c2cb84b9048d0116050808080230044022804b215201742988433139e2854311834a809702840be8b2d1d7601147ab803901c607fc2d7904b2162012c85684df085212ec02a9035018e015c3c240c7a15a000c24f809f8ada127202bc87719bd01560e682ba80971dac0084045814205f40018d9d1b3e493c21886271f35004685580a102fa000c59685af20960044854805d13d214c47ab8045030e157c7fb8349142a11a48c5896924ae00b42eb81b7035645240e280e11335011600189e91eae14c402e817d0b5e42c482581ff07423ddc0a784c5206a307c85681cd0ae2229a008c17d209616bc85880a1165a3aec07490ab03fe123401f807d0dfa00441808ff68007011485480031eae412c0ee903503d205f40e485a303fe02846ce8d9f00963aec01f80e9041a1cfc43b807d09223d1c85784eb0a0a13547cd404b80063d5c0ee903500aa07240be80a1009613ac24b81831fee141408185a31b3a367c26484d5215a459c858857109be267a025c383215e011485480031eae077481a817d1b3a367c855848b0096132426a90ad22ce42c42c38eb4809701148548427070642bc245806b00063d5c82581dd206a07a40458055039205f40ff80a11b3a367c05a805710560b6c8c0916721024284858804b04322a2c2ec87770a3a1bb415f822480af168c0ff80a1214603b4106873f24e22a2c3b690b0808b000c7ab904b03ba40d40f48055039205f405084d3190a011475d8351053a067485790a30a0a3fdc07684ed020622b48584045a156168c0ff8d9d1b3e03a4106873f0e8221dc022908117be30b424790a3215e20ac7cd40458c76134c6ce8d9f0be20b6402b90a32142057c5a74003813e40d482580031d760114854817d1b3a367c06390af0a623e6c26885d708d1031e04980e30392168c0ff80a1190a42ac2478ab70dfe1c0c9358741041a1c540f690b1214e13b47858ccb2142119c851409f81323f9a001c0452152042c09e8003065642aa001c045215206747fb81c903fe05f42d180c720961cdc39e926b0e7e48fc39d81eb00ce042c09e80a106a22a24044815b000632b404f82c50972285421a90ad0a0a137406e84ef0f020cdc85982f32145011602280c781ca412a022c17d0142031c85781391fee2cb402284470392168c0ff80a11d76412c08e87368273031c18090ae823b1cfc39e887724d62adc04f8f47021b12e48b940c7888e36746cf853d018e3fdc086811d1d760afc0c1902b037214ca08ed03502fa168c0ff8491156e1c0c3a08ae7209504360638ff70392412c08690ab0916109c08e84b9097642b409c8ebb0b2642c42bf92688273060c57b411d808a07fc1a687131d76147415f410da096024c0638ff7021a01140e4817d0b4607fc0508d9d1b3e0d5c25c809f0e1e1d0410681ef03da42c485384f71b724b041c683911f7204e45c6843f023a0f52063c17d0a7a2a2402281c905921dec38780c7013e42ac25c835789d60d4e0508504859307240be85a303fe1d0439b904a818f109c24580450b4607fc23e8479150e177c06384e5215a42cc8258cad058a2bec85182c91a6642821a6cab701c6339a18cc2eb01bd0afe086804f03060c620bec0a102fa2cb406c835301420d320bec17d057e3a7c85742bf814245ac85886a5215e412c1a990a903fe02842d282bf21561dac856842909be1e4c75d803f092203a403e8b930dfa15b43b9849f097231f21a9c17d06a642bc74f83572162412c30785a5184e2e846114357814245aa1a9c50109a205f42b08d9d1b3e40ca1a8c191019d0d2675d81ff09a63d5c26290ad06a2137421680e3192212e41a4847f19be07ac37e8477245e1dcc0ae84a10d3616fc31c85ea86933aec071803903fe1c1a19cc5d5077d0cae02e89cf08661834242423d9bc615520bec501067205f4855823d0f2905f619c823d215e05f41a490a882fb412c19c90af0a3a07fc26290ad085a05f40ce8ebb091e176430090b0833b060c085417d898a42b426e84d319223d5c825806b067242bc25c851d01420d4c098848f065504c68258ff703d603940ff8131027a067414b829d2102428c02187a1059a1c34384821f247e3b2c1768ab1214e05f48504353885a07fc2ec8cb104ca42c21a8c87b156d0ce625c853121520e0c75d851d0142412c19c834da2ba3d1a1a4c79521560d0624580d8867303a401f81ff00fa1bfc3a28e9108b242ac212879483ff07fc82543338042099c0b4411382a2053408985328657033c75d41ff82da02840ff8ebb06563fdc0b78a291f790cae0ff8ebb02da028457792bc83ff01d40ff43198042054a112c1031fed051e856808f1d9504260b090b281c3073481a40cd83a233943f640a181e603dc7ab8ebb044a337c06690b301ee3aec82580f31eae03e485180e101a6034437e86ff10ee49ac06c831900c642bc0848fbd06564a2c75d8065007202247a3815f0a6201747658147214e) (ReplayFast.packedGroup 6 0x36a48514071801e42cc13b90af009a122c0b090aa809b003c859804f214e07b413b90af21620114856808f00063ef4050804d1d7600ec07480bf1a520bda026c04f214e0264038804d05e2014a038c277216201ac85590af00063ef46448795215214dc290884a809b42c400790b309f6013c85381ed008a42b404780a125661bdc3c0926b0ece1cec04e8f570122013403881c901620b1406f83070c32428a038c1ed008a42b404787810e7607fc0388052813b07b40018fbd03fe07442b9807104160b14851840915f5003e02790a703da09dc85790b1008a42b404780031f7a07fc31582ff001e42a404e8f57008203940e880c7017e3224855806b085a37c469e82730e7601c485140bf80ca02fa063c00f215209dc85790b1018e3aec247830c818f02747ab80031f7a0744072800f2152013c85382ff03da42c402290ad011e07fc64490ab00d64acc623926b0b460a5c0668572817f47147db409d801e42a485880a11b3a367c276863b09a6097c8b38502801f013c85382ff03da09dc8578045215a023c02b8ebb001e01ac8558447013902ce25d8106801f0114856808f04ee42bc02790a703da0bfc02b8ebb088e003c24590ab013b429c13b90af2162000c14e853b2146106c64a840b0c1e2762007c045215a023c13b90af009e429c0f682ff00ae3aec007809981da014a007c045215a023c0f682ff00ae3aec21480031f7a148402481ff24f24acc69e87250ee2222c39d8459097212ec7ab804d10de03bc0e482c500e22cf4851800f23020abc850405780ca124407491c500ad013e13b90af2162011485680031f7a02842768f0b2142013c85480490a4210a404c8ebb033e019424880e900ae1bf437f88770ee61d1422c84bb1eae024464c90b3050e21d40f481eb0ada40d47fb91e5022a3ee40b3409980063ef413b90af009e42a429090b1008a42b40ff80a1013242cc68e8c991eae024c25d810701fe40d204cc0031f7a013c8548049216202842768f0b2142011485682f90132332c0498091206a077c2258f570f3e12ec47d4099808a42b48508617215202848518297210238743ae81c71bba0022027d0b1009e3aec05084ed1e16428414b829d2102428c04c92972165026610c8045215a000c7de80a10c2e1c4436a8f56809f09dc857804f091e04aa027c0e900063ef401d90b1014213b478590a104ee42bc7db86ff24d6013c7ab81d1013a119c76082912145013e37f91ed0dfa1d540018fbd007602842768f0b2142011485681ff012218ec4f48c99055a332c16281c921663d0c17590a3055e0ac470e800f162501163b580991eae412c0018fbd03a201148548049009e07fc0a784b9023a3aec7a3834c813313240a740818ada4c4a02acebb00a70a74851404f800602047ab8055009a013c04c90a9099a014a04cc0c701023d5c02a804d01420262027c0811eae015402680a1009e026626480b2809f02fc85890af215601540018fbd013240d407f81ff0392013c0984055817e42c404c903501023d5c85780a11d7613a4264876b2156123c07081c90a0e0152070c0031f7a07fc4f491492152148411e8a8a817f02047ab84c900063ef405f90a909e6026481a80811eae42bc070801f009a12bc75d856d09221c7482540e1817e42a40408f57014202cc063c1c92096000c7de90af013240d407f81ff167a1c9407040bf813202047ab80030142078469a409981023d5c24a84c9013242c405f81c910de3aec0ad80e9209502fe0408f57013242c426484e9215e412c25885a500063ef40ff8425086a10ec85490ab0a42122c05f40998afe0aca040d0af00063ef404c8041209603940e880812162031c81a857f22b242a429081031fee2fa42d187a28207079c54140c7a096000c7de81d1215e03fc0f480e10e4a1c7c06390a90e7a45649118e5481c31cfc0814081892a05f40018fbd215e07fc07281ef03a2169410680e10e7e42a4938808082fb3aec071815ba15a42bc0018fbd1d7600ec0ff807b0dfa486402290a901032a2c040412d80063ef401d81ff09d213ac85690ab091e01f643d807c8257321485540cda1020b3485180031f7a01040ff829d0a023aec25c80e32061014e21a874722d100560f580031f7a03f403381d101ca010404781ff01421fb40668729247e45ec2d1926b23da1cfc3c7812d025612e425d851d2152014c23585e1084a42c41528014823b132408e8f570e1a1c3c935808901ca1c9491f874102fa40d43b5815a82fb03940018fbd03a2051c0ff82ab0a3a2ac47fb818b0ac5056e0ad857f24e9057e3f68ff682b742ac03580a12162057c0f792b305d63c4a0a7c4e906a5051e0ff85a30b5e08340f790b08273000c67a8fbc818f000c7de81cb01fe07fc85780c7167a3aec098c0e1215104760018fbd097213243c78f568207028478984e900063ef439a86f90206428c7868305079d040e0018fbd01fe07a439a81b10ada02847898103216604748c390aa823b07a4045806b09ca002a081c1ff060e0c4c8518071214d038621a80530f4d031e0018fbd01d21c5427a90b1215232248ac90ab0ada123c38e40c18ada4562040c76b215501c6076863480ab000c7de80ff09c607fc4cf856d22b242a4027ca8b17162cf2025c0a109de3c2a002c0031f7a07fc0508071081603047ab8211058a)) (q (ReplayFast.packedGroup 6 0x1efa0adc08b011235843ec414f828e21c4061855f0ab201b40458089102a056c3dd414b818601b42ac855f011602240a588150f76053c0add18d0fb9053e061806d0ab2157c162816082970b14061806d0ab2157c343814b029e20443e99163002e056a0a7c0c30abe01b40a582c50ab2053c0b087aa829f02240468471029d058600b815b02bf20041bd414f818614f42bd86870dca01340a7415b811a34e41a28748829f217c431884f0c4636d20a5c08b011235840ec8125824a232a0a3c861028e371c42f4147828e22446d88896828f008440086c11ba105168a481648287472420d41398032274209ac6c302e504c60578204825b03e42808627040904ae95d82e880a31b0c028842e823b437c87d840b20c5046e18e80da822b0dac4dd41139a2e0602088c51124f504368e588ee81870f0c06141079196096c4774045913a01144b5812712b503863088a7681870384061802114f9030e06180e10c2230ba061c0e10186468c08380ff1cba271a070c10d01c218c47cf410d8dc6038431886bf0d1e3efc371841c82131344280410781862032070c78301c2468c061880d15c9040e72e8c5a81ff1b8c6f340e18f0603360108a788187033437186bf023e19d43c180c30a6a2f9a061c6e30d7e19dc08f836d0f06033453c8127018624c2066c6e3019a1afc33b811f06da19d429a86e314ca18445f58be51d6e0fac6a0894d13dd033637186bf0cee047c1b680cd174229f2066c1270186031e5d0893481871b8c8d18d7b1da1026e01781350222026a05fc1271e7d001e34f86a50762184400386c50d7d02f6089853a81670eb421740a1917a189c05080b302863742059c6e10d0e26b43078401076202f2050c8bd0142315434386e1135a183c05980bd839e02f44788923067a485c19288aa817b1a5c477827111f102ce05d88f91d6e238c433809c814322f43708687135a31541d8914d01760c9a02ec05d05ea053419c9136813b0fc487e840f0646018a04cc11b028901f68a48a9680a301440a54071842e3b0a031c33b1fe64a344bf837d09ce07bc96640578a7a2a7202ac8c71376049c4fe40538df62572027c02111950136956804b889e0362024c02f037901160928123146100ee079804e802f49740f840158066007c12c4011949e3b8a007c999001e00545aa400f8812005c4cc801117f200840078a66802f183c4cc401597fa1b8c12683c3134500463088bf6801f2ff45aa801115a6076c590834f001d00465f7823b046e08e481485b910ae216419d869b00f2203421581010de21d640088b2107da31bc206840f06fe0c8c0e58be880230c6c1e58dcb1f122fea007ce0b17f5000e001904a800b0f7444740038076005400290a9001e011485680031f7a01247ab80e509761e3c386870924d648fc00b804d0fda01948558ff71d7613ac008404980760054002800f03de011485680031f7a014c85580490436015491f804b1e8d014e029803a80ab005400781ef008a42b402485fd0435014e0508d9d1b3e1e5400f84eb19fe013e26a825f1b59013600a8045215a003c26f81ef011e01ac02492b280972a840af404981d203b402a403b802a011485680052152003c26f81ef011e42bc02b8ebb01b2122c8558793215e00148548045215a000c7de8521001e00ec81a808f09be07bc00a80571d760134024856d1f3214ec06c848b215613ac0e485a503fe0284544829d0a0a428c52280ed188e216c41c831f0fe90126857804b0f16000c7de8045215a003c00290a909be14842d2842903fe02842ca85530f22122c9a280488097011485680052152003c26f8429014248643b98a8b0093127c08690aa807703fc0e585710e3e0a345424015817a000c7de80052152012402290ad03fe00547fb803b1d76012c8558f4700f9012e17580a109d61e540168cea807700547fb805301420bc417682f3214e428485980950e31005606182eb008a42b400290a90852000c7de8049001e07bc04781ff01fa1fb4640803b1d7600547ab804f0096428a027c215051e420410c90a105ae0af2025c2f105da0bcc85390a1009642ca01dd17b0e0604e2002c0031f7a00147fb87ed22f61c0c01d8cf51d7500ee0028ff700063ef43f6923f0e7e013c0ff803b017a1cdc2d18045215a00547ab84d30a0100ee00780051fee000c7de80fd008a42b426f81ef011e07fc7198b7901d20152002c04f008a42b400784df03de023c0018fbd03fe001475d803b01d2018c81a8093013242bc038856d23ca4b5c04980a105d6037c27790b305fe0be415190a6813303a40328045215a003c26f81ef011e07fc05085a5025a0c6416a4071990a42ac0028ebb01d2000c7de804f008a42b467a86fd0e061dcc3a08b33028e12e428040639d76000c7de8045215a23540074005809e0114856800f09be000c7de810b031642bc2d2800504aa40d2002c0930256003c085818b215e16940278045215a137c0f7808f03fe02840358297053a420485180ed000a311c85382f30e3242ca027c0031f7a07240e889e91ead003e02290ad001e137485584e1021101360018fbd215e148402290ad03fe3fdc0cc80fd24ba02cc7ab400f801e42cc13b90af009a018c75d8099009e429c0f690b1008a42b404780a100e242a46448d292156428417b806b0dee1d9c14b829d2102) (q (ReplayFast.packedGroup 6 0x12446ed413781b2017c2ef800d0d121a2c0b28c8b1bda366424892651bb648ac269843316461bf4661813719e5059625c805f0d9a05941a5418383061244641886b18d9060e6d2886b1999059600680390aee03646e1898b02ca36942488c8282cb177c10b8d430e9648ac9a286fd028a325c6498cab193e10a427084a122921a1c34585ad0a42151c63882631882061463a41458d0e1a2c2488c2d1c3e15442a3810f8b5a304206ac00d00be17cc2fc85df194637947078e3b1b5e03ac932886b0e9632f466b934501e6370c4c591731c5e386425c842909c2127c0b2856d24f638e2053c00d0a12140405380f3016237946d7886b19ad02c606c868b021e18b202fc689176100fe0b6800d032606346388cf319da33e43698ce080730a5413f803f1be6323c032800d1ba603ac344868b0d1a000c177805f059e3bdc6fa84b9098a025400a8df900720b1426e8133043e35740fe820112cd00fe647803f0162380c0068dd30d0e1a2c13f800301aa03642488dfd0ed615842b38df90b5e05b42708dff1aba07bc0c140d58d1219ac33386871c9d02c600c8c8f1bea00b624680d880331a2434383f2801b072c006802d003213ac198402d801a1e54344868d002a00b204acdf309a6331a018c687146500b60068c85005a1e5400f803101f21a1c34586cd05360a1469d8c29069602c404a816d06c628ba04ac1c90b46357407c86670cde1a1c1098751081203545869149072e0f140b58d20805b00fc01e8d80801b006400688c880331a24345868d0056025400c802d012211bc0e9825903ae05140ec8ccc828b1a2c34486cd06221a1c0a241d99b020b2c6e041d783a61a2c34480d90ffe200c91687f683a71b3414882e6839b452449b41cb85360a7464741b78c6e06da0e3cc590c5e316a0dbc63118bd05ce010826682031b0c1bd80da80f31a5c2dc80791fe620341f8885d081e43f408086410c7e05bc0b941ab8d860dea002c72d0009043e2a281aa811f270c04782c71ed103fe8c780a51199018e1408d5a80af05b41358f4880a306c40db81b100c601445f3805712620ecc61180cd821e036202bc063076201445f3802114f2150c61180ab00ae0362028c06300a230d41d98c2301fe2d8c0668997040e466c0e2c3290ca1033602886551fd230ca028c0630d3e03fc01085cb019a21a41d881cf0612018436186c70cfa0144217925d20b106f67f9928d09ce0fc419d840d081e25fc1be80ed03de05f2031c0ff16c62b941f8802114f2103420780ed00c503360668a05037a30fc61541bd8c2206c207fc1b101fe06de3088c2a81ff008453c80ff187e281207fc1b1078603fa0d8d149186d06ae2a5800e813b19ac3449046800b001404e4063800a018a0cfc005046506760028d228333001488a4183800a12920c0c0051d95002e002800a82fb00149664173800a2de20b3c00524ed05960028e4482c30014374415f800a49e20adc0050f0d053e00288f2829700148ed414793ae065449b412d88c63c22090c58d15c1043e29f8a9c815f1564061408f93861854165908a811b1b242108b1481171a2c343856681133c7c477408787d63c1a01ac4d703c6079c087826a800b45240a38005006a1fc44388089011a0084407847102b5001601a8087000a00843f54005810e00d4002808b03ae1ff2045c087006a20140438005006a022c04480af0f62080c04740af810e00d443883b30fde183c3968866811f048c0e94087810e21c4044808d1b2e11c40a540878042365c40d4005828e00143eb80350f9a365c3f2403590e200140b28035010e023c0578db102be21fa057cd5103ae1f62047c087111a02bc4388121000a0594047808d1a7e269444341218dc22202057c0051df9021e0a388431b62211201ac147011e023401a88430c3e211201ac871000a0594313837b006a36c43f181d710fd00d67b1800590e2051c0a7800501b6209c0b9808b011a0f5a002c121015e00d4044808f011a3d8400280871efa31e47854087811e00d404480af02c23e44096808682c302bc044808f006a00148d7817c8243001405780350112023c06e840302f900d600280af02c200d4044808d235e05cc7af4035815e28dc044808d1982001401a868702ce46b420081211f5e1a7c1aa4167811202bc0468f67025a06020b0c005006a3f7491d8167025a02bc04580891e6904b601a859a800b058479e80af006a058436180050d0e2abc262812d1f5e0f7c64e86af20e900160478089011a3d845e382b7056a001494a8f7d1f22166c04341819eca1b5c7af40878dae3e3a01ac0af1d9e00840b08087015e00d2043c08b011a20d41ec8a7a806b021c1218627006a0e9c0478089011a05cc7c1862f1a7e221a0becf7d02e720f41f78826815f02bc0b0cd51011e0234428414f82c2053c0af4167a00646e20a7c08f0112023436186c11a72059c660814f19a9059e69c83430d821b0c05792dd000a0b0c04280dd096505860478089011a057c69c834525b5057e010815e82b7184441f414b8c22221a0a3c14710e2030c2af855900da052c00b808f011a057c36186c11a721d243ab814fa00646ea0a5c14710e201b40a78165029620446e8414b82ca052c061806d0abe14f437281671dde05840ad4167811602246b087cc82cb483469c41618d0e20046da804d0af6) (ReplayFast.packedGroup 6 0x1f68a4860d12e9010e021807c836f06dc0e341d38a223fe20e5c6c3069e01e20e2cd9b1ff105c633d817082c7160c7fc414b90da3fe209fd1ef04d239c4182822e807f00fc362829f1bcd00fe01f86c7065e0b8c95486c5058a10243a6873900d20bbc09f842124fe48a40b1814a807f1b140fa8297085e1b040e2808505660cbc04286c10d8e1b0c0de812b05ca12dc80180dd153600fc25941c58d821b0c162895f082a09ec12b813f05b21d34930922924fe083c204933309b6052a0decffd07861b9418a9149065e2db41f58c3b22920d846e78c3c83730604578419d8cfa1f3c6de41998fa23fe2050c0a1118906563ed804520ee226a0c9c8a9205222aa0c6c139045e01720c1cb670306183c0c2cba100a1060e8a48b6880130024379418180123fb20bec0091e390166004805880bb002402e417580123caa0b8c0090371059e00482d282cb00241fa414f801208c20a2c0091e0504de0048aae8263002420c40ff80122c5a075c00916f90356004914c816300241df40a78012458a04ec00904550256004822c812300248ba408d8012459a045c0090d9d01e6004868480e329fc091899a80df4b0495e85150a71017e004910d0461010e3178a7a807f03fc098403d88a20362018c45301b1006603c81bc80270714207400d935a002601e8043001200346e980191c06036401886890d0e1a2c00984eb1be60a5c1458d79000630543b584811d3e177c6fc84252292351427087cb0e9612e49a2849f0ada00c429e86c90a1d00c6004805f053e00fc0c5803080bf017c01f40438032010a02fc05f0b5e342202fc6890d0e184c2ef8009052e0064006829f051635e47018d1f1bfe374c00184e703f206646ae40438012199c343828b013900fe004829f1bf9006600c803d853e002201cc0f7047d0066277800901ee00346e986890d0e141414b80190c2635e46fa828b0bbe000c4358d45198e02543a98dc3084e1dfc6fc84dd08fd004e345868908d21b344c5834a8013004c01c800d0d121b2434380d9007a184c2ef803f1916328c63f8043192e122c64d84eb0be617e46558c831a8a029c435874b18da4d1404880f31b86141464f84b90012321c18582ad0b69010e63f8ca3001a322c344868b0d9a11a426984b906220ba463680b10f4213f427f870d197a037c6a2830f190500fe3448687007200f430985df01b200fc27581370d121a1c01c803d0c26177c01f84eb18ee0364009803d0d121a1c01c86130bbe00fc2f985f9008612440b28da51a8a48ac37e8144808713ac0068de51c7636bc038886b0e96335c9a280f31b86262c2828e2f1c3212e40048f0b1b9100fe06c800d0d121a2c0c18185039500f634486870c26010c01f8013007a00e400685df00be39241508deb061e101202fc00d0512035402f8d751ab237b46cc8d1b09ce352c0a7405f80ca03ac02f8d4f1b2635bc68881ef09ce002c0b38175154d017e02f84e709be36dc71a886b1b86337202fc0eb00be354c68681f902f9017e07581ef02fa36dc68a82f3029d010e94b8012807f004c01e8039008600fc0098039001a1a2434380d101ba0c4c185830f0a1216bc3098d8f1bd236cc71f8dcd0bbe21ac3cb8cd90c2e370c718404380720034343868b06ea37ac15083af070a15ac2d78de91ad236cc3cd8d2e807f00343448687007e010c6c78de91ad2184c14485df1b66351491586fd185a33d40ba8d050ef234ba021c6870d1616bc7b58404807f00347248404807b31ec68485af194e00f40f786890d0e184c2ef803918fe00346458c8310d6066463684df1b86327a009c043002600e463f8c93001a322c02f85df18f607b401e8c8310d6066463684db01e6370c2848c9f0b5e137c653403d8512323a009c1710086017c2ef8039031a00f468485a30b5e004c0ca808a8027003436484210cce19bc144839f162a05b401f806f01d630b437e870324561d046a28db31aa636840fd801280df00346eb8d591b3201bc68d403d823e0034333866f007a17e42bb839f007e023201ec00d01b2022c0b681930bea00f42468df4807b00340c08ddf007a38520c0c00d0302375c6ac8ded1a36139417f814e8303019461686fd007a381c6b18e1f09ca060201ec6890d161a34234847309a634640e48c2d0dfe49ac01e82931992343c65b418d8d0e010c345856701b205c401e804300be00e4006866f02da3ab40c685770bea074c6fa848d1c0e376c70f8d6303da06720e9c6890d1611cc0b541718086017c01c800d0d121a2c6ba8d7d05e203640e98d85091a36042348473098a134c6c48cbb09ba05c468892bd02da25540f68d4e82e300346ba82f10d121a340fb817112aa28ec67441d3801a35d407585f90aee35bc06a8d11089205d46a740d58d0e1a2c0c685668087035402f85df00720034344868b01b2060c0218ca303973794712848d1c3211a42698cd71bfa21ac1448dae8087036401c800d0d121a2c0c28c8b1926326c178806b0916325c23484c509a612e464f8c6d09ba010c07382cd043e07b463d418581b2003434486870d161b34248848f1c2a377c23484d309720ba466882cd026605b4168418398fe36142478d8c81ab00e427580d901aa31fc09bcd8d092231dc6c040d580be1a2406c85f90be613ac2ef868b01aa04dc282846901e6060c0b2c00d1916)))) (q (q (ReplayFast.packedGroup 6 0x16344c9404980fa0f0c024805913d201f43718de700fa0124061855d02163214054842f0a6214ac02c806d015e147429e84090212483c2808f59060612e4410833313ae232c359805f00e216ec7d88e4120c641147a29065163e03f466f8133085a1bf411a816080e3275c0388e6b1ca62dc473e4071963e3bd403d86fd0dfe1dcc93580711f9600047e68823166607f47d2407195321e3c7998f711ee607f4599406f8c2201f2024c07d0186012414e86bd1581012603e80c30d7a0164036855d015e01240e286110a722084037867b0d061a5408c89d700fa02bc06182650aba14f40b3807107c60fac0da407180fa030c05786bd00e232d40a1850880e301f4061855d00da232c37186bd1bce1844750841b050a0de4038404980fa030c03680590aba04e402480b302e5012603e80c30dc61af420f807d0dc6030c35e8de700b2183c036855d0532184412881b1065a0cd4057804922d605f6789820c809301f406186bd0c1e0164036855d05321b8c6f3861104a206c40be82f5034a0fac19683350dde1214057853d04ca3c4c02481b51d2a069c0de8b8702fd06f60169286836b059c2d38941127e12fc46f417d9d4205f20d2c07d1eb206920d8c7c9083506b68a5850082fb01f405786e30a1232d40e040a7826e140202cc07d0dc6030c35e91ab015e01642808509026e3a8420f405980fa030c35e80590aba47bc0b9407191c223940d691e680b301f402c80c30aba1b8c33d8539235601c202cc07d0186157437180591ba21af48d580cf085d016603e860f01861acc35e86c70a621f7c295806d0aba1b8c8d58173019e01640be80a6835b22d411c88e082fb079c01a8f2280b301f4061855d0d8e14c43ef81730bae183c35986bd0a5601b4371805f04960b7c4c78d4102fa07941ed8058814f01f437180a715a1069e03e8e7d02124024016900b0c1e30520d2c07d0dc60b720d0c1a1034a3b9c1059122834b0d040168ee88343447c77280d9223906764a48e57128d059e2c6892c823b04741a0849882af183c03e405d80fa156402e813f8a66051c0e9405d80fa1564370805d134a051c04d405d80fa156405786e1004204fc35f805d0762032a02ec07d0dc215644c7805d0293083c0a3c07d0dc2026209fc07d0dc2156433a8671131e0902098cfd12582296208ac0b503a60242088c501097232d407c80dd066e0b14099410f806e3f22077d0f9005a43ea062d1370a6502d60178b870445029e04e82a0813316d419f8d00810b005c03ec1d71cae3af2038ca29085d015e7718055a21600b4889402783d2093a00bc611015e0f0c0108027037a005c7388269085e04c409f8628808700b48318751201500de735802d1f95009e06180af0c1e0f0c010801b0dca10240a880271f9216bc60a8fd11bce3ec47e584e303de01ac0168e6b141e0a7414b828b00023f0c7dd80c50005009e057847308d20f0c00d802102a233dc06184090b4616bc08589e909a23f447d88e6b00020c4407281ef163e05cc02b8b6a8037006c03886e5004e0f0c307801f004217bc34b841f06423efa013c02100e2006c0ab8f53062e195c0da401f8abe030a00dc11f03ce06f40f0801b034219c40e191f9010a1c8c1fd86eb033a4a5413c401b823e079c07981bd23de072403884090b46029c26a80ef016a00dc00d83a902e639c40ea816d076601f483582131dc5006e08f81e7004e03cc0de80a709aa02d400f801b003a03bc0108b3103c201c46dc81ad04a60fac04c80431ce2051c4eb832d0c1e101c0dd86110d6607fc03c85b700aa252475b894480ab07a42e6404396620f0c2b34027823e07840d086e50086009c390826880871b9403181bd23de0ea473881a709e605cc33881c3034a49240ce4027823e1b9403181e10e4604440e68957037a079c01380ef020a01c42b3402782221b9403181cd004206f403880550292009c0ed80430472049c8e5810e822316bc0614071815e044450681cd023e01c2088c11f022202bc0e6807180e2045410d41118222284208ac0af03ce390c92e81e115ee051a038c0af023e0f040e68021022a01c429c86830dca19d433d81750cfe02bc0f381d71aae1354079850509de0a243048ba1036104561d483c1052a0a24372811f015e073410c852b0042071c2688d8702ce134c764811503b5071e0578447042a1a8c306821c822b045428681c6842b1b9410a80af039a047c6428219044a089c2eb80a6844f1a046838613252a1822112c0af0a56111c03c85d5043b3af491381da8437008403842198a7616d40858ba7020908563618b530cd20212108c5a903361422107c1d30a69076601282b70c51010e02181d8841b074c0b140d9891e036203bc07701b1082e24880d88403151c06c41ff8ada146a0fec56d241107ee2b691b883ef12a47fc41f58b023fe20ddc1bb1ff107c628b8ff881371b047fc40498092026a0f6c22703d90676361819c83db09b411441e98b9609220ecc1d91d7a07b475e81d90c1a07a20f6c043043a06c20f4cbbf03b5077683186bd20f5076e8a48c3080e345240384115a29204520a3d149028d01568a48054836b45240da41d9a29219820ebd1491879071e8a48a7e821f45245934027a292009c5648c3080fb45240108043065e071c03e8c310472043c8b280d8838f4524516862f1455) (q (ReplayFast.packedGroup 6 0xa2c7dd8fc303e6000a01ac04507e2080c029812503610096003802501960464046806f08d200840ea80b10386275c01a88cb035602ec47780ff08de298c503408d800e055c012806f02320204028808d006202465d08bea811b060c617872d15c5020600381d51d2a01c606380508067001c0ea925d004205e2012c00703aa497408c8021015a001c0ea8aec803703bc76b400780e2013c00d80330156055c28088210042001c3008c1517d60504012826d0a12000c27780a9054e4a42038c01b00de30bc01892271871013e0ab80508077444c06191048067006c019801703062ba430083f121fe417c88085a5184d00ce0ab8051039204c4338806f004200cc5748beb185e29f483b879d141203545e4403395d2008403d81c9026219d489a8534805f44140678eda8057295c001402581ee0076037808102ae0094019802b003a02bc01d8021005e013c038816b011a053405e8105088e0d1c0ce408d806600ac00e80af0202046c27f862881030784027c03b01f200cc00e802b004a3c44361802f037a004c13688830542065c09e8114807703e401286c301a601bc73d803b03c207b40de801303b602ac15086cb0a02020405a8091044607d40d6403b8066007401580251e2200ec11083e080770094019802b003a02bc03780f900421b0c017803b03da2c3c15081c7039a004c070809502d6054c08281ff009e06640ca85b5082e19b201dc06f004a034c73d803b0d8600cc00e8f0f011a1e8c0d6403b804a00cc015801d015e18a427f8600804b009400e80330056186c0de801304da07941cb4025806601bc012803b018a051c280403b80de0094038802f02d600840ab84ff00760a64107810502ce033201dc06f004a00bc04c806f040e00ea04cc0d30b3e029410681fb03c501c60708ed0807703440b980d30066055c244809c804b39ec01d80250102140201dc0d30066055c24480f301a205cc0d08021005e00740df815500e206ca012c03b037a00940bf806f1cf600cc0da84850052068404c80dd048d02660e4833e804b00ec0de8677039200940b1809907c5009601d81bd0cee072415c802501ae16d201dc1c900de00bc00e8021026203840a980db01be06ac01d81e681bf00cc0ab8485039204c4009817f053e01bc73d809c81bb19dc0ab806f0102072427f8033090a036c01580df01ba0ae41f38099813206ea06ec1c700de07240ed8e7b02fe00a40d0829d21f204740c140818066055c242806f01b639ec28480d101ee02040ed813702e6027601481a081031424079803303fa32d436581cd038206b4095918f010204ec04e81ed0f510206019801d029e02040fa40db89d613b406980dd003a39ec06d85010392075c0ed849702c6068401481d90355036e73d84e909d60374019802b003a13f452280db034a05dc0de801304da3eb20bbc0dd1cf6291400e80db034a034c0bb80290342125c0c180e1023a43e209dc509196a04ea0d3ca1f01aa2f52050c0310096069a00bc0170421014e00b805280fb028403e4111802e04420d5c1ab00f90406080807c8353005c0d44135802e04d2003c00700f9081e181807c83db005c0f641cf839e01f2102c01711f9032e00b80ca815702ac03e4023802e008a0cdc017033500a600b80288407005c37d41fd802e22120fbc017235906ce00b81b283e32a3c03e40bb802e02ea0f4c0171111079600b8c7883c3005c2d441dda1e601f20edd23500f9075e50c807c83ab157c03e41cd8d7201f20e4c6e100f9071e35a807c83871acc03e41c18d5e01f20dec69f00f906d634e807c8307005c0c141b1802e2d420d7c0171699069e00b8b48834b005c201417f802e10020bec01716e905de00b833682e7005c1ff4163802e10120b0c0171201050e00b8a4682731af403e41318d7e01f2097c01713bd04a635b807c8247157403e41198ab201f207ec58d184103d600b88d6801f072400740e1878e01f206bc0170802066c07a40c583a6031410740cd926a4a9c02840c3836e00c426040b184d621e403e86b30baa02c2059c28b000502be78882b707c102a606980dd09da05f2042c07d0a7a1af40ee85bb005a418203fd1611e6d01ee00d8a7c8093188403e400f8042003c0028013876201f2007c01700fa2d44009800f14ca00141d98151123a007e09182031f61004e00b8b51040e004c5f54005802e2d445f58acf000a299200bc07d0786005c00f8031003601bc617401f803601f402486e31bce055c00f807a802f01f43718de70092055c03d80170036007e60589fb00de2534602401b82ae061200bc01700fa01ec061853d1d3601f4308801f019a265200bc07d0c2201f400b8049001e006c061853d0a5200c4610401b8036007c03d80490812003c094897a80e305dc5f8802d1c8d018e018902880bf1a5c028401f803e005c280403f826201fc770401f80fa01c403e86e3003e04dc16e807d0dc6018c20f8423060a00fc00f81af026e09bc34f8291050a0a744f8842f1ba2021405481fb00bd02a606b81f702c607c4828408580fa1b8c21182850522107c1828d37012604ba03dc07d0042012403d801f14ea299406680e080f701c403e403f80fa1b8c01f80d4802f005c03e4071809201c40614017803e005a038c0850ac501b6363842f24ba042c07b820480bf078c26a850080b3) (ReplayFast.packedGroup 6 0x6a011c00703aa49741b9401b800a002c0e78157000e0754037828b052e0a7492e8011037a00841ca802b0346023c0dc8005001601bc0ab81cf004a030c00d401f801e007c018844700de055c32281b71dc6305402a401f800a10bc008800f000e002c0ea81bd0612072403781570a7a007c01180371cc200ec0278631007a010c01f82c1024e434447782a9128d010e0ab8644807f001c0ea8021221621e47e9403d869e06ec8e7403b828a397411c8127021900de02890291405008e00f800b02ae017c0378051000a001c0ea81bd004218c4814814313fe1b6c0438a3c803f002c0ab8011001e01bc010801f151a40a4548401f8972001c0ea81c90042007c0d3807d028a049c4dc401f800e07540e48023024e007c081402392920514044401f99c630ba00bc00b001e00140ab801f000e305401181cf00de0c4425c802103aa05447e48fcb00d6042c73585af13d2005c27e84ff1fa23ec458f800109c607bc099821f13ae0bac67540238042001c0ea8005039e054403780310fb600dc92e829d052e0a2c0168002803f0084003800b03aa00140e78151001e01bc01180270062012c0508983003e297a011c0070016001403781cf08d200840ea815102ae09d47e44011801e002c03781570c8a0044018802300a200d631b9254804700140e781c91c0a442c06a84688023002c0e4800502ae1914007806f039e06dc70280d508d2442c0258bc4801f001400581cf00422994007800b039200140ab81cf00de19142608e0501aa11a488580110ca23012008c03d1779003e002800b039e06c40ab800703aa003c49189271aee22ea007c0050016073c007803513de0014005806f02ae073c01d801100ee008c01f8c151a56043a01fc005085e01bc0ab81cf000e07540de80210302132a011c00b00760044022800500de055c0e78007007e0a1407a80230006121c0238043060207dc1ca40479f763f4c7e582390bce3002022c005000e07540de830900de055c010805b157a3054087403f8076055c150808f0f12010c01f8000808700142178007037a0d3c0b281cf03aa168c010815101620dcc02180808077001c0ea925d053a0a5c145808f000600ac960802c806b001400581cf000e075401d804524ba0a745f5811f000a073c00781b1000e075401a816f008e0c7c7ff8af703be261a023c005039e27ba022c00b000a073c4f780118016011400281cf036201bc0ab831f1d9a0a4414280f500463aac243801104723002022c005039e2faa01dc005039e05ec5f5803582ae00140e781b1000e07540de849310a627dc4e680871d6d00be0b880048017055c005402d800a0dd47e18001008e3eea00bc075000e3bd407484d30109002e01d8007002e00bc09480b702da305428089850c0206240228055001600d4029400b8146019403a80070222337c37e8877245e0214016900b2222437c0fc800a805b00141ba802d170a4022029cf6f005a3dc2022c007025202dc020403b800e00bc09480b700760106084808a807f3eec1668fc28077001c00b89850312140425c8c15030e00bc03a806f0252048c042810f19ea1bfc935878f007602dc01680351edd00be300802f0c9e08fa01cc1a9167500be0178297005e09fc1488ecd000a000c1778ee31dc2139c1ba8e9701da07bc0ad8c15002100be002800706ea00bc14e842f1d563b847718129050a139c0018069042e0bf41308cbd1d2e07bc0af80e51ca6140401ac4d5011500be0028007002e05b41ba802f1dc6438c88d9091031606448098fd302b21cbc8f98209016500be0378005005e3b841508ecd006a0e3c36b8ed6806b001c00b812302da39f401a80c31db100d60fc806709ce00141ba846902ba48fc73c84d31ca500be00b8083000e062c00281bd0516294c33c8395039606a4284402b800a06f45298679072a072c0754025800a0dd48048fc91ede34b4830401b800a0dd48098fd320d634b47bc4017800a01b400b85cb00422084030401780de001401080170036219403080fd1c01006e0038563000a008404d814b0126018200bc005004209946d1809b00c1001600381c3000a006c0ab80170196061c03780971312045c8c88078803705a40024017800a001c0c58168800b01bc0128157000a01440c1801b185e2b8c31883f1130a005c0c491028037018c028400580360084002401b82ae001c0918071000e048c012801b0706042c0e28265005641a4090818307e2005c82f402b800e048c00d8383004a042c0e2826524ba00ac7938f97202207440f3805880570094003812300360e0c0ab80b902de0a2c01c805300a2005c015401b800e055c60a80210246275c43c8025130a005c0c486010036258c36b803e804b055c60a802f011a0094003811903aa00840648c72805f001c0ea8119004200940468045006a01040018095004a001c08c81d50b4600bc8054041a4ba00843b0827d0506023c170889a805f497403a90fb1ee20784020802f20c605bc0e881eb1146012c17d40958bde179c7f98182811b00d401080070232075401281511f8e3e5c0cd84871f963ec40f5808d24ba0a5c14e828b00023eec7e1800301ce2cec10b819f1fa502360108007023207540128151011900d6010800703aa0464012803502a23e5c029808d93ae232c40688dc80a749740008297053a))) (q (ReplayFast.packedGroup 5 0x5f483b80d5025d0026000807b00122e84005806f002630140268bd4802700045d085b9001a06c440581ae801b00d47f9400997420022005c00b04020024005820100de000c0028063040a3ada004c06f0006001403d800911cd002e00080908013252400c8160800300240f480008013004c00a80170036140404f800f0002003400980050042005c14c80090d06473a004c007000200840098005002e055c037800b0d86002200dc0210026001400b815700de001c00580010d86074c004cbe10011005e00a8001001e029a00ac015000e04fa00ac00700260054000800f067e141426880fa802b008400280070016000436180d101a6012468081d30a66063407981bb03c5004e0088007041e14ec29a801301a6007409685011a020122009c0070a6a144c29d806f0002003c00a8013026e11b200ac0070a760014008801700ba0974010801b000e14ec223815700fe01bc0088005001e086400a401b800e001400781130b69005e00385350a2a083c5c38005000e000c8158011020a14ec223815700fe01bc000800f0a02003412e80158326391c5f880d917e900060018007002a00042d180170212003c06081350115005e00085a3001e026c0204015801605fc299867b0d060044014817503410006014800115c21a646138dcf18490006000801382320522000c021023205fc08f8cbf000201cc00281068003063c0004011853e0002007c1cd0001002e0e38000800f04e4000400581c20002001c013000300440008003000a001c4f680211cba296a003c00500de00045e24005800e000c007853d009614a2001c005001601bc0008007039e003c0ea80210006005409380070a7a00842918a76802b003c0028007001601bc0e78001004207540018157030a001c0ea853d0a462522001c0270062012c743400182ae191401080070016075400281cf02ae01bc007801b0046054400f800304fe0a147e18fbb002a3054000810f059a134400b40238fb6018c2f74015982a134c08740038036007c01080070016075400281cf02a200440de830900de055c0018e69054203d4078848704ba008a001c0050006006c00f8021000e002c0ea81cf02a200440ab8015054203d4243802504ea3f4a012c021000e002c0ea8005039e0544037815706ea0c8417e810f000239ac7dd847301c633c40f880c8802b006c00f8021000e002c0ea8005039e054400881bd061201bc0ab8abd002a1e54011c10f0642015a00fc021000e002c0ea8005039e0544008815724ba0a7414b828b000600b444d83210489006e002800b00de055c00381d5003e0a2c019802f00460e5452981dd0072) (q (ReplayFast.packedGroup 2 0x60c03d800300320002002c003000a01ec003800b128a2e7c57c400b800a01ec0038031001602fc471400b8306006403d400180022b5a004c0011801001e000806f000601ec003800f0022002c3ad8ba100122bf456d85b90062202c6718acb01aa271a004cba1000e0044005875b001e01bc03d8009001a) (ReplayFast.packedGroup 0 0x2100de055c00280070012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36939 : (runProg 6 (evenMask 217) (s36939,get4 s36939 0) p36939).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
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
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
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
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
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
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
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
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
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
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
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
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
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
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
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
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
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
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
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
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h43 h46 h54 h58 h61 h63 h64 h79 h80 h84 h94 h100 h104 h107 h110 h116 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u40 := (R u104 Z2030 104)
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
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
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
  have good : Claims4 f s36939 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4239 u117 117),Z7240,(R u1 Z4 1)⟩,⟨Z764,(R (R Z5278 u43 43) u107 107),Z764,Z764⟩,⟨(R (R Z1602 u79 79) u127 127),Z5774,(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨Z2656,(R Z6560 u28 28),Z2656,Z2656⟩⟩,⟨⟨(R Z166 u20 20),(R Z4663 u120 120),(R Z7491 u28 28),(R Z166 u20 20)⟩,⟨(R u84 Z1001 84),Z5390,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R Z1813 u100 100) u107 107),Z5976,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u121 Z2962 121),Z6756,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4835 u120 120),(R Z7738 u28 28),(R u1 Z396 1)⟩,⟨(R u71 Z1158 71),Z5501,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R u104 (R Z2077 u100 100) 104) u120 120),Z6144,(R (R u104 (R Z2077 u100 100) 104) u120 120),(R (R u104 (R Z2077 u100 100) 104) u120 120)⟩,⟨Z3353,Z6884,Z3353,Z3353⟩⟩,⟨⟨Z564,(R Z5000 u100 100),Z564,Z564⟩,⟨Z1370,(R Z5650 u120 120),Z1370,Z1370⟩,⟨Z2339,Z6370,Z2339,Z2339⟩,⟨Z3661,Z7006,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4336 u43 43) u107 107),Z7275,(R u65 Z24 65)⟩,⟨(R u65 Z843 65),Z5301,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1656 u80 80) u94 94),(R (R Z5796 u43 43) u107 107),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z6628,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z270,(R Z4739 u100 100),(R Z7568 u28 28),Z270⟩,⟨(R u84 Z1017 84),Z5423,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1894,Z6008,Z1894,Z1894⟩,⟨(R u121 Z3059 121),(R Z6789 u80 80),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z446,Z4862,Z7773,Z446⟩,⟨Z1198,Z5544,Z1198,Z1198⟩,⟨Z2151,Z6198,Z2151,Z2151⟩,⟨Z3412,Z6903,Z3412,Z3412⟩⟩,⟨⟨Z599,(R Z5038 u117 117),Z599,Z599⟩,⟨Z1421,(R (R Z5683 u100 100) u117 117),Z1421,Z1421⟩,⟨(R (R (R Z2453 u79 79) u107 107) u127 127),Z6414,(R (R (R Z2453 u79 79) u107 107) u127 127),(R (R (R Z2453 u79 79) u107 107) u127 127)⟩,⟨Z3907,Z7056,Z3907,Z3907⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4453 u117 117),Z7379,(R u1 Z40 1)⟩,⟨(R u84 Z892 84),(R Z5340 u100 100),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u65 Z1703 65),Z5823,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u63 Z2843 63),Z6708,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u7 Z308 7),Z4777,Z7627,(R u7 Z308 7)⟩,⟨(R Z1074 u117 117),(R (R Z5451 u100 100) u120 120),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6056,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6814,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z481,(R Z4886 u120 120),Z481,Z481⟩,⟨(R u57 Z1248 57),(R Z5582 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2254,Z6260,Z2254,Z2254⟩,⟨Z3472,Z6931,Z3472,Z3472⟩⟩,⟨⟨(R Z647 u79 79),Z5214,(R Z647 u79 79),(R Z647 u79 79)⟩,⟨(R u84 Z1437 84),(R Z5713 u117 117),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u121 Z2541 121),Z6462,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z4020,Z7103,Z4020,Z4020⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4595 u43 43) u107 107),(R (R Z7445 u28 28) u80 80),Z87⟩,⟨(R Z938 u20 20),(R Z5370 u120 120),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1755,(R Z5858 u117 117),Z1755,Z1755⟩,⟨(R u57 Z2946 57),Z6732,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z334,Z4807,(R Z7693 u28 28),Z334⟩,⟨(R Z1123 u94 94),(R (R Z5474 u43 43) u107 107),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1993 7),Z6102,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3302 126),(R Z6845 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z522,Z4947,Z522,Z522⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z5619 u43 43) u107 107),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R (R Z2289 u100 100) u107 107),(R Z6316 u80 80),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3546,Z6976,Z3546,Z3546⟩⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),Z5245,(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨(R Z1495 u94 94),(R (R Z5753 u43 43) u107 107),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2626,Z6508,Z2626,Z2626⟩,⟨Z4092,(R Z7178 u28 28),Z4092,Z4092⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4248,(R Z7249 u28 28),(R u1 Z12 1)⟩,⟨Z777,(R (R (R Z5282 u43 43) u107 107) u120 120),Z777,Z777⟩,⟨Z1606,(R Z5779 u117 117),Z1606,Z1606⟩,⟨Z2665,Z6572,Z2665,Z2665⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4695 u117 117),Z7508,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z5400 u120 120),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R Z1817 u107 107),Z5984,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6764 u80 80),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u1 Z404 1),(R (R (R Z4840 u43 43) u100 100) u107 107),(R Z7745 u28 28),(R u1 Z404 1)⟩,⟨(R u71 Z1167 71),Z5511,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R u104 (R Z2081 u100 100) 104) u120 120),Z6168,(R (R u104 (R Z2081 u100 100) 104) u120 120),(R (R u104 (R Z2081 u100 100) 104) u120 120)⟩,⟨Z3372,Z6888,Z3372,Z3372⟩⟩,⟨⟨Z580,Z5015,Z580,Z580⟩,⟨Z1377,(R (R (R Z5663 u43 43) u100 100) u107 107),Z1377,Z1377⟩,⟨(R Z2346 u110 110),Z6378,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3670,Z7013,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4388 u43 43) u107 107),(R Z7296 u80 80),(R u65 Z28 65)⟩,⟨(R u65 Z851 65),(R (R Z5307 u117 117) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u1 Z1666 1),(R (R Z5800 u43 43) u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2821 u117 117) u120 120),Z6642,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨Z290,Z4745,(R Z7589 u28 28),Z290⟩,⟨Z1032,Z5429,Z1032,Z1032⟩,⟨Z1899,Z6020,Z1899,Z1899⟩,⟨(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),Z6795,(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z459,Z4866,Z7791,Z459⟩,⟨(R Z1207 u20 20),(R (R Z5551 u43 43) u107 107),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6206,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3424,Z6909,Z3424,Z3424⟩⟩,⟨⟨Z609,Z5045,Z609,Z609⟩,⟨(R u84 Z1425 84),(R (R Z5690 u100 100) u120 120),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z6422,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,⟨Z3974,Z7060,Z3974,Z3974⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4464,(R Z7407 u80 80),(R u1 Z44 1)⟩,⟨(R u84 Z901 84),Z5347,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1714,(R Z5829 u120 120),Z1714,Z1714⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z6716 u80 80),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u7 Z316 7),Z4784,Z7640,(R u7 Z316 7)⟩,⟨Z1079,(R Z5460 u117 117),Z1079,Z1079⟩,⟨(R u104 Z1954 104),Z6066,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u126 Z3200 126),Z6822,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z485,(R Z4891 u120 120),Z485,Z485⟩,⟨(R u121 Z1268 121),Z5602,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2258,Z6272,Z2258,Z2258⟩,⟨Z3498,(R Z6938 u80 80),Z3498,Z3498⟩⟩,⟨⟨Z652,Z5220,Z652,Z652⟩,⟨Z1443,(R (R (R Z5722 u43 43) u107 107) u120 120),Z1443,Z1443⟩,⟨(R Z2556 u117 117),Z6478,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z4042,(R Z7129 u28 28),Z4042,Z4042⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4604 u43 43) u107 107),(R (R Z7450 u28 28) u80 80),(R u7 (R u1 Z100 1) 7)⟩,⟨Z943,Z5376,Z943,Z943⟩,⟨(R Z1759 u100 100),(R Z5866 u120 120),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u121 Z2950 121),Z6737,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4811,Z7705,(R u7 Z339 7)⟩,⟨(R Z1128 u94 94),(R (R (R Z5478 u43 43) u107 107) u120 120),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6114,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z3317,Z6852,Z3317,Z3317⟩⟩,⟨⟨(R (R Z544 u79 79) u107 107),Z4953,(R (R Z544 u79 79) u107 107),(R (R Z544 u79 79) u107 107)⟩,⟨Z1328,(R (R Z5623 u43 43) u107 107),Z1328,Z1328⟩,⟨(R (R Z2293 u100 100) u107 107),(R Z6338 u80 80),(R (R Z2293 u100 100) u107 107),(R (R Z2293 u100 100) u107 107)⟩,⟨Z3610,(R Z6982 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5254 u100 100) u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1499,(R (R (R Z5757 u43 43) u107 107) u117 117),Z1499,Z1499⟩,⟨Z2633,Z6522,Z2633,Z2633⟩,⟨Z4190,(R Z7195 u80 80),Z4190,Z4190⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4271,(R Z7254 u28 28),(R u1 Z16 1)⟩,⟨Z783,(R Z5288 u117 117),Z783,Z783⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),(R Z5784 u117 117),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R u116 (R u84 Z2707 84) 116),Z6592,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4715 u117 117),(R Z7530 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z5409 u120 120),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1833,(R Z5992 u28 28),Z1833,Z1833⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6779 u80 80),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4846 u100 100) u120 120),(R Z7751 u28 28),(R u65 Z421 65)⟩,⟨(R u71 Z1174 71),Z5516,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2115 121),Z6178,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3378,Z6892,Z3378,Z3378⟩⟩,⟨⟨Z587,Z5019,Z587,Z587⟩,⟨Z1386,(R (R (R Z5672 u43 43) u100 100) u107 107),Z1386,Z1386⟩,⟨(R u63 Z2411 63),Z6392,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3752,Z7026,Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4402,(R Z7300 u80 80),(R u65 Z32 65)⟩,⟨Z859,Z5317,Z859,Z859⟩,⟨(R u1 Z1678 1),(R (R Z5805 u43 43) u107 107),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u63 Z2830 63),Z6662,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨Z294,Z4749,(R Z7594 u28 28),Z294⟩,⟨Z1047,Z5435,Z1047,Z1047⟩,⟨(R Z1920 u117 117),Z6032,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z3103,Z6800,Z3103,Z3103⟩⟩,⟨⟨Z470,(R (R Z4871 u43 43) u107 107),Z7799,Z470⟩,⟨(R u84 Z1220 84),Z5561,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2177,Z6224,Z2177,Z2177⟩,⟨Z3441,Z6920,Z3441,Z3441⟩⟩,⟨⟨Z621,(R Z5052 u117 117),Z621,Z621⟩,⟨(R u84 Z1429 84),(R Z5696 u100 100),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u104 Z2488 104),Z6436,(R u104 Z2488 104),(R u104 Z2488 104)⟩,⟨Z3983,(R (R Z7072 u28 28) u80 80),Z3983,Z3983⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4539 u117 117),(R Z7423 u80 80),(R u65 Z64 65)⟩,⟨(R u84 Z905 84),(R (R (R Z5354 u43 43) u100 100) u107 107),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1724,(R Z5839 u117 117),Z1724,Z1724⟩,⟨(R (R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64) u184 184),Z6720,(R (R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64) u184 184),(R (R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4796 u120 120),(R Z7651 u28 28),(R u71 Z321 71)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5465,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u104 Z1962 104),Z6074,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u63 Z3228 63),Z6832,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨Z489,(R Z4901 u120 120),Z489,Z489⟩,⟨(R u121 Z1276 121),(R (R Z5608 u43 43) u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2262,(R Z6296 u80 80),Z2262,Z2262⟩,⟨Z3505,Z6952,Z3505,Z3505⟩⟩,⟨⟨Z663,(R Z5231 u117 117),Z663,Z663⟩,⟨Z1464,(R Z5734 u117 117),Z1464,Z1464⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z6492,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨Z4058,(R Z7134 u28 28),Z4058,Z4058⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4615 u43 43) u107 107),(R Z7461 u80 80),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z948 84),Z5380,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1764 u100 100),Z5958,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u121 Z2954 121),Z6744,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4821,Z7715,(R u71 Z363 71)⟩,⟨(R u7 Z1137 7),(R Z5485 u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2016 71),Z6124,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3321,Z6859,Z3321,Z3321⟩⟩,⟨⟨Z548,Z4971,Z548,Z548⟩,⟨(R Z1339 u94 94),(R Z5634 u117 117),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2310,Z6352,Z2310,Z2310⟩,⟨Z3635,(R Z6994 u28 28),Z3635,Z3635⟩⟩,⟨⟨(R u7 Z716 7),Z5269,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u63 Z1560 63),(R Z5764 u117 117),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u116 Z2644 116),(R Z6536 u28 28),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z4203,Z7207,Z4203,Z4203⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4299 u117 117),Z7268,(R u65 Z20 65)⟩,⟨(R u1 Z817 1),(R Z5294 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1641,(R (R Z5791 u43 43) u107 107),Z1641,Z1641⟩,⟨Z2738,Z6614,Z2738,Z2738⟩⟩,⟨⟨Z247,(R Z4724 u120 120),Z7542,Z247⟩,⟨(R u84 Z1013 84),Z5418,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1879,Z6000,Z1879,Z1879⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z6784 u80 80),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u65 Z428 65),Z4853,(R Z7765 u28 28),(R u65 Z428 65)⟩,⟨Z1184,(R (R (R Z5523 u43 43) u100 100) u107 107),Z1184,Z1184⟩,⟨(R u121 Z2128 121),Z6188,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3385,Z6897,Z3385,Z3385⟩⟩,⟨⟨(R Z595 u80 80),(R (R (R Z5025 u43 43) u107 107) u117 117),(R Z595 u80 80),(R Z595 u80 80)⟩,⟨Z1390,(R (R (R (R Z5676 u43 43) u100 100) u107 107) u117 117),Z1390,Z1390⟩,⟨(R (R Z2449 u79 79) u107 107),Z6406,(R (R Z2449 u79 79) u107 107),(R (R Z2449 u79 79) u107 107)⟩,⟨Z3854,Z7045,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4429,(R Z7358 u28 28),(R u1 Z36 1)⟩,⟨Z882,(R Z5324 u120 120),Z882,Z882⟩,⟨(R u65 Z1695 65),(R (R (R (R Z5811 u43 43) u107 107) u117 117) u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2838,Z6690,Z2838,Z2838⟩⟩,⟨⟨Z298,(R Z4772 u100 100),Z7605,Z298⟩,⟨Z1060,Z5441,Z1060,Z1060⟩,⟨Z1924,(R Z6044 u80 80),Z1924,Z1924⟩,⟨(R u116 Z3115 116),Z6807,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨Z477,Z4877,Z7850,Z477⟩,⟨Z1235,Z5575,Z1235,Z1235⟩,⟨(R Z2187 u110 110),Z6244,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3447,Z6925,Z3447,Z3447⟩⟩,⟨⟨Z632,(R Z5205 u120 120),Z632,Z632⟩,⟨Z1433,(R (R Z5703 u100 100) u117 117),Z1433,Z1433⟩,⟨(R u57 Z2509 57),Z6448,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z4010,(R Z7078 u80 80),Z4010,Z4010⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4563,(R Z7438 u80 80),(R u65 Z68 65)⟩,⟨Z915,(R Z5361 u100 100),Z915,Z915⟩,⟨Z1734,(R Z5853 u117 117),Z1734,Z1734⟩,⟨(R u57 Z2939 57),Z6725,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4801 u100 100),Z7660,(R u71 Z328 71)⟩,⟨Z1108,(R Z5469 u117 117),Z1108,Z1108⟩,⟨(R Z1975 u110 110),Z6090,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R Z6840 u28 28),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z514,Z4935,Z514,Z514⟩,⟨Z1282,(R Z5613 u117 117),Z1282,Z1282⟩,⟨Z2280,(R Z6306 u80 80),Z2280,Z2280⟩,⟨Z3521,Z6964,Z3521,Z3521⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5239,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z5743 u117 117),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u116 Z2599 116),Z6500,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z4079,Z7149,Z4079,Z4079⟩⟩⟩,⟨⟨⟨Z159,(R Z4634 u117 117),(R Z7468 u80 80),Z159⟩,⟨(R u84 Z997 84),(R (R Z5385 u43 43) u107 107),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1787 u43 43),Z5968,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u121 Z2958 121),Z6751,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R Z4829 u43 43) u107 107),(R Z7733 u28 28),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u7 Z1145 7),Z5494,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2022 71),Z6134,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3325,Z6866,Z3325,Z3325⟩⟩,⟨⟨Z555,Z4983,Z555,Z555⟩,⟨Z1358,(R Z5643 u117 117),Z1358,Z1358⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R Z6362 u28 28),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3645,(R Z7000 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R u7 Z723 7),(R Z5273 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1581,Z5769,Z1581,Z1581⟩,⟨(R u116 Z2649 116),(R Z6546 u28 28),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨(R (R Z4218 u43 43) u107 107),Z7219,(R (R Z4218 u43 43) u107 107),(R (R Z4218 u43 43) u107 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4240 u117 117),Z7241,(R u1 Z5 1)⟩,⟨Z770,(R (R Z5279 u43 43) u107 107),Z770,Z770⟩,⟨(R (R Z1603 u79 79) u127 127),(R Z5775 u117 117),(R (R Z1603 u79 79) u127 127),(R (R Z1603 u79 79) u127 127)⟩,⟨Z2657,(R Z6566 u28 28),Z2657,Z2657⟩⟩,⟨⟨(R u84 Z184 84),Z4666,Z7494,(R u84 Z184 84)⟩,⟨(R u84 Z1002 84),(R Z5394 u120 120),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1814 u100 100),Z5978,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u121 Z2963 121),Z6757,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4836,(R Z7740 u28 28),(R u1 Z398 1)⟩,⟨(R u71 Z1161 71),(R Z5504 u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u104 (R Z2078 u100 100) 104),Z6148,(R u104 (R Z2078 u100 100) 104),(R u104 (R Z2078 u100 100) 104)⟩,⟨Z3355,Z6885,Z3355,Z3355⟩⟩,⟨⟨Z574,Z5006,Z574,Z574⟩,⟨Z1372,(R Z5653 u100 100),Z1372,Z1372⟩,⟨(R Z2342 u110 110),Z6372,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3663,Z7008,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4364,Z7287,(R u65 Z25 65)⟩,⟨(R u65 Z845 65),(R Z5303 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1658 u80 80) u94 94),(R (R Z5797 u43 43) u107 107),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R u126 Z2815 126),Z6632,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z286,Z4741,(R Z7578 u28 28),Z286⟩,⟨Z1023,Z5425,Z1023,Z1023⟩,⟨Z1895,Z6014,Z1895,Z1895⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z6790 u80 80),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨Z452,Z4863,Z7778,Z452⟩,⟨Z1202,Z5545,Z1202,Z1202⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6200,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3413,Z6905,Z3413,Z3413⟩⟩,⟨⟨Z602,(R Z5039 u120 120),Z602,Z602⟩,⟨(R u84 Z1422 84),(R (R Z5684 u100 100) u120 120),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2454,Z6416,Z2454,Z2454⟩,⟨Z3931,Z7057,Z3931,Z3931⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4455 u117 117),Z7392,(R u1 Z41 1)⟩,⟨(R u84 Z894 84),Z5342,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u65 Z1704 65),(R Z5824 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2848,Z6713,Z2848,Z2848⟩⟩,⟨⟨(R u7 Z312 7),Z4778,(R Z7633 u28 28),(R u7 Z312 7)⟩,⟨(R Z1075 u117 117),(R Z5452 u100 100),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),Z6058,(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6815,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z482,Z4887,Z482,Z482⟩,⟨(R u57 Z1253 57),(R (R (R Z5589 u43 43) u100 100) u107 107),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2255,Z6264,Z2255,Z2255⟩,⟨Z3488,(R Z6934 u80 80),Z3488,Z3488⟩⟩,⟨⟨(R Z649 u79 79),Z5215,(R Z649 u79 79),(R Z649 u79 79)⟩,⟨(R u84 Z1438 84),Z5715,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u121 Z2542 121),Z6464,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z4024,(R Z7118 u28 28),Z4024,Z4024⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4599 u43 43) u107 107),(R (R Z7446 u28 28) u80 80),Z88⟩,⟨(R Z940 u20 20),Z5371,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1756,(R Z5860 u120 120),Z1756,Z1756⟩,⟨(R u57 Z2947 57),(R Z6733 u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4808,(R Z7696 u28 28),(R u7 Z335 7)⟩,⟨(R Z1124 u94 94),(R (R Z5475 u43 43) u107 107),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1995 7),Z6104,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3303 126),(R Z6847 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z540 u79 79),(R Z4949 u120 120),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R Z5620 u43 43) u107 107),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R Z2290 u100 100) u107 107),(R Z6318 u80 80),(R (R Z2290 u100 100) u107 107),(R (R Z2290 u100 100) u107 107)⟩,⟨Z3547,Z6978,Z3547,Z3547⟩⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z5249 u43 43) u100 100) u107 107),(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨(R Z1496 u94 94),(R (R Z5754 u43 43) u107 107),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2629,Z6512,Z2629,Z2629⟩,⟨(R Z4107 u117 117),(R (R Z7192 u28 28) u80 80),(R Z4107 u117 117),(R Z4107 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4256,(R Z7250 u28 28),(R u1 Z13 1)⟩,⟨Z779,(R (R Z5283 u43 43) u107 107),Z779,Z779⟩,⟨Z1614,(R Z5780 u120 120),Z1614,Z1614⟩,⟨(R u116 Z2694 116),Z6576,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4709 u117 117) u120 120),(R Z7512 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z5401,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1820,Z5986,Z1820,Z1820⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6769 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4843 u100 100),(R Z7747 u28 28),(R u1 Z405 1)⟩,⟨(R u71 Z1169 71),(R (R Z5512 u43 43) u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R u104 (R Z2082 u100 100) 104) u120 120),Z6172,(R (R u104 (R Z2082 u100 100) 104) u120 120),(R (R u104 (R Z2082 u100 100) 104) u120 120)⟩,⟨Z3373,Z6889,Z3373,Z3373⟩⟩,⟨⟨Z581,Z5016,Z581,Z581⟩,⟨Z1378,(R Z5664 u100 100),Z1378,Z1378⟩,⟨Z2401,Z6380,Z2401,Z2401⟩,⟨Z3725,Z7016,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4390,(R (R Z7297 u28 28) u80 80),(R u65 Z29 65)⟩,⟨(R u65 Z853 65),(R Z5308 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u1 Z1668 1),(R (R Z5802 u43 43) u107 107),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2825,Z6644,Z2825,Z2825⟩⟩,⟨⟨Z291,Z4746,(R Z7590 u28 28),Z291⟩,⟨Z1034,(R Z5431 u100 100),Z1034,Z1034⟩,⟨Z1902,Z6026,Z1902,Z1902⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z6796 u28 28),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z461,(R (R Z4868 u43 43) u107 107),Z7793,Z461⟩,⟨(R u84 Z1209 84),(R (R Z5553 u43 43) u107 107),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2164,Z6208,Z2164,Z2164⟩,⟨Z3425,Z6910,Z3425,Z3425⟩⟩,⟨⟨Z615,(R Z5047 u117 117),Z615,Z615⟩,⟨Z1426,(R Z5691 u100 100),Z1426,Z1426⟩,⟨(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),Z6424,(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176)⟩,⟨Z3975,Z7061,Z3975,Z3975⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4473 u100 100),(R (R Z7413 u28 28) u80 80),(R u1 Z45 1)⟩,⟨(R u84 Z902 84),(R Z5348 u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1718,(R (R Z5832 u117 117) u120 120),Z1718,Z1718⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6717,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4790 u43 43) u107 107),(R Z7645 u28 28),(R u7 Z317 7)⟩,⟨Z1082,(R Z5461 u120 120),Z1082,Z1082⟩,⟨Z1956,Z6068,Z1956,Z1956⟩,⟨(R u126 Z3201 126),Z6826,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z486,Z4892,Z486,Z486⟩,⟨(R u121 Z1270 121),(R Z5604 u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2259,Z6284,Z2259,Z2259⟩,⟨Z3500,(R Z6939 u80 80),Z3500,Z3500⟩⟩,⟨⟨Z653,Z5222,Z653,Z653⟩,⟨Z1447,(R (R Z5723 u43 43) u107 107),Z1447,Z1447⟩,⟨Z2560,Z6480,Z2560,Z2560⟩,⟨Z4044,(R Z7130 u28 28),Z4044,Z4044⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4608 u43 43) u107 107) u117 117),(R (R Z7452 u28 28) u80 80),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z944 84),Z5377,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R Z1760 u100 100),(R (R Z5869 u117 117) u120 120),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u121 Z2951 121),(R Z6738 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4813,Z7708,(R u7 Z340 7)⟩,⟨Z1129,(R (R Z5479 u43 43) u107 107),Z1129,Z1129⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6116,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨Z3318,Z6853,Z3318,Z3318⟩⟩,⟨⟨(R (R Z545 u79 79) u107 107),Z4956,(R (R Z545 u79 79) u107 107),(R (R Z545 u79 79) u107 107)⟩,⟨(R Z1336 u94 94),(R Z5628 u117 117),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R Z2294 u100 100),(R Z6340 u80 80),(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3611,Z6988,Z3611,Z3611⟩⟩,⟨⟨(R u7 Z710 7),(R Z5256 u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1553,(R (R (R Z5758 u43 43) u107 107) u120 120),Z1553,Z1553⟩,⟨(R (R Z2635 u52 52) u179 179),Z6524,(R (R Z2635 u52 52) u179 179),(R (R Z2635 u52 52) u179 179)⟩,⟨Z4191,(R Z7198 u80 80),Z4191,Z4191⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4274,(R Z7256 u28 28),(R u1 Z17 1)⟩,⟨Z784,(R Z5289 u120 120),Z784,Z784⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z5786 u120 120),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R u116 (R Z2713 u100 100) 116) u120 120),Z6600,(R (R u116 (R Z2713 u100 100) 116) u120 120),(R (R u116 (R Z2713 u100 100) 116) u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4716 u117 117),Z7531,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1010 84),(R (R Z5412 u117 117) u120 120),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R (R Z1839 u40 40) u52 52) u164 164),Z5994,(R (R (R Z1839 u40 40) u52 52) u164 164),(R (R (R Z1839 u40 40) u52 52) u164 164)⟩,⟨(R u57 Z3020 57),(R Z6780 u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4847 u100 100),(R Z7753 u28 28),(R u65 Z422 65)⟩,⟨(R u71 Z1175 71),(R Z5517 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2117 121),Z6180,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3380,Z6893,Z3380,Z3380⟩⟩,⟨⟨Z588,(R (R Z5022 u43 43) u107 107),Z588,Z588⟩,⟨Z1387,(R (R (R Z5673 u43 43) u100 100) u107 107),Z1387,Z1387⟩,⟨(R u63 Z2415 63),Z6398,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3756,Z7031,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4405 u117 117),(R Z7303 u80 80),(R u65 Z33 65)⟩,⟨Z864,(R (R Z5318 u43 43) u107 107),Z864,Z864⟩,⟨(R u65 Z1689 65),(R (R (R Z5807 u43 43) u107 107) u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2832,Z6664,Z2832,Z2832⟩⟩,⟨⟨Z295,Z4768,(R Z7596 u28 28),Z295⟩,⟨Z1049,Z5437,Z1049,Z1049⟩,⟨(R Z1921 u117 117),Z6036,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u116 Z3105 116),Z6802,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z472,(R (R (R Z4872 u43 43) u107 107) u117 117),Z7802,Z472⟩,⟨Z1222,(R Z5562 u117 117),Z1222,Z1222⟩,⟨(R Z2183 u110 110),Z6232,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3443,(R Z6922 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z623,(R Z5054 u120 120),Z623,Z623⟩,⟨Z1430,(R (R Z5698 u100 100) u117 117),Z1430,Z1430⟩,⟨(R u104 Z2497 104),Z6438,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3986,(R Z7073 u80 80),Z3986,Z3986⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4543 u120 120),(R Z7427 u80 80),(R u65 Z65 65)⟩,⟨Z908,(R Z5355 u100 100),Z908,Z908⟩,⟨Z1726,(R Z5844 u120 120),Z1726,Z1726⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R Z6721 u28 28),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z322 71),Z4797,Z7652,(R u71 Z322 71)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5466,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u104 Z1963 104),Z6076,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u63 Z3229 63),Z6835,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z490,Z4921,Z490,Z490⟩,⟨(R u121 Z1277 121),Z5609,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2264 u43 43),(R Z6298 u80 80),(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3506,Z6955,Z3506,Z3506⟩⟩,⟨⟨(R (R Z673 u30 30) u142 142),(R Z5232 u120 120),(R (R Z673 u30 30) u142 142),(R (R Z673 u30 30) u142 142)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5736,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R Z6494 u28 28),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩,⟨Z4059,(R Z7136 u28 28),Z4059,Z4059⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4616 u43 43) u107 107),(R Z7462 u80 80),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z952 84),(R (R Z5382 u43 43) u107 107),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1765,Z5960,Z1765,Z1765⟩,⟨(R u121 Z2955 121),Z6745,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4822 u117 117),Z7727,(R u104 (R u71 Z364 71) 104)⟩,⟨(R u7 Z1139 7),Z5486,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2018 71),Z6126,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3322,Z6860,Z3322,Z3322⟩⟩,⟨⟨Z550,Z4977,Z550,Z550⟩,⟨(R Z1340 u94 94),(R Z5639 u117 117),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2313,Z6356,Z2313,Z2313⟩,⟨Z3641,(R Z6995 u28 28),Z3641,Z3641⟩⟩,⟨⟨(R u7 Z719 7),Z5270,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u63 Z1566 63),(R Z5765 u120 120),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u116 Z2645 116),(R Z6538 u28 28),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨(R Z4206 u100 100),Z7208,(R Z4206 u100 100),(R Z4206 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4303 u120 120),Z7269,(R u65 Z21 65)⟩,⟨(R u1 Z823 1),(R Z5295 u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1653 u80 80) u94 94),(R (R (R Z5792 u43 43) u107 107) u117 117),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z6618,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z267,Z4734,Z7543,Z267⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z5419 u100 100),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1885,Z6002,Z1885,Z1885⟩,⟨(R u57 Z3033 57),(R Z6785 u80 80),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4857,(R Z7767 u28 28),(R u65 Z430 65)⟩,⟨Z1191,(R (R Z5529 u100 100) u120 120),Z1191,Z1191⟩,⟨(R Z2131 u107 107),Z6190,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3386,Z6898,Z3386,Z3386⟩⟩,⟨⟨Z596,(R (R Z5027 u43 43) u107 107),Z596,Z596⟩,⟨Z1391,(R (R (R (R Z5677 u43 43) u100 100) u107 107) u120 120),Z1391,Z1391⟩,⟨(R (R (R Z2450 u79 79) u107 107) u127 127),Z6408,(R (R (R Z2450 u79 79) u107 107) u127 127),(R (R (R Z2450 u79 79) u107 107) u127 127)⟩,⟨Z3866,Z7046,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4434 u43 43) u107 107),(R Z7359 u28 28),(R u1 Z37 1)⟩,⟨Z884,Z5325,Z884,Z884⟩,⟨(R u65 Z1698 65),(R (R (R Z5812 u43 43) u107 107) u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u63 Z2839 63),Z6698,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u7 Z304 7),Z4774,Z7608,(R u7 Z304 7)⟩,⟨Z1070,(R (R (R Z5445 u43 43) u100 100) u107 107),Z1070,Z1070⟩,⟨Z1931,Z6046,Z1931,Z1931⟩,⟨Z3116,(R Z6808 u28 28),Z3116,Z3116⟩⟩,⟨⟨Z478,Z4878,Z478,Z478⟩,⟨(R u57 Z1239 57),(R Z5577 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2188 u110 110),Z6248,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3469,Z6926,Z3469,Z3469⟩⟩,⟨⟨Z635,Z5206,Z635,Z635⟩,⟨(R u84 Z1434 84),(R (R Z5705 u100 100) u120 120),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u57 Z2512 57),Z6452,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z4011,(R Z7085 u28 28),Z4011,Z4011⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4577 u120 120),(R Z7440 u80 80),(R u65 Z69 65)⟩,⟨Z917,(R (R Z5364 u43 43) u107 107),Z917,Z917⟩,⟨Z1743,(R Z5854 u120 120),Z1743,Z1743⟩,⟨(R u57 Z2940 57),Z6727,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4803,Z7663,(R u71 Z329 71)⟩,⟨Z1114,(R Z5470 u120 120),Z1114,Z1114⟩,⟨Z1977,Z6092,Z1977,Z1977⟩,⟨(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R Z6841 u28 28),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R Z515 u43 43),Z4937,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1288,Z5615,Z1288,Z1288⟩,⟨Z2281,(R Z6308 u80 80),Z2281,Z2281⟩,⟨Z3524,Z6965,Z3524,Z3524⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5241,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1485,Z5745,Z1485,Z1485⟩,⟨(R u116 Z2602 116),Z6502,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z4082,Z7154,Z4082,Z4082⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4636 u117 117),(R Z7470 u80 80),(R Z162 u20 20)⟩,⟨(R u84 Z998 84),(R (R (R Z5386 u43 43) u107 107) u117 117),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1788,(R Z5970 u80 80),Z1788,Z1788⟩,⟨(R u121 Z2959 121),Z6753,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z387,Z4830,(R Z7734 u28 28),Z387⟩,⟨(R u7 Z1146 7),(R Z5495 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2023 71),Z6136,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3326,Z6870,Z3326,Z3326⟩⟩,⟨⟨Z557,Z4984,Z557,Z557⟩,⟨Z1361,Z5645,Z1361,Z1361⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z6364 u28 28),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3647,Z7001,Z3647,Z3647⟩⟩,⟨⟨(R u7 Z725 7),(R Z5274 u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1584,(R Z5770 u117 117),Z1584,Z1584⟩,⟨Z2651,(R Z6548 u28 28),Z2651,Z2651⟩,⟨(R (R Z4220 u43 43) u107 107),Z7220,(R (R Z4220 u43 43) u107 107),(R (R Z4220 u43 43) u107 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4243 u120 120),Z7244,(R u1 Z6 1)⟩,⟨Z771,(R (R Z5280 u43 43) u107 107),Z771,Z771⟩,⟨(R (R Z1604 u79 79) u127 127),(R Z5776 u120 120),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨Z2658,(R Z6568 u28 28),Z2658,Z2658⟩⟩,⟨⟨(R Z189 u100 100),(R Z4679 u117 117),(R Z7502 u28 28),(R Z189 u100 100)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z5395,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R (R Z1815 u100 100) u107 107),Z5980,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u121 Z2964 121),Z6760,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4838 u100 100),(R Z7741 u28 28),(R u1 Z401 1)⟩,⟨(R u71 Z1163 71),(R Z5506 u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R u104 (R Z2079 u100 100) 104) u120 120),Z6158,(R (R u104 (R Z2079 u100 100) 104) u120 120),(R (R u104 (R Z2079 u100 100) 104) u120 120)⟩,⟨Z3357,(R Z6886 u80 80),Z3357,Z3357⟩⟩,⟨⟨Z575,(R Z5008 u117 117),Z575,Z575⟩,⟨Z1373,(R Z5656 u100 100),Z1373,Z1373⟩,⟨(R Z2344 u110 110),Z6374,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3665,Z7009,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4369,(R Z7293 u80 80),(R u65 Z26 65)⟩,⟨(R u65 Z847 65),(R Z5304 u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1659,(R (R (R Z5798 u43 43) u107 107) u117 117),Z1659,Z1659⟩,⟨(R u126 Z2816 126),Z6638,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z288,(R (R Z4742 u43 43) u107 107),Z7581,Z288⟩,⟨Z1024,Z5426,Z1024,Z1024⟩,⟨Z1897,Z6016,Z1897,Z1897⟩,⟨Z3071,Z6793,Z3071,Z3071⟩⟩,⟨⟨Z453,(R Z4864 u117 117),Z7779,Z453⟩,⟨(R Z1203 u20 20),(R Z5548 u120 120),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6202,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3415,Z6906,Z3415,Z3415⟩⟩,⟨⟨Z605,Z5040,Z605,Z605⟩,⟨Z1423,(R Z5685 u100 100),Z1423,Z1423⟩,⟨Z2461,Z6418,Z2461,Z2461⟩,⟨(R (R Z3939 u43 43) u107 107),(R Z7058 u28 28),(R (R Z3939 u43 43) u107 107),(R (R Z3939 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4459 u120 120),(R (R Z7401 u28 28) u80 80),(R u1 Z42 1)⟩,⟨Z897,(R (R Z5343 u43 43) u107 107),Z897,Z897⟩,⟨Z1706,Z5826,Z1706,Z1706⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6714,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4781 u120 120),Z7636,(R u7 Z314 7)⟩,⟨Z1076,Z5454,Z1076,Z1076⟩,⟨(R u104 Z1951 104),Z6060,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u126 Z3195 126),Z6818,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z483,Z4889,Z483,Z483⟩,⟨(R u57 Z1254 57),(R Z5596 u100 100),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2256,Z6266,Z2256,Z2256⟩,⟨Z3489,(R (R Z6936 u28 28) u80 80),Z3489,Z3489⟩⟩,⟨⟨Z650,(R Z5218 u117 117),Z650,Z650⟩,⟨Z1439,(R (R Z5719 u43 43) u107 107),Z1439,Z1439⟩,⟨(R u121 Z2547 121),Z6468,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z4026,Z7124,Z4026,Z4026⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4600 u43 43) u107 107),(R (R Z7447 u28 28) u80 80),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z941 u20 20),(R (R Z5373 u43 43) u107 107),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1757,(R (R Z5863 u117 117) u120 120),Z1757,Z1757⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z6734,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4809 u117 117),Z7697,(R u7 Z336 7)⟩,⟨(R Z1126 u94 94),(R (R Z5476 u43 43) u107 107),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1996 7),Z6108,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3306 126),Z6848,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R Z541 u79 79) u107 107),Z4950,(R (R Z541 u79 79) u107 107),(R (R Z541 u79 79) u107 107)⟩,⟨Z1317,(R (R (R Z5621 u43 43) u107 107) u117 117),Z1317,Z1317⟩,⟨(R Z2291 u107 107),(R Z6324 u80 80),(R Z2291 u107 107),(R Z2291 u107 107)⟩,⟨Z3548,Z6979,Z3548,Z3548⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5250 u100 100),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R Z1497 u94 94),(R (R Z5755 u43 43) u107 107),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2631,Z6518,Z2631,Z2631⟩,⟨(R Z4111 u120 120),(R Z7193 u80 80),(R Z4111 u120 120),(R Z4111 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4260,(R Z7251 u28 28),(R u1 Z14 1)⟩,⟨Z780,Z5285,Z780,Z780⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z5781,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u116 (R u84 Z2696 84) 116),Z6580,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4711 u117 117) u120 120),Z7518,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1007 84),(R Z5405 u120 120),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1822,Z5988,Z1822,Z1822⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6772,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4844 u100 100),(R Z7748 u28 28),(R u65 Z415 65)⟩,⟨(R u71 Z1171 71),Z5513,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2083,(R Z6174 u80 80),Z2083,Z2083⟩,⟨Z3375,Z6890,Z3375,Z3375⟩⟩,⟨⟨Z582,(R Z5017 u117 117),Z582,Z582⟩,⟨Z1379,(R (R Z5668 u100 100) u117 117),Z1379,Z1379⟩,⟨(R u63 Z2404 63),Z6386,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3727,Z7018,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4392,(R Z7298 u80 80),(R u65 Z30 65)⟩,⟨(R u65 Z854 65),(R Z5310 u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u1 Z1672 1),(R (R (R Z5803 u43 43) u107 107) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2826,Z6652,Z2826,Z2826⟩⟩,⟨⟨Z292,(R Z4747 u117 117),(R Z7591 u28 28),Z292⟩,⟨Z1044,Z5433,Z1044,Z1044⟩,⟨Z1908,Z6028,Z1908,Z1908⟩,⟨(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),Z6798,(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z462,(R (R Z4869 u43 43) u107 107),Z7795,Z462⟩,⟨(R u84 Z1213 84),(R (R (R Z5555 u43 43) u107 107) u117 117),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2166,Z6212,Z2166,Z2166⟩,⟨Z3427,Z6913,Z3427,Z3427⟩⟩,⟨⟨Z618,(R Z5048 u120 120),Z618,Z618⟩,⟨Z1427,(R Z5693 u100 100),Z1427,Z1427⟩,⟨(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),Z6428,(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176)⟩,⟨Z3976,Z7064,Z3976,Z3976⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4478 u43 43) u100 100) u107 107),(R Z7415 u80 80),(R u65 Z62 65)⟩,⟨(R u84 Z903 84),(R Z5349 u120 120),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1720,(R Z5833 u117 117),Z1720,Z1720⟩,⟨(R (R Z2876 u120 120) u127 127),Z6718,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z318 71),Z4793,(R Z7648 u28 28),(R u71 Z318 71)⟩,⟨Z1088,Z5462,Z1088,Z1088⟩,⟨Z1957,Z6070,Z1957,Z1957⟩,⟨(R u126 Z3204 126),(R Z6829 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z487,(R (R Z4898 u117 117) u120 120),Z487,Z487⟩,⟨(R u121 Z1271 121),(R Z5605 u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2260,Z6292,Z2260,Z2260⟩,⟨Z3501,(R Z6942 u80 80),Z3501,Z3501⟩⟩,⟨⟨Z654,Z5225,Z654,Z654⟩,⟨Z1459,(R Z5728 u117 117),Z1459,Z1459⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),Z6482,(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩,⟨Z4055,(R Z7131 u28 28),Z4055,Z4055⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4610 u43 43) u107 107) u120 120),(R Z7454 u80 80),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z945 84),(R Z5378 u117 117),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1761 u100 100),Z5954,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u121 Z2952 121),Z6740,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4814 u100 100),Z7712,(R u7 Z342 7)⟩,⟨(R u7 Z1132 7),Z5483,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6118,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨Z3319,Z6856,Z3319,Z3319⟩⟩,⟨⟨Z546,(R (R Z4957 u43 43) u107 107),Z546,Z546⟩,⟨(R Z1337 u94 94),(R Z5629 u120 120),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2295,(R Z6348 u80 80),Z2295,Z2295⟩,⟨Z3613,(R Z6992 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5259 u43 43) u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1554,(R (R Z5759 u43 43) u107 107),Z1554,Z1554⟩,⟨(R u116 Z2640 116),Z6530,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z4194,Z7203,Z4194,Z4194⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4275,Z7261,(R u1 Z18 1)⟩,⟨Z811,Z5290,Z811,Z811⟩,⟨Z1637,(R (R Z5789 u43 43) u107 107),Z1637,Z1637⟩,⟨Z2731,Z6602,Z2731,Z2731⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4722 u120 120),Z7535,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z5413 u117 117),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1871,Z5996,Z1871,Z1871⟩,⟨(R u57 Z3022 57),(R Z6782 u80 80),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4849,(R Z7756 u28 28),(R u65 Z424 65)⟩,⟨Z1177,(R Z5518 u120 120),Z1177,Z1177⟩,⟨(R u121 Z2119 121),Z6182,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3382,Z6894,Z3382,Z3382⟩⟩,⟨⟨(R Z593 u80 80),(R (R Z5023 u43 43) u107 107),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨Z1388,(R (R (R Z5674 u43 43) u100 100) u107 107),Z1388,Z1388⟩,⟨(R Z2423 u43 43),Z6400,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3821,(R Z7038 u80 80),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4407 u117 117),(R Z7322 u28 28),(R u65 Z34 65)⟩,⟨Z869,Z5320,Z869,Z869⟩,⟨(R u65 Z1692 65),(R (R (R Z5808 u43 43) u107 107) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u63 Z2833 63),Z6670,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨Z296,Z4769,Z7597,Z296⟩,⟨Z1051,Z5438,Z1051,Z1051⟩,⟨(R Z1922 u117 117),Z6040,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u116 Z3106 116),Z6805,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z473,(R (R (R Z4873 u43 43) u107 107) u120 120),Z7804,Z473⟩,⟨(R u84 Z1225 84),Z5566,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z2185 u110 110),(R Z6236 u80 80),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3445,Z6923,Z3445,Z3445⟩⟩,⟨⟨Z625,Z5193,Z625,Z625⟩,⟨(R u84 Z1431 84),(R (R Z5699 u100 100) u120 120),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R Z2503 u80 80) u110 110),Z6440,(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,⟨Z3992,(R Z7074 u80 80),Z3992,Z3992⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4554 u43 43) u107 107),(R Z7436 u80 80),(R u65 Z66 65)⟩,⟨Z909,(R Z5356 u100 100),Z909,Z909⟩,⟨Z1729,(R Z5848 u117 117),Z1729,Z1729⟩,⟨(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),Z6723,(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z325 71),Z4799,Z7656,(R u71 Z325 71)⟩,⟨Z1103,Z5467,Z1103,Z1103⟩,⟨(R u104 Z1966 104),Z6080,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u63 Z3230 63),Z6836,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨Z491,Z4927,Z491,Z491⟩,⟨(R u121 Z1279 121),Z5610,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2266 u43 43),(R Z6300 u80 80),(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3517,Z6959,Z3517,Z3517⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5237,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z5740 u120 120),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u116 Z2589 116),(R Z6496 u28 28),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z4068,Z7141,Z4068,Z4068⟩⟩⟩,⟨⟨⟨Z141,Z4632,(R Z7464 u80 80),Z141⟩,⟨Z958,(R (R Z5383 u43 43) u107 107),Z958,Z958⟩,⟨Z1768,Z5962,Z1768,Z1768⟩,⟨(R u121 Z2956 121),(R Z6749 u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4824,Z7729,(R u71 Z366 71)⟩,⟨(R u7 Z1141 7),Z5488,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2019 71),Z6128,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3323,Z6863,Z3323,Z3323⟩⟩,⟨⟨Z551,(R Z4979 u100 100),Z551,Z551⟩,⟨Z1341,(R Z5640 u120 120),Z1341,Z1341⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6358,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3642,(R Z6997 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R u7 Z720 7),Z5271,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1574,Z5766,Z1574,Z1574⟩,⟨(R u116 Z2646 116),(R Z6542 u28 28),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z4213,Z7211,Z4213,Z4213⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4316,Z7272,(R u65 Z22 65)⟩,⟨(R u1 Z828 1),Z5296,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1654 u94 94),(R (R (R Z5793 u43 43) u107 107) u120 120),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z6620,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z268,Z4736,Z7548,Z268⟩,⟨(R u116 (R u84 Z1015 84) 116),Z5421,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1888,Z6004,Z1888,Z1888⟩,⟨(R u121 Z3046 121),(R Z6786 u80 80),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4859 u43 43) u107 107),Z7769,(R u65 Z431 65)⟩,⟨Z1196,Z5532,Z1196,Z1196⟩,⟨Z2136,Z6192,Z2136,Z2136⟩,⟨Z3388,Z6900,Z3388,Z3388⟩⟩,⟨⟨(R Z597 u80 80),Z5031,(R Z597 u80 80),(R Z597 u80 80)⟩,⟨Z1392,(R (R (R Z5678 u43 43) u100 100) u107 107),Z1392,Z1392⟩,⟨(R (R Z2451 u79 79) u127 127),(R Z6410 u28 28),(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3868,Z7049,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4435 u43 43) u107 107),Z7367,(R u1 Z38 1)⟩,⟨(R Z885 u20 20),Z5334,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u65 Z1700 65),(R (R (R Z5814 u43 43) u107 107) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u63 Z2840 63),Z6700,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4775 u43 43) u107 107),Z7614,(R u7 Z305 7)⟩,⟨(R Z1072 u117 117),(R Z5446 u100 100),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),Z6048,(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u116 Z3117 116),Z6810,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z479,Z4881,Z479,Z479⟩,⟨(R u57 Z1242 57),(R Z5578 u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2242,Z6252,Z2242,Z2242⟩,⟨Z3470,Z6928,Z3470,Z3470⟩⟩,⟨⟨Z644,Z5209,Z644,Z644⟩,⟨(R u84 Z1435 84),(R (R Z5708 u43 43) u107 107),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u57 Z2515 57),(R Z6456 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨(R (R Z4014 u43 43) u107 107),(R Z7097 u28 28),(R (R Z4014 u43 43) u107 107),(R (R Z4014 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4590 u43 43) u107 107),(R Z7443 u80 80),(R u65 Z70 65)⟩,⟨Z932,Z5366,Z932,Z932⟩,⟨Z1744,Z5855,Z1744,Z1744⟩,⟨(R u57 Z2941 57),Z6728,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4804 u43 43) u107 107),(R Z7689 u28 28),(R u71 Z332 71)⟩,⟨Z1118,Z5471,Z1118,Z1118⟩,⟨(R u7 Z1990 7),Z6098,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R Z6842 u28 28),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R Z518 u43 43),Z4939,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R Z5617 u43 43) u107 107),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2284,(R (R Z6310 u28 28) u80 80),Z2284,Z2284⟩,⟨Z3525,(R Z6972 u28 28),Z3525,Z3525⟩⟩,⟨⟨Z683,(R Z5243 u117 117),Z683,Z683⟩,⟨Z1487,(R Z5748 u117 117),Z1487,Z1487⟩,⟨Z2611,Z6504,Z2611,Z2611⟩,⟨Z4083,Z7155,Z4083,Z4083⟩⟩⟩,⟨⟨⟨Z163,Z4641,(R Z7471 u80 80),Z163⟩,⟨(R u84 Z999 84),(R (R (R Z5387 u43 43) u107 107) u120 120),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1789 u43 43),(R Z5972 u80 80),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u121 Z2960 121),(R Z6754 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4832,(R Z7735 u28 28),(R u1 Z389 1)⟩,⟨(R u7 Z1148 7),(R Z5496 u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u104 Z2058 104),Z6138,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨Z3351,Z6871,Z3351,Z3351⟩⟩,⟨⟨Z559,(R Z4987 u117 117),Z559,Z559⟩,⟨(R (R Z1363 u28 28) u155 155),(R (R Z5647 u117 117) u120 120),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨Z2334,Z6366,Z2334,Z2334⟩,⟨Z3649,Z7003,Z3649,Z3649⟩⟩,⟨⟨Z759,Z5275,Z759,Z759⟩,⟨Z1590,(R Z5771 u120 120),Z1590,Z1590⟩,⟨Z2652,(R Z6554 u28 28),Z2652,Z2652⟩,⟨Z4227,Z7227,Z4227,Z4227⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4246,(R Z7248 u28 28),(R u1 Z7 1)⟩,⟨Z774,(R (R (R Z5281 u43 43) u107 107) u117 117),Z774,Z774⟩,⟨(R (R Z1605 u79 79) u127 127),Z5777,(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨Z2659,Z6570,Z2659,Z2659⟩⟩,⟨⟨Z194,(R Z4683 u120 120),Z7505,Z194⟩,⟨(R u84 Z1004 84),(R Z5399 u117 117),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R Z1816 u100 100) u107 107),Z5982,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6761,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4839 u100 100),(R Z7744 u28 28),(R u1 Z402 1)⟩,⟨(R u71 Z1165 71),(R Z5509 u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R u104 Z2080 104) u120 120),Z6160,(R (R u104 Z2080 104) u120 120),(R (R u104 Z2080 104) u120 120)⟩,⟨Z3359,Z6887,Z3359,Z3359⟩⟩,⟨⟨Z576,(R (R Z5012 u43 43) u107 107),Z576,Z576⟩,⟨Z1375,(R Z5661 u100 100),Z1375,Z1375⟩,⟨(R Z2345 u110 110),Z6376,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3668,Z7012,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4387 u43 43) u107 107),(R Z7295 u80 80),(R u65 Z27 65)⟩,⟨(R u65 Z849 65),Z5305,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1663 1),(R (R (R Z5799 u43 43) u107 107) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2818 126),Z6640,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z289,Z4743,(R Z7588 u28 28),Z289⟩,⟨Z1025,(R Z5427 u117 117),Z1025,Z1025⟩,⟨Z1898,Z6018,Z1898,Z1898⟩,⟨(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),Z6794,(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z456,(R Z4865 u120 120),Z7783,Z456⟩,⟨(R Z1205 u20 20),Z5549,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6204,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3422,(R Z6907 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z606,(R Z5043 u117 117),Z606,Z606⟩,⟨Z1424,(R (R Z5689 u100 100) u117 117),Z1424,Z1424⟩,⟨(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),Z6420,(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176)⟩,⟨Z3967,Z7059,Z3967,Z3967⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4462,(R Z7404 u80 80),(R u1 Z43 1)⟩,⟨Z899,Z5346,Z899,Z899⟩,⟨Z1712,(R Z5828 u117 117),Z1712,Z1712⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6715,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z315 7),Z4782,Z7639,(R u7 Z315 7)⟩,⟨Z1077,(R (R Z5455 u43 43) u107 107),Z1077,Z1077⟩,⟨(R u104 Z1953 104),(R Z6062 u28 28),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u126 Z3197 126),(R Z6819 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z484,(R Z4890 u117 117),Z484,Z484⟩,⟨(R u121 Z1265 121),Z5598,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2257,Z6268,Z2257,Z2257⟩,⟨Z3491,(R Z6937 u80 80),Z3491,Z3491⟩⟩,⟨⟨(R Z651 u79 79),(R Z5219 u120 120),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u84 Z1440 84),(R (R (R Z5721 u43 43) u107 107) u117 117),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u121 Z2548 121),Z6472,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨(R Z4036 u117 117),(R Z7128 u28 28),(R Z4036 u117 117),(R Z4036 u117 117)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4603 u43 43) u107 107),(R (R Z7449 u28 28) u80 80),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z942 u20 20),Z5375,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1758,(R Z5864 u117 117),Z1758,Z1758⟩,⟨(R u121 Z2949 121),Z6735,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4810 u120 120),Z7701,(R u7 Z337 7)⟩,⟨(R Z1127 u94 94),(R (R (R Z5477 u43 43) u107 107) u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1997 7),(R Z6112 u80 80),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z3315 u120 120) u127 127),Z6849,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R Z543 u107 107),Z4952,(R Z543 u107 107),(R Z543 u107 107)⟩,⟨Z1322,(R (R (R Z5622 u43 43) u107 107) u120 120),Z1322,Z1322⟩,⟨(R (R Z2292 u100 100) u107 107),(R Z6328 u80 80),(R (R Z2292 u100 100) u107 107),(R (R Z2292 u100 100) u107 107)⟩,⟨Z3550,Z6981,Z3550,Z3550⟩⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),(R Z5251 u100 100),(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨(R Z1498 u94 94),(R (R Z5756 u43 43) u107 107),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2632,Z6520,Z2632,Z2632⟩,⟨Z4116,(R Z7194 u80 80),Z4116,Z4116⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4263,(R Z7253 u28 28),(R u1 Z15 1)⟩,⟨Z782,Z5287,Z782,Z782⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R Z5783 u117 117) u120 120),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u116 (R u84 Z2701 84) 116),Z6586,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4714 u117 117),(R Z7527 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1008 84),(R Z5408 u117 117),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1827,(R Z5990 u28 28),Z1827,Z1827⟩,⟨Z3018,Z6775,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4845 u100 100) u117 117),(R Z7750 u28 28),(R u65 Z418 65)⟩,⟨(R u71 Z1172 71),Z5515,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2089 57),(R Z6176 u80 80),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3376,(R Z6891 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z586,(R Z5018 u120 120),Z586,Z586⟩,⟨Z1384,(R Z5670 u100 100),Z1384,Z1384⟩,⟨(R u63 Z2409 63),Z6390,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3729,Z7024,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4396,(R Z7299 u80 80),(R u65 Z31 65)⟩,⟨(R u65 Z856 65),Z5314,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u1 Z1677 1),(R (R (R Z5804 u43 43) u107 107) u120 120),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u63 Z2827 63),Z6658,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨Z293,(R Z4748 u120 120),(R Z7593 u28 28),Z293⟩,⟨Z1046,(R (R Z5434 u43 43) u107 107),Z1046,Z1046⟩,⟨Z1919,Z6030,Z1919,Z1919⟩,⟨(R u116 Z3102 116),Z6799,(R u116 Z3102 116),(R u116 Z3102 116)⟩⟩,⟨⟨Z469,(R (R Z4870 u43 43) u107 107),Z7797,Z469⟩,⟨(R u84 Z1219 84),(R (R (R Z5556 u43 43) u107 107) u120 120),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2171,Z6222,Z2171,Z2171⟩,⟨Z3428,(R Z6917 u80 80),Z3428,Z3428⟩⟩,⟨⟨Z620,(R (R Z5051 u117 117) u120 120),Z620,Z620⟩,⟨(R u84 Z1428 84),(R (R Z5694 u100 100) u117 117),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u104 Z2485 104),Z6434,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3982,(R Z7070 u80 80),Z3982,Z3982⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4519 u43 43) u107 107),(R Z7416 u80 80),(R u65 Z63 65)⟩,⟨(R u84 Z904 84),Z5350,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1723,(R Z5835 u120 120),Z1723,Z1723⟩,⟨(R (R Z2877 u117 117) u127 127),Z6719,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z319 71),Z4794,(R Z7649 u28 28),(R u71 Z319 71)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R Z5464 u43 43) u107 107),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z1960,Z6072,Z1960,Z1960⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),Z6831,(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨Z488,(R Z4899 u117 117),Z488,Z488⟩,⟨(R u121 Z1274 121),Z5606,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2261,(R Z6294 u80 80),Z2261,Z2261⟩,⟨Z3503,(R Z6949 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z657,Z5227,Z657,Z657⟩,⟨Z1461,(R Z5729 u120 120),Z1461,Z1461⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),Z6484,(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩,⟨Z4056,(R Z7133 u28 28),Z4056,Z4056⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4614 u43 43) u107 107),(R Z7457 u80 80),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z947 84),(R Z5379 u120 120),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1762 u100 100),Z5956,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u121 Z2953 121),Z6741,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4817 u43 43) u107 107),Z7714,(R u71 Z361 71)⟩,⟨(R u7 Z1135 7),(R Z5484 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6120,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨Z3320,Z6857,Z3320,Z3320⟩⟩,⟨⟨Z547,Z4966,Z547,Z547⟩,⟨Z1338,Z5630,Z1338,Z1338⟩,⟨Z2306,Z6350,Z2306,Z2306⟩,⟨Z3633,(R Z6993 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5268 u43 43) u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u63 Z1557 63),Z5761,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u116 Z2642 116),Z6532,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z4195,Z7204,Z4195,Z4195⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4291,Z7265,(R u65 Z19 65)⟩,⟨(R u1 Z814 1),Z5292,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1639,(R (R Z5790 u43 43) u107 107),Z1639,Z1639⟩,⟨Z2735,Z6604,Z2735,Z2735⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4723 u120 120),Z7538,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5415 u120 120),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1876,Z5998,Z1876,Z1876⟩,⟨(R u63 (R u57 Z3029 57) 63),(R (R Z6783 u28 28) u80 80),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4850 u43 43) u107 107),(R Z7763 u28 28),(R u65 Z427 65)⟩,⟨Z1182,Z5519,Z1182,Z1182⟩,⟨(R u121 Z2126 121),Z6184,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3384,Z6895,Z3384,Z3384⟩⟩,⟨⟨(R Z594 u80 80),(R (R Z5024 u43 43) u107 107),(R Z594 u80 80),(R Z594 u80 80)⟩,⟨Z1389,(R (R (R Z5675 u43 43) u100 100) u107 107),Z1389,Z1389⟩,⟨Z2429,Z6404,Z2429,Z2429⟩,⟨Z3823,(R Z7043 u28 28),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z35,Z4416,(R Z7353 u28 28),Z35⟩,⟨Z873,(R Z5323 u117 117),Z873,Z873⟩,⟨(R u65 Z1694 65),(R (R Z5809 u43 43) u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u63 Z2836 63),Z6672,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z297,Z4770,Z7601,Z297⟩,⟨Z1054,(R Z5439 u117 117),Z1054,Z1054⟩,⟨(R Z1923 u117 117),(R Z6042 u80 80),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u116 Z3114 116),Z6806,(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨Z476,(R (R Z4874 u43 43) u107 107),Z7812,Z476⟩,⟨(R Z1232 u120 120),(R Z5574 u120 120),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2186,Z6240,Z2186,Z2186⟩,⟨Z3446,Z6924,Z3446,Z3446⟩⟩,⟨⟨Z631,Z5198,Z631,Z631⟩,⟨Z1432,(R (R (R Z5702 u100 100) u117 117) u120 120),Z1432,Z1432⟩,⟨Z2507,Z6446,Z2507,Z2507⟩,⟨Z3996,(R Z7075 u80 80),Z3996,Z3996⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4561,(R Z7437 u80 80),(R u65 Z67 65)⟩,⟨Z910,(R (R Z5359 u100 100) u117 117),Z910,Z910⟩,⟨Z1732,(R Z5850 u120 120),Z1732,Z1732⟩,⟨(R (R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64) u184 184),Z6724,(R (R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64) u184 184),(R (R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z326 71),Z4800,Z7659,(R u71 Z326 71)⟩,⟨Z1105,Z5468,Z1105,Z1105⟩,⟨Z1969,Z6086,Z1969,Z1969⟩,⟨(R u63 Z3231 63),(R Z6839 u28 28),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z492,(R Z4933 u117 117),Z492,Z492⟩,⟨(R u121 Z1280 121),Z5611,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2267 u43 43),(R Z6304 u80 80),(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3519,(R Z6961 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R (R Z5238 u43 43) u107 107),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z5741,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R u116 Z2598 116),Z6498,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z4071,Z7142,Z4071,Z4071⟩⟩⟩,⟨⟨⟨Z156,(R Z4633 u117 117),(R Z7465 u80 80),Z156⟩,⟨Z969,(R (R Z5384 u43 43) u107 107),Z969,Z969⟩,⟨Z1771,Z5964,Z1771,Z1771⟩,⟨(R u121 Z2957 121),Z6750,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4828,Z7731,(R u104 (R u71 Z367 71) 104)⟩,⟨(R u7 Z1143 7),(R Z5491 u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2021 71),(R Z6132 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3324,Z6865,Z3324,Z3324⟩⟩,⟨⟨Z553,Z4981,Z553,Z553⟩,⟨Z1352,Z5641,Z1352,Z1352⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6360,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3644,(R Z6998 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R u7 Z722 7),Z5272,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1580,Z5768,Z1580,Z1580⟩,⟨(R u116 Z2647 116),(R Z6544 u28 28),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z4216,(R Z7217 u28 28),Z4216,Z4216⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4320,Z7274,(R u65 Z23 65)⟩,⟨(R u1 Z830 1),(R Z5300 u120 120),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R (R Z1655 u80 80) u94 94),(R (R Z5794 u43 43) u107 107),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z6626,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z269,Z4738,Z7561,Z269⟩,⟨(R u116 (R u84 Z1016 84) 116),(R (R Z5422 u43 43) u107 107),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1893,Z6006,Z1893,Z1893⟩,⟨(R u121 Z3048 121),(R Z6787 u80 80),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z440,Z4860,Z7772,Z440⟩,⟨Z1197,(R (R Z5542 u43 43) u107 107),Z1197,Z1197⟩,⟨Z2145,(R Z6194 u28 28),Z2145,Z2145⟩,⟨Z3390,Z6901,Z3390,Z3390⟩⟩,⟨⟨(R Z598 u80 80),Z5037,(R Z598 u80 80),(R Z598 u80 80)⟩,⟨Z1393,(R Z5680 u100 100),Z1393,Z1393⟩,⟨(R (R (R Z2452 u79 79) u107 107) u127 127),(R Z6412 u28 28),(R (R (R Z2452 u79 79) u107 107) u127 127),(R (R (R Z2452 u79 79) u107 107) u127 127)⟩,⟨Z3898,Z7054,Z3898,Z3898⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4447,Z7370,(R u1 Z39 1)⟩,⟨(R Z887 u20 20),Z5338,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u65 Z1701 65),Z5821,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u63 Z2842 63),Z6706,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u7 Z306 7),Z4776,Z7615,(R u7 Z306 7)⟩,⟨(R Z1073 u117 117),(R (R Z5450 u100 100) u117 117),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),Z6052,(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166)⟩,⟨Z3120,Z6811,Z3120,Z3120⟩⟩,⟨⟨Z480,(R Z4885 u117 117),Z480,Z480⟩,⟨(R u57 Z1245 57),(R (R Z5581 u117 117) u120 120),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2253,(R Z6256 u28 28),Z2253,Z2253⟩,⟨Z3471,Z6929,Z3471,Z3471⟩⟩,⟨⟨(R Z646 u79 79),(R (R Z5213 u43 43) u107 107),(R Z646 u79 79),(R Z646 u79 79)⟩,⟨Z1436,Z5710,Z1436,Z1436⟩,⟨(R u57 Z2518 57),Z6460,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z4019,Z7100,Z4019,Z4019⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4591 u43 43) u107 107),(R (R Z7444 u28 28) u80 80),(R u65 Z71 65)⟩,⟨Z935,Z5367,Z935,Z935⟩,⟨Z1746,(R (R Z5857 u117 117) u120 120),Z1746,Z1746⟩,⟨(R u57 Z2945 57),Z6731,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4806,(R Z7690 u28 28),(R (R u71 Z333 71) u79 79)⟩,⟨Z1121,(R (R Z5473 u43 43) u107 107),Z1121,Z1121⟩,⟨(R u7 Z1992 7),Z6100,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R Z6844 u28 28),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R Z519 u43 43),Z4946,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R Z5618 u43 43) u107 107),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2287,(R (R Z6312 u28 28) u80 80),Z2287,Z2287⟩,⟨Z3545,Z6973,Z3545,Z3545⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z5244 u120 120),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1490,(R Z5750 u120 120),Z1490,Z1490⟩,⟨Z2613,Z6506,Z2613,Z2613⟩,⟨(R (R Z4088 u43 43) u107 107),Z7167,(R (R Z4088 u43 43) u107 107),(R (R Z4088 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4659 u117 117),(R Z7483 u80 80),(R Z164 u20 20)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R (R Z5388 u43 43) u107 107),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R Z1791 u43 43),Z5974,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u121 Z2961 121),Z6755,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4834 u117 117),(R Z7737 u28 28),(R u1 Z392 1)⟩,⟨(R u7 Z1149 7),Z5497,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u104 Z2071 104),Z6142,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z3352,Z6878,Z3352,Z3352⟩⟩,⟨⟨Z561,(R Z4994 u100 100),Z561,Z561⟩,⟨(R (R Z1364 u28 28) u155 155),(R Z5648 u117 117),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨Z2336,Z6368,Z2336,Z2336⟩,⟨Z3651,Z7005,Z3651,Z3651⟩⟩,⟨⟨Z761,(R (R Z5277 u43 43) u107 107),Z761,Z761⟩,⟨(R Z1600 u79 79),Z5772,(R Z1600 u79 79),(R Z1600 u79 79)⟩,⟨Z2655,(R Z6558 u28 28),Z2655,Z2655⟩,⟨Z4232,(R Z7238 u28 28),Z4232,Z4232⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36939 ok36939)
