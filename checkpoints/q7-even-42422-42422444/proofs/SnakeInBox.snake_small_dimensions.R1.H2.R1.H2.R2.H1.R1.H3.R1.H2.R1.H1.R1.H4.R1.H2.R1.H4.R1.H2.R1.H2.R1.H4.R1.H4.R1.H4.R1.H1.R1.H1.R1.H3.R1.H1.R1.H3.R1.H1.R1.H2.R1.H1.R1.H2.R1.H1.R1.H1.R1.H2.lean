import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s29718 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1116976278928293912) (lf 90117) (lf 90117)) (node (lf 15235113123) (lf 954873079279550536) (lf 15235113123) (lf 15235113123)) (node (lf 14631403723) (lf 1130514568553513002) (lf 14631403723) (lf 14631403723)) (lf 2056429)) (node (node (lf 112159850864772) (lf 136347495776284) (lf 112159850864772) (lf 112159850864772)) (node (lf 26941055082509) (lf 116556689129556) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728663) (lf 138004682096744) (lf 1728663) (lf 1728663)) (lf 3244321)) (node (node (lf 954846693886673028) (lf 112157300195380) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1466515) (lf 1130514566271811592) (lf 1466515) (lf 1466515)) (node (lf 1859683) (lf 6051225691885624573972) (lf 1859683) (lf 1859683)) (lf 1116987273641295883)) (node (node (lf 17594132414484) (lf 8486511182484352008250) (lf 17594132414484) (lf 17594132414484)) (node (lf 15235326147) (lf 1130491477735243802) (lf 15235326147) (lf 15235326147)) (node (lf 69826572574827) (lf 909817290588504100) (lf 69826572574827) (lf 69826572574827)) (lf 8486276976612030644248))) (node (node (node (lf 1597603) (lf 8456142876) (lf 1597603) (lf 1597603)) (node (lf 1368103) (lf 8855464086054305038408) (lf 1368103) (lf 1368103)) (node (lf 15906480325) (lf 1130525564072607792) (lf 15906480325) (lf 15906480325)) (lf 69826371108926)) (node (node (lf 1187857) (lf 7822320301741961707564) (lf 1187857) (lf 1187857)) (node (lf 3288719399) (lf 1080983765792981082) (lf 3288719399) (lf 3288719399)) (node (lf 1794139) (lf 693629115311538184) (lf 1794139) (lf 1794139)) (lf 3211569)) (node (node (lf 1237139) (lf 1117015860944044084) (lf 1237139) (lf 1237139)) (node (lf 1581241) (lf 1103478675124649996) (lf 1581241) (lf 1581241)) (node (lf 57181383442500) (lf 1071957876316946452) (lf 57181383442500) (lf 57181383442500)) (lf 1080969471201902603)) (node (node (lf 10805829783) (lf 102263037968442) (lf 10805829783) (lf 10805829783)) (node (lf 97926681115941660810297348) (lf 1130496975696117792) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 62129856913457) (lf 101166478983210) (lf 62129856913457) (lf 62129856913457)) (lf 8855274908481676066840))) (node (node (node (lf 10000375941) (lf 954873077803057180) (lf 10000375941) (lf 10000375941)) (node (lf 11879637129) (lf 954875279644983372) (lf 11879637129) (lf 11879637129)) (node (lf 16174882961) (lf 138001863180350) (lf 16174882961) (lf 16174882961)) (lf 3318163)) (node (node (lf 1450129) (lf 8855464070661142249516) (lf 1450129) (lf 1450129)) (node (lf 1450033) (lf 1117018059967381604) (lf 1450033) (lf 1450033)) (node (lf 9224371956382669815962) (lf 6493920523659648335884) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3277145)) (node (node (lf 88520954929289) (lf 136347898544180) (lf 88520954929289) (lf 88520954929289)) (node (lf 102816351084699) (lf 1130494775867523092) (lf 102816351084699) (lf 102816351084699)) (node (lf 15504007335) (lf 82469278171158) (lf 15504007335) (lf 15504007335)) (lf 123152416636939)) (node (node (lf 87045020344130017658339344) (lf 8265123235300205346880) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 7822338331541218279556) (lf 1130494776941264932) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 64877763379250) (lf 130854232637502) (lf 64877763379250) (lf 64877763379250)) (lf 9150503878454858579992))) (node (node (node (lf 10268778629) (lf 1008926169741606940) (lf 10268778629) (lf 10268778629)) (node (lf 90067113590792198824411146) (lf 8486511196778003169364) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14698569923) (lf 1103512763743715396) (lf 14698569923) (lf 14698569923)) (lf 3293455)) (node (node (lf 14161240211) (lf 1116994970222805044) (lf 14161240211) (lf 14161240211)) (node (lf 11879686289) (lf 1130480481410842632) (lf 11879686289) (lf 11879686289)) (node (lf 15101321435) (lf 828753600296828940) (lf 15101321435) (lf 15101321435)) (lf 864774695634010123)) (node (node (lf 50031738707987) (lf 8265060181606887161914) (lf 50031738707987) (lf 50031738707987)) (node (lf 4362584112) (lf 1130534358286712852) (lf 4362584112) (lf 4362584112)) (node (lf 61030076801099) (lf 828753601639006240) (lf 61030076801099) (lf 61030076801099)) (lf 774702701744455704)) (node (node (lf 1008911880453030032) (lf 9150620994035402981440) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 1646729) (lf 134702523793446) (lf 1646729) (lf 1646729)) (lf 8121147495) (lf 8855446045267516456984)))) (node (node (node (node (lf 286727) (lf 954857684640038940) (lf 286727) (lf 286727)) (node (lf 55528894275619) (lf 8412697192288196706376) (lf 55528894275619) (lf 55528894275619)) (node (lf 42336231399437) (lf 134701583761450) (lf 42336231399437) (lf 42336231399437)) (lf 2105565)) (node (node (lf 253969) (lf 94565113954348) (lf 253969) (lf 253969)) (node (lf 26391299260428) (lf 9150593986731289870426) (lf 26391299260428) (lf 26391299260428)) (node (lf 66526963769429) (lf 5903624711100845686792) (lf 66526963769429) (lf 66526963769429)) (lf 3162407)) (node (node (lf 116558434312324) (lf 1026937269984591924) (lf 116558434312324) (lf 116558434312324)) (node (lf 3557179428) (lf 134699302060040) (lf 3557179428) (lf 3557179428)) (node (lf 7181492323) (lf 7453205263087864905748) (lf 7181492323) (lf 7181492323)) (lf 7113965579)) (node (node (lf 1302559) (lf 1008908579568877626) (lf 1302559) (lf 1302559)) (node (lf 14161633475) (lf 1130500273828397082) (lf 14161633475) (lf 14161633475)) (node (lf 69826438324327) (lf 792724799788285990) (lf 69826438324327) (lf 69826438324327)) (lf 954846689523826712))) (node (node (node (lf 1409359877) (lf 1008908577555300380) (lf 1409359877) (lf 1409359877)) (node (lf 1324114368627269638) (lf 8855473093253559795784) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 8707854107422429315212) (lf 1130534360165761072) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 17248952545)) (node (node (lf 2214731785) (lf 8265096202707324796972) (lf 2214731785) (lf 2214731785)) (node (lf 4228243499) (lf 9150612004428334268512) (lf 4228243499) (lf 4228243499)) (node (lf 51683154083866) (lf 738665111585325064) (lf 51683154083866) (lf 51683154083866)) (lf 3162431)) (node (node (lf 13745439023113) (lf 1080989262411497524) (lf 13745439023113) (lf 13745439023113)) (node (lf 16711622809) (lf 1130514566540247052) (lf 16711622809) (lf 16711622809)) (node (lf 125909316706469) (lf 1071938082557329428) (lf 125909316706469) (lf 125909316706469)) (lf 1026932871938015243)) (node (node (lf 14966579351) (lf 7822320312737077985344) (lf 14966579351) (lf 14966579351)) (node (lf 125907840311491) (lf 134700912328736) (lf 125907840311491) (lf 125907840311491)) (node (lf 7584153648) (lf 882798991359115306) (lf 7584153648) (lf 7584153648)) (lf 8486367048604578218008))) (node (node (node (lf 13221666949) (lf 1080973869248479260) (lf 13221666949) (lf 13221666949)) (node (lf 12416491657) (lf 8855464088253328293964) (lf 12416491657) (lf 12416491657)) (node (lf 131955087179920) (lf 134705073340478) (lf 131955087179920) (lf 131955087179920)) (lf 3260681)) (node (node (lf 3422724115) (lf 1035922480751755308) (lf 3422724115) (lf 3422724115)) (node (lf 62126769446929) (lf 1117018060370149476) (lf 62126769446929) (lf 62126769446929)) (node (lf 15101305045) (lf 7453151215494289850380) (lf 15101305045) (lf 15101305045)) (lf 3293535)) (node (node (lf 101715631349909) (lf 864793390150582330) (lf 101715631349909) (lf 101715631349909)) (node (lf 1126002723126591642) (lf 134702523645972) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 66527500755045) (lf 1071939182068957206) (lf 66527500755045) (lf 66527500755045)) (lf 123153758814219)) (node (node (lf 87046201075363972919787536) (lf 981890280339488832) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 8412670172896167501956) (lf 138001058660388) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 2007219) (lf 130854232637544) (lf 2007219) (lf 2007219)) (lf 954846691000483864))) (node (node (node (lf 106507) (lf 119855223881756) (lf 106507) (lf 106507)) (node (lf 102816082665643) (lf 1008922873220038740) (lf 102816082665643) (lf 102816082665643)) (node (lf 48384216547396) (lf 1130525565817438282) (lf 48384216547396) (lf 48384216547396)) (lf 3162391)) (node (node (lf 46732801122323) (lf 105560230330420) (lf 46732801122323) (lf 46732801122323)) (node (lf 12953460881) (lf 1130488177992351752) (lf 12953460881) (lf 12953460881)) (node (lf 1843297) (lf 101164465717260) (lf 1843297) (lf 1843297)) (lf 94560953008139)) (node (node (lf 85232590957989897410068490) (lf 8265096210403906191418) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 141300197630113) (lf 1130493676490096662) (lf 141300197630113) (lf 141300197630113)) (node (lf 60480320978986) (lf 101165807894560) (lf 60480320978986) (lf 60480320978986)) (lf 954846689523630104)) (node (node (lf 3422855203) (lf 105561572851776) (lf 3422855203) (lf 3422855203)) (node (lf 58829174317131) (lf 1130511269750145062) (lf 58829174317131) (lf 58829174317131)) (lf 66528440295513) (lf 8855464059666025971736)))) (node (node (node (node (lf 548883) (lf 109955995041820) (lf 548883) (lf 548883)) (node (lf 11611185315) (lf 981894678385999944) (lf 11611185315) (lf 11611185315)) (node (lf 5167939596) (lf 138001058758704) (lf 5167939596) (lf 5167939596)) (lf 1153058959936815324)) (node (node (lf 385055) (lf 8043618180232095678508) (lf 385055) (lf 385055)) (node (lf 97318390243469) (lf 1035947768177016922) (lf 97318390243469) (lf 97318390243469)) (node (lf 66526426865689) (lf 666607518621007880) (lf 66526426865689) (lf 66526426865689)) (lf 3309863)) (node (node (lf 1252017190694215698) (lf 1117009263874179124) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 12416606359) (lf 1103463281961631756) (lf 12416606359) (lf 12416606359)) (node (lf 15504023779) (lf 7453223277486374420500) (lf 15504023779) (lf 15504023779)) (lf 102261695397895)) (node (node (lf 6375612447) (lf 9150611983537613340730) (lf 6375612447) (lf 6375612447)) (node (lf 55530236715075) (lf 1130514567479771162) (lf 55530236715075) (lf 55530236715075)) (node (lf 132507192058031) (lf 909828290939273254) (lf 132507192058031) (lf 132507192058031)) (lf 83569997676568))) (node (node (node (lf 2483134469) (lf 1116994970222805020) (lf 2483134469) (lf 2483134469)) (node (lf 1433767) (lf 1117002666804592712) (lf 1433767) (lf 1433767)) (node (lf 15101173961) (lf 138002266783818) (lf 15101173961) (lf 15101173961)) (lf 3162371)) (node (node (lf 10805715085) (lf 9150539918246993887276) (lf 10805715085) (lf 10805715085)) (node (lf 7449600047) (lf 1035951068054077536) (lf 7449600047) (lf 7449600047)) (node (lf 122610379350171) (lf 909801898499457032) (lf 122610379350171) (lf 122610379350171)) (lf 3350935)) (node (node (lf 48929945346057) (lf 1080990361923141684) (lf 48929945346057) (lf 48929945346057)) (node (lf 1531963) (lf 1130534357749841932) (lf 1531963) (lf 1531963)) (node (lf 1099004218327990436) (lf 720658410730946582) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 1117004865827602443)) (node (node (lf 53330676293663) (lf 8855337980866691924032) (lf 53330676293663) (lf 53330676293663)) (node (lf 125908377215173) (lf 1130514567882424352) (lf 125908377215173) (lf 125908377215173)) (node (lf 17248952497) (lf 101166881636400) (lf 17248952497) (lf 17248952497)) (lf 8265042148516679974936))) (node (node (node (lf 319495) (lf 112157300195356) (lf 319495) (lf 319495)) (node (lf 96768164659336) (lf 1117004865827848268) (lf 96768164659336) (lf 96768164659336)) (node (lf 6107603027) (lf 134706147213374) (lf 6107603027) (lf 6107603027)) (lf 3195149)) (node (node (lf 5570256915) (lf 9150666019036560490540) (lf 5570256915) (lf 5570256915)) (node (lf 91882494649641645491191824) (lf 9150666050922397696102) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 53332690034767) (lf 8781316788803793485836) (lf 53332690034767) (lf 53332690034767)) (lf 3309929)) (node (node (lf 828750302635278484) (lf 7822320309438543102010) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 69823216705583) (lf 1103489670777962516) (lf 69823216705583) (lf 69823216705583)) (node (lf 66527500755017) (lf 720660609754202138) (lf 66527500755017) (lf 66527500755017)) (lf 125352782102539)) (node (node (lf 123708011454623) (lf 1008911878103760960) (lf 123708011454623) (lf 123708011454623)) (node (lf 15436677314) (lf 134701180977188) (lf 15436677314) (lf 15436677314)) (node (lf 1859795) (lf 999910174259609674) (lf 1859795) (lf 1859795)) (lf 8412697165899917639704))) (node (node (node (lf 1155085) (lf 123153758814236) (lf 1155085) (lf 1155085)) (node (lf 95669055742114) (lf 9150611997831264501844) (lf 95669055742114) (lf 95669055742114)) (node (lf 117112149942421) (lf 134705073340504) (lf 117112149942421) (lf 117112149942421)) (lf 3293463)) (node (node (lf 29139004465157) (lf 954873077803057204) (lf 29139004465157) (lf 29139004465157)) (node (lf 8855301943827497320592) (lf 1130494775062216712) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 6510329888) (lf 909804096448970764) (lf 6510329888) (lf 6510329888)) (lf 123151744991243)) (node (node (lf 119857371898002) (lf 9150539925943575281722) (lf 119857371898002) (lf 119857371898002)) (node (lf 140750441808032) (lf 138001058545686) (lf 140750441808032) (lf 140750441808032)) (node (lf 16175177933) (lf 1071944679627096096) (lf 16175177933) (lf 16175177933)) (lf 1035911484024258584)) (node (node (lf 11208532131) (lf 8412634141893413404744) (lf 11208532131) (lf 11208532131)) (node (lf 58829979607107) (lf 134701315325990) (lf 58829979607107) (lf 58829979607107)) (lf 8121024600) (lf 8855473066865280729112)))) (node (node (node (node (lf 1335429) (lf 125351036878876) (lf 1335429) (lf 1335429)) (node (lf 15369347237) (lf 9150593976835685220424) (lf 15369347237) (lf 15369347237)) (node (lf 13758980237) (lf 1130514568956166192) (lf 13758980237) (lf 13758980237)) (lf 69826438225983)) (node (node (lf 1302673) (lf 837764097147093036) (lf 1302673) (lf 1302673)) (node (lf 1062944631225090188) (lf 1080983764853407834) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 66526426767385) (lf 675614716802023432) (lf 66526426767385) (lf 66526426767385)) (lf 3244331)) (node (node (lf 10268893331) (lf 119855223881780) (lf 10268893331) (lf 10268893331)) (node (lf 12349489302) (lf 1130491476795719692) (lf 12349489302) (lf 12349489302)) (node (lf 15504007331) (lf 101165002375188) (lf 15504007331) (lf 15504007331)) (lf 954868679756480523)) (node (node (lf 4228112407) (lf 9150620990736868098106) (lf 4228112407) (lf 4228112407)) (node (lf 55531042054213) (lf 137999044902938) (lf 55531042054213) (lf 55531042054213)) (node (lf 16108085422) (lf 1071957877524906022) (lf 16108085422) (lf 16108085422)) (lf 7822257240352062128152))) (node (node (node (lf 9463472261) (lf 1026926274868150300) (lf 9463472261) (lf 9463472261)) (node (lf 11879637157) (lf 1117002667207360584) (lf 11879637157) (lf 11879637157)) (node (lf 15101173905) (lf 16845832296) (lf 15101173905) (lf 15101173905)) (lf 3227907)) (node (node (lf 11879456905) (lf 981879285223211052) (lf 11879456905) (lf 11879456905)) (node (lf 11745452199) (lf 8855473108646722584676) (lf 11745452199) (lf 11745452199)) (node (lf 9224371956933029675210) (lf 5903624713299868942348) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3162443)) (node (node (lf 48930482233353) (lf 136347495776308) (lf 48930482233353) (lf 48930482233353)) (node (lf 34088820293674) (lf 1103469879568367636) (lf 34088820293674) (lf 34088820293674)) (node (lf 61029942616103) (lf 765694405930991638) (lf 61029942616103) (lf 61029942616103)) (lf 1008926169741606923)) (node (node (lf 53330676293661) (lf 8265096213702441074752) (lf 53330676293661) (lf 53330676293661)) (node (lf 117111747289221) (lf 1130525562998865952) (lf 117111747289221) (lf 117111747289221)) (node (lf 974899) (lf 909823887658270768) (lf 974899) (lf 974899)) (lf 8855337958876459368472))) (node (node (node (lf 9740205138888510980100) (lf 1026937269984591900) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1400875) (lf 8855419056655101018196) (lf 1400875) (lf 1400875)) (node (lf 14295916691) (lf 134703328460868) (lf 14295916691) (lf 14295916691)) (lf 3162383)) (node (node (lf 14161191059) (lf 1008908577555300404) (lf 14161191059) (lf 14161191059)) (node (lf 12953460911) (lf 131949851967594) (lf 12953460911) (lf 12953460911)) (node (lf 69825364451359) (lf 6051252709085342334988) (lf 69825364451359) (lf 69825364451359)) (lf 3162487)) (node (node (lf 1269787) (lf 8855337977568157040698) (lf 1269787) (lf 1269787)) (node (lf 11732696719620923834398) (lf 1130525562193559572) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 66528037642313) (lf 909828290133966874) (lf 66528037642313) (lf 66528037642313)) (lf 136347495776267)) (node (node (lf 1008894837821472912) (lf 9150611986836148224064) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 57729259970569) (lf 1130534359360454692) (lf 57729259970569) (lf 57729259970569)) (lf 2040053) (lf 981868290106933272))) (node (node (node (lf 81000834017446539126980612) (lf 125352782102556) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1417261) (lf 9150621005030519259220) (lf 1417261) (lf 1417261)) (node (lf 1098995421161226388) (lf 134705073422430) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3244315)) (node (node (lf 83418980840616371656237060) (lf 109958276907060) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 3557187603) (lf 134702523547656) (lf 3557187603) (lf 3557187603)) (node (lf 15101321377) (lf 5903633724897170210836) (lf 15101321377) (lf 15101321377)) (lf 8455946251)) (node (node (lf 18143888236565) (lf 8855419042361449857082) (lf 18143888236565) (lf 18143888236565)) (node (lf 6644392003) (lf 1130525562327777302) (lf 6644392003) (lf 6644392003)) (node (lf 15906480301) (lf 792723700276658212) (lf 15906480301) (lf 15906480301)) (lf 774702702281457688)) (node (node (lf 11476983971) (lf 918844283602698312) (lf 11476983971) (lf 11476983971)) (node (lf 99740291233317385788735498) (lf 1130500274902138922) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 140754200461496) (lf 1116976278525526040))))) (node (node (node (node (node (lf 155653) (lf 94561490010140) (lf 155653) (lf 155653)) (node (lf 8338730055520019054755) (lf 8855392028460266979400) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 119860459299010) (lf 134701583630378) (lf 119860459299010) (lf 119860459299010)) (lf 2056413)) (node (node (lf 918828891648401540) (lf 1117024657037197340) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 26391299309604) (lf 9150666041026793046100) (lf 26391299309604) (lf 26391299309604)) (node (lf 1826967) (lf 5460866824533992112136) (lf 1826967) (lf 1826967)) (lf 3277089)) (node (node (lf 116558434312338) (lf 1117004865827602484) (lf 116558434312338) (lf 116558434312338)) (node (lf 12550824099) (lf 134699301928968) (lf 12550824099) (lf 12550824099)) (node (lf 6913040483) (lf 828747003763834900) (lf 6913040483) (lf 6913040483)) (lf 105557411659787)) (node (node (lf 17594132414476) (lf 1008908578226700346) (lf 17594132414476) (lf 17594132414476)) (node (lf 1663171) (lf 1130493676758532122) (lf 1663171) (lf 1663171)) (node (lf 62129856929871) (lf 1071946878650351652) (lf 62129856929871) (lf 62129856929871)) (lf 9150359763266782461976))) (node (node (node (lf 106663500726404) (lf 864793387331960860) (lf 106663500726404) (lf 106663500726404)) (node (lf 1324083581831888902) (lf 9150611991234194735176) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 13758931085) (lf 134701986414640) (lf 13758931085) (lf 13758931085)) (lf 17249018097)) (node (node (lf 1140957193) (lf 9150485875051465343020) (lf 1140957193) (lf 1140957193)) (node (lf 4228259887) (lf 1117012562812010586) (lf 4228259887) (lf 4228259887)) (node (lf 52232909840411) (lf 693629116385280008) (lf 52232909840411) (lf 52232909840411)) (lf 3244337)) (node (node (lf 1302679) (lf 123153758814260) (lf 1302679) (lf 1302679)) (node (lf 12953526425) (lf 1130500272888872972) (lf 12953526425) (lf 12953526425)) (node (lf 57181383442468) (lf 81369766543380) (lf 57181383442468) (lf 57181383442468)) (lf 1116998268757737483)) (node (node (lf 14966595743) (lf 9150666026733141884986) (lf 14966595743) (lf 14966595743)) (node (lf 117111478853827) (lf 1103478676466827296) (lf 117111478853827) (lf 117111478853827)) (node (lf 7584202856) (lf 101166479114282) (lf 7584202856) (lf 7584202856)) (lf 9150422813661565763608))) (node (node (node (lf 11074117765) (lf 1008916274136809500) (lf 11074117765) (lf 11074117765)) (node (lf 12416508041) (lf 9150566957436944203852) (lf 12416508041) (lf 12416508041)) (node (lf 16175079569) (lf 138002265882686) (lf 16175079569) (lf 16175079569)) (lf 3178761)) (node (node (lf 1204243) (lf 9150611975841031946284) (lf 1204243) (lf 1204243)) (node (lf 35737416622125) (lf 125352782151780) (lf 35737416622125) (lf 35737416622125)) (node (lf 15101305051) (lf 828743704692031500) (lf 15101305051) (lf 15101305051)) (lf 3342681)) (node (node (lf 101715631349911) (lf 7527136375461634375738) (lf 101715631349911) (lf 101715631349911)) (node (lf 137451504287914) (lf 1130496974890811412) (lf 137451504287914) (lf 137451504287914)) (node (lf 16040911015) (lf 882787996242837526) (lf 16040911015) (lf 16040911015)) (lf 1080987063388209163)) (node (node (lf 87046200935750735069642768) (lf 981890278997311552) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 8412634141899923931268) (lf 1130496975964553252) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 2056437) (lf 1071964475802632260) (lf 2056437) (lf 2056437)) (lf 8265096191712208519192))) (node (node (node (lf 10268844169) (lf 1035947767908483100) (lf 10268844169) (lf 10268844169)) (node (lf 90068884478223274941366282) (lf 1008922871877861460) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14698569875) (lf 1130534361507938372) (lf 14698569875) (lf 14698569875)) (lf 3326223)) (node (node (lf 7748434236364146507923) (lf 102263037575220) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16174686381) (lf 1103463281693196296) (lf 16174686381) (lf 16174686381)) (node (lf 15101321375) (lf 765688908372852748) (lf 15101321375) (lf 15101321375)) (lf 954846689523597319)) (node (node (lf 85231410240267290920763402) (lf 918836585679126586) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4362584096) (lf 1130488178931875862) (lf 4362584096) (lf 4362584096)) (node (lf 61030076604459) (lf 747685504979615776) (lf 61030076604459) (lf 61030076604459)) (lf 83566373601304)) (node (node (lf 1335331) (lf 1035933475868033088) (lf 1335331) (lf 1335331)) (node (lf 13490495625) (lf 138001058676774) (lf 13490495625) (lf 13490495625)) (lf 8523800679) (lf 9150593950447406153752)))) (node (node (node (node (lf 155659) (lf 981879282806915100) (lf 155659) (lf 155659)) (node (lf 55528894341157) (lf 8486484168583169130568) (lf 55528894341157) (lf 55528894341157)) (node (lf 5167988804) (lf 138000118644778) (lf 5167988804) (lf 5167988804)) (lf 2007277)) (node (node (lf 385041) (lf 1116987273641361452) (lf 385041) (lf 385041)) (node (lf 97318390292645) (lf 1008926171754922074) (lf 97318390292645) (lf 97318390292645)) (node (lf 53332287332377) (lf 7453151213295266594824) (lf 53332287332377) (lf 53332287332377)) (lf 3211559)) (node (node (lf 1237015) (lf 1035944469373550644) (lf 1237015) (lf 1237015)) (node (lf 3557179412) (lf 137997836943368) (lf 3557179412) (lf 3557179412)) (node (lf 7181459523) (lf 720657310145576980) (lf 7181459523) (lf 7181459523)) (lf 136347495333895)) (node (node (lf 2214846491) (lf 8486529196882861523002) (lf 2214846491) (lf 2214846491)) (node (lf 15235375299) (lf 138001058578458) (lf 15235375299) (lf 15235375299)) (node (lf 69826438324303) (lf 8781442903887011250214) (lf 69826438324303) (lf 69826438324303)) (lf 1008889885857579032))) (node (node (node (lf 2483101701) (lf 1026922976333217820) (lf 2483101701) (lf 2483101701)) (node (lf 10847144907794593103878) (lf 9150620998433449492552) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 6375989323) (lf 16443179070) (lf 6375989323) (lf 6375989323)) (lf 17248952513)) (node (node (lf 3288473609) (lf 8412670155297269645356) (lf 3288473609) (lf 3288473609)) (node (lf 7449468971) (lf 1026943868799320160) (lf 7449468971) (lf 7449468971)) (node (lf 51683154018330) (lf 828753600028393480) (lf 51683154018330) (lf 51683154018330)) (lf 3244351)) (node (node (lf 48929945346069) (lf 1117018059967332404) (lf 48929945346069) (lf 48929945346069)) (node (lf 12953526425) (lf 134699570364428) (lf 12953526425) (lf 12953526425)) (node (lf 130307497435301) (lf 1071938082557460500) (lf 130307497435301) (lf 130307497435301)) (lf 112157300195339)) (node (node (lf 999887088878043286) (lf 8265042170506912530496) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 125908377182403) (lf 137999447212064) (lf 125908377182403) (lf 125908377182403)) (node (lf 17248952559) (lf 909820589123387434) (lf 17248952559) (lf 17248952559)) (lf 9150449835259330035736))) (node (node (node (lf 13221798021) (lf 1117002666804314140) (lf 13221798021) (lf 13221798021)) (node (lf 12416589961) (lf 9150611993433217990732) (lf 12416589961) (lf 12416589961)) (node (lf 131956429389968) (lf 138003608223806) (lf 131956429389968) (lf 131956429389968)) (lf 3293449)) (node (node (lf 5570207763) (lf 1080958476085968940) (lf 5570207763) (lf 5570207763)) (node (lf 11215908654132681342992) (lf 1080990361923174502) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 15101305037) (lf 666609716570521612) (lf 15101305037) (lf 15101305037)) (lf 3318163)) (node (node (lf 101715094446217) (lf 8855301948771138011194) (lf 101715094446217) (lf 101715094446217)) (node (lf 69823350956091) (lf 138001058529300) (lf 69823350956091) (lf 69823350956091)) (node (lf 57731273498697) (lf 6051252716781923729434) (lf 57731273498697) (lf 57731273498697)) (lf 125351439925259)) (node (node (lf 87046201075363972785569808) (lf 8412724209487914467392) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 1646787) (lf 137999715647524) (lf 1646787) (lf 1646787)) (node (lf 2056419) (lf 111056580591678) (lf 2056419) (lf 2056419)) (lf 8855392002071987912728))) (node (node (node (lf 221195) (lf 1026943867054456860) (lf 221195) (lf 221195)) (node (lf 102815948431523) (lf 8486529211176512684116) (lf 102815948431523) (lf 102815948431523)) (node (lf 48384216547348) (lf 134703731245130) (lf 48384216547348) (lf 48384216547348)) (lf 3211543)) (node (node (lf 29139004497941) (lf 1080969471201902644) (lf 29139004497941) (lf 29139004497941)) (node (lf 16174817457) (lf 1130491476527284232) (lf 16174817457) (lf 16174817457)) (node (lf 53332690018337) (lf 101164465848332) (lf 53332690018337) (lf 53332690018337)) (lf 105557411463179)) (node (node (lf 120409073901723) (lf 8486457139288823463994) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115221553312) (lf 1130494776001740822) (lf 106115221553312) (lf 106115221553312)) (node (lf 60480320782378) (lf 87966836310048) (lf 60480320782378) (lf 60480320782378)) (lf 981868287690506264)) (node (node (lf 2886000675) (lf 9150666030031676768320) (lf 2886000675) (lf 2886000675)) (node (lf 50032947060803) (lf 1130514568285077542) (lf 50032947060803) (lf 50032947060803)) (lf 66528373178456) (lf 9150611964845915668504)))) (node (node (node (node (lf 548899) (lf 112155286732828) (lf 548899) (lf 548899)) (node (lf 15369281699) (lf 8412724213885960978504) (lf 15369281699) (lf 15369281699)) (node (lf 13758980293) (lf 138000520953904) (lf 13758980293) (lf 13758980293)) (lf 69826975227999)) (node (node (lf 647199) (lf 8264979109117012951084) (lf 647199) (lf 647199)) (node (lf 792728653582860428) (lf 8855473103149164445786) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 66526963769417) (lf 5903633718300100444168) (lf 66526963769417) (lf 66526963769417)) (lf 3326247)) (node (node (lf 1252013892092182534) (lf 116556688949300) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 12416508055) (lf 1130484879725854732) (lf 12416508055) (lf 12416508055)) (node (lf 15369789635) (lf 828753600833699860) (lf 15369789635) (lf 15369789635)) (lf 102261695397899)) (node (node (lf 2080595991) (lf 1026922978078392378) (lf 2080595991) (lf 2080595991)) (node (lf 46734412128323) (lf 137999044771866) (lf 46734412128323) (lf 46734412128323)) (node (lf 16108085478) (lf 101166210547750) (lf 16108085478) (lf 16108085478)) (lf 1080947480969248792))) (node (node (node (lf 4630618117) (lf 102263037575196) (lf 4630618117) (lf 4630618117)) (node (lf 15503581351) (lf 109959619362888) (lf 15503581351) (lf 15503581351)) (node (lf 16174915785) (lf 16443179096) (lf 16174915785) (lf 16174915785)) (lf 3187075)) (node (node (lf 11879456909) (lf 954857687458938924) (lf 11879456909) (lf 11879456909)) (node (lf 11879702699) (lf 1117015860944126048) (lf 11879702699) (lf 11879702699)) (node (lf 122610245066907) (lf 74773770731528) (lf 122610245066907) (lf 122610245066907)) (lf 3178821)) (node (node (lf 18143619751945) (lf 1117019159478976564) (lf 18143619751945) (lf 18143619751945)) (node (lf 34638576115739) (lf 1103464382010146836) (lf 34638576115739) (lf 34638576115739)) (node (lf 9003074083391570215076) (lf 738672808166719510) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 112158642372619)) (node (node (lf 35736342732825) (lf 9150485886046581620800) (lf 35736342732825) (lf 35736342732825)) (node (lf 117111478853765) (lf 134700912541728) (lf 117111478853765) (lf 117111478853765)) (node (lf 1153054011731837104) (lf 101166881767472) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 8412616101106624823320))) (node (node (node (lf 1122313) (lf 1117004865827602460) (lf 1122313) (lf 1122313)) (node (lf 101166211170440) (lf 9150666036628746534988) (lf 101166211170440) (lf 101166211170440)) (node (lf 1745107) (lf 138004682096702) (lf 1745107) (lf 1745107)) (lf 3244301)) (node (node (lf 10134659219) (lf 1116987274044571692) (lf 10134659219) (lf 10134659219)) (node (lf 11216124835161333678096) (lf 1080990362862747750) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 69825498701915) (lf 675616915825278988) (lf 69825498701915) (lf 69825498701915)) (lf 3342697)) (node (node (lf 828746454143238280) (lf 8265042167208377647162) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 69823216705567) (lf 1130514567077117972) (lf 69823216705567) (lf 69823216705567)) (node (lf 66528037642341) (lf 828753601236353050) (lf 66528037642341) (lf 66528037642341)) (lf 1117019159478976519)) (node (node (lf 106113677861009) (lf 8486529200181396406336) (lf 106113677861009) (lf 106113677861009)) (node (lf 1646665) (lf 1130525563267301412) (lf 1646665) (lf 1646665)) (node (lf 1859763) (lf 111057654448202) (lf 1859763) (lf 1859763)) (lf 8486484142194890063896))) (node (node (node (lf 42334217805837) (lf 1035953265466703900) (lf 42334217805837) (lf 42334217805837)) (node (lf 102266259734699) (lf 1026937271729553492) (lf 102266259734699) (lf 102266259734699)) (node (lf 121510330671253) (lf 16442523736) (lf 121510330671253) (lf 121510330671253)) (lf 3326231)) (node (node (lf 46732801187861) (lf 1008916274136809524) (lf 46732801187861) (lf 46732801187861)) (node (lf 1466419) (lf 1130496974085505032) (lf 1466419) (lf 1466419)) (node (lf 6510280736) (lf 909804097522712588) (lf 6510280736) (lf 6510280736)) (lf 7113768971)) (node (node (lf 119859250970779) (lf 954865384040333370) (lf 119859250970779) (lf 119859250970779)) (node (lf 1153027619828400288) (lf 137998776123414) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 16175177901) (lf 999887085186564128) (lf 16175177901) (lf 16175177901)) (lf 1080947480969052184)) (node (node (lf 11476967587) (lf 8486421118188385828936) (lf 11476967587) (lf 11476967587)) (node (lf 99739700883462732043010058) (lf 137999850209318) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 17181909236) (lf 9150620972045170425880)))) (node (node (node (node (lf 1597573) (lf 126450682724380) (lf 1597573) (lf 1597573)) (node (lf 15369281669) (lf 1008916276150272072) (lf 15369281669) (lf 15369281669)) (node (lf 112713566560397) (lf 134701986283568) (lf 112713566560397) (lf 112713566560397)) (lf 69826908110942)) (node (node (lf 1433745) (lf 8412580083304722071596) (lf 1433745) (lf 1433745)) (node (lf 1062946280693858444) (lf 1117012562409242714) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12691792317210304249880) (lf 675614717875765256) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3260715)) (node (node (lf 10268893331) (lf 1026943867054456884) (lf 10268893331) (lf 10268893331)) (node (lf 101167016493206) (lf 1130493675819008012) (lf 101167016493206) (lf 101167016493206)) (node (lf 1035953273856082082) (lf 101165002588180) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 981890277923356679)) (node (node (lf 6375596055) (lf 1035930177333149754) (lf 6375596055) (lf 6375596055)) (node (lf 55531042086981) (lf 1130534358689366042) (lf 55531042086981) (lf 55531042086981)) (node (lf 131957436235950) (lf 1071947978161979430) (lf 131957436235950) (lf 131957436235950)) (lf 8264979098121896673304))) (node (node (node (lf 10000343173) (lf 105560230330396) (lf 10000343173) (lf 10000343173)) (node (lf 12416508069) (lf 8486457149184428113996) (lf 12416508069) (lf 12416508069)) (node (lf 16174915729) (lf 134706147819630) (lf 16174915729) (lf 16174915729)) (lf 3252619)) (node (node (lf 1187977) (lf 9150593961442522431532) (lf 1187977) (lf 1187977)) (node (lf 16040452267) (lf 9150621013826612281444) (lf 16040452267) (lf 16040452267)) (node (lf 9224371956933029675162) (lf 6051198665889813790732) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3195211)) (node (node (lf 88520954929301) (lf 8456585268) (lf 88520954929301) (lf 88520954929301)) (node (lf 34088820293658) (lf 1130491477332590612) (lf 34088820293658) (lf 34088820293658)) (node (lf 495453140528414758) (lf 792716003695263766) (lf 495453140528414758) (lf 495453140528414758)) (lf 1117012562409111559)) (node (node (lf 35736342700049) (lf 954868681233039424) (lf 35736342700049) (lf 35736342700049)) (node (lf 125907840311429) (lf 134700912672800) (lf 125907840311429) (lf 125907840311429)) (node (lf 811091) (lf 96764003287088) (lf 811091) (lf 811091)) (lf 9150485864056349065240))) (node (node (node (lf 9740205143286557491204) (lf 1035944469373550620) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 32438747504683) (lf 9150566961834990714964) (lf 32438747504683) (lf 32438747504683)) (node (lf 1794259) (lf 1103503967650562116) (lf 1794259) (lf 1794259)) (lf 3211535)) (node (node (lf 10403111059) (lf 1026922976333217844) (lf 10403111059) (lf 10403111059)) (node (lf 16174686383) (lf 136347898544234) (lf 16174686383) (lf 16174686383)) (node (lf 12913153249393756454942) (lf 828750301761896460) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3252619)) (node (node (lf 50029725442067) (lf 9150485882748046737466) (lf 50029725442067) (lf 50029725442067)) (node (lf 11732696719070832476190) (lf 134700107366420) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 13282160193960349040712) (lf 101165405241370) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 8456585227)) (node (node (lf 1008911880453079192) (lf 1026926276613275712) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 57730333745161) (lf 1130496976098770982) (lf 57730333745161) (lf 57730333745161)) (lf 2007269) (lf 8412724187497681911832))) (node (node (node (lf 112711552868493) (lf 1080990361923141660) (lf 112711552868493) (lf 112711552868493)) (node (lf 26941055131685) (lf 1035944470984310868) (lf 26941055131685) (lf 26941055131685)) (node (lf 9003002017000365523092) (lf 138003608305758) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3277083)) (node (node (lf 117108257235091) (lf 1080973869248479284) (lf 117108257235091) (lf 117108257235091)) (node (lf 3959840803) (lf 138001058430984) (lf 3959840803) (lf 3959840803)) (node (lf 15101304993) (lf 675621313871790100) (lf 15101304993) (lf 15101304993)) (lf 837764092583575559)) (node (node (lf 18143888236557) (lf 9150566947541339553850) (lf 18143888236557) (lf 18143888236557)) (node (lf 1614019) (lf 134700241584150) (lf 1614019) (lf 1614019)) (node (lf 1080994217999302828) (lf 101166076330020) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 7379472332187444281368)) (node (node (lf 12013854883) (lf 8265096218100487585864) (lf 12013854883) (lf 12013854883)) (node (lf 120410282221763) (lf 138001058709546) (lf 120410282221763) (lf 120410282221763)) (lf 2056411) (lf 83571340296216))))) (node (node (node (node (node (lf 286725) (lf 837764092583575580) (lf 286725) (lf 286725)) (node (lf 1351717) (lf 9150539933640156676168) (lf 1351717) (lf 1351717)) (node (lf 14631395522) (lf 138000118513706) (lf 14631395522) (lf 14631395522)) (lf 2105589)) (node (node (lf 112161729937549) (lf 136347898544156) (lf 112161729937549) (lf 112161729937549)) (node (lf 26391299309580) (lf 1080980467258097748) (lf 26391299309580) (lf 26391299309580)) (node (lf 14899888278) (lf 5534689829625983565832) (lf 14899888278) (lf 14899888278)) (lf 3178789)) (node (node (lf 954846693886673028) (lf 112158642372660) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12550824083) (lf 137997836812296) (lf 12550824083) (lf 12550824083)) (node (lf 7181475939) (lf 6051252713483388846100) (lf 7181475939) (lf 7181475939)) (lf 112155286732811)) (node (node (lf 15944663597068) (lf 8855446063959214129210) (lf 15944663597068) (lf 15944663597068)) (node (lf 1728707) (lf 1130494776270176282) (lf 1728707) (lf 1728707)) (node (lf 69826572574823) (lf 828755801064947750) (lf 69826572574823) (lf 69826572574823)) (lf 837753097467363352))) (node (node (node (lf 1089541) (lf 954865381221548060) (lf 1089541) (lf 1089541)) (node (lf 10847144907794593103878) (lf 1026930674659786824) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14832738445) (lf 138000521297968) (lf 14832738445) (lf 14832738445)) (lf 17249018081)) (node (node (lf 2214731789) (lf 900814491930394668) (lf 2214731789) (lf 2214731789)) (node (lf 7449485359) (lf 8486529217773582450784) (lf 7449485359) (lf 7449485359)) (node (lf 50033349713947) (lf 720650713075810312) (lf 50033349713947) (lf 50033349713947)) (lf 3260721)) (node (node (lf 1253401) (lf 1035953265466703924) (lf 1253401) (lf 1253401)) (node (lf 1515673) (lf 137998105034764) (lf 1515673) (lf 1515673)) (node (lf 55531914428452) (lf 909808494495481876) (lf 55531914428452) (lf 55531914428452)) (lf 105561572507655)) (node (node (lf 10671579287) (lf 1080966173606936634) (lf 10671579287) (lf 10671579287)) (node (lf 125907571876035) (lf 1130500274231050272) (lf 125907571876035) (lf 125907571876035)) (node (lf 62129789796400) (lf 1071957877793341482) (lf 62129789796400) (lf 62129789796400)) (lf 8043645190834743672856))) (node (node (node (lf 13221601413) (lf 1026930672914726940) (lf 13221601413) (lf 13221601413)) (node (lf 12416589989) (lf 9150593979034708475980) (lf 12416589989) (lf 12416589989)) (node (lf 131956429390024) (lf 16442392638) (lf 131956429390024) (lf 131956429390024)) (lf 3211529)) (node (node (lf 1543675923) (lf 1035922479409578028) (lf 1543675923) (lf 1543675923)) (node (lf 62126769446957) (lf 9150666049822886068324) (lf 62126769446957) (lf 62126769446957)) (node (lf 14832853205) (lf 666609714825691148) (lf 14832853205) (lf 14832853205)) (lf 3211615)) (node (node (lf 101715094462601) (lf 8043645209526441345082) (lf 101715094462601) (lf 101715094462601)) (node (lf 137451504287898) (lf 1103478675661520916) (lf 137451504287898) (lf 137451504287898)) (node (lf 130857387704486) (lf 909809594007109654) (lf 130857387704486) (lf 130857387704486)) (lf 1117015860944044039)) (node (node (lf 87046201075363972919820312) (lf 8855419045659984740416) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 8412670170696942895236) (lf 1103478676735262756) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 2007267) (lf 111063023157322) (lf 2007267) (lf 2007267)) (lf 8412670144302153367576))) (node (node (node (lf 13490135177) (lf 1080983764853276700) (lf 13490135177) (lf 13490135177)) (node (lf 90068884532267570048622602) (lf 8855446078252865290324) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1744981) (lf 134703731114058) (lf 1744981) (lf 1744981)) (lf 3195157)) (node (node (lf 1220629) (lf 981890277923356724) (lf 1220629) (lf 1220629)) (node (lf 132504104607917) (lf 1130484879457419272) (lf 132504104607917) (lf 132504104607917)) (node (lf 14967070879) (lf 792710506137124876) (lf 14967070879) (lf 14967070879)) (lf 954846689523597323)) (node (node (lf 85232590831888008332066826) (lf 9150503897146556252218) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4362469408) (lf 1103469879702585366) (lf 4362469408) (lf 4362469408)) (node (lf 58830516477995) (lf 765699903489130528) (lf 58830516477995) (lf 58830516477995)) (lf 837753097467166744)) (node (node (lf 2617548835) (lf 1080969471202246720) (lf 2617548835) (lf 2617548835)) (node (lf 1663051) (lf 137999849865254) (lf 1663051) (lf 1663051)) (lf 1684415537923154022) (lf 1008889887871205400)))) (node (node (node (node (lf 286731) (lf 1008900880973791260) (lf 286731) (lf 286731)) (node (lf 10773348923200854310916) (lf 8855419050058031251528) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5167988748) (lf 1130534359763107882) (lf 5167988748) (lf 5167988748)) (lf 2007261)) (node (node (lf 647185) (lf 94566456131628) (lf 647185) (lf 647185)) (node (lf 97318390292621) (lf 9150612001129799385178) (lf 97318390292621) (lf 97318390292621)) (node (lf 66526426865737) (lf 666607517547266056) (lf 66526426865737) (lf 66526426865737)) (lf 3227943)) (node (node (lf 10256524826167014998022) (lf 116555346772020) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 29140413874196) (lf 1103512759717183496) (lf 29140413874196) (lf 29140413874196)) (node (lf 7181459491) (lf 8191075026037589147668) (lf 7181459491) (lf 7181459491)) (lf 136347495333899)) (node (node (lf 2214846487) (lf 1026922976736215098) (lf 2214846487) (lf 2214846487)) (node (lf 1613893) (lf 137999044558874) (lf 1613893) (lf 1613893)) (node (lf 69826438324271) (lf 101166210334758) (lf 69826438324271) (lf 69826438324271)) (lf 1026904284635496472))) (node (node (node (lf 4630585349) (lf 102261695397916) (lf 4630585349) (lf 4630585349)) (node (lf 1368227) (lf 1035937873914544200) (lf 1368227) (lf 1368227)) (node (lf 7449731147) (lf 16845832254) (lf 7449731147) (lf 7449731147)) (lf 17248821441)) (node (node (lf 3288604689) (lf 8486457131592242069548) (lf 3288604689) (lf 3288604689)) (node (lf 4228243495) (lf 8855473106447699329120) (lf 4228243495) (lf 4228243495)) (node (lf 50033282596890) (lf 6494019600652427411464) (lf 50033282596890) (lf 50033282596890)) (lf 3277119)) (node (node (lf 18143619768329) (lf 125352782102580) (lf 18143619768329) (lf 18143619768329)) (node (lf 16711688377) (lf 1130525561656688652) (lf 16711688377) (lf 16711688377)) (node (lf 1099008066820260036) (lf 828747003898052630) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 1080976068271767563)) (node (node (lf 1318945) (lf 8412616123096857378880) (lf 1318945) (lf 1318945)) (node (lf 117111747322053) (lf 1103489671583268896) (lf 117111747322053) (lf 117111747322053)) (node (lf 16175194289) (lf 93465468403754) (lf 16175194289) (lf 16175194289)) (lf 864774699795087384))) (node (node (node (lf 73735) (lf 109959619084316) (lf 73735) (lf 73735)) (node (lf 828759099600830600) (lf 8855473095452583051340) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 131956429357200) (lf 16442523710) (lf 131956429357200) (lf 131956429357200)) (lf 3326217)) (node (node (lf 1812127763) (lf 1116987273641803820) (lf 1812127763) (lf 1812127763)) (node (lf 11216124835161333678124) (lf 1117019159479009382) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14832804045) (lf 8191020978444014092300) (lf 14832804045) (lf 14832804045)) (lf 3342687)) (node (node (lf 101715631349897) (lf 9150449853951027707962) (lf 101715631349897) (lf 101715631349897)) (node (lf 69823350956079) (lf 134700107022356) (lf 69823350956079) (lf 69823350956079)) (node (lf 66528037642343) (lf 828750302701420570) (lf 66528037642343) (lf 66528037642343)) (lf 1080989262411497483)) (node (node (lf 106113677910169) (lf 8486511185782886891584) (lf 106113677910169) (lf 106113677910169)) (node (lf 1892553) (lf 1103489671851704356) (lf 1892553) (lf 1892553)) (node (lf 2056403) (lf 130849266401342) (lf 2056403) (lf 2056403)) (lf 9150539907251877609496))) (node (node (node (lf 352267) (lf 1035951066443415580) (lf 352267) (lf 352267)) (node (lf 102816082649251) (lf 1026937270387376212) (lf 102816082649251) (lf 102816082649251)) (node (lf 46734747664404) (lf 138002266128458) (lf 46734747664404) (lf 46734747664404)) (lf 3227927)) (node (node (lf 46731190542357) (lf 1116998268757737524) (lf 46731190542357) (lf 46731190542357)) (node (lf 16174686353) (lf 1103472077786349576) (lf 16174686353) (lf 16174686353)) (node (lf 6510329944) (lf 1071957875780075532) (lf 6510329944) (lf 6510329944)) (lf 112155286536203)) (node (node (lf 120409073868947) (lf 954865382698156090) (lf 120409073868947) (lf 120409073868947)) (node (lf 140750441873584) (lf 1130496975025029142) (lf 140750441873584) (lf 140750441873584)) (node (lf 58830449360938) (lf 909815091565248544) (lf 58830449360938) (lf 58830449360938)) (lf 1008889885857382424)) (node (node (lf 3422904355) (lf 1080969472141819968) (lf 3422904355) (lf 3422904355)) (node (lf 58829979623499) (lf 137999850078246) (lf 58829979623499) (lf 58829979623499)) (lf 8121139304) (lf 1026904286380720152)))) (node (node (node (node (lf 77978150488493595035746308) (lf 119852807651356) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125905692565667) (lf 8486511190180933402696) (lf 125905692565667) (lf 125905692565667)) (node (lf 14832738507) (lf 1103489672657010736) (lf 14832738507) (lf 14832738507)) (lf 69826975227967)) (node (node (lf 647215) (lf 837764095804915756) (lf 647215) (lf 647215)) (node (lf 1062946280693907620) (lf 9150621008329054142554) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 53332287234073) (lf 6051207670890045292552) (lf 53332287234073) (lf 53332287234073)) (lf 3162411)) (node (node (lf 1252017190694215686) (lf 119853881704500) (lf 1252017190694215686) (lf 1252017190694215686)) (node (lf 12013854871) (lf 1130485979237498892) (lf 12013854871) (lf 12013854871)) (node (lf 15369789603) (lf 7453250299084138692628) (lf 15369789603) (lf 15369789603)) (lf 1116994970222804999)) (node (node (lf 4228112411) (lf 1035930175990972474) (lf 4228112411) (lf 4228112411)) (node (lf 46734412161093) (lf 1130525562596212762) (lf 46734412161093) (lf 46734412161093)) (node (lf 131957436235950) (lf 999900283486847014) (lf 131957436235950) (lf 131957436235950)) (lf 1116976278525083672))) (node (node (node (lf 4630683653) (lf 900825483422728220) (lf 4630683653) (lf 4630683653)) (node (lf 1892519) (lf 9150666034429723279432) (lf 1892519) (lf 1892519)) (node (lf 13758963857) (lf 138003608961118) (lf 13758963857) (lf 13758963857)) (lf 3195139)) (node (node (lf 1187981) (lf 8412697176895033917484) (lf 1187981) (lf 1187981)) (node (lf 11879702695) (lf 9150666047623862812768) (lf 11879702695) (lf 11879702695)) (node (lf 122610245001371) (lf 5534689831825006821388) (lf 122610245001371) (lf 122610245001371)) (lf 3195205)) (node (node (lf 48930482233365) (lf 126452293746740) (lf 48930482233365) (lf 48930482233365)) (node (lf 34638576050203) (lf 1130485979774369812) (lf 34638576050203) (lf 34638576050203)) (node (lf 1099008066820014244) (lf 828753600967917590) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 1117009263874179083)) (node (node (lf 53328528777241) (lf 900825487046672448) (lf 53328528777241) (lf 53328528777241)) (node (lf 125907571875973) (lf 137999447425056) (lf 125907571875973) (lf 125907571875973)) (node (lf 974947) (lf 1071957878195994672) (lf 974947) (lf 974947)) (lf 8486403077401597247512))) (node (node (node (lf 9739988966106397196292) (lf 981901273039798300) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 101166882275464) (lf 1117004866230616140) (lf 101166882275464) (lf 101166882275464)) (node (lf 14698586323) (lf 1103492972534120516) (lf 14698586323) (lf 14698586323)) (lf 3260685)) (node (node (lf 10403094675) (lf 954865381221548084) (lf 10403094675) (lf 10403094675)) (node (lf 11879702701) (lf 1117019159881777254) (lf 11879702701) (lf 11879702701)) (node (lf 69825498701903) (lf 6051225687487578062860) (lf 69825498701903) (lf 69825498701903)) (lf 3285391)) (node (node (lf 828750302635278472) (lf 8412616119798322495546) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 11732417495893935505438) (lf 134700107235348) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 62129454227529) (lf 792718202718519322) (lf 62129454227529) (lf 62129454227529)) (lf 131948912394251)) (node (node (lf 123708011454617) (lf 1026926275271098432) (lf 123708011454617) (lf 123708011454617)) (node (lf 57730333745221) (lf 134701181108260) (lf 57730333745221) (lf 57730333745221)) (node (lf 1728691) (lf 1071967769371279434) (lf 1728691) (lf 1728691)) (lf 8855419023669752184856))) (node (node (node (lf 80999653353768227677749252) (lf 1080989262411497500) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 102266125508770) (lf 1035944469642133588) (lf 102266125508770) (lf 102266125508770)) (node (lf 1098999269653364932) (lf 134706147213400) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3162395)) (node (node (lf 83417800140907063963435012) (lf 1026930672914726964) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3959857203) (lf 1103478674856214536) (lf 3959857203) (lf 3959857203)) (node (lf 15101321437) (lf 76972793987084) (lf 15101321437) (lf 15101321437)) (lf 131948911755275)) (node (node (lf 119859250946194) (lf 8265123232001670463546) (lf 119859250946194) (lf 119859250946194)) (node (lf 5033730115) (lf 1130514567211335702) (lf 5033730115) (lf 5033730115)) (node (lf 15906676941) (lf 828753601907441700) (lf 15906676941) (lf 15906676941)) (lf 1116976278524887064)) (node (node (lf 12013838499) (lf 8855355999663247949896) (lf 12013838499) (lf 12013838499)) (node (lf 99740291179273090748661770) (lf 1130534359494672422) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 140754200461496) (lf 1035911485635477528)))) (node (node (node (node (lf 1335443) (lf 7113965596) (lf 1335443) (lf 1335443)) (node (lf 125905692565637) (lf 8486529204579442917448) (lf 125905692565637) (lf 125905692565637)) (node (lf 130305886871693) (lf 138000521166896) (lf 130305886871693) (lf 130305886871693)) (lf 69826908110910)) (node (node (lf 1433759) (lf 864785693569187884) (lf 1433759) (lf 1433759)) (node (lf 1433647) (lf 119855224012890) (lf 1433647) (lf 1433647)) (node (lf 12691900407449987481624) (lf 6051225685288554807304) (lf 12691900407449987481624) (lf 12691900407449987481624)) (lf 3309867)) (node (node (lf 10671562903) (lf 1035951066443415604) (lf 10671562903) (lf 10671562903)) (node (lf 12349390998) (lf 1130494775330652172) (lf 12349390998) (lf 12349390998)) (node (lf 1876069) (lf 999900282278887444) (lf 1876069) (lf 1876069)) (lf 981890277923356683)) (node (node (lf 6375858207) (lf 1080966172667363386) (lf 6375858207) (lf 6375858207)) (node (lf 97926090784102505085681668) (lf 1130493677161185312) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16040902830) (lf 792726998811541546) (lf 16040902830) (lf 16040902830)) (lf 8412553050711841521688))) (node (node (node (lf 11074084997) (lf 1116998268757737500) (lf 11074084997) (lf 11074084997)) (node (lf 11208532105) (lf 8855392030659290234956) (lf 11208532105) (lf 11208532105)) (node (lf 16175079625) (lf 138004682702958) (lf 16175079625) (lf 16175079625)) (lf 3260675)) (node (node (lf 11879587985) (lf 1008900882987483180) (lf 11879587985) (lf 11879587985)) (node (lf 16040452263) (lf 1035953267077333092) (lf 16040452263) (lf 16040452263)) (node (lf 9224371956933029609626) (lf 6124985642184786214924) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3293515)) (node (node (lf 84122774184073) (lf 1117024657037197364) (lf 84122774184073) (lf 84122774184073)) (node (lf 34088820228122) (lf 1103472078591655956) (lf 34088820228122) (lf 34088820228122)) (node (lf 531485236149411878) (lf 8781442895090918227990) (lf 531485236149411878) (lf 531485236149411878)) (lf 1117012562409111563)) (node (node (lf 53330676293657) (lf 9150539929242110165056) (lf 53330676293657) (lf 53330676293657)) (node (lf 125908377182341) (lf 137999447556128) (lf 125908377182341) (lf 125908377182341)) (node (lf 811059) (lf 1071953475720118320) (lf 811059) (lf 811059)) (lf 900803496814116888))) (node (node (node (lf 9740205143287027277830) (lf 1117009263874179100) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 58827831877675) (lf 981901275455766612) (lf 58827831877675) (lf 58827831877675)) (node (lf 1728707) (lf 1130525565414785092) (lf 1728707) (lf 1728707)) (lf 3244303)) (node (node (lf 12013723795) (lf 102261695397940) (lf 12013723795) (lf 12013723795)) (node (lf 132504104607919) (lf 1117024657439916144) (lf 132504104607919) (lf 132504104607919)) (node (lf 105785658228184424664121374) (lf 828752500785184780) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3187075)) (node (node (lf 50031738724379) (lf 900822188511789114) (lf 50031738724379) (lf 50031738724379)) (node (lf 1581121) (lf 137998642249748) (lf 1581121) (lf 1581121)) (node (lf 13282196226605860044872) (lf 999900282681540634) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 1117024657037197323)) (node (node (lf 1008911880453079184) (lf 1035933474525855808) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1646789) (lf 1103478676869480486) (lf 1646789) (lf 1646789)) (lf 2007253) (lf 8486511163792654336024))) (node (node (node (lf 112711552835717) (lf 1117019159478976540) (lf 112711552835717) (lf 112711552835717)) (node (lf 26941055131661) (lf 1080980466318524500) (lf 26941055131661) (lf 26941055131661)) (node (lf 1098999269653250196) (lf 1130534363252768862) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3178785)) (node (node (lf 117108257235077) (lf 1117002666804314164) (lf 117108257235077) (lf 117108257235077)) (node (lf 1532083) (lf 137997836599304) (lf 1532083) (lf 1532083)) (node (lf 17248821409) (lf 675621314945531924) (lf 17248821409) (lf 17248821409)) (lf 1008900880973791243)) (node (node (lf 15944730714125) (lf 981886981804605498) (lf 15944730714125) (lf 15944730714125)) (node (lf 13624713411) (lf 137998776467478) (lf 13624713411) (lf 13624713411)) (node (lf 1957999) (lf 101166076461092) (lf 1957999) (lf 1957999)) (lf 7822194189957278826520)) (node (node (lf 15235080355) (lf 8412670170690432434248) (lf 15235080355) (lf 15235080355)) (node (lf 119860459299010) (lf 138000118300714) (lf 119860459299010) (lf 119860459299010)) (lf 2056379) (lf 9150666008041444212760))))) (node (node (node (node (node (lf 548869) (lf 900814488306286620) (lf 548869) (lf 548869)) (node (lf 29140078338083) (lf 954873080621727816) (lf 29140078338083) (lf 29140078338083)) (node (lf 1679437) (lf 1130525563669954602) (lf 1679437) (lf 1679437)) (lf 2105581)) (node (node (lf 112161729912964) (lf 954857684640104492) (lf 112161729912964) (lf 112161729912964)) (node (lf 24741830492172) (lf 1117009264277127252) (lf 24741830492172) (lf 24741830492172)) (node (lf 53332287332425) (lf 5682263782215928414216) (lf 53332287332425) (lf 53332287332425)) (lf 3195173)) (node (node (lf 116558232961156) (lf 1008922871206674484) (lf 116558232961156) (lf 116558232961156)) (node (lf 29140480991253) (lf 1130525561388253192) (lf 29140480991253) (lf 29140480991253)) (node (lf 6778806339) (lf 828750302298767380) (lf 6778806339) (lf 6778806339)) (lf 125351036878859)) (node (node (lf 17594132365324) (lf 9150593969139103825978) (lf 17594132365324) (lf 17594132365324)) (node (lf 1859779) (lf 1130496975293464602) (lf 1859779) (lf 1859779)) (node (lf 69826572574799) (lf 828759099599880230) (lf 69826572574799) (lf 69826572574799)) (lf 900803493190074392))) (node (node (node (lf 872488965) (lf 981886979388424220) (lf 872488965) (lf 872488965)) (node (lf 1324114368157466630) (lf 1035937872572366920) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 15906480269) (lf 1103512762401538096) (lf 15906480269) (lf 15906480269)) (lf 17249018049)) (node (node (lf 3288473613) (lf 9150503889449974857772) (lf 3288473613) (lf 3288473613)) (node (lf 3154468903) (lf 8855464099248444571744) (lf 3154468903) (lf 3154468903)) (node (lf 51683154083914) (lf 720650714149552136) (lf 51683154083914) (lf 51683154083914)) (lf 3309873)) (node (node (lf 18143619768341) (lf 125351439925300) (lf 18143619768341) (lf 18143619768341)) (node (lf 2039993) (lf 1103489670241091596) (lf 2039993) (lf 2039993)) (node (lf 130307497681061) (lf 81370840498196) (lf 130307497681061) (lf 130307497681061)) (lf 105561572507659)) (node (node (lf 14966579355) (lf 1116994970625966138) (lf 14966579355) (lf 14966579355)) (node (lf 117111747289283) (lf 134702523744288) (lf 117111747289283) (lf 117111747289283)) (node (lf 7584202800) (lf 93464394448938) (lf 7584202800) (lf 7584202800)) (lf 8412580072309605793816))) (node (node (node (lf 11074183301) (lf 1035937872303685660) (lf 11074183301) (lf 11074183301)) (node (lf 11879620745) (lf 8486529206778466173004) (lf 11879620745) (lf 11879620745)) (node (lf 123158994157712) (lf 16845045822) (lf 123158994157712) (lf 123158994157712)) (lf 3227913)) (node (node (lf 1812111379) (lf 9150620983040286703660) (lf 1812111379) (lf 1812111379)) (node (lf 62125695672337) (lf 1080989263351119972) (lf 62125695672337) (lf 62125695672337)) (node (lf 14832853197) (lf 7231790286609372577804) (lf 14832853197) (lf 14832853197)) (lf 3277151)) (node (node (lf 88520954912905) (lf 8265006138411358617658) (lf 88520954912905) (lf 88520954912905)) (node (lf 137451504222362) (lf 1130500273425743892) (lf 137451504222362) (lf 137451504222362)) (node (lf 62129454243941) (lf 82470352125974) (lf 62129454243941) (lf 62129454243941)) (lf 1117015860944044043)) (node (node (lf 87046201075363972919820304) (lf 9150566950839874437184) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 8412670172895966150788) (lf 1130500274499485732) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 2007251) (lf 130854232637528) (lf 2007251) (lf 2007251)) (lf 8486457120597125791768))) (node (node (node (lf 900803498022609028) (lf 1117012562409111580) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 90068884532267569981440010) (lf 9150593983432754987092) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 48933972254741) (lf 138002265997386) (lf 48933972254741) (lf 48933972254741)) (lf 3227925)) (node (node (lf 29139004465171) (lf 1026926274868150324) (lf 29139004465171) (lf 29139004465171)) (node (lf 132503030833297) (lf 1130485978969063432) (lf 132503030833297) (lf 132503030833297)) (node (lf 123160269373598) (lf 101164465504268) (lf 123160269373598) (lf 123160269373598)) (lf 1116976278524854279)) (node (node (lf 85232590957989897477251082) (lf 8043735281518988918842) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 141300197695665) (lf 1130491477466808342) (lf 141300197695665) (lf 141300197695665)) (node (lf 60480320979018) (lf 101165807681568) (lf 60480320979018) (lf 60480320979018)) (lf 900803493189877784)) (node (node (lf 2885984291) (lf 1116998268758081600) (lf 2885984291) (lf 2885984291)) (node (lf 50033081294923) (lf 1103489671985922086) (lf 50033081294923) (lf 50033081294923)) (lf 2039929) (lf 8486529178191163850776)))) (node (node (node (node (lf 286739) (lf 1116987273641295900) (lf 286739) (lf 286739)) (node (lf 10773348927598900822020) (lf 9150566955237920948296) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 42336164282380) (lf 134702523875376) (lf 42336164282380) (lf 42336164282380)) (lf 1941725)) (node (node (lf 385031) (lf 7084387488397454164012) (lf 385031) (lf 385031)) (node (lf 95119232770189) (lf 1026940570264436826) (lf 95119232770189) (lf 95119232770189)) (node (lf 48933972287513) (lf 8191020976244990836744) (lf 48933972287513) (lf 48933972287513)) (lf 3260711)) (node (node (lf 10256524826167014998022) (lf 1080980466318344244) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 3557064724) (lf 1130534357481406472) (lf 3557064724) (lf 3557064724)) (node (lf 106993846205060452603936802) (lf 720657311219318804) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 8456142859)) (node (node (lf 4228128799) (lf 8855464078357723643962) (lf 4228128799) (lf 4228128799)) (node (lf 46734143692867) (lf 1130511268944838682) (lf 46734143692867) (lf 46734143692867)) (node (lf 110621361578709332299202606) (lf 882806693175001126) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 1035911484024455192))) (node (node (node (lf 1409392645) (lf 1080966172666970140) (lf 1409392645) (lf 1409392645)) (node (lf 15503515811) (lf 1080973869248757832) (lf 15503515811) (lf 15503515811)) (node (lf 7449862223) (lf 134703329247300) (lf 7449862223) (lf 7449862223)) (lf 1157561459784024256)) (node (node (lf 9731940489) (lf 954857686116761644) (lf 9731940489) (lf 9731940489)) (node (lf 7449468967) (lf 9150621011627589025888) (lf 7449468967) (lf 7449468967)) (node (lf 423388398255423514) (lf 1071957875511640072) (lf 423388398255423514) (lf 423388398255423514)) (lf 3309887)) (node (node (lf 48930482233367) (lf 126450951569460) (lf 48930482233367) (lf 48930482233367)) (node (lf 16711622809) (lf 134699570495500) (lf 16711622809) (lf 16711622809)) (node (lf 1099008066820260004) (lf 720658409657204758) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 1117004865827602439)) (node (node (lf 35736342749213) (lf 8486403099391829803072) (lf 35736342749213) (lf 35736342749213)) (node (lf 125907840344261) (lf 1130511269347491872) (lf 125907840344261) (lf 125907840344261)) (node (lf 16175177905) (lf 1071950177185234986) (lf 16175177905) (lf 16175177905)) (lf 7822320290746845429784))) (node (node (node (lf 188423) (lf 954875276826345500) (lf 188423) (lf 188423)) (node (lf 101166882275492) (lf 9150621000632472748108) (lf 101166882275492) (lf 101166882275492)) (node (lf 1728595) (lf 16845176894) (lf 1728595) (lf 1728595)) (lf 3178765)) (node (node (lf 3422773267) (lf 94566456573996) (lf 3422773267) (lf 3422773267)) (node (lf 11216124826914795126800) (lf 126452293779558) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1826911) (lf 666609717644263436) (lf 1826911) (lf 1826911)) (lf 3162467)) (node (node (lf 720660063086346376) (lf 864793391492759610) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 69823350956063) (lf 137998641905684) (lf 69823350956063) (lf 69823350956063)) (node (lf 62129454243913) (lf 720660608680460314) (lf 62129454243913) (lf 62129454243913)) (lf 1117018059967332363)) (node (node (lf 123705863954585) (lf 9150593972437638709312) (lf 123705863954585) (lf 123705863954585)) (node (lf 1892547) (lf 1130514568150859812) (lf 1892547) (lf 1892547)) (node (lf 2056371) (lf 1071964470836396100) (lf 2056371) (lf 2056371)) (lf 954846692342661144))) (node (node (node (lf 614411) (lf 1117015860944044060) (lf 614411) (lf 614411)) (node (lf 837765199746654370) (lf 8855464092651374805076) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 48384216432660) (lf 1130534361910591562) (lf 48384216432660) (lf 48384216432660)) (lf 3277079)) (node (node (lf 46732801155093) (lf 105561572507700) (lf 46732801155093) (lf 46732801155093)) (node (lf 132504104607889) (lf 1130493675550572552) (lf 132504104607889) (lf 132504104607889)) (node (lf 53332622901280) (lf 882782498684698636) (lf 53332622901280) (lf 53332622901280)) (lf 119852807454731)) (node (node (lf 102265185853586) (lf 8855392020763685584954) (lf 102265185853586) (lf 102265185853586)) (node (lf 140750441873568) (lf 1130500273559961622) (lf 140750441873568) (lf 140750441873568)) (node (lf 16175177957) (lf 909815092638990368) (lf 16175177957) (lf 16175177957)) (lf 1026904284635299864)) (node (node (lf 6644129827) (lf 1116998269160849472) (lf 6644129827) (lf 6644129827)) (node (lf 58829979639883) (lf 1130525563401519142) (lf 58829979639883) (lf 58829979639883)) (lf 8121139288) (lf 1035911484293300248)))) (node (node (node (node (lf 1204357) (lf 123151745187868) (lf 1204357) (lf 1204357)) (node (lf 11611185285) (lf 8855446071655795523656) (lf 11611185285) (lf 11611185285)) (node (lf 15906480331) (lf 1130511270421233712) (lf 15906480331) (lf 15906480331)) (lf 69826975096895)) (node (node (lf 81605370723245044590002182) (lf 9150422824656682041388) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1062946280693907596) (lf 1035947769519194202) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 66526963769369) (lf 675614715057192968) (lf 66526963769369) (lf 66526963769369)) (lf 3195179)) (node (node (lf 1252017190627065862) (lf 1117012562409111604) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 12349489318) (lf 1130488178260787212) (lf 12349489318) (lf 12349489318)) (node (lf 15504007363) (lf 7453277320681902964756) (lf 15504007363) (lf 15504007363)) (lf 918839882200645643)) (node (node (lf 6375596059) (lf 8855473085556978401338) (lf 6375596059) (lf 6375596059)) (node (lf 55530505183301) (lf 134700510019610) (lf 55530505183301) (lf 55530505183301)) (node (lf 131957436235950) (lf 101166210678822) (lf 131957436235950) (lf 131957436235950)) (lf 83571339853848))) (node (node (node (lf 4630814725) (lf 981890277923356700) (lf 4630814725) (lf 4630814725)) (node (lf 15503515811) (lf 1080973870188331080) (lf 15503515811) (lf 15503515811)) (node (lf 16175079629) (lf 16443179112) (lf 16175079629) (lf 16175079629)) (lf 3219847)) (node (node (lf 10805715081) (lf 9150566939844758159404) (lf 10805715081) (lf 10805715081)) (node (lf 16040468655) (lf 1117015861346893920) (lf 16040468655) (lf 16040468655)) (node (lf 120410684874907) (lf 5682263784414951669772) (lf 120410684874907) (lf 120410684874907)) (lf 3342661)) (node (node (lf 48929945329673) (lf 131948912394292) (lf 48929945329673) (lf 48929945329673)) (node (lf 32439015923739) (lf 1130488178797658132) (lf 32439015923739) (lf 32439015923739)) (node (lf 1892455) (lf 747680007421476886) (lf 1892455) (lf 1892455)) (lf 116556688949259)) (node (node (lf 35736342732817) (lf 9150503900445091135552) (lf 35736342732817) (lf 35736342732817)) (node (lf 125908377247941) (lf 1103503965234642976) (lf 125908377247941) (lf 125908377247941)) (node (lf 974931) (lf 882802289893998640) (lf 974931) (lf 974931)) (lf 900803495471939608))) (node (node (node (lf 79791760533807327459983364) (lf 1008922871206674460) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 101166882259080) (lf 8486484175180238897236) (lf 101166882259080) (lf 101166882259080)) (node (lf 14295916739) (lf 1130514570298343492) (lf 14295916739) (lf 14295916739)) (lf 3293453)) (node (node (lf 12013707411) (lf 981886979388424244) (lf 12013707411) (lf 12013707411)) (node (lf 132503030849709) (lf 1117024657037197418) (lf 132503030849709) (lf 132503030849709)) (node (lf 69825364451407) (lf 828747003226963980) (lf 69825364451407) (lf 69825364451407)) (lf 3309935)) (node (node (lf 828750302635262088) (lf 8486403096093294919738) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 96114251527134608856825886) (lf 1103503964429336596) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 66527500738633) (lf 101165405028378) (lf 66527500738633) (lf 66527500738633)) (lf 136347495776263)) (node (node (lf 864779649745617040) (lf 8855464081656258527296) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 48933166948361) (lf 1103512761596231716) (lf 48933166948361) (lf 48933166948361)) (node (lf 1126034062429536434) (lf 130849266532440) (lf 1126034062429536434) (lf 1126034062429536434)) (lf 9150566928849641881624))) (node (node (node (lf 81000833945388945089052676) (lf 1117018059967332380) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 102266259726498) (lf 8855473099850629562452) (lf 102266259726498) (lf 102266259726498)) (node (lf 1098999269653364884) (lf 138004682096728) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3195163)) (node (node (lf 83418980732527781374738436) (lf 1035937872303685684) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3557187619) (lf 1130500272620437512) (lf 3557187619) (lf 3557187619)) (node (lf 17248821471) (lf 1071933684510818316) (lf 17248821471) (lf 17248821471)) (lf 136347495137291)) (node (node (lf 981886983952621714) (lf 981886980462428218) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 5570650179) (lf 137998776336406) (lf 5570650179) (lf 5570650179)) (node (lf 15906676909) (lf 765702102512386084) (lf 15906676909) (lf 15906676909)) (lf 83571339657240)) (node (node (lf 15235063971) (lf 9150503904843137646664) (lf 15235063971) (lf 15235063971)) (node (lf 99740291233317385855918090) (lf 1103478677137915946) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 16712106168) (lf 1080947480969691160)))) (node (node (node (node (lf 1597587) (lf 136347495333916) (lf 1597587) (lf 1597587)) (node (lf 1026915284114751620) (lf 1026930673317609544) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14832738501) (lf 1103503966308384816) (lf 14832738501) (lf 14832738501)) (lf 69826907979838)) (node (node (lf 11678236816) (lf 9150449846254446313516) (lf 11678236816) (lf 11678236816)) (node (lf 3288719403) (lf 9150666044325327929434) (lf 3288719403) (lf 3288719403)) (node (lf 12691900407449987383320) (lf 6272586614173472079880) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3178801)) (node (node (lf 1253527) (lf 123152416636980) (lf 1253527) (lf 1253527)) (node (lf 11946737814) (lf 1130496974353940492) (lf 11946737814) (lf 11946737814)) (node (lf 57731139018789) (lf 101165002719252) (lf 57731139018789) (lf 57731139018789)) (lf 105560230330379)) (node (node (lf 10805829787) (lf 1116994970223198266) (lf 10805829787) (lf 10805829787)) (node (lf 97926681079912863791333380) (lf 1130494776672829472) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1974385) (lf 909828291207708714) (lf 1974385) (lf 1974385)) (lf 8486340027006813945880))) (node (node (node (lf 13221568645) (lf 105561572507676) (lf 13221568645) (lf 13221568645)) (node (lf 12416589991) (lf 9150539935839179931724) (lf 12416589991) (lf 12416589991)) (node (lf 15101141137) (lf 134703328297022) (lf 15101141137) (lf 15101141137)) (lf 3293443)) (node (node (lf 1319057) (lf 1026915280154820652) (lf 1319057) (lf 1319057)) (node (lf 1071953480082866342) (lf 1080989262411546724) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 9224362949183415074970) (lf 6272559594774731063308) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3227993)) (node (node (lf 101715094462613) (lf 131949851967540) (lf 101715094462613) (lf 101715094462613)) (node (lf 32438948806682) (lf 1103473178103300116) (lf 32438948806682) (lf 32438948806682)) (node (lf 16040911075) (lf 999900282413105174) (lf 16040911075) (lf 16040911075)) (lf 119855223881739)) (node (node (lf 53330676293649) (lf 954868682575216704) (lf 53330676293649) (lf 53330676293649)) (node (lf 8412670172896167502018) (lf 1130534359092019232) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 679987) (lf 111063023042622) (lf 679987) (lf 679987)) (lf 8855355973274968883224))) (node (node (node (lf 9731907717) (lf 116556688949276) (lf 9731907717) (lf 9731907717)) (node (lf 58827831894059) (lf 8412724220483030745172) (lf 58827831894059) (lf 58827831894059)) (node (lf 1728659) (lf 134703328591940) (lf 1728659) (lf 1728659)) (lf 3260687)) (node (node (lf 14161207443) (lf 1080966172666970164) (lf 14161207443) (lf 14161207443)) (node (lf 12953460909) (lf 1103458883646619656) (lf 12953460909) (lf 12953460909)) (node (lf 12913288357382577569822) (lf 738667310608580620) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3219847)) (node (node (lf 50031738740763) (lf 8043699252721969889338) (lf 50031738740763) (lf 50031738740763)) (node (lf 35738356162593) (lf 1103512760522489876) (lf 35738356162593) (lf 35738356162593)) (node (lf 13282196226605860028488) (lf 909811793030365210) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 136347898544139)) (node (node (lf 8265006124671624741008) (lf 8855473088855513284672) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 13490495625) (lf 1130500274633703462) (lf 13490495625) (lf 13490495625)) (lf 8523817079) (lf 1008889886529028120))) (node (node (node (lf 94567664820356) (lf 126452293746716) (lf 94567664820356) (lf 94567664820356)) (node (lf 24741897609229) (lf 1117009263874359380) (lf 24741897609229) (lf 24741897609229)) (node (lf 1827027) (lf 134706147213416) (lf 1827027) (lf 1827027)) (lf 3211553)) (node (node (lf 83572884127876) (lf 109959619084340) (lf 83572884127876) (lf 83572884127876)) (node (lf 1466531) (lf 1103489669972656136) (lf 1466531) (lf 1466531)) (node (lf 1153045214564941984) (lf 5903651739295679725588) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 94565113888779)) (node (node (lf 18143888187405) (lf 8412724206189379584058) (lf 18143888187405) (lf 18143888187405)) (node (lf 14161584323) (lf 1130534358420930582) (lf 14161584323) (lf 14161584323)) (node (lf 62129856929895) (lf 90165859565604) (lf 62129856929895) (lf 62129856929895)) (lf 8264916047727113371672)) (node (node (lf 12013887651) (lf 8486457146985404858440) (lf 12013887651) (lf 12013887651)) (node (lf 13691871426) (lf 1103489672254357546) (lf 13691871426) (lf 13691871426)) (lf 2105595) (lf 1080947481909264408))))))
set_option maxRecDepth 524288 in
private def p29718 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x96c2fe827904760bec5c28b8d17120a8c2fe87130e223c445c34f17854617f412d87130e2209e41398b8704f62e0c11d8b851e2307ac76aced504cd3c3e616823b047e2f2c13d8c129e133b7462146bd988610b462942fb83e609d212dcf0904b60cfc17d82f50d7a3984788834b0b9e23a4786c32106311af613c85fb0bfa2e1c13a8273003200840f981f901360a7415982bb080a2e0c5c28b8917362e441408051044601bc2168b170d22020c36584070d7a0fd41ba8423171d096e13c825b1e1a3c5c1a58f1917163c3c11d824515d22e145cc8b89009a02ac731827d0d222c5c36580430c9602d40418423171e3c6e1ec802d00b13c665c18b8b0b86172c300852f064223a410589d49e2f3c4478c8b830b86172c3008f169e332e2c13c824506420c945c489e904fa0b141af8b1715b22e0405880430342020c21b81de9e2f24ec105852f15853c3673085cf1e220d2c7868f131e2b08ec18f4f139cc2173c18c4f0d9cc2173c18c8e611e22170c2e785cb0c020c7c1908327046a279c29789dd0bbe3c344ea4f118b86173c2e5860106320c7c193823b046a2b6c2978acf0bc22b0c786c5490bd93c2619e825b1e123c32787c24b04922e2413d8b829e1b09e457e8f0d1dee2c92786c27f04fa2f2c1238c129e132e347848bab1e17067c7404f099cc22dcc054812d1e1139860d28e609e133c1c026827900aa190c36e86891cc62f947848b2504fe09f45e5823918253c262fd85fd02e605d404c801700fd3c162fd85fd1e093c1e2fd85fd00522d3c782c0d502e9395e0588e568ccb199436f86449e072e1c2b18b909bf737ec5744f018bf637d277fc0cd0c753bf6050809e9df70a7c1508bda9df30b0412a4ee188563b8277bc0af1d7d3bd604c8e56966f3bd459b8b1302f22c5a59bc17f02f62cda77acb3b170205f458c4ef384c63bc604b8e870d2d3b9e36e869496373b9c58d8b1e9ddf17ec776ce1b18013bae01380769dd31b6c3464ee7850209f45e14ee58d02191e36d86469dc717ec2168ee19c362faa31dc04f0c753b7e17a83089dbb17ec70d4edb815a02ac5754ed993ba1a9c2c289e89daf098c76ac6970c6f18dc3458e628c77025c32e863b0cda045a769c6970d420b3a58dc27b1635384601d8e108ca31b7c3284e5d9cba0b3a768c0b51d9f010c03f4ecd812e197431d868d04513b2e036805103d63aec131868b1d931b7c34b4a918a8a2a42763c0511d753b160c5817b012e01dc761c6590dba193a760c0a705020b3a75fc03900fd26562fe899b0b02265275ec65d012d3aee0f582249cdb17ec7364c258a72309275cc5fb085a3ade70d8c189d6b37d45d24eb3817e027a758c5fb085e37d46034eaf9c362e42756c05500060432168c2d1012d3aae32886a18dbe1a82320c641012d277e36d866c8d4f27b44f2858913bd190633686db0cb90b4633082d10c6719043534009854a17ec1658e5f0d3e0024027863316da1a5470d82631d53158c5ba4ea780d601b45c34ea58dba19a2751c04f005602a40968ea180aa396e04b8e5b0c853a7e2d08c0a8cf71b5433d4e9d8bfa07e413b4e9b87ba0f0a74cc1e700da108c20c8c6318de00dc1ba80149d2f38541654e95812e197431d868d1cc539ae73580969d2718ec34682229ce739cc3444e9183260432747c6dd0d113a3636f86769d1707cc13b4e89812e19dc743c6df0cb53a1633e81c29cd739ac3304e83812e396c33e4e818bfa17ec0b94e7f8c66190c02a4e7d812e197431d8e7b8cda043a73cc66f0daa1a3a73bc10d00aa39d63348e738dba190a738c6df0cc939be1f080669cdb10642004e6b844639a632086909ccf14142b34e658d22025c32086609cc317f42fd8e609cc707ac1114e6181b605da72fc2cb1cbb025c34f8e5b8dba196272cc17902f62d845988e57808201fa72ac5fb0856394e70d8c6e9ca3172c11a85449c9f178c30e4e4d8c0617342e183b108e9392e2ef85ec9c93172c2a24e478b3a16ca722c4930ab217aa2fac5dd075a133423a41fd8bba17d20fdc1fb03fa175a721c1d305d20dca720c06302a938fe0da84ee9c7b047c18d4e3b82ba060271cc5df0c3d17ce2ec86230be538de2ec83290bed38d60fa80229c6711442544e3183720d8a717c6270bb20cb42fa4e2d817e0dca715c5d90be50bbe2fe8345068e0c0c13842dd85de0b7404f4e29803a007c28d4e27857209c2712c5db0a5a183c23a4e23802e007c1e04e21890611fc0714e1f81ae03fa70ec38307f9386e1c184049c3304ec70bc0d301fd291e5238a499492151c2a98a4e9493294c2a48a4c948f292c524854d148d17e631285f89c2b1a24709c6dd0d3d0d262fe83488d531b743544e11816e051c03341f78daa19ba0fac1f503ee175a707c5d10909383626984f09c1702dc0d0814103b138262508df51bf5078609d80d30201076e0f0809903b5381e2ec85f49c0b13e42264e03813a0772700c5fd134137fe05e82f09bfb13f427d861089ef13dc27a86109bf72c042518b069bf30f746fbc37b07a137d60d184f909cd37ce1f083d09be302ec6f7c3e300cd37b61f0844c9bd70fb4253426f83f209ba6f4c3ed0ad5379e2658610895f135c257842d0c3537961f684ac9bc710fc04f40e181c205c26f0c45708b2008a6efc5ef1bbb16e41844ddb858a16a26ecc2c50505) (ReplayFast.packedGroup 6 0x198404b8f61815616b45b7437986b23d7c5bc822116c617ec76e8b750946158c54e861916e50dde1bb83790b813d7e0d488be96fb14e45be4f5d813a17f40f181eb04ee2db27adc5fb085a3cea7acc2af009a02ac04b86590cba1b7436d869f0d1a0b4c112859f0afe14dc76c4f57854202742ce85990a6e167c1128e1505a53d5613b8ba09e93068c5d54f3787a20f4c02c4f3184463c9e34886cb0ce2045a741c0751d061a42783c27904c139de0268e769dd70ab479f4e9d8c8e1a8a73fc0cd00d63cc2462c09d0bfa078c0f588c49cf70f4c73d8c4107ae311a73dc221171a0334035812d0152062404c804d021e19a436e864f0cfa39ec0e184e9088e101c2118eeb164939ee04c817902f62d3c59280410846020202ec04d00b939de01580548c83009c3204b3b825a02a41508f3e8c8305ec03a428b981a0a2c5ec4359821622fa110c09d0bf617f40d3822106b22fbc7938bdb04ee00740ba4359813a3b3c79b864106b210bc7a08e548c8317ec036806f1dd90d667678359033e0624026864117fa2e84054812d1cee025c32e8b3b0db6000c73d4e779d9e02741588f4118192cee1ac819f1d9e2e8409680a91cfd19061ac819f1cc2190474e812d167519067a483590312013473b80031e0e043415486409cef3d241ac8189009a17ec2fe8175018639da7a4c19f00a602a476d80a31e922e927a9c04d1d413d46154829f182539fe0268e7e96773c1459d4f4982b2096c0cf809d01522c647368f4917613cde7678359033e069c0c4804d18962ee460380a900da0aa47a880970cba1b6c3368f369ea3069c2fd85fd1e9e31a4202801f02e93d3e04e842d1e8231f27a6c56318d13c9e1108f4d1dc20d640cf8b9f025a2f947938189009a01b41548ea09e9b00a47828b409dc317ec7704f4b856230327a4c56313aa2efa7a3c5ff0c02150c2d94f4586be0b4a5e1cecf17f608ec5e14ea39d462f0a5b8cbd9047630f21acce61034e2de47998b7304422dac7678b6d0552067c5b380a90312013403680970cbe1b543568f4316fe18641ac835f16e208fc5b74f43813a3d062a1859c9e7f013475686cb0d22088c00780051ced3ab6026864b0ce23ab279ec42f1ca9088673085cf04420c7a79dce1b17613ce636a86ac9e6f062402685fb0bfa04b408680c302e939fe73f86589e6b3ca458a4f338bf610ac70d8b749e63058c78e89df0cf13a1e00a80971d0e18d2797c66104c21a76365869c9d1717f45e38e8b17f13cb67968b9a851707cc1454f2d866a3032795c2b317b53ca62fe828d04e53b0e76180969e4f02a47858b9e9e4b2fe419a8c12851717f414582749d3b04a474e4f239dca0702561cacf15853c8602680a300ea015c78fc6470ca53c76066810c9e3301b41304f1795b2025a788c34b06c13b5e15982769d9f17f45da4ecb809a02a40c681c1021a277c3404e9d82662d9a741c6cb0cad384e05982911d9d2ed60fc82b904ed2dde34e80150d9618fa582ce83038d2b6636a865e959f2b3c5b3813915cd2b3e098812f15d52b0e5bb8bb5025a2c124eec5ff027e04ec1b749d58b5a166244ec661012d1c465c68e6116e5165617a830a84b717ec2fe825b0b2a1c44730889d18262dcc0278f0b175602b40c68e81013a069c62589d517fa09dc74e802117ca10141508c4300de10ac72e859f0b32270e4e18c5293ab0a7c4ea8c530b3a14dc765854317c92756217829f00da02b472e89c38b42313a462c27717f9227673085cf0c020c7c18c82311d3a08ec190829511391a5634a8e1305951c46388859517122e34151825b0b9e08c45c28317063e0c844e1825905762e6c4ea8b8106be27a430c88c493ab2e6c2fd8ac313aa27744f44ac3973617ec70089dd8c3237d45ca49d5869624ec467c2f5067d22762fe8895119e0d2c44e49c380a22e1c75381eb1dad1c462ca825b13861c445c249c3971a17fc2fe8e9d13862254467834b119622724e1c601052a08ec5c547118b2a17fc110871111970c841b6471191962e043888eb2919722fc5c280510b2a2e245c682a304b617ec0c7835f015a1c7c4e189e91cbe135c462c48317291c4645f871103422e0245fc5cf063d1c460c48b8500a216545c48b8d0546096c2fd85cf06be02b438f89c313d2397c18f84d703522e522cac25b0e22170c2e785cb0c023c5c5c688bf05c616541a58ad9118a0c5c11c8235173214bc5678547158523162e185cb0c0209141938b990a5e2b6c2a98ac28b2b3c5c45f82df05aa0b8c2e78595046a0c5c4ea8b988b2b165476c8b9a917f3c5c5c687110b86173c2e58601119e0d2c44e82eb0642232c18b8239046a2e6429788c50a8e22fa4eac5cb0b860914300852f1e2208fc44e89d505c60b544f285471e322772788c2df065a0bac46588bf0aa62332388c5cf0bfa2254171899d1e221c4278cc5990a891c462e185cb0c0217f45c58245064e2e64297899f0aa6263212dc71104b6170c2e586010bfa3c5c5c58245170614bc4c6820b11b93c5e2e78f119cc20c6473085cf047e0c7a388c25b0b86173c2e586010bfa1c447308f131e220c7c11d88dd178e14bc105898c9e233c4c2fe8f1106422522788ce610b9e17fc30085fd058a267418f8713846a08c4723471197162e245c685fd04f23c5c04d8711170609ec1408b87162e09d400c807e8e23)) (q (ReplayFast.packedGroup 6 0x1342fd89e513d22e6c5df8f2d0342068c5bf8c7d019a395404b865b0dbe19dc0b484a31ca527a6026822106b20b44767864113ca17ec4f48e010ac63a7c7768ecb1d5d3bb62fd86191db2068c79d4ed98bf63cda74fc5fb1eb610bc74f4ecb866a08841ac8ecf1d4e06240268eb1812e197c36a86ad06b5380675381890bf62e845c38eb10346025c603865f0daa1b1c7b18eec93d33a9c0c4825b13d22e8475881a113db3bfc5b649e9831217ec19a8e010c2a18644f489ed0d2e1b7c32d80971eb63a7e0d18f3693db17fc30085fd04ca0b142d9899c93d317ec2fe8977085a129404b865b0dbe1a5c13381ef83de07b42e049e59d9e3a9c4a5cf4917562e3462581a116e603344a549c3866e17024a5c1891d1618ea168c09d1ebe1664168894b06be270a4a5cf5f06b202742cc85ff035a0dc4168894b1d9e19041108ea7031201342fd86010bfa27a44f28b9b181a3cb4388894512920a5c72f83ef1cda31ba4f2c22106b23b3c7538189009a27924f4c22106b23b3c7538189009a314c4f2ce5f0b07160c2c389e8929702742cc89c3058a02742cc83591d9e08842fe894b12923cb411a8ed892970b1404e859906b23b3c2fe894b129e1604606827b16e1252e04e859904420d647678f2d04ba3a7a168c5ff035a0d6404e8f5f0b320dc476782210bf617f41688f0913da27144a589e504ba30345c38bfd0c3205840ae8c0703522db40968eca9e133b3c1af8f0f17f90b461ac8ecf013a3d7c2cc86410bfe06b41b88221031201347848ea70bfa0b444f6894b13ca162c7968c529e130d7c6298f67085a3c227b3c22106b23b3c7538189009a39727afc5ff0c02223c2d94f55825a3c727a1cc4b03522dca770c659012d32067368c42911f3d0c1ac471186be0cd444746419ea20a8c5fe4379812e397432c86dd0d3e3d145fe827b17950d661108189013a01347af8379034219042cc859f19020d645c28b9f17ca2fbc770806b0152025c32c86dd0d3e1c447a28bde8e2302744ea864086b30274320837903423d7c02685fd06b21c445dc80a91eba30841af8f5703c607ac7aa4f5d813a27527aac277180d1c46640809d0c82167429b8379034208840c4804d0bf617f43888b810152231479982770042078c2028e6500de2e42799cea7170e07ac73248c58bf610ac757471199020274320859d0a6e16641bc81a1031201342fd806b0e2223147628e6508563cea762c0ab0b5a2e92462c09d0bfa078c0f58f548e2301ac1ac8c81013a19042ce85370b32062402685fb0bfa02a470d871103c607ac13b8eef08563b32388c59f1cca089421586890dba16b434f8f4518310d66640809d0c82167429b837903423d7c1ac8189009a1c445d588c5189601ac0548e651d1717ec2158e1b1885320604e86410b3217f474582ad05420a9c5fe8c8118253a2e04e86410b3217f45f282a905462f6c5ef8c8185c609ca320c6410d0b1a1415782b117c91a165fa82ad18a51906799837903423d7c1108189013a01342fe864117ea2e6c5df8c5318fa395403580970cb21b7432186851d16303413b827303c607cc13c8bd90056399402c820d0a963202745c221173601ac0c4804d1caa025c32d86df0d2e19dc04c85fb066a07ac13082791cb2058c0b38003094631bc20084071d8a39b459846419e663d7c11085fb0c822fbc6258b951d16301c19a8f5d1ec310b479b4f5d9d16301c0f58221172a01ac0c4804d0bf6025c32d86df0d2e099c7acc5631e6f386c6344e8b84422e540358189013a01342fd85fd04ee00840f181f3080a2f4c634802b085a3cda320cf3306f206842fd85ff0c820dc47ae8f591ec23a2c5cf8be517d62f7c30c8f689d173d9c2ff81a106e202742fd85fd03c6079446282771d1618645d08c011ed30d7c25189c89ecf10bc0c48f65809a01ac7354f598bfe0de40d08371085e08840c4809d0bfa2e145c68b8117122e1c30c835f04ee1c9c0f18f589ebb17fc1bc81a10c820dc42178221031201b47ae8b85171a2e045c481eb06be3d62320c42f1e6608842fd864104b62e147b28e1b1e053d961108189013a01342fe82771e5200840f18b1700d2009c79bc0971cca196429b86dd0c863cda320c42f1e660de40d08189009a01ac04b865f0daa1b1c7ae8f610c822eac7b18bb08c8310bc7998189009a01ac04b8f5d1ec2197c36a86c70cb21b74327809d0bfa3d9c30c8f65094630041398f2904f219045944f6780d602742fe8bfd04e63ca413c864116493d960c484de9ec7186425184de9ec302742fd85fd07ca101401082771ddd3d762178f330312013403580970cbe1b54356865b0dbe1aec2fd8e1b00d610bc0c485fb0bfa3d7462184a30c27158c4bb8a9d07f20cdc1bbc61306ed3d7630c833506b52df62fd85fd16fa2eaa79ac56312ed3cce1bc81a11ebe088404e85fb0bfa02a405580a317022eac5dc8bbf174a2c647948e6d17422df65d883350ac6128c4bb43799ebe0d641108189013a01345b18b6b16f201ac7ae8f3306f22db47b08b7f055e2df473280ab01463cd45b74f6186b208845b18f5f16f217f404e837916da2dac1398f331eba01ac0c4804d0b3a166429b8f611cca0a841718b6e9ccb3994112437986b23d7c5bc8f3316d63d741108b6300d6062404e804d054e0de45bf859d0b3214dc11286910d96) (ReplayFast.packedGroup 6 0x2ac5d2808b04423a9c5d58b7d066a2ee40d48b67019a058411c8b9c82c3013401581e716ee099a004c007015202747628598800f0d6404e85fb000e386c7a08e7e800f002411083591d9e3a9c0c4809d009a058400381a103460aac79b80970cb6197c36f86d50cee1a5c35d86c71e8217ec70d858f07d227740668169066a0cdc6258c430ac60fe41bb8a9c87d32dfc1f48c528b1f2ff47778c071ec630321f4c0cd066a05a2003c16104420d647678ea70312027402685fb0bfa163c0d482ab13ca001c70d83e90cc219dc36f865b012e27a435e833512fa25dc36b858b177d19860b28167019a0cd45b943e9813a19841ac400793ca163c0d4816104420d647678ea7031201342fd85fd1296001c70d89e90d7a033419a897d12ee05a42c58679177e394c36d817b07d218e4598895f1d322dc2003c94b13ca02741ac858f055606a40b082211d9e3a9c0c48099009a17ec04b86590cb61b7436f86430cee1a5c35d86631c3627740668169066a2eac6218e7b025a0fe4003805693bb2dcc5ba82d107f1252e4f2809d06b2163c330c2ab03523b3c44786608b1f0d642c7809d0555163e4f2835900123cdc0b082211d9e3a9c0c4804d012e197c36a86c70cb61b7c35d86970cee3a9c0c485fb0356163c0b381650022252c19a8c531c360fe4621494b8cbe1b543638bfd1742301c606861909ba13ac602458f831202642fd858f0cc6252c5d58e1b02f205ec6218b4f164a158c02083f7080e02024a5c5fb0bfa0cd44be89771c361ab630c8f4c8cc72efc6298e59066a09e40b4800f04c1163e2fd8bfd17422d0c6038c0d0c3213740dc81b5139227743ec42918cc6025a0b0c00904420d647678ea70312027402685fb02c2068c79d82ab1e1e3cdc04b865b0cbe1b7c36a86970d5a279470d8291066a0fc47818c6887e30cd40f7c5fd0ac607ba148cc7d0946394a0b0c359031202742fd858f03520a44155816107e2386c7a086bd066a27a436b894a93d32dfc2168b748daf01345e143f19d9e3d0444742ab87e20aa41558f4118a50fc67678bfd1e822f4a0b0c2910b1e06a411083591d9e3a9c0c4809d009a17ec04b865b0dbe19dc34b8e1b1e820fc40b08163001e03341338ea916fd05862c783f10cba1b6c33684cf0312058419a8f0717550fc632e86db0cda0d6476783f117410a462c781a90dae2794148894b93d22efa148c3591d9e223c04a815b02ba00241108ea703120264026817902f60a442168edd16ea2d4c5948e131dea2f3c13c81e704c21a6436d866d1d950a460bd809502b605742fe8e531cb22cc41f783e704f20a444b1826517b23a6434c86db0c71223e777842d18191b5e1ac8ecf111e1b5c5e98f088daf163c0d4888f02ba08841ac8ecf1d4e062404c804d0bf6025c32d865d0dbe1b6c33b86970d7619b43308e1b0dae2efc7a48bb105a2158c1fa8265080e01cc13c808516311b5e0ad815d0352002411083591d9e3a9c0c4817902f63b2c59a8b151c262da2330c22106b23b3c7538189009a025c32e86db0cda00245fe8eef17422db4606894b1c263a8a2c7c35900123cdc7678f0f04423a9c0c4804d0bf63cec19a82a9012e2d6432d86df0cee1a5c4f281630006003c130826704f2163c7ac8c7c8b1f08841ac8ecf1d4e062402680970cc21b2c36b865f0daa1ab432c86dd0c86002404c809d0b86172c30085fd0946394c30c835706ba0bc411c8e9f0b3e0164297858f0a96264a79bc09d0bf6275479e8f4f1e6d2d661ac8ecf1e1e3cec154833504423a9c0c4804d0bf6025c32d865f0dbe1b5434b86ad13ca3d0c63e8bb91c3605e40bd8c6916b22cb42b18ef504f209927a1cf3b05520cd42fd84a31ca618641ab8f431c362df27a1c6030bfe17f40dc84ff1311394e2fd8e529e7717ec6258e1b1e5b128c6214f0f9dde128c6034f0997fa0aac6294f079d963d0a26fc61909bd3c0e30c835a9ddb025c32c86dd0c8601625a1cba102f22d0a5b4cb6d162a2da477a81e71e0d3b2e026812d021d3a7e11f8c3883df07bc4d04e7f86b23b3c1108e5584b63c0c5cd43f98ac60fe21f8c22106b23b3c5c38189009a0fc24a5c3591d9e2e841108b870312013458f817b129638062fd8619094621a25e9c2a91e952f0e0968e7e93cb3d74004494b980e0fc60d48f5516d900260048c1306b2002404e83f11d723d0461443f186b23b3c0048bf9055208845c483351d4e062404e804d0bf617f404b865b0dbe1a5c70d8c191e8230a42b189a112ee07be1338615094a07ba168c2a9066a0044009816907e2099a004c359013a3d04168822106b23b3c7538641129627941ac8ecf0c820b4411085ff0bfa38044f4800917022e841b88335129e25242b18eec93d310b474f400983460b441ac8ecf0c82279470082211d4e062402680970cb21b7434f80090c32301c61a823b13d22f4a004c22106b23b3c75386410312013404b865f0daa1ab40d089e506ae00245b6833516c5002611083591d9e3a9c3208189009a025c32f86d50d5a27941ab86590dba1a7c32181a105a23804300800917f62f0c11d802b052a0b2c02a8b1b0252395c5a1400984420d647678ea703120cd412d825d0011380611083591d9e3a9c0c4804d177e30340d18c7d1caa025c32c86dd0d3e2dc44f4c27b059527961ac8ecf0c820b441108ea70312))) (q (q (ReplayFast.packedGroup 6 0x25c32f86d50d8e056c2fd85fd1c36059c168833512ee1ab44be42d1800e0b442b2cb59180d0b460ca815b09bd0a2e0bd8e0082cf0654035804d012e196c36f86bb0d2e19dc0ad828b1ca6030419a81eb05a20fcc0b38261080e01cc13c8085166103464bb80cf92fa05a42b2861701a2033c2e04bd38dbe1aea5e7c2b3013d2ebe02680970cb21b743218059000a3992173c2e7013d1a6e022808083df2c941f58bfc82b7056c0f7869b015227a234dcbcf0d363b3c0f785fb1826386c5a186410d7a2eba5e7c9a50d352f0e0668eca8d371a6c2be81ef0bf62f0c567ce1b0d791a6e0f78c5302b607bc2fd800709ce057c274806b00a62f946098c4713d2386c24183591bea3bec567818b18862dcc5fe8baf07de03340f58ecb0cd219bc36e86d50cfa1a6c0e1815d04cd2f0e3428baf82b607bc035804d09062dcc62380cd032604c473e4b7f84fa201a5bbc18b175527a67808baa932b17f44ca899683df056c00385cf03de028405480ab12c627945a749638bf63ad21f3c5fb1bea2e841f58b1884cb30341f58b3083df17ec70d89e9032a056c003804d0bf6139c27481ef09062dd463380cd0262043c33486dd0cfa09946fa8bb103920d7c4af8c1884cb2dd41548f3f17d507be0ad89e903de17ec00384e709d20cd4154819500d6014c2fe842d07ce0fbc4b18b7116fe2ddc24186690cde37d421b84390dba1b545df8ac3133a027c33e869b056a072413282c518512dfe15e8b7e973b0d7c4a44b7f886e16625bec2b7129507be4f482a9032a056c035804d012e196c32e86df0db61a5c3368b7d03de120c5ba80cd021e04c46334b7d93d20aa40358195009a025c32e86db0cda056c5bb8b7d057a16642ce8b7f1e8d2dde0268b77019a043c0988c7696ff0ad47a04b7d82b627a4154806b032a013404b865d0db61a343368e6316d50886026822096ef120c5bf4b6d832a01ac77f41ef866a0aa403581ee93d317ec70d89e896a70d7c41a49e9832a056c00385fb166a2d4c5b6842d111e120c76789e91bea3b8c5d88b3b16b230625b6cb53056206540ad806b009a025c32e86db0cda2ddc767848316da0334087813118092dde5b8815a96d701342418b6b019a043c0988bec96e3173c5a74b69809a30745b7813102292d66159894a96a7056c59a85cf181a3b3c5a7c483063d0a2e32e86db0d1a30347678bf50d0a013414581e504452cd659a8b43857a3d0259ac007032a057c1f8848306b22f6c6028b6d13ab04c479f43f185460ab45ef4359857605820afc2b713a9056e2fd8e1b02be0d6463e806b000e31a40ad80a10156028c6108b2d18960fac6038563066a0fc44f2c2b5013d0fc60558c2101462cb41f58c07011631f45f781eb04ce1a6436d868d07e214e463d43f18116013475d43eb85663ca20adc35918d2312c0af835918fa10b4035804d032a0ac404b865b0dbe1a5c0ad8ecf07e2301a0adc15f06b231f4216806b032a013415880970cb61b7c34b8bef02b6301c2b1833503d6099a0adc35917de057c63e842d00d6065402682b1012e056c61083eb0b4231ea2b0c5610b810fae15880970cba1b6c34685fd1cba09e413a81e30445056e32d86df0c6a196436e864f06b201ac02685fd05663ca41398277165a09e40f180270dae01d41f5815b00292696003895f856a252e060809e8daf009c03c43598bf6386c2518c4309461b5c6008359053a057c6378f3d032e01ac02683350c32252c15a8c1901563ac24a5c15f094631bc30c86d718020cd41ac829d032e2fac0f5804d06b63a4c35546d782be3cf4035819706b20a7402684a3056630640558ecf17d631bc766853918d90d66251800706b2310c04f80c10cc10d6625183590156028c60c8f2916510d660af84a318de3cf40cb806b009a17f4767827717d6078c1578e6a82bf17ec70d835902be01ac0268c690dae0a7415b82bd057630845f78c4b180e02ac0f5819512960fbc76a494b809a025c73286590a6e1b746fc864318ba3c6c63d46d786b231a40af806b000e16642d68c2102c2301c36b819518951b5e14f80ab0b3a14dc0268f4117de07ac75d8e650d1a0fbc36d869904cd198e1698e151cc50d6679d83590946065c0af806b0bf6386c15d82bd056e0a740268c0118322fac05581eb0cc616446368df918ae00b41ec80590c861b7434482228cc707ac2fe85930a6e0894732868d09ae1b6c4d286990d560984162835686b3128c00386630b320d6462146638946001c2cc8359000e16642d68161013e198660c8c010bfe18042fe80bf016a2ec41b883e996520a5c1bbc27d0e210d662fd866282c318042fe827304ee027c0f9835882bf0ddc0ae815f00d601341f48661053a0adc15d816117fa3a2c60980a3004e09f476180748cc3001c2fd85990cc2198e2c784008cc30fa479643779896001c30085fd066a0ddc603458f8876027a1f4c0070c0217f419a8f0f06ef0aec139827703e6166404f85ad06b302d414d43378bf61012110c5371cc9002615d8276800f027411080070156028c0048b89162e39b44ea8e7e80130024155c1a303421734242416198962c942518c808013001c05480a3163239b45d883591d9e2e840048bbf0ac617ec2fe8bab02c20cd41ba8977175e0fac211896282c3001c05480a3163239b45d883591d9e2e840048bbf0ac6) (ReplayFast.packedGroup 6 0x3c5a336c65f012d198e2ff801306e2198c33680390176173c30a831f028a39ba336c6010bfa0a5c33683350cde19dc2518bb906ee2cb233bc5fb0bfa2514448835f04fa2c62337c5fb0bfa2e945918c2102f6128c413466d8bf62fe458f8ba1180e05ec1af84a3106d198e00385fb0bfa2bcc57b8aeb1bf60cd433646618492304230bc601052e17ec2fe8b23165a128c4488b1b049218562e7831687d7001c5878dfb160e2bac3568af307d60a2e1458ae086670334156805103d60cca009c5cf00260c7a2b0c0511d99004e0918b5900251296761807886673c9c11542658666129430a8560802722fc009815f04ca39522b2c2d9013d0f9e16d809e84cb0f9c2e7826487cf001c2fd85fd15fa2c0458783350ac625dc2418dfa84cb092c18b40cf8d2e19dc25180070bf617f45788afd03d60cd406782668027001c579824b17f5001e00380130aca2e32003c5fb1c36001c30b80070d0a0f9c0f78013173609945c48b91170a01bc21686610332056c2418b628cc302ac009825b009a17f404b865d0db61a3476682230afe078c5e046179d9e1594132461398322fe42b18c28800f2d0c1f381ef07e2004c5c48b91170a02ac003848316c62e4c0cc89d4800f004c0038359170e01bc5c480ab009a056c5ca88c51d290f9e2fd8e1b02be001c74083e68acb001c74043e7800e17f413282b304e60b86170809e84cb004c72a41ef9cc222fa0b3c5cf047e0c620adc199033a2de47308b948027004c05580a902b6059c0f7826512c626946104265800e004c13280a113c909960f7800702b6004c0518167014217ec2e58265164a314c7368c430ac62a7404f82db15321614548426583de09640ad801302ce02a42fd85fd066a25dc70d82650d5a158c30b8df5176109962fd8007002602842fe815b03de0cd4055809f05b6169c4bc41ef82b6004c0558167015217ec0f78963182630a45fc8c211d9e18645ef8265184a2a5a132c013015607bc0b38bf91d9e39220f7c0070026028c0f7895f0026028c05483e702ce0994003815b014217ec2e585650c322a7404f82db154215fc7294167800e057c00980ab0142027c15e80a9174a173c18f83170642050c0eb40d1809a198a009c01302ce056c2fd85ff0bfa03443098f3d0442198419a897712fa162c63e8df506e22efc336c35f1289198600986130bf62b3a309cb4301a2004c0498095009a014c2fd86131d162f9462589e91bea120c5b98ac3019a3b2c334866f0dba1b54321868f00aa3aec01685370cd9184e2e78b4f0cc2034430983350bfa056c2fd80070b9e0c5c1908325128a0d7c5dc80bf03ad198676e80d1066a17f40ad85fb12fa004c26a89750856133c12c81670cc2001c30185cf0bfe0c7c18b811f06421aee0eb84fe8c8309f444846139686059c00985cf1c2a10ac1fccb4f18410346009816702b6173c0688f3d04420fe4216888f1d9e2d3c76c43f98bf6173c2ff8c53181a31f47678df506e22efc63b835f02721e941fbc325062d088675c8c2881a3004c0b3800706b22ff4777842b166a301a009c0d102ce056c035804d0bf6184c1108ecf0c82025c32d86df0cee1a5c35d8b6913da27746298e1b1886158c1fc83f70026101c131827904fa2c945b0c0b501092776320861300d60cd40b4800f018e0334130827904fa09ec76e8b6113ba1ab4241861696c32d845988bd9008e30124f6c2211d9e27b45fd4b6b8b422a824f6c2211d9e184c06881670c823b3c035831313d92da65a182208cdb37e462042218c2601ac02682210d0a025c32c86dd0c8619b47248bc28cdb184c035804d04421a1404b865f0daa1b1c32e86db0cda056c6058bf516d62da2605c61300d601341108685012e196436e869f01a2059c0ad85fb0bfe180476685371816315c54e857f0b662a8262bc5fb0bfa16242c28e1312ed302e035804d012e196436e8643190237e402c8c6307ae31da602c0b500fd2f0613a82791cb92da626f8bee8443184c0b3806b009a2f047a880970cb21b743218b6917ca07ac1108bc39bf2310478d8c4e96d301ac02680970cb61b7c34b867701a2056c19a8169001e098413c827d04f62da40268e949783059c0038bc106b22ff25e0c61301a2059c1518c571786302c1ed8c0496d32c747688bc081a3059c035804d182606540688c290562025c32e865f0db61b5433686c7182630a40ca815b16d2137c6104e538a8a2a5a068cb4302ce304c0ca815b00d6001c02685fb0bfa0fc404b865b0cba1b7c36d86770cda38541ac8b6917f23c940688c209c2b17ec75b4e1386960b4a640c0051ec931761398bfc96d3120c5b44c57800e0d625e1c06b009a025c32e86db0d1a196436e864317b60164002822296ef17ec5508a990b122a4a4d2cc130d5a30a2309c19516ee3c043094167934a059a356c5fb0bfa0cd430c897c8c2f17ec2fe8c0718fa386c19a8f3518d1184e0ca819718950b461538e6282cf17ec0b382d102be2b3a168c16700d601341688c4b13d2062c0af8685012e197424186db16e619b45e142d182ce03040ad806b000e01342fd85fd032e057c3428c53012e196c36f86bb1c36310c04f82b30c262ff20b3c5cf02ce2d3c2fd815f1e7a3d8463e416796e2056c00385fb0bfa057c0b38bef17ea1864060897d013e0cd47954167832a01ac026815f0d0a)) (q (ReplayFast.packedGroup 6 0x1440038afd0bfa044405d8249179607940b0859f021e02742ce8537044a1a2436e869f059e09e413d8c5c83570aec2ce410f815a062c0038afd0bf6139c24184e9188e2dcc066812f021e19a436e867d0d3e070c167817b04f23afc5924161831601442c98537188e120c1128b730d22033409786cb0ce2043a088cbab0316001c57e806b0bfa312c21580bb02220aec13b816107c200640d5814500cd04460038afd182602b402882a1012e197436d868d17fa0444124837882230a84028859f0b2614dc75d40cf8bf604446fa80cf002608846378c690c3231bc60c8beb0b9617fc300828e84430a2c08880cf00260b34110826117de172c2ff86010b66151463d85a10a721a9c4ca834b15a509862e585ff0c020982166c3f1032a001c2e78b0f17ea31f405b80511e7a128c30a814d04920c7c5ec81a103ca077c11184e90d221b2c36484da851f16cc2a28c6d0b4214e4569428b8bfe004c46542618b66151413042658502029c72f42618bf6128c30c8b77153a15fc54b422198523084251861918522f7c2fd85cb184a394a0ddc27b11210446067801307e2173c2ff8371022206ec5f58c19176201441af80ad04c20ddc63441bb8222173c1bb85ff00260dc4067800704ca2bdc5ef8ba5044230a46108051037504462ff801306e2033c1f8819500d6001c2fd811116022fac60c8c6f176201441af80ad04c231a414784e705161a0c36a865f0d4a025c2c18f44851f30645d880ad00d617ec594817b107e20ec273858b09d22c12130cbb118de065403585fb0bfa3cf430c80971392253c32c815d0dba19f40e384eb18cd044600980cf022209845b88264851713a4057803903920494040843100cd09962ff801306e2033c2fd826505160b341af828f17ea3b8c5f784a30e3606ea166c5ff0bf618045df8bb9094618642d98b6b17790a3e0578039051e065403580ad00a20fc421680970cb21b7434f867d06be0f84033812503923d14274859f1bd90a3e056805107e206540358c7d1e7a025c30a865d0db61a34124822303ca2f62145c0070bf62c3c5758dfb160e0d7c30c89c884cb17fc1b8828b059a0d7c132828f00a21c9430c8bee859b0a2c2e78bbf1772380430a8b37063e00ec0a58e1684cb17ec2fe835f051e10b40dd826516590a3e2fd8c7d1662128c0bd88368517001c5878aeb05162c1a130c5ff06e20fc40ca800715ee2f7c5d28221185201440dd8c2104c20a3c2418b6f019a3cc2147c5fd03c6079413a828f178d0afe028822484c32c8c0528b6d09062dba0ddc3f1032a01ac2fd85cf0946186430a89c9063e05143ec81bd0376137404b8ad90d8d04462ff801306e2033c15f811105560ccc00980cf0bfe0dc408886010bfa0a5c16682610cc617fc009837107e217ec27384e90cc10b362fd85fd181a2e8458f835f04cb05ec41b8823107e099441d42ab800e17f45878af315d6158c19a8b9c8223173c2fe86131e4a30a44d0861907f1033e00986010bfa033c15d827304ee07cc14d81110162027c1558110845706840d18484822317fc00983710c02033c15d85fd04e609dc0f9829b03c6006413c83f106b202642ce85990a6e167c2e681a9022208ac1f0806709c6049412784470296108c1668b9f17e62fb45a08be906be05e41ea8834859b065402882250d221a2436586dd0ce21a7c166835f1e3a2d9a115c00715e22bac76d805106be3d5a088c53703c600641f88195000e2bdc5ef8b6f00a20334115869107c21b2c0338671024a04422e6c12303550cce057809e819f065400980cf013a167429b85cd17d6300432081a106662dd2320cc0103d6014460c8bb106be02b47ab45cd819e17340d088be8b9b033c2e7866306ef06a418f4261973e0ddc58e40cf80260fc40ca806b019e2fac600805103d60cd42e68261000e2c0401c8637029a30c231bc0b71cdd09866008c190bf618042fe8297165209f4053889104c2226434b86df0cb6025c26b8df518d11736600833517d601440038b01183215f41f881950bf617fc2fe837117620d7c056894f07d202bc01c85cd099e139c27483e100ce04940e486810db61a3475d86178bc6186a2e6c5fb0bfa25144a786030bfe31a426984ff128d0fa66008c190c0217f41f440cf802617ec3378df5017e19dc2e68617019e00e430a814d1cdd033e2fd8df500260fc40ca806b000e2bc458380510c6e033a30bc33500260fc40ca806b0bf618042fe82970c82185c13e80a711221bec44a84a307de2fbc04b81eb1e5d190600385fb0bfa37ec3208ae08b9b0cd405f85fb1bea001c30085fd0b9a2bdc61084a30c2a05341248295178e224413f8b230072020c72b80671be217d45a38c17183a119c4b34677817e17ec6fa83f1032a001c5798bf917b6301c028842b094618540a686770d0b00e47374677800e2bcc0a685fb1bea301c05f806b163e029c04b865f0daa1b1c0ec84e909b519be5b886628cc301440ca806b0c0217f414b866f066a07ac33086770d0a2c6413e80a7112a09841f78ef08d0b1a1419a86770c0618042fe835f015a1c444a4882304fa2c6c1f683ef166e00f44a18b6d08522c5409e8df08d0b001c2fe8aeb06ee2b82330c335000e17f457b8ba5164605ec402827f0cc22f1a337c19500d617ec5fc8b1f174205ec053835f038e20ec41b868307de) (ReplayFast.packedGroup 6 0x3aca4eac17f00e92726151835f06a9269601680ab07b201624cac2a306be2274145835492fb00e40404977856e16b42cb44b3834a036c0b740e1896603824bac09b0b311a862eb81f50d41259e1af818f06f1258e0cc810c92bf116c26184e10971253e06a819f02dd098e13d81e704c5252630784fe928714fc2eb48c58a36175a45fc387116b0e142eb489b9ce60afa147c28f1cf2088a44cc37f07810da61b48610912b114c23a489180ae223e78f8076907704fc07f48239d4a3a12402c5ad05e11c962d885af0c211c6e28185248e23028c01380548df713e40ee46df899a184236ec4530be91b6e0e180770db3194433f46d7804e05ec1bc46d58cce194a369ce7904511b466ea842f1ba11b3e17a83388d9b133423b46cb821a07dc31c4425816a109404046c986f60f02363c02107851b0e1ed805c8d83119c07b46bf83ea087a35ec0591ce60b42199c0810666077235ccdfd03bd1ade066810c84c70a7c76982628d6b191c02a46b1831605e401483788d5f0dec1e2468580aa190c752868487d701b413d81e707d50dfe1c0837f0bad1ab602a86ab9cea1852353c0bf088d1a8610f869f8a26008a34bc68f03ee045a34ac12d0c291a4606681168443014411043eb853e0faa087c069021d129603484a48d1b014473240d185420342130c05104c11a261518f4489bf10bc26f468780d23c820ddc18d03751a160c68eca8d07063459d467d80d21b5a02cc04d00b10156026805480b7013402d4057809a015a0b1c06b02c5088e028822280f301a403c426380da098a0b2c06b02c905a6035816880eb01a403a43f580de0fd2113c051044d08a60288228822f013c08b4113809e044a08ac04f02290436027810c87e701bc1f9407780d201da133c06d04cd18de36d86368cef1b6c35f46678db6199a2f2c6dd0bc9143e36e850e8ceb1b7477046318dba18c2337c6dd0d7119a635886d28cc71ac436646618d621b0a32fc6b10d6d197636586d08cb71b5436346598daa1b02320c6d50d0518d636f86348c7f1b7c35a463d8dbe1a1a2f2c6d90bc9143e367850e802b18fc00a46398c7a005231bc639002918d631a80148c6318c400a4379815201341bc42d180a20b4230ac0cd009e3a422fcc5d90bf1184e0238e1e8bef02ec6f645cd817e3812297c5db0a5d0d162fe834488ef177423b44bb8bf612ea25ec5fb097912fe2fd84be897317ec25c452d8bb614b229ac5db0a6914c62ed85308a67176c299447d8bba11f223cc5dd08f111d62ee847488f7177423d45c38bb217da1a3c5fd068d0d0e2fe8342898317ec2604583800e2baa26ec00715cd0fe60038ae887e3001c58543eb8d2a098a1f4c5750c210f1e09c81c286f33c8c02a4359808203fa199c4271bf90b362bc8294858f0a8c056835f05950aae3508696851f06540288f1c85171b2c35742658c120db2130c2ad032a0cd4731835b0d1a1b6c35542258dba19d2110ce6304ba3a5a087c2a1014e398c13e8e828027004c0878f1283df01a40538281006201d2087c013021e08840038b01048607ba110ce610b9e0884121831e8443001c57e8af71e160a8c0378e61000e2bdc76d8ae715d6013c0cc8f0515ca03140938e81034e2c1c2158e7c83770314093810c821f001c087823f04822bea087c1ef0025033e2fe8ed6812f001c57d4013800e004c04b8ae904862e2a04bc013000e033c04b80131d9e17ec300810f044206ec121823d052a30c46fa83350bf617f46088c350946224413d8bc88377088419a810f012e004c7678007044a06ec11d8afa8377001c57b85fb0c0217f45778295037508960038e088443004c767800715e6090c5fd410f8026090408741678342027a0adc021078d043e003823f15f5025e04b8013000e033e57e82431859025e2ff809706e2004c7678007019e2c045d883e91d9e180477b823d0529033e2ff809706e2004c7678601019e043c05d83e1047a16cc14a84491d7e180c3008429046a37e2088c11901c5043e5a18012819f3b3c0038af716860aaa04bc09700260ad44a581a902cd025e0098007012e090457e40978026001c04b82411601025e009815f04820faa009c5fb012e37d404b80cf172201bc0098b8d172a043c5cd861917162e6c5c4800715d2170c2e585ff0c0205341248161170616cc5cc852f171e168428f8ac6821f2e341108b8b170a2e245ca88c502b6001c57483f10b86172c300814d049205845c18b990a5e2e3c28f810f0222029c58b80390c6d04460f280511cca397429b827b02221672087cb890c02167c087859905920b1c15d8295113508865c28b89172a23145c6815b000e2ba405b805107e217fc1ae836d029a09245c182650d0a2c5a088c2bb170d025e5b88013019e2e345c283f117122e040568b9100de063c0288b95118a025c32c86dd0d3e3d142cf810f173616845cc410f80a216642c982bb0a6e3cca067c0130bf6033c621810f1bea04440d689e91896128c616800715fa02dc2e185cb0c0217f40a6824902c231042998221057609dc1f0801900cd08865e58c130bf618045fe829504f622d428f8c4e82c300fc6f8410f819e004c6218bab021e1af46298c13015a062c5f282a100a201ac62785391d99044662584a318a6304c2e585ff0c0216cc2a28c4f0b422dda087cc2d18262eac0568be50542)))) (q (q (q (ReplayFast.packedGroup 6 0x14ba417c82f1059236e46d8eeb9dd623a20eec19f03b93bfe01180c1042e0a6a77dc26902d6027a4b9c8cf12e62c544b74ef5896612124b6c8cf12d93bc623588338b7e0c2a417c8cf105e2c54419482d919e20b2777c2bb0b3123ae4778b1511d5236e2b685bd0a0a0cfc46d4eeb91ba0cf449d4ee3890e122447e4ee18912122c3ca410f80a2043a76ec5491d311b6e05286da9db7116c5834bdb80a22f6a1e3c0a9078d0a3e156828e81a302ac0684e81818e3a0203cc03100f1310e2c08c429a07065c6814c6d8bba31b25e3c549178d275601789d48d6304cc3584689815a1a2226fc19d09bd1a1e01386869d0700bc7414eaf8a8e2de237dc1a30df506ee02781ba8cfb028c33e4c5780d617ec0378eae96d317ec2fe8175003e101400940e1834e0382212c041084909be15c826e8ea310041ff845506fa11ea256c5bb09591d2e00d83fe8e6712ec396c5d506911cae15d809e8e5309c415982508e0b082c62b46ff8dfe1c12383c0e5061d1bfe567806f00da1bfc2b785750e561cb458a87328dff1bfc39485710e9a1d2c037806d162a1d4237fcb690dfe15e4383470985fa0c5a37fcaa10dfd1c1e550872a8e0b2b3c38285750e122a843834ed98c0e38aa76bc12d1dd53b56099802912cd3b4e13d82c69d9f011c083498b8aa615344c54ecd87362efa765c0f30f0e12343ca4ec78ed21d9c24687749d8b132423b4ec38aaa153c2ac8aba9d7f3aec516857f14653aee2c28581144d3ae63dd854d0f693ade47a89fd01e6211275ac5470aaa154c5154bc394462f0c50e4b9f804e2e7a758ce7902293aa60f282ad044525f6057897c820300ec069813d02013a9e22a84ba8213069c0844ea38bae0dfc713c519004507e60fc8e26973f028c5cf80549d3f07fc13b4e998bc217b274bc4cd08f51b6e01786da9d2b039458e4e93831a0432748c0c502193a2e16283649d0b09142974685818a04cc05480290d091ad635a86809d0705fc05280769d0300bc0be80f68cf3199c33c46db82fe1b6a36ac02f014a1b5273fc5d108f501e614080788cc715bc625436786ce1842148c2910cc6136a73ec1e50445395672a844c9cf706e4279468d83d61a3273ac20b061d39ce1538ec6995b09fc6564e6f899a2252736c5b9061539ae266847c9ccb14442974e638c5631ba730c5ab0c2139662668b1a9caf009c7504e558e4a095236ac17f0da92cd622984cd1669394e2ef861a9ba307946e84e49869638e270fc45108d11b5603b86d501ed38562b883fe9c2715bc2964e09805a015c702c39f0c7e1912700c5770c2137ee74e82ce9beb178c2c2861a8d2f1a5c15f4df18aee14d24e4c18f139137b673a81149ba30a843464d6783ca0abc15f4d57807202bc0334d07818e05f40b24d03894605a2673c19d05623c0a348c1930d2132060cc811698fb02fc27f4c7b83660d8a63bcc7718f61dbc077885898f703ac07987c498ef1e3440c80ed121131be2fe861098db114c2eb4c698aa6392a633c62d0c21318e1cc8c5d8a0a148262bc55318a7148c2da85ec9887310c627c5bb0acd17ae2ef85ea989714442964c4780e61042621c4d3094d31062bf85090acd30d61d283b5004530c602280869137226c02c4c2d80ca095a36bc18b0dad30a60ea8150984b01940aa4c218ade184260ecd071a0605ec6614c19835a060260bcd0502f632ea609c5050a4530462448af0981b0fb42b34c0b87da15b2603c5110bad2fbe5f78d56980311442698dea97fb134c2544bfb88b612fa5fcc02700ae3c7c33e4bf58582169a5f9c45108d52fbe673817b1acd2fb62c48e4e97d7097419c4be98182112a5f2c3ff080a131c1734bdf80de10ac33a4bdb855a067475e4bd9817a068c04f4bcb99d600bc68f4bc9807a019a5e3c5570aa628a25e1c54d0aa215245104bc18796008a5dfc5050a492ef616283609773332c0988cb4976309ec78c4bab89460fca5d2c04702090fd62b183f4974311446f54b9f9e3e01d2360c0350d812e761eb8b9b88ce126a332c3d708ce015c33280f69733013c73e4b958096008a5c8c1e704fe3c625c7c6251c552e3628b85d685570a7c16582ab1e312e2e75582ce971315a45c3c25906852e162da861a97070bf41a14b8183aa0dba5bcc5030a45189e313861096ef13243084b75899211d2084c0d502dd040e084801702052dce2c0861c96e311542fa4b6f816a112a5b6c38307a12dae311861096d301a40368b6784160a1a1e4c5bd0a490efe1df801b07912d8e05a8082968f0cbc7034b4389a613ba5a0c4c508aa11da59dc45508f50cf61a5833c966f01a40368ae6966b0edc23d4b31892617ba596c62b05d616ca594c3b1164b114c23c4b23892217ba58fc32502ad2c762648b1b88a611da58cc3b70a652c5e08f8318962b16042b54b0f85fa0d12585c48915e52c1e08f8484960b125c2f741ff83fe08042eb4b018a2a008a57ec06b00de2bee26984aa95ef01ac03789ec95e7177c2f743e9898e176c1f44af188d616dc2f74aef837a13ca575c5b50a411a7e28a869e95d3115425c42e788b612ea16bc2d705cd2b9e162828495cb03cc0c24ae18bb6184256cc2bb03e609c2567c06f00d21032550c06f00da2a4254ec2df06d92a660358069152f06e40c14a918a0a15b24f6c451095927a626384be8df702fc37d49dd8346) (ReplayFast.packedGroup 6 0xeec58048078bbe2cc23c5cf59086e3d6426385fd13261e2a3c6c17f061d1e2e1f284b71eb2131c313878b0f1a131c1f28817106a201c53f4835898e0f9441a89bb14c6398c24b85c7160e1f2241acf7518c629ac52f8493079a27f240bc81714da29fc2f585570866280240bc4c707ca2bcc403ca71102e26f23efc2eb06d91e363c687df100e298c53f84971db61f22403c7df100e20d4538820b18262efc1ea8433140920d62ef85ed086620d424b84931db61eba41aca5f0aae27ea403c8ab115e22c44548e670926162445083cd11591f7e5798e7b14cd1e364868909120e24440dc8e670b12242c2798493079a23c23c5c913150222cc5398a690416304c5df878b150e17642198e63140e26fc1ea8e7a8f17155c2198a068edb06e41b246279eb2189c3b1c4330bfa0bf42ed845b180e2db2313cf59086e1db43138f59096e1d8c3c684c70f161f7c403820b161617647318433106a2efa585c3e5107a205e3158e630b8e399c25d857d1a31201e2fe8993101d1f7e2fe8993103d1e2e41c878b10ed1d8e3b686270ec61e362f988808ec71db43138f59096e1f7c1f287630f1a082c403820b177e0e64219884b1c0e0c3c194880d81de1d9a403c623177e0e64219884a8f1b203c40686230f1a0e64243846f1c0e03bc19787608ec7207c40b86231cce15f42d98e0705820cbc3b183648fbf17cc43b478d8866201a3b6c78d0c4e3d6421b8f630922122476d876c8f1b189c40e86271eb220643c684331021189e7ac84b70c4e2c2c3ef8f7e9f0b082c77f4f7f81e6131c7bf8e750bfa264c4664f7f8bfa264c5604f5f83f21c227adc1f91eb53cae795830c8fbf03cc7b08af1092210dc76d87de961712dc7ac862716160f9463184c701e63d7c17e83e51efe03cc187830b0b7a15b412c827f15ca3e0e0ac83489eff38ac4614f5f8c5218ac31189d91ebe2aa2585c4b71eb2189c0798b0b061e0c2c2df85b908da147c2f64b0b896e3d6458586269eb70c843844b0b886e03cc7b08af109223b6c3ed46278c4e24ec4938b0b1eb63dee71589389eb73d6c21988f89eb712347ad4b0b8c52188c48f8b0b127134660b582dd0b651e2e2ec8e6287cf0bb41f34627898e0f947bf878b0c4e318e54888e784b22e0a3c6c55718c5189e2fe892d11ce2e0c31381f912561c242ef83230bde12443c6478b87ca3dec7c18e670afa10cc2d9843705823464703832906ca06e40d9878a9a3323f468c89209f07399c7c28f83086e3e1c2ab843311e53e1e63183cd11e53e167c184371246162448e4f83891239ea7bdcf7b1c5624aa7bdc5e7086e3dea7c0c23507ed3dfe311862905fa0f947bd8b8715213df62ab8c5c9ef724b44958b0b12353de678783fe9eef075427f4f758a1216242b34f738afa2cb27b8c5c70c213dbe0728af09e0f3c1c138440f80e6103a7b6c04301013dae1cd8f6981e620ca7b3c15915c93d96579893a9ec717bc2db85df0be2377c234851f10f13c9679285329ec303cc6084f5f9e120564173446388c605b425d4f5d80e20a6a419c83308d912de25b8f589eb7155c2f54f5987060ffa41ac839073220d2399c219052912de25b84c70e6605ac0b683fb05ae0a5414b807d0422008a7abc06b00d22b927aac4cd082611d422b845508093d262668f4891f7154c2ab88fa9ea306d42794f4f8926125c3d94f4d86420c727a5c0d501fd3d261db84749e8f03942ca44b7896e386a7a2c5df164510d621a809e9e87176431286109e83177c24685ee9e7b0e2c2024f3b81e61652256c4ad0ad93c3e1c58f0e9e0f0acc7834201840207cc2974f378a9a392a79ac3af18953cce18c8f31834a036c0b84f2f871a312a795c5bf08d53c4e05f844c9e1f0df42964f059cda17b2780c1591e113bee1d78f169ddf05641a24eeb81e63aee0dc81868a07140c2a385209a3b11442364d198372121c2794c6985be3c4a5b5ca7d0b0a29d2514c5810b1228a25abc5810b1229da570c0f301de1dda4d0c45f0bad267655984d31535264e2ec8b6a8c4f176431344b7898e12dc17349738afe29ea4b6c34b132123ae16f829a91c73aec51748df81e611aa417c3bb1057087429944b784b20f940ac84b7105618b431486251df6237c471897312da20ba471c2591342238c10c88eb05360acc7808276931b346469086191a3923ae20d853491c73c3c4718c691319238e467899c91bf0f9412c8eeb11d6238c12c88de92db03cc2b688db8b7a0c2a415c8db1df63c1478185fb098e0f9412c8159086e3bbc4158610905b220c0798a829057176c4168a91105625b457080f312e525b64678992905b20b44d08ae101e625b2570cb57169a18645af49a1919e268246dc159098e17ec12c83e51df63cac57088da91c715b42de8b15067e238a46fc93f067a237a727c5851c9d3cb60cf809e9e57131c2fd8c670b923bec2598bb5063d3bee21c8efa9e5308141874f2781e60c2a25bc419096d3c96280856c9dff03cc18744b79dfe12cc25b84849e4706e478dc34b06c52636467898c9e2f086429a4eff84d605b41fd8f171e363bfc2264f219096154c4244f1d890e12245114f1b886a3bea78bc43b1df53c4e10c829a9057233c4154f0f919e267a785c0f308dd3c260dc81808ec706f43b14f07857616ca782c019002e09dc04e816e9e0703540834f018402)) (q (ReplayFast.packedGroup 6 0x422e282908b0a452dbe20c8b6e8c730dd401b8638a14711fc0ff4eed809a3bb2703c5f91c0e188c22650a183363a4284fc0c703160592448c3d70812224284ec4eb03220f1a84dc1a102860762332c0290cc93a9e2628ea6a13304b469950978156016284ac20b1d5d424e17a833aa1230ec4709412986560552093c129024e329a847c5d30635423626284b8a11740241028259052942262b9862b05ca16ca843c5771cfe14ca417c579105d3c5e2bb8f16963315d458c4079814e01e24eac0a513a90b9e26182e6a10b18945a350839c36004a199c0b5066526563168b8084bf063c4ca422184be0882765c0ed1d95420601e8e349f4f3e9c1b2507f8432399283ec03b00cd41ee2968f63186941e617a907781d60c2a83ac06520e7047c0a9507186961872837c12106353c5678a8318a0db3f744d0411982320c6a835c11f160e175418c43bb9fba0c62057c56f07763f82041c0af010541a628983ab0a59419e2b79065877a3f82831c239048a4152830c31d047214bc82fc5d3063141767468644a0b715bc732821b0d9141661928b16a0af02ec12a50558ba60c5a829c59104ed414604d8446a09f1004009504d84ba233a173c4e105cd35f66be8ceb04fe368a824c5b90675368613d86ce9af315bc2974d779b4236c413e8ce899c717ec8244cdf99be3674672827f1af1337e66f827b0502338a66fccdf04fa35da825c34b067541267ee8ff484e70acc13950478132111a821d005088d40fe12e82829a5f34bc4a9848d12d134be24490429a1734bc6858c8d025a33ea697cca5193204cc6974ca5824e04a465243fda07e222a19bc33700250e261c483fca07b40f446950459fba175a821c49312a1410618d80df0bad35ee6d88d7b04f6368281fc8e104ba24e281ecadb04ba269a7eec2ff1fb940e645188bb090e22c2802c09b0b393f76180802293f73f743d7849713f53f7624884890f613f567ee8fd5200a299a81bc45f0602175a7edd039206e3f6a1bbc37709cd40ee08f831c9357175418b49a9935226cc4de8487139d26a64d4848d091226aa81cca39150e121c55b5037891a122450d4fd786960ce2612c34b1c9d28062f68e4b1fad0cb619685f89143392c49d47c9823e0c94612477b8f921234248877a8f93228424c877c8f6f1f2424684910f6d1f2650084990f9140d620b8610926315242a98930a06707fc1a15031918e082c499502f927a155447e454b8a962b42815c39b205540b6468820b127940ae1cc89f6887310e404f50298a1215a23d3c9db0f4e409e2ef8b04a04b125c3e24e278bae145e28b8e26a04701941295021874e11ea80fcfaf1241407619087df8c561f7a80dc20b061e0c2407285bd201a11ea80cc3231ebd405e26987d695df125c577501583f20942809c25920114046233830e970b133c30f4305860a0d123c5c58109a62e143c5500f891603bc778478b97fa1e2c2b4500d871a1492805c581201139b6736861ea01314142b4500789ce1212082c0410209401624a8a04a00702fc2255001891606f42774fff858a16927fec3ed1ee93fee2c285a49ff303bc1854ff78c0e0dca7fac45b0bad3e3e08f8f8e9fe7124442c439f8c621acc1cf4ff186462c5a7f7c56f1cc93fb62678e529fd715bc29a4fe988a237927f3c5810b453f9600c802107813f8e01f8250895b0fb42564c078bb6301a5fec45117f93f8610d85349fbb3f747ea4fdf8912123424887b09fbb122c2478a189fb729a42498a069fb329a424b87ce935326a44dc4fd78bc224d2771cee311fa248424389109dc73f5c771849311e13f5e479848d120d26a624989a89fab1f8c3dd84870f993f4e24b84930f0d3f46284857f0ad13f3e1b7824506e13f3649b855911f13f2e1a28fc986060c140114fc786be35b27e2c40508513f0e15982709f1f0bf47c7831e9f8316047294fbf87da102a621c3ed18852e26284858917111e2e12c878a9f7b08d428885449f770bcc1844fb98ade264a5facbf506e122ae45583089e6b15d479a4fb78b7a0c227dac5810ace16d430e4f5b9eb62e0a384c235064e1c227d9c2c50f193ec623385f09f5f0c9c2e14201840209c27d6c2c50ed93eae16285a69f5314442984f898bfa3e240114f5f9ebe2e0a7d3c281061d100e1be84029f4b183c23a4fa38aea14b27d0c4d30c3d3e7e0728b1a9f3b06d40c04f9b8ae2264a7ccc20b0e0e2d027cbc57318dd3e5628a852c9f27142455d4f918a32175a7c7c1f906850bbe0ac82ee9cc717742b884cd1cc53e362668f8b876e22527c4c3031d453e1e2fe82fd18d93dfe02483c29ec71454109852e9eab115426284749e1f39b42f74d198ade3de2631c073152d304e19288ac896f3d647aa84b6977f0df41ff4b31898a1154585c04b008e11ea580c56f1e1d0f261e4830895e30e6c2344a6d80960f124dfc5e10bdd185e2c4861693770e542438e1e915f056458748ad846a1c22455c2f3068521660778af0906b1144079839b08d91e2e0ac83468ec709c41a144b7896e386a03fc0b100fd1a860768796896f12dc2b88f588c4f122448e44b79eb2131c23184b70bfa189c2ed83fb0d42205a313cf59098e17f44c986270ec6217c42c885d0bbe17b42a4855710b60f3442047638f161d8c7ac46a1882614b42e885d304361a823c6c3650f1a0a2240bc5350a5e) (ReplayFast.packedGroup 6 0x12340f74849864a41ca0a7ca131e3a27f2031c0e51242053c4248063017e2c7a424c84901ca2c9c08e822b21bd2c9e2e486050c163a4c04f41ef8926297a0a7c921029e17740f789fb1242053c0f785dd164e119c62ac7af11e203ac4204b279242053c0f788490bb6177421b83bf18aa124409a89fd175a152459389fe98ab24840a785dd03de17643c387af01e63b1a593c6050c1608ac70283e70b6507be2ed85dd091a42ca0a7c8490bb618142ec85dd0c163adc1ed83d5029e3f542218437077e2bfc0338d5700360f440f7822b1c0a426404f41ef83de2c9a0a7cc5501ca053c03090d921ba436c86fc32502a143760a68c2ea1b7051461750d98bb61774357414f8c0a182c0a78aff1bf2027c2c8909985b616ca62ac5db0bba018c57f843b077d07be21b860d0c0a176427f8bad09c205fc70e885303de315275bc5d90bba42645024e9385b616cc15e83f6909317644248e931d6e426647e80f310953ade4248e930bb6176475b892b01e621da75bce930bb2155449e80f311053a4e2ed85d90bba3a4a424c5db0bba212484c85570ab229ba424c5db0bba123475b88fb0aa603cc42450d78afa394a869c4910f72154c3d950b38932155c3e250998bb617747e7c9fd0aa6280a749ca711506155450249218bb6176483f83cd204a248472390991d25391e2ed85d90bba428a490c921013a026c1e690250c0a182c16d85b305760af42e4843d07c20f7472390b303bd391e2cf90cf08ce2f9c57f8c3f182a2ffc5d6835f01a124861e690251c8e3f3c49085c9169e110404f85c72117048c242422b8b8e08aa7e7c43d1f9d40962ed90250922434c21e908b0fce43562a687e8a1a7124424490cd0a921f6a812c5db0bba41b421e90d10a92409452f50d194c2125c3e35099a13224ac2a3893ca1931e5410587ea9c8f0f342e486050c16432404f812306323f3c11f8e46a19f17642ee89110f9a03ac42e50cd891212443ee50c988823f3a490c5db0bb2177485185d921323b844904fcf8bb617642ee8c7721163f3c3ba90c590ba03bc40f508ba0da154c2a4908a8fc3122424887e0a14729c4541854714f142662ed85d91d2603bc3fe85470fd5422e24887f0a0ff039483ac32520e941b62ed85dd20da15342a98a6aa0db176c2ee8a6f0a9229da0a7c5c7023a12140d1814e9f9f17642ee8fcf0a8e2a0c079893c9f9f17642ee8a7901e624ca7c4c87d0a8e220a759c2db04620952749c5d90fe603bc4994e058b223aca6a6c2c12115042608484b89a8307fc1384cdb8416314a363c0190d8d335e10c8cb38aee14ba656d06d004532a60d383448713116c1c44ca185ee0c2a64fc55310e532762ee85fb098a1842041c039010532660218b6286fb0cdc1be80129077114c58d883b08e9325e2298b06992b2c742648ac3809211d235ac5810ad1071e2bb907e831f1ad40c781c693a315d429a477388321d9e0208b628db3035406c84ba8d6f0aec75946b582fe071a114c2ad04511a960f182708af700b41ba84091c0a1376051805887f30c841b541ef91020fb443341c799b605e466b418f82fa3532018c0a502fe3a0c36c81ca800702944e88cad0006132486281ad15861774316861109ba07bc018842106ba13a41b890c90e4a0f4c1d883f90af609e403a86550c82071c0c7818d192d0fe609683f889bb06b43168fce893b190435243f986ba04e402c8d410c92063c1fc41ef83de04e484c43f98c82071a0f7cca9025e3252066c01d01fd000e00180a5218a0d7427481cb004e1ad2001c4c90c5a06b458e84ff0ee613842718df906f61d9c1ae84e9218a02940e5867f0ca21a0433b89df195a11c44e885dd08ca32cc35b849d0006030c07d80d71d2613742eb85111936155c3b7400386f601240528023019a063400140cd86f6012401184dd214607d464a90c903dd000e0868003019a01d41fc90a303ea327c13f8c9c8d6f3264650818d0d6d32ce02480d51f1205da3b3ccad035a274409490c50ece1dce1ae84e9218a02940e586810c8e32b40d689d107a60ec4861812908ca13a41ae81cb0d0219dc1e98cb3087a1dbc3b985531c5e1dd2659c49b196532b60d68b1d195a20ee0698049107532b6316836e83df00c40f78cad00e9432e250817087f32da41fc50c98c221084863c72501821122862c62d035a0dc486284210c0213242ee872501820f742244675855a19d2862c4c90c5a06b458e84ff02f627442ee8c6f02120fe430850c3804e015a860c099089142fe03987829acf005c6b350bd834e05ba70bc6330d11274605d89d08557079c13d82aa87d7330465d83eb197d359e00f83c293a306b4264862d02c20cac27f837305b2138c04f48718aee14b241fc1a103bd1eb601d8e168d272a945358489157519a629c8d670d2619a42ad47778eee27443d681b5107d1dde3bb887103661f923bbc1bd03721dda596c56f165942ee3038294a173355c12650b78ae60a522c3c58709aa186a85ac11f02a942ce19083169bf702ac6fd805882b7012c0ad821ea1630f3c7ee8e3ca15f012c10f50ad8ba212fc1c583fea1531754242477fa1521dfc244877ca15722c445d848b0f0542a624b84911151059626d81651d1a1b12853c235049d429612c86cea00b07341b54def85d618ac7f785b30a6a167480282bd049e0944195803f1bdd))) (q (q (ReplayFast.packedGroup 6 0x5a42b18df283af0abc65e859d1906013406d8cb701be440c0ca809b00d608a400f809904663a841e8889d1d7a046c1e986330c8e332c02e866902720d740eb8cb88cd3440c3348cce8b3b036c65b80df055e32f466282b9197e0cd466280b719720d7c88182ab047a32ea157d103032a036c65b806b0906333421782af190643f48818dd121f50abe0ca82af199e10d61ed8cca855f0abc667419581b632dc0ca8cc481bf331421a80df01ba2c4c58889430b3937ce2508405199116762ce84348cdb10141ff84c7097510d604c8efd19a2036c65b819521de32f4028806b045237cc750866d0cb6036c65b801f0132120c66684df0942128c66483d1086a38726f9c53719a2036c65b819521de32f406e8229003a37cc65f868d1d43037406d842f1c4233326f9c34504ed15062a085d6845308a43698cc10d5b0a8c66242a78176027a114ccbd01320a9a106c2b7013d06a6054813900ad051675882288133026466081a921e6320a04cc1a919060f840d48c830d5a32f404c8145198a330c1248ea9197505160928189198605147588cb4813302643568cbd0542333c0d48c83013a05840338bc91d96006400d8025197607946f982bf0d1618f4106827904f609c465f4df38a6e37ca147c6a30d1233120d4cccf0d5a32f40d480a9197206840cf8cb5196e33148808ead051e19c40fb80051cd21924876853704512f6e2d6844c835344047508cc900de43e466586ad197a06a466683db00ba191c5ed8cc49d431ab465e90f903123b5c1e983dd198e00b41578cd11d420a8466083cd12ed3a8688086ad197a01440c48ea100d632dc0d290e8855f0abc0004ed787061ab465e81a9013a2c4c5888b6d0a6e2efc663802d07b201643218e8f1ce632fc70d8be508b605ac74f41a98d5a32f40c481a9034632d476b8cc4a1f302343568cbd0312331487c8ccd0352068c65a8ed79dae32e287cc08d012a1ab465e8189099e10ac664838321d206945f246ada1f244043565103815a02ac65c80b7190519a615286688d5b3f7c35650ed8d22016a76ecdf9198d1ab665d86ad1db93ab60d0819f196a185465b46ad829a320c01580ab19860c4c6678cb50d5a3ab48768cb6a203332c5dc8139034232e287cc14d19053b763698cc09d5b1b4c76e8cd1190602a46628189013a3304151835f1d5a18cc169859f0b313b7664180a9198a1b4c66085a10d121a8c7ef86471cee32ea369c23f198519a62d082d28c7702f40b34597857a165a05bc14d016d092e15e8166829b090c66140b787c232f4334863b197e07ac66786d3016e05345e4806719763b2c00d802507a214dc739868b0c7a330c106824b1db919a633486d3829a0582334cccf197a334466386d319960f5487586688da7333c2d090f48cd332ec76586688d2f1b4c08a469187a60f641e8837b198d18ee05b82bb198a027c0b382ad033e32d465b86910ce239a473e90fa801b0664027800d1d7a18ec77490f8801b002c0068696a1ff00ac6f68054a1fb14e466750fba1d632ea87cc00f057d43de198816e96b301b41548ebc854f0a841538cc116b232fa5cac37f172905360a68cc2a1eb3304879c24b198543c613d82cea1df0c4c66150ed833e32e2346c06d0d192efe2098bbe95c312d470d40018a72000457050eb8492330a44dccb509063332000c001001a226a874ccb51e7f2ee479f4fdf8476330a7eacfd513f727ec7ef849909261f0a855c45309093076248849714bd063e0c78c1c99f30d7c6b2496d92da2762443c131026e04e467c4809937a20f407988ec8eff1dfc85548038d421f3a3bec4810bad1de608e81528ec31d843bc880901de200a3bcc0eb01da221a3b0c77d0ec203cc3bc50e797a2018c59e4bf981462fe2872c041020d438e0248106975f10242524ae1855e2eba42dc06315c512c63b8885b01de206a0b9c1a7096205ca350cae10d42208283ec0bb20f930362848c0ca1c308d412a50df80e6097457350dd899e325a86dc07301e6061a867c235207542f60d98180a16703ac7874c698aee31a278fc3b11129352e2b986291a0b0b8c2d94d01840a0a4a60bcc171a01336666c8d4b02fa341276ec27b19813b2e65d851f198d3b1e0bd81c29d33116c26048178aea205a73fc23505c615cc1278251064a355c14d49938ae6264a63bc0fb0236054a4f4c4cd076e39fc58c4841803e11844f490bd097120ae011816d1f951e262bb83bd10551b9614c80b301011b8e28a8215163119f617c80e7061518d678f867c844f089c4884507926224942a689288723128c48b42278736240a104c9e50a89018e85980630bb6177463b820921b6433c24c822701d621041e68edd10b5089e86785dd11e20f345004209a16617742ed8c770bb23b1c1048ecb0f11082685980631d8e3a642ee80f3079a1ebc11a86e50dc6433c07380f10bb631dc62982090a6e2fc4113868b0c6a141c1c885209d3342cc76380f3219e018c2ee80f31d321f1a763c5dd0bb631dc2ec87751d8e0f3476e87709d973b2c2ec8795079a3b743c750db8bb2124407780ed103d42ce19290b2a1b30f5c62f46db83221b6a859c063186d426605a907388461a6a81cc3dd18bd3a460cc8e909e3b138c27f4eb78b8e1212749c86f01e6299a115c22b013d2c9e2ec85dd1dc6176c81c820b124329c478e8aa883df) (ReplayFast.packedGroup 6 0x2c74229893b08ea0e345c78939086e240448a825b09f213d444d84cf0c5220741538c4711123e5c16b88dd02ba2e4c6aa8d4f1c72319c1af88e884b710f447c8437120213d45c789391136133c314848d121a138422985dd122a24ec23a881d071a311c4448f9711ba057412d8e3918ce0d2c474489d876e198a44dc56f124e15cc4448571120210f447c8397100b311c40e47c7865a24e2399c57705be1cca3bbc0f303011b4e1058b788d871b0c568858915ad1b0e2c0858515991b0656a8add0afe2b6a356c069009a028c72b428980e60a22351c06d1de51a5e22a85fb0bba2c7427082e712be325406a848509660bf47518b6c8d2b0bf458b46919c722bcc27583628a473edc291468f8b1240a2346d0550a891a2e2aa8553147119c60c681c28cd304d436046658ba60c0417f8c351c25196e0bb851b1c52006407f459d8c4634121d7c3af13a110b62428121178105be0b78175034e12e2005c42d0015158600e80211fca205c1e244b18962158407680f30f1d15863e380eb1215136e21584eb09b5152e1eb909d1dca06a226fc0c70cc910d62158baa87eb08b471e43eb84ba3f420e9c1d31c810c36192823120750abe0d58342855715cc64e410982122fea153c0d502e10a8606a819f02e10a3e058828b80820202133c77703b635a2002c0051d86099c2ab85511571099e7618ac50a3a3b0c2a542638c462d1a12fc5710c52379a119c62916ed08a658780db1e19088683d8f630d3e30d47f0420d87723a5a0f5c11f046a0c9418e41d78aae17c20ccc4990be106562bc829a82ef007c00d80fe82d34334868414d8c0e0db20a2c92f0a9a24da08ac2f50416413412e8b6702fa0c32089c57f0a9e168a06fc3ad1cd503761d884790ba2384a05ec6090c0e301421440b7815a044a04cc2b71009009620c874b16c5002e1ba83f4800b2f0c5e38eb51469000601280df1986002c0028cb5016e320c04c8cb9025a000405080bd197639dc3218ea50122045205ec00b054209146604099800202f4012ccc10d5a002e0058025197a024c0028cb50002028405b8f3f190500960498005196a000405080b719063f7c65d80bf197204b487f400d80d60612005ccc50002002c0608cc0801700340358cb70016001465a8199000202dc64180dd013202fc65c812d021a19c41458176801b001465a81990002028405b8c83009a3af44ef8005196a000405080b71906013406e8099017e030465c8cc10d2a097c87b8cb6800b00040608ccb016e320c00283db199d001605b8c83198243bc65e80050d02120c6668ccb198202dc6418001014202fc65c8139032213ac0e4835f198900060128145029a32f415080b71906440c02680990002333c04f82bb197e01b40068ebd0d1a191c29b89a51db900066678001199201bc6688025028a053465e82a1220614e42b0800d998a06640ce889a800333440128145029a32f415080b71906440c662800d16da0f4c66781690002120c0ce8ccc801b14dc0a6814519a233140128cbd054202dc6419103001a32d42418ccb199a067466783db000100960a2814d197a0a8405b8c83220600940b48cc4804b02dc6418145029a32f406e809916262c44240848319963334217842b19a233246678383013e0f6c15d8cbf05a23a3c3219097134a00946638fdd1d4637e20a6c195057232fc15e8cd1028a440c05b8c83199e16847ef8cbb04c605342b186a31992191c5df89a5198d065604c809e829b0a7c87841459982333c06f8145013214e41068cd0828b065466880b7190602640eb8cbd179e027c65f81451ce633143478e8f1e72196c321814d016e10d464141d7846a037c0ca8cd1016e02645e7809f197e05147398cc50d1e3a3c79c865b0c8602dc6418691016e320c0a6c05d029a2ee20cac09916f9044e1528ebc816f43d4875819519a202ec04c809f1976044c66785a1053a02dc65c853903ca0afc774828e832b02ec04c809f22060b0405b8cb9057a0aec65e8cbf198a0d7c8758cbb07d60884155417782de0cc44e440058542191c774800482d332d40cc90e8828b320c8818cc1056a32f415b8cd10a720acc65f8e730d1e196c79c8cc5028a053606e80990906333430c8ce709be098419884a10299051665a8bb92206330415a8cbd198a0adc6688539011205120a6c177196d045e0c88bde8227053465e40dd81ba32d4114801f002e026408b83d10a6e044c64180b7054e02ec65c8067031a08cc09286971979044e0b48cc1220603746658bb9022607dc32486c3199d045e06e83d3022e07dc32483e1190605a46608bb922060172002d097000a088a08bc0dd196a045c0c68cb9016e320c089c0dd196a030c5dc8112822f037465a80c3022d05a606e8cb50186007c0b482b7056a0acc6688cbd198a32fc0ca8ccf0a7239cc73483e10ce2320c5dc8962832b0f4429b8c811cf239ca0b4c0991295037e3698cbc81bb08a4061801f01b632dc03580df032a037466882b705760af46608cc5197e32f4881833500a2120c6668be51992340c2158e8881bb037c0eb8cc105660ad465f8cbd02d21a2c06e85371ce5037606f81d719820ad465e80db196e33141598cbf066a03741a48e21199a333c30c8539133505a606d8cb701be075c6608cc5056632fc19a82b5197a07ac0ca82290186007c7648e8d04ce)) (q (ReplayFast.packedGroup 6 0x8d42f38559079a1a2c579814f1e1a42c408f80fd00c2054a460c235157e438412982c105be081481f88c0900f201c56350059426156455346938bce2af43498af29ff324a417a90770fd241fc1854ff590ea29bc7b0892888bb11747134fe5865626527efcb1d18fa03947ef4fe19e4e28127efc18100060612760c1d51d8139062708e409f9f0b7c85c88ea9f9b16042d24fb7a1a63f3a345ca250d1628da13ac1ff04e93e46798831e9ef71ecc78690b29ecb03945924f3f9f4e061a79cc0eb092e3c3a799d07911e91e4622987909e5f114c7134f0d94463d3c50946d98db2247a77ec8e720110b8616a82e09df7026c15e806704a1380e04d8e029de7154c3dc8497142d25664ac895a901b3b5c406456585d21592774c0b301093b764578e329daf03cc07687869d970bf482c45238416148a4acc9550aa62562764c06110913536233830a8b4b35342d24aeb95d617b22cec5730b39270e28283ed08a20e6c2348c5d1bca2a442f489c29d8f18247154ec3940a40ac5114ec186560daa75ec2590509072e14780ff020603642fa41c58c5615c436f4089839602240e24b3b898a2cea758c62911413ab61f2895e8d571aac26e4e438656390a755c57f0b4533661809058982f336460b4ea9976a0a5266cccd902fe05e466a4ea38c5a13fa750ca8d09a62aa274dc07300013a5e23b86030a813a36264847c9d13378423d4cad8736104245ac8b5195939e65f284789cef41e44944e69982641747004e578ba23d6425c46df8bba1b7a723c4b715d139161058ede9c83116c2424e3595aa2b742a38ac89c472a1c2458ab69c43231c46885471185380601480a9026601526fac0c108991b0636186c09be705643a884be9bdf116407f4dd19e92174458c4111860204426aac4531bee11d2680c0711a0134c603c8eab1d81341e2298b1b17ca0dec23a46a3853e02b43514c8584320b8c7f590990535217e2d0836089c7138c8454803825e3212350c6a11006217c07589129a0b3d1c58e4ce782062f0c07f4cd1803e006c08340e38242038a667c06b094610ac14848d58422085c01148259c46438a3c2c8d5104a1e12666c54307a210f42cd48d581d603b446a4c7d88a62dd235dcc7d0d75332e66590c501da03ac4884ccb8f9a1dd4079879492df25bc2a6896a99930d2c30f85b92095331e2e9854491f723ec817446f872a121c23784f302fe1042662c2f51ff1330e68781271a61330655a848b15052096660882501de1d92660c0f301d61e6265fc2ad0552361265ec1791e3532ee10c8fea99730d2c8494cb78b92173c2ea8e9e8013174c2e785d503fe2ed4004854482df05bc25f4be581f603f401149278316249a114c3010451074e19581d28a9700b42a5438b87162f92420c3fb108132d62b78dee97b703045ed42d78c5a0b5a652c5791df50aae31582aa992b150c2cb409981820262641c4cd2041320609e87ac986b41b472344dd8146430a013c02709b9308609590a0982705e484f4bc786464012574c4c515d12f0e2298c94978317ec8414bb9860241025d5c12b19492e4e2fd8ff497170bfc7c84b1381621a6a588c3dd088d24ee68386791d0124e6229908d02e124be0238e34924f0294763491f81fe040c0248f54922b12d4202490d814e2e2c03a48f986f63a6a3c8c5ed0b6a16e4290830b071a039423c41459f5e24e449d85df0bde051448f893b0f22134c48a8faf12722c44249848911f224341e684c5125e3c7c2a489268f233ebc3c88938962324ec7d78baa926f15f47de48dd83723832450c5db18411e4649d85df11ba1e4445085f312723d940a2891f092623e4244890d1203114c47483cb1fba4162474c0fd076611e246ec8a1028a247c49d90270be624e2450c937028a247c45088f91c8a3ebc49c48a1926e22841e6892e914337d449d4145828a2c4244dc3a308e9222618c881d9e620d121b9cb0f05fa3cca12dc15d0951051649d825b126e0dcc2678e4b028a154c49390d71f7920162888b1886e7096c1b98625127224dc31688e9100a0b1444488a1126e05142a98b12900b0dcc31688e906c2096c1b9893b0c4a24e431688e90696237417e8805103a06cc72587911f020512402c3730c5a0d9447447c783663c6a2f5c2351e990dce5c988e90f8e096c49b893b11360dcc3c88b9311d22074402893b0bd612641e688f8900b096c49b832d12723f340a28553124e3cd40e389011112311c4028f2e9727096c5c98bb91ef624dc0a28553124e071c7458888977324ec7158bab9c9624e25c9c3730f2206cc40e4b798b0a168a1b9cb9311d20dcc27f81ad16f20d8a5c9cf7706e7183c26484cb121a20744808b9311d20754195837305820b7c4448289188e08141c6839b0a6a249a5c9c25b126e24ec5bc8e4f03d624ba5bcc25b126e24ec1a5908511ba24e479b8c13125d2dde2ed8e009627071c493425b96ee24e45898791087a23e412d8f65091a325c4864b779626098c3c84b478ae6319a589c43d11f22e3c49c84991ec92c465c789389393416c331499b82b20b9a402c805126e24ec1e6889b9e6e24ba402c573111215c4480860f1276226c48f8af30912243444a838d10090b5e2648f7684671774119425b84b6138448a425b886e240421e88f905ae24341ca825b1c3d258e1c68c4685af177427a84e109c6) (q (ReplayFast.packedGroup 6 0x12243e2486d937e1a4a3eec32512611a4e3b886bb00122a9434987dd092e124c3f3883914391f763b8800915e62af23e9c5dd107223ca349c77100121a4a3b8c0090a921dc449a80090a9223c43b887f51562125c859887e8ee3255c17e88f10a921aec0048771139a1f74436891d01d63bbc85e477191e21524004894312b22bcc24b80090ee2114c0dc84f1099e134c24287d30242247c5a0495982d22bca4a1c8f11285255e47885490d7600244ab8981139a2ac43ee834b18f621b24abc8f10a921aec00489570fea2bbc4f149578a9200244a18af3092e1e7c1a5836309d638e24a1c5490d76002481387a891e30a9c19288f112630194759892980ca0c9485a89dd20d523c600485490aae285451688f1204e1ed2478c0090a92155c50a88f10bfa0bf4579848913fe1774479c8bf07a123c600485570a9228544ab85570a92002435d89af15e612244ff8c971183133c72447878986184235dd01d054d042622a84c502111a2e2ee85d70c0611da2c8c15d1bc90f9e2ee8de12089099e135829480bf133402f847708ea0e9c5f2405f899a115c6f08be5077211f201ecac308ed00261538235079e002419082eb049e438401e88c080130f34004805f15e6262a02fc3cd001207ac02f8fd311e5017e00483cd054e07ac1e7805f132e23c202fc491091a1e1a004c23500be331c5a782a703d6002411a805f0c5215142e884e307ce26c435d405f854e00241e681eb079e15f44988fed054e00242c8823500be0c7c0918443013d017e1e78fdd00be42a2004c009079a0a9c0f5823513f61a2c66382668d1700241e682a703d627ec2be868b1fda114c2ee83cf090a0cdc29f894300be4112345c959092e24a2004c009079a2bcc34549b18c1e18242d9405f8622017a004c2a7001207ac1e683cf15e624c6498892887872f0c1e149319262265e5e1843707870f0c63e49319fe624c2004caf3046a002466382a703d60f3449488591262099e5a782350a8a17142e88e51079e1214845812107ce145c4c78b25125e3204128426182c20942004caf3054e0f340f583cf12b224a442c81bd12621774229833704ce250c2ee8235079e0bf40048fdd132e139c0d181a71a9e358c6b582611ac9265e2728b311eaa0f9c7f14267879e0f340f58929066e2164498826708a617744a1426783d642a41888266931f012c7f1405f8b2208d418e8123013e0f9c02f90e09237110404f490983663cfa479c8f30aae246a478c8f10aae24224c5c8ff0aae24b24accaab0aae286a498ca070aae29ca494c7ed0aae1ef2403c3e515d11a2e4da855713b50c1e22a8806854f179c18382a7000a1a2c2a48553125241b453b86dd18fa0e8c5e18fdd0a92154c2f38a49163a0394264893113162b2c549850507da15b418582590b2a16fc4cb8f831bc924a62a4855313a622b63f88f4515a51a2e2f382a7000a0c1c2a98549155a1a2c45688fb8642047c032830d03a642d4474c1cd013d1a2e2a48553155a1a2c53b8839115b1fc424b887b216624c241cc453064a019464b8c7711d242d41e580231c062f6411682548d17154c2a48aad0912154c2a4868b0fe22164498468b9ede41d2153c2a70bce0c1c2ab883903d6154c11a832110320f341e789590f7223ec6628a03163a2f0c45642a78bce0c1c2ab883903d6154c1e783cd0d1626c43dc8f451406114c58e8bc318fa03947ee84e31e4206cc34b8a0d054e155c2f38e3b068a2562439c321219d20e61838557079a20e40f58ef290730c1c2ab85e710710c1e2f3830710e624a40028ac713a62884264889516362f0c1d18fdd131e275c19080ff02420c624c7c8750fd206cc07f801d1e36263c28d8f8694431fa455c85e1164629ba4e9c11f064a019485a81cf1bc608c418e498b97863f742708e57172524a643983cd144207ac3f484991ced2496090831e90e70c1c4398aa71252274c2648b1b178603942a6892501fe0c2c11482f51315274e2a68abd0fce3d1453549298a9a21cc55387e7060e2afc4e981b3157a177c5918a6b09922c6c07290bd02b224a2553c54d10e60c1c2f38005023e0c9403290b5157a07544e98e4120ea0a840d689299e362c3c4c54873957e15642f381eb079a1ecc43989ad10323ccc4ac48ad9fba41bc07f48738bce0f341e783070ab207ac3d9868b157e06cc4398453163a2f0c63e84e31fba1a5c1538f1b12aa0d247c38a1f04b2140435a48738ab2179c34585df1f6e17ba422c32105d20daa08cc301023120e6579868a900f17742fd8b310d7d0c1e1838aa7100e401240cc3211159201e2a683cd15490c1e1838875125220e44038307125221d434a881890730c9440ccf390fd10c1e4038f7b0ab221142a68873115a0c8441c83250ede206424b8ddf1e1e0c1c7864dff9c0637fa7bdc8070a9a3dec4928ff9064a3fd27fcc6951feb3ce43f34f7b8ab23fd419283cd0bce3dec47a4ff5915a201a786c8190616039483a8aef0edd201e4038875157f15344398559079a2112403c5e7100e0014786854d131624942ca80e501d641d43f34807900e2afc55389d703723fd44948f0d1442124c85984ef21ba1fa2786cff9131d2afe40385e70ab20f3480289590d163c8c4d648c19fba0c5a403cabf154e23044038a209cef2bcc56348c186422afc4c788c100ca39dc3f44abf8642) (ReplayFast.packedGroup 6 0x136e0c884da89bf04dc26f422b817e08aa31cc06f0c7124c63148f96925315d4297491f8ae608ca16ac29b05320b5413b410987fe04223e7c48d09321f3a48ec273049d1f2e24684990f95246e6f08ec4921f00242f84763801217b2117c2d90ec5080e11782029217014c12948f7958e1524569487b9eaa2dc43d483a307fd21d643a854d193d080e135820290eb21ec2a4887491e3039459d48c185be3b02456c3b11e2d226e6f0889b01fe008c1d18e88913711dc44d8be490db05ac43584bd0baa32a2435c16b097d216675482508f8b05a42a487c48fdb29cc24887ec907729ec24887f4903729ec2448ab08c4f189c485430582da0c123e2cc1d0f89205e1c6840e8fef15cc64247b58f6a0a523f7c57d16591f8605882968f7f133c403433f82ba0cfa3d4c10916811e4e2bc86de8f1f177479747819aae09423b8c103000105be261816e8edf18a42d945178a2e15121d4c3a91f451aee6d38cf91b3917a62ba86ba8aa3007c1e8452782423c521f3c3ab07cd12c61d884b088b31f6c22c8474854f0eac1e84009854e0022258cb750fb6116622b845910690026258800908a6149c1d88b291e3e1f6c712860f0ba61dc43b78f148a4f12c40048d5507a2183c83442a7854e205c00444b18a4e00241538817096215442a6890a8a4f002415388170a4e12c42a8854d0f1e3d1449a4551854e12c448782a70a4e12c43c9849100120a9c40b8527137e206a258c009054e205c2a8854d0ab21f8425887810bd212444ff8a7b14ea2d5c2188a3b0faa295c1f68b731bd209642b385bb1bca056419a834712d51e0625885510a9a0024153881710b22bcc53d44b180120a9c40b85510a9a156429385930bce1fd475c87ef1f82133c25887810aee335c11081211c1d12c67e084cf0b02040c258898d06423eac3d447a18aee319a2a8c0090aa208141538527102e1efc4df87a109222a1453e8edf107225ba3d0c7ff0fee3b7c3d0883985fa2e223eacf5912bd1efe53b8ff30fe115463f080090a4e0a9c40b881b0aa226fc3df849114062a1453e83af1eea28f41f28ffd12be29623dfc7ff0fee1ee47ba83af07ca1efc4af8ffd0fa9206e4568a768fc30a9c0048527102e1f842a68169107224743c784f3036a206a41cc009054e205c3f0854d0a4e05a457987f5156229ec0778c108fc30a9c29387dd054e002440b89bf10751f763f08a65092e1f2a293c11f064a00243ee821b0a4e0f2c1dd452780121f74109821b023e0a9c40b85db0a4e39041be8df90a5a3e8c30088b52152133c41c854d0ab2289c50589ff174227ca41cc839141a280c5178ba113e920e62a88a771e822b4a293c009054e205c4358575118200243ee821b0426176c43585270c0222d417e82a7102e3b6c26784e511e221b441c85e71fb634bc1a589a890d70a9c004881710d623dc1c6837d0a5923de47b854d0ab22854505891b13fd23de47b8a0d142e280c48dc451091211a247bc551155a29dc54984931c3d21ae1538009102e0df443548f191e215342ac8e39145923c64788551146e2fb451748f19c722b4a435c0090fba086c2ed8ce306f614b23eec3250fba0194129823112511f761928009054e205c2ed886b0c0215d41be85310fba01844798898918323c44608a17140628dc5068a2f180227d2479c37b1fb920e641c854d0ab23afc7298a2c91e315342ac8a2d142a27cc5138c43141523062a88aad14ee29344dd8a9290db181c1868e43013d21ae004852f054e205c1be483b95e62b4a41ccaf3146e154456948178bb6144411a8fbd079a0f3c5e0903703d620d440b8598906b086c1098022902f0adc7d4898f1df51f466f087d08fbb047c41281528fb714c429a85d11f490f9e28883bd07cd1f4e5f48e2d08951f465f28ec48ccb01941928256854f0a9c004856f044204843328f1507ba14d23b7c0d301fe011c3b747b59eda0a5a3d3c4530d151dc6834852d0ba2145473c476f8a6a14bc1de869e854f0a9c004837d1bf2384a35dc5350752205a349c51517c90df628983d0854f00243318fef009614442b785db054e198c7f7804b07523f741be804b0a22176c1d9c21311690a9e153906908a60df482242a7879e0f02004c00907661a4c153843d17862c7463e84371ace03fa004c00907661a4c26489d31aa91a4e34982a7087a0eca349c6930d761544512855113fa0a9c1d988f51fe61ecc08f84371c8227c45048ffd143d1aee0048693157a28747a08a6a8d27155c004854913fe211c47b8557001215241d982a71fe61ed408f84371c8227cc41a8a0a885b38a481b43b38ee21dbc349855114261aec4e587dd00121e9c229886b0fb606cc55585dd1e3625fc17e87d116822c941d9842d1952139a216c2fd0bfa40cc21647d18cb63e1a3d3c6bb0ee21dbc34985510f4e284a3b7c6930bc21dc43b787d1160a1fb23e8c7710ede1aec3498551144a1e9e41c87dc8edf1f4c3d3886d0fba1dc457984971e9e1dbc0dc82a7118213c422984cf09a612143e884c51075230617e8319062e048c118891a90db1e9c3e9877115e6125c3ce834b0d211e9e3e987710d761e9a3e9c7dd0d76002443685fd05fa1f4a436c86d0fba1a4c2a887710d7620e464b88c112a921b63ee86930aa21dc435d883913591f7634985510ee20a9c2f3886d183a053c3ee87c58fb6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x132468346938d261e0a63bcfbf15291a4e3e081031996021474d877481bb15bc84880dd20d21a4a621cadb207a40a456a43e787ce2cc2616c56f1ec602bc5e0c3a900450f9e2fd85dd098a2ee203fc04300fd0a9e7aa83e7054d2ee65e48d54863b08d45dc831d0ac92ee611a85110bb62f045dc90a7106a0dec0a6852c982314b4297804b1169301644080f314fd300653c80f310f92fb645880f3101d2f262298b8b1a0d2ed62ea8301007a03fc23b431d82460c725d0c80f01d61e0a5c0c15d122d0a66180906e82ef05dc14c4b6b927a151c4994b5794aa0e6c543459b8b3607ba513c1ff0dc9099e133802293f730144fd445f808e087a1fac2ff07e9038e22f80e292271b742668d5490f3175445a45f58bea37bc06f448989123f620cbc197144e34b20cbc193032e34fa428c20b0505213e22786cc8fcb0e3459246a18d8e42ba0b7c7e510a2213c0b480090d42392c0b7485180121a840b48e4b12591f9600486a102d2392c3f286a102d221e23f2ce4b14e61f94496484f963a0394424c0091e09204e42482d48f2308d428d46a18d42204c37180090f222412409c6a10dc6241400488131e0a03cc520481390a23174409884f1f623c12350c0090d422d5c7258aeb072e23fc2f685e1079a24d2350c009122600247258f0515d603943504b5780121e42350c97320ea1a82489ce4b12262baa589c0e502ba0612501c32b05be30b24f1c2352045046608c8106931f0c843168a9c9043311c410498d857a3332101c519040521ee2ee8e968607065c66742038606080a0e5c04103951b6626286d9168105be55585f10bda124c2f08a25079a2af2084c4c908aa21ec084816f16ad244e1cd891292eb06d40c3497387360e5c503487f8c5a3dda0b4c5df038e177c0b485110bb639947d48601206e205a1f3c5db0bf611547aa8b8b07cd05a62ef8fef02d221fc7d482351f7a25d41ef81ef04a121fe2ef8fef02d208d47d48fbd079e25d41e081ef131d02e67f790a7046a3ef412980b903dd21260208a028bbf177c0048b13165203947828a008ff7132478f87608f6f114c73c4761899235522efc0090bda177c2f0887f126a1f9453d4273931a278a0b4c7b70fb61edc1e6890f04e600243b08169064232d43ee85931b9225cc2c2857f0ff51d863db832300ca047c4248cd921c62daa139c7b70fb62dc416f8b711fca00247748f5b04e60c840818d7d0ec12dc631688ca96470c8c5c047618ec2347a40bc3bd0756265a3dbc8170f6e0bac5b88b1388a60f441be83ab1411205e48780091742243c00485e7102e0c8c1be8b23104a14c23dbc7b716261edc5da8321214e09945964bb58f6e2f1c760901916621ee67ac87a88f6f32d42228cb5121e002476087b70f9e3f9c3dc4ba19c961f3a5b8cfbd05b216625b5d05f0a612d5e0848b3a969f2ed482a8cb2962715dc14d832104ca0dac589828f210d2cc6229811f200d2cb658d817707a12c8e0ea8b19823e054240bce4b1fb51f960798f048e2302e414d410982ee0422094c81718f9047608e81288c6b18d438841a7834e027a244c4890fc9280e372828b013609da3e5cf9106891ee63dc87cb0922280a3fdc4910ff52c1631487868f9f1f3c50384910f792bbe316878695a7130c25d437f86fe2312565c7d707da1f02462c1f511892b1e51f83ed14fd2b0e0728b34957f03042234ab9813a0dc2556ca6707362912553c04505a92a961608f5c952708f418b4751847a0c720b7c7511ace05ba53ec4e31bc51f6e1d887da945f28bc7614a5392da2b22506ca0d14a529de538848b155129d6363837f0a3529be7e28a6b8082301252cc5851ffd28a65148a59037a21ba52cc7ab145220f252bca3113ee0fb45074a4d80e60a1247bc7f90ffa1604400412d91ee1dd2093c12d024e3242524c443179126ee53f89bb12e125ce4b98b5716d524862a385a48b37026c2cd41ef856e0bc20a7c14f03de24824b9ca8512e62a0251ec6290c3a187c2be84cf136213fa51dca830b022a1a372c6e5052928be5178a71072a0e645254a2f872e0e6451f454d8a9a38d24edc4bb13b61302514c1b50366273a4fec5470ff923de3f181b90f551fa63f489fc8f0f17ec3c347e98ab2155c3f4454d91ee15342a98abc944f066c6ae4a219cce3e4c2b347e589221f9250bce231001285666087fc941b0e6c54149a184ba20c2096ccc3026604b467e445d93421174011477b8ef622c424787829417007c1e24a0988ea183c29949ff8c560db2093c127193527f63fe85550fd5272e2888c070c0214b2471c9cb11c527ee266842893eb364c0988d3493e701241e249f19aea338413f8d8493b710541ff409d813602740ec49cb9d7e272a4ebc0a9039127362ba86de939728a451b49bb84ba22c22ddc4690b761482471c8e3146526be08f8e40932f1a7c7ee8c6c931b2b4c6ed88c8931731f45df895e8f0315cc17182350f020a6a4b7ccb9197a16524b5c9e9163203ec07e869e92b3039459446e38012392a10ec9e9076e1b8c10e8e888d2f1b7434b8c7c84cf008417188d50ae6099a3dcc7cb0f71255e1c68e6a91231d0c408ca990de9203676b880d10212106051889086fb14441be4457898e21021d4c51307510a6622b8c82819f180414d80cf05312246019889082cb065c0b24943872a102a2b0c0190ac1) (ReplayFast.packedGroup 6 0x712181d09919c104be0978d34838b039401985c31b263b8c7ea830b05e638f2095c12b21aa1faa095c54913f900ce406812b088e07141818d9107a6363c1ba8465007222542128ce1006610241ce865f0c9a13741d6c3e119550c0e09581c51eaa10020e2c12b101a2c42095cbe3025639bc21086de825f18546a9412b9cde04ac07d80fd099a0eb409785f71bf216ac28b412f901a2f845f18e54825713344068be117c639bc0b083ad1ca900e64068be3024a04bc6b0812b1956364c4fa81a100720c0c0ef8e2f1faa1a9c0e28f12860704ac65589f51b2604dc689812501a6339a01cc12f1ac217d427c8d95086213a43c38d87025632ac01c8ce1014601346c6831713560a8c1814787825e35840958cab13ea068440685f508622f3c0978d6109f23654274812b195600e467080a3009a363418b89ab197e0c0e4cc8ad31c3a354c1818d908beb04bc6b0812b195627d40d08125101a0762095c12502c204bc6b0812b09f617d423e803b0f5917d61f0812b1b26049483e8d130f0e12642fc8cca825704940b0812f1ac204ac689907d007617d43d647d3857636123d6c10301fe036423a45f58c12076c08185f50fbe1f4a095cd93025e35840958e0b1a690b7616e89fe807304bc6b080391956364c4fa81370f5a344a01cc12f1ac204946ab803912fa10c46c985f50206382c689812b1a691f76004855c8f5b010470c41358fba2852097c12f0f5a344c09a8d928f5b25d465581250f5927866c38d611b1a0dac5a949999332364a097cd93025e34d24ccc1371a260bf44a749758272364a411c17f104606ea4b5c3d91b2d24ce1ed8d96918f2fe403c827904fa35d443ecad91b09203606090568ff72d745ad8610863b0c8418e47d18012336a2f4c5931b910ea61d488350bd11e1e4068c548ea7086465281c70aa217a222cc34b191108a611489e11456266443e875314f2116455781b90fa224ca1b2c1b906ca2a9475d4459926611643c38753180221f453c8a2b13323c9c56686c105e62e1c46d47d1915e1dda3a9c7531f1a1f423a9cabb08b21d4c3c38acd0d82404c67147538452278443e8aaf037228ac4cc84590fa2101c56a82790ea638c41a6834f06ca2c3c17e8159159a0d0c7848a970a0a096401780a70ad2162c25247f38c3213c23e8c7d1155e08a44f0887d03722b54515899909e2133c2698f87152a131472b47d1959a1fec56a84590f0e2b442c08a4f14420fb43ea8a9488b324cc463822913c221f422c8c011e7e21f411489e1145626640d98f8f0fe511664b58abb1f1a231c499822913c211641628ad112d62aec833856f1ec61f44834887d149e021c039800117ca061c0d987f28fa315bc834822913c221f407280eb166a1fcc52787d100e62abc0dc897492d724cc818878d86120c3c2de870781ca1f9429244599266231c11489e110fa116455d90310f19116622c8a4f099a24cc2ba83b71f2a25ac102821b0e0e3a224b5c459149e24cc463822913c221f44b589e90fe603944844459918e08a44f0887d080e0a248188abb06ca06e455784c908b125d6623838d12e922ae12c88aa99c728ac5c1899898ef0fb47da4a2b94562b52637c35f0b4d1b3e76f820506c21b3c1608259216d28ae63b8932932b16dc7d047878f0e08a44f0899513320d2c56a47878c5215cc6a5878714f217742648c6f1266266443e857d212605640ae8a951d4e133c3108ad48f0f10f4515887d08ca24cc0798f3b13321e1c5a68cd107a11e1e2fe80f30c5215cc3c3825f152a293c1ca8d1c98ef21f4114896f13c12e568278610932b15cc2fe8233087a10dc53c8a2b149e0e5420583e5159a257c63b429784d20a5a4bacf65030d0f9e0758974845308a44cc8b9512660f9c4638a4f05ea21f41858c4701ca1f9460043e78452266449982f510fa0f9c19190770fe50f9e499822913320bd443e830b180203ac3f9899505be0f9a657c32120bd2e564998229133221f417a8f27122629e246dc8db0ad108a65c18f5b04d609e480e822905fa2c3c2fe835d06420c5c36085931876370454e82df0c0e0dac6da82a319c623ac6768b95047a029c6e48dc3195e0b2c74e89a499c706b40ac8071030621f2667ca5b14860e545074b6b96d624aa49ac6e3126a17843b140cd80320332666c0c702cb128c0b24cc797da222a661d017100133060b78205146f37742f64a359f5e28d43718a36997b17ec48e895e925314444948168996731f43e74a178bda392c2f08a2c8913122450b4c9f81623db264dca2b1472162451841bd942606f44d64aa780962a9a629c00918a5324e0f9821e991316047da8621094632e2642c5c9069132062e58cd6924315fc490471b84161c6a3dac62d0bb61ed25fdc78304ba1e8a5d5c235063d282e27084c31d45247620a90349007342c4438803175604d46494803910e200c64447e1802e282a3dac5751bcd0bee17d891c8f1343243c1469f898e104c5fd437388ea0eac5f242779fba008c45a8b6901c509362e887891bc108c63f087b480c308641d7857705be08c47e78299049a0fd4030423198d201f439985db045a08c464082770d3e0bf45c9837291f70f2c5f243e791f62f1c1f34c8384b23f42640c733045209da5e0c4c90fa237841d5847481c70c04071406180c22f0222cc8c7149e311c1c6845898f7)) (q (ReplayFast.packedGroup 6 0xc46c8880d02023384211844681b302040838d350016344c06280311b2210ac0c8806f007203645cc412f901a0a7404f410d9b320ac46c641078006041c65580771b2d041e04880311b220204215800b1a26364c2758107199a354a083c03f00060f4c04084cf00622f845f181a501b60dec0118939090242042b040039b2602440408191007213ac00181c301b3029418140038cfe194484c800b1a2602040c8809109d603646558ce113aa0f8c001884281b300a40d48ee5078d02460058d1302fe0c0a040c1ad0016344c6ca8d930122020465580290352190c752848301b102060d68d9500160f840408d8f090601d60058d131b26119c0d680311b2200e469a8151018a355c03a8ce08123364c0058933195602040838d8e81130d7404c4081821a058203ac4090da90156203840912fa3382019c04d07ae02a472d80c2806320340188ce108321d2c040403187ca00cc0188d951956364c02a8ae11aa50156051800b1a2605f426f8bbf1b1d00ce1f08e1b0016344c6c98be317c2203401984131b1e119c20b84070072116c02a8d9500ea11342748dfd0db63582018ccab014600c203ac00b1b26396421b85f3160e3f5202ac4a10016344c01c8483096a34d46a98193127500ce1c18e1d0892111c70a8b04806336446c98cab00623d640058d13005200e44068be117c6101c20c84150826105c6708d8f07ae015c01986430c8a05fc0be86a91d4a19446b08d5318423cb40ee8d35053a0d741b484b31b0e363419888c7033a0d5c30c8d98806313a46c9800b1a2632ac014803900aa192432c8bbf173a363a001cd97000632ac03a8252800709e4038800b101a0f8c01f8161006227c412782b301120bc40ea8d61000615847e14089856610dc2d78201077e1b1c48d403187c6058401885f9007e365c13c82471b0e09f46c28c930a561dbc6cc85a10012220a018c2790062091c0488d86806313a413c80710016344c01c880d13e2093c5e785ad013243040e7835d080e00c46b0407580ea01de1ed8d9280eb002c689802f17c6012c0448cab07c6091c6c380751b320a942d0890d146a09e413e89b11b0a324c7dc8009109501d60448cab048e361c053800b1a2600bc03b864f00ea09e4048c27d10f901de0448cab048e0f8c03b80910432361c406812f1e5a2782097c2bb16fe3612048c3e300961abc40683e30122002c58d4091883e111c26483be80ef08940448cab048e361c053816107c608140058d13005e354c063807704f2084403a8657027a18cc2cf82cf01220a7c0b18d850662414c0d540778016344c11280891956091c6c380a702c20f8c102802f17c22f8c0978407083e108403b8e61027b002c689802f1aa6031c01c86530cce03d432a8641101a113427489271ac217340a08edf032e058a097c16107c6012c40686a1088e084c5e086c88113002c689802f0072203402980a30066137434384070c8a192413c8e710c823be46c380891aa63a04232815b025e2df42d681ef17d206241ae81d103823582044cd8704f2012c04488f9025f14a42a28df8811300e440685ad056e07bc5f48f2d06ba13a40448d60821b120c0a84101831a002c68980a5007220340dd88230cd613a43288e83080e10246c783e3088d03660dd8d3480b7002c7008d12809f00242af400b809e34d4069805b00162f845f1810d18fa120408080d8821b016c005838516ea334206cc92f04a5013e005805b009e03645ba810301ae38f2083c3d51b2d013e02d8d8f1b26002c02783d7020d013e085805b0016013c6a9810d025e041e0838caa825f358402d8d8f1b26002c274803900a6030c0aa86490c82249c1ac8ce0821b013c6a98d93001613a401c86150ce607dc3308649093611940868cab028e040a086c03909ba4394670404f809e04346ca819b025e253c02d82a11eaa040c0a38cab0016075419884a1033e00e44068be117c613f4796829d027a0ccc67084dd0146190c5ef8d91070624741ff413d853a002c27480390082011c6708d7500d21374051864305223b9c2178b910fa63662097c10d1b2a066c6c9805b1b1e002c01c8d61020e32ac6f680c2820f00ec63e8106821b042c02d800b01c22dd4081810d02aa00ec083410d89f2002a061c02d0351016e061847300b6438a061c10d19560f7c024880d00ce04f402d90e300162f845f180c32156108427b410da132338402d804900722f845f1805321c611c406184071e9218d413c86bf04a5030e1ee8049001620345f188f91d62112202dc30301a634d406a8d530072016c1e983df0d5632aa02dc0d31a6a03546a981930186364c00584e9007204344ef81f70d0219244938d611c2232ac49984dc80671374051888e8017002c406803308320a2a019c1c50066016c65580650205016e0e283d319c200e426e86431d4a016c06980d5025d016e0198ecf1215002e6c9800b19c200cc02d80d321c9002e6cb803300b6040421281c51956363c6c8837507a600e442084dd014610243218bf91c1219bc13c851d0a3e35d402381e1192635846c2817b04fa002c6a98d871b3206945be405b9b2210946c781c507a6365c02d80410076011c6708cab1aea147c2bd405b80b60f840e2405b9a6a10946c781c507a600cc01c8cab005a016c3218ea50c2a3c0c6a9405b995600e402d442587ba) (ReplayFast.packedGroup 6 0x110c04080c70fee021467980210272374a080c003018a043c03b8437018e02040838629021a046c0808c908237329c0728179024e3cc4651410f886e031c04081070006031403b810f01ca04cc0938d731e6204346a880eb0721043e03b810f1a1e031c06286290201043e21b80c70102041c00183f10c5204e445084c90206349a086c88110ce0fb4429410795961fe2080c083020502062b7800300120fc406380810466040a040c437087a020458e89c8810310f400480c70be200246fc808081b31f5c52d848f141d031e2b780c70a5a10dc31480c500ee13fc264843d0006209458f40c7887a0df2001c43d018a10dc03b856f0bb618a4001852f1fd6172c2e9803f1132020e26484fe800715bc314843d048e3d8c10c8f07086e020c06382490bf2100411e807701b205447988003031e04040048da31b6633ac5e5810e82033cc4440886710a60fb41a38d591b3e36fc19a883081b310f431480c500ee13fc2648437104a0df470940c7887a29240b08fea818b15bc21b85db0c5213d45ca40b985fa1f2a047c1450b122502040ce4b196501de2ed856f160a18a421b84fb172900863e090bf0ee9005e17e8345011e01dc0108017098e02042b884290b623bdc0219015170501de0408017004201dc05e408181020e9c1dc8fc91c8e32a418280230b1e09b45c140819706005c1828c2d017210cc34f83c506820e0404040b983f20064025803f0e51024625b8915161d02060108605172501de25b83fb122a3f2a010c0c5017201dc00b85fb098e15c40488021122a02040f98f068173005c0488077098e008418380b8818b01dc00b84c70122008425b8e47017315c42198a6d1da210a2048c4c70bf6228203bc091098e01dc16d886d0b1d01de00b857100ee131c04885b30172163c15e824f04a23bdc214832504c102e60b5872d10d5024603b85fb098e15c425b84b501033214308407780ee0204047c4b5096d020600b8077098e15c41fd80811e0e09b4272858e810317ec7b889da80ef15c426385fb0c22171c263886b08762f3c39585710b65005e00b8571098e17ec03b861110da022c2e4834280ef01dc5c1407b80be05da03bc017098e181403b886d00f609a404f4017810215c426385fb096a023c00b8610811f17241a2401785c6005c1fd857111aa0a6c85d807d04d6008a00bc3fb003a005c415408b84d2163a040c4b7098e118c25c85c708c201dc03e826680ef131c43685710bf61c9414b858e80eb332c3b8405b8bb61e8202bc6e3127d0156371879480731744294847a8043008400d821e806b141c5b54031807200d401888a90be6299402a8e2b038e29a43038a5f1f9a298a02ac0350be62994193803914c229a42c285e8807329a401a8055137200e41a589690be60bf43848a65068629846418a6280ab38bc01a4039920e00d401c832706c2187416085b90bc60c245308205214d00e601a8031115215f42ce885f14c900c601a80311c5e26e2018ca63006a17cc018825d06ba09e453282c50066299c19389071dbe21447e8820514be02e45304033858a00242d44031806a00e4532885712d200cc01887c2807317cc01aca670dc629a2019c27906523d7a018c1b31d15002e04d82b70411000e0198cab006a363c4b580351b1e000c6b080311b22002c689880d1b262c942338039080e10246708447080e17e45028c9f02dd00e601c800b006a2c946898d8f1b26119c3d7803302a6046c3bc80311b2201546ca842b06ea32ac014839d0d6619bc1f98435094205c46a94055806a363c0198cab0016344c01c848308fe054c6c9847908ce0f5c3d74035806632ac4068d97006a34d48398ce100ee002c6898033195600e426e86431d4a3a446c640359bf2002c6898033195600a40018d61006236440378039101a068424181671b2a0a742158d8d033a1a345be8d8701563d4a019c3e1000635840058be117c600cc6fc803f02c20dec0a0803507821abc210837d0a8a3d8c22e90a9034638142e640359cb22c7435340339b260f840018d610062002c68980391b1e119c0198d350282382c6ab8e8d12be33843b48f3102fa354a019c00b1a26364c6c78467006236441ba803507c2000c6b0880d1b2e381c1ea803319c210241ce86b31d4a30846ca81a30df60b742e6403392fa39ac0048a048007015c0188d910006363c040842b032201bc0058d131b2600cc655805b1aa60154250808b1e6201d2045c0311b2201bc0018d8f010210ac0c8805700660eb202acd930062364404080031b1e01bc215819100ae00cc655837509b61b145e9805507e5016e0638179094619a433c8c1280af022c001805b1956015c6558d8f010206b40058d130072364c0ab84eb08ce0f5c3d88e8d0f5d015e0058d130006363c01a808100720f4c02b86490cb2364c2758b9a80b70f8402d8d350016344c04780c71aa60694097408f80b634d40488d87021a00c46c880810856002c6898b7d17b606942748d5302f2059202dc08f053a00c46c880031b1e0dd40058d13006a02040c8806f007203140dd86cb00b632ac0808ce101b202446c340d983c6091c6ba81e71b0a0a3413840918546363202dc1f70c92016a001c00b1a26041c69a81bb03ee19240018e011955000e0838d350016344c0dd89df0d02024401c80d9011619c4274800307a6))) (q (q (ReplayFast.packedGroup 6 0x3fa118cb25013b0274479420d86f6008a04ec2ff05fa01f203dc2ff05fa01ec03ec09d08a615e403e820d008e0b5204ec01b08a600f43078aa70f6e2c94309881280f70bfc03d84c918f62ed203dc07b013a15cc2e787932005027604e85cf00f61e4c17e81db1c06325c65b8bd90461027616f88cb00f701ec4798c7c80f73f74304860705fe0bf42e785dd1a0e08cc1b4807b013a32dc11842338c120bfc68381da845f09243a842259aae1c44033421f87462c9210ecec71129086e1ee821a825b28a4096421b99b2040c239830102062cb4109c121175508463f481a28413332c187420196922d2c30841fd9742222a070c0e1007a3d2c23b419584b20cfa022c3bf078a01140ca41f780aa16540de405180a219d20ebc1d71acd063e102818e83e70bf411741ef8b2a043a0f3c7f306c5078e095803501d621d47c48876825704ac3f887e703c3154c11441dd80961afa0ecc0ef1065075e00e805f0fc104760e6811c839f0a7c0f38bb0838b064421780b683830edc59a8dd1008e07020decfaf02d31e8c0b4879d18a60814004876502de015478280e51cb21e120b4c7a300aa07140de8168838b00242f685f10bc21e7c7c68f350f3212340d14177802e13340bb8b35076e29ba0e0c7ad08f906f610281bb801228da0d5c3611dbe0b0410290a5052906a6269862083473ebc3dd86e30f79067e6e88168833732044e64199963618240fe419786522c620c9c32513c5030e1eb80c2831f24a42ef418d864a0fd20c4c3230d2905e602b893c82cb307453b4161912a3f5209ec3d30ef503661408eba817b03ac7ce40af8c1217fc5dc4039840a0d92019c15300663ebc01c838d015e0edc05e80091c963c1442680f3140d02f64258f69140902be1c680af02d2084c0b485290a560bf42fe85db182102be05782fd0bfa28e4451884b13ee28c420783e514ae3da45028ae908aa133c6038617045102be17e8219038e05a406c8a388073054c057803305fa17f42ed803902c214c201ccfaf00660bf428085110a2a00e4471818902d237c451c8a310452228c4fb83450bc605647fe8a0f109601cc09e8ae5140900e628882fd00063fac102830f01ca418c05e803902ca1b8c06cca31171208a205ed043136102be0a9803305fa05e42888513031a005c7f580af01b232ec05e82450472207484740bd817a15d415785b2831b054c0bc85751f2a14d40c4c5110b26238c2898faf00660bf410c821b031206346da82390532008a0c6c23b124a008a0c4ca351ebe0c840c489b3058a228a0bccfa302a5058610d83b280673ebc0b0803302f106260048a1682f3256c42582f51a0a3f820b0c1610066256c17a884b1e4e0c2c5028ac3088900ce004816100660c7450b4033946a058c37189b5006622920b1c2190ea605a20b0c5f302c2058c7f541618be605840b1c2051dbe2574371895a82c317cc0018fef196a05841db816302cb28e450d884d1ec2281a0b1c163108e212c2f1876282c7058c4ad810f1ec225420b1c6e302b505860b48a3912b6212c0adc96f136505560798eff106608141c689d082a7054c2f9815a82a705544d681531c5e288a0adc1531445020e229862d163a020c5e18e19090905560aa8161144a28d417e834304b2287c3718fd102b6288a0b0c955144a0d2c47a82f514260d7418583630d2203940d681bd14460c9c58c87b282b71c2450e415582a62e3c51141538dc628920a8c3211539051e64183428283248c371901e827b186c26788070acd049e1058fb281630b7c5878321029a0db41b588eb0c5a02c40cf869503b1046e30785792159043e09380090236002407288d9021e20a4079803101be330208dcf0511b1043e08d8147021e261c6978ddf11b1043e2f9898502a2043c09e8893038e05044c0413d9c5e251c0a8813d130229644c4413d91b2043c08d813d0061054608d8031021e254c2a7898111b204f676c8c4b071a20cc077813c828f043c4a9820502a226140a385590a9e261c4c08ed91cc90546102811b021e3fbc4c085f3130e34bc4df4147840a26140a08981021e24a47328ed9130d05067558982827b38dc3cd412f899a087208dcfaf130e243c08d81279f5e261a08dc95309321e6c0878f8d02d208141be811b0c0631b47dd88d882370a9c64b8d0705fe07c41bb410f821e3ebc4c3811b0f36049c697805f099a0bfc6aa811f046e0c7a093c97f1f5e261c0eb8952823725fc7d7898712a6155c0cc410f821e261c2f98444821f254c4b0897f072e155c575410d8012428a080c0eb1e7d036600b840480ab3ebc02a40c79a022a5a02ac0550f2d03162b181448103222c4588cc7106501de29a852d0a2620d2001c56f0006176c5824003971e000c3148077018a020a001c077018a10f40638081020210dc08381031996000c06c810d021e2fcc563410f922e333c7858a5a81b3036444381391e6234342518cfe8007031c0408ccb020610dc0808107000610f40628077191e323440180d91e62128c64341018ade10dc7bc8081018e000c06280770c52040404181031996322a080c56f086e3de404080c7018a01dc31481010106040c6658d08820318a421b80c5087a031c04081010ade3de40878077026604e404181031a49043e3dd87f90f821f5c1ec8fbe820301dc2b784371ef204046b780031962) (ReplayFast.packedGroup 6 0x8cc0de8bfb207e093c0838fd10ad624dc11442338f060b1402a82330f82093c4558282849f15d43fc82051cca0ebc11481a30afe153c7ff42338f061fe410987d707da31041148233040a3ea41c6840a846701544558dd8844b01043e642138426200210bc35d0eea04b46658181115e07da109c055042e1ff410987eb0eea049c3c187f9044a15e411987cd19963bfc419851f1f9908ce112821700aa084c3f587fd0eea049c3c185fb06ba1e4c34b862e8463399c3df861a844b084c048421d9d5a399a109c21302d208743fc82fd1712087e0e38228843b084c0b482170ffa1e0c16282fd043a00845c38284843b085c3fe878300aa1dd410e898b02aa1f3210ec35d025a3a2a10bc21302d20d7400b87c1042e000c3f1821d0f061dd4010812d18c6061c0ac8ccb098a115468c84be843b1fdc10bc21302d2005c048c09100a9084e02a896f0ee902463e087eb01221f347b5877481231fac3fc850500821e24383830e80df01c4656406d9206207c039888a801b003403686e30eb501b6006806d0b6a1d8a036c06f00da15b2035cb01012101a610c80b0801b085c109806b0dc21c0c034822501d60032035c217043e089410e806b00d20cbc0c280e50331085e1198217044a08c454c86fc846701a40368ae7043a08c41198a990449091e7c28152844b084c37582170dd208742f98b370de9087e109806b00d21bac3818ae50e31085e11282170462087c57b873884632e3c10e4225842e01ac03782250df22bec3774225842e01ac03782311532085c109806b00de2bec38e4217848e1c3c1278247043a084c39382170c4a2a643a44217848e084c393824f00d608943a481b9042e1ddc39b4225843a0894136424f8df2091e10e822504ce09a4127826b048e1d04136c4c30dfe3d0a135cacf15321bb2127c269043a089413586f30eaa264c261824e84d709ac10e826d044a01ac034828b1326130c26286f100622b940a0428b844a01bc036874309862a445bb874c84db188c312874284d708741358623102109ae715821c84d3099c1098acf0e2d099e10e8225042601bc03684c71f36099c38f8b150e41099e2638225043a3e6c2bc8f431122131c10e82250af23d0c12386f3049f2a643a0424780de01b458a421d848e1bdc0358069030a03945a0821c848f1bdc109872300d601a439e8a990e8e06140728af7163a1cd210ec21d0e6908de20c8b62846717cc3a1423180821cfc4f68736843f0104018421384260cb410f422596d2315a10fc2250e9e176c37f821300d601bc577873d043e12ac39a84cf010508965508758843f1bdc0358069043b2b9438642139c5e1d7c109821d1c5e2bf439e421d9c5e1d1a109ce2f0425085e37f8c9c84271bdc386806b00d2085c3808ae50e6a061410988f0842f3d5c39a875f00de01b4155875d162a1d62109c38d00de01a40368b670e9e103c1db873083f7002466d8c53040a05bc575838d1cde00242f385ed0be2178477183cd0c4d07e62ee8fd5186505c60fc82fa806700cc47e415190a626dc0dc8a44813b0dec7bf407b97022382020c45300f608bc020807d02a205c402581fb0b96027434541fb82a201ec117804100fa05c422985dd079a0dfa0b8c895164a180c63683cd0cb505460b8807d008208bc10e807b08a617740a881fb18da0e1c46241fb8ec2076c0fd82490b06084c004812c83f72a4c04b415182e207ec2ff815083f701f4020822f00f6114c2ee8c6d06fe196c0fd4213987209241f841fb88a611ec304815082e3010410b807b0426033c03d878e819f0f3c19b407d80f6240403e83cf066e114c2ee854107ed01f62ee8d5507a2180c45f4041808201f448080ce80fb01f4020807b08a61774592847501fa183c30186e5117e07fc5f240cf80fa0104117807b08a61b1c1bd8be507a221ec1fb407d88a61b7473786cd0772091a020c0410dba08bc03d84530bba05c40fd8c6d019e2c6c10f860f00f9033e0fd807b02e208bc06741fb80821b7422985fb0c0611d4201801282e30f34020c17100822c740fd84cd0f0211120fdc453008211da0b8c17108a60104366417180f6010458e822f08a61774112857303f611ec59d860318da10b403e801b20a2411c3728171161e3a7a0fdc2250ae60104117821d00f61b1c11985fd03f62a9c11842338bba29d4636422580822c7422241fb88a6180430183f108f600fc1124041808215e42b9822f08a601ec30085dd03f62e341e1844483f708bc03d80410c02033e32d8c6c808308bc03d84530bba08cc0fd80190036010416a80cf1f0e146c2a0831e83f708bc03d84530bba08dc636824f04ce07ec3c84267849e01ec11b8c6d044a091c11782670a361e0463e8df504a1099e03d823718da093c28c83d0849f01ec11b85dd117d08de1238453046d091e03d837b07a20cdc22985dd0436389a119c233047b012404e42378c0611d2119cc7d024203fc020829b112a133455f423184660012117c8ad0aee419403d8c8118da144c2298c070aa2265a10ec07b08a61774763821d023e38ac194831b0bfe07ec683421d9d8e08720f7c1ef0281087610e8b1b08a600f404ec21b01fd01f628d88c50032289a03dc09d00f60bfc17e8453046201f408f8e6f064a42d423a860f045e204a119c57305c6089442c407d84620c0417f82fd00fa)) (q (ReplayFast.packedGroup 6 0x26e13c8053009a09f404d40b384fa300c06f409b9b5a2efc7ac80091b5202261ec89a50c961974028c55d0a6e2db42198592809b2b6480a402f8b3e14dc3ee401184f20222007c17f005e2e7c70086450ca239c4741800f009a10ac4a1810704fe0042026c00d001e0f4c05c80b3032205fc0528e010c9219040e184e90c8a19447418407173e00bc1bc86430d5a0b0c1b0868500a2013455f8db4809b13a407b83d3157d004670086450ca206440bf80a50c9219040e18e83173e00bc1bc800f1ce2190c354804d012a135421584d1128639a407c88cf02260d6c1b0400f801a02cc0c8817f014a38043248641038619143288e83213a192c32e863d1ce2190c5cf802f06f2191c04d80f501f2004400780cb019211a45788fab0812083c074836104fa0b0c2b58f5309aa3a3c111810881d306441bc8fab1d1e1aa4026896705062d6426a80e904ba0b44084c109022a17bc2af853c822b16d42f0855f0a7504262ad850f0be217942e040e985520d6a04dc19102fe029470086490c82070c04d80b9016619143288e83213a39c431f86430d522e7c01783790c8e013408983610d0a0424074827f05522d6476f84d506b503a64288283040e03a2084c40b022e0ab407b823f1b3503de69e83131b1503a607b801101d20e8207bc00d021203da089c00d014a05fc01782810586041c184811701d20bdc2058109872618c205cc19102fe38043248641213a2e7c0178379035a02e4160828104fa3b5413c8d7f15b21aea083c0f701f2032418440b9813600bc0bf819106f22e7c1b0835d04f2026405c40df86222e4a05cc17f1c0219143288e83080e1924320909d014a190c02680b9055a045c7ac8db8817305fc70086490c8242743218ea5214236241898d3a816700340c8817f1c0200bc1bc8647009a10bc0e280b90d59026e0c8817f173e00bc1bc80b3013502e61588360816709e4700817f0c92190484e82c306ba36c41b080990562371a04dc17f014a380432486410c8a19447418407213a190c02681171eb23712048c12b026a1f140b28547045101be44188810b022212010c0550ffa026c3e087f9100223dc2d3802107ca102c2068b151cce159c1c6827d0fd614044388782804301bc0108455098a2ba407084be8043026c3e0806f020e1034020802080ab026c3e080b10fc61fe405987eb0a0a200402a87d7020e330c2b68deb04b216dc57d8fa102b20cd41a3816880ab02cc3f5806f01221eac02a84c508aa0aac80d8782816701bc02087750f06026c3e087f90166142411489630cc502ce04d87f90ade02443d5862b00de327408387ef0acd026e03787f901221eac400809b0c56398c05987eb113a08a4284858903362fec2b440b38ff2015403780910f56026c73181bd05ea1dd408a87831dbe0aac17282050fae0654166409b8ffa23dc2d1809b00de1b74108409b80de13340e0406f8ff201bc04d8055199602c43e6830f040a1e242ba83af1cca068c7ea822917e6044c3eb87fd002e115c1e8406f80aa332c794809b0af202443d587f900de1fac16f829504b240242be908911ed01be04d840719961dd403780b10f9a1f8c02a86e70a3a0034419830f1e4e0dd401b85bf03d20be446f8487073d026e02a8ccb1e52015466587cd1066026c3c187c10f9a0e341cd8df10fd5026e3e0877504f201cc5b0807480df01bc12c809b0ff202cc3fe87f701bd02ce037825901361fe45488fd1043e1faa037c0910f56026c3e680b3040a02e43f582df059a0a4c03787c0817302443d58733013701543c1809b017209fc10440b98ff202e405987890ada15ac2808d7911ed037e54887ea8137026c05cc2050167082402a409b8f06332c0818075013602cc0438ee900360ffc688827b1a2d02ce66580b3083602e44e88788813701d43c1809b0166107420d82870ff23c943c440b38206332c0588d110f120ebc7ea8d248137040c6658693010e026c00c801b04e20ffc68a40b181be0554084810701621e0c01081291996040c34980750136021c05984010032345c688827104f63452094c0b10f06055408481070eea04a43e040b18082332c06f80910f5601542ca80b102d104260aa80910f5617ec26181f70ffa000c084878905562d1c21e8ccb02060efc5178b50821307dc3fe80030fd605543e087f91d9a1f3408484e11c8d07de40084c30bf61fe404887ab0c5a16040fb8b77043a1faa0fbc99b02aa00843ba805515ca06143e680e508aa3b120aac0df01221eac0aa8169016205540b485fd01221eac3da81f700aa1e24187415583ee165402a40df840a01540fb830e81730c3c02a409181be1fac05c80550eea02443e08f6b0449024604887fd086e05520fbc0e5163a332a0aac0b90082085a097c30f1a623aea06fc0b901221fdc3fe40b9842602e43e081070042103205cc05501221ff405c87eb0ae21dd40aa87cd02ee2cd407281f681731fe43c180550a0a082c3ba8f85061e14943e680e512ad024602a812f0fd6024405c8783024e1dd2048c12f012102e605c80e50ff204bc3f5859f1996037c108895718b902e609787eb04261fe42bc81f7124208a411a80b8825f08cc127812f03ee0154119824f0ff204bc18582f30b7a2004133cb870d6904be072812f1995093e11987f90426041c620821e84671fe41098783058a) (ReplayFast.packedGroup 6 0x23f205cca3112b615cc76f820505c639fc14a8229193602e206fc7f702a6037c4fb884b1ed603a60208a0481bf005c4ad88fd05ea01045028f271095029e053828105950146246805081bb3b7c4cf40db9322082c470404594da011206cc0d9061d032e2e98cd6819325040a0881f11da3c8c47040c1871a3da205cc259205102de01d8faf137902ce126809d842a080a02bc4cb1902016a01dc09d0076015c63e838d163a03943b185b90b6a0024725830b0a4224b204ec03b1f1a067c102803b00820024725809d146e223204ec0090076015c63e838d1c9606ec410890480af00ec02080091c96015c05b819f040a28dc0a0405780ae00ec02080090be2392c249809d079a02e204ec0570076002406540578076010422985dd001217c43b185e11c96232455881fb0926125c55e8a2d0fea067c7268b2903ea23ea028c493006100ee01d87630bc216e42da80090be2392c02b8a7b126a01440b18abc80af00242f88e4b079a07ac3e7403b813a0024725803b0ec6178402b8273001228dc10287630b720c2c2da85f11c9602cc0f589290fda1c142908467116502ce04e80090be2392c542849103d61ffa02bc09d00ae0024725803b0166376c47740b38012392c44640519a9a148201dc0b30012392c3b185e10be200ec41d83cd0f9d00ee0ea8323023e30a485a803b0232014412080bb178e027a04ec0db01be0bf406080090be2392c04e80c9086e03747c087ce81bf030421b80db013a002472580c10be21f5401280dd01be27e45198a071386257206fc48d14822a044b98f7c81bb000c0208c7d0d4205ba04ec0c1000600242f88e4b02a612345398b1d18fa10dc04e40db887a0302064c7630bc200242f88e4b145a28042468cdb14f6010446440c1801217c405980c1033e0814064849303760502064c0c101661d8c2f080090be2392c06d8ab1092e032206dc00901660304065c19f040a392c1e681bb11fd03263fa80dd145903060598041001217c43b185e11c9602dc24980b9079a23240fd8abc8173054c0fd88a4816f2aac0fd88bc816700242f887630bc2392c2f38fdb079a206a04dc5dd03ea077422f847881331474019400d801a02da04ac00d1d0d024e0068eec802b003400a408d801a18da044c00d1cb901fe0068e5e80230044619407794a2229c12e896480a709341b9847680a30ad41b5404f8986138443f404d95121db44e3404380e63baa014cf2714b500960128faf1545009648c8025117200a43e88a8e805321a40148a11031e3bfc52e8959031e0c3a012c02500822972014cfaf1546243c01487d9093212545518b8f151500a60148e37154500a6246849314ba2a2c0c68c7a804b3ebc434891901e62124551401180c62d22003c42b04f2133c00880290086009402780c1056e001c0298c331b8a027c31d81a51ad2356c1c586b1009a346c12980d30ee6011c67480ff024a1b5a027c27906420262012c42b04f200946dc804f19e201446928dcb00ee35b40138dab04f601fc6c040778856023404980950d6204cc7008d5f0c86192435486410966072419884d506ad014613c804f14d633c2027c279050209f46c08ad91b55009e0d086b6804b009c60d8c330b8a09e470d802516560a040598ad917a1009e00384cf009e3d6420b8bbf04f200941c184810cda036c0138d7719be0c4403b88c4809f386c13c8025000e14fc02785d5004e037c6bb404f8a7e001c3be404d862a1df2021c42f099e10ac368801104f200940218daf19ee09fc13e8d831b7a09146e34043899e0254049842f08561b4463a8383080a116c13c800703fe09d413c83311f862efc6e78dbd1b9a375c4d286430d520d52014c42f1a9210ac6a2805304f200a44bb804d1a7500a6046809504f2133c29b8543008600a46a38d37090a014402c86431d1e39cc02782bb1a7101461ec83890826350a027ce73057e1a9469c404384f233ec3b98cd302be34ec13e82811a722b64699402785763502008c01106ba001c215842f012a09e40138c751baa371c1c1804f090201446948089008633dc0078d71017e050c0d0831103be175c27e8f3d197a3d62044c00707062db424080511a52360c04482791b5e09fc0128cf681130c4c6c1853700a6366c0f282bf1d1e190c7008d71017e06845e7825080a331d413c80d30ee624bc67b8d83050209fc6de8daf03fe3f0a027c42f1b8e10ac6ea808d012a09e41e983dd1b9e00b402c86431d1e013c069813f0ee633dc0448d83050201446de4089974a3d5470d404f885e10ac6ea83831b8e0d7413c8d29009e010c67b800f1ae202fc0a181a103be10c41ff404f885e02341e983dd1b9e00b402c864b0cba375c6c1851f011236f4162804e811310bc6c1808d07a60f746e7802d00b2190c7478dc7012a014611f8e7d1b35009e008842f1a910046029842b04f200440138d3b1a8a01360268d3904fa09ec66980431a65009e00880530856009c13c8dc5009a35dc6bd8043808608da013c011000e10ac0138db900a236ac15d809b017e022204dc16701133f1c6e5405198ca0d7413c827d04f633c46c080b51932109c6e5835f1ada050c0d086b8804f09e40128089085e009c672400f8266003a013cdbb177e36dc1ec80270c9619747d5800900a23d62044c279058a026c0128bbf1eb233d467780090111)))) (q (q (q (ReplayFast.packedGroup 6 0x27c35e402f805a0674085859f01560a8c4d280930c961974017806500c601e2032c5db0bb2177424487c509aa2ab42af405d87ba002c60a8bad02860684013824b03be2ffc5f3835d01a101261ee83d3001602a40248c1518b204e402e8c3f1c2e192a024c00b0092306c63989a50c96385c62240498016177427581390186152c01881410c9203cc320806500922d141af8b4c8093177409f810280230244002859f0016303c0088ba7009230cc1ee8c2f0186192c3198689185501260198011012218342ed86050bb2177461984ff07ae07e461780e902ad004600280911d6e045c619801100660f6c0244011834202fc21e81df02760042048c5c7090a0244581800b15ea00142ec85dd0c16018c57180d3020a2e9456f829b15da0a043bf813d0189024657c813f10b62c0a03cc079029204fc5b240799672050c59940658322275a025c03b13d500ae01d8020801300247104005800a0f34025800b0056028c0328af5014e09442ed85d900122b142d085971619019601580050146012c00585db0bb217740328c1b178a305428f8251079a002456283cb00f2199404840798bb20024114800b0bb615344c68585184d0196025800b04a200141e68079000a0f4c02580a300ca00ac2ed85d9006a30d400480b50b420a945628dfb0416041a05ac02b001217642ed8079000a012c00585dd0b8e02d408682b90cca29f4048410d8bb2176c562800b0c160a548168c9517ad02d601585d901aa02d2083d011179903562a381e0816b00ac2ec85db186a00d403c80a3016a035464a8c6081ab119c2ca40b58056012c00585d90bb6095c03c80050b92177405a82b9001219941898991012204741a2843f026204e47968b64816b176c2e485d9007604aa03cc04b014600ac5e88c590a3e01e405a85a1192a31d205ac5db0bb2002456240a387ba001601585db0bb2028c00240a795da147c57f4079809601e2015c02b0147012c005823504a1016651d8a7e80a300cc2ee8051164d012630686050c1600cc08381150092018c3fd402b80b2012c5848c731bf2041c2c9800b1612308c5ea8c4d18f231fc055802b054606742178092813f002c05580a3164101e6005825080b3012c0058df900ca317c5848c2317aa02ac04f80bf0b9a277427c844b07a6101c02c86450ca218fc03c8b2f16de31ac1ba839d00161834302860b18e6119c3fd81cb1c0605241b6409f8016308c584804b17aa02ac6fc8c5f00ca2eec04f864b0c66029c128409f80b2030c04f40a78016308c626835f0546172476982c7014e302413c8b2f057209bc05a81a7068901960328aff006e2bb2025c04b01aa0c9408640d58252035408c85dd0266040c5aa41338bb617641e681e28253035408c810d0252216c2e485dd04762e94069831e82531774094823b174a034c07a4129823a04e409b813116a22ccc59c823b167e04a42ed85c90bb217741e68091006a30d411484310a72291c5af85950736009c095c343132104a61e69024823b176c2ec83cd0255044e00585d9168a04dc004802081ab04641e9810d0016183430285dd0c1640e45848c2318e600b408987fb212e190c752811d174a034c06a8b7b172e04c430a411d8016308c09f8b7b04762fc40a4811c823300cc08c8b09024b041c04f411d8d062eea08cc11900660f641ea8b02823300cc57f810718b104360868c2f0097012c08ac5db0bba0f74357410d822a002c30685db0c0a17642ee860b181e2be461d82a5005a095461b81f10b420f646fd827908be0804619846721c2043208bc00b0c0a0db208ac00b192a0952083c3db21b1027e62c83d918e50196016802b1799002e005812300ca17245d5400b80ca1714005894a80cb027c2ed85d9022a041c0028065064217642ed81e30c1a18142ee860b0206080208ac107064230da083c03b013e041c2ec85930229041e04f81070b92416461a85db0bb200d42ee809103c63bc2083c03b013e176c2ec85c7020e153427182e10b36176c2ec8035000a17247108de305660ad45c183170d8609145eb8c51041625b2083cc37064a041a08ac6c118fd041e30686050c16041c3fd811380c631ca083c5dd02050196032811d0ac9027e04f82db12961724091831e81eb172418f40e980921aba04fc2b5047e0bb404f40c5887a00ca04fc5c9013e048c18c40b98696134c2538fa1035216e4062833881330d2c0d5403380660c9c2e1803280a713240294033807623f44258099147200cc0ad4099817228d451c80990b0228c204cca3112b6026477e8152806723f442580e9114600cc5028099048d00ce07488a311fa00cc4ad80f511fa00cc4ad80e91146212c08389f700e6044c52b840c822728c447e803312b60bd407488a3098a1154185904d01ca37ca083cf47166900ce01988fd017228d407488a3020e148a074ca3111fa212c089895b1e7603a2089ca3911fa02e451a81098b022e0c020818904b2332c46d410790323ad206fc1c70e66320c11440b9a03a23f406f800302a602e4451820b10963e141878a0501f3039418485bd201a3a3205cc0df017217f448f8a05000623f44258f69086e28ba06fc9b31432212c06f8a0f11ba28e207bc1b909e102e607b88a3017223f207bc8fd12b6026407ace4502a5037e47e80991096037c45181531f0a3e6450240df81be) (ReplayFast.packedGroup 6 0x4040488a4b161e010456081591fd229c2080c0171eb62762068c0d1002f24ac43b80171186034c3f58ecb0209034e0d98100802f005c003887701a62b22082c991159225bc43b40ed90ee03ac07340e99ed210f451740d99f4e3aea027c04f155221dc49580d90042038607588af1f39036600b80d183122762027c01713b23f9402784c30db20384587404f809e008443b8a7101da005c4ec82e702b23064505404f802e013c4ec401790ee034400b80d9036626bc3f540d99256034443b80d9004d005e17e8aa91256005c538900f20b21faa00bcaa912560d7443b84c50082230c0748ac5002e292c03983e70fd6063468340f59e4e29c2068c35d14a6264456480f515520b9c0ac80d081eb3c8c43b40f19b423b7a074cfad13b1039e2ca899081a70d7425080d313222b0441c8229008229c4079802903d61faa06cc87701ca03cc5a08a7081a7001c43b89d906960574068d0931255031e01d8a8281670bf42fe80b3180d02be5fe80b6812315e426580908003000405740c5800209da061c001179103060008b04816b000486340b1800224c2055c001116902a6000825e814f000481b40a380022e4a04fc0011715024e000836681230004633407d800207fa03cc00103e901ae00085d680cb051449583fd1521018e00085d110f1017e263800680bb3c4413d8fd680ab000458586be80a705747ef405187560ef47ee402d8b020512012c54f0065008e24a8032801f0d2c367400b84160f22003c0510076008c54f873b10ce01540058025000e290c4b7867d001e296c0798f691e4e3bfc7b58ca1071a00dc1c985bd0b72081454680151f521a7454d86c10d6a2dcc1548fab1e31003e011803b1536008c01d805d151a002c012886700aa01444b7897b153e00b4007858100a63eac45b405380a6027441c822880bb008c01d800b10ce01540288a9f005a049c03e88b6800f00b4003818d00bd001e01280510076008c54f886700aa002c52d8f691dfe017454681270a3e22dc2bc800680bb00ec011886700aa296c77f82051ed20e34007857508620df42994055805a003c01d9085122d0146016803b04c6245c0078003007600b41318a8d10ce063463d8a5b01e620cc026c3990189002e005802d001e00ec84289c6808b030478b402d805a00ec0078b8f016100fe1cc8032805b00943718023122e009400589c710ce03ac0d98f1b12f600a645790bc804f22bc0c04023971e003a008c0ad0111003e00885f3001d00460058045005a003c008856f0076219c013897b122e002c3fb88b7009a036407280f301d63d8c52d805520d200a48338a431bc2008c63181590221004601d891710ce002c007859f151a013471882a30022296c0798f6b025d004601d886700162a3454d804d05821414013897b122e004445b820b0e0e0362008c8671c62245c28281b9002209642b487f3004900be105878c80531fdc035856f02ee0edc59a80fd13f5009e01380291029009e01d802f10cd003e007803f004e25e400589c510ca00a60dc8f1b0049009e013800b0052011601d89c68053002c0078027128a20dc47282f50b2a3c9c07280eb005202da013c025004e205400788d71e4600fa013c00f007e01140288867104e009401388551e36165480781ad01ca065c3b5402786960104013880a80a3003c01f8045004a3cdc4318af3092601261e68032808b3ebc0dc80251e3600ec4bd403f8282002c007810f13822184017c96f004900b601d8a8880531e94197819880230d0c1a382f302b2031c184400f85fa00ec008800f1111009e0058bbd106d0046005803b002200a44e3401180760bf4008802715110046016803b0022009400582fd037238c41a7834d068a0d0c0ac825900521cec54d85810ad2060402685b50a16143407880e70592161c04a402d8076245c014c2fd004f0d1479883270631004601d8faf153d003e1938866801738bc01d800b122e219c007897b05ea0104014400f804a002c54d8917203a042454f400b8016407454f400b804a22dc48b800b151a2a6c18e822907d620e44bd400b84163abc76f8229103225ea003cfcd153500162a78559045100060078007064a00ec0038005001617642ee82491aae332c008824304c2182c005829b0c1a176c30285d90ff62cf45a28b510002147c14088c2802300142ee814b0205001e003800f87c20012003c005000e30bc01f8114800f30dc01983d51865001600380f5000a002c30586050e25001e24180070066024400285db0bba003c21b83bf0249003e0488007006604940138011000e0244002859f0016176c2ee83bf08460dec20389f314da0114873805116562d54698800f053a08ac5d94027800e00cc048800b18360f6c611401198e2001c019809107b631e2003c5c7090a001400583dd087a110400880910b3e001c60f8c5b18f2312405582a3134a192c31982d30d120d745db8143107d001e002859f01220044220843d0092001c84d8ba8800f00142cf80910022110421e800b0c1618142d9804902160f4c0ce805d005a009c60d80ab054637ec0038092804f0014005860b0c0a16cc21e8441002202442cf802f1776308c0a181a1004e077c604835d049603445f8402f812200b4002800b0c1618142d98433087a11041e98011005e2e8c0a180270496044c5fb8bdd051e)) (q (ReplayFast.packedGroup 6 0x31a434d8f1681a34074791815680c7010400381550216054c2288063203a000c0ab80b90281018e02b818f000e018c0aa407b82ae309409f406382f2042c002802d18ee034419a8de880af042c0738143005a051402b81570292018c0aa807b0696412430e4063800a0bf4031809d97120772031c2fd1902144404e8c07105e018a0a4c05702ae1a5c4d780e7005606a43e3802902a905160a18179000a051406f8156828b050c0bc810b0282049c0038c8106ba18bc1f4414381ce042c80e80030236055c0a08f2302a904d60e68005026a0554002810b0286055c0e6831d0075050e838834b0b722faa09ac02d20520772061c0c31aa9049e002804102a6134c228812702aa096c073412780821e2c0a9411b800a17f480e87f70216055c000850501ce2e0c12c811b000e302c0c780a911ba050208dd01d0fee00040028b8304b240240738157021615cc06081410372079a08cc18f02de059c0bb815101b103e67808b0e81eb406c00040f1831200aa076c15f037204da051c397006500ee80480008043063c1058190801b056474c4005800a010400640058042053c09a803b0292056c0028001024e0512002c15b014605fc09a8021029e00ec0a482c5001a001414482050fb500160ad80a302fe04d4010814f0076052416280330512311c2d48205071a3ea400240a382b60034266803b029204d4010814f028a049c7c58000807704d40068021029e056c01d84cd028a10dc0a181b91f3e036201dc14502b604d40bf80a3028601cc1f3803b00563b2c08c40a3801a000c0008145041603e4187400d8042053c0ad800d000e03d40a281c512de04640518029135e00aa051c0f1026a052c010815b029e3c9c17980ed040a0714006800702863c241b280a302b2046a078c14b0042053c0ad814501da3da47c28205071a00047f58fa90292069c7d5403b8042053c07a834b06c203c40a2400d8296003401d81350336051201dc0f50942068c228827902b600ec25488af0231066e010814f001a050c0ad81c503720362006c145001a07a400080f50042053c0a5800d026a066c1a5811905fa000c0a48e8b068a0564719861918dd07a609a820b01d9066e010814f026a03d41b18361177a06b416081490006000410583090b7228f209fc1c703b90296192802a801b05140f4811904f213a400640959d9600aa006c14b0042053c17e845101ea04fc0ad80ed038a3c9c7b485b9006e00341a7834d068a05644f68ae50eee12bc0528bae801b3c9c2dc8ca10cfa3da422888df06c20d8c736861d015a0a940d781b309ae003404a8677071e066a0f4c15b01ea00840a7834b02ba424c0a2403b82ba03d4010814f069604fc66484d909ae0cf419d81ed06c21a8c78d40178076005a0f2c03b1d25016601d8058800300ec00040e9807603a2032c03b00c9036e01d80da81bf00ec06f40c98076032203bc03b00ed01b601d806c83c300ec0fe406f807601ba0a8c03b02a101ee01d807a825b00ec096408f8076023a03ac03b00e9020601d808083bf00ec66341dd807608a20e9c03b1885073601d83fc839700ec5ab41c980762fb20e2c03b1809070601d882c837b00ec11341bb807628320d5c03b137506a601d8cca834f00ec36041a5807620220d1c03b1339068601d903c833f00ec385419d80761d120cdc03b093d066601d894c832f00ec4e74195807628fa0c8c03b114d063e01d890282ff00ec5284177807626da0b7c03b148905a601d872e82cf00ec4294165807621ba0b1c03b1105057e01d880e82b700ec4404157807623b20aac03b11c1054e01d8910829f00ec4f3414b807629fa0a4c03b15ad050e01d8ab2827f00ec3ab413d807622c209dc03b11a104e601d88ba826f00ec44f413580762332099c03b11a504c601d8ab4825f00ec4f7412b80762b72094c03b14a9049601d89a6824700ec55b411d80762a1a08cc03b133d045e01d8964822b00ec44b41138076268a088c03b12e1043601d8714821700ec4a04109807620f2083c03b1061041601d8884820300ec44540f580762b6a073c03b103d037601d885c804300ec0738a7f007600844cf88811e760512010c03b028a037458781590312008444080bd131e2aca076c03b14fe3bfc44040e78082037601d8145119a039c000820b1eb60372073c03b1eb605140738c050b2a267a073cf5b1f1a00ec44088cd133e29440398c47071a1ee45928b13000d02ae01d88d1119a1604469402d807625040168178812f025c7a681230ac9025e0738321045a08e4120809701da14c41d283b51fba02aa076c32120be0ba409189e481cf0c8417584450aea418409083a881c317f417e806a81a316041f68c4f1bc9024674c800680a712e4003404f872a00ca00bccc713760ff407989a11809000643b892b000229c4079804f01cd000649580d110ee00040278991002e27640488053000d024643b80911186013c7aa87a9071a104c6238a4a8123000400b88c113b10006027899112560004048802081a3008402780ec812341e443b400181a2013c4c8892b05ea000443b80f5009e244c3dc4001802e2764191809101c22cc400081cd06dd03865648ea11552053c27640d1802e21cc4ec4091823e005c4ec830d0f92074c474404f809e0344010892b10ee02440708aa88123001c2fe801713b2) (ReplayFast.packedGroup 6 0x1ec266804100aa000402980210127082c039809301ca1f942084093830a057409340558082040402a80658b2a0c2c08a82f30689015607280e3041a2c92029c023099a010403d84c900a62c3c0aa810f0126337405281b501d6028a029c15d19aa3b7c03640239f5e008a01ec0db0229008e58d8023112a047c07e837b064a0eea011cb1b047a31f401e81610056008c020845300ca03940808595022900f658d8895047a086c229803d00a5008e0118b1b18fa08f44e9805480472c6c011889500ab17f4061823c8047008c22980410bfa015458d8895047a06243328dff0f91008e58d84530046225401e821b047a014e0c6889a804717f422980f50282030c015802300a503d602085fd029604e40af80c30056008c7a840538282039c0858e3f099e134c25b805280cb056c07a80e7021606d471f8b43099e014c1f2806482b700040a08e45021d052e22980f48293064c01541458202187c2dc81450009050e08d815705d62dc2077c0e70236133c07b40d5820e03cc088409582823b840a94077a01e0252004ce2f0106069c19085931b92002400680770e6608645a740778002078c06a8142801300ac0d385931b9207740b88da5034201dc0e68ffd01de01ec78f8895000200241c6871a81df07340a581ab04ba03bc087810389163bc205ac0b5088a2c8c04140b58c5a1112051ce3b0126061a042c32d016a02140514083865a02d40428083014718b41b881ad0145020e196898f016a005c19087df0292069c2c98d210106040a0a4cf5b002e0c3c2ca8115063a036a05ac321010a13e41b54093816a0452042c32d002e0b0416f82e902920c840498101010a039c036828504b2061c0c281ad02b22fbc1a3833502a9024e19682df05d6024c16c80170b2a056c2cc8fbc82b7000473a8819022905461028833071a3ea4000839b0041052631684cb0292074478e414985b210e205ac073022d024e196802b0292024c05a82df05d60b0400b81a702b6052c09a85950b4e044a0a5c13d0202331408a40b583ba0b7c1758017096200940bc859502a1024e0a4832d05d6052c2c981a7012615d430084c91b9209143ed80b4812713240b580931b9105ae2e58e851879052e175832d034e164c0a5415b85be3d6a0a8cf5b0225052e00b81031a55052619682df05d60b0400081dd002e05240048e75006905260a48001029604cc84a812a829700043698ffb027505260858ffb02f1005e74a801703aa0cb40d44017865a3a540d488c103be0cac0a58149000a04d400b800305d600047fb8f73201105260a4814f029603cc0838e95035223040ef8005002e1a3c0ee8e45063a00020a7c10b01e604120a5ce95035223047ad41499d2a06a44608f5b1d2a06a4460815301ba05241608111029e05f40a5414f9d2a06a446081df209a00120a5c1df002e0a120a4ce951d8206a20a2c0010a0a14945f580da8287165408940a38236055c00680e7014601b40c380e5163a3f940d440a38236055c265887f0862020c01580e702a606a4019846b17e606042278159000d01d608d815700ea10c4051802b0106054c0d481030066348a051c4cb10fd01d60068b6100da063c08d81570286028c0bc80e7021610440c38e4f01ca07740a28b1d00e9051631681d505ae0522051c10101ce000c21b843d0002063c0518c46826b00b409a41438296000c000800d028605120a5c00d0286063c08d8157021606b4316810101ce05e472781dd188e0e3463e8149871a06f400089491895050e08d8157035a10dc0a182c107f1050e0bc802d0b4d046e0068101023605e45de800d0202046c0bc82c5028601b4142825902160d2c5c181548237003408d80030002050c0a2c06d031e10f4051841082870034080814302f200b47d54143886e046e0738141023605540a181451e1203940a481790216052c2698bfd0952213c0a9414b80be12dc02d805282930504073800d1f5a04020a2c0e7028200340808c63031d050e0ac811b024f2c3c0aa411b81ce05040dc8f1b021500ce247803281bf121c01940d18aaa00ca067c4a109cd032e2508400818312840ba40078976001a05cc4bd000d02862608006811f05ac003408989c2001a03fc16d000d01ee262800680c7130c003405b88b6001a02bc5fb000d012671780de801b01240bc811b009205e40aa800d0ae6001404781dd00ae001c060810b009205e480e800d0b1a162c0ab834b04f2067c0a08f1b06c206fc0d8808880af042c0248179203a055c1a580570282265405c4057809205e4020815308a2033c05480e70b22063a006c04902f240740ab80570002042c006800700b60554002834b0c3a399c2dc86210946412a02dc049023605e2006c005009205e480e815700ae0004085811b02aa0d2c733861d07ca0032024c0570002042c2cf805b000a00b402481dd01aa178c281807b046206f2006c6210b72133c006833a8093018c024407b8af21692031c10b00ae000400285551fcd016e002810b00ae016c0a080070002160473383ed031e15e47e68555086200ca02dc007024e042a02bc1c700ae042c00281dd01962e2202bc0630bf6055408580570006130c02d807b02f1015e02b818f045e054c0aa810b04f2067c0a080e708de00cc06881791e46055c1e681dd0bc6161472785870b4e0d441a9807f0142))) (q (q (ReplayFast.packedGroup 6 0x440138198807300cc0ab8279016e042479d80130331003e007811c806700e401e803b071a01140778033008600fc06f80011fd60814795801301e6011a019c0130065010e02280ef002610cc02380f300860462023c105020e00c417a805c807700ec01e4045828207942ca8013021d00f601c811d01ba054c4b78013022100e6008800d00720474088896f01b900e6008800d0ae600f402080d5020e00e41874041801a16540068573008100f6008800d0ae600f42ca80418132007a01ec10f0077000c0268000806b006400e4033822a04dc09c813301da3c6a018cedf01aa0c3a017c1e503dd00a679d8162804f06942ca402181a216ea00cc8191c5e40745c181a7000a0964034803a8023004402d8019000200740088027001a0024010802902ca00c417e8b0f1ed60d0c047808b02dd00a6006802900ee0372014c00d005239ec05b81a51de100a60028027001a00a405b89a9005e185c1e681dc805f133c27584b70eee05640504029801a03dc26784b70142056405e8b070055008600e8011004e0104010402780c602c2010c123025e041400f80f8802300742fe8b0f02b200840548041002204140978123003e3c22008c021003a2c3c0ac85fd0152009c00880dd11ba00c2008c021003a0bf41a18259003200040028b0f02b217f405490090b1a14142b683ef0b3e09e47198bfd09b218640ce836100220d8a013c0af032d008617e834304b22c3c0ac80190002001413c84ad025205dc804858b0b1a0034020816902ce00840ca8d1d030206141878037035e06dc252401d8012007400c80050002009c0ee8503124220e42bc81ca804f0bf400e801900020014282802704ce04ba013c2fd003a006400080050a0a009c1338104804f00740028019000214140068027023a007c4198eff005200fc1028148804f0bf4133401d803200040b1804b001a00240e080c701f220cc098803f086206ea00cc00d004e119400e87f70031009e002802f004e0412017c045000a0474013c839027d007600282fd0166027200cc11d0256001417e80b3028e0772009c2fd0012009c7ad82fd003a0064004801302be04dc0198035162e00ba01ac009003200747ad8013027a057c09d8003086e03a2019cf5b026e04f40af813b064a00ac0178ef1087a00ca017c1390efe39ea009c2fd003a006401780350006004a01ac16300963b2c484802a805f4164015802f032e034c0b2402f801200ac0178103016d00be096802b01b2403c06e401d803a0bf42cf8019000a00bc73a8001006a15f47de81a6806b239c46d402f8012009e82c81a8803b167c055801c8047013c6234021832a03cc0b3401f829e047200ec005003a07744739028803b002400c81c9027a0bf411a83f700560c3c778803302a210c43bf401b899e02e200cc0090036006431580e705d61f7c19583710352021455c81ad05de060200dc01b0032039c00e8141036a03c200ec009021605e400d81ad003218b400f801d099e01d430c8bf4803f018c044887f0105007676e815280370064073801b002e009a00dc00901ce006408581410036007401580951ea100760a0801d09e6133c02d8009021605e40a980df079a07742c28b790b4e00d4160832b029a0994110807f000d0076004815309de0624770401b9c1a050200cc00902ae046c267815301ce040417e801902f23eb41628e8b02820224719815902f63af41a34019a0b2002408d84cf02a6039c01581a9036640040c38141086e01b2009ce75000100267d780190026002408f801b076217ac6fb401b8012325c009801918fa225403d80cf012e2f1a004c01900120edc1d88013203a02d2004c01b08a60074004847b01fe184c29340098082004c1908f5f203a31f400284cd003e0f34004401f899a111200ec013203a006429a8c7d0032183c2ba8f1f0889006e00c801b003e2ca200dc01b1786004c22680bf1089006e8338018802700640098bc3003a011c00d80190026007400fc0470fb5006e833801b088a20141e8401d8032004c1de8b2480270064010801300462c7459a81db025a007c222856f0b0600748348996803f004c01080bb00cd007600c80230042007400f837d0189008e00c84530046035c10d89cb004600842a8402381fe004e01180fb0025008e010801906fa2c9402887a6802700647c6802300ae032c0094023803200841be845300d60bfc63d802100320df422980e501c2205c5048205061e0322010c01916523c7c301802101f60f2c4cb402180322ca407f812101ae3c543ed4019804618247158023099a01ec26486030082114c000805505fe01e4010802f031a006404380cd0146076c0ac815d182e0d1401e402180aa007400c800508a6008c301809f03ba0104266808700f201f4000807b17060304017805300420c8460687df034d015601180410c06114c04d8023099a0104000807b099201540ac802f00ca024c17e80a3192e029465490ca814b007c3db83dd03ad028e015812d03060604075806c8127114c0b98ef480cb180c3048065018212cc65780a680cb06245c181f3157209c202ac023099a010402a8c310ece2c92017c041005d0156020800100aa0194017c0e7005e057a032c041004601ec266800100a60084049810100ca01040728ec903c101560008055014600bc07340a38046) (ReplayFast.packedGroup 4 0x236c2de80370ace0dd431c80150cf61a745c885b915ca340c30d401b8c3a16e4793400f800a0414083806f02ce0d2c65c84591f6a18840ac805f07ca006a005c11d0006002a003c003000e0474005c00f022202dc06e896f02a5001e0018005000e16040058011021a041c0aa8f2701aa3bfc7b4867d05ee236c01b8393011a169c34c81ce8023000c007c01d0025002e00180070016042479d8156801700142c0834b16e63ed463b86210b720f94267904b02b20242003c005025e0414003812521be04cc79d800c800f04bc00e8133058a01cc526825905fa0d247b3810a8007009c001800701de0502003c003004e00cc003800b066200bc2ca8081003e3c8c023400b800e004c019800f0221001e0198011000e002c007cf69020d002e0208026800f004400580268007009c0038153000604f4008800b801e0442001c00702a6000c00080330015001e0138033000e042c01c81550696003408580030286133c0a24039801a004a003c033000e3da40824007804e00e419884e90066167c1a581d91972056400380f3008e00ea003c46d1a3a113c2db8063170a001a01dc2f51e363c4465c8fd7015a062c14f82cf093a070a01cc003000200cc7b483c9020e082c0088080804f00e40cc802702ad00e60088012806700cc0ab8039026e)) (q (ReplayFast.packedGroup 3 0x44185401580160cc40018f3b02be1654008cedf01ca082c83a80110001002e00180070656005400d800100160f340ee8eaf040a280a005c001000e167c00580d100b2168a00dc0610005005627482f5000e167c185907f0889004618e800f800e167c0ee81a703a600945bc4007800e40740014007800e00d4009400782f2044c01480c68007000c0038179001e000c00381c10b2a0074089400f8006001c0bc81c10b2a004c089400b81be00fc0104007804e000c003800b0022003c016810b02aa0d2c31084cf0235003e002800f0036160400a401b9e76049200ac0f3061e006c1a5834d021a3c9c7b4867d1942) (q (ReplayFast.packedGroup 2 0xc4805820504b20a4c1668071195a045a008c0030032004a007c279002600c40058011021e0444083800f022e436c01181ad036a1f24015400f8016036c1028279075e15d4732800e8023000c00b830b05e63fc4041400b85ea002c1858003002e0792005c00b03521652005c015001604f417a83310006) (ReplayFast.packedGroup 1 0x6170c0004003864e00060048001000e167c0018101002604d2001c00d0003000c007800b002204540038111000a0b7c0248001024a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29718 : (runProg 6 (evenMask 217) (s29718,get4 s29718 0) p29718).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z516 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3043 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4009 := (m.poolC true [11, 41] [2] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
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
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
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
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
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
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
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
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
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
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h64 h69 h78 h84 h90 h91 h94 h95 h99 h104 h107 h108 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u27 := (R u91 Z1341 91)
  have u35 := (R u99 Z1765 99)
  have u103 := (R u104 (R u99 (R u71 Z2010 71) 99) 104)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u107 (R u91 Z3060 91) 107) 121)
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
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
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
  have good : Claims4 f s29718 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4903 u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z856 65),(R Z5668 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R (R Z1921 u69 69) u103 103) u117 117),Z6472,(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117)⟩,(R u126 Z3197 126)⟩,⟨⟨(R (R Z295 u69 69) u78 78),(R (R Z5052 u78 78) u117 117),(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,⟨Z1088,(R (R Z5785 u117 117) u127 127),Z1088,Z1088⟩,⟨(R u107 (R u99 Z2230 99) 107),(R Z6712 u116 116),(R u107 (R u99 Z2230 99) 107),(R u107 (R u99 Z2230 99) 107)⟩,Z3471⟩,⟨⟨(R Z488 u78 78),(R (R Z5369 u90 90) u117 117),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z6008,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2507,Z7054,Z2507,Z2507⟩,Z4247⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5567,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u65 Z1695 65),Z6236,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2827,(R Z7553 u108 108),Z2827,Z2827⟩,Z4779⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4951 u78 78) u90 90) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z917,Z5695,Z917,Z917⟩,⟨(R u104 Z1962 104),Z6524,(R u104 Z1962 104),(R u104 Z1962 104)⟩,(R (R (R Z3235 u61 61) u64 64) u191 191)⟩,⟨⟨Z334,Z5248,Z334,Z334⟩,⟨(R u7 Z1135 7),(R Z5836 u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2295,(R Z6775 u108 108),Z2295,Z2295⟩,Z3546⟩,⟨⟨(R u107 (R u91 Z535 91) 107),(R Z5401 u90 90),(R u107 (R u91 Z535 91) 107),(R u107 (R u91 Z535 91) 107)⟩,⟨(R u91 (R u84 Z1425 84) 91),Z6058,(R u91 (R u84 Z1425 84) 91),(R u91 (R u84 Z1425 84) 91)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z7136 u28 28),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,Z4459⟩,⟨⟨(R u71 Z736 71),(R (R Z5583 u117 117) u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1736,Z6304,Z1736,Z1736⟩,⟨Z2885,(R (R Z7648 u28 28) u108 108),Z2885,Z2885⟩,Z4823⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4992 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1002 84),(R Z5716 u127 127),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u104 Z2075 104),(R Z6572 u95 95),(R u104 Z2075 104),(R u104 Z2075 104)⟩,Z3326⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z5300,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1182,(R Z5858 u117 117),Z1182,Z1182⟩,⟨Z2347,Z6890,Z2347,Z2347⟩,Z3729⟩,⟨⟨Z577,(R (R Z5417 u90 90) u127 127),Z577,Z577⟩,⟨Z1490,Z6120,Z1490,Z1490⟩,⟨(R u99 Z2655 99),(R (R Z7261 u95 95) u108 108),(R u99 Z2655 99),(R u99 Z2655 99)⟩,(R Z4659 u117 117)⟩,⟨⟨Z779,Z5625,Z779,Z779⟩,⟨Z1760,Z6352,Z1760,Z1760⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R Z7740 u28 28) u95 95),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,Z4857⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z5029 u78 78),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1044,Z5769,Z1044,Z1044⟩,⟨(R u121 Z2126 121),Z6626,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3388⟩,⟨⟨(R u65 Z431 65),(R Z5338 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1220 84),Z5956,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u107 Z2428 107),(R Z6961 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3999⟩,⟨⟨Z618,Z5535,Z618,Z618⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6168,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2731,(R Z7413 u28 28),Z2731,Z2731⟩,(R Z4734 u78 78)⟩,⟨⟨(R Z810 u78 78),Z5645,(R Z810 u78 78),(R Z810 u78 78)⟩,⟨(R u104 (R u99 Z1851 99) 104),(R Z6410 u28 28),(R u104 (R u99 Z1851 99) 104),(R u104 (R u99 Z1851 99) 104)⟩,(R u57 Z3020 57),Z4886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4927 u78 78),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z873,Z5681,Z873,Z873⟩,⟨Z1931,(R Z6486 u116 116),Z1931,Z1931⟩,(R u126 Z3202 126)⟩,⟨⟨(R u7 Z304 7),(R (R Z5204 u90 90) u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5821,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z2254,Z6733,Z2254,Z2254⟩,Z3498⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R Z5376 u90 90),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z6022 u116 116),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u57 Z2518 57),Z7076,(R u57 Z2518 57),(R u57 Z2518 57)⟩,(R (R Z4299 u90 90) u117 117)⟩,⟨⟨Z705,(R Z5571 u127 127),Z705,Z705⟩,⟨(R u65 Z1703 65),Z6252,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2836,(R Z7584 u108 108),Z2836,Z2836⟩,(R Z4789 u90 90)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4972 u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z942 u20 20) u27 27),Z5699,(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨Z1975,Z6532,Z1975,Z1975⟩,(R u126 Z3304 126)⟩,⟨⟨(R u7 Z339 7),Z5270,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1143 7),Z5841,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z6802 u108 108),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3606⟩,⟨⟨Z548,(R Z5405 u90 90),Z548,Z548⟩,⟨(R u91 Z1430 91),Z6080,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2596,(R Z7169 u108 108),Z2596,Z2596⟩,Z4531⟩,⟨⟨(R u71 Z749 71),Z5588,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1744,(R Z6314 u95 95),Z1744,Z1744⟩,⟨(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),(R Z7663 u108 108),(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184)⟩,Z4833⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4999 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1010 84),Z5740,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u104 (R Z2079 u103 103) 104),(R Z6590 u95 95),(R u104 (R Z2079 u103 103) 104),(R u104 (R Z2079 u103 103) 104)⟩,Z3355⟩,⟨⟨(R u1 Z395 1),(R Z5306 u127 127),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1202,(R Z5862 u127 127),Z1202,Z1202⟩,⟨(R u126 Z2386 126),Z6895,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3755⟩,⟨⟨Z584,(R Z5517 u117 117),Z584,Z584⟩,⟨(R Z1498 u94 94),(R Z6130 u28 28),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2668,(R Z7289 u108 108),Z2668,Z2668⟩,(R Z4671 u127 127)⟩,⟨⟨Z783,(R Z5631 u127 127),Z783,Z783⟩,⟨Z1764,(R Z6364 u28 28),Z1764,Z1764⟩,⟨(R u121 Z2953 121),(R (R Z7768 u28 28) u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4864 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5035 u78 78) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1051,(R Z5773 u127 127),Z1051,Z1051⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6664,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3422⟩,⟨⟨Z450,(R (R Z5348 u90 90) u117 117),Z450,Z450⟩,⟨(R u84 Z1225 84),Z5968,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2454,(R (R Z6997 u28 28) u108 108),Z2454,Z2454⟩,(R Z4055 u78 78)⟩,⟨⟨Z625,Z5544,Z625,Z625⟩,⟨Z1652,Z6180,Z1652,Z1652⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R Z7449 u28 28) u108 108),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,(R Z4741 u78 78)⟩,⟨⟨(R u1 Z819 1),(R (R Z5649 u117 117) u127 127),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1874,Z6420,Z1874,Z1874⟩,Z3079,Z4891⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4940 u78 78) u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z891 84),(R Z5686 u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R Z6496 u28 28),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166)⟩,(R u126 (R Z3210 u94 94) 126)⟩,⟨⟨(R u7 Z314 7),Z5227,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1114,(R Z5828 u117 117),Z1114,Z1114⟩,⟨Z2258,(R Z6746 u116 116),Z2258,Z2258⟩,Z3505⟩,⟨⟨(R (R Z516 u27 27) u43 43),(R Z5380 u90 90),(R (R Z516 u27 27) u43 43),(R (R Z516 u27 27) u43 43)⟩,⟨(R u91 Z1370 91),Z6030,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u121 Z2535 121),Z7089,(R u121 Z2535 121),(R u121 Z2535 121)⟩,(R Z4405 u117 117)⟩,⟨⟨(R u7 Z714 7),Z5575,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1715,Z6272,Z1715,Z1715⟩,⟨Z2858,(R Z7591 u28 28),Z2858,Z2858⟩,(R (R Z4795 u90 90) u117 117)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4977 u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u91 (R u84 Z948 84) 91),(R Z5703 u117 117),(R u91 (R u84 Z948 84) 91),(R u91 (R u84 Z948 84) 91)⟩,⟨(R u104 Z2067 104),(R Z6548 u28 28),(R u104 Z2067 104),(R u104 Z2067 104)⟩,Z3317⟩,⟨⟨(R u71 Z362 71),Z5275,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1149 7),(R Z5846 u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2325,(R Z6872 u116 116),Z2325,Z2325⟩,Z3613⟩,⟨⟨Z555,(R Z5409 u90 90),Z555,Z555⟩,⟨Z1447,Z6100,Z1447,Z1447⟩,⟨(R Z2610 u116 116),(R Z7200 u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z4547⟩,⟨⟨Z768,Z5595,Z768,Z768⟩,⟨Z1752,Z6328,Z1752,Z1752⟩,⟨(R u104 Z2924 104),(R (R Z7693 u28 28) u108 108),(R u104 Z2924 104),(R u104 Z2924 104)⟩,Z4842⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5008 u78 78) u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5748 u117 117),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u57 Z2089 57),(R Z6598 u95 95),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3373⟩,⟨⟨(R u1 Z405 1),Z5310,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1206,Z5866,Z1206,Z1206⟩,⟨Z2403,Z6900,Z2403,Z2403⟩,Z3799⟩,⟨⟨(R Z595 u108 108),Z5522,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1568,Z6138,Z1568,Z1568⟩,⟨Z2674,(R Z7305 u116 116),Z2674,Z2674⟩,(R Z4691 u127 127)⟩,⟨⟨Z794,(R Z5637 u127 127),Z794,Z794⟩,⟨(R (R u99 (R Z1814 u67 67) 99) u103 103),(R Z6386 u108 108),(R (R u99 (R Z1814 u67 67) 99) u103 103),(R (R u99 (R Z1814 u67 67) 99) u103 103)⟩,⟨(R u121 Z2961 121),(R Z7837 u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4877⟩⟩,⟨⟨⟨Z247,(R (R Z5041 u78 78) u127 127),Z247,Z247⟩,⟨(R (R Z1072 u69 69) u117 117),Z5777,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨Z2171,(R Z6690 u108 108),Z2171,Z2171⟩,Z3428⟩,⟨⟨Z457,(R Z5353 u90 90),Z457,Z457⟩,⟨Z1232,Z5980,Z1232,Z1232⟩,⟨(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R Z7023 u108 108),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176)⟩,(R Z4095 u78 78)⟩,⟨⟨(R (R Z647 u69 69) u78 78),Z5549,(R (R Z647 u69 69) u78 78),(R (R Z647 u69 69) u78 78)⟩,⟨(R (R Z1656 u94 94) u95 95),(R Z6196 u28 28),(R (R Z1656 u94 94) u95 95),(R (R Z1656 u94 94) u95 95)⟩,⟨(R u126 Z2812 126),(R Z7485 u108 108),(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R Z4746 u78 78)⟩,⟨⟨(R u65 Z840 65),Z5657,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1888,(R Z6442 u116 116),Z1888,Z1888⟩,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),Z4895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4946 u78 78) u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z903 84),Z5691,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u104 Z1954 104),Z6512,(R u104 Z1954 104),(R u104 Z1954 104)⟩,Z3231⟩,⟨⟨(R u71 Z320 71),(R Z5234 u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1127 u94 94),(R Z5832 u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2262,(R Z6760 u108 108),Z2262,Z2262⟩,Z3521⟩,⟨⟨(R u91 Z522 91),(R (R Z5396 u90 90) u127 127),(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R (R (R u91 Z1390 91) u95 95) u123 123),Z6044,(R (R (R u91 Z1390 91) u95 95) u123 123),(R (R (R u91 Z1390 91) u95 95) u123 123)⟩,⟨(R u121 Z2548 121),(R (R Z7128 u28 28) u95 95),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4431⟩,⟨⟨(R u7 Z722 7),Z5579,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1726,(R Z6288 u116 116),Z1726,Z1726⟩,⟨(R (R (R Z2875 u103 103) u117 117) u127 127),(R Z7596 u28 28),(R (R (R Z2875 u103 103) u117 117) u127 127),(R (R (R Z2875 u103 103) u117 117) u127 127)⟩,Z4816⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4985 u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z997 84),(R Z5707 u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u104 Z2071 104),(R (R Z6564 u28 28) u116 116),(R u104 Z2071 104),(R u104 Z2071 104)⟩,Z3321⟩,⟨⟨(R u71 Z366 71),(R Z5291 u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1167 71),Z5854,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2342,Z6886,Z2342,Z2342⟩,Z3661⟩,⟨⟨Z564,(R (R Z5413 u90 90) u117 117),Z564,Z564⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z6110,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2620,(R Z7234 u108 108),Z2620,Z2620⟩,Z4623⟩,⟨⟨Z774,Z5610,Z774,Z774⟩,⟨Z1756,Z6340,Z1756,Z1756⟩,⟨(R u57 Z2941 57),(R Z7719 u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4846⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5015 u78 78),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1023,Z5765,Z1023,Z1023⟩,⟨(R u121 Z2119 121),(R Z6614 u108 108),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3382⟩,⟨⟨(R u65 Z422 65),(R Z5333 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1213 84),(R (R Z5870 u117 117) u127 127),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2417,Z6932,Z2417,Z2417⟩,Z3850⟩,⟨⟨Z599,Z5529,Z599,Z599⟩,⟨(R Z1578 u27 27),Z6160,(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨Z2683,(R Z7356 u28 28),Z2683,Z2683⟩,(R Z4715 u117 117)⟩,⟨⟨(R Z806 u78 78),Z5641,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1834,Z6400,Z1834,Z1834⟩,(R u126 (R u121 Z2992 121) 126),(R Z4882 u127 127)⟩⟩,⟨⟨⟨Z270,(R (R Z5046 u78 78) u127 127),Z270,Z270⟩,⟨Z1076,Z5781,Z1076,Z1076⟩,⟨(R Z2186 u108 108),(R Z6702 u116 116),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3445⟩,⟨⟨Z466,(R (R Z5359 u90 90) u117 117),Z466,Z466⟩,⟨(R u57 Z1245 57),(R Z5990 u28 28),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u104 Z2489 104),Z7038,(R u104 Z2489 104),(R u104 Z2489 104)⟩,(R (R Z4119 u78 78) u127 127)⟩,⟨⟨Z653,Z5563,Z653,Z653⟩,⟨(R u1 Z1678 1),Z6224,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u126 Z2818 126),(R Z7518 u108 108),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4768 u90 90)⟩,⟨⟨(R u65 Z849 65),(R Z5662 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1897,Z6452,Z1897,Z1897⟩,(R (R Z3123 u108 108) u116 116),(R Z4899 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4921 u78 78) u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z859,Z5669,Z859,Z859⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z6478 u108 108),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,(R u126 Z3198 126)⟩,⟨⟨(R Z296 u69 69),(R Z5054 u78 78),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5786,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u107 (R u99 Z2233 99) 107),Z6713,(R u107 (R u99 Z2233 99) 107),(R u107 (R u99 Z2233 99) 107)⟩,Z3472⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R Z5371 u90 90),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R u121 Z1279 121),(R Z6014 u108 108),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2509 57),(R Z7058 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R Z4263 u90 90)⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z5568 u117 117),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u99 (R u65 Z1698 65) 99),Z6240,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2828,(R Z7563 u108 108),Z2828,Z2828⟩,Z4782⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z4966 u78 78),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R (R Z938 u20 20) u27 27),Z5696,(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨(R u104 Z1963 104),(R Z6526 u116 116),(R u104 Z1963 104),(R u104 Z1963 104)⟩,(R u126 Z3301 126)⟩,⟨⟨(R u7 Z335 7),Z5256,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1137 7),(R Z5837 u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2310,(R Z6777 u116 116),Z2310,Z2310⟩,Z3547⟩,⟨⟨(R u107 (R u91 Z538 91) 107),(R (R Z5402 u90 90) u127 127),(R u107 (R u91 Z538 91) 107),(R u107 (R u91 Z538 91) 107)⟩,⟨(R u91 Z1426 91),Z6060,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R Z7141 u95 95) u108 108),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,Z4463⟩,⟨⟨(R u71 Z740 71),Z5584,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1740,Z6306,Z1740,Z1740⟩,⟨(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R (R Z7650 u28 28) u116 116),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184)⟩,Z4824⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4995 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1004 84),Z5730,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u104 Z2076 104),(R Z6580 u95 95),(R u104 Z2076 104),(R u104 Z2076 104)⟩,Z3351⟩,⟨⟨Z387,Z5301,Z387,Z387⟩,⟨Z1184,(R (R Z5859 u117 117) u127 127),Z1184,Z1184⟩,⟨(R u126 Z2377 126),(R Z6891 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3732⟩,⟨⟨Z578,Z5510,Z578,Z578⟩,⟨(R (R Z1495 u94 94) u95 95),Z6124,(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u99 Z2658 99),(R Z7268 u108 108),(R u99 Z2658 99),(R u99 Z2658 99)⟩,Z4663⟩,⟨⟨Z780,(R Z5628 u117 117),Z780,Z780⟩,⟨Z1761,Z6356,Z1761,Z1761⟩,⟨(R u121 Z2950 121),(R Z7747 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4861⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z5031 u78 78),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1046,(R Z5770 u117 117),Z1046,Z1046⟩,⟨(R u121 Z2128 121),Z6628,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3390⟩,⟨⟨Z436,(R (R Z5339 u90 90) u127 127),Z436,Z436⟩,⟨(R u84 Z1221 84),Z5958,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u107 Z2434 107),(R Z6978 u108 108),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z4009⟩,⟨⟨Z620,(R Z5538 u117 117),Z620,Z620⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z6172,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2735,(R Z7419 u108 108),Z2735,Z2735⟩,(R (R Z4735 u78 78) u90 90)⟩,⟨⟨Z811,(R Z5646 u127 127),Z811,Z811⟩,⟨(R u104 Z1857 104),(R Z6412 u28 28),(R u104 Z1857 104),(R u104 Z1857 104)⟩,(R u57 Z3029 57),Z4887⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4929 u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z882,Z5682,Z882,Z882⟩,⟨(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R Z6488 u116 116),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166)⟩,(R u126 Z3204 126)⟩,⟨⟨(R u7 Z305 7),(R Z5206 u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1103,(R Z5822 u127 127),Z1103,Z1103⟩,⟨Z2255,Z6742,Z2255,Z2255⟩,Z3500⟩,⟨⟨Z493,(R Z5377 u90 90),Z493,Z493⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z6024 u116 116),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u57 Z2524 57),(R Z7078 u108 108),(R u57 Z2524 57),(R u57 Z2524 57)⟩,(R Z4305 u90 90)⟩,⟨⟨(R u7 Z707 7),Z5572,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1704 65),(R Z6256 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2839,Z7587,Z2839,Z2839⟩,(R Z4792 u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4973 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z943 u27 27),Z5700,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u7 Z1992 7),(R (R Z6534 u28 28) u95 95),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 Z3305 126)⟩,⟨⟨(R u7 Z340 7),Z5271,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1145 7),(R Z5842 u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R Z6808 u28 28),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z3609⟩,⟨⟨Z550,(R Z5406 u90 90),Z550,Z550⟩,⟨(R u84 Z1437 84),(R Z6086 u108 108),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2605,(R Z7172 u116 116),Z2605,Z2605⟩,(R Z4539 u117 117)⟩,⟨⟨(R Z754 u95 95),Z5591,(R Z754 u95 95),(R Z754 u95 95)⟩,⟨Z1746,(R Z6316 u95 95),Z1746,Z1746⟩,⟨(R u104 Z2912 104),(R Z7674 u108 108),(R u104 Z2912 104),(R u104 Z2912 104)⟩,Z4836⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5000 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1013 84),Z5741,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u104 (R Z2080 u103 103) 104),(R Z6592 u95 95),(R u104 (R Z2080 u103 103) 104),(R u104 (R Z2080 u103 103) 104)⟩,Z3357⟩,⟨⟨(R u1 Z396 1),(R Z5307 u117 117),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1203 u20 20),(R Z5863 u117 117),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u126 Z2388 126),(R Z6897 u108 108),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3756⟩,⟨⟨Z586,Z5518,Z586,Z586⟩,⟨Z1557,(R Z6132 u28 28),Z1557,Z1557⟩,⟨Z2669,Z7293,Z2669,Z2669⟩,(R Z4679 u117 117)⟩,⟨⟨Z784,Z5632,Z784,Z784⟩,⟨(R u107 (R u99 Z1793 99) 107),(R Z6368 u95 95),(R u107 (R u99 Z1793 99) 107),(R u107 (R u99 Z1793 99) 107)⟩,⟨(R u121 Z2958 121),(R (R Z7783 u95 95) u108 108),(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4865⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5036 u78 78),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1054,Z5774,Z1054,Z1054⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z6666 u116 116),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3424⟩,⟨⟨Z452,(R Z5349 u90 90),Z452,Z452⟩,⟨(R u84 Z1226 84),Z5972,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2461,(R (R Z6999 u28 28) u116 116),Z2461,Z2461⟩,(R Z4071 u78 78)⟩,⟨⟨Z641,Z5546,Z641,Z641⟩,⟨(R (R Z1653 u94 94) u95 95),Z6184,(R (R Z1653 u94 94) u95 95),(R (R Z1653 u94 94) u95 95)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R Z7457 u95 95) u108 108),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,(R Z4743 u78 78)⟩,⟨⟨(R u1 Z823 1),Z5650,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1876,Z6428,Z1876,Z1876⟩,(R (R (R Z3092 u58 58) u64 64) u188 188),Z4892⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4941 u78 78) u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z894 84),Z5687,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u104 Z1951 104),(R Z6500 u95 95),(R u104 Z1951 104),(R u104 Z1951 104)⟩,Z3228⟩,⟨⟨(R u7 Z315 7),Z5228,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1123 u94 94),Z5829,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2259,Z6749,Z2259,Z2259⟩,Z3506⟩,⟨⟨(R (R Z517 u27 27) u43 43),(R (R Z5381 u90 90) u127 127),(R (R Z517 u27 27) u43 43),(R (R Z517 u27 27) u43 43)⟩,⟨(R u91 Z1375 91),Z6032,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u121 Z2541 121),(R Z7097 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R Z4407 u117 117)⟩,⟨⟨(R u7 Z716 7),(R Z5576 u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1717,(R Z6280 u108 108),Z1717,Z1717⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R Z7593 u28 28) u108 108),(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩,(R Z4796 u90 90)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4978 u78 78) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z950 84),(R (R Z5704 u117 117) u127 127),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u104 Z2068 104),(R (R Z6554 u28 28) u108 108),(R u104 Z2068 104),(R u104 Z2068 104)⟩,Z3318⟩,⟨⟨(R u71 Z363 71),(R Z5276 u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1158 71),(R Z5848 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2334,(R (R Z6879 u108 108) u116 116),Z2334,Z2334⟩,Z3632⟩,⟨⟨Z557,(R Z5410 u90 90),Z557,Z557⟩,⟨Z1459,Z6102,Z1459,Z1459⟩,⟨Z2611,(R Z7211 u108 108),Z2611,Z2611⟩,(R Z4551 u127 127)⟩,⟨⟨Z770,Z5596,Z770,Z770⟩,⟨Z1753,(R Z6334 u108 108),Z1753,Z1753⟩,⟨(R Z2926 u116 116),(R (R Z7695 u28 28) u116 116),(R Z2926 u116 116),(R Z2926 u116 116)⟩,Z4843⟩⟩,⟨⟨⟨Z141,(R Z5010 u78 78),Z141,Z141⟩,⟨(R (R u84 Z1020 84) u116 116),Z5750,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6600 u95 95),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3375⟩,⟨⟨(R u65 Z415 65),(R Z5312 u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1207 u20 20),(R Z5867 u127 127),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2404,(R Z6913 u108 108),Z2404,Z2404⟩,Z3800⟩,⟨⟨(R Z596 u108 108),Z5525,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1569,Z6148,Z1569,Z1569⟩,⟨Z2677,(R Z7322 u28 28),Z2677,Z2677⟩,Z4701⟩,⟨⟨Z801,Z5638,Z801,Z801⟩,⟨Z1818,Z6392,Z1818,Z1818⟩,⟨(R u121 Z2962 121),(R (R Z7838 u108 108) u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4878⟩⟩,⟨⟨⟨Z267,(R Z5042 u78 78),Z267,Z267⟩,⟨(R (R Z1073 u69 69) u117 117),(R Z5778 u127 127),(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨Z2180,(R (R Z6694 u108 108) u116 116),Z2180,Z2180⟩,Z3430⟩,⟨⟨Z459,(R Z5356 u90 90),Z459,Z459⟩,⟨Z1235,Z5984,Z1235,Z1235⟩,⟨(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R Z7025 u116 116),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176)⟩,(R (R Z4107 u78 78) u117 117)⟩,⟨⟨(R (R Z649 u69 69) u78 78),(R Z5550 u127 127),(R (R Z649 u69 69) u78 78),(R (R Z649 u69 69) u78 78)⟩,⟨(R Z1658 u94 94),(R Z6200 u95 95),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u126 Z2813 126),(R Z7486 u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R Z4748 u78 78)⟩,⟨⟨(R u65 Z843 65),Z5658,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1893,(R Z6444 u116 116),Z1893,Z1893⟩,(R (R (R Z3118 u108 108) u116 116) u123 123),Z4896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4947 u78 78) u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z906 84),(R Z5692 u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1957,(R Z6518 u108 108),Z1957,Z1957⟩,(R (R (R Z3232 u61 61) u64 64) u191 191)⟩,⟨⟨(R u71 Z321 71),Z5241,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1128 u94 94),(R Z5833 u117 117),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2264 u43 43),(R Z6762 u116 116),(R Z2264 u43 43),(R Z2264 u43 43)⟩,Z3522⟩,⟨⟨(R u107 Z523 107),(R Z5397 u90 90),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R (R u91 Z1391 91) u123 123),Z6048,(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨(R Z2556 u117 117),(R (R Z7133 u28 28) u108 108),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z4437⟩,⟨⟨(R u7 Z723 7),(R Z5580 u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1729,Z6292,Z1729,Z1729⟩,⟨(R (R Z2876 u103 103) u127 127),(R Z7629 u108 108),(R (R Z2876 u103 103) u127 127),(R (R Z2876 u103 103) u127 127)⟩,Z4819⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4987 u78 78) u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z998 84),Z5712,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u104 Z2072 104),(R Z6566 u28 28),(R u104 Z2072 104),(R u104 Z2072 104)⟩,Z3322⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z5296,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u71 Z1171 71),Z5855,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2344,Z6887,Z2344,Z2344⟩,Z3663⟩,⟨⟨Z573,(R (R (R Z5414 u90 90) u117 117) u127 127),Z573,Z573⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z6112,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R (R Z2636 u35 35) u179 179),(R Z7244 u108 108),(R (R Z2636 u35 35) u179 179),(R (R Z2636 u35 35) u179 179)⟩,Z4641⟩,⟨⟨Z775,(R Z5613 u117 117),Z775,Z775⟩,⟨Z1757,(R Z6342 u116 116),Z1757,Z1757⟩,⟨(R u57 Z2945 57),(R (R Z7728 u108 108) u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4847⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z5016 u78 78),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1025,Z5766,Z1025,Z1025⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6618,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3384⟩,⟨⟨(R u65 Z424 65),(R Z5334 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1215 84),(R (R Z5871 u117 117) u127 127),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R Z2423 u43 43),(R Z6936 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3854⟩,⟨⟨Z606,Z5530,Z606,Z606⟩,⟨(R Z1579 u27 27),(R Z6162 u116 116),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R Z2689 u20 20),(R (R Z7358 u28 28) u108 108),(R Z2689 u20 20),(R Z2689 u20 20)⟩,(R (R Z4719 u117 117) u127 127)⟩,⟨⟨(R Z807 u78 78),(R Z5642 u127 127),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨Z1838,Z6404,Z1838,Z1838⟩,(R u126 (R u121 Z2996 121) 126),Z4883⟩⟩,⟨⟨⟨Z289,(R Z5048 u78 78),Z289,Z289⟩,⟨Z1077,(R Z5782 u127 127),Z1077,Z1077⟩,⟨Z2187,(R Z6704 u116 116),Z2187,Z2187⟩,Z3446⟩,⟨⟨Z470,(R Z5360 u90 90),Z470,Z470⟩,⟨(R u57 Z1253 57),(R Z5992 u28 28),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u104 Z2495 104),(R Z7049 u108 108),(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z4197⟩,⟨⟨Z654,Z5564,Z654,Z654⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z6226 u116 116),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R Z2821 u117 117),(R (R Z7527 u28 28) u108 108),(R Z2821 u117 117),(R Z2821 u117 117)⟩,Z4772⟩,⟨⟨(R u65 Z851 65),Z5665,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1902,(R Z6456 u28 28),Z1902,Z1902⟩,(R u126 (R u121 Z3156 121) 126),(R (R Z4900 u117 117) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4923 u78 78),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z864,Z5670,Z864,Z864⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),(R Z6480 u108 108),(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,(R u126 Z3200 126)⟩,⟨⟨(R (R Z297 u69 69) u78 78),(R (R Z5056 u78 78) u127 127),(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z5787 u127 127),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R (R (R u107 Z2238 107) u108 108) u123 123),Z6731,(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R (R u107 Z2238 107) u108 108) u123 123)⟩,Z3488⟩,⟨⟨(R Z490 u90 90),(R (R Z5372 u90 90) u127 127),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R u121 Z1280 121),(R Z6016 u108 108),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2512 57),Z7068,(R u57 Z2512 57),(R u57 Z2512 57)⟩,(R Z4271 u90 90)⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5569,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u99 (R u65 Z1700 65) 99),Z6244,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨Z2830,(R Z7568 u28 28),Z2830,Z2830⟩,(R Z4785 u90 90)⟩⟩,⟨⟨⟨Z35,(R Z4969 u78 78),Z35,Z35⟩,⟨(R Z940 u20 20),(R Z5697 u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u104 Z1965 104),(R Z6528 u116 116),(R u104 Z1965 104),(R u104 Z1965 104)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u7 Z336 7),(R Z5257 u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1139 7),Z5838,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2313,(R Z6789 u108 108),Z2313,Z2313⟩,Z3548⟩,⟨⟨Z546,(R Z5403 u90 90),Z546,Z546⟩,⟨(R u91 (R u84 Z1428 84) 91),(R Z6068 u95 95),(R u91 (R u84 Z1428 84) 91),(R u91 (R u84 Z1428 84) 91)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z7159 u108 108),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,(R Z4465 u127 127)⟩,⟨⟨(R u71 Z742 71),(R Z5585 u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1741,Z6308,Z1741,Z1741⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z7651 u28 28),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,Z4830⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4996 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1007 84),Z5736,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u104 (R Z2077 u103 103) 104),(R (R Z6586 u95 95) u108 108),(R u104 (R Z2077 u103 103) 104),(R u104 (R Z2077 u103 103) 104)⟩,Z3352⟩,⟨⟨(R u1 Z389 1),(R Z5303 u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1197,Z5860,Z1197,Z1197⟩,⟨(R u126 Z2380 126),(R Z6892 u95 95),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3752⟩,⟨⟨Z580,Z5513,Z580,Z580⟩,⟨(R (R Z1496 u94 94) u95 95),Z6126,(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R (R Z2661 u116 116) u123 123),(R Z7279 u108 108),(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩,Z4665⟩,⟨⟨Z781,Z5629,Z781,Z781⟩,⟨Z1762,Z6358,Z1762,Z1762⟩,⟨(R u121 Z2951 121),(R (R Z7755 u28 28) u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4862⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z5033 u78 78),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1047,Z5771,Z1047,Z1047⟩,⟨Z2136,(R Z6658 u108 108),Z2136,Z2136⟩,Z3413⟩,⟨⟨Z440,(R Z5344 u90 90),Z440,Z440⟩,⟨Z1223,Z5960,Z1223,Z1223⟩,⟨(R u107 Z2440 107),(R Z6988 u108 108),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z4011⟩,⟨⟨Z621,Z5540,Z621,Z621⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z6174,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2738,(R Z7430 u108 108),Z2738,Z2738⟩,(R Z4737 u78 78)⟩,⟨⟨(R u1 Z814 1),(R Z5647 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1871,(R Z6416 u95 95),Z1871,Z1871⟩,(R (R Z3043 u27 27) u43 43),(R Z4888 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4930 u78 78),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z887 u20 20),Z5684,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),Z6492,(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166)⟩,(R u126 Z3205 126)⟩,⟨⟨(R u7 Z306 7),(R (R Z5207 u90 90) u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1105,Z5826,Z1105,Z1105⟩,⟨Z2256,(R Z6744 u108 108),Z2256,Z2256⟩,Z3501⟩,⟨⟨(R Z514 u27 27),(R (R Z5378 u90 90) u117 117),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z6026,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u57 Z2525 57),Z7079,(R u57 Z2525 57),(R u57 Z2525 57)⟩,(R Z4307 u90 90)⟩,⟨⟨(R u7 Z710 7),(R Z5573 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1712,(R Z6260 u95 95),Z1712,Z1712⟩,⟨Z2840,(R (R Z7588 u28 28) u95 95),Z2840,Z2840⟩,(R Z4793 u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4975 u78 78) u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u91 (R u84 Z945 84) 91),(R Z5701 u127 127),(R u91 (R u84 Z945 84) 91),(R u91 (R u84 Z945 84) 91)⟩,⟨(R u7 Z1993 7),(R (R Z6536 u28 28) u95 95),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u7 Z342 7),Z5272,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1146 7),Z5844,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6818,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3610⟩,⟨⟨Z551,(R (R Z5407 u90 90) u127 127),Z551,Z551⟩,⟨(R u84 Z1438 84),Z6092,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R Z2607 u116 116),(R Z7178 u28 28),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z4543⟩,⟨⟨Z758,Z5592,Z758,Z758⟩,⟨Z1749,Z6318,Z1749,Z1749⟩,⟨(R u104 Z2914 104),(R (R Z7683 u108 108) u116 116),(R u104 Z2914 104),(R u104 Z2914 104)⟩,(R Z4837 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5001 u78 78) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1017 84),Z5744,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u104 (R Z2081 u103 103) 104),(R (R Z6594 u95 95) u116 116),(R u104 (R Z2081 u103 103) 104),(R u104 (R Z2081 u103 103) 104)⟩,Z3359⟩,⟨⟨(R u1 Z398 1),(R Z5308 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1204 u20 20),(R Z5864 u117 117),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R u126 Z2391 126),Z6898,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3757⟩,⟨⟨Z589,Z5519,Z589,Z589⟩,⟨Z1562,(R Z6134 u95 95),Z1562,Z1562⟩,⟨Z2671,(R Z7297 u28 28),Z2671,Z2671⟩,Z4683⟩,⟨⟨Z790,Z5633,Z790,Z790⟩,⟨(R u107 (R u99 Z1799 99) 107),Z6370,(R u107 (R u99 Z1799 99) 107),(R u107 (R u99 Z1799 99) 107)⟩,⟨(R u121 Z2959 121),(R (R Z7793 u95 95) u108 108),(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4866⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5037 u78 78),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1060,(R Z5775 u117 117),Z1060,Z1060⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z6668 u116 116),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3425⟩,⟨⟨Z453,(R Z5350 u90 90),Z453,Z453⟩,⟨(R u84 Z1227 84),Z5974,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R Z7000 u28 28),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176)⟩,(R Z4079 u78 78)⟩,⟨⟨Z644,(R Z5547 u117 117),Z644,Z644⟩,⟨(R (R Z1654 u94 94) u95 95),Z6188,(R (R Z1654 u94 94) u95 95),(R (R Z1654 u94 94) u95 95)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z7475 u108 108),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,(R Z4744 u78 78)⟩,⟨⟨(R u1 Z828 1),(R Z5651 u127 127),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1879,(R Z6436 u108 108),Z1879,Z1879⟩,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R Z4893 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4944 u78 78) u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z897,Z5688,Z897,Z897⟩,⟨(R u104 Z1952 104),Z6502,(R u104 Z1952 104),(R u104 Z1952 104)⟩,Z3229⟩,⟨⟨(R u7 Z316 7),(R Z5231 u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1124 u94 94),Z5830,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2260,Z6750,Z2260,Z2260⟩,Z3517⟩,⟨⟨(R (R Z518 u27 27) u43 43),(R (R Z5393 u90 90) u117 117),(R (R Z518 u27 27) u43 43),(R (R Z518 u27 27) u43 43)⟩,⟨(R u91 Z1381 91),Z6036,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u121 Z2542 121),Z7112,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z4413⟩,⟨⟨(R u7 Z719 7),(R Z5577 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1723,Z6284,Z1723,Z1723⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z7594 u28 28),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,(R Z4797 u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4979 u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u91 (R u84 Z952 84) 91),Z5705,(R u91 (R u84 Z952 84) 91),(R u91 (R u84 Z952 84) 91)⟩,⟨(R u104 Z2069 104),(R Z6560 u28 28),(R u104 Z2069 104),(R u104 Z2069 104)⟩,Z3319⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z5286,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u71 Z1161 71),Z5850,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2336,Z6884,Z2336,Z2336⟩,Z3633⟩,⟨⟨Z559,(R (R Z5411 u90 90) u127 127),Z559,Z559⟩,⟨Z1461,Z6104,Z1461,Z1461⟩,⟨(R Z2612 u116 116),(R Z7217 u28 28),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z4583⟩,⟨⟨Z771,(R Z5597 u127 127),Z771,Z771⟩,⟨Z1754,(R Z6336 u108 108),Z1754,Z1754⟩,⟨(R u57 Z2939 57),(R Z7696 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4844⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z5013 u78 78),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5752 u127 127),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u121 Z2115 121),Z6606,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3376⟩,⟨⟨(R u65 Z418 65),(R Z5330 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1209 84),(R Z5868 u127 127),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2409,Z6918,Z2409,Z2409⟩,Z3823⟩,⟨⟨(R Z597 u108 108),Z5526,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R Z1574 u27 27),(R Z6154 u108 108),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2678,(R Z7349 u108 108),Z2678,Z2678⟩,(R Z4711 u117 117)⟩,⟨⟨Z803,(R Z5639 u117 117),Z803,Z803⟩,⟨Z1832,(R Z6394 u116 116),Z1832,Z1832⟩,⟨(R u121 Z2963 121),(R Z7839 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4880⟩⟩,⟨⟨⟨Z268,(R Z5044 u78 78),Z268,Z268⟩,⟨(R (R Z1074 u69 69) u117 117),(R Z5779 u117 117),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R Z2183 u108 108),(R Z6698 u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3441⟩,⟨⟨Z461,(R Z5357 u90 90),Z461,Z461⟩,⟨(R u57 Z1242 57),Z5986,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u104 Z2482 104),(R (R Z7032 u108 108) u116 116),(R u104 Z2482 104),(R u104 Z2482 104)⟩,(R Z4111 u78 78)⟩,⟨⟨(R (R Z650 u69 69) u78 78),Z5559,(R (R Z650 u69 69) u78 78),(R (R Z650 u69 69) u78 78)⟩,⟨(R u1 Z1666 1),Z6212,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2815 126),(R Z7491 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4749 u78 78)⟩,⟨⟨(R u65 Z845 65),Z5660,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1894,Z6448,Z1894,Z1894⟩,(R (R Z3120 u108 108) u123 123),(R Z4897 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z4948 u78 78) u90 90) u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z909,Z5693,Z909,Z909⟩,⟨Z1960,(R Z6520 u108 108),Z1960,Z1960⟩,(R (R (R Z3233 u61 61) u64 64) u191 191)⟩,⟨⟨(R u71 Z330 71),(R Z5243 u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1129,(R (R Z5834 u117 117) u127 127),Z1129,Z1129⟩,⟨(R Z2265 u43 43),Z6765,(R Z2265 u43 43),(R Z2265 u43 43)⟩,Z3524⟩,⟨⟨(R u107 Z526 107),(R Z5398 u90 90),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R (R (R u91 Z1392 91) u95 95) u123 123),Z6052,(R (R (R u91 Z1392 91) u95 95) u123 123),(R (R (R u91 Z1392 91) u95 95) u123 123)⟩,⟨Z2560,(R Z7134 u28 28),Z2560,Z2560⟩,Z4439⟩,⟨⟨(R u7 Z725 7),(R Z5581 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1734,Z6296,Z1734,Z1734⟩,⟨(R (R (R Z2877 u103 103) u117 117) u127 127),(R Z7639 u108 108),(R (R (R Z2877 u103 103) u117 117) u127 127),(R (R (R Z2877 u103 103) u117 117) u127 127)⟩,Z4820⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4989 u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z999 84),Z5714,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u104 Z2073 104),(R Z6568 u28 28),(R u104 Z2073 104),(R u104 Z2073 104)⟩,Z3323⟩,⟨⟨(R u71 Z368 71),(R Z5297 u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1174 71),(R Z5856 u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2345,Z6888,Z2345,Z2345⟩,Z3668⟩,⟨⟨Z574,(R Z5415 u90 90),Z574,Z574⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z6114,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R (R Z2638 u35 35) u179 179),Z7247,(R (R Z2638 u35 35) u179 179),(R (R Z2638 u35 35) u179 179)⟩,Z4643⟩,⟨⟨Z777,Z5615,Z777,Z777⟩,⟨Z1758,(R Z6344 u116 116),Z1758,Z1758⟩,⟨(R u57 Z2946 57),(R Z7729 u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4848 u127 127)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z5019 u78 78),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1032,(R Z5767 u127 127),Z1032,Z1032⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6620,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3385⟩,⟨⟨(R u65 Z427 65),(R (R Z5336 u90 90) u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1217,(R Z5872 u127 127),Z1217,Z1217⟩,⟨Z2425,(R Z6949 u28 28),Z2425,Z2425⟩,Z3866⟩,⟨⟨Z609,(R Z5531 u127 127),Z609,Z609⟩,⟨Z1606,(R Z6164 u116 116),Z1606,Z1606⟩,⟨(R Z2691 u20 20),(R Z7359 u28 28),(R Z2691 u20 20),(R Z2691 u20 20)⟩,Z4723⟩,⟨⟨(R Z808 u78 78),(R Z5643 u117 117),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R u104 (R u99 Z1845 99) 104),Z6406,(R u104 (R u99 Z1845 99) 104),(R u104 (R u99 Z1845 99) 104)⟩,(R u126 (R u121 Z2997 121) 126),Z4884⟩⟩,⟨⟨⟨Z292,(R Z5049 u78 78),Z292,Z292⟩,⟨Z1079,(R Z5783 u117 117),Z1079,Z1079⟩,⟨(R Z2188 u108 108),Z6708,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3469⟩,⟨⟨Z481,(R Z5361 u90 90),Z481,Z481⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5996 u95 95),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u104 Z2500 104),(R Z7051 u116 116),(R u104 Z2500 104),(R u104 Z2500 104)⟩,Z4227⟩,⟨⟨Z657,(R Z5565 u127 127),Z657,Z657⟩,⟨(R u65 Z1692 65),(R Z6228 u116 116),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2825,(R (R Z7529 u28 28) u116 116),Z2825,Z2825⟩,Z4774⟩,⟨⟨(R u65 Z853 65),Z5666,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1919 u69 69) u103 103),(R Z6460 u95 95),(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,(R u126 (R u121 Z3157 121) 126),Z4901⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4925 u78 78),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z869,(R Z5671 u127 127),Z869,Z869⟩,⟨Z1924,Z6484,Z1924,Z1924⟩,(R u126 Z3201 126)⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R Z5198 u90 90),(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5788 u127 127),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z2253,Z6732,Z2253,Z2253⟩,Z3489⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z5375 u90 90),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1296,Z6020,Z1296,Z1296⟩,⟨(R u57 Z2515 57),(R Z7072 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,(R Z4291 u90 90)⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5570,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u99 (R u65 Z1701 65) 99),Z6248,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨Z2833,(R Z7578 u28 28),Z2833,Z2833⟩,(R Z4787 u90 90)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4971 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z941 u20 20) u27 27),(R Z5698 u117 117),(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨(R u104 Z1966 104),Z6530,(R u104 Z1966 104),(R u104 Z1966 104)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u7 Z337 7),Z5266,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1141 7),Z5840,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z6791 u116 116),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3550⟩,⟨⟨Z547,(R (R Z5404 u90 90) u117 117),Z547,Z547⟩,⟨(R u91 (R u84 Z1429 84) 91),Z6070,(R u91 (R u84 Z1429 84) 91),(R u91 (R u84 Z1429 84) 91)⟩,⟨Z2593,(R (R Z7168 u108 108) u116 116),Z2593,Z2593⟩,(R Z4467 u127 127)⟩,⟨⟨(R u71 Z746 71),(R Z5586 u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1743,(R Z6310 u28 28),Z1743,Z1743⟩,⟨(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R (R Z7656 u95 95) u108 108),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184)⟩,Z4832⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4997 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1008 84),Z5738,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u104 (R Z2078 u103 103) 104),(R (R Z6588 u95 95) u108 108),(R u104 (R Z2078 u103 103) 104),(R u104 (R Z2078 u103 103) 104)⟩,Z3353⟩,⟨⟨(R u1 Z392 1),Z5305,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1198,(R Z5861 u127 127),Z1198,Z1198⟩,⟨(R u126 Z2382 126),Z6893,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3754⟩,⟨⟨Z583,Z5514,Z583,Z583⟩,⟨(R (R Z1497 u94 94) u95 95),Z6128,(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨Z2667,(R (R Z7288 u108 108) u116 116),Z2667,Z2667⟩,Z4667⟩,⟨⟨Z782,Z5630,Z782,Z782⟩,⟨Z1763,Z6360,Z1763,Z1763⟩,⟨(R u121 Z2952 121),(R (R Z7765 u28 28) u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4863⟩⟩,⟨⟨⟨(R Z189 u67 67),(R Z5034 u78 78),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1049,Z5772,Z1049,Z1049⟩,⟨Z2151,(R Z6660 u108 108),Z2151,Z2151⟩,Z3415⟩,⟨⟨Z446,(R Z5346 u90 90),Z446,Z446⟩,⟨Z1224,Z5964,Z1224,Z1224⟩,⟨(R (R Z2451 u103 103) u127 127),(R (R Z6992 u28 28) u95 95),(R (R Z2451 u103 103) u127 127),(R (R Z2451 u103 103) u127 127)⟩,Z4041⟩,⟨⟨Z623,Z5543,Z623,Z623⟩,⟨Z1650,Z6176,Z1650,Z1650⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R Z7444 u28 28) u95 95),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,(R Z4739 u78 78)⟩,⟨⟨(R u1 Z817 1),(R Z5648 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1873,Z6418,Z1873,Z1873⟩,Z3071,Z4889⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4935 u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z888 u20 20),Z5685,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z6494 u28 28),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u7 Z312 7),Z5222,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1108,(R Z5827 u127 127),Z1108,Z1108⟩,⟨Z2257,Z6745,Z2257,Z2257⟩,Z3503⟩,⟨⟨(R Z515 u43 43),(R Z5379 u90 90),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z6028,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2530,(R Z7080 u116 116),Z2530,Z2530⟩,(R (R Z4311 u90 90) u127 127)⟩,⟨⟨(R u7 Z713 7),Z5574,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1714,Z6264,Z1714,Z1714⟩,⟨Z2850,(R Z7589 u28 28),Z2850,Z2850⟩,(R Z4794 u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4976 u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z947 84),(R Z5702 u117 117),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u7 Z1997 7),(R Z6538 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R Z3315 u127 127)⟩,⟨⟨(R u71 Z361 71),(R Z5273 u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1148 7),Z5845,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2321 u61 61) u173 173),(R Z6847 u28 28),(R (R Z2321 u61 61) u173 173),(R (R Z2321 u61 61) u173 173)⟩,Z3611⟩,⟨⟨Z553,(R (R Z5408 u90 90) u117 117),Z553,Z553⟩,⟨(R u84 Z1440 84),(R Z6094 u116 116),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R Z2608 u116 116),(R Z7198 u108 108),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z4545⟩,⟨⟨Z761,Z5593,Z761,Z761⟩,⟨Z1750,Z6320,Z1750,Z1750⟩,⟨(R u104 Z2920 104),(R Z7684 u108 108),(R u104 Z2920 104),(R u104 Z2920 104)⟩,Z4839⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5002 u78 78),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5745,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z2083,(R (R Z6596 u95 95) u116 116),Z2083,Z2083⟩,Z3372⟩,⟨⟨(R u1 Z404 1),(R (R Z5309 u117 117) u127 127),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1205 u20 20),(R (R Z5865 u117 117) u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2401,(R Z6899 u116 116),Z2401,Z2401⟩,Z3765⟩,⟨⟨(R Z594 u108 108),(R Z5520 u127 127),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1563,(R Z6136 u95 95),Z1563,Z1563⟩,⟨Z2672,(R Z7303 u108 108),Z2672,Z2672⟩,Z4687⟩,⟨⟨Z791,Z5636,Z791,Z791⟩,⟨(R u107 (R u99 Z1805 99) 107),Z6380,(R u107 (R u99 Z1805 99) 107),(R u107 (R u99 Z1805 99) 107)⟩,⟨(R u121 Z2960 121),(R Z7814 u108 108),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4867 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5040 u78 78),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1070 u69 69),Z5776,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6672,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3427⟩,⟨⟨Z456,(R (R Z5351 u90 90) u127 127),Z456,Z456⟩,⟨Z1228,Z5976,Z1228,Z1228⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z7012 u108 108),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,(R Z4091 u78 78)⟩,⟨⟨(R (R Z646 u69 69) u78 78),Z5548,(R (R Z646 u69 69) u78 78),(R (R Z646 u69 69) u78 78)⟩,⟨(R (R Z1655 u94 94) u95 95),Z6192,(R (R Z1655 u94 94) u95 95),(R (R Z1655 u94 94) u95 95)⟩,⟨(R u126 Z2809 126),(R Z7477 u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R Z4745 u78 78)⟩,⟨⟨(R u1 Z830 1),(R Z5652 u127 127),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1885,Z6440,Z1885,Z1885⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z4894 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4945 u78 78) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z902 84),Z5690,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u104 Z1953 104),Z6504,(R u104 Z1953 104),(R u104 Z1953 104)⟩,Z3230⟩,⟨⟨(R u7 Z317 7),Z5233,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1126 u94 94),(R Z5831 u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2261,(R Z6755 u95 95),Z2261,Z2261⟩,Z3519⟩,⟨⟨(R (R Z519 u27 27) u43 43),(R Z5395 u90 90),(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,⟨(R (R (R u91 Z1389 91) u95 95) u123 123),Z6040,(R (R (R u91 Z1389 91) u95 95) u123 123),(R (R (R u91 Z1389 91) u95 95) u123 123)⟩,⟨(R u121 Z2547 121),Z7122,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z4427⟩,⟨⟨(R u7 Z720 7),Z5578,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1724,(R Z6286 u116 116),Z1724,Z1724⟩,⟨(R (R Z2874 u103 103) u117 117),(R (R Z7595 u28 28) u116 116),(R (R Z2874 u103 103) u117 117),(R (R Z2874 u103 103) u117 117)⟩,(R (R Z4798 u90 90) u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4983 u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u91 Z958 91),(R Z5706 u127 127),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u104 Z2070 104),(R (R Z6562 u28 28) u116 116),(R u104 Z2070 104),(R u104 Z2070 104)⟩,Z3320⟩,⟨⟨(R u71 Z365 71),Z5290,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1165 71),(R Z5852 u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2339,Z6885,Z2339,Z2339⟩,Z3641⟩,⟨⟨Z561,(R (R Z5412 u90 90) u117 117),Z561,Z561⟩,⟨Z1464,Z6108,Z1464,Z1464⟩,⟨Z2613,(R Z7223 u108 108),Z2613,Z2613⟩,(R Z4587 u127 127)⟩,⟨⟨Z772,Z5606,Z772,Z772⟩,⟨Z1755,Z6338,Z1755,Z1755⟩,⟨(R u57 Z2940 57),(R Z7708 u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4845 u117 117)⟩⟩,⟨⟨⟨Z163,(R Z5014 u78 78),Z163,Z163⟩,⟨(R (R u84 Z1022 84) u116 116),Z5763,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u121 Z2117 121),Z6608,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3378⟩,⟨⟨(R u65 Z421 65),(R Z5332 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1212,(R Z5869 u117 117),Z1212,Z1212⟩,⟨Z2415,(R Z6922 u28 28),Z2415,Z2415⟩,Z3824⟩,⟨⟨(R Z598 u108 108),Z5527,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1577,Z6158,Z1577,Z1577⟩,⟨Z2680,(R (R Z7353 u28 28) u95 95),Z2680,Z2680⟩,(R Z4713 u117 117)⟩,⟨⟨(R Z805 u78 78),Z5640,(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1833,Z6398,Z1833,Z1833⟩,⟨(R (R u121 Z2964 121) u123 123),(R (R Z7851 u108 108) u116 116),(R (R u121 Z2964 121) u123 123),(R (R u121 Z2964 121) u123 123)⟩,Z4881⟩⟩,⟨⟨⟨Z269,(R Z5045 u78 78),Z269,Z269⟩,⟨(R (R Z1075 u69 69) u117 117),Z5780,(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R Z2185 u108 108),(R Z6700 u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3443⟩,⟨⟨Z462,(R Z5358 u90 90),Z462,Z462⟩,⟨(R u57 Z1244 57),Z5988,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u104 Z2488 104),(R Z7033 u108 108),(R u104 Z2488 104),(R u104 Z2488 104)⟩,(R Z4115 u78 78)⟩,⟨⟨(R Z651 u69 69),(R Z5562 u117 117),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u1 Z1677 1),(R Z6220 u108 108),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u126 Z2816 126),(R Z7508 u108 108),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R Z4750 u78 78) u127 127)⟩,⟨⟨(R u65 Z847 65),Z5661,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1895,Z6450,Z1895,Z1895⟩,(R (R (R Z3121 u108 108) u116 116) u123 123),(R Z4898 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4950 u78 78) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z915 u90 90),(R Z5694 u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u104 Z1961 104),Z6522,(R u104 Z1961 104),(R u104 Z1961 104)⟩,(R (R (R Z3234 u61 61) u64 64) u191 191)⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z5245,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R u7 Z1132 7),Z5835,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2267 u43 43),Z6767,(R Z2267 u43 43),(R Z2267 u43 43)⟩,Z3545⟩,⟨⟨(R u107 (R u91 Z529 91) 107),(R (R Z5399 u90 90) u117 117),(R u107 (R u91 Z529 91) 107),(R u107 (R u91 Z529 91) 107)⟩,⟨(R (R (R u91 Z1393 91) u95 95) u123 123),Z6056,(R (R (R u91 Z1393 91) u95 95) u123 123),(R (R (R u91 Z1393 91) u95 95) u123 123)⟩,⟨Z2576,(R (R Z7135 u28 28) u116 116),Z2576,Z2576⟩,(R Z4455 u117 117)⟩,⟨⟨(R u71 Z733 71),(R Z5582 u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1735,Z6300,Z1735,Z1735⟩,⟨Z2878,(R Z7646 u28 28),Z2878,Z2878⟩,Z4821⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4990 u78 78) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1001 84),Z5715,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u104 Z2074 104),(R Z6570 u95 95),(R u104 Z2074 104),(R u104 Z2074 104)⟩,Z3325⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z5299 u117 117),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R Z1177 u95 95),(R Z5857 u117 117),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2346,Z6889,Z2346,Z2346⟩,Z3727⟩,⟨⟨Z575,(R (R Z5416 u90 90) u127 127),Z575,Z575⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z6118,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u99 Z2651 99),(R Z7254 u28 28),(R u99 Z2651 99),(R u99 Z2651 99)⟩,(R Z4647 u127 127)⟩,⟨⟨Z778,(R Z5616 u127 127),Z778,Z778⟩,⟨Z1759,Z6348,Z1759,Z1759⟩,⟨(R u57 Z2947 57),(R (R Z7735 u28 28) u95 95),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4856⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R Z5020 u78 78) u127 127),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1038,Z5768,Z1038,Z1038⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6622 u116 116),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3386⟩,⟨⟨(R u65 Z428 65),(R Z5337 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1219 84),Z5954,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2427 u43 43),(R Z6955 u108 108),(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3868⟩,⟨⟨Z615,Z5534,Z615,Z615⟩,⟨Z1614,Z6166,Z1614,Z1614⟩,⟨(R Z2692 u20 20),(R Z7384 u108 108),(R Z2692 u20 20),(R Z2692 u20 20)⟩,(R Z4731 u127 127)⟩,⟨⟨Z809,Z5644,Z809,Z809⟩,⟨(R u99 Z1848 99),Z6408,(R u99 Z1848 99),(R u99 Z1848 99)⟩,(R u57 Z3019 57),(R Z4885 u117 117)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u78 78),(R (R Z5050 u78 78) u127 127),(R (R Z294 u69 69) u78 78),(R (R Z294 u69 69) u78 78)⟩,⟨Z1082,(R Z5784 u117 117),Z1082,Z1082⟩,⟨(R u107 (R u99 Z2226 99) 107),(R Z6710 u116 116),(R u107 (R u99 Z2226 99) 107),(R u107 (R u99 Z2226 99) 107)⟩,Z3470⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z5362 u90 90) u127 127),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5998,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R Z2503 u108 108),Z7053,(R Z2503 u108 108),(R Z2503 u108 108)⟩,(R Z4239 u117 117)⟩,⟨⟨Z663,Z5566,Z663,Z663⟩,⟨(R u65 Z1694 65),Z6232,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2826,(R (R Z7535 u95 95) u108 108),Z2826,Z2826⟩,Z4777⟩,⟨⟨(R u65 Z854 65),Z5667,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),Z6462,(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,(R u126 Z3195 126),(R Z4902 u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29718 ok29718)
