import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s37349 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3441021) (lf 738675003700232200) (lf 90117)) (node (lf 1026915284114751620) (lf 1116978477548617756) (lf 101166210138144) (lf 1026915284114751620)) (node (lf 129756131049612) (lf 8456585274) (lf 129756131049612) (lf 129756131049612)) (node (lf 131407076245678) (lf 1130494775867523092) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1155085) (lf 11543085067) (lf 118753161936904) (lf 1155085)) (node (lf 8707709976289488437388) (lf 112157300195368) (lf 8781623046772594769956) (lf 8707709976289488437388)) (node (lf 134154915848340) (lf 13690912844) (lf 134154915848340) (lf 134154915848340)) (node (lf 1007723) (lf 16845832224) (lf 1007723) (lf 1007723))) (node (node (lf 10403111059) (lf 1026930672914726923) (lf 8560081960708442816524) (lf 10403111059)) (node (lf 34638576115755) (lf 9150485875051465343020) (lf 114361557975110) (lf 34638576115755)) (node (lf 69825498701915) (lf 8456585302) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195163) (lf 1130525563669954602) (lf 3195163) (lf 3195163))) (node (node (lf 86321998758028) (lf 85767678656540) (lf 936831191234117654) (lf 86321998758028)) (node (lf 98530627489893313900199942) (lf 136347495612468) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 61029808136231) (lf 137998775795720) (lf 61029808136231) (lf 61029808136231)) (node (lf 3244363) (lf 134706147213382) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1138823) (lf 85771235573788) (lf 122052099178504) (lf 1138823)) (node (lf 57727649128487) (lf 10469851164) (lf 127555697704992) (lf 57727649128487)) (node (lf 14966972619) (lf 1116998268757917760) (lf 14966972619) (lf 14966972619)) (node (lf 2007267) (lf 1130488178931875862) (lf 2007267) (lf 2007267))) (node (node (lf 7527046286980775231620) (lf 125351036878859) (lf 1071975465952673800) (lf 7527046286980775231620)) (node (lf 11745452199) (lf 737320) (lf 972878685722574886) (lf 11745452199)) (node (lf 53332287348809) (lf 9150611993433217990732) (lf 53332287348809) (lf 53332287348809)) (node (lf 1153058959936815292) (lf 1103478676735262756) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 1237015) (lf 123154362794070) (lf 675621312529612820) (lf 1237015)) (node (lf 11732417495893935505438) (lf 1116987273641639980) (lf 114354578571332) (lf 11732417495893935505438)) (node (lf 1843297) (lf 8456585306) (lf 1843297) (lf 1843297)) (node (lf 3195179) (lf 1103509463866605616) (lf 3195179) (lf 3195179))) (node (node (lf 10671579287) (lf 85767678754844) (lf 7969741119849947774998) (lf 10671579287)) (node (lf 48933703852101) (lf 868404) (lf 48933703852101) (lf 48933703852101)) (node (lf 66527500755045) (lf 16442228744) (lf 66527500755045) (lf 66527500755045)) (node (lf 3359067) (lf 1103509466953613406) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1409392645) (lf 10469212171) (lf 91264028819464) (lf 1409392645)) (node (lf 90068884532267569981440010) (lf 11543085096) (lf 1044957166320730144) (lf 90068884532267569981440010)) (node (lf 123709085556881) (lf 136352327729216) (lf 123709085556881) (lf 123709085556881)) (node (lf 958565) (lf 137998776188950) (lf 958565) (lf 958565))) (node (node (lf 1695883) (lf 116557292929082) (lf 7969660049559096819724) (lf 1695883)) (node (lf 864788446912544912) (lf 16643981352) (lf 101166478835754) (lf 864788446912544912)) (node (lf 136904298930389) (lf 1117009263874228308) (lf 136904298930389) (lf 136904298930389)) (node (lf 3227907) (lf 1130534359360454692) (lf 3227907) (lf 3227907))) (node (node (lf 1261056276323024916) (lf 9329164378) (lf 972858889278324756) (lf 1261056276323024916)) (node (lf 106115557171377) (lf 94566456573996) (lf 8191327257303536304202) (lf 106115557171377)) (node (lf 6913040483) (lf 15301689444) (lf 6913040483) (lf 6913040483)) (node (lf 3506485) (lf 134705745166440) (lf 3506485) (lf 3506485))) (node (node (lf 6510092321) (lf 7379562406379015110684) (lf 999881586957123606) (lf 6510092321)) (node (lf 127557846040777) (lf 1008918473160097850) (lf 127557846040777) (lf 127557846040777)) (node (lf 136355080093896) (lf 1103463281961631756) (lf 136355080093896) (lf 136355080093896)) (node (lf 3457381) (lf 972854491231649800) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1368199) (lf 1138728) (lf 972874282441244680) (lf 1368199)) (node (lf 97318390292621) (lf 7114014760) (lf 8560081973902582349860) (lf 97318390292621)) (node (lf 14295916739) (lf 123158724870216) (lf 14295916739) (lf 14295916739)) (node (lf 2039929) (lf 1130507970409906202) (lf 2039929) (lf 2039929))) (node (node (lf 3288604689) (lf 136348770959418) (lf 6493992581253686394892) (lf 3288604689)) (node (lf 12416606359) (lf 918828887084318764) (lf 972874282441408560) (lf 12416606359)) (node (lf 104576584825608357357895706) (lf 136347495645270) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3293453) (lf 1103500667102363686) (lf 3293453) (lf 3293453))) (node (node (lf 86871888846986) (lf 868363) (lf 999880487445495828) (lf 86871888846986)) (node (lf 15235375299) (lf 112156226453556) (lf 15235375299) (lf 15235375299)) (node (lf 107598678076773038304280612) (lf 137999045009434) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3506497) (lf 134704133701700) (lf 3506497) (lf 3506497))) (node (node (lf 15235113123) (lf 918820093004709916) (lf 828753601236353050) (lf 15235113123)) (node (lf 51132727140427) (lf 8456421434) (lf 51132727140427) (lf 51132727140427)) (node (lf 7315742765) (lf 134699570216972) (lf 7315742765) (lf 7315742765)) (node (lf 3424627) (lf 693636807732150280) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 548871) (lf 3359103) (lf 972862187813158920) (lf 548871)) (node (lf 10846892702916925472774) (lf 10469720092) (lf 1044926379994693664) (lf 10846892702916925472774)) (node (lf 5436465223) (lf 900825484362317888) (lf 5436465223) (lf 5436465223)) (node (lf 1007735) (lf 134702523645972) (lf 1007735) (lf 1007735))) (node (node (lf 81000834017446539126980612) (lf 9060171828) (lf 111055641034760) (lf 81000834017446539126980612)) (node (lf 4228259887) (lf 1008922871206674472) (lf 828755801064947750) (lf 4228259887)) (node (lf 52232641470535) (lf 112157300310092) (lf 52232641470535) (lf 52232641470535)) (node (lf 1007709) (lf 16844898336) (lf 1007709) (lf 1007709))) (node (node (lf 1220629) (lf 112156226453515) (lf 999900281742016524) (lf 1220629)) (node (lf 11585104751532957909034) (lf 8412634126500250615852) (lf 130854232637510) (lf 11585104751532957909034)) (node (lf 52232909938767) (lf 1026943867054456922) (lf 52232909938767) (lf 52232909938767)) (node (lf 3522845) (lf 134702523875376) (lf 3522845) (lf 3522845))) (node (node (lf 103364630315148) (lf 10469310492) (lf 6125057705276382412822) (lf 103364630315148)) (node (lf 98531217821735768159698950) (lf 737332) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407277777123) (lf 134701180551176) (lf 131407277777123) (lf 131407277777123)) (node (lf 3211601) (lf 1130525565817438282) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1204363) (lf 918820090991050763) (lf 765702099425329160) (lf 1204363)) (node (lf 57727112224777) (lf 1116978477951549468) (lf 118753161936928) (lf 57727112224777)) (node (lf 1712209) (lf 8412724209487914467392) (lf 1712209) (lf 1712209)) (node (lf 2023651) (lf 1130493676490096662) (lf 2023651) (lf 2023651))) (node (node (lf 253959) (lf 1138740) (lf 5682263784414951669772) (lf 253959)) (node (lf 16040452263) (lf 15033172008) (lf 972868784883269670) (lf 16040452263)) (node (lf 5973401673) (lf 1117004865827848268) (lf 5973401673) (lf 5973401673)) (node (lf 69826438225983) (lf 1130507971080994852) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10671546515) (lf 704523) (lf 8191029990041315360788) (lf 10671546515)) (node (lf 12953575599) (lf 11543461932) (lf 1044949469739221060) (lf 12953575599)) (node (lf 53332689952801) (lf 8486529217773582450784) (lf 53332689952801) (lf 53332689952801)) (node (lf 3440941) (lf 138001461477438) (lf 3440941) (lf 3440941))) (node (node (lf 14966579351) (lf 10469408796) (lf 792716002353086486) (lf 14966579351)) (node (lf 48933166948361) (lf 136347898544180) (lf 48933166948361) (lf 48933166948361)) (node (lf 66527500754985) (lf 134703730999304) (lf 66527500754985) (lf 66527500754985)) (node (lf 3490139) (lf 1103512766159634536) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4630683653) (lf 94560953106443) (lf 999890383049900040) (lf 4630683653)) (node (lf 95668988559498) (lf 109955995041832) (lf 7010510435711887654948) (lf 95668988559498)) (node (lf 941365585509941392) (lf 918844281186779208) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2007269) (lf 1103500666028621846) (lf 2007269) (lf 2007269))) (node (node (lf 1433759) (lf 6040272907) (lf 828744804203675660) (lf 1433759)) (node (lf 105564995944592) (lf 864785690750517292) (lf 1071950177185087530) (lf 105564995944592)) (node (lf 136354476007636) (lf 8486529211176512684116) (lf 136354476007636) (lf 136354476007636)) (node (lf 3350935) (lf 101166210785318) (lf 3350935) (lf 3350935))) (node (node (lf 32437539397651) (lf 15033171979) (lf 6493992585651732906004) (lf 32437539397651)) (node (lf 1153027620231151800) (lf 112155286782004) (lf 8781695128555888640080) (lf 1153027620231151800)) (node (lf 15369789635) (lf 15435907174) (lf 15369789635) (lf 15369789635)) (node (lf 3440955) (lf 134702925660222) (lf 3440955) (lf 3440955))) (node (node (lf 2885984291) (lf 8412580074508629049372) (lf 972859988790263830) (lf 2885984291)) (node (lf 58829979639883) (lf 1117004865827602490) (lf 58829979639883) (lf 58829979639883)) (node (lf 59930564976683) (lf 1130488178260787212) (lf 59930564976683) (lf 59930564976683)) (node (lf 3424615) (lf 693635708220506120) (lf 3424615) (lf 3424615)))) (node (node (node (lf 40134926016521) (lf 94561490010123) (lf 12348588040) (lf 40134926016521)) (node (lf 130303739125901) (lf 105558888153128) (lf 101166076182564) (lf 130303739125901)) (node (lf 48933972369477) (lf 13422641224) (lf 48933972369477) (lf 48933972369477)) (node (lf 1693419988130267224) (lf 1130517866014703642) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 14026940557) (lf 1026926277485690944) (lf 8560027917512914272268) (lf 14026940557)) (node (lf 16577405095) (lf 94565114003500) (lf 8191327243009885143088) (lf 16577405095)) (node (lf 6241869909) (lf 123152416637014) (lf 6241869909) (lf 6241869909)) (node (lf 3244303) (lf 1103509463195516966) (lf 3244303) (lf 3244303))) (node (node (lf 18143888236565) (lf 16643981323) (lf 1044916484390305812) (lf 18143888236565)) (node (lf 46734412161093) (lf 1117004865827602484) (lf 46734412161093) (lf 46734412161093)) (node (lf 130307766132901) (lf 138000118751274) (lf 130307766132901) (lf 130307766132901)) (node (lf 3195205) (lf 134705073340484) (lf 3195205) (lf 3195205))) (node (node (lf 55528894275619) (lf 954848888949997596) (lf 101165405093914) (lf 55528894275619)) (node (lf 42336231399437) (lf 7114276922) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906676941) (lf 1130525561656688652) (lf 15906676941) (lf 15906676941)) (node (lf 3375481) (lf 792716001010696200) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 548883) (lf 3506559) (lf 96760244731912) (lf 548883)) (node (lf 11745419427) (lf 8486511165991677591580) (lf 972874282441244704) (lf 11745419427)) (node (lf 6375989323) (lf 7822338327135587500096) (lf 6375989323) (lf 6375989323)) (node (lf 1007699) (lf 137998641954836) (lf 1007699) (lf 1007699))) (node (node (lf 95118293049477) (lf 105562444922932) (lf 127550328717320) (lf 95118293049477)) (node (lf 7449468971) (lf 123151745466408) (lf 792724798580326438) (lf 7449468971)) (node (lf 103367511432038939215151174) (lf 8412724216084984234060) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056429) (lf 138003205521440) (lf 2056429) (lf 2056429))) (node (node (lf 5704687637) (lf 13690830859) (lf 1071933684510670860) (lf 5704687637)) (node (lf 12953559213) (lf 918828890439909420) (lf 1044949475108126800) (lf 12953559213)) (node (lf 69825364418639) (lf 1117015860944044122) (lf 69825364418639) (lf 69825364418639)) (node (lf 3162407) (lf 138000521003056) (lf 3162407) (lf 3162407))) (node (node (lf 4228128799) (lf 7822194192156302082076) (lf 7969732112650693017622) (lf 4228128799)) (node (lf 57729259987013) (lf 15033172020) (lf 57729259987013) (lf 57729259987013)) (node (lf 135805324288167) (lf 134701583253512) (lf 135805324288167) (lf 135805324288167)) (node (lf 3391829) (lf 1103509466014089296) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1597587) (lf 954848892238331932) (lf 90164517175304) (lf 1597587)) (node (lf 1400875) (lf 918828887084204072) (lf 114354578571296) (lf 1400875)) (node (lf 12396576851988690042896) (lf 9150593972437638709312) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2056403) (lf 1103478675795738646) (lf 2056403) (lf 2056403))) (node (node (lf 81605370723245044590002182) (lf 8456142859) (lf 6272559594774731063308) (lf 81605370723245044590002182)) (node (lf 35737416605737) (lf 1117018059967332392) (lf 999890383050162214) (lf 35737416605737)) (node (lf 66526426865737) (lf 1117004866230616140) (lf 66526426865737) (lf 66526426865737)) (node (lf 14093884496544365527102) (lf 1130514568150859812) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 5972877333) (lf 123154631229530) (lf 693635711173345300) (lf 5972877333)) (node (lf 35738356162593) (lf 9150593961442522431532) (lf 1071967769371164742) (lf 35738356162593)) (node (lf 12986944727638820388896) (lf 126458870415456) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3211569) (lf 134703731900490) (lf 3211569) (lf 3211569))) (node (node (lf 6509830175) (lf 918820090991296540) (lf 936849887629803542) (lf 6509830175)) (node (lf 57729796874249) (lf 105560230330426) (lf 57729796874249) (lf 57729796874249)) (node (lf 57731139051561) (lf 134704670638088) (lf 57731139051561) (lf 57731139051561)) (node (lf 3408225) (lf 693631310173929480) (lf 3408225) (lf 3408225)))) (node (node (node (lf 11074183301) (lf 105562444922920) (lf 93463186325512) (lf 11074183301)) (node (lf 24741897609229) (lf 123151745187880) (lf 7969759141945038684196) (lf 24741897609229)) (node (lf 1728595) (lf 8265096218100487585864) (lf 1728595) (lf 1728595)) (node (lf 8121147495) (lf 1130531059885998102) (lf 8121147495) (lf 8121147495))) (node (node (lf 1187857) (lf 125353654517818) (lf 693631313126834188) (lf 1187857)) (node (lf 1466531) (lf 94564040212524) (lf 101166881472560) (lf 1466531)) (node (lf 52233044189259) (lf 14227947604) (lf 52233044189259) (lf 52233044189259)) (node (lf 3178761) (lf 1130507971215212582) (lf 3178761) (lf 3178761))) (node (node (lf 50031738740763) (lf 125353386295396) (lf 828759098391920660) (lf 50031738740763)) (node (lf 1597507) (lf 8456192052) (lf 1597507) (lf 1597507)) (node (lf 1035953273856082082) (lf 16643981418) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3211583) (lf 1130517868430622782) (lf 3211583) (lf 3211583))) (node (node (lf 11208532131) (lf 864776898818342940) (lf 8560262110191096102934) (lf 11208532131)) (node (lf 99740291233317385855918090) (lf 116555346772026) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 58830516477995) (lf 1130494775330652172) (lf 58830516477995) (lf 58830516477995)) (node (lf 3457387) (lf 792714901499052040) (lf 3457387) (lf 3457387)))) (node (node (node (lf 106507) (lf 954857684640038923) (lf 118759604551688) (lf 106507)) (node (lf 130304007577741) (lf 12885426216) (lf 90164651655204) (lf 130304007577741)) (node (lf 102762974726248130400632852) (lf 8486457149184428113996) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136904835801273) (lf 137999715434528) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1812111379) (lf 1116998268757737479) (lf 765688907030675468) (lf 1812111379)) (node (lf 855785096216887446) (lf 864785692495446060) (lf 972881985465417790) (lf 855785096216887446)) (node (lf 6510321741) (lf 15301640278) (lf 6510321741) (lf 6510321741)) (node (lf 3227927) (lf 1103478677137915946) (lf 3227927) (lf 3227927))) (node (node (lf 18143888187405) (lf 1138814) (lf 693636810550755350) (lf 18143888187405)) (node (lf 55531042021381) (lf 1008922871206674484) (lf 55531042021381) (lf 55531042021381)) (node (lf 1099008066820260004) (lf 138002668888144) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3211591) (lf 138004682096708) (lf 3211591) (lf 3211591))) (node (node (lf 55528894341157) (lf 116558702215196) (lf 101166075904032) (lf 55528894341157)) (node (lf 51132458639373) (lf 15033172026) (lf 51132458639373) (lf 51132458639373)) (node (lf 69826438324327) (lf 1103464382010146836) (lf 69826438324327) (lf 69826438324327)) (node (lf 3473785) (lf 82468069883912) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1138821) (lf 774704900767711243) (lf 4697882632) (lf 1138821)) (node (lf 26940786663461) (lf 1008892086894460956) (lf 12348604448) (lf 26940786663461)) (node (lf 7449862223) (lf 116561118134336) (lf 7449862223) (lf 7449862223)) (node (lf 679987) (lf 1103500665894404116) (lf 679987) (lf 679987))) (node (node (lf 6346382602072256233604) (lf 9060401204) (lf 999913472794427400) (lf 6346382602072256233604)) (node (lf 11879702699) (lf 8456421416) (lf 101166210383910) (lf 11879702699)) (node (lf 53332287348821) (lf 9150593979034708475980) (lf 53332287348821) (lf 53332287348821)) (node (lf 2105533) (lf 138004682096672) (lf 2105533) (lf 2105533))) (node (node (lf 85771907383428) (lf 1117009264881107028) (lf 6051207677487115059220) (lf 85771907383428)) (node (lf 1564735) (lf 9150539918246993887276) (lf 1044957171689521246) (lf 1564735)) (node (lf 15034212510) (lf 126450951569498) (lf 15034212510) (lf 15034212510)) (node (lf 3309863) (lf 1103496269726875696) (lf 3309863) (lf 3309863))) (node (node (lf 6375596059) (lf 85765799706652) (lf 6494001593950499291158) (lf 6375596059)) (node (lf 44535120453641) (lf 15301640244) (lf 44535120453641) (lf 44535120453641)) (node (lf 1108013067185963174) (lf 16443179016) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3539285) (lf 1103509466550960216) (lf 3539285) (lf 3539285)))) (node (node (node (lf 872488965) (lf 1026906486007955484) (lf 1044925280483049480) (lf 872488965)) (node (lf 58827831894059) (lf 1008900880973791272) (lf 999913472794427424) (lf 58827831894059)) (node (lf 123709085573325) (lf 1026926276613275712) (lf 123709085573325) (lf 123709085573325)) (node (lf 1728691) (lf 1130507970141470742) (lf 1728691) (lf 1728691))) (node (node (lf 1433745) (lf 109955995090955) (lf 666609715228344332) (lf 1433745)) (node (lf 11215908654132681342992) (lf 126452293746728) (lf 8560289140584953397286) (lf 11215908654132681342992)) (node (lf 6510288969) (lf 116555346788436) (lf 6510288969) (lf 6510288969)) (node (lf 141303889002688) (lf 1130525563267301412) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 2214764553) (lf 737287) (lf 101165002129428) (lf 2214764553)) (node (lf 106115691421881) (lf 1026915281496997932) (lf 999917870841004102) (lf 106115691421881)) (node (lf 123709958062288) (lf 15033417824) (lf 123709958062288) (lf 123709958062288)) (node (lf 3375413) (lf 134704671424600) (lf 3375413) (lf 3375413))) (node (node (lf 53328528777233) (lf 1035913683047759900) (lf 7969849206241004863510) (lf 53328528777233)) (node (lf 127557846040777) (lf 109957203165242) (lf 127557846040777) (lf 127557846040777)) (node (lf 136904835915977) (lf 134705744510984) (lf 136904835915977) (lf 136904835915977)) (node (lf 3539297) (lf 101164465094664) (lf 3539297) (lf 3539297)))) (node (node (node (lf 188423) (lf 126450682626059) (lf 101166881308680) (lf 188423)) (node (lf 11068532859376786292748) (lf 8456142888) (lf 792723699068698660) (lf 11068532859376786292748)) (node (lf 6107619411) (lf 13422477384) (lf 6107619411) (lf 6107619411)) (node (lf 7986798679) (lf 1130494776270176282) (lf 7986798679) (lf 7986798679))) (node (node (lf 5435957261) (lf 9329000506) (lf 101164465258508) (lf 5435957261)) (node (lf 11363716796102272647188) (lf 1116987273641361452) (lf 999900284157935664) (lf 11363716796102272647188)) (node (lf 52232909840411) (lf 123151745499222) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326217) (lf 137999849930790) (lf 3326217) (lf 3326217))) (node (node (lf 85232590957989897477251082) (lf 1117019160754192486) (lf 999900282278887444) (lf 85232590957989897477251082)) (node (lf 5570617411) (lf 1116998268757737524) (lf 5570617411) (lf 5570617411)) (node (lf 59930430971973) (lf 16845283336) (lf 59930430971973) (lf 59930430971973)) (node (lf 3350935) (lf 1130534361105285182) (lf 3350935) (lf 3350935))) (node (node (lf 11476983971) (lf 918820091662532636) (lf 738675003700281370) (lf 11476983971)) (node (lf 112163810721930) (lf 6040502330) (lf 112163810721930) (lf 112163810721930)) (node (lf 109412288176132714901618730) (lf 134702523580428) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3342703) (lf 936830091722391560) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1155211) (lf 1008900883859898412) (lf 972881979022753800) (lf 1155211)) (node (lf 8707709976289488486564) (lf 112155958018088) (lf 1071946878650187812) (lf 8707709976289488486564)) (node (lf 119311307530389) (lf 954875279644983372) (lf 119311307530389) (lf 119311307530389)) (node (lf 9187586568371679461560) (lf 134701985955872) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10134659219) (lf 109960223178824) (lf 7969759128750899150860) (lf 10134659219)) (node (lf 1107989974287171734) (lf 9150449846254446313516) (lf 118759604551748) (lf 1107989974287171734)) (node (lf 6241755165) (lf 1117019159478976598) (lf 6241755165) (lf 6241755165)) (node (lf 3408153) (lf 138000118349866) (lf 3408153) (lf 3408153))) (node (node (lf 86322065875085) (lf 85765799608348) (lf 101165136347158) (lf 86322065875085)) (node (lf 47833655337027) (lf 6040502324) (lf 47833655337027) (lf 47833655337027)) (node (lf 61029942616103) (lf 137998104625160) (lf 61029942616103) (lf 61029942616103)) (node (lf 3342663) (lf 134704670638150) (lf 3342663) (lf 3342663))) (node (node (lf 94569074278532) (lf 1008892084881113116) (lf 972867685371379744) (lf 94569074278532)) (node (lf 130306155323533) (lf 126450951569466) (lf 130306155323533) (lf 130306155323533)) (node (lf 13503516619794991923246) (lf 134700106776596) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3219847) (lf 999881586956746760) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 155653) (lf 3473789) (lf 765696601867108360) (lf 155653)) (node (lf 125355869642884) (lf 85770363387932) (lf 91264163037216) (lf 125355869642884)) (node (lf 129756332400780) (lf 16643981370) (lf 129756332400780) (lf 129756332400780)) (node (lf 16040706222) (lf 1130496974890811412) (lf 16040706222) (lf 16040706222))) (node (node (lf 42334217805837) (lf 1116987274916986924) (lf 122052099473416) (lf 42334217805837)) (node (lf 1433647) (lf 13690830888) (lf 8560289139485441769508) (lf 1433647)) (node (lf 52232775721031) (lf 1117004865827684428) (lf 52232775721031) (lf 52232775721031)) (node (lf 1007707) (lf 138001460477984) (lf 1007707) (lf 1007707))) (node (node (lf 12013723795) (lf 13422878792) (lf 8781442889593360089100) (lf 12013723795)) (node (lf 34638576115739) (lf 7822338316140471222316) (lf 118759604551750) (lf 34638576115739)) (node (lf 69825498701911) (lf 16643981398) (lf 69825498701911) (lf 69825498701911)) (node (lf 3277083) (lf 1103509463463952426) (lf 3277083) (lf 3277083))) (node (node (lf 103364630364308) (lf 85767947091996) (lf 972859988789952534) (lf 103364630364308)) (node (lf 98531217785703672605851654) (lf 8456421428) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 65427854647335) (lf 137999044263944) (lf 65427854647335) (lf 65427854647335)) (node (lf 3260747) (lf 138004682096710) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1204359) (lf 864776899690758172) (lf 127550328406024) (lf 1204359)) (node (lf 57727112241161) (lf 85770363551772) (lf 972881979022753824) (lf 57727112241161)) (node (lf 16040714443) (lf 105561572687936) (lf 16040714443) (lf 16040714443)) (node (lf 2007251) (lf 134700240994326) (lf 2007251) (lf 2007251))) (node (node (lf 253969) (lf 126452897726516) (lf 1044957166320730120) (lf 253969)) (node (lf 12819226795) (lf 8456454184) (lf 999900283486847014) (lf 12819226795)) (node (lf 66526963769431) (lf 1026932873683042380) (lf 66526963769431) (lf 66526963769431)) (node (lf 69826975227999) (lf 1130500274499485732) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 5838659603) (lf 123151745466379) (lf 675621312663830548) (lf 5838659603)) (node (lf 96114251527134608856825886) (lf 1008900880974168108) (lf 118753161953348) (lf 96114251527134608856825886)) (node (lf 53332690051153) (lf 16643981402) (lf 53332690051153) (lf 53332690051153)) (node (lf 3244331) (lf 1130531061630828592) (lf 3244331) (lf 3244331))) (node (node (lf 12819095707) (lf 85767947190300) (lf 8191102048734865047574) (lf 12819095707)) (node (lf 57729796874309) (lf 8456585268) (lf 57729796874309) (lf 57729796874309)) (node (lf 57731273498697) (lf 16844881928) (lf 57731273498697) (lf 57731273498697)) (node (lf 3391835) (lf 1071978764957499486) (lf 3391835) (lf 3391835)))) (node (node (node (lf 2483134469) (lf 10470121500) (lf 91264163037192) (lf 2483134469)) (node (lf 783720904639398026) (lf 1116987273641295912) (lf 1071978764487606304) (lf 783720904639398026)) (node (lf 123709085524113) (lf 12885934144) (lf 123709085524113) (lf 123709085524113)) (node (lf 958549) (lf 1130514567211335702) (lf 958549) (lf 958549))) (node (node (lf 1302663) (lf 116553870163979) (lf 8191020978444014092300) (lf 1302663)) (node (lf 105564995961004) (lf 1032232) (lf 972878685991010346) (lf 105564995961004)) (node (lf 136903762026697) (lf 8412724220483030745172) (lf 136903762026697) (lf 136903762026697)) (node (lf 3252619) (lf 1130496976098770982) (lf 3252619) (lf 3252619))) (node (node (lf 1261056275651919880) (lf 1026943869403299936) (lf 999880487445200916) (lf 1261056275651919880)) (node (lf 141300197695665) (lf 136350985551916) (lf 8781650089261079969866) (lf 141300197695665)) (node (lf 7181475939) (lf 125352782151780) (lf 7181475939) (lf 7181475939)) (node (lf 3522869) (lf 138004682702958) (lf 3522869) (lf 3522869))) (node (node (lf 87046201075363972919820304) (lf 7527136358968959959068) (lf 1044917583901917206) (lf 87046201075363972919820304)) (node (lf 1663051) (lf 1035940071326974010) (lf 1663051) (lf 1663051)) (node (lf 136355080077512) (lf 1130484879725854732) (lf 136355080077512) (lf 136355080077512)) (node (lf 3506533) (lf 999876089398525960) (lf 3506533) (lf 3506533)))) (node (node (node (lf 4899020805) (lf 136348770959400) (lf 999895880608120840) (lf 4899020805)) (node (lf 130304007577771) (lf 475176) (lf 8781442902787499622436) (lf 130304007577771)) (node (lf 14295916691) (lf 9150593976835685220424) (lf 14295916691) (lf 14295916691)) (node (lf 13872496543863466164312) (lf 137999044608026) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 5436088337) (lf 9060728890) (lf 7453223273088327909388) (lf 5436088337)) (node (lf 12819308711) (lf 954857684640153644) (lf 972874282441424944) (lf 12819308711)) (node (lf 104576584816600607743361050) (lf 8456454230) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3326221) (lf 1130522264866586662) (lf 3326221) (lf 3326221))) (node (node (lf 85772310036618) (lf 1138794) (lf 936830091722801172) (lf 85772310036618)) (node (lf 124258908455107) (lf 1008918473160097844) (lf 124258908455107) (lf 124258908455107)) (node (lf 107598678058756990325784612) (lf 137999716098084) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3522881) (lf 138002668585028) (lf 3522881) (lf 3522881))) (node (node (lf 8338730055520019054755) (lf 112160655638556) (lf 747682205236772890) (lf 8338730055520019054755)) (node (lf 59928820162635) (lf 123151745499194) (lf 59928820162635) (lf 59928820162635)) (node (lf 7315693645) (lf 137998105100300) (lf 7315693645) (lf 7315693645)) (node (lf 3473779) (lf 82465519747080) (lf 3473779) (lf 3473779))))) (node (node (node (node (lf 286731) (lf 3383707) (lf 1071941381091704840) (lf 286731)) (node (lf 88859811084653856798556166) (lf 1116978477548650524) (lf 93463186325536) (lf 88859811084653856798556166)) (node (lf 6376005711) (lf 8265042170506912530496) (lf 6376005711) (lf 6376005711)) (node (lf 974947) (lf 138001058529300) (lf 974947) (lf 974947))) (node (node (lf 81000834017453136398098442) (lf 3892740107) (lf 114354578571272) (lf 81000834017453136398098442)) (node (lf 7449485359) (lf 1026937269984591912) (lf 765703200816054310) (lf 7449485359)) (node (lf 47834326425623) (lf 13690945612) (lf 47834326425623) (lf 47834326425623)) (node (lf 893021) (lf 138002265882656) (lf 893021) (lf 893021))) (node (node (lf 3556941843) (lf 112159514902604) (lf 1044936278015803404) (lf 3556941843)) (node (lf 11585104751532957909018) (lf 918828889097732140) (lf 972888582535184458) (lf 11585104751532957909018)) (node (lf 69825364451415) (lf 1035951066443415642) (lf 69825364451415) (lf 69825364451415)) (node (lf 3178785) (lf 1103486374122078256) (lf 3178785) (lf 3178785))) (node (node (lf 1302559) (lf 85770363011100) (lf 6493992586751244533782) (lf 1302559)) (node (lf 1646665) (lf 136347495645236) (lf 1646665) (lf 1646665)) (node (lf 128108608643239) (lf 137999715434504) (lf 128108608643239) (lf 128108608643239)) (node (lf 3244369) (lf 1103509465611436106) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1335435) (lf 954848888546885639) (lf 792723697592205320) (lf 1335435)) (node (lf 57727649128457) (lf 94561490010152) (lf 122052099473440) (lf 57727649128457)) (node (lf 53331750395977) (lf 8486511185782886891584) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023635) (lf 1103473178237517846) (lf 2023635) (lf 2023635))) (node (node (lf 385055) (lf 136348502523956) (lf 666609712812425228) (lf 385055)) (node (lf 16040583343) (lf 1117015860944044072) (lf 909818389160575014) (lf 16040583343)) (node (lf 8120901719) (lf 112158642618444) (lf 8120901719) (lf 8120901719)) (node (lf 14093884496544902529118) (lf 134701180813348) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 86871553228934) (lf 1138774) (lf 8559964871516177481748) (lf 86871553228934)) (node (lf 12953575583) (lf 94566456442924) (lf 999917870841004100) (lf 12953575583)) (node (lf 12986944728738600517712) (lf 125359358771296) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3457325) (lf 16443179076) (lf 3457325) (lf 3457325))) (node (node (lf 14966841503) (lf 1116978477548339228) (lf 7969786155846221561878) (lf 14966841503)) (node (lf 57729259970569) (lf 918839882200645690) (lf 57729259970569) (lf 57729259970569)) (node (lf 57731273269289) (lf 138002265882632) (lf 57731273269289) (lf 57731273269289)) (node (lf 3539291) (lf 1130534363923857512) (lf 3539291) (lf 3539291)))) (node (node (node (lf 4630814725) (lf 94567328481320) (lf 1044926379994693640) (lf 4630814725)) (node (lf 1417261) (lf 112155286732840) (lf 7969741127546529169444) (lf 1417261)) (node (lf 1008921229322190992) (lf 8265060189303468556360) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2007253) (lf 1130522263792844822) (lf 2007253) (lf 2007253))) (node (node (lf 1695903) (lf 9328869434) (lf 675616914483101708) (lf 1695903)) (node (lf 1466419) (lf 918828887084269612) (lf 7969903260431649685546) (lf 1466419)) (node (lf 136354006204616) (lf 125358553464916) (lf 136354006204616) (lf 136354006204616)) (node (lf 3449251) (lf 134702523793446) (lf 3449251) (lf 3449251))) (node (node (lf 50029725442067) (lf 15301927012) (lf 828752501322055700) (lf 50029725442067)) (node (lf 1153027620231151792) (lf 125351036928052) (lf 8781650096957661364312) (lf 1153027620231151792)) (node (lf 15369789603) (lf 136354877866086) (lf 15369789603) (lf 15369789603)) (node (lf 3473723) (lf 138001460543550) (lf 3473723) (lf 3473723))) (node (node (lf 2886000675) (lf 8486367050803601473564) (lf 999881586957139990) (lf 2886000675)) (node (lf 58829979607107) (lf 112158642372666) (lf 58829979607107) (lf 58829979607107)) (node (lf 61030076801099) (lf 137998104789004) (lf 61030076801099) (lf 61030076801099)) (node (lf 3457383) (lf 81366008102920) (lf 3457383) (lf 3457383)))) (node (node (node (lf 4899282953) (lf 94561892663307) (lf 12348604424) (lf 4899282953)) (node (lf 103915728511141) (lf 105559156588584) (lf 936849888569327652) (lf 103915728511141)) (node (lf 51132995624981) (lf 136352864600136) (lf 51132995624981) (lf 51132995624981)) (node (lf 141303956185305) (lf 1130525562596212762) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 14027202705) (lf 1035933476740448320) (lf 8781388846397831544844) (lf 14027202705)) (node (lf 12819259559) (lf 11543199788) (lf 8781650074967428808752) (lf 12819259559)) (node (lf 6241869901) (lf 15033172054) (lf 6241869901) (lf 6241869901)) (node (lf 3260687) (lf 1130531060959739942) (lf 3260687) (lf 3260687))) (node (node (lf 18143888236557) (lf 16644137080) (lf 8191327227616722354196) (lf 18143888236557)) (node (lf 55530505183301) (lf 112158642372660) (lf 55530505183301) (lf 55530505183301)) (node (lf 1099008067021611234) (lf 138001460928574) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3227973) (lf 138003608223812) (lf 3227973) (lf 3227973))) (node (node (lf 29140078370853) (lf 8412670146501176623132) (lf 999900282681540634) (lf 29140078370853)) (node (lf 51132727140421) (lf 737338) (lf 51132727140421) (lf 51132727140421)) (node (lf 15906676909) (lf 1103509461450686476) (lf 15906676909) (lf 15906676909)) (node (lf 3408249) (lf 101165136265224) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 548899) (lf 3539327) (lf 12348293128) (lf 548899)) (node (lf 15503515811) (lf 1008892085552283676) (lf 999895880608120864) (lf 15503515811)) (node (lf 7449731147) (lf 112163071557696) (lf 7449731147) (lf 7449731147)) (node (lf 1007667) (lf 137998641971220) (lf 1007667) (lf 1007667))) (node (node (lf 112710479093893) (lf 109960223064116) (lf 130849266253832) (lf 112710479093893)) (node (lf 4228243495) (lf 125351037157416) (lf 7969786164642314584102) (lf 4228243495)) (node (lf 103367511432038939215151126) (lf 8486511192379956658252) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056381) (lf 138003608223776) (lf 2056381) (lf 2056381))) (node (node (lf 46732801187861) (lf 1117004867103031372) (lf 8781650055176219508748) (lf 46732801187861)) (node (lf 12953559197) (lf 8412670155297269645356) (lf 999917876880851032) (lf 12953559197)) (node (lf 105785658228184424664121374) (lf 123153758814298) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3211559) (lf 134701986136112) (lf 3211559) (lf 3211559))) (node (node (lf 6375612447) (lf 774704903854850076) (lf 8191093041535610290198) (lf 6375612447)) (node (lf 40136939708425) (lf 1117015860944044084) (lf 40136939708425) (lf 40136939708425)) (node (lf 1108016365787996386) (lf 138000118136840) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3424597) (lf 1130531063778312272) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1597603) (lf 85771235803164) (lf 90164651393032) (lf 1597603)) (node (lf 58826892337187) (lf 954857684640038952) (lf 118753161953312) (lf 58826892337187)) (node (lf 12396644407632502292496) (lf 1008911878103760960) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2056371) (lf 1130500273559961622) (lf 2056371) (lf 2056371))) (node (node (lf 1187979) (lf 9329164340) (lf 6493920523659648335884) (lf 1187979)) (node (lf 35737416572945) (lf 125352782102568) (lf 1071947978161831974) (lf 35737416572945)) (node (lf 5973385289) (lf 116554273046612) (lf 5973385289) (lf 5973385289)) (node (lf 17249018081) (lf 1130517866685792292) (lf 17249018081) (lf 17249018081))) (node (node (lf 2214780937) (lf 125351037190155) (lf 738671705165398036) (lf 2214780937)) (node (lf 175926223028272) (lf 1026915280154820652) (lf 972891874627551302) (lf 175926223028272)) (node (lf 123710025179345) (lf 1035951068054077536) (lf 123710025179345) (lf 123710025179345)) (node (lf 3244337) (lf 138002266783818) (lf 3244337) (lf 3244337))) (node (node (lf 53330676293663) (lf 954848888547131420) (lf 972878684648833046) (lf 53330676293663)) (node (lf 57730333745161) (lf 12885426234) (lf 57730333745161) (lf 57730333745161)) (node (lf 66527500509225) (lf 138003205521416) (lf 66527500509225) (lf 66527500509225)) (node (lf 3440993) (lf 76967961526280) (lf 3440993) (lf 3440993)))) (node (node (node (lf 90169886736517) (lf 109960223064104) (lf 972870983906312200) (lf 90169886736517)) (node (lf 26941055082509) (lf 125351036878888) (lf 8560054952304818077732) (lf 26941055082509)) (node (lf 5839167571) (lf 116561655005256) (lf 5839167571) (lf 5839167571)) (node (lf 8121147479) (lf 1130534358420930582) (lf 8121147479) (lf 8121147479))) (node (node (lf 1140957193) (lf 126452897726522) (lf 7453178237092054122508) (lf 1140957193)) (node (lf 1466515) (lf 1008900880973856812) (lf 101166881488944) (lf 1466515)) (node (lf 51133398212635) (lf 116556689129556) (lf 51133398212635) (lf 51133398212635)) (node (lf 3211529) (lf 134701315031078) (lf 3211529) (lf 3211529))) (node (node (lf 50031738707987) (lf 125353654730852) (lf 101165002424340) (lf 50031738707987)) (node (lf 4765294659) (lf 918839882200645684) (lf 4765294659) (lf 4765294659)) (node (lf 1876069) (lf 1032298) (lf 1876069) (lf 1876069)) (node (lf 3244351) (lf 1130525565012131902) (lf 3244351) (lf 3244351))) (node (node (lf 11476967587) (lf 7527172387765978988572) (lf 8781623039076013375510) (lf 11476967587)) (node (lf 99740291233317385788735498) (lf 14227767354) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 109412288176133265261609034) (lf 1130496974353940492) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3539307) (lf 101165002031112) (lf 3539307) (lf 3539307)))) (node (node (node (lf 221195) (lf 94567060389932) (lf 122058139484168) (lf 221195)) (node (lf 103915460010125) (lf 954873077803057192) (lf 972867685371641892) (lf 103915460010125)) (node (lf 102762974708232082422267924) (lf 954875278302806092) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 9445854497302812360920) (lf 134701314785312) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1812127763) (lf 105561572507659) (lf 765688907164893196) (lf 1812127763)) (node (lf 1107989974287270054) (lf 8412580083304722071596) (lf 12348604484) (lf 1107989974287270054)) (node (lf 6510321693) (lf 1117018059967332438) (lf 6510321693) (lf 6510321693)) (node (lf 3277079) (lf 1130500274902138922) (lf 3277079) (lf 3277079))) (node (node (lf 10478164982626875818004) (lf 136348502573176) (lf 7969687076654419230742) (lf 10478164982626875818004)) (node (lf 97926090784102505085681668) (lf 1026937269984591924) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1099008067021611172) (lf 138003608412254) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3227975) (lf 138002265882694) (lf 3227975) (lf 3227975))) (node (node (lf 55528894275589) (lf 9150539909450900865052) (lf 90164517175328) (lf 55528894275589)) (node (lf 130306155323595) (lf 123153758814266) (lf 130306155323595) (lf 130306155323595)) (node (lf 69826438324303) (lf 1130485979774369812) (lf 69826438324303) (lf 69826438324303)) (node (lf 3506553) (lf 909809593067159560) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1204357) (lf 85770967089180) (lf 111055640723464) (lf 1204357)) (node (lf 22542605918217) (lf 125354795368476) (lf 114361557975072) (lf 22542605918217)) (node (lf 14027448523) (lf 954868682575216704) (lf 14027448523) (lf 14027448523)) (node (lf 111830139851395718072385586) (lf 1103509461987557396) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 7526974222789667537028) (lf 5771788299) (lf 1044949469739221000) (lf 7526974222789667537028)) (node (lf 11879702695) (lf 123151745499176) (lf 101166210400294) (lf 11879702695)) (node (lf 48934106603593) (lf 1008918475173527628) (lf 48934106603593) (lf 48934106603593)) (node (lf 2007277) (lf 1103473179177041956) (lf 2007277) (lf 2007277))) (node (node (lf 116558702747794) (lf 6040502279) (lf 6124994653782087483412) (lf 116558702747794)) (node (lf 69823350956091) (lf 1008900880974135340) (lf 1071978769453793374) (lf 69823350956091)) (node (lf 123160269275294) (lf 15435874394) (lf 123160269275294) (lf 123160269275294)) (node (lf 3408169) (lf 1130517867491098672) (lf 3408169) (lf 3408169))) (node (node (lf 4228112407) (lf 864776894657495068) (lf 828753600967917590) (lf 4228112407)) (node (lf 57730333745223) (lf 1117018059967332404) (lf 57730333745223) (lf 57730333745223)) (node (lf 1108016365787996326) (lf 16845832200) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3359063) (lf 1044953869060997208) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1409359877) (lf 1035913685531148316) (lf 792724797103849480) (lf 1409359877)) (node (lf 90067113590792198824411146) (lf 1026915279751708712) (lf 999917870841004064) (lf 90067113590792198824411146)) (node (lf 123709085573321) (lf 126456722931776) (lf 123709085573321) (lf 123709085573321)) (node (lf 9224480056518695862450) (lf 134700241289238) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1695889) (lf 109960491499578) (lf 666609715362562060) (lf 1695889)) (node (lf 11215908654132681310224) (lf 868392) (lf 8781650069469870669862) (lf 11215908654132681310224)) (node (lf 8120967257) (lf 14227783764) (lf 8120967257) (lf 8120967257)) (node (lf 3162371) (lf 1103509463061299236) (lf 3162371) (lf 3162371))) (node (node (lf 5972959253) (lf 1138778) (lf 81368424120340) (lf 5972959253)) (node (lf 106115691421873) (lf 126455380754476) (lf 1044953867785797702) (lf 106115691421873)) (node (lf 140752589668568) (lf 1117015861346893920) (lf 140752589668568) (lf 140752589668568)) (node (lf 3391797) (lf 118759604838488) (lf 3391797) (lf 3391797))) (node (node (lf 53330676293661) (lf 85769020981276) (lf 82468070260758) (lf 53330676293661)) (node (lf 14497218761) (lf 109958276907066) (lf 14497218761) (lf 14497218761)) (node (lf 136904835899593) (lf 138004279394312) (lf 136904835899593) (lf 136904835899593)) (node (lf 3375461) (lf 855760899175186440) (lf 3375461) (lf 3375461)))) (node (node (node (lf 319495) (lf 126453166161960) (lf 855780690384781320) (lf 319495)) (node (lf 11068532857727317475340) (lf 6040272936) (lf 7453277329477995986980) (lf 11068532857727317475340)) (node (lf 5839151171) (lf 1117002666804428872) (lf 5839151171) (lf 5839151171)) (node (lf 16712130791) (lf 1130496975293464602) (lf 16712130791) (lf 16712130791))) (node (node (lf 2214731785) (lf 1105978) (lf 76970511826956) (lf 2214731785)) (node (lf 1387172460461588500) (lf 94566456131628) (lf 1044936280431722544) (lf 1387172460461588500)) (node (lf 50033349713947) (lf 125351037190230) (lf 50033349713947) (lf 50033349713947)) (node (lf 3178765) (lf 1130514568285077542) (lf 3178765) (lf 3178765))) (node (node (lf 85232590957989897410068490) (lf 126452897923174) (lf 81368558632980) (lf 85232590957989897410068490)) (node (lf 5570650179) (lf 13422362676) (lf 5570650179) (lf 5570650179)) (node (lf 57731139018789) (lf 16442679304) (lf 57731139018789) (lf 57731139018789)) (node (lf 3375425) (lf 16442245188) (lf 3375425) (lf 3375425))) (node (node (lf 12013854883) (lf 918820091930968092) (lf 792718200034033690) (lf 12013854883)) (node (lf 113263322349706) (lf 123151745466426) (lf 113263322349706) (lf 113263322349706)) (node (lf 1941613) (lf 1103486371706159116) (lf 1941613) (lf 1941613)) (node (lf 3482023) (lf 972858889278226440) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1269899) (lf 1026915282100977708) (lf 999903577189629960) (lf 1269899)) (node (lf 8707655931444491223180) (lf 112156226453544) (lf 1071946878650204196) (lf 8707655931444491223180)) (node (lf 134154915848402) (lf 112156226535500) (lf 134154915848402) (lf 134154915848402)) (node (lf 9445854496202495295672) (lf 138000520839200) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 10403094675) (lf 109960223211592) (lf 8560054939110678544396) (lf 10403094675)) (node (lf 1107989973884518550) (lf 864785694911365164) (lf 122058139484228) (lf 1107989973884518550)) (node (lf 1826911) (lf 126452293746774) (lf 1826911) (lf 1826911)) (node (lf 3424537) (lf 138000118366250) (lf 3424537) (lf 3424537))) (node (node (lf 103914386186389) (lf 864776894657396764) (lf 855766396733489174) (lf 103914386186389)) (node (lf 47834058006599) (lf 123151745466420) (lf 47834058006599) (lf 47834058006599)) (node (lf 57731273252903) (lf 134700106678280) (lf 57731273252903) (lf 57731273252903)) (node (lf 3408201) (lf 138003205521478) (lf 3408201) (lf 3408201))) (node (node (lf 125355869642914) (lf 1026906483659030556) (lf 999889283538255904) (lf 125355869642914)) (node (lf 129756332400842) (lf 15435874362) (lf 129756332400842) (lf 129756332400842)) (node (lf 13503584176538181550126) (lf 137998641659924) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3375485) (lf 1044917583901540360) (lf 3375485) (lf 3375485)))))) (node (node (node (node (node (lf 286725) (lf 3506557) (lf 101165404733448) (lf 286725)) (node (lf 1368103) (lf 1026906483659063324) (lf 972868784883023904) (lf 1368103)) (node (lf 1695823) (lf 1032250) (lf 1695823) (lf 1695823)) (node (lf 131407076245678) (lf 1103478675661520916) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 80999653353768227677749252) (lf 94567060717612) (lf 127550328700936) (lf 80999653353768227677749252)) (node (lf 3288719403) (lf 1117004865827602472) (lf 8781650068370359042084) (lf 3288719403)) (node (lf 52232775720983) (lf 112158642454604) (lf 52232775720983) (lf 52232775720983)) (node (lf 1007675) (lf 16844881952) (lf 1007675) (lf 1007675))) (node (node (lf 14161207443) (lf 109960223506504) (lf 101164465569804) (lf 14161207443)) (node (lf 34638576050203) (lf 918828888023990316) (lf 122058139484230) (lf 34638576050203)) (node (lf 69825498701903) (lf 1032278) (lf 69825498701903) (lf 69825498701903)) (node (lf 3440925) (lf 1130531061228175402) (lf 3440925) (lf 3440925))) (node (node (lf 103364630364300) (lf 1008892084880736284) (lf 999881586956828694) (lf 103364630364300)) (node (lf 98531217821732469624815622) (lf 123151745499188) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108203214782563847118798918) (lf 16441933832) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3293515) (lf 1130517869235929162) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1335431) (lf 900805696441352220) (lf 130849265942536) (lf 1335431)) (node (lf 26940786647049) (lf 136349911810076) (lf 4698177568) (lf 26940786647049)) (node (lf 16040845519) (lf 12885639232) (lf 16040845519) (lf 16040845519)) (node (lf 2007219) (lf 137998775877654) (lf 2007219) (lf 2007219))) (node (node (lf 385041) (lf 1105972) (lf 1071978764487606280) (lf 385041)) (node (lf 16040452267) (lf 1026943867054456872) (lf 1044936279760633894) (lf 16040452267)) (node (lf 6510288983) (lf 126457528238156) (lf 6510288983) (lf 6510288983)) (node (lf 69826975227967) (lf 134702523777060) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 5838725143) (lf 125353386082390) (lf 7674521155976508391444) (lf 5838725143)) (node (lf 11732696719620923834398) (lf 1035922479141044268) (lf 127550328717380) (lf 11732696719620923834398)) (node (lf 53332690051105) (lf 1032282) (lf 53332690051105) (lf 53332690051105)) (node (lf 3309867) (lf 1103512762401538096) (lf 3309867) (lf 3309867))) (node (node (lf 14966579355) (lf 1008892084880834588) (lf 8781415873493153955862) (lf 14966579355)) (node (lf 44535120437257) (lf 16643981364) (lf 44535120437257) (lf 44535120437257)) (node (lf 57731273498665) (lf 16442245128) (lf 57731273498665) (lf 57731273498665)) (node (lf 3440987) (lf 1130534363252768862) (lf 3440987) (lf 3440987)))) (node (node (node (lf 4630618117) (lf 1116978478555529244) (lf 936839987327189000) (lf 4630618117)) (node (lf 95669055742090) (lf 94566456066088) (lf 6494001601647080685604) (lf 95669055742090)) (node (lf 1008921229322191048) (lf 1116998269160849472) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 958517) (lf 1103496267982045206) (lf 958517) (lf 958517))) (node (node (lf 1433735) (lf 5771837451) (lf 8559955859918876213260) (lf 1433735)) (node (lf 97318457409680) (lf 136347898544168) (lf 972870983906525226) (lf 97318457409680)) (node (lf 136904298930377) (lf 123159530176596) (lf 136904298930377) (lf 136904298930377)) (node (lf 3293443) (lf 1103478676869480486) (lf 3293443) (lf 3293443))) (node (node (lf 1261056276323008520) (lf 1026943869671735392) (lf 1071938082556870676) (lf 1261056276323008520)) (node (lf 869299194305118384) (lf 11543756844) (lf 8781695125257353756746) (lf 869299194305118384)) (node (lf 7181492323) (lf 136354743648356) (lf 7181492323) (lf 7181492323)) (node (lf 3359035) (lf 134702925643838) (lf 3359035) (lf 3359035))) (node (node (lf 1335331) (lf 7822284264148849655836) (lf 1071939182068793366) (lf 1335331)) (node (lf 50032947060803) (lf 112157300195386) (lf 50032947060803) (lf 50032947060803)) (node (lf 61030211084363) (lf 1103464381473275916) (lf 61030211084363) (lf 61030211084363)) (node (lf 3539301) (lf 1044912086343319560) (lf 3539301) (lf 3539301)))) (node (node (node (lf 40134925950981) (lf 9060728872) (lf 1044931877552914440) (lf 40134925950981)) (node (lf 95119232770189) (lf 136347495383080) (lf 855785095276511268) (lf 95119232770189)) (node (lf 116562394103954) (lf 125357748158536) (lf 116562394103954) (lf 116562394103954)) (node (lf 1693419988264583272) (lf 137999044624410) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 5436219409) (lf 9329164346) (lf 7969732107153134878732) (lf 5436219409)) (node (lf 12819308695) (lf 94564040261676) (lf 999895880608301104) (lf 12819308695)) (node (lf 104576584825607806998102042) (lf 1026943867054456918) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3162383) (lf 1103503965637296166) (lf 3162383) (lf 3162383))) (node (node (lf 86871821664394) (lf 8456585227) (lf 972858889278636052) (lf 86871821664394)) (node (lf 55530505150531) (lf 112157300195380) (lf 55530505150531) (lf 55530505150531)) (node (lf 107598678076771388835266596) (lf 134701181263908) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3547567) (lf 134704670638148) (lf 3547567) (lf 3547567))) (node (node (lf 1351717) (lf 918820094346887196) (lf 7453250302382673575962) (lf 1351717)) (node (lf 44535388921869) (lf 125351037190202) (lf 44535388921869) (lf 44535388921869)) (node (lf 7315693613) (lf 1130514566540247052) (lf 7315693613) (lf 7315693613)) (node (lf 3539315) (lf 738672804676943880) (lf 3539315) (lf 3539315))))) (node (node (node (node (lf 548875) (lf 3408255) (lf 90162369658888) (lf 548875)) (node (lf 10847144907794660253702) (lf 85770363420700) (lf 909820588183601184) (lf 10847144907794660253702)) (node (lf 7449747535) (lf 109964048269376) (lf 7449747535) (lf 7449747535)) (node (lf 974931) (lf 1130507970007253012) (lf 974931) (lf 974931))) (node (node (lf 112710479126669) (lf 9328607284) (lf 118753161953288) (lf 112710479126669)) (node (lf 3154468903) (lf 14227767336) (lf 8781415882289246978086) (lf 3154468903)) (node (lf 65427317907527) (lf 1117004865827717196) (lf 65427317907527) (lf 65427317907527)) (node (lf 1711434936395595868) (lf 138002668584992) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 3557007381) (lf 1008918476045942860) (lf 7453340366678639755276) (lf 3557007381)) (node (lf 11585104751532957843482) (lf 112161729380396) (lf 972891881070067792) (lf 11585104751532957843482)) (node (lf 69825364451407) (lf 123152416637018) (lf 69825364451407) (lf 69825364451407)) (node (lf 3277089) (lf 1130507971886301232) (lf 3277089) (lf 3277089))) (node (node (lf 2214846491) (lf 774704901304713244) (lf 828752501456273430) (lf 2214846491)) (node (lf 44535120453701) (lf 8456454196) (lf 44535120453701) (lf 44535120453701)) (node (lf 135805726957799) (lf 134701314785288) (lf 135805726957799) (lf 135805726957799)) (node (lf 3342673) (lf 1130534361910591562) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1597579) (lf 954848891969896476) (lf 101166075904008) (lf 1597579)) (node (lf 10920940888539839889416) (lf 94561892663336) (lf 127550328700960) (lf 10920940888539839889416)) (node (lf 53331750395921) (lf 1008911876761583680) (lf 53331750395921) (lf 53331750395921)) (node (lf 2023603) (lf 1130494776001740822) (lf 2023603) (lf 2023603))) (node (node (lf 647199) (lf 136348770959412) (lf 6051198665889813790732) (lf 647199)) (node (lf 1450033) (lf 1035953265466703912) (lf 936839987327451174) (lf 1450033)) (node (lf 66526963769429) (lf 136353133035596) (lf 66526963769429) (lf 66526963769429)) (node (lf 14093884496544902529086) (lf 134701180829732) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 2214780949) (lf 136348502523990) (lf 6051225691885624573972) (lf 2214780949)) (node (lf 105565935485086) (lf 8412724198492798189612) (lf 1044953867785797700) (lf 105565935485086)) (node (lf 12986944728738600517664) (lf 9150612004428334268512) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3522861) (lf 16443179078) (lf 3522861) (lf 3522861))) (node (node (lf 999903581552459926) (lf 85770363109404) (lf 101165136642070) (lf 999903581552459926)) (node (lf 57730333810761) (lf 105559156588602) (lf 57730333810761) (lf 57730333810761)) (node (lf 66527500738633) (lf 134704133701640) (lf 66527500738633) (lf 66527500738633)) (node (lf 3277151) (lf 666609712007053320) (lf 3277151) (lf 3277151)))) (node (node (node (lf 10000375941) (lf 9328607272) (lf 1071947978161569800) (lf 10000375941)) (node (lf 26941055131685) (lf 116553870114856) (lf 8560036937906308562980) (lf 26941055131685)) (node (lf 1008921229322158224) (lf 112163608428616) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2023543) (lf 1130525562327777302) (lf 2023543) (lf 2023543))) (node (node (lf 1695919) (lf 123154631229498) (lf 7969669056758351577100) (lf 1695919)) (node (lf 3959857203) (lf 954857684640104492) (lf 8781695107665167712298) (lf 3959857203)) (node (lf 136354476007624) (lf 9150611997831264501844) (lf 136354476007624) (lf 136354476007624)) (node (lf 3514795) (lf 101166210834470) (lf 3514795) (lf 3514795))) (node (node (lf 50031738724379) (lf 15301640203) (lf 828753600833699860) (lf 50031738724379)) (node (lf 1153027620231119024) (lf 475188) (lf 8781695136252470034526) (lf 1153027620231119024)) (node (lf 15504007363) (lf 15436071014) (lf 15504007363) (lf 15504007363)) (node (lf 3506491) (lf 1130514569895690302) (lf 3506491) (lf 3506491))) (node (node (lf 3422904355) (lf 864776897476165660) (lf 1044917583901933590) (lf 3422904355)) (node (lf 99739700883462732043010058) (lf 116554273030202) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 61030076801067) (lf 1130493675819008012) (lf 61030076801067) (lf 61030076801067)) (node (lf 3391851) (lf 738671705165299720) (lf 3391851) (lf 3391851)))) (node (node (node (lf 79791760605864921497911300) (lf 94567328596012) (lf 111063023042568) (lf 79791760605864921497911300)) (node (lf 97318390243469) (lf 1008911876090232872) (lf 999900283352629284) (lf 97318390243469)) (node (lf 51133264076869) (lf 13422805064) (lf 51133264076869) (lf 51133264076869)) (node (lf 141303956185273) (lf 1130534358689366042) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1204243) (lf 12886007872) (lf 828753600296828940) (lf 1204243)) (node (lf 12819259543) (lf 1116987273641410604) (lf 8781695110963702595632) (lf 12819259543)) (node (lf 6241869853) (lf 1117015860944044118) (lf 6241869853) (lf 6241869853)) (node (lf 3293455) (lf 1103512761730449446) (lf 3293455) (lf 3293455))) (node (node (lf 51129505521691) (lf 1106046) (lf 8560262109091584475156) (lf 51129505521691)) (node (lf 55531042054213) (lf 116554004594740) (lf 55531042054213) (lf 55531042054213)) (node (lf 9003074085041039229092) (lf 16845283398) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3342661) (lf 134705744511044) (lf 3342661) (lf 3342661))) (node (node (lf 55528357437477) (lf 8486457122796149047324) (lf 747687700647411744) (lf 55528357437477)) (node (lf 44535388872717) (lf 136347495645242) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906480301) (lf 1103512759985618956) (lf 15906480301) (lf 15906480301)) (node (lf 3424633) (lf 855766396733407240) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 77978150488493595035746308) (lf 85771235426332) (lf 104457765650440) (lf 77978150488493595035746308)) (node (lf 15503581351) (lf 123155772080156) (lf 1044931877552914464) (lf 15503581351)) (node (lf 6375989319) (lf 9150503900445091135552) (lf 6375989319) (lf 6375989319)) (node (lf 811091) (lf 1130514567077117972) (lf 811091) (lf 811091))) (node (node (lf 112711552835717) (lf 116557292929076) (lf 999910174259494920) (lf 112711552835717)) (node (lf 7449468967) (lf 704552) (lf 8560081975002093977638) (lf 7449468967)) (node (lf 103367511432038939215052822) (lf 1008918473831350348) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2105589) (lf 134705744511008) (lf 2105589) (lf 2105589))) (node (node (lf 117108525670547) (lf 116554273030155) (lf 8781695091172493295628) (lf 117108525670547)) (node (lf 12684992669) (lf 954857686116761644) (lf 1044953873154637912) (lf 12684992669)) (node (lf 105785658223678075989245982) (lf 15301640282) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3227943) (lf 138000521019440) (lf 3227943) (lf 3227943))) (node (node (lf 2080595991) (lf 8412490002516081475612) (lf 8560027923010472411158) (lf 2080595991)) (node (lf 48933703852103) (lf 123153758814260) (lf 48933703852103) (lf 48933703852103)) (node (lf 9076870068535266394278) (lf 134701985955848) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3473749) (lf 1103512764549021776) (lf 3473749) (lf 3473749)))) (node (node (node (lf 7158066364012550996100) (lf 85767946993675) (lf 972867685371379720) (lf 7158066364012550996100)) (node (lf 58827831877675) (lf 94563771711528) (lf 122052099489824) (lf 58827831877675)) (node (lf 12396644407632502259728) (lf 8486529200181396406336) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1859795) (lf 134702523662358) (lf 1859795) (lf 1859795))) (node (node (lf 1187975) (lf 105562444922938) (lf 828743704692031500) (lf 1187975)) (node (lf 91880723694654925561987088) (lf 126450951569448) (lf 8781559997477323096102) (lf 91880723694654925561987088)) (node (lf 8120901717) (lf 1008922871206690900) (lf 8120901717) (lf 8120901717)) (node (lf 17249018049) (lf 1103500666968145956) (lf 17249018049) (lf 17249018049))) (node (node (lf 5972959255) (lf 7114276875) (lf 747678904554356756) (lf 5972959255)) (node (lf 175926223028256) (lf 125355869110316) (lf 999913472794427462) (lf 175926223028256)) (node (lf 141302345441489) (lf 15033253984) (lf 141302345441489) (lf 141302345441489)) (node (lf 3260721) (lf 134704134553680) (lf 3260721) (lf 3260721))) (node (node (lf 4362346525) (lf 85767947239452) (lf 999900282413105174) (lf 4362346525)) (node (lf 99135754527527676485861384) (lf 1116998268757737530) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 136904835916005) (lf 134705073340424) (lf 136904835916005) (lf 136904835916005)) (node (lf 3490145) (lf 738667307118723080) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1105927) (lf 9060401192) (lf 999892582073188360) (lf 1105927)) (node (lf 11068262641749675245580) (lf 426024) (lf 828759099465662500) (lf 11068262641749675245580)) (node (lf 6107603027) (lf 9150539933640156676168) (lf 6107603027) (lf 6107603027)) (node (lf 8523800679) (lf 137999044313114) (lf 8523800679) (lf 8523800679))) (node (node (lf 2214731789) (lf 126453166161978) (lf 738667307118886924) (lf 2214731789)) (node (lf 1387172460461703204) (lf 94565113954348) (lf 936849889374634032) (lf 1387172460461703204)) (node (lf 52232909905995) (lf 136353669906516) (lf 52232909905995) (lf 52232909905995)) (node (lf 3227913) (lf 137999849914406) (lf 3227913) (lf 3227913))) (node (node (lf 85231410240267290920763402) (lf 15435874315) (lf 101165002440724) (lf 85231410240267290920763402)) (node (lf 5033730115) (lf 1026926274868150324) (lf 5033730115) (lf 5033730115)) (node (lf 57731139264549) (lf 136347898544234) (lf 57731139264549) (lf 57731139264549)) (node (lf 3277119) (lf 1103509464806129726) (lf 3277119) (lf 3277119))) (node (node (lf 12013838499) (lf 900805693421453340) (lf 8560289131788860375062) (lf 12013838499)) (node (lf 927853687049044106) (lf 1117009263874179130) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 109412288176133265261609002) (lf 1103478675124649996) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3285391) (lf 81368424022024) (lf 3285391) (lf 3285391)))) (node (node (node (lf 352267) (lf 94563771711499) (lf 127555697704968) (lf 352267)) (node (lf 130303739076749) (lf 13422362664) (lf 999889283538518052) (lf 130303739076749)) (node (lf 102762974726246480931749908) (lf 116561923440716) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 9445854497302812360888) (lf 137999849668640) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 3422773267) (lf 918844280247222283) (lf 7453250294686092181516) (lf 3422773267)) (node (lf 1107989974287270038) (lf 864785693569187884) (lf 111063023042628) (lf 1107989974287270038)) (node (lf 6241820749) (lf 125352782102614) (lf 6241820749) (lf 6241820749)) (node (lf 3293463) (lf 138001058709546) (lf 3293463) (lf 3293463))) (node (node (lf 10478164980977407000588) (lf 774704900767809564) (lf 738672804677025814) (lf 10478164980977407000588)) (node (lf 97926681079912863791333380) (lf 14227767348) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892455) (lf 138004682154094) (lf 1892455) (lf 1892455)) (node (lf 3260743) (lf 134704133701702) (lf 3260743) (lf 3260743))) (node (node (lf 125905692565667) (lf 954848891365916700) (lf 90164651393056) (lf 125905692565667)) (node (lf 114912724082829) (lf 15301640250) (lf 114912724082829) (lf 114912724082829)) (node (lf 69826438324271) (lf 1103466581033435156) (lf 69826438324271) (lf 69826438324271)) (node (lf 3539321) (lf 936831191234035720) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1335429) (lf 85771235524636) (lf 114354578259976) (lf 1335429)) (node (lf 57727112241189) (lf 1026906485403975708) (lf 118759604551712) (lf 57727112241189)) (node (lf 14966989007) (lf 1008911876090413120) (lf 14966989007) (lf 14966989007)) (node (lf 2023669) (lf 1130531059751780372) (lf 2023669) (lf 2023669))) (node (node (lf 7527046280383705464964) (lf 6040223755) (lf 999917870841004040) (lf 7527046280383705464964)) (node (lf 12819243183) (lf 126450683035688) (lf 909828290939273254) (lf 12819243183)) (node (lf 66526426882133) (lf 1026932872340865100) (lf 66526426882133) (lf 66526426882133)) (node (lf 2007229) (lf 1130494776941264932) (lf 2007229) (lf 2007229))) (node (node (lf 116558232961156) (lf 9060434006) (lf 6493929535256949604372) (lf 116558232961156)) (node (lf 69823216705583) (lf 1026915279752052780) (lf 999903577189695550) (lf 69823216705583)) (node (lf 123160269275294) (lf 126452293746778) (lf 123160269275294) (lf 123160269275294)) (node (lf 3457321) (lf 1103500667773452336) (lf 3457321) (lf 3457321))) (node (node (lf 6375596055) (lf 918820090991247388) (lf 747680006079299606) (lf 6375596055)) (node (lf 48933166964745) (lf 125352782102580) (lf 48933166964745) (lf 48933166964745)) (node (lf 1108016365720846502) (lf 134702925594632) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3424599) (lf 1103512765085892696) (lf 3424599) (lf 3424599)))) (node (node (node (lf 2483101701) (lf 85769020735495) (lf 101166210138120) (lf 2483101701)) (node (lf 90068884478223274941366282) (lf 1035922479140667432) (lf 1044953867785797664) (lf 90068884478223274941366282)) (node (lf 123709085556937) (lf 12885770304) (lf 123709085556937) (lf 123709085556937)) (node (lf 2007157) (lf 137998776172566) (lf 2007157) (lf 2007157))) (node (node (lf 1302667) (lf 112155286781963) (lf 7453151215494289850380) (lf 1302667)) (node (lf 106114751783085) (lf 136347495776296) (lf 7969786166841337839658) (lf 106114751783085)) (node (lf 8120901705) (lf 1117009263874195540) (lf 8120901705) (lf 8120901705)) (node (lf 3187075) (lf 1071946879120293924) (lf 3187075) (lf 3187075))) (node (node (lf 5972860937) (lf 136348770959450) (lf 81368558338068) (lf 5972860937)) (node (lf 106115691389105) (lf 11543593004) (lf 1044957166320730182) (lf 106115691389105)) (node (lf 140752589668560) (lf 126459138850916) (lf 140752589668560) (lf 140752589668560)) (node (lf 3424565) (lf 138003206307928) (lf 3424565) (lf 3424565))) (node (node (lf 4362346513) (lf 10469457948) (lf 936831191234412566) (lf 4362346513)) (node (lf 15570960585) (lf 13422362682) (lf 15570960585) (lf 15570960585)) (node (lf 136355080093924) (lf 134706147213320) (lf 136355080093924) (lf 136355080093924)) (node (lf 3391845) (lf 76970511663112) (lf 3391845) (lf 3391845)))) (node (node (node (lf 581639) (lf 1105960) (lf 96761587040264) (lf 581639)) (node (lf 11068532859376786243596) (lf 125351036928040) (lf 7674638258362913259556) (lf 11068532859376786243596)) (node (lf 5839151123) (lf 13422510152) (lf 5839151123) (lf 5839151123)) (node (lf 2040055) (lf 1130500273828397082) (lf 2040055) (lf 2040055))) (node (node (lf 3288473609) (lf 475147) (lf 909804095509102604) (lf 3288473609)) (node (lf 12819308723) (lf 864785690750566444) (lf 1071957878195994672) (lf 12819308723)) (node (lf 104576584825608357357961290) (lf 7114276950) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3195149) (lf 1103496269055787046) (lf 3195149) (lf 3195149))) (node (node (lf 711654513434574986) (lf 126452293746699) (lf 936830091722784788) (lf 711654513434574986)) (node (lf 6644392003) (lf 954875276826345524) (lf 6644392003) (lf 6644392003)) (node (lf 59930162274341) (lf 137998105485324) (lf 59930162274341) (lf 59930162274341)) (node (lf 3408193) (lf 16844898372) (lf 3408193) (lf 3408193))) (node (node (lf 15235080355) (lf 8265060165114212745244) (lf 84667093221402) (lf 15235080355)) (node (lf 1679437) (lf 704570) (lf 1679437) (lf 1679437)) (node (lf 7315742821) (lf 1130507969470382092) (lf 7315742821) (lf 7315742821)) (node (lf 3359091) (lf 999880487445102600) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1400971) (lf 11543085063) (lf 4698177544) (lf 1400971)) (node (lf 8707709976289488486540) (lf 1008918473160097832) (lf 8781587017975575740452) (lf 8707709976289488486540)) (node (lf 1098997070630109332) (lf 1008918473160179788) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 2056315) (lf 16443179040) (lf 2056315) (lf 2056315))) (node (node (lf 12013707411) (lf 1008916276754251848) (lf 7453277316283856453644) (lf 12013707411)) (node (lf 16711688377) (lf 900814489246040108) (lf 127555697705028) (lf 16711688377)) (node (lf 53332690034775) (lf 868438) (lf 53332690034775) (lf 53332690034775)) (node (lf 3490073) (lf 1130514568553513002) (lf 3490073) (lf 3490073))) (node (node (lf 103914386186381) (lf 918820090991149084) (lf 82467935748118) (lf 103914386186381)) (node (lf 56630687899719) (lf 125351037157428) (lf 56630687899719) (lf 56630687899719)) (node (lf 61029808365639) (lf 137998641561608) (lf 61029808365639) (lf 61029808365639)) (node (lf 3162443) (lf 138003608223814) (lf 3162443) (lf 3162443))) (node (node (lf 1026915284114751620) (lf 85769021210652) (lf 1044925280483049504) (lf 1026915284114751620)) (node (lf 114362968260748) (lf 126452293746746) (lf 114362968260748) (lf 114362968260748)) (node (lf 16040902862) (lf 1103472078591655956) (lf 16040902862) (lf 16040902862)) (node (lf 3391869) (lf 1071939182068416520) (lf 3391869) (lf 3391869)))))) (node (node (node (node (node (lf 548869) (lf 3539325) (lf 909811792090447880) (lf 548869)) (node (lf 56627600613411) (lf 1035913683048022044) (lf 999890383049900064) (lf 56627600613411)) (node (lf 5436465227) (lf 136347898544186) (lf 5436465227) (lf 5436465227)) (node (lf 131407076245678) (lf 1130500273425743892) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 81000833945388945089052676) (lf 94566456066059) (lf 130849266237448) (lf 81000833945388945089052676)) (node (lf 3288719399) (lf 116554273030184) (lf 8781695104366632828964) (lf 3288719399)) (node (lf 48934106488855) (lf 1035940071327088716) (lf 48934106488855) (lf 48934106488855)) (node (lf 1007725) (lf 16442245152) (lf 1007725) (lf 1007725))) (node (node (lf 14161240211) (lf 112155958018059) (lf 936849886958714892) (lf 14161240211)) (node (lf 32439015923739) (lf 8265060173910305767468) (lf 127555697705030) (lf 32439015923739)) (node (lf 69825498701855) (lf 136347898544214) (lf 69825498701855) (lf 69825498701855)) (node (lf 3490077) (lf 1130534359763107882) (lf 3490077) (lf 3490077))) (node (node (lf 846763051944411276) (lf 1026906483658653724) (lf 1071939182068498454) (lf 846763051944411276)) (node (lf 98531217821735768226848774) (lf 125351037190196) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 108203214782563847118798886) (lf 16844587016) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3178833) (lf 1130522267282505802) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1597575) (lf 900805696709787676) (lf 747687700647411720) (lf 1597575)) (node (lf 57727649128485) (lf 10470015004) (lf 114354578554912) (lf 57727649128485)) (node (lf 1071978771065200842) (lf 105561572720704) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 2056439) (lf 1103472078725873686) (lf 2056439) (lf 2056439))) (node (node (lf 647185) (lf 425995) (lf 5534689831825006821388) (lf 647185)) (node (lf 12819226791) (lf 1035951066443415592) (lf 1071957877524906022) (lf 12819226791)) (node (lf 66526426882121) (lf 13691076684) (lf 66526426882121) (lf 66526426882121)) (node (lf 69826975096895) (lf 1103486373316771876) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 10256777031044682629126) (lf 1106006) (lf 7969669061156398088212) (lf 10256777031044682629126)) (node (lf 11732696719070832476190) (lf 94565114265644) (lf 972891874627551300) (lf 11732696719070832476190)) (node (lf 53332690018385) (lf 136347898544218) (lf 53332690018385) (lf 53332690018385)) (node (lf 3391789) (lf 1130534360165761072) (lf 3391789) (lf 3391789))) (node (node (lf 12819095703) (lf 1026906483658752028) (lf 828759098526138390) (lf 12819095703)) (node (lf 57730333745221) (lf 1032244) (lf 57730333745221) (lf 57730333745221)) (node (lf 66527500755017) (lf 16844898312) (lf 66527500755017) (lf 66527500755017)) (node (lf 3473755) (lf 1071984262515638376) (lf 3473755) (lf 3473755)))) (node (node (node (lf 2483200005) (lf 94560953106439) (lf 972868784883023880) (lf 2483200005)) (node (lf 94569476931722) (lf 105557411659816) (lf 828753601907441700) (lf 94569476931722)) (node (lf 8265082710607389065360) (lf 7822338331533634011208) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2040053) (lf 1130517865746268182) (lf 2040053) (lf 2040053))) (node (node (lf 1695879) (lf 9060433978) (lf 8781316788803793485836) (lf 1695879)) (node (lf 105564995960976) (lf 94561892728876) (lf 972870983906541610) (lf 105564995960976)) (node (lf 123159866671304) (lf 9150593983432754987092) (lf 123159866671304) (lf 123159866671304)) (node (lf 3318163) (lf 1130500274633703462) (lf 3318163) (lf 3318163))) (node (node (lf 1269787) (lf 15033491552) (lf 6125057704176870785044) (lf 1269787)) (node (lf 9445602264933595545776) (lf 1116987274044571692) (lf 8560262142076933308496) (lf 9445602264933595545776)) (node (lf 15504023779) (lf 15301853284) (lf 15504023779) (lf 15504023779)) (node (lf 3391803) (lf 138001460527166) (lf 3391803) (lf 3391803))) (node (node (lf 2617548835) (lf 864776896133988380) (lf 936831191234428950) (lf 2617548835)) (node (lf 58829979623499) (lf 13690830906) (lf 58829979623499) (lf 58829979623499)) (node (lf 61030211084331) (lf 1130485979237498892) (lf 61030211084331) (lf 61030211084331)) (node (lf 3408231) (lf 675621309442588680) (lf 3408231) (lf 3408231)))) (node (node (node (lf 2751602697) (lf 9329164328) (lf 104465953177608) (lf 2751602697)) (node (lf 130303739125925) (lf 8456192040) (lf 101166076166180) (lf 130303739125925)) (node (lf 1744981) (lf 126457259802696) (lf 1744981) (lf 1744981)) (node (lf 1693419988264583256) (lf 1130514567479771162) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 11879456909) (lf 900825487650652224) (lf 8191093036038052151308) (lf 11879456909)) (node (lf 12416508055) (lf 1026915279751823404) (lf 1044931877553094704) (lf 12416508055)) (node (lf 6510321755) (lf 1035951066443415638) (lf 6510321755) (lf 6510321755)) (node (lf 3211535) (lf 1130525563401519142) (lf 3211535) (lf 3211535))) (node (node (lf 1286173) (lf 16644104312) (lf 999880487445512212) (lf 1286173)) (node (lf 55531042021443) (lf 13690830900) (lf 55531042021443) (lf 55531042021443)) (node (lf 107598678076773038304034852) (lf 137999850315814) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3178821) (lf 138003205521476) (lf 3178821) (lf 3178821))) (node (node (lf 55528088969251) (lf 954848888681562140) (lf 101165405077530) (lf 55528088969251)) (node (lf 51132458688581) (lf 126450683035706) (lf 51132458688581) (lf 51132458688581)) (node (lf 7315497005) (lf 1130517865075179532) (lf 7315497005) (lf 7315497005)) (node (lf 3252619) (lf 747680004065902600) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 286739) (lf 3441023) (lf 91262015504392) (lf 286739)) (node (lf 10847144907794593103878) (lf 8412724189696705167388) (lf 96761721258016) (lf 10847144907794593103878)) (node (lf 5302214727) (lf 9150485886046581620800) (lf 5302214727) (lf 5302214727)) (node (lf 974899) (lf 134700107071508) (lf 974899) (lf 974899))) (node (node (lf 112711552868493) (lf 105557411659787) (lf 122052099489800) (lf 112711552868493)) (node (lf 4228243499) (lf 1117009263874179112) (lf 828759099599880230) (lf 4228243499)) (node (lf 52232641372183) (lf 112158642487372) (lf 52232641372183) (lf 52232641372183)) (node (lf 2105595) (lf 134704670638112) (lf 2105595) (lf 2105595))) (node (node (lf 5704491029) (lf 13691314252) (lf 1071933684510654476) (lf 5704491029)) (node (lf 11585104749883086422042) (lf 9150503889449974857772) (lf 999913478834339920) (lf 11585104749883086422042)) (node (lf 69825364451359) (lf 15033172058) (lf 69825364451359) (lf 69825364451359)) (node (lf 3293473) (lf 134701986119728) (lf 3293473) (lf 3293473))) (node (node (lf 2214846487) (lf 7527046286976412385308) (lf 738672806824542230) (lf 2214846487)) (node (lf 48933166964805) (lf 1026943867054456884) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407277777063) (lf 137999849668616) (lf 131407277777063) (lf 131407277777063)) (node (lf 3375445) (lf 1130525566220091472) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1335443) (lf 954848888546885643) (lf 855774093314916360) (lf 1335443)) (node (lf 10920940892388331913224) (lf 864785690750451752) (lf 130849266237472) (lf 10920940892388331913224)) (node (lf 101553310987325458780586000) (lf 123158187999296) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2056419) (lf 1130496975025029142) (lf 2056419) (lf 2056419))) (node (node (lf 647215) (lf 9060728884) (lf 6124985642184786214924) (lf 647215)) (node (lf 35737416622121) (lf 15301640232) (lf 972868784883286054) (lf 35737416622121)) (node (lf 6510288981) (lf 13691240524) (lf 6510288981) (lf 6510288981)) (node (lf 14093884496544902398014) (lf 137999715713060) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1543675913) (lf 8456421387) (lf 6125012668180596998164) (lf 1543675913)) (node (lf 1581121) (lf 123156845821996) (lf 1071984262045827140) (lf 1581121)) (node (lf 12986944728738600452128) (lf 1026943868799320160) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3178801) (lf 16845832262) (lf 3178801) (lf 3178801))) (node (node (lf 4362346527) (lf 864776894657544220) (lf 101165136658454) (lf 4362346527)) (node (lf 48933703852041) (lf 1008911876090232890) (lf 48933703852041) (lf 48933703852041)) (node (lf 66527500738601) (lf 138002668584968) (lf 66527500738601) (lf 66527500738601)) (node (lf 3318163) (lf 675616911396012040) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074117765) (lf 105562176487464) (lf 855777391849848840) (lf 11074117765)) (node (lf 26941055131661) (lf 5771788328) (lf 6494019616045590200356) (lf 26941055131661)) (node (lf 1008921229187940496) (lf 954873077937373256) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 8523817079) (lf 1103509462121775126) (lf 8523817079) (lf 8523817079))) (node (node (lf 7600842271574581133446) (lf 125351036928011) (lf 8781325796003048243212) (lf 7600842271574581133446)) (node (lf 3557187603) (lf 94563771777068) (lf 855785096081817648) (lf 3557187603)) (node (lf 1117015867454554312) (lf 126458065109076) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3383707) (lf 138001058676774) (lf 3383707) (lf 3383707))) (node (node (lf 50029859659795) (lf 1117018061242564708) (lf 7453250299084138692628) (lf 50029859659795)) (node (lf 1153027620096901296) (lf 136347495383092) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15504007331) (lf 1117019159881777254) (lf 15504007331) (lf 15504007331)) (node (lf 3522875) (lf 1103496270666399806) (lf 3522875) (lf 3522875))) (node (node (lf 6644129827) (lf 105563585773596) (lf 8191327228716233981974) (lf 6644129827)) (node (lf 99740291179273090748661770) (lf 1035944469373550650) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 61030076604459) (lf 1103473177566429196) (lf 61030076604459) (lf 61030076604459)) (node (lf 3441003) (lf 747678904554258440) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1138699) (lf 900814492534374444) (lf 114361557975048) (lf 1138699)) (node (lf 130304007577765) (lf 1026926274868150312) (lf 1044936279626416164) (lf 130304007577765)) (node (lf 102762974726248130400632900) (lf 954875276960628812) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 141303956054201) (lf 134701180551200) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1543675923) (lf 12885426187) (lf 747674508655378444) (lf 1543675923)) (node (lf 12819161239) (lf 864785692227010604) (lf 936853188446388286) (lf 12819161239)) (node (lf 6510321749) (lf 123153758814294) (lf 6510321749) (lf 6510321749)) (node (lf 3326223) (lf 1130534359494672422) (lf 3326223) (lf 3326223))) (node (node (lf 15944730714125) (lf 1032203) (lf 8560289130689348747284) (lf 15944730714125)) (node (lf 55531042086981) (lf 116554273030196) (lf 55531042086981) (lf 55531042086981)) (node (lf 1099005867797004452) (lf 138002266234954) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3162439) (lf 134706147213380) (lf 3162439) (lf 3162439))) (node (node (lf 55528894308389) (lf 954848890023739420) (lf 792723697592205344) (lf 55528894308389)) (node (lf 59928820162573) (lf 8456454202) (lf 59928820162573) (lf 59928820162573)) (node (lf 1957999) (lf 1130534357749841932) (lf 1957999) (lf 1957999)) (node (lf 3449251) (lf 82467935666184) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1106053) (lf 774704906874748956) (lf 4563664904) (lf 1106053)) (node (lf 1035923583015338118) (lf 9150593952646429409308) (lf 12348588064) (lf 1035923583015338118)) (node (lf 7449731143) (lf 918839885556187200) (lf 7449731143) (lf 7449731143)) (node (lf 811059) (lf 1130517865612050452) (lf 811059) (lf 811059))) (node (node (lf 112711552966797) (lf 116553870114827) (lf 972891874627551240) (lf 112711552966797)) (node (lf 7449600047) (lf 136347495612456) (lf 855785095410728998) (lf 7449600047)) (node (lf 1777753) (lf 123158993305676) (lf 1777753) (lf 1777753)) (node (lf 2105581) (lf 138004279394336) (lf 2105581) (lf 2105581))) (node (node (lf 117108525670533) (lf 14227767307) (lf 675621310113693716) (lf 117108525670533)) (node (lf 105565801250972) (lf 116559775957036) (lf 1071975470918910040) (lf 105565801250972)) (node (lf 15034212558) (lf 125352782102618) (lf 15034212558) (lf 15034212558)) (node (lf 3260711) (lf 1130514568956166192) (lf 3260711) (lf 3260711))) (node (node (lf 4228112411) (lf 774704904928591900) (lf 8781388851895389683734) (lf 4228112411)) (node (lf 57729796874311) (lf 1035953265466703924) (lf 57729796874311) (lf 57729796874311)) (node (lf 1071984270166999206) (lf 138000520839176) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3490133) (lf 1130534362313244752) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1089541) (lf 1008892087766876188) (lf 999889283538255880) (lf 1089541)) (node (lf 32438747488291) (lf 94564040146984) (lf 127550328717344) (lf 32438747488291)) (node (lf 114912858317001) (lf 125357211287616) (lf 114912858317001) (lf 114912858317001)) (node (lf 1859763) (lf 138001058545686) (lf 1859763) (lf 1859763))) (node (node (lf 1302673) (lf 109960223064122) (lf 7010429357724455305228) (lf 1302673)) (node (lf 11215841098488869093392) (lf 15435874344) (lf 8191327237512327004198) (lf 11215841098488869093392)) (node (lf 66526963769417) (lf 1026937269984608340) (lf 66526963769417) (lf 66526963769417)) (node (lf 17248821441) (lf 1103503965503078436) (lf 17248821441) (lf 17248821441))) (node (node (lf 5972877321) (lf 9329000538) (lf 792714901499150356) (lf 5972877321)) (node (lf 175926222913568) (lf 9150611975841031946284) (lf 1044949469739221062) (lf 175926222913568)) (node (lf 1153045214564909264) (lf 136354475212896) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3309873) (lf 138002669437008) (lf 3309873) (lf 3309873))) (node (node (lf 6509830173) (lf 1008892084880883740) (lf 1044936278686892054) (lf 6509830173)) (node (lf 128107668971721) (lf 105561572507706) (lf 128107668971721) (lf 128107668971721)) (node (lf 128108608659657) (lf 138003608223752) (lf 128108608659657) (lf 128108608659657)) (node (lf 3514795) (lf 765688905285599240) (lf 3514795) (lf 3514795)))) (node (node (node (lf 73735) (lf 123154362794024) (lf 1044928579017981960) (lf 73735)) (node (lf 11068532859376786292772) (lf 136347495333928) (lf 7010555471708161441828) (lf 11068532859376786292772)) (node (lf 5704933395) (lf 1008916274136924232) (lf 5704933395) (lf 5704933395)) (node (lf 8523800663) (lf 1130493676758532122) (lf 8523800663) (lf 8523800663))) (node (node (lf 3288473613) (lf 7114014727) (lf 792710503452639244) (lf 3288473613)) (node (lf 1387172460461703188) (lf 11543150636) (lf 972878686393663536) (lf 1387172460461703188)) (node (lf 52232909905947) (lf 14228111444) (lf 52232909905947) (lf 52232909905947)) (node (lf 3293449) (lf 134701315047462) (lf 3293449) (lf 3293449))) (node (node (lf 85232590831888008332066826) (lf 15436177510) (lf 936849887495585812) (lf 85232590831888008332066826)) (node (lf 5033746499) (lf 12885426228) (lf 5033746499) (lf 5033746499)) (node (lf 55531981545509) (lf 16644030584) (lf 55531981545509) (lf 55531981545509)) (node (lf 3309887) (lf 1130531062570352702) (lf 3309887) (lf 3309887))) (node (node (lf 15235063971) (lf 109961632350236) (lf 8781650060673777647638) (lf 15235063971)) (node (lf 113263389532298) (lf 116556688949306) (lf 113263389532298) (lf 113263389532298)) (node (lf 109412288167125515646877738) (lf 1130500272888872972) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3309935) (lf 81368558239752) (lf 3309935) (lf 3309935)))) (node (node (node (lf 614411) (lf 94564040146955) (lf 130854232637448) (lf 614411)) (node (lf 6936768500368374268044) (lf 954875276826345512) (lf 1044925280483311652) (lf 6936768500368374268044)) (node (lf 102762974726248130400518164) (lf 9150539935839179931724) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 9445854497302812229816) (lf 138000118136864) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 5570256915) (lf 954873077803057163) (lf 7674611223571009454092) (lf 5570256915)) (node (lf 1107986675349635222) (lf 105564659515436) (lf 114361557975108) (lf 1107986675349635222)) (node (lf 6241820701) (lf 15435874390) (lf 6241820701) (lf 6241820701)) (node (lf 3326231) (lf 1130507971483648042) (lf 3326231) (lf 3326231))) (node (node (lf 10478164982626875768844) (lf 85765396955164) (lf 792716001010778134) (lf 10478164982626875768844)) (node (lf 97926681115941660810297348) (lf 1117009263874179124) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 61029942616135) (lf 134699569741832) (lf 61029942616135) (lf 61029942616135)) (node (lf 3293511) (lf 138002668585030) (lf 3293511) (lf 3293511))) (node (node (lf 125905692565637) (lf 85767947468828) (lf 909817289648668704) (lf 125905692565637)) (node (lf 130305886871693) (lf 1117018059967332410) (lf 130305886871693) (lf 130305886871693)) (node (lf 69826438291535) (lf 1130488178797658132) (lf 69826438291535) (lf 69826438291535)) (node (lf 3187075) (lf 972859988789870600) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1597573) (lf 85765799510027) (lf 118753161641992) (lf 1597573)) (node (lf 26940786663433) (lf 126454307012636) (lf 122058139484192) (lf 26940786663433)) (node (lf 16040730831) (lf 12885606464) (lf 16040730831) (lf 16040730831)) (node (lf 2056437) (lf 1130534358286712852) (lf 2056437) (lf 2056437))) (node (node (lf 7527046286980976582794) (lf 123154362794036) (lf 1044953867785797640) (lf 7527046286980976582794)) (node (lf 16040468655) (lf 7114276904) (lf 936849888703545382) (lf 16040468655)) (node (lf 5973401685) (lf 125358016593996) (lf 5973401685) (lf 5973401685)) (node (lf 1941693) (lf 1130496975964553252) (lf 1941693) (lf 1941693))) (node (node (lf 116558702747780) (lf 6040502283) (lf 828744804740546580) (lf 116558702747780)) (node (lf 69823216705567) (lf 11543429164) (lf 8191327250706466537534) (lf 69823216705567)) (node (lf 14966964382) (lf 868442) (lf 14966964382) (lf 14966964382)) (node (lf 3162411) (lf 1130525564072607792) (lf 3162411) (lf 3162411))) (node (node (lf 6375858207) (lf 954848888547082268) (lf 747680006213517334) (lf 6375858207)) (node (lf 57729259986953) (lf 15435874356) (lf 57729259986953) (lf 57729259986953)) (node (lf 1908841) (lf 138001460477960) (lf 1908841) (lf 1908841)) (node (lf 3490135) (lf 1130534362850115672) (lf 3490135) (lf 3490135)))) (node (node (node (lf 4630585349) (lf 10469212167) (lf 855775192826560520) (lf 4630585349)) (node (lf 90068884532267570048622602) (lf 94565113888808) (lf 1071975465952673824) (lf 90068884532267570048622602)) (node (lf 114912724066449) (lf 105561572851776) (lf 114912724066449) (lf 114912724066449)) (node (lf 991349) (lf 134700241305622) (lf 991349) (lf 991349))) (node (node (lf 1433739) (lf 112159514787898) (lf 7674512144379207122956) (lf 1433739)) (node (lf 106114751766673) (lf 8456585256) (lf 8560081977201117233194) (lf 106114751766673)) (node (lf 123709622493385) (lf 14227816532) (lf 123709622493385) (lf 123709622493385)) (node (lf 3195139) (lf 1103512761596231716) (lf 3195139) (lf 3195139))) (node (node (lf 5972959241) (lf 9060728922) (lf 936830091722489876) (lf 5972959241)) (node (lf 141300197744825) (lf 1116987273641803820) (lf 1071978764487606342) (lf 141300197744825)) (node (lf 140752589619408) (lf 1035953267077333092) (lf 140752589619408) (lf 140752589619408)) (node (lf 3473717) (lf 138003608961118) (lf 3473717) (lf 3473717))) (node (node (lf 6509830161) (lf 85770363158556) (lf 972859988790247446) (lf 6509830161)) (node (lf 15571026121) (lf 112156226453562) (lf 15571026121) (lf 15571026121)) (node (lf 128108541542600) (lf 138004682096648) (lf 128108541542600) (lf 128108541542600)) (node (lf 3424613) (lf 909804095508938760) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1237127) (lf 327691) (lf 96761721257992) (lf 1237127)) (node (lf 97318390292645) (lf 126450682773544) (lf 7969786163542802956324) (lf 97318390292645)) (node (lf 6107586627) (lf 109959619231816) (lf 6107586627) (lf 6107586627)) (node (lf 2023655) (lf 138001058578458) (lf 2023655) (lf 2023655))) (node (node (lf 5435957257) (lf 1138746) (lf 972854491231813644) (lf 5435957257)) (node (lf 12416606375) (lf 900814488306401324) (lf 96761721421872) (lf 12416606375)) (node (lf 104576584825608357357961242) (lf 737366) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3244301) (lf 1130517866820010022) (lf 3244301) (lf 3244301))) (node (node (lf 711654513434574986) (lf 126453166358630) (lf 972858889278619668) (lf 711654513434574986)) (node (lf 14161633475) (lf 112155958018100) (lf 14161633475) (lf 14161633475)) (node (lf 107598678076773038304280644) (lf 137998776573974) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3440961) (lf 134703730999364) (lf 3440961) (lf 3440961))) (node (node (lf 12013887651) (lf 8486421093999130017820) (lf 6493992588950267789338) (lf 12013887651)) (node (lf 44535388921925) (lf 136347495612474) (lf 44535388921925) (lf 44535388921925)) (node (lf 7315742797) (lf 137998105083916) (lf 7315742797) (lf 7315742797)) (node (lf 3391859) (lf 1044916484389896200) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1663115) (lf 11543830572) (lf 114354578554888) (lf 1663115)) (node (lf 8707709974640019669132) (lf 1026932871938015272) (lf 8191327236412815376420) (lf 8707709974640019669132)) (node (lf 134154714497172) (lf 112157300277324) (lf 134154714497172) (lf 134154714497172)) (node (lf 1040507) (lf 12349038624) (lf 1040507) (lf 1040507))) (node (node (lf 14161191059) (lf 1026930675263766600) (lf 7969786150348663422988) (lf 14161191059)) (node (lf 16644571321) (lf 109962706092076) (lf 111063023042630) (lf 16644571321)) (node (lf 53332690034767) (lf 136347495776342) (lf 53332690034767) (lf 53332690034767)) (node (lf 3522841) (lf 1130517867088445482) (lf 3522841) (lf 3522841))) (node (node (lf 103914386137229) (lf 954848888546983964) (lf 82468069965846) (lf 103914386137229)) (node (lf 56630687883331) (lf 704564) (lf 56630687883331) (lf 56630687883331)) (node (lf 65428391780423) (lf 134700240912392) (lf 65428391780423) (lf 65428391780423)) (node (lf 3195211) (lf 134705744511046) (lf 3195211) (lf 3195211))) (node (node (lf 125355399856260) (lf 10469687324) (lf 792724797103849504) (lf 125355399856260)) (node (lf 1062963875027697804) (lf 868410) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16040902830) (lf 1103473178103300116) (lf 16040902830) (lf 16040902830)) (node (lf 3416479) (lf 84664543035400) (lf 3416479) (lf 3416479)))))))
set_option maxRecDepth 524288 in
private def p37349 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf6c7c28f8901d206ac06754b7a97252dc20b94baa97b04cc72154bb82663902a5cc075296952de10f80e1296652d60998e2ea967016c145941e956b528402d8f43051650e431786272932361c10f859d1d12105c2c08859156a52c473b8a5f27b552c603e82a304920714a0c54af87ae526c1ee8039010d52b60e594ab8b02083aa54c7e70e29529e7178e03025e364aa52c219043e362aa51c253049e3a7a36ac7e70da9528617294391c5a39d40998d8ea93f105c76c543b80b202c4a1d8126a93b0b540ee830a8e8b202c3a2542f81ba035ca1793ef1af1526e03f83d71bc60fd47bb549981c203746c354978c8a0b549dd8664a92b063c0ca8e54a92709346e654919db616047b9548f8ff21b729edd3db056d523676f93ef1ba1522e72c94898b0239929b4c61b0d1a4da43ee54878d9e1abaa42c0e92907013c04c54818e2651fe3fc8720a8fb016ca2c547b831a05aca3cc0b1010e51de37287f70db551d668d8bfb029a287a35ec0390d8e01b410586d100261af43b78382a7df106c9f754738826105c7b946c98ef202c436486ee8d8f1c4438c86bd0d8e1b443bb9432a8e31b0ca37c6e9016151b6a17828b2862396c77d8d93082e346c5fd815128d702c437286e90d7a1b0c3688773286750cc036546981620e0c37494678fce1dcaa32c2650489518e38c87af0eed518602d805d1db1517e03a828b28be10346a48d1b17f608d415b872f0d7a1b9438880b128b2054472c545f9dbe3ddca2c84170e321b1c3bb838306ae50147c2545d838a0922a2dc2e51e7d51660e5820aa7df01e49f7545786ae123c1c454558b020e0aa29c02f0491514602d820927c20714779944f85460922a26c4171e29512e2e7835709b20f4aa24cb3b167a17c45a2544781da03cc9fa8e5aa8730b8c17794391c6d511655d823514c5510e072840d286d1cc604282b50dba1fe4398544180fe106c067543f988630f42f88c3aa87b123c71b543b8de21f9c37454399b3604cc740543781621bb415c87378d8e1cdaa1ac19503323932a19c007070550c603980751cb550be07280dd1b5d50b602781f8a85707bc56b5429891e049aa13c2e31de91c0e3ea8702a79f1a4c34780b7279d297e11a8a670be2297aa12c1d90491508e0f78ce4a8430cbca095385a70a0ad2a0fc0b1283b1ba4a0dc6c30e2a4f82a0cc28700b6505e05894158dd21b0c38a8208a7e34fc43885413856a4e1410454118fee1c42a07c7f90e015036349869104fa0a0403e82a32811502e140940983a60922a03c3dd07ea3e0c7b88f9706a60e34a008fa5280b108428f54038fee1dbaa00c40900ba066405886e50dd21af436187870ee610bc27e8380a7ff1c049f9c7f90dcd3d0e9f98f42a7fb1c0c3ea8782a7f701ec0b053d7a7ae05ac03c8deea7f318cc313805f00c20bda9fbc1331ca54fd60d193c8a7e70b947298e99026636fa9f8c7f70da14f8e03e93e2a7df0fd41eb537d80fe4df29f6c6c70e314fae40693e98ffe1f329f3c29d01ce0b129f2c71901621b1c37653e3854609120fdc1fb003a080a9efc07b27bd02a605580a927c3072c10453df820205929eec2b527b702c439787f70dc94f6607282b50e5e1af437280b108123e0a9ebc16702d205ac70f8def27ab013404c53d3882a3e0a51aca45146e142c51a53d180c20a9c0e88216a79f0d3c19653cd8c9e1ab49e5d3530cc51fee00f803303f11b3e40486cf0ff61a329e4c07b02c94d563279354a74b032c196447b8c9611ea0eed3a50e89076e0ed81dd0c754e561899394a78f191c26185b90ce5199e23887970cce1b3636687f2a78b192c35053c389e606dc29653c1811a100a9dfc14d02e54ef632793a8a73b4e743a253bb8fd61cee3ff873a8d971fb4365875f06654ee635e878708614ede32c837d09214ed60d5832d2767033428e53b18cba191c35a82fd0ced4ebe0ea8034a75b070419a53ab8f221ffc3d853a98cfe1aba39ec73d066a1b2c3af53a790124e964058738a7470b5c0ebc68d03ae1cf29d0c63f0ccd1f863f0861aa73f1c143c9c7ef0f251bf636686fc8f1f1e3c3d0c80b0f414e7640587e88f37202c3cd539b8aa218ea9ccc705272f1fbc39e4551805e00c42a85395811a06129c9c62f0c424dba9c8c2a104854e3e2f483faa71b198c3d9c52b089f1fb43f787b2888b111405d844ea717192423d449b8c86126c229846ea71303e408c467b8d6619ea9c3c119005e07fa9c2c7110fee1cba3bac3110d411bce3ba87d50de54e0e06080c700694e0634687bf03af1fbc40041d583aa075c31d537f80fe36dc9bec42107b54dee32d8678a6f314042975377883a11329bac29f0c0914666d584d91b6d145e28c80cb0a2d4dce34683330ffa1ffc3ae46238bda18c43119371862a1a829b7c3130d414db62758683078e177c26e936b8d1a1e849b4c80b0ff54d9e1528244a6cb18fc332856126c71fac3dec7ff0f794d86318862326bf17b4350535d8c7218ac0d081a305e94d6e07f810703054d6621d8443019d4d5e31f864f0cfe16642ce859f0bde4d5633286ad26a71fa49a8c80b10114d3e31f86530956199a0afc10702bd30866108cc5093a33aa610c4a3095a32ea60ec46108c600d2605c4e70d0613f422c84dc9813302425184a71815302660484b71839303e6108c310942303a331c63f0cc5) (ReplayFast.packedGroup 6 0x18cc313820505f5552606480bd27c20824a2e8e76aa8f10649e955459cee544c7385543865e092c1604dc7aa42371aaa0c4151c8154fe14e82f2a7e7005405893f30d7d1c963d78724aa7b18cc31381390266382c71b953b81f254e602f812b034e0bca751cea31de6502603e9408aa6f03e4a995531aa6239b2a89c1d32a2554d6066844caa67017c0d4812aaa630c14783552f87b63c5a3b5c7e70ed554b60ff952b83a609f2a94c2991d85549e1a582feaa4b1d643bc5523867a0b1aa90c07904c20912a8fc29f0c0551dea3b80b0aa3b013c132951b83a607e2a8cc6e701614ffe18280b127fe0552a8bcef3060a3c32a8ac07d2a01544e03e825f048d392e0978e4aaa230cf417d4b2b80a22caaa86c4fd1a5d53c60d194e5853a0cb2a6dc6031e4d52fe06494fea84b01d411d4df38c7e53920b0c07b0d260a6c16080b701ce05844b2d3c901f606223abc2b1066d1c3e03d86930036014402794f08dc30c6c199461f8532092227fc0571bee4f7c03d8abb0c66189c30f832f297e0324065818b0346069417d942500ce536c69089650dc204e40998df329ba393471780fb051e058c19281670eae1ebc376870f016213fc0e146e180ae4f7c03d8e251d063a4c73b812f051e37ec19280fb0eae058c3d781670dda1b84058840b08221054a578e8aa9b7068c0d280cb0192536c7418e930d5253ae3018e98a9b7068c064813329d65372a5fce911bed3a5e40687478ffe1d1a748d3c901f64f7c9de8df31c9704e4712461f9bee4f7c31986270c3e0bd417b81a3054e0cb230fcdf715764f7c03d86930c3e18cc31786270d223a447258e972a1a04e40998df329b638cca2480fb05f6059414d80b7284a0b0413f81d100a252fc0ff859f0ad554369ef807b0c66189c73d8e25025e37ec9c280fb05f6059414d94ff816e0b1a74bce911c9608aca5f950f1d2d52fe099950f1ca137de55d8df71cba39546c1821f1cbe396417394be9bef360c6fb8e21026639526fbd4ff1bee017c07c950d019204aaa86d4ff1bee03e455d86932a1a396410d8e5700a204640c294f981ce53e2a87c67105fd54361738e5e8f1b1e34a85c7590dc554263d786e0aa0f039c13682c0a90701e4073826d290554163f6875ea9ff53fc6c1550385c60d2aa80c1d905420922a7fc1391ca953f629085168d8b1c9400a87af0d8953ae9ef94eaa9f739343548e52a9f309b416254f78cca53d634687eb0ffe1ff2a79c73f0e3b1f6c38e54f18312058aa77c7d50dd53a467488e25027e3602748c137026a361a725ce4b1d2204cc6d954ed853e28d2a75c0cb034a393435494e98c06394a333c63f08aa12d427486668d9b1b343cb54e7889e14b2a72c64f0cc9538e03d816502c21a4c017801b01f607e41368188a9c320343d1c7ff0f451fb63f787eca9bf1bb405854dd9cc24f7c71c54db9c424e146f954d9a7be397aa6bc79f0f6e20423c8c7ff0f21535632282cd05ad534e1ed8f4ca9a3092477b4af595d22d0418d8af4a99f18cc31382faa99b0cf472f54cb84821c8c3f3871529935164a63c5750bf91abe32b85030d5d531616682d4a98701ec1238245005e03249e453df83424f7aa24c07b01f605e40b153bd826604bc6fd4a37855628d620f86029013202c40493bc908f396c2e78e668407080ca1c94491e85080e10194c3108e3b3c10f8d9a8a3314646c14847a7c628d431386330556080ca6182f727be50c4a23832d065e29145168a37108e180c2028423083e109428793dd01ca3e3c7c284d91cd1143e0a8850f1cd5530e155820305de38dc5778f3f1e5e123c58f4aef884a180a51ac20327c60ab4349868f0316068c0d381ab28620d3c5778f2f1e7e28d420a82af056638dc72f94c1891e03cca1d4aef95f62bc4577850b1e7d527620f80cea88f0a141438ec2a85301647808efb288e0674a14541986ae0052101c20329414f561558602a70b03ec9fa4b2b83a207e2580c0b7017a4f5251fc6452939080e9c28a3f27c65264101801b27ea50c417294c12832087ca528d871b020144424c12d1af9080e17293e310924fd4a188a3f055652649c285ef063219f4a609419043e0884a528d591b0e36046c18dbb026a36cc33882031b4617fc580860326aa108c212851916552c062db8b011b4e180c1c6841f1b5d53066c994b9a96a39daa0cc2ab039652dca0c4849947e0aac42480cb0c0521260178a3f055652649c2828700b60cb419781f9294a21249ee94b7880a180a9c2ca3f05560a1c9f1818b014652ac19682e5065e52549e4802f003607e4a529385015128fe51f8f43040a18bc3138b450be2167459d4b279d16063c7214a3f8d86062c5938a3f15d208640a894b705ca5252a5bcae9063219f49e4802f003607e46b18ad5293b0b34a4e5495a92a38840c68e24a957062c73b818d031e396c9ef8e2e8d870ab436154a3847a02c49f987208e3f1fdc38f5493a946524c6e94ab58356147a361cab51e86528417294b70d86105c6d346c39e8652841728ab5296e038402d828b2972364c03a80b10dd21b0c38a94aaa89318bc313859d289152ae0e5805b051652ac6d354b980fa0a8c1228249281a099401781c5294a4fd4a0c80731b0552de070821f296e01f4151824504925034012802f00664fd4a5c94b100e652fe0998e20a973101420684130832)) (q (ReplayFast.packedGroup 6 0xe4c9f794011f2d01966af835b034e55bc6fd80651dce3d4c735816d1e020c1415d84171ef90aee0b68f01039637ec73580730316032c05e805701621b9c37487f90fce1c843b982410b9e3e241ed8f7d06a21604aa58f6a82db37ec73580730316032c06480bd00ae092401981c503a60f6c75c8f890436104c1ae85811ef901966af835b034e062c02b86930d1e1064351834b00ca0aec03980b10dd21f9c3b9816d11e639d47688edb1d8e505e354941691e70324a4488f3043e086c75154898d1e1a4c0d3834b019202f40e281c729a2092475186a91cee3bf4a0bc33109b2309a479c4190316015c039941685771a3c349835b034e0d2c20c8dfb031639647308e551cba1aa410f833111e60aea032c35b034e1a8c20c8dfb031601d40328e591cc2395472e821f06620aea351c4191abe37ec0c580cb017a015c35184ff1cb25224a18884701620f6c374948b1cca0d443f38e630ee6552aa44cdfb0316032405e805704925484a8981c51b92395c038821b29120d72351c4191abe062c02b807301621ba43f3871500ca1a8c73a954504365522351c4191abe062c02b807301621ba43f3877300ca05b437587d50f5a1b943fb86db06b6069c06480bd0d4655ac35494e909b23bf41229521049655546f2556b80e6032405e8ef7048a548412595551bb953a60c585131df637ec06486932a4206140db8a0c8d4710646af818b00ae01cc05886e90fce1dcc032816d0dd61f543d686e70ff21dfc1ad81a70c5e189c33e859d0d46359c7688edb0d5213641ab83d317de14542898d1d0a8a1714181848d091214949b446a38832062c02b807301621ba43f387150dca1fdc36d80c9017a16043518249048a5484a8981c50496082c10d95551b991a8e77b8efd0d52136468e416d8196032405e805707b600cc1a882491df23b0ca2a8efa80cb10646af818b00ae01cc05886eb0faa1d5437487e70e2a1dcc37387f90efe1c8438086e50fee1b6c1ad81a7019602f4317862702da0f5c1ed859d07ba0d44351842927de53a4aa080651bc605aca57554180e63b546e8803f02d6021a032c07300ae1604a2c838300ca0e4ca3d8ddea9d3015c73a8e891d0a51562c0954a8d4702f4065835b034e10640c5805700e602c437387f90e021c843bf86eb0faa1d540b683db06a21ba43f387730d4639d47468e8907325152351d56f06b61a3c29e80bd0196069c20c818b00ae01cc05886e70ff21c04390877f0dd61f543aa816d07ae0f7437287f70f0e1b6c35186a9060a0c8c5fe8bf3037614a4a5785811dbd1a8e7a88f4b0a520e64217416d80e610640c5867d0dea4f9476894d11ad63d3426c85cf17d208f469083d107a60c1c351816ca7cb1aa46e3c305064d1bd637a8e829abf0d6c0d3956f1bf6032406d80dd01a6037c72a8e831d263a6473d8dcb1d1a54849f78e770deb3a2c18285cf09b22fa21add56f0dea37ec0c580c9017a015c7108e2d1c9a01ccab5954106b638bc12481d31c52086cab18e53052a357c1ae80dd01a6371c7194d5f8b0239021aed3e504150d6e37a80cb019253a437a8e2d051a55bc72695412ad637ec71080731abe062c02b867d2ae2390c26c85cf1a422fa435183071c4a036c05886e70ff21c04390877f047a0f441e9816d8bce00441ad835d26d205b40ab55719bf63884039818b019602f402b83db1c820d442c08e3d07260e0c3b987e70dd202c406d8e24aadf18cc31381ab2adb06a417d556b819202f40e281cb049238ba37ac6330c4e0484ab686f4aad3105c74446f58dea55a2a91c5cf1ded0aee14a805701ba02c437287f70e5e0aea37ac13329d63a4cab58dfb1caa1bd405b80c9043e3a04a918e7aa9d706ac74147df8ffe1f7c30d46f5aad604cc06580c90dea0a54a7546f580ae03cc0c595490e321ebc37a8127091e3a22ab6c31905f5542604295090e3155ae0998e74aad30484a675565860a0c82ab1c0cb0192180aaafc6d50e65534606480bd038a072ca68555580725552aacc5750c0d55560b580849ca33c1ca898ec09c97181c7934dfb8c66189c9ef81a305f639440d280cb01925454aaf89232ab237ea491c68f00ea01c403b8e771ba63bf477d93ef091e14f477f8529124537eea8a8e511bf604cc73b4dfb9ca2068c9ef818b017a015caaa8e4b02663a0cab28dfb051e00e407d80b102c61b940b387f70db6021412582512ac639c2aaac0d32aa9559e14782851e1955966e594491bf555560a384ff0196032406d80df1d1a372c9f795551d15558e0e8870f03f155861478f4aaabf39440d2955d82663a4aaadc5cf1f11556620c860327a5555e14b8f06aaab173ca75555186620aeaaa5c393070539469ef81a51c9a55040d18e392a9638b4a8a8e2f051e389406d818b00ae01d405886eb0faa1d5437487e70ee61b943fb86d12aaa394472986a9064a0cc4aa88e32a86715d410b4e518196032402b86072a9a15d47208e51073e50caaaad3df034a3934aa081a31c72552c71695151c5e0a3c71280db0316015c03a80b10dd61f543aa95551c660cc411583251ca21aa4aa68e52aaab4f7c0d28e4d2a82068c71c954b1c5a5454717828f1c4a036c0c5805700ea02c437587d50eaa032c064955129d1554e2948434aaa3062c05b80c90d520c94aa7c32f058d553606580c90b1e181aaa5c1a327be) (q (ReplayFast.packedGroup 6 0x6b47a18291297153461c98ef89c7b0c8471e84fb035653ac09994d09c7b512c0328dfb035a0b8c7408133289655bc03280cb0192030c05e8e4d09b2390c1ed95711c79512e190956f2ac637ec03295152862062c02b8121034e534477b8f59052202c437387f90efe534ca258f4ca9a737ec0329515286255bc0c580570642558c7ac8ef7052202c406580c9018602f4580c3db2ae23d1a0a4c149160152d61488e2f1e02123c66e85f519c52c0658081a700ca38de1718e81026638da580c167064255bcab18e4b1bf60194a8a94310316015c77b8f591d060a440b4816b016238346ee86e729062c043fc8ea904961afc39094d29c2350c47088bef02b603cca7d4e11aa620c147178f010d52123c28a432180ca558c6fd9515286255bc0c580572aae02c419083d3aade558c0328dfb0196032406180bd2af60f6cab88e6286430f4c6fd80652a2a50c4ab7818b00ae558caab80b10dd61f543d683211e0e3bfc73b8e11296a3c0435485290a250c861908dfb00ca5454a18956f0316015cab1955701621b9c3fc87210e02392c05b80c9060a0554007823b04960b12708c3d31bf60194a8a94312ade062c02b95632aae02c437287f70f0e032c05e8eff1cee0e64a5a8f0109b214a477e842f1bbf0f741eb43219bf60194a8a94312ade062c02b95632aae02c437387f90e02392c05b80c901860c846ef8e9f060a56140ad80f11c213a7e73b81691c05377e1908dfb00ca5454a18956f0316015cab1955701621b9c3fc87210e02377c182815b001e08ec12595869bbf059c1e98dfb00ca5454a18956f0316015cab1955701621b943fb8787016e02f477f8e77073205ac6e9804d01360f740db842e86430194a8a8dfb2862558caab956f0316015c058814d1c961bac3ea8755064114961ee842e86430194a8a9557031602dc064832087a737ec0329515286255bc0c580572ac6555c05886eb0faa1eb437387f90efe1c0433e8ddf2af656347838d691dfa0d5c73b95451d3e52d478086a909b20f4c2898bef02ae14542e585c50a4a0c0c07b848d26d13a7e1ab86e70ff21dfc35f86e50fee1d9c368956f1c9637ec0329515286202dc05e805702ce05a4a418e031d3e013401e809b1df20f741c983cd06ea01b40a581e700295636ab18ddf2af60c146fd80652a2a50c4ab7818b00ae555c05886eb0faa1d5472580b701925454aab8321aa9e0c82ac5c0b72b13032416255879bf60194a8a94312ade062c02b95632aae02c437587d50eaa392c05b80c905820cbc190558580ae02c437587d50eaa1ba43f387730dce1fe4390839306a60e0c2ba8217038a550e11d95430641560e19782c0ab03007410b557f97de2f8426c957d891e390aabdc0652a2a37ecabcc4ff2aef211c73655758b9e0f4aa5ac0652a2a52d2aa2c0652a2a39dc6fd8e5b0d26374c0c2816b2a8a55ce35484d91419555e14795569bbf55bcab18dfb00ca5454a18818b0196032406180bd00ae0f5c1ed93ef07ba377c7838ef9052e55c40584ddfaade37ec03295152862062c06480c300ae0a3c05895711cc6377c01c947b1d0955c637487e70ee60d440198057072650cc1c1556faac6105c20a8fa503524fde9fb8e98aa9b0f6c77e552fa9fa10d2a6dc2e31e7d51161718e369c970194a228e4b28723c32725d44501960324725944d29b5392ea228e4b1e293c8e0e781cd0bce4da21e5c28f060a0044009815b07960902725cdfb00ca5454a1894451de60a3c0c5805701621ba43f38773019602f4aa68f23073e392c1c1835106ae54ba725c0cb019215d42bb8e4aaa9b1bac3ea87551bf6511472e8065031655347938e7b2ade3c7c0d481331c6555bea8a8ef3051e4f92ab5c6a9064d511606580c90c065112aa4c22b073e51ae02b946aa88b511403294391d06552403295152872357ca228dfb2862062c02b86930d1e3a64ab480b10dd2395473b834b0fce0c145db8bb10ee6173cab75549a88a3a6402b8dfb00ca5114a1c95151abe3a0ca18818b2a9239dc2e7956901621ba43f387732ade55ac72a556faad2032c05e80570be23a2c1ed8e8906a20e0c1c98e84aad70c146fd80652a2a50c40c580572aab02c4aa5c6eb0faa1d541935549a86237dc73b818b060a552439087f90dce55a40585549847e0ac453054e9891e50eaa69c0652a2a3bdc6fd9431019602f402b803d0392005411e83510b9e534aa22c68f0d26019406580c90c0650e41a5951529d251146218bb3187a08d47838ef70d52551678094b5835252d2a22d51506620ac4a228ef6a9d30194a8a80cb0192180ca1c8d5f0d1e1a4c1a58dfb0316015ca749431286e310c5d98c3d0be654c47ac54e98662019479481331c7151cea398f83081e3e32a68cf53035238e2a44c6e501614f4e9f78f4c9e530b9c7944d5faace0a2477b4065819603243018064975f0c142948bae91e750c472d81cb06b91a8e20a8e6486b70c145f142bb882a3d2a032c35b034e01940b6c16d052a0a5c768416d9dde0a4c7ac40659abe0d6c0d3956f1bf6062c06480bd00ae01947778e6d1d323d647d293d300e602c437487e70e2a05b47838249038a074c760821b041105b66fd8e6d00e6062c02b93d301621b9c3fc87210e02032c05b80bd060a072c11d824b27ae05540ac8011000613647c683d71f060f74a3d8f711bde) (ReplayFast.packedGroup 6 0x1aec00a814f02965062aaec2371efa0e641ab80c1080e037c0398057032e1434780828f01621ba43f3877328030e0c6fdc5750bfd143602b950104923b9c0e982931bf63ae211bd401085208dc15282a9053e0a0c06680bf09b2066401080732aba4fbc1ed83512ade375c02b85fd0aea563476c850d1e29563602b841528e2561a6ebc0dd01a6375aac3c0570ee61c541c183931daa3c440e5821f041555be0cc807300ae02947798efb1d863be40698039082a087cac3555d854a0aa414f8283019a015c77e8f171db60374286c21f039617f42ba835d0a1a3012a00c23705560a0c06680bf09b250047a58f4d1ea20f5c1ed83dd06a252d2a00c23705520a7c14180cd017e13640cc8073280255741eb83db07ba0d44a63956eab0f0e4c0a4c149016155be0cc80732ade3b7c78d8f771ec6087c06e84152aff0e4ca35556f833201cc02b80df081652d476c8f150396558610f835caabb015c7c28f171db6037c20581cb043e5536a63835ca80308dc15280c50332500211bca350c06008411b84d90d1e108c7b9956f288a55fc24785010a7a2f6a11bca35046d50b603e8249004a558211bd57b046e0a3caae84d9033200840398057288a3e1407980df081602c437286e70dd21fdc3fc87e70f0e1c04390877302aa180c7c2840b01be030406380bb1ee60e64a19954d047508de26c819900e608dca16807f0846009c1ed555d946a5572ab0c6930d2201f41228249019e074cab0555d80be0084a16828f2af6557430155838816037c02b8399086a13f41c3555d80e613647c280df0332015c20580b10dd21f9c3b986e70ff21c8438086e50fee1e1c02f8065018202ec7b98399286608ecaa6815501da04aaa19c057038a004c0e5838328663b6aaa6c1670d22092caa683fb013d55367c2840b0d220ffc6f2808317961404217542d89b2066403982372a8a5006a168efa846f3e1420593d31ee5008611b80212aba3932010c14d02a201cc02b8021280210a4aa68283053e0aac15281ad1dee0aec78680d30072093ca3b8084a83f009c0675401804201cc348941f00fe108c1eb83db07ba0d4420180812a9a0a0c15581ad28023d2aaa6d57b283d53ee1268202a83f136411b93cfa88a04cc745402189b20c14a7d80250042009c06280c70492553211bc15302a208dc9e7945b1ea550667c78073080e5064780828d283d50667c78407078601cc0a386930d2252c478f95211bd20ffc0c283e512f94f3e03983051e0201f4a8082a52a8a09247738f89038a074c1498eb9007a4f3c51a8f8ea79f015c06f840701621b9c3fc86bf28323df211bc05f29f608dc7a582ab2b0508de02f94fb09b2054c0a6815100e6015c20a93cf2b0e10a420f8a37035a3d34069803900fe0f5c1ed83dd06a2021c36f86dd0fce1fe436086e7002a08dc058558789b2017ca7d86912ade01fc21183d707b60f741a884030102560c14182ab296a06b2ac1c4d92ade55ee2118602a79f4f3c20f94d327aa3bda9e7c05f00ca1a44ab7807f08460f5caa28ef705560b9420180cf01ce4f3aab7cf4d05ca3ccaa7dc4d9060a53ec77d95451ee555860748280aa8b01f415282490066108c1ed54fb860a0544a16c41509b201cc02b942d0852107ca698efd1cee029403f83d701b600e41ee947b29d70a0c30154d3883e52ee1528602a85b105426c807300ca1a449e9807f08460f5c1ed83dd00660d442018081285a52d405282a5049152d6039940181be0e64a00542d85060a24067824901ce3bca9e9c0571d163bf47c280db00fa5404152824907323b6c0e982931d6237ee058821b007a052637486d500d9019606480cb1bf6052406980df00ca372473493ef0c0655ea742cfa5091e394a725cef71c5e3c04783848f0d52338a37acde927de3e3a362cdef27de3e5a0d6cf531ea2377426c93d2814b3c046e98eff09b24fbc77e40658292036c03280a505c63a02052c14901b6034c6e580df1d1a4fbc74580a506aa3a12052c14901b6034c6e580df1d1a4fbc74580652a2a39dcab18e990b9e037473d80a51bf650c474186f5060a3a4c0d48e2501e606b473881d104da50b20d6c057007a07243628240829337ec0a48e651c9606b2a25cf831d1251cc206816b29354f5ea8a8ef49e473a647ac93d7060a092c0ad800f04751bbe37780b09ae713b4182867d0b9e136426d83cb180208fc12083cf1ae61a9479154459c9a13647214e4b8352052471ed4bb1d110f4eab095151df50c86aab94ea835b0c840328dfb035a0b8c0a48f2e864301940a483d32a2a3bec6fd94310316015c0d38f4b060a0a3c05883210dce1fe438087212ac60554007823b04963df46fd80652a2a50c40c5805701621bac3ea87550292392c05b80c91f061aa4ac1832287a7032c06486032a8e3df2190c0652a2a052477d81a71e960a3c6fd94310316015c05886eb0faa1d54ab18f7d1e960a3c1828f830d520c8c0da8e88829337ec03295152862062c02b95632ade05247368e5b07a60a440584149829238f45f541498292512c190956f2ac637ec03295152862062c02b8e3d288a02c4a7d81ad296a3d0aa22d44b064237ec03295152862062c37387f90e02055c07994451c7138f6a2583212ade558c6fd80652a2a50c40c580571c7a02c4a6994fb835653ae77b82911eb1534e03295151bf6)))) (q (q (ReplayFast.packedGroup 6 0x1ba43f387732a8e015c7c18f71064e0e4c2858380a80f053c032940701b6037406f8dd7283f3d64746540781160084a0f81fd0522053c03f9547033201cc02b80b10dca1ba43fb87e70db61c54a0394b52996524c9f7841b07ae0f6c1ee83512b0e1604aa08e74a997551c039819903fa0a4402b80b10dd21f9c3b986e50fee1e1ca6585812b05532e76894a1a9423b3aa5ac1fd1db2532c78a54078042551c03981990116507c0fe829100ae02c437487e70e2a1dcc37287f70f0e189c0a7862f0b3a01943478f59296a55c4a038bfd2afe2fce744853d17e555fe1cc85812aa7554c73a540780e60664148805701620534a0394aeaae30194052956f9e960cb419e8f2ea96b524c7bb54078dca1fdc3858065280e51d6a3a85291d1152be03287539da21d4c19654078dda1ebc3eb8291280d3d6603f8f58a9270a4402b94ad1dbd51d67a5832d065e070c744541f8042053c045819900e60c1411b941ea8e3039c201541fa83e034c06f86c4a83f0a3caa3805701621b9437486eb0fee1f9c3ea86d10f0e1dcc3aa954b1f0601fcaa38065064e02947cb8f59883603ac26bd41f07b5029602b839900fe142c2808381085e0d441ee83d88117022c05295151dee0bbca5c40a58042022c0fe9547033201cc05284d705060a8c14c8f4b1da23c342c080dd043e55fc7a344d7814a008404581fd029e0194aca84d702da0a2c14a832d1d8e1d4e19e8ece89af01fc124803307b20f741ed841b03a6091412586270c5e1674aa3819900e6015c05886e50fee1b6c3c395972b22025cab8850128ea10cc76f85811eed07f67a18f58814b022c0a780212a8e066403980571e0e3b0c77b829503fa5654a3880a483fb00847838ec3052a022c77b8efb029e01fc066829d07ae0f6c1ee8351296a55ba052c6f1285238bc1728ef48117053c03f80212a8e066403980570d261a4426b80cd05060f5c1ed83dd0066007c1a8808b2a2a0a6c77d8ef91de652d401f839301ba029405880810dca09f43fb86db0ece02241ba94930aa607f2045c14f00fe135c06683db00660a0c3a98299048e022c9e7c0dd01be375e6eb93ef1e35022e1258021029e01fc1eb9547033201cc02b80b10dca1fdc368954b0d5255c421493ef180a01cc02b80b10dca1fdc36d807f07ae0f740a6808b295e37442c093ceaae31a4420180972b32289aaa5c0571dde3e0c7938f71043e00fc1c9806c8ea7053c03f84d7019a0f6c1a883d707ba0a0c0108efb1e0e52d4aa580d30149135e0a7807f0042551c0cc807300ae56543a980612a2a3becaab80b109ae106c77c957107b5135e26b84d92a9f545478386a92b363012191d5152aae553c191559baa2a3bfc1cc954700e6066402b955701621bb43d787d70dca1fdc3c38f070d5235a433e83030bf615f42bf861b0fc61f6c3e88d530862177c2eb559580fe019406880dd01a6037c0528249004a033c20d8f1b2a42379a3a9c021063205b40a7807f2a8e0664039805701621b943fb86db0ea61aa4aa58245049200cc0e983db07b2106caca9599829a3012acbc039011156561ee824b00ae02c437287f70db6022cac88097144d56466f38dd11bc637341cc8581043651aaaa5c6a90042551c0398199063205b402b80b10dda1ebc3eb8efb1d86501e2c085fa8ea701fc03980651e0e0914124824b0066074c1ec8ec107ba501c01e80891bdd053e26c80212a8e06640398f8d029e565c77e87531e9a0a9c14e95952b211d4e26c95971dfa053c14180211f1a551c0cc807300ae0c14354875305363c5c06e95548ea7008426c8f8d0d52565c77e8305029e0a0caa3819900e6015c76d81cb2a9602c402b83270ea61f9c38a80670411552e35483050332552aacbc0212a8e01cc0cc814f0506015c26c82991e2e037405f95011f1a0a8c7a686a929224f3e05886ed0f5e1f5c2fd414f804213647c6814f1dfa0a44aa3819900e6015c9e780b12b2b036c74553cf804213647c6814f1dfa0a4403286e90fce1c549f28f4d065a1b549e78edaa7cb1bac3ea875527ca3e32ac9c0bb058d053e01084d91f1a551c0cc8073029e03740698f172a423792ac8cedb1e2e532e10f94b2a79f0bbc9e74bf38a522fca9f2c29103324f920a7c05700fa053aa0ac2e31e651b5602b93e1043e3ccc19e8f16846f1aa4602414faa02092476d81c503a60a5475880b104365052010c07300ae008411b814f084655147be8f011ed600fc1c994cb1f1e4fbc6f480d32af60a0c14f82a91e3e3b9c12781cb043e08ec03686d50e45532e039805701be10243018283053e0aa41558f1f1dce3d4c10f81970291053e11b802100e6015c7c4814f083e5644141829f05520aac1528f1f1dce3d4c78080dd0396087c0cb95930792532aac9c41f00ae5532ac8ca35029d563e06e840f2a91053e11b8f8900e6015c7c780df080e053c0668283053e0aa415582a51e3e3b9c7a98f01043e072c0cb954c829f053c3015401880e015c1ab9400aabb015ca00c3990705053e11b8f891f1e03047be8357073255747a9814f1e025004a2dd45b286950669f08dfb0d8d50061cc82371f120d5c203805728325002a22c33d1e7d50667c4840701be01cc02b87730fce1ba4058828d1dce0bbc74981332889053e7c780df00e6015ca8082491dce07140e98eb9043600f403686d10fee) (q (ReplayFast.packedGroup 6 0x2fe411f85e70396073c0e6857f1ace4da22c1c0210b061f347c68def884a299e15486028f9b00840328ed51bdd160ea2281ad051e01cc0cb805701621ba43f387150dce1fe43908305004213ec33e94751db63c5c0e5821f048208eca2c85e10a8a174c2c187cd0ffe20343558a66a88b0084a49829b1bde2bbc7c64def80c206b41478073032e015c05886e90fce1dcc37387f90e421b943fb8787060a0084032944528023be42ba83dd078e0f94ac088d9047e147c12580bb084a02746f75493804251d47c6948d884a547aa3ac1ad051e01cc0cb805701621b9c3fc87210dca1fdc3c38305004251140328ef9078e090428f81cb084a3bbaa22c0650a3e3e7e20e84251f2d3be61cc94fd085d06b60108f9f0359270603f842100ca146c1eb8319028e1a4c3478efb1df2105c20483931e0e3bfc9f7957b087a374c0c2829f1cee0d2c0b58ef3066227027cfc065280906b601081ad28e63e7c14b8197004201cc02b80b10dca1fdc3c394452a2a3beca2dd51528b65196032851ea8b7107477f9455873254baa22cf9f052e065c01093d3014a5114010819700e63b6414b80570162019476a807d048a092c37287f70e5e0a5c78a821f056d511614b8073032e015c05886e90fce1c546e68edb29223c5c10f820c9b9b01cc02b80b100ca052c7638dcd1dab033428f4dcd80fa1b943fb86d100ae09240e98e9d007a089403683931da9052e03e805701621ba43f3877300ca1604a00851f019a10741248f1b038a5582052c07d00e6015c05882992a260f141228249049607140528f730dce1fe435f86e50fee1b6c03980571d5e378c01e814a814b01cc02b80b10dce1fe435f86e50fee1b6c6e6803d280e3b6c6e883570149501e02b858104360d726e6c6e70ff21afc37287f70db601cc02b8eb11b9a0d5c01c80a5814a02129e9c29700e6065c02b80b10dd21f9c3b98efd1d863bec9e7c0650b02500477f841d0a3d3e7e01081ad28e63c1c03e95011dde0c640b6819700e6015c05886e50fee1b447288f27043e3e0c7b5c0651ed60e741cc8f9f1f2e1074299851a9ed701f4032805700da00e401e851f1bde3b0406694649ca31ba43f387151e0e01f4a808eef063205b402b8e510436071c1044eb99ae63dcc77d840729a63dda6b9c40f08123bf4a698f848deb0a241498ec68a1f015c76c8efb1e2a01f41528249043e071410541ad80ca022a0a7cefd29a64f4a045c4250a3d0086010808b029e3df40d686f517fa3d4ca2d83279f4a143c148841700e6015c0e583270b0235cc1ae4bfd8dea01cc0cb830517f91bd606980df0de92ff67d2829117fa3df420b8eb91e8f30142f88bfe9d73015c05886e90fce1dcc1c183531ed5375e1ec8bf387ba10c20d6c02101163e940a78f7d082e01fc0398f012a023b9c14a85811bae06b47a9819717e5375e0458f01029e0374aca82991e3d2fce03f95011dce2ff47be8bf328d635ce10f8f1e97fb3df41c98f6a97e73df403f8065053214347ac83991f1d053e045814f01b63a4a385c58117f10f1614c9520829f00840458fa51f12104c0a78f53035a3c042e783c50a1f536c77343c58042022c7d281ad1e0201cc0a383271e3e087c55f94b30a1e2982193c065053a511419641ad80e6015c03e950105463b9c1248295038a074c75c821b04121c643d786ed01620634749414f8042022c7d2841300e6015c0cb829701621b9c3fc87010e421dfc0a795151e02173c1828d730482003c0aa414f8042022c7d2841300e6065c02b829701621b9c3fc87211dce053c78085cf060a072c120414f81163b9c0108fa5082601cc0cb8057052e02c40a78f1f043e01f414b80b10dd21f9c38a93db0496091c0e28208829f01f437387f90d7e1b943fb86db011601cc02b82992a4209141248de90496071401c814bab2e02141e280a582960052045c021029e022c5fe80a5064e034c06f943903590c9e0458021029e2ff405281fd052201fcaa3819900e6015c05886e50dd21fdc3f386db0f0e1dcc19394391e1a3d2c11b8f511e8e06b2362c24f1bad0c9e010954700e60664045814f17fa02940fe829100ae02c437487e70ee61b943fb878700ca0a6c7ac83270d8a01947ac868f2ae22fcc11bc07f00ae08da292c39900fe015c292432780ca0a6c7ac807303320a440a683270d8b3d441718f36864f0a6c02b80b10dca1fdc385806528ea015c05886e50fee1e1c37487e70ee601fc11bc399086a10c427e83dd07020d441ec40a5833201cc182823705364f3c11b829b014908de11b80d301be1b14354806714cd08de1478327014b08dc0524525aaba0e1c1a884fd0a4a0f62052d547051e015c05886e90fce1dcc37287f70f0e1b6c7c18f27280e0294602540780fe1b147cb8f47849e106c6ebcddf2b2d0c9eaa3805701621bac3ea87552ad601947ac954700ae02c437587d50eaa1ba43f387730dca1fdc3c38f831f2e02941934bfd8116053c010940717fa3d1c06e80d301be06b414e8dd69e8f00840a7808b280e2ff40fe807f019a0f6c1a882832a8e0664039805701621ba43f387731e8e0a74a5a958d0b0252827a3c02103fa015c7a58ed128aa3d1a5fec07f019a0f6c1a882830c4e18bc2ce9547033201cc02b8305292602c406980df29361b143548bfd0b025232a49c283033208dc37587d50eaa) (ReplayFast.packedGroup 6 0x65c0398057000e0f2c0368efb0436544c757414f804201cc02b862f0c4e10241cc814f2a3e05b42ce87791ea63b440fe81990b0202c468e86e50dd21fdc3f387870ee610d428181ac8ef3053ca8f816d081201cc02b81970ef202c26e5d57507ca3b0c1e28dd097e71aa468e477980ae10241cc951f0dd21f9c3b981ad0dce1fe438086e50fee1e1c0cb86270c5e16741ad877900fe2fcc1eb477988521a3c29e839908121de4aae85812aa63b9a1adc4290d1e14f40108fa51d323944294835a8ef30084039801106ae0dfc0ab8e8b036e342a0d6c381070e0d441ab8d6f29223e320a7c3990812008403980570c5e189c0a78f531da206640d681fd02da16742c080b11a3a1b9437487f70fce1e1c3b984350a060e1a0d6c0cd08120084039805708463d341ab81ad0a1b37eca0041ad8ee21dcc3fc87e70efe1ba41e680b107ca0a346ee83c51ded053e1cc8409085201cc02b8197029e05b421380b10dce1fe438087790a1a031c010806503591436039819700ae02c437587d50f5a1b9c3fc8701019a030401081471c223a1428695130492123c71481c5280e38b23bcc6e90fce1dcc37387f90e021b943fb8787032e03041cc8409004201cc02b8381070e0d4400883d902b6055c1ee8305085e39440db85811ce9053e0cb80cd018e0304204807300ca015c0a78dcb01620a3c1498ee71d86123c1248e2d005e04aa0a7c423032e03340608399081201cc02b8e9f01620a3c149814f1d860d5c1e2824507023744125877907ca542cacb4e9f80ae1b9c37487f90fce1c043b980a50701372e21180cd08121b9c37487f90fce1c043b980a51bf65572269c0c7035b04ac0cb80cd018201cc01780ed01f209240ad8157060a3a7a052c197004201cc008835702b60c140a7402180ca00840d680a501a2036c06e80d301be3a0c73d8dcb053a0cb403c8e8d067a107426953cfa7aa07f236ec62f0c4e3b6436e8f14814b008403280a50a3d3d9e0a3818d292a0bbc7414f3781ce51d26e6c29d283d35be03f83da89a74fe406740a5835a00843178627084a07f40528f4b09a63c54a1c8ed90dbb167410f857f956e2aec2f88ac289a7019406681ad2ade02960d68021084a07f420e862f0c4e02947a884d31e3650e476f859d0b02087c55b44d380ca03340d68021083a02947a8832d067a3cda052c1ad004210940fe8421080a13ec03980570cfa0e6405282910dba50e47a68d6b09a6173c5ff8d5302a202c437286e90fee1f9c3c38773086250041f1857f290d1b760108425083a1b740d681fd014a0a441cc8421080a01cc0a380570c5e189c2ce8d6f0b9e1d4c058815117fd35be03280571e2e3b6ca48821f28bd1b760d6802108421b746b794151e9935be6e681ad004210940fe8d6f01493ccea5e8e8a9b9b101403981ad004210940fe80a50522015c0a880b10ea71b943fb878728a91b760d68021014a108406680650dba1d4c7a6832d067a3cca3a9c021084a189c317859d035a07f406680650b9e2fe42c087528dbb06b4010842503fa02941488405019a01cc02b815101621ba43f38715295a52ba052c1ad0dba0084212841d014a0e640d681fd0842101406680c1028e18bc313859d0f1209141258d6702a23d1c5fd4d67978601cc02b8dcd1e2e3b6c10f93da97870a2c14a8ec68f13015c7798ec3043e1604a3640a5835a029436ed515284e3bda052c1ad004210940fe8421083a101403980570c5e189c2ce86dd1ace1e2405283c51d860a549e794ab0d910296052818d1b951e26348808107ca0ffc5e28bcb0be22f0a36ec1ad00421014066807300ca05440a687890dba02941e28ef7065a0cf477a40a5835a008421281fd084210146e980a51ba11e260d68021084a07f421084051dfa3b6c052c29501491b7601c83e5010e1b743fc87891df106b60d680db1ece3a22a22c41d1eed3d9e0d680db01a6037c6e5807901ba39eca19830501a201947b39475288a4fbc746547580c20a6c0674f67804210847b354458c5e189ca8f859d1d163a6473a85cf0e1550ce73b83c51b953e1e6f383c51dfd3d9e0d680df01a60374010841d1f3e3e1478d8de7078a3bfc7b1c3051adf173c5ff41558e021c843bf81549abb01fc21080650a360f5c182951f1aba14cc21e8bbd1ac70e741c98f669abb0a3c02b8edf1e363d8c10f803f072601b436887f70e224f820d6c02100ca50140d64c0180fe0f6c01383d70d220a6c7ac9471019d06b60108065035a101428f4bb186622ec20e7c065080a146c20784091f0a14cc745813f1f0d06b60d6828f032e01cc02b80b10dce1fe438087210efe073c60081551ee530060e780210f9b019426d851e8d4b0a6c301458380ae15d41ae821f1e29136e2128f82839f0084032851f035a0a3c039819700ae02c437387f90e021c843bf858302aa35bc3e680610dd21f9c3b986e50fee1e1c182802109f6033420e8f85073250cc1208f47070610c41ac936c839b02ec06682c482ab0c14147819700e619f426d84d30796173c1e7824111b208fc60083dd0bce003c0e481cf039a092c352815502ce020c9b48d5d1ac6013c05047cd8b0617bc0d6828f00e6065c02b80b10dce1fe43bf87210e020c1431786270b3a1f346b3d49117f51f362f786270c5e1674182828f032e01cc33e84db09a60f2c2e783cf0482))) (q (ReplayFast.packedGroup 6 0x3d747a64e5180e6015c05880bb029e0a6c03080211d6238de37587d50f5a1b9c3fc877f06b6053c14d9515004201cc032867d1ca23bfc6b486a90a2a3d645f78d210a2612342448efd0606172c2e28357079a372e27893689ae301cc33e8423083e3e147a88d711dfe0d5c147830501622fa45f786e70b92174435387f90e021dfc0ad8dcb02b10d6e0a7835b1aeb065c7b346a58a3e38a21adc35b029e0bbc71b435b9aea1a941ad8b00926f24dc7a64b0180ca0f4e28f8f7c86b701cc02b814f0d4a0f4c0588e7706b63d2a352cd75029e5454010807300ca015c58086a5064202c437387f90efe38e477b81fd1eba30047a64e398dce1fe43bf814f2a2a019428f8bfd804201cc7d28f0117fa3d747c44b019aea053c14d951500c2008403980571cee0c8405886e70ff21dfc1ad8ef703fa3d747a6807f16010d6e37587d50f5a13ec0a79515004238e41ad4e779aea1a96352814e9aeb053c6ba82e31e5e35d40a782ef06323d9c1719515004201cc02b8ef91e8639dc19384211dc60a4405886e70ff21dfc7998f5d86ae55d2794c38100220d5c0938e429dc7053c17193d6864f0c9c7804e7787320084039805709f639dc14880b10dd21f9c3b9943d1dc53be66ba814f05c6109479f8d75029e0bbc21284290d1e14f418c8f672a2a008403980571cee3be40588f2304723484686850319b93c8e5f78be30a062f6277cc4231aea053c1778f330dd21f9c3b9814f0536143273bc4290d1e14f473b8e2f0a52123c66c4d759aea3d2c0a795151aea3a7e0108efb1d030c145f54e398d522fbc28983050a5239da6bac14f1aea065c0ca8f291c7135d60a795151aea0c84010807300ae02c474086e70ff21dfc77c8f5303fa10847a683571d3d3be60a795151aea0c84039805701621bac3ea87550dce1fe439087011d0202ec14d80211dd60c140ad800f2a853baea8a8f010dca1fdc3c3945a9d030e646ba814f004201cc02b80b10dd21f9c3b98e8103fa3ca471c848f1dc733741c385f119c53a060398057016210a427d84270176053c14d806100423a04758c30517de56143548f709d031bac3ea87ad078610a40a780211ca21454244954e9aeb053ca8a802100e6015c33e8425084638a46ba8f4b1ada3bec7be8f73060a0a3c5f48bef016217242e886a70dce1fe438087210efe05640ad83cb1b97372c1e64e29832e06647a94d75884610940a7951500e6015c7148d7501623a0c1478e769c5310a40a79515004201cc02b868f0a7a35d40588e290a523d4c1478f009c532f8c6898d0d04720c7477b4d75829e0a6c62fcdfb014b1ba43f387730dce1fe438094012aba02947a6493f80ca0a74196833d1d01053e032814f053a0cb419e953d1d0106b614693e0829f06b4010814f2a3e24fc7a5493780fa548c49b493f83fa3b443178627127d053e0a781ad1ea23b44010862f0c4e107c7a5859d1aea07f20d6c02100ca06b4202851f18bd384620280650a3600840a3869328e63ddc03f83d727de14cc21e81851eba512c7bd83a913a9317e62f95471f4a105c7c64c5f880a547a0d6c1ad029e5194010862f0c4e10742128f9f288a3b7c49fc59d1ae906b60a7802100ca06b4a8f8c5f1dce3b7c77786a901d62fbc49f8941019e0c14a944c5f832e01cc02b81ad2a3e05b462f80b09bc705acab94c5f82da053c010862f0c4e16747c68c5f1aeb160468d4c5f8dce1fe43908701032e00840398f971ca203ac1828f2302b106b60a781ad02da38a40cb807300ae02c437587d50f5a008431786270b3a35d47738edf1dde1aa428a8d1d09060df42bb8ee318be0edc7754d75832e01cc02b80b10dd21f9c38a80cd018200846ba858117ce347418286a91e0251741074d75832e01cc02b80b10dce1fe43bf87210e02008433e8fa51aea3e5c728841b27ca0c141e58be917de05640ad83cd0b9217443538dcb89f203dc07a9368835b03340cb814f004201cc03280570846107c7c28f8f1dbe3ddc14980b10dce1ba43fc87e70e021dcc6fd945709a6391a0a7c14f035a1014a3241ad835a3b440a780650a3e0084039842508423d2c0fe8f4d0b020d5ca008e9f0ee21de63fc877e835b06b42028409081a547c7c141ad829e01940d6851e89b701fc1eb41ad832e053c010807300ae1094210816d01621b9437387f70ff21e1c3bf81ad1db23b6c77783571b963be20d6c073032e015c05886e70ff21dfc37287f70db6108406680c1004206b41cc84db1ee61de41e883cd0b9e001c6f141ad80e6065c02b80b10dce1fe43bf87210e021b943fb86d10c4e1094317859d0842031c0108e111ee61de40d683cc9c2301cc0cb805701621b9c3fc870100420194708830502b62f9c07680f30b0204ac7294e1180e6065c02b80b10dd21f9c3b98e5127a61604a89946b2802086c758414f829e38447a5541588163df2708ce11029e0084a8f8f8d9efa3a147c14eaf80ae02c437287f70da201b4002835c9c23053c7088f4a87c30f849b44e9faaea0f3477b83e5078a3772708c14f0042015c7088e289d0b1aa469245158d521452714c0211efa3b647c186a917de0c1477d95131d5e086c5514e11832e101406680c100e6108c7b98ed9052602c437286e70fee1fe436d87010e421dfc3bc83cd000e0f2c6f1cefb078a09146f1824b01111de61ef8f5c835b) (q (ReplayFast.packedGroup 6 0x19f4463850f2a2a299c6af8425084638a46b68f731efa3d2c77d80b1060a1b9c5f48bef0ff217242e886a70e021c843bf83cb02b60f3407b80f507c1143e00188c700ca24ec3528003118e24ec0a780730a1e3b44a5d82870b063bda287c003118e0a243788003118e24ec2fe857500e6015c05886e90fce1c540a7850e9277053c0398057019a10947148ed91e960a4c10f80b10dd21f9c38a8dfb1db2015ca2c850e918f053c78a4583839602962c185fc800700843178627014a000ca1c8f430ea7167436a40038006019435280a50ea65454190802100060e64039805701621b9437387f70ff21e1c3bf88c703fa3bdc7ae893b0862377c7a648c7814a1d4ca8a832100e6015c05886e50fee1e1c01080030732019446386f1860a1bc2463cf071a4a10d435485210a363c023a9c14f014a000c010807300ae18bc313816d0b3a231c3a980b0918f189c317859d02da0e6403286e50dd21fdc3f386d10e2a147c37b86d500ae3bbc10f806d000a082237bc6270c5e16747868ec71e4e3c7c286c6a90b023472052c00327aa000c53380650d4a053c0398057014a559c05886e90fce1c5419386f1060a3b441c3c21f27c10c9e0398057029e559c05886e70ff21c04118802100ca545c463815b01da03cc75440a5829e0c9c05286f5050e3b42052c32700060e64039805701620d64aa282a52ab202921acc0731d86087ca638eae864f053c7868ef32a8a0a946ba40038042000ca8a832728720d640cb8e2903fa3bdc2108f4d0b9e347a1acc02100065454193943906420e6403980570cfa02c437286e90fee1f9c3c387730a1a1bc4182830703fa35ac6928d1f086a10c42e685c70be213c4aae83870cae0d649b446f180422faa286cef71e0e349468f86a90be23c04a0084211df90c9e0018425064e38a41779434864f108c21280032a2a03341cc814f0042015c19382e305de1bdc28682851282337411c8bd88a1b0e64039805701621ba43f387730de23ca479f850d2af9250678f848f1c651bde7808efd1c5e0d5ca14848f0dee54941c04327884603340a7807300ae300421180032a2a03340a7807300ae3bdc77982891281000e010862f0c4e0c9c2ce80030ea7065c0fe86d59a4a347c2f88d1a8007053c193878900e6015c05886d50dd21f9c38a80031e8652b4a504003829e0c9c3c486d5046201cc02b80b1073200845e18d6700061d4c7734d678c4e18bc2ce8ec72a2e3c9c2c08be6978708c40a7878900422f0c0018ed11c723bba001c07300ae02c437387f90e021b943fb86d10042051c10f8eaf00da160400181fd2a62056a5e1cf0d1c723c9a3c4c16d17863d0a36ac14f019a03040a3842907320c9c3c482450492092c019807300ae02c437287f70da21e1c36a8dd7084e359c777821f1ed5375e1cc8dd68f13189c317859d0f123c1a36acec71d463c9c0e39406864f03341cc814f00ca015c2128327015606647148ee71e3e0cb410f832f06b65064780435b819a03041248245038a092ca094327884a053c039805706b60c9c7738f1f043e0a1c058941d1c790c9e0a7832704621b543b7d447051a3b1a36ac32700ca03341ad832d084601cc02b80b10dd21f9c38a850d0daa3b6a286c07300ae02c437487e70ee61432193c0cd06b6108c0608399029e01cc02b8327049200bc0e98e3d1d620a1c76d8e9d007a089403686d10fee1dbc2864eb1819a031c0a7806500ae3b1c78b8ea306ae00f410d806d0da21fdc3b78381091e3aa60958e329c7b0334060839900ca0cb41978327048a092c211805701621ba43f387730e2a38f42ff93dd0aea087ca008eda9c7b03340608ec71d46086ca2843279de63b0c143832698bf0c1452d435b884603340608399029e01cc02b8c5f06b609240e98d751da23c347548287043e00f40a44d75829e01cc02b86f51281317e21180cd029e01cc02b8c01aace250662f80b086b703340a780731de63bdc7618289064f087c6fd8eae829f01940a7829b064e10141ad89410c06551c580ce111ef925061ad84050536103c49b8f592a3e51ca49bcc011f090d6e2028409080e30047b94327829e35d40a7832706b60bbc71e435b864e0d6c0a7829b2a2a018401080651cee180c49b8b011d62250249bcf5103fa03ac7ac8937019d25067838ef71dfe1aa40758941019d39dea228efb1c6e3d2c7be8e39860a1aa45f74e379f0635c620f8f76864f053ca8a802100ca35c471b951f1e863b8c71c851f064d38de6b8814f05de0d6ca8a802100e6015c71b8f431dc638e4193841d08423bfc7c282911ced1de63bc80b09dc735c40a7806505360bbc1ad9515004201cc02b8e471c5e3d641488e431cef02c47ae87798ef21b9a71cc07301e6123c66e8ce30bea50ea71bc0730d1e109420f8e510a7a3bfc7238f2301e6123c66e8239287535c61ad814f05365454010807300ca015c6b88603064202c437387f90efe39dc71c807300ae053ca8a829b06b635c430183210162018401080651c6e3ac61828bef11961aa406780eb1f2d35c61ad814f2a2a01cc02b8d711ca20c840588eb11ea210747a94eb18dce1fe43bf835b1ca2053ca8a802100e63bac5fe841d08423e7c7ae8f849ca3109420f8f8e9ae30d6c0a7829b2a2a0084039806500ae35c419080b10dce1fe43bf8e511cef3bdc7a881fd1eb2) (ReplayFast.packedGroup 6 0xa3ca76829f00ca1b5428d8e6927be059472380fb0dbb04bc70b46d580061b1603286a59cca4f7c2e5c1651c8203ec2c1c12f1c25146e00180650042399c9ef81651c8603ec1e9c12f1c2903dea7680f72a2a0f4a287c0e703110f4e0018e5b06074f7c717807b00ca059407d81cf825e380a0a7d4030da103dea8f83d3053e000c0608423084a073c07b814f00d20a4c18143d381a6037c7c3430380ee101414f800300ae02c437487e70ee600847348e511bf64f7ca2b8e4681ef000c0328e6501ee3bea0e7c00300ca396407b8ec2829f000c0328e671dfa03dea29816480d3066c0cf8e4d27be39aa010cdfb001f015c03b86c92801000e00180db01ba39ec007800301b624fa007c00301ba036c73d830300ca008400180dd01a6037c07b81cf029e0a6c7ac806903fa3d342e7800f153d01a603280210006037406980df01ee073c0a7829b1eb20c0c068830517d2232ca3a841d00d238e4aad406980ca008400180dd01a6037c07b81cf01a2053c4659475083a3e9452d8003004201a45dc843b1e45053e18180650042000c06e80d301be03dc0e7814f1bba07f49f78f4d0b9e0c9e76881fd0c5e189c2ce8f4b0b0234620a7c021029e0c0e00180dd01b639ec00180d301b650ca0e7c62f0c4e3c6c7a88f971f0e0c1471c8be917de3e3c2e785f11f0a2f9c21089370b3903de0e7841f2a3e000c06e80650042037c07b814f1e19073e00180df01a603740108f1b1ea23e1c0a7c30514b6003e03380038042053c0078003039e3d0ca1c835b293e087c18141cf8006003c20293d48007003c0a780210d261a3c19381cf06b6000c1828be917de17cc1a58e9905770cc45d64003801e073caa3800303fa0f4c7a941cf801e073c15494b6839f003c2028065039e0aec28f8f52839f073c2878327029e0084349868f060a0d2c5d683311d11073e2c1850f064e003c2028021028e0194349840f082a073c7a98f4d0a363a0c03f93ef07ae14cc21e81851bba358c0b589d4839f003c20a840f0006053c01083050b9635740e745cb84621a4c3488f8927de09f46f4824f15c9160e19380031ea23ddc007840514ce000c20784151f0a35747c7450f801e1014533814f1e1a0c9c78a800f0006053c20784151e2e357478f4327801e000c0a78021064e551c1ad83e1082e2c021f0c6930d1e07f4783807d2a023bbc1a58e99043e0cc453543d3882e38421add44d1e4d0c9e00782091dee3bec20a8d7313823c02104c405297503de78d8ef3054a50b2007c021064e003c1048f43287203dc181c62f0c4e2a8c54f85f10b3a2a7211dc057043e0d6a104c00f0556000c1938209050a08ec51a80731dbe0bbc5338e471ae23944079819529d108ee1938209050a003c155800300e6015c10f93e10e321ebc37680b1033239443014209864e000c00782ab146e0194196832f00ae3bfc03e950127c6092476f824b038a087c1439412801f008411d800f1d023d2a007c23b001e000c1ac807300ae0c9c0a782092a2a357c05886e70ff21dfc37287f70db600841818f5103fa3d747a6807f27de106c3628ddc86071bc411dc00f00060824a8a802100ca3c1c77b8ef5047639dc1e9423b84760824007802100ca5454173851f1c9508ee10495151ad2000c77f8ef7001e3c1c1ac807300ae0c9c0a78d5f01621bac3ea87ad0dce1fe43bf80210cfa107420d8bfd1dfa14543548357079a12342448bef1a42144c2ef83030b96372a007c00306b201cc02b8327029e0824a8a8d5f01621b9c3fc87210e020aa41f0800f1ea2107c30385750b1e3d2caa48f56801f0aa4001802100e60c14465815b02b2003c07881670476092c127824d146a385c6f38eb314ce014405d809887c30aa4a8a8eff083e181c2ba858f1df65524782420984120d640b686270c5e167401086d5029e01cc02b80b10dca1fdc368954a8413000c1ac814f00e608246b883e12ace1a9428785831da1143e039805701621b9c3fc87210e02000c6b88327029e008418288cb02b6056400781670476092c127824d014a143a352c00306b201cc0a783e12ace08246b885831dbd0f860018359041235c4a5d8efa86b3065c0c68e82841308241ac814f2ace0c9c010807300ae02c437387f90e021c841f08ed1060a232c0ad8159001e059c11d824b049e0934287cdd1290a3a721f0c6e90fce1c5420f8057043e53221acc3270006008476f83e11ea108261938209083e534ca758ef7032e53441ac4209864e000c76f8eff1ea20a4c03e82a50492065c0e28208864f000c0a780211e360c9c2878f1528723b1c79386930c5e189c34885810b3a34645f38a9d04361a9411885cf046a3c5c59293ef04f91a9677982a31d45143e19383190006053c78d85ef083e4f3a193c14f1e2a053c78681970a1e000c01086a52a2a0c9a352cf1b0dee1074a32450f829e3c340cb80031e36534c193c3271de5000e0018409081a1f34a0a43e1843e317a07bc21f2941000e001814f01ee0f84a1c86dd1e850f4e74283d287c3000c1f08f4b2a2a000c74f43e181ee000c01083e0841301cc02b80b10dd21f9c38a821f04110f8631786270ea63e0a1e5c0b10dda1ebc3eb86a90bf503de00180f707960b8c79743cb829e3c549ea807300ae109476c8f7d043e0a1c0cc94b10162507477d40f78006053c010807300ae))))) (q (q (q (ReplayFast.packedGroup 6 0x9243b794b8839f00840328283065a000c72c8287299a397207bc525014a008418c80031cba399c72c80f7080a104c9e740f7843e000c73380770042015c05894b10dd2506c72d40a58042000c03286330c4e0a74196833d29b20bda010c0030dda03dc00180650042029403095150a360e1c0e7807f0006019402b82371f063c547328efb01ba059403a803107b60f64202841b08420f740588f771efa1b9474286a90fee34143c384fd086508de03f806500ae0f2411b8165060600c407d83db07b2101420d842107ba0f4c05880751c5e248c78043d38dca1fdc3c383d7073210c211bc00300ca015c72e8e21286239b406e841701621b9437487f70fce1e1c3b982371ade0d4473183930702123c28f8e6a8793000c032805727be3974a188e6d01ba105c05886e50dd21fdc3f387870ee608dc6b78031025508de0018e6d082e397406e841b084239a473582371d090e1e2118a66814b00840018065014a073ea028068814b008403f800300ca1a9407b80210c66189c3a986f50076000c02b8e6d1cba3964a45841701ba087c73183931d5e1b1c005820a8077000c0328057084655146b780312792398c72e8e651cb2396c01f839301ba087c03686d10fee1c44a64402180420294a8a86c500f601940b280fb27be0f4c01080a52a2a1b1403d806502ca03ec9ef803b000613fca8a8f830b9e529a052c03b0dee4f7c052819b1c81029601d86f700f601940b280fb27be0f4c010816d01ee00ec37b800309fe134411880a506b6104c1e483e0814b530c03d806502ca03ec18193df039e0e1c03b80a4839f38cc0978e068077008401d9515039d134600184ff27be134403d806502ca03ec9de41cf8d8a01ec032816501f64f7c0e744d18a2a394a0a5cf171de6173c793403b804203dc0b6852300750296125821f00ae4f6a01dc6270c5e1674a3980031cda1b147338e590b0200ec5fd831f1a9900ee2c080770006397410f80dd029639ac3548ab88043008453380f7004200ec052807b27be01942e540a58dea000c0328e671cb2147c00194bb1cb6072c03b8e5d01ba01a473586a301490c8e26a84d126d100ee0108a6700420c8c9ef850f01ee0c0c03d806502ca03ec30182a500760f4a287c00300ca147c034430381b6037473d403b86ae103c03b86f500f601940b280fb27be015c05886e70dd21fe43f386bf0e2a0c0c01d83879c5a04bc700403b80f601940b280fb01da015c0e5801500760e1c70343238042000c7338a6701ee000c72e80650a3e000c72c821f0c060a9472d81cb081e01dc14480dd00ae01a4aa6402181ee0194060832327be059407d858301ee033406080650646059401782490a3603ec9ef8003084a01a420f80c70042085c2ba858f0a1d146eab38d5f1de5143e35e8f931dfe3e1478d80752b1d0086060806501ee0c8c0b280fb27be107c1eb802107a50f5e36e8e468043101407b86f500061094034841f0a360334010432380061094034841f0a3610140668e5d1cce39a47328289004103de001806501ee3984a6e807b0da903de07b80650d220c8c3e695150536143c42386c5085201fc1eb947128e91f363e686330c4e1d4c37b47cd8646019428f862701ee18bc2ce816d0646000c032805700d21f3403f83db00620d449e48e631cda39aca458393082e1aa41c1895d0ee61f9c37480b101a6146c9f78dc88f9b189c07b83230c661f343a986270c5e167400180651cd239b472c8e6b0d8a03ac354858100fa0a644ad80ce8f9b03dc001806902da18cc313875301be51cc0018e6d1cb2399c2c0800e8a1f1a4c28746c5800655e2191c0f7000613fc03280cd06461f3403486c52a2a555c46588c71c6d232e06680f72a2a211c9ef80c100ca059407687cd080a232c7ac851b1f1e391c77f848f00ea50ea465c00309fe52e49fb85cf1e65211e00184ff00ca39a47368f59108d1b1600183230f9a033406084ff00ca1b1471b8e6502ca00bc12488c79df6173c7b98f591eed1f3606680c1000613fc032841d1f3e10847348f8502ca173c01782491dfd1b1631380f70c5e167419180cd000601943628f591f2e39a476f8f8f0b024f7c3548e47091e33ea362c00300d203dc0b686330c4e1b143a9d3df05f51b1620280cd0182000c27f8e6d1cb2399c42380772a260f141248e571b920714069940686470c8c36245838b0639020e7c00309fe073c3a985cf07a51d4e729812f1c3d1bde0018e648d7b037c202800f07a70f4c721432381ee0c8c292c0651d21148e9ef94ce8a2b173c717448d81624ee4372432381be101405d80cd000613fc02b867d1ac239b414b85252a2a50c472d88470b9a171c21080691cd602c435486e50dd21bac3fb87e70faa1e1c3b987550f5a08dc19185130a2a0c04291848d09124da2292c0031cda0a5c1cc80df080a13fc31786270b3a39642c086bd108e1084735852517e51af600180572a260f1472b8dc904361af2292c0031cda39642c086270c5e167414b80df0852101402b8069084e39ac354895d01621b9437487f70fce1e1c3b985248d8b000c06086c4839f073c71746f185263b0a07bc0f700061bb6a6e8e6100f6019436ac16501f604bc706450f80f64fec0b2802301f6143c06740f7853e53b428d80f70c05146e06d80df1d1903de001842500d2108c20280c101ee) (ReplayFast.packedGroup 6 0x361a1f0c0031b010f6e0018d7c87af000c6bc43d3800636ea1e4c5e90d410f162a48362869b1cfc1a2c7db0e550ad614480e106620ad2192c6b706224d7a191c5ed07f507f628585092aa9059633884cc82c30d3434c834481170d6c010829d067a53fc196403b850e035c9f0824f2a1100860018d9f000636ac04583232a2a1a3c349834b00424f7c0018d971b02361c19888490006364c6cb8d590d2619f4348944901f635e413e93c9049e2bd457881a515f62b742e485d1007636da045c08b015502c613f80e7058d022e191829b2a2a00840018dab1b26022c6df816101d60b1c209828f00064f7c6c080591b0e064403b8165016204b406a8d7d289235e20b0c0032a2a364c2e78413051e4f7c6c080591b0e064403b829b1b5e029405886e70ff21c843bf816502c2092c11e801303920f3c6c583e52a0e35e20b2c6eb0faa1d5437387f90d7e0a3c00193df1b0201646c3819100ee01ec19783250d5236dc0d2816529c6369c07680fb1b160d5c6be81c9008e0052045c0031b0e064403b829b2a2a018403d94ed011607f42ba8607042e032c017816486b7000c6cd43238a460082181c1ef26c903de02c805b1c59008601080ac81170a6c2c785fe8043000c6cf868f0d26022c1a580212a2a03dc78b8e8b1dfa0cc418140f78042022c3478693069603da11bc1d103fd055605b80bb0a3d03dea8a80031b2e08dc6f78154811702ac19380f70042000c6df80032a2a022a07bc0f700420a6c57741fd8006364c0528daf1b4e36ec147840700ba0d5c1cb946881ef000c6cf832703fa0084a8a94ed0006364c18280f6860301f49b34021815a0084055414b854a181a045cf631b250086193814b0c66189cab6868f0d2600841a5808b06463b1c73d835b1e4e3c7c02d83008297052c193c0031b550c0e1828bb282971a3c34980210696022c37a819700e6052c11d832306060c9c73a8e990a3e016cab4807d019a10741228e8d049609940728e7104324f6a193c6f506620c9c777862f0c4e1674a1f432781c20cc40cb8073064e104c28f805b00fa033420e824504960994a2193dd04323aca193c331032e01cc28f805b00fa03347cf8245049609949ec82191d810c8e347869300420d2c04580031b7e361c28c8db706621aa461343039daa01f4349869128160912180c6f5032e01cc26c86a9184e07040de8513016253bc3d6414b8d1e1a4c010834b0116052c0aac0031b7e364c6c385cf060a2ec20a5c6f502963b1c779951706b63c9c46b8be902aa1fe438994ad1e29022e010808b00fa0a94122824903a6092c10486f5032e01cc11d80031b1e361ca4c94a500b60cc49ee423b8006365a045d5630116107c28f823a85771bac058423b8d1e1a4c010834b046f000c6c98d971b0e146418282ba8117000c6c98305011603da0fec0030d2636fc28c8db71b0e38e46c983c5030a378c6bc40f78d1e14f400185191b6e36bc6c3852917c5008605586270c660bec01080cb2a3e06a407b4021804202b60018d8280430084055c0031b3d0086010807d053209240129513078a091412580ab00e6065ca399461000636ac05680f7039f03ac20e80ce81ef189c317859d0006363c6df8da70a3214346db40ab8006360c0018d9f00e602aca76802100fa0a64122824b078a544c11894611d72000c6d580ad8006363c6d78d8b1af20a4c02183e501b202a6a3b8088804318bc3138021015602a40cb8f4d1da23bdc0fe85cf0b3a3d2c193858102a22fe2055c0ab1cc2523403440aba91a38a2010c6330c4e008417d403b8d4e0c0419140218146008401d80a9aaee37da01dc0030c5e189c6c78d9f1b5636fc18285cf0b3a1c2c6d34021a9da00ec0548e691caa038c010951e8153547ca7680a30076109401080a9015a02ac74980e31ca102b67c280e31d1502ae182868f0a7a136479140a99ea2038c74140a58006361c0718dae8147000c6c94065819e00a4095403b80760a3c1468ed080771bc477b4021a8c21094202943101621ba437587e70faa1c543aa8021007602ec14f82c680770cbca3080652aca00ec72c4065a8c23b4401dc29f039637ec10740218dce1fe43808ef71dfa396c78084d909a5000e00194390041000e03280a900fe000c0b2803107b6108407b4003815201fc052803b014602ac010800300ca396472e80ad1cb60a8c1968249065e00cc11d83da815b02940018e5d1cb2087c0548e65007602b405180ab004213fc02b862f0c4e073c7a1859d2916297c51e9459281a1b1c9f783991cd1073e01082ab2af502a60108065015201ec0b2802f289e02a49ef8021039e3d0c01d800309fe52ac2e78b26839f019404580f7a7be00ec07b8133033a3a4a07bce2503263932054c0a50076028c05580210006019402b8e591cba087c054807d27c60a8c124824b065a0714a1040a9843e000c733803b00421b1472d82ab01521c6430185ff0f5e107c2ba87771cd25004732403b8a4a03dc0108237039e00ea11bc02100ca036c06f8dcd060500ee29280f7014a008400180570c5e189c72c8e651cba087c143803b1e86167420b858111e62164a5840f78a4a008407b81cf85c6000c72f40f7804218cc31380f7039e4f7c18194f1067a0bda0e7c0db0006395207bc02100ca18cc31380f705060cb40e7807b27be059417b802f067a)) (q (ReplayFast.packedGroup 6 0x6126e4c019005607e26dfc5890c7536ee42c827e9b6f09f405f80b3058d36ce00c802b03fd36be51f85d49b3f1c246cf43ff889a0ffa6d5c2cd27451b3636684708e5b1cb44074da7817e02cc1624add95ba1a926d1cbc308dd367e3fa86649b371b241c042a18542076410b4d978536363a0f0c7450611077e0ef81e10c75364e03a828529bd363e0e882169b172f6418a809a9b0f02dc2254d8381ae03847d94d8181ba037c92e4d7d809a039c130809c9af3068c0ae47df8caa1ab2183c685060e1f7a1bfc0f3032a0164a8c946f287619e4a54837f041d202640487e89aeb4d8c3324d738a8615926b8d4e109bd35b626c83cc9ad7014408e48d78b9e0f3a004c4130b9e0a4406c83e5010e1b6c38f8711079e0f44004801311ae05441204d698dee1aea6b3c75d0669358e2a68d618cbe18ea6afc5710bd217ac05042c981ce0272161c2c901720b0a6aed3970ebd356604b81889a3b2e9452a85af1731346618c834898bf15042b04c2788a612642384c0f8a0619cc2968c098dee2042600c6b50d41199e3278666823f03ec0ae411b823e006c08d4bfd960211ea5fcc4250c092fce39087ce97cf0b6430b856497b303a404e4bc38dda1aea5dcc5011763139c2964bad8bba24fa593c7910f7a157c30a846e89cb142c2724b2586360c32533c64f14cd2c0631a856a95f71d249cb94d495e31274578847095eb1ec429544e18a021382578c6ed15df1fcc9d04ae580e601dc49184550f4a2b763c984709573193c9d043c98c920f22551c11708fd2a762a585490069248e274892294cf125c9d04a5f822605d252dc49d127528fe37486a6947b1a3430493a0938353d4331495d859a0c3a4a0c1d3048524fe03b8075126d24eea7a93a0926f150c2eb492388aa138a479c05b0eee519c9f6946f0016082a46bc07708261c52465c01b03f11a8e2c386e70d45231e02881fe8ecb523c3b846f38706053c036412780b2123c3b286f3024d216632481fe909300fc06e822b075601b2423c41f0c01202e2f68400900f02ec05c8602900b0a74162480381b201141f6808890030b143ffc0cd08911ff607582c48ff300f403647f7883a14723f7c075051e4ffa3f3d3f104151f9639687a509b91f8e22a84dc8fc303ac16347dd80be069c06747db8e9e1f6601781188faf0d0435047d589ce1a923e8c29f05891f361a983808f97069c3ce47c9859a0c223e0c3ed010d1efe33885c284eb09d413986a0867f0cfc17f47b7867e1a823dac2ab0c091ebe01281f88403075410047ad80da4fc40d6427b86a60e0a13bc27b0d3e09da3c3c2ab065910be3c3842e8f5300bc100479f8bd24e4c2b547318d761bdc295404381ae010c12987308f3b03e409542f987161332178c2f10c5a0be23cbd46307051cc60388730807701c401d40a980e202a21aec05b06b91dfe33f94868efb0354a3d400f881e003a363c05d0d8d1dce27d89228edf0a24aa8476d80ee3d723b4c05d29591d9620894568ec719fc9aa475980a24e1a3aacc09181d1d4e3428a3e8a33000c28c474f80a207e23a1c67f279901b602b806c8bb31a042ec45d78d02175a2eac6810ba9174e34085d289cb1a0c27244e18d06138226ec68309b9158e32085628acb19042b2408980e2022211ec0750479055e039815682b701cc0ad438580ba0e121c1c05d070502160388084879f01dc1e7438180ba0e021c4c05d071105660398158841f016c107420b80b6082a106c05b0419049e02c8126879b01dc1e643d180ee0f42043c071010d0b6632282d885af191416b42db8c8a0b6a239c64308e511de321847688eb190c23a44718c8611c216ac64505a9090603a82408ccb18fc33246ab8cfe1aaa184c6850611138e34184e289bf1a0c26f430f8d0a0c3a186c68506190c2e342830a8cd318fc334446f8c8611ba356c67f0d591ac633f86b0847f01d411f45678c82159a2afc6410abd158632085608e5b1fbc3f0472b8fde1f22393c7ef0f391bee3f786fa8e431fbc3df46af8ffe1aba38cc7ff0e4d00563f380148e2b1fdca4446778fee19da388c7f70ef91c363b287628e171d943a747098eca1d0a383c7650e591c063b287088dff1d9437f46f78f6e1ed237ac7b70f511bc63db879e8ddb1edc3cb46eb8f6e1c1a374c7db0fa11b9e3ed87ca8dcb1f6c3e0467b901619ea36ec7590fb11b563ac876c8d8b1ebc3eb46c18faa1eb235fc7d50e1919e63fc86788d7b1fe43b4468d900e1a3235dc8050d191abe3fe868c8d4f200c34646a590021a3230dc7e50c351a8e3f1861a8cf71f7430d40158d82005233cc6bf002919de35d8014835b016c0d646758c8a5312339c67f0d5d187e32d93c68ba301f49c845cb8c8e19ea2e4c64726f5028603c80a0813b01e404e456d8c9215b21eac07f07a90f6603f83d8842f018410b424980fa0922121c07d0485091603e8244848f01f412345838c8e19ca04dc0790135026603c8098813f01e404f412b80be04aa2b5c6490ad515ce32485728adf19242b745718c9215c2240c64b090111f6325847c88ff192c23f45258c8e19d2291c6470cf1146e323867682bf01ec0af415d80f605720b1c07b02c5145603e861e80d3065c034450f800636fa286c0031b6d14260018db289ff000c6d744d58006369a269c0031b4513460018d8e8867000c6c544078006) (q (ReplayFast.packedGroup 6 0x3d2e1c992f69e6705fc04c4f1f9e3e47740b790da9e3f05c40b490d0904b3c7c1d283af104a0e2c1e084cd26453cbe09992249e53017c8bf812f22793c9e32786aa9e3f0f0478f84b7896e12844964f1f904a213c8464ee38bda025c2014825872a0e341cc838b104a4202754c06100be3a2e315863905f539ae39d82d49c3f07bc33a48ff9c3e19a2473c16b1f9123064608fb302de3ffa460c17102d23ec2437c1f10bca159a427c38b104b13341e0c8c107822094427867110de031405a8061116e4a6c42e82c71d1522de1cc838d20d1224e78f906a90df0f044278671104a018402f8023002e23ec08482f1023a0c6426188b711ce3aa444988538e7a5352427c8250782018447f8ee3109e04cc0978f270986239c449885310de0b6c39d875d066e0ab41158e6a9e4f0f044608429077a131a791c7910f623bbe277852c8de7004c00286f2909f3b8c47f80c3104a0f04063805f109e14748c2484f80c2017c01180171d5204e4261811d2256446c111884e9dc723fc41280b507820314030805f0046005c7718ffb1fce3f8c75484c3023a213c7e38221043a20b47f48fe5058209aca8381889dc7030c0638ee30a3a4082771c8ff104a02d41e080c500c2008c00b8ea9025a130c08e8fdf1f9e213c11082c71fa123fe06188c1018e1474777486f83ca07bc0f588ff1d2221ba714c5e51c5123f647e8399074a456a47ecfd7071a3f5247dc05f1dc520960118017104a04741e08f170ce2031c061851d00be3b7c839482580be0f0478b867100c20bc49fc83190d6a125c4608647018e030c261851d1e4623f447c8893120a191432b867310221bdc9e1882506261a842ed88fb09ce1dfa791d305073241ca78fc399074a4bca78bc65d05fa38f2777ceef267a0ec48474eef87320e5c851494383fe23b62f586a087834ec41e04857822211da1e0cf1711da215c460842910ba250c1e08ea91dde48ea4a1c0b5018a005c0128f070436087c4a181ff0b763aa416392109e2f215c777909c91db215c46093b11e2e407c4a381c111d93c5e02f83991e1b47244a5c1332465227e229846e90af21749d888c10852005c0128921113e0f044a585bb03fe3c3442b489f913e129444c494b88520f042dd894a9e1b07bc05a80c5058e017c786902b026e462a786c05f043e3f9477990329dff086410d90609deb381c16a42b7aabe0ada460ceef1181250e02f9191206a04cc8fc4857802e00940ff8f071dea3bfc2528857113e07bc4a14f0780c2017c82391a102664812782c06100be3c147f3813d22353c16030813702623f3a77ac06100be3bd277fc017004a07fc030805f10aa226449281ef1deb409c09b918892433bd449084b911f13bd625284a911f923064608ef500be473c4938ef71df304cc91d4ef59182249c77a8ef89df718d423d4ef99dee017c09f91849deb3bd417e8927090e4cd44608ef710ba018495880c5043e1f849724ef780be42747fc8487211d3bd64608eef26264c1402f91b51de7121c4934eef818e030c28e4eeba0e204d47f548c1818e030c28e88c09dc73b7c7718fd300be3b9e0968fea9dc7017c8098edf9dbe04cc09c911e9dbf44e476cc12f22f13b467fa812d1fb13a160118017023923067688e850ce2230474190989183018402f88c11db2468a742ced11d093b6e099921e918304cc4609241246a0e7c4294ed580be3fe476a90209db3017c8ea91cb073e088c4294ed5825a3f72427c8570382213a768c0c3018e1474261805f0046005c7688ff9230a04e408e91289da3030c063851d09863b4406180c70a3a008c00b9021025a04747ee4ed18046005c0978133023a450a761cec325724ac42bb92ba9d873b0c99e8579267d3b0e2bd858126993b06301859a9d731c344094eb3843241926acc3151ab13ac639d82d69d5323f40e088e69d4704cc09c91249d3f15ec7e74e9d818a02d416348c180c2481c8108223248121ee0f581ef10f52226460811111113a666e694d49d27087c10d92549d2317ac2b94e8d8a8e1662745d06b1d13087c9694e85a61e3a0e06380b508993a060888c269b771a746dd46c78d8e082a73bc353071e0e0273ac295041539c623d811c815f0e0c057820a9cd7485410f920882b713640ad4e6986c218ea107c28d041d047e0bc811e8dbb1b742fc496592ca0612731c0fb2791225637487a6905b225440d811110592256087810d1129019602f80649caf178c72b47758d6e1dd25f3c65d0b7e160a3cac4c308f515961b6879508e6185430c85651c0e0b5a3cac7950f321b943848be69cc3185c16c4e5f8a86157a306c60d0c1e375a72bc36b0b5a157a72ac6970695394e7a18e51855617fa726c64f0cc538b62a38e2c9c970c542f6809704f9075e32281d69c8f40f4721d29907264a6a720c65b1c7b1ad429247e78fce01b271cc79b092538de27b810f1bbd38b62db856a9c5307b42b34d699ad214b2712c43d0a7d3886376846e84b30ab412c4e1f8fd61ceca6a4e1785ae385638487f52741384e03c807d04fa09dc2f58db29c2312fc23d4e0d8ac2381e372873e9c070c4c6e54e01a72e19d26fdd13302d642b20ebc1d70ce937de3f5873b0ce937be2a185609bd30f1c26e4de7895e378e22a84709bbf114c24f84709bbb13c43524dd788e2374616b8dcd8e121e626e5c07900f6) (ReplayFast.packedGroup 6 0x1604302907684e720940b28485096e0e2c0628055004a249413984d520fa3f5c42a90911ea63ef402283f30d3e3cbc7a68f891f2640cc0b3905f0486086401d905087e741f47a98fbd008a035426a819309f6243c29a83f30d41243e7de907d0a7a422c34b83ed0806243a7a9c67109aa13ec7998e870a7a1a5c7a68f669d0f14d474386a090ab13541c583a3211614d442a8fbd1d0e1a84799cf2f1e6521561d1908b0a6a13540c9838b01aa01141f988550d410fce06380c5016a0154012844907ba17b41f9824321124144208828d0152093c162905e84e712140b284b704e642b44274e87818e02d41fc84489d0b017c7f7838d1fe93a0e27d80c70186017c013802307c235bc9e4848f0a322472492c023002e192c08e8d7a90e71a5c7a9853c909f0e2c02f83e11afe3fbc1c683911fea3fec29a8671109d09ce02f887304e63f1c7fd8f890ce23d5a439c3911faa21567c48f7d1d0909ce24780c5004a215413988731fbe3f1482b8f2f20ca090c7da48738d3a1a4c34f8017004a19c40fc877505fd09ce00b802504e607e242ac48f0d3e0e2c7bb869f1fbe40e42b98f2f10e622640f8892486ff030c0118873062a3e240ae8fcd1f5a3f240e3804b00e20dfa412c165090a12dc1c5806100be13446c69043207a3f9c7e79041091e0e341c89045209614d433888250d3e3cbc7a68f331f2621cc47e903a904b01846c684d1109d0596030805f02ca20948cf81332405213e7a986a0904b215401f83ab02ca12141c58e83104a3dec29a8e87109e017c09991ae909f14d40018023002e213c7bf91690d423a1408c8f7d89823d5a427c535109e017c0999122909f19c40018023002e3e3c4274e878006031402a8023002e009489e9219246e3a1c7a686a123ea3cbc10d81191e663e4c0b390db241e090c01d920a9ef73dcc412ce8310aa0eac1d28165000612141c5930122c6209499b8f4d1eef19c47b34f4d8ce2009417f874f0eea1332741ce8310aa00fc1d28165096e0e2c06380c5016a017c02a80251e9a46bc7be819d08924bfc90c83dd0bda0fe420880db04864414960828d0152093c16292d29d0721541d5816500be3a0c8e68133246d3a0e24284b7071619c47418f53818e02d47bd4e838d2e13ec29e84cc90ab05947ee477d8ce20be20bdc5470ad5059602f83931ea201ac1cc8393096e017c0b28855237905961c9805f02ca4484099913a82cb12140b2853522ba018c1cf8393000612dc85683dd082a0e2c02f91c322fa19c47bb805f00c246747c780550046005c3508f2f02323ccc7c9817b219646a48b88071050e1df20b2c39f07320e4c242838b00be3d4c741813302ca470a741ce83244d3d4e1c58f52a2bb0e2c1c98399018e02d402f915d089246f28aec06b10aa12da8adc05f032606747f147d786861f5a895c0c300464f22892c70905b5252e32993a0890b017c242894b07260e748df84b7215a252e242805f129647241d491ba9297252c242511f8cca4eec16b4485896e017c242908d215a3fda242c485096d446e1cd83a720f94346361823a890b017c8688ff1090a249a868c483124d21562478854a15b123c49343b3a15a4c8c1d99324a15b0ea41d5933a9e1b0e4c1cf839d265920967ba83a51eb512de25b88251e1a0e741c9805f245204cc8df509983960d72841c13323a141fe1cc9326a0c70a34a3e505784d61d3a786c825096e017c786882507523f76912805f026646ea4a5c13712953f661ca838f20fd3f0e4048df29f6b415c12788729f0b42441c79084904b12dc7c288249e6702d400b8f329f4b36941c78da09f3f0d043f04f898046005c08c48fd818a0094125824311fa3ed41268fb69e5f008c00b8315023123f612782532051209677b8926896f12dc47e838b1e5e3e24299853520e6423c810882521460e4484148258a1a36d40628671104a418c3f08f630fad209602f8ff9031e14346da80c7016a008c00b80e12a1e1124841882507ba01848248287211e031402a80251efa17b41fc909504863f0c2079055008a093c0544f899e5e3e247c29099071a420a7cbd4fb01453e3e01180171f1d3e4e06280b505893e3e325811c9f1b031c0138d6f01153d661cb8f589f133cbc7c2908e9f0f13a46f14f85818e030c28f4f2f896e017c79783a507263e148e3813324613e1602f853323963e0e09992349efb031c05a83f308913cbe79784b69c2b3854a6a4f7b88923dde2f485c29e5f017c7bb83991e5e46ea7bbcf77237a04cc9134f778a664704099922a896f12dc4a349218c1e0b5a47ec9211eee23f48b14f7792423f5c8b38f730a6645941d4915a9ee70e2c741492192420e2c7b98e8307260e648ae4f7392420e4c1ce839900be45847b98ea3227d3dce299915e92433f741c58f73078224842668fda9ee7017c7e38fcb026a3f6c29988fd1fb112de29084b6904b1a841898118896f0f0425b88249eb30e4483f484f9eb21a82412c3c1104a213c1c580c7016a113426690969ee3150c2ee85609ed7151c2b64eb39d66412a7b3c5c30b82151c2b84f63818a02d42e185eb05893d76039877c9eb304647abc31305fd213e4278f57073a0e4c412838b018e02d422693269eaf0f0425b88250716031c05a844d2665166e39d82da8b2f166c31485969ea73a0c7a64f51a35a04cc90b4f4da602)))) (q (q (ReplayFast.packedGroup 6 0x459e0db89c8a2cb140c66d5163862230028b0c63f0c822e6a8afc96d22bb251c2818926a2b73d9c2b94e5b8ca6396a895c02f006209240668d6e9eaf03240658f56a2470a8c890c1a306592bd63d18af4a20b0424a6a50db828e2572865c031003e0472856c10905ad422621f80cea0af191c35986a0926f177449b504b8212051c0c3504586c235ba0eec1dd0f9136ae34286451b55410e18d8df3273a1f22820c6ed0f85406ea6a93bb1be53d5e12480331add203e7ab880ea00f4e9c3564fff893a2dfa7fdc1e50ae13fd69d087eb1fbb1cec3c88e809fab18642384f4d8cfe3d32490c6af0d4a1fac9cb89210cc905ee2da817a97872f0c23a4fcf8ce2404a7e4d39705b53f162f88d309f6f17c46674fb58be22e7a7d9c59b0fd51e3e22a89230f1e11ba3a1c5f10e851236072848c860716bc1814f6388a63d8a7d8c01f03fd3e4e30e86a095e3114c5784f8d804a03141244c018c8e3002227c44f0cd13e264ae81dd0ce93df640493a09ef70df42c245d98a8a17c42ec4f7786362f727b9c65317053d8e0898af18ca62bc27acc1f70ae13d5e3f68df29ea74e5c16b4f4d8d5e1fac6f942f98af60be23a9c31b0ea53cce33f86af0fd63932797c7eb0cc53ca623b8f0d9b9a0b6a779c3b70b2d3b662ce85bc9d0b06ec6204e83973e17c45d34e8188e239d630c82d69cdb1fb43824e678cfe193c49d4e65a9ea19a25d1c67f0d022e8a72dc4a3127539665cc85dd17411fbe0cb87ee8077016c01d4dbb8d3636ea093c19d024d371e1478dc6801f037c00745fd885217f26f3c4ef1d01364e09c8ed8890b016c2424d8b873e3d621d9cf0d076506662748de682b706640ad47c181b21f02272c45909c9138627384e08edf03843b7476d881e1db23b4c2910ed11d8e31f87629b07139c9bc4d738bba35ca613c4ef184d2b962748ae49a9f000c9bf498780e601dc7338e6500ea396ca8a8e592a8a39b43178627130d331e0b1803127f6032c6b781a3004128fe06184d5018e3a0c28f850c8abf06942af41658b1605920afc1a502bd242627384f112111b1e2c086c6932b01cc03a895c927f258449f88a6930f16042ce8954927f191449f86810bb62204353807100ea0d1412d81eb10bd24fe34085db0bd6253451f893e92ef07c412d490182120b6a47bc4c5098224041b788f692eb04446ef491d8982146a487c5a503da179462f48fb805e006c0ff48738c6e166242ac0dd0d8d213e31c82f6870b0d4c1c2409f81d2027a412c24d05691bce211814a8d8f1bcc363420f8396083a3d7c7af1a82178c65347af8bbe177464f45ff8cb2194c32b8d4e8bfb0e643be45d18cbe151c2c9455f820e4f221f9c4ed277d0e262a7803485f3193c9e586aa83b307642e8417d82fa0be44c681ef13290be60f581ed134d05f64ba898703e225da0b8c5fd019a17fa0b2c6290c4218bc31a81db0536085a078c49f094a12ac66340ef86a610241f68045100602a436f812528ce0e0202ac5e30abd01062c08e74804f017c0208027071201541ce8393237d015602f8ff7071e3fba020c041004e0e247b980ee8083009c1c4816500820e4c02f813922f9010617c853300be009c1f08825071205946bf8fe31ff2456c1f9853500aa243c0208fae80ab105402f80b5002e362c0be8fef07ba0fd47f083531fe603c40b484d9079a4ff40ab404180be009c17c8389104a14cc7fc915b082a3f8c0b2838b008203540b880551ff612de1c88fee80ab017c0308fe700aa23ec7f482872a32523c3d780851fca092c25b43f38d3e213a17cc389004e03be02f8e8507260e648de402782ca04bc42a816501de20941c48109025a0be41f980c7004e14cc8108873091e404448e912b1ffe136480d83d507ea3ecc6c18d9285f30be433890230722405a743c4e908aa11ba6c9c061201e0a1c03885331daa067420a94e89af31aac9a993a08faf1f5c17f4aefa7da082a492c1f90ae114d629a86a0921f01cc0388075018a030c0118025121e3ec47db8243062a0572487c07300ee02d400b817d1b160fd480348fda84a1c946c948fb9f1a031c06280b50ce21f847b1844d0b860b14324877490e73e341c580c51b0a405c1c890230ce21f847b187d690ab05940978854841b1b44a08820c90ab2154779838890ab0594096901e904b059408488fa8f5f094c042477d8efa0e941d593368efb4c841d893248c0b0eac7ad438982ca0e2430281091e511bc632984910de22bba0bec0c3004605f40ae4605871204e40b244b7802e1eba242c075039619e21c4c05f1fe20594096901886ff15ac139c63508fd05961c580c7016a09cc226816506fe41ac834838d20dd0dfe0b2837f07110fce80b901d071a40621c4c38920fa422c1d1909087133d64842838d21350dfe242877d04e7059424284b7104a09cc1c49019202e3a0c49284fb07160e44811867106fe404474e88730fad0dfe02f83f31fc6123c7e58391204619c429a8e83082a24941c582870c0a1a847a68f3311fa360c1bf460589f621ca1f9c38d20390e261398165202509ce4128165090a12dc1c5819304e60d6c6cc8fd320d641a420a838d06a641bc1c483f31f723ccc74343f38dc6031c05a8055004601c406a80450dde0a4c224906707ba021c0b3816b1af240121c4d06b00be3fac2478415018e0314a9283890aea) (q (ReplayFast.packedGroup 6 0x10ac5ad480f901e3c9aa50d4a7294152ae0f88e0ca94f127466f54a1895632ca62acc550966127c62d549f99aa127c6814afd895612f457e549b896a12ac65d4c55997a12a462a4e578a86395aa49c64f0ca634129bec50b26d914e621e847b08c214fc34b83fb26fa14e29dfc1f1277d5246118949099f3195467c54918786175a2e9c5430ba5135e21184d68b5b16b42d78a7499a719fc3408cd2a91b32fc2758c74a917195c24986aaa9133ae435654598cb61acc262933d8b72160a646c6b3098a389263bcc8d09d213ac63b4c8d998213d4646444188aa4cf221cc4410872033a8fad459269d396e31f8e5a9ae707c48fa8d72a90f13ac64a53bda77a15821c4c54d0711124ea6b8492a8b31fac3f487f30f221e6c37b94589efb193c7be4e399c721fa277acef51ae552160728430a8fb1c4436d547b839623f614288fca89f513c39c4d718cae11642858d71275151ce3c88ddea8e3343c2748cc4a8db29f42758a9a89af01fc26b4fc59f8a34e2918c1f1246151ae27e8d04a72b4e5416247a980a21ea2918d23115b53f5625781110d4a4e8c3c98fd4a78f13bc08891249f934f1c2f085dd1669096e0f88fc904b54c963409324a87f13bca1f546583e237be77a8dee8f731bfc3dc54639aba0b5aa2fc73b0df145fe273917ea113108c7348d6ea08310dc8444895912a174a585c4752082397a2d1c5a318bd2c265848b0aa37b19048de4dd182223742a2ec183030a516e026811c98af12cc24f8c56a6a74e849a986ac888f032c22354599bbe124ca2bc12d0a59399e31f8e66a8ab13241df4af589ce2bd426e52098382482434654538842136aa28c41b09b5513e3d084dea8530074a144c898d061a04644544d99761284629544b8856314aa22c547288717a42b5543f89ce32fa902c111240950f605d851ca86b1abc40686aaa84b19fc3408d54a7b310841ea449b86d2126a6b0c4f5192d1c8e2788c74833304440cc40158392005439194249a431a5c2b94c9d896a4ae258ac5470add296e3298a5a8f671ecc9d04b039606179c2ef8b14960731cc2f08b0296cb051c9ec4ad5993a2d9456a4c478c92151c6b04a3d988e13c4628493b8d023482307ca3d0e120b54309860f12754fee9fd86aea86733442f08b16a86317a400f8093280950b6158833287ff01e403f80b301820ffaa14c02f0239509e281850119bd2496019801f0a922492a10c4cd08f52c0623d869716012e36a108b8d09fa2e0aa10c5030a022de2a0fc4bb1721507652a85b316b5506e31f8e6496cb179c5b2541989e2139c5b05415894a2c82a09c4a519c1502e25584bd18ad501e0138902a74719149d14a3d8fea28f2a02d169080150061b18034a7ff4ffc2ef85e116214ffe5a085e719554ff66a985e116894f369e685df0bc22c329fdcd1f0bc22ca2654cd510bc22d0a59fcb3f0bbe17845874b3f967e179c65453f9892e1202856c4510c3242b29fbc1eb05a94fc6228847aa7d7142c79353e58bd238b2856d0ad08fd4f86735880c89c7051c271435f86be11fa7e4cfc90e51348633f86831a414f6608481829e47126479153d78a8e167c2b753d38bd215c29e7c50327854f3665385e716794f2e27984f113c14f1e6a085e516793d4e7a986090c26385a9dfcdf326cb4d943f586171cd54ef63078ef4a777013404c4fb39f6619a29dcc4f109ce32220b9c1b702e545962809164a74f07c40f78a38a727197c2a7863aa72307c40f78a42a70f142c2808cec942f4e1c68884ed142d4e1e27384f314152d8e5b184eb17094e0e0358144875b18d431583aca6ff4dfc4d284ed17094dfe27384f313453d4e31f8f529937326c27384f1191d470631f893a9937326c2758d1299c7193c3298ce29307139c4c149c18ca2194c67d43ad842616721d3c63f13810e6e1d683a707364c8216cd37905b13d4e8e086a50c1e3d4a9bdc1eb15494de6084847e9c1b383416d536789f226129b1d363193613e450c536389e213cc4f2535fa6be2d8c27c89a4a6bf13c4279899ca6ab014423f533f8c8a1aba91ac1f124691b2e36586649aeb17746ba8e5ea67b116465e5203a4064fac97b533b8bca1aba3c7c4e90f1d388672f8e210f854cd62298ce0945f07c40f78a2e8f1f0dbc3c75325a702397a987c11108e14aee088919e8ebf1c2495d47218e421d7a97bc5f10caa1aaa972c36f164d4b062858ce4a577183c16a52b982223fd292ec61d0c42164a91ac1eb151548c60f78a44a453140c3554f7b8a8a17c47bd52279c0e0b6a90ac67f0c9e4702907c65f05ed482638687568df71d7c37d81449b47190c6d146bb8c86482435d520b9faa0b62904c6ed12e948166e889749cd30d7c7345125a24a1a32584c5dd1611480e2a285f10ba532762f085df15952cce38482d896172ccc2f285e316152cce59985e719392c262f085df16113046027809a938b304427c89c4a3eb381c16c4ff58c1a3fd28eec64f0ca6280a611c653184547469dd8662a39b07bc62f51c788360f528e1c7410e121bb4346861108e939d673a8474a383191449d4f238a063c8c61351bf8a0635a28dec6810a8617748ddd3810ac1041e1af8107270635ba8d4c41b08f611846b751a1883611328cfcfb32741467660e847aa3134eec334517f89fa35a28b8c6570a161dfa604cc090a5545a66b7841b0805) (ReplayFast.packedGroup 6 0x46aa732ce771fd12216732813f110939de09a90609ccb40d409a8fe485d3085c17481da9b9b03f408c4c3383aa231a5d8c0f302ad2846189818492cf259c804813322e5272e20d8448938f331c056496d86ae103c1c14967827e04d47f0495b816e032c224495189824ec24a3cad729aa2baa371c8af2a0e3f4236ac6d50dc523ce2f5856a8adb28440e089ca86bb1acc29f40138a8e16d42b6400d91e60e0c006801306b924b60e081b7138d249e4938c33036e2742493c1c1036a286247cc29f2b264dd20b2c1651b2e15c242ac419081a14aa3c2c1111d61182e3c2860b27791e169b286648e5b044c27b8ff48e4b13f45d8471f8e5a4ea2388d1a504a2433a36dc51105750f9627686ae87a318fc27c8f4c879f18fc27c8e64847f1acc262858281130a1c42a40099576001e2ef8a82800b173c145841307ca00241278007000a0f3c11e87250f0900261f2824f0b9e0a2c07284130012022436d871f0e2208fc0a683d08293015c0a448e380fa01e413b884a91a7105473b48af827204cc88e488582664642432d4d50917373461343c181ba01b217cc8a509160be44b683c1124e125c4a3894b0fd24d443f5873b0ca61984030805f0992133443285030ce635e418c85ef05f63aa431b859d11f2234a432c86511c6256c33a94d303de22144a8857d8bd638b2245c2f912da0f044938497128e252c3f5873b0ca6198406380c30a3a1324245886511c6385433a94d3021207940f788852a862542245c49712961fa49a887eb0e76194c31f806100be19fc28186731af20c642f782fb0596122c2c088af239604bc16b448b80c2017c95891a30afa122c33d48f9a6f238521e0c8f9018e030c28e8947078224b402f8ed512ce450c099912892cf04bc09c91848783457c1e048f992da251c0118017023a259c49684c311f1259e1e0896692db25b406380c30a3a45744938ef700be3b6c77c91ce9f073ae4a6c4edb894a251a482c4f10d5d236e8da8edb20e50be64a3890509763e0c482864d27421fac39d88db05f218ac9bc94d49f07031c061851d22be2414330805f0046005c08e84c9239e4274097916a9c2f13bc8fa48afa11e1604852430b859a0c2a44cc4bb1c2d0be64a38899018e030c02f851d115e140c17c88a3a3963e0c84742f9928e22644578503120a128c17c8947113222bc281806100be031c061851d23464124099920685f30be432f88a285f3160417c497387264ca247cc02711f1241632e896691f323e42818904925b25cc281892caa9f28fc06180230d420c4c0ae5381a7020152aa6c06100be18dc31482f6aa971cec34282cd215a19eaaa4d03d0b0241aa366c6cd0cc555163c8889eaa8717acaa0c2730ae154f632f859caa73077c1244dc7832e371aa98c0971015174e2ee85d2aa5f1adc29e55298bda3d6272fc5dd1cbd53d62f594f4a2c319148b040ef80b203ba99dc6412675548e15f82bd019d1a9627586a49ba325d41668dd0aa4312fc29d51c982664722a8fc11329a9126e27a849aaa2f0fcc9ccd39929a9544e1668e17821a385aa31d46329b1542e0dd84f30a5939366a885df195920264048e4caa130a0413f82bd0491506603c807f08014cd61d99081266a427a39ec2cd06361cf25b1d41916c5541e09c812d1fd1540631b862905e933e63278cf8a9ff0c4c0c44c4b83560cb251eca3d09de13d462554fd8cbe166272dc4f11cb553ee23193c8a9eb152c0fa856ca82b06240c280fb1ad5109e28b842699f7032c26d80208bff17fc67d50078a061cc2773c31b200e19d276fc23504ad2cc6a0a8b30949b3b7c8098ee71fa5080e11d820307ad292e16694f4861b08c40a3830c9493293452483691495535e0f594d697df1a0c3428beea4a3118423f4be3a4a22f8c2758bc0a57b179c2f08bc4a4a3139c2788bbea1ff08c43e450f98d320622872d0e5257a43fc128925ea1cb4394126825321f14396872824f24a153d618d830a9f2f08ec0108f97086553c605980bf058153be14c8244861308d41844447816e111a101d3e30406093c05147c1808a1f028c1c6370ad5232e01788ca9e6718fc799512787b215242b84ff79fee45047ed8133224d3fdea758ff70272460aa75c12d025e407aa74c2a304913e5e9f18f96a9c700cc01793c927ea032ca70cd6f0041537623f862b0c72118c60e81d129b754e417b52d78c6a15c2688d38719c2140c688473d8e7a0b5291ed07125ae087c9504cf98bfe33e2841d23d2106427a8ebd243214a04cc8eb54d986360cd2a6bd42d1aba19d299ac39121194bc697893130d524c5a220c441266a3302a5bc65f298e18ea749d4b7205a3a4c923540b8976502aa69c1eb0ce9534617b94cf820a18eaa66c0b9016e0cb2a65c397076241aaa63c2d129954e769ce8668a96f531ca5b54cb85a600d2a64c2a9042d4d4e32793529af3193c6bc4e9786364ea474b830ca98f089410c903ca5b741d496d821f2549531660e8035022a11f2a5ec63905e552ee97892d706624872a5cc31b06115136257944ca96f4a3c7499058a96b06a417854b38cba52ca07ec0fd01fe18ea791c1111e4552ce16982f2a94f529c947822320b152c633a831b03b952be6fb8df295eb140457a54ad89d645c2642c65319092a663298a98938319946f989c099f7194467d54a7844208ac81e4f2796ce))) (q (ReplayFast.packedGroup 6 0x1ee229849d08e1001645480051046209c03c807b0212060440e4827800a209c38487f5157225c2413d4d511bd208e255892a903b04344214781897e12023bec77d121a139c485477d89d613c449846c9897e11f225bc3c70bbe225426e435789d624f2160c5ed26e1049e31686370b2503ce166946280df167c1cf877c800b001405f80b312d6049c079806f058e384a037c861024e02cc05f82c1045208ac02b807f00f201bc00c807d005601ec0fc84b724aa496c8ef925921c2493c10b82e705c6103c1ab839f01a615d48c592570706065414786c881e72184114822b0cba049c05f80b3003201f4015807b0b3e1a6429280f30f020b040fc84b723be493c171830524ad1e0632e859f0d321494115822300f200a400c807b062a04643c0826b1046209c40e81b5226e435c0b791da904f167c2c18229045619d43a086ed104e00640148119036a043489b4823803200a408c807900f62244411810d0e6a44dc17388ae8f0300640148119045201e403d87811122208c0868dfb22591e0600c8029023208a403c807b0f0220740da90d523b205bc89947818b3e160c11486750e821bb43c0882780d6209c11f84c3106e20cc6f388308f0300640148119036a043489940f3845208ac014801901e60c5445a888d023220840da810d226e09ac89940f3845208ac02b80bf016601fc03c806f003201f4015807b058207e425b91df24b24384927925b05ce0b8c207835701a600e48c5925711b20654079886d051e08cc9f944b7817e02cc00c802b058207e406041278b3e3c5a060c223045608a49224005907600ac05f8217109a049c03c8029003201ec2cf896b0cba001411f8eeb023a255c0c08781096d001606080bf0c02001442dc5e92831001601580bf042e0304059844b12ae001442d904c800b01f4433807f1daa01e403d85790aee00148f1486790ce15e42bb928a90cf4b242bd928c90b715ec8494851862a372a3c0c07900f6230474f8780909b02fc059859f058e3c5c4b5483b9076049a425d4f30ce920ee2cf883b003200ac2cf81f9162920ee2a388f2902b239c7e547819e3e3ac225bc815107616ac41343cd8c5a21ca093c127017e02f42cf83cd12b2257c46a8f17065a23ac18d80bf003200ac10b885b03fe40fc10e902e879b049c425859f0af60f342d28863017e02f40158f17065a085c433884d10a240fa1e6c0bf017a00ac4a7895311a23c5c19688e90636085c81f4127a0a20f342ba884b00fe12dc4b18127212a123c495412780f61e042e790a5024e402a3c0c07d00f6415480144b7818202fc30143cda0a20f3445980c1017e167c32f82ef1d810f362ba884b00fe01ec7f08ff91fe6136420a8357119a0f343c09467096e0e0a466c07f1fe601e47d783e91fdd22ce459896a9177030405e851c824f03cc09348b38b3e3c5c00c802b03fe238c459885111a2213444688b50b6207bc45d9459119a07048064851803200ac0ff807d00f60c6c47488911f762142459c019005607fc03e807b12a6239443388b31f7707bc80048e3803200ac0ff807d00f23eec827902f04a2238c81780bf0166089c163905a91c702fc05982c711c54006800830520514156079812720a9212e425896aa0a3030405e851e909701e405f80b3003201f4015859f1e2e07fc819884b1f7b0b1c13b484b80f23ef403e905104a253c4425822720bd09ce13993d2a52b1a042ef84f90d5d4a4634590ef8b5e43ba926d24d09da13a44d9524d936a13dc5e64d13941a13cc68949b789e213e44db4d0da772521c6864f598bd63d6291ac27f01ce026a903c54b03ea4f4a8fac31b291253628e7c4f30d5d46ae32491aa9f230dbc72f4e6b9b723e441cc8f7e8c2f39ac30b8562a39715d42de4b8f81be037478c4ad3a8ea165250ecccd03de2a3a4c5ca1d03de262a528ca51171e07b45694b2da74e4dec59651b5a8462a428d5c26d03f5469630b82d496274694324864b162628ca8d2c6490c9648d2661c6490c8e170a589c1ef16252dc60f68acc951319243258cc3151207bc5b851a3827a04ec6c249cb87ea03a44e551298bca44a2577c777038e0a1c577420b838e0a1c1055191a8061d9a8c2c5dd264945ce0d5853aa2d727cc08889aaa2bf197c17d515d83de52ba8a1c64b26e144f60f68f70a25f042489751358c9644c617982f7034e5344095512fa9aa125c8c4512983e2182a175c63b05d61672050c04d014143be0f7860a9d6743bc7599038a1df43bc10f821b24c143be92682252529001695692b32522001487750cf80ae433a88ec6930d2209e47cb433f8cde0cfa867c05900ba3fc2021c3310512010a847c69f030941260e888c6a013193c2f293be9feb194c27e938c8927114c32b86730a0612642494ac7809e2f62516cae7158e07bc5164de988b237a27f4c42527a93f962f485729eef18aca5e46c7882e1b1a377c19101c61bba77cc2a5049101561b580549def190c27b86ae9dd71acc26085829db7307c7bb8d049dab3b54955857725693b562bd857926613ac675890ba8e6b1cd48574eb1a27a05ac8984735a25e05ac89a45a18b421cd45604a439562295c0f88a429d5307ac0f68b9a8b433aa455785a1156d3aa62d485af1a791cd66a285a51a951afe2d88d448387070c35f87349cef3bac09f813323653996732813f0266) (q (ReplayFast.packedGroup 6 0x1a3437287091439291e2f281f10f7a1cec50ed1a50ac1264632293c6931b37dc55c497189de19147ea4595835a16524b1c4a31295257e18d867292b30edc2224957822e50024a9c133026a3f0230dc5410cb2186a005c413001510462088d6c929f032c6c3493d830a01340c1492b86de2c2a486c56b0a925012485c04d0135239e0f785af1c1923966888d3a864b1874313832491c700cc123478383de1e0c16d48d791ae238c808821b23fd238e1128219201d235e8f7900d043e47b246ac6852381234654e856e919b1ef439d8e610ac12256322937290db151c2db856e90bf0c540c147839c0e158a3b7c031003e04623b6c76d021e04444d4476d93e204345ba47138e2627a40868b6e8e27043c08889a281e303c438984b5097632d20a4c149220243a412690fa8e2f28940868ba48e2703c43898cec8e2b10f4201471381e212bc65e46c19a1e509c69246078c5618e417a46018d6e0c4c1a4458d91660e9484645798bda1122289cfe91e850aee73b8894854b17ac2b8427b81c24f6a120c45306de13d423741db835614720e7c0e9013106e60498400835b18dc31482f282b7046c52640a781c2029a0abc313069505260a492bf04a249820a4c253049e494a005c35511ad0006005800102562392080c449064a1132068c1db042d029e145946e80cf10241c6827a808303ac38a400b80162392014c46308fd003642f8148801742ec0058029218e0aa4857800d054a42c414f90b30af206b2006c00b0052431c15490af00b60404854829f2166254c00680cd00e6233401894a9039e51ba014c0a70e26002c01490b3053642bc02d810121520a6485881cb001a01cc466893d2a3242ec02080671f59029e08090a9001600a4859829d216e0a648588305053642bc0e580cd119a00c4a3f82410b9e06e2014c8e70af224f402d8953001a002c08090a900e62334a6f873727da00a485b876f215500a615190b10396010485d400d820242a40c690aa8017003400590b6801b040485480ed005e029c0148703001a109421180d121850036053800d020242a446a90af020a040c0178dc31b82055c2ba858d217643140ad88d1032e2334018886d039f103c0dccd6f2179056e1118fac82af181c05340d1a17a056c18288d08053029c00681012152065c46a90af00b601cc46682bb1216029c08090a9032e01cc46688d5215e016c00682bb0052008c000840511c6430c38b802f217e073c8598fad043e18042ba906311a1003601180290002034400680cf083e42fa053c1012152065c0768023005200bc00090c7121a034400680cf217e107420d90bb218642f435484d9014e1e0c3b688d0814f003485f841d2186106c85e84d9014e1c0c36081570a2606e4855490da18e24f485d88d5215e160402d8101215201cc466819729be4fb4017820f11a3092485848cd919a0a0c017824921620a3c46848cda15e0a348588283005e0922397c21f07811c5614f949c8af74fb4107400d81c642aa000d0bb001a42fc48690af00b6062c06580c9081224ac85381a7034242dc85490ab052601cc071946f28ce3eb41cc8001218e5564466400180023eb21afc38d0f9900367d68957129e429c85580db034242a403981a9218624348578293001a431402d818b1b863704000835f218e42d485d84150e2a1cbc2bd90b3043e1dba2bdc3b712b6032c05b844d01923e7c3e885ed0a69003600680db215500364ac890d215e088c0c590bb0af60e7c006829312af42dc0d3895692b3256447190c292b306a44abc94f214d254e07090aa921b2354472d0ab121a429a471c41521750006000835fa18204fc8554001a15604cc85390b511ca24f400090c50266429c85a86712176036c0c58057034e42dc14b81a1215201cc15d86c128de519c0d490c30d52238c1af838b11990d7e86190a90316032c26684cb0a42144c26c90bd06be35ba471c5812175000685a893d000242bc4a788e2927b105c85d400184460a540c590ab01b624f4000494f826642aa468c8d1216d24f61d590b89263040ca67492ba15624360998fac9217102485d48eb83220a2438a48e980ea0a3ca3748e7a16a239617390ae91c70b9c85348d585ce42d2468c2e3216921b603a90988af3087c7d640018af2000443647e798422b02005c2e521690006000800b0fcd23361c183532171230657d830a83870ad41988191038516362c68dbe916b50b46ae93f6916722cc83f908091670e341c99096915f17942f18b10912b4874809813722f1224609b813d027e445a446c88d132204444c6488d821a043c56648739ea241a211bc649046d1e5e7d48f7f0b023ba23b4c4170ed216043cb486d852a088c75748678c8e0bfc704478d8c8e192c433878d0932128c5bb478d90ce191c3c68a8890cf192432388671512127469681ef1555219e32486470c9612642518a1c8aef15dc2bc857b1f0115de77685771dad1e3624e8b9288631e34218484d8c8e0bfc6cc421d843a49bc952821b20e908764268223043a40b2426d247045240f241dd4a725b520de41b81c1036e25ea41bca6d036a2612060ceb31076030441b8eb3107603048154843948e28bc537483b9d66089c114821d207520de110902690671164248483187320e34842482789ee13e463841bb83760fca411c6030ba12076342868111b1) (ReplayFast.packedGroup 6 0x176c2f5809b04e220e4a7f8185023a53ec7084839908a20e4877881a8137009c35b82f70622030c011809b018e21fe9e4945c8e6b018446b805f1cca22147fb82191e09031e01380c7018612fc28f8f4c813717b405a801701363e3413b42f7804e0c4451f8017004a21644a1421d804e1adc51f8061002e009417b873506221a842f5821d12e51cd606280b500c2005c01282c503f23a4a17bc06100be189430e82f6843b553406380c500c209bc301821d2a7a16f20aec87f1e0e005c01181670232017c39a815d22323f3409991328e6b0434452415d802e009c0118167023228fc05a806102ba026c2f687751af6086c6ff415d8046059c061815d002e008c0b381190002018439a48158c923a7239ac73504362052783c87f004a005c42c8027147e07fc74ec5eb0ee921fe06280b5058a059c0118017004a07e408c887f120620b63c0882c90ff22940f5887e920701848a38fcd043e4522098c4c52761009e15d80272a1e3f9c098885d120640d487d8e9d20c1240e783885d043e3a744814f0782623c1a7f3c025280e005c0ff802721c20aea098d407004e0aec02f80251fce445c81381309fcf3a7442e806100be235c732813f026a221410c8fe6a22f231c870c5bb05fd40468089177026e4842481c85d00c2240c09b925f04364a4a481c06100be462c10d9198804f0aec013890305fe43841df510188a611ca098c05f11223f8c0988fcaa1f701841128219208d1a9634186a49c1b128c70650f5862a025c2f68280a1e70c542f59056a1d3178c2a0938089bf13a426f42bba80e017c87482bb097e0be2874c05f0046005c08e8a4ca1c3131417c497383fe3a4a418c225208d17f62fe909b12e64cda2fec5fd1062424286bcbbd08562f1a760d2550ce2497a1bfc5e906fd2f0e76082d70c2618645e14b018b76130c580858297e71a2c7944b8d8c56130c9c54b2d97e6174a528cb2d14a12e1634c818296f72e345bd8b848d7f50e4a7045ad8d7e16b463285b3155d1afe63586bf158143561c690bea1a701c403b90d2a18f487c884816b23d535c60a68d708bf72d141588c42881b103414585fa8f1f0f1c3c750c585622d0a861c07500e201dc87a50c1983a11fa85fc3531b8d42f650a9427144d371e02e841728d11d460cb8dc7060a1d44a078158a17728842ef89e2886b103421a45138a260082599c64503de2ccc30d50b9809e07fa85bc4f126cd42d638b8c0318822e947e08d56847b072c146823ca16704dc91f4fc59f8a34d2858cff313c642be2798c969bef16dc2e8484988460f523b2c35f0eca200a15bc0dd04560adc4244b95816e032c22645638a8207bc2b14b7b972a142c5bd4d2fa58234ba56dcdf70cc529669188a5903da07bc56d448d881a1232855c0eb0899318ea0584a518c531c66388d56a15301d403890f298b7502c62d84b919d9429e0d28421279200c46b75099812e17b4a0250958bca178c58650938cae4ea283fc4630231158e2d28562a0c711ec31a93d2837704340dd505b8b06125c06a50558c8246120ddd399037541460db810d29aa517c25c9382a09f4744a6a49218c7e24827b5c5b71ed5403e18d900ea09b33442ef8c74a07f089c370503b81c22dba817c5470549409e448813b1f8f04d47e3500f866a54146f9500b8bbe2d9a801cbff0bbe2f1a1e5c14d289e5352153c607054e0f2a74cc38b00d9035674c8f86815303540545001a2d6043c0868b7697832f0427989b09fe713c427c8a149fc346dc8c6855b23591f7e9a887de9fb318dc56e4fd5859a37be0f78dee9f8306d40794fbb81ae02a2720cbd3052726f40898b4c851f0a4c1479288985b390461681b514253a1669b8e8514491d4e0f2875282d305a4a6c4f7d86363df2248c4590a161242693cd111a4d32f62f18cbc9f5f195c9144831872e20c276fc5e11dbd37a62758de89f5b16bc8ae4f9f881a52127a8c5e9080514e625f853894bf13dc52f4f4d8d6e14ea1afc40906bd080ea0682029e6f01e479b48d38906234a2ffc6610bfd3c7e313862f0b3205c252dc64314b503be1c680ee9dab0c44a844def8bba37ba307c6450c1d2c2e2ee8b0a9d83190c8e14e218bba388275cc5e128c925de2f2897684b7179412d4eb38976504a758c13129d517fe32785fe98ab313c62a4c57895e315a757c2d127253a7e31f8645171522ce02893ae909f01448ce8d6a879718ac427419f833e0f2a2c6c58d11660e747ec458d8b1a3a7c1d483a121153a7e99083af20f916362c693229127224c9804e77822e04541c44e618bd210f41fd4e41836e07044e6444f8976113c9e14e398aa616f270bc2ad02ad384e31f91ce9c1b539c4a544ad88a6194c2568e16921f16e47204721921e1c843ab4dfb8426078a6f1c65706361b8475c93a89b87130423e4dc1898236fe09580f9020a11f26c3ce390cc535b62f6914289bf11546f18b6509bd34b62a393d2997b13d497246cd821e1b32092c63f1e99048e092812327e523b632488ec8b1b16349994cb58b6a3c5a638cd4b0be23542404c19303222022628c1eb03da2e62627c4bd095612d46274b93a89a315c62884a919692dbe03a94a29623489c62f4add85ea0bdc15380d0957348048cd81332079172e26085ca9513190c56e4a6d8c7e53da50ec1ef0d4d1b5602283730daa021a353c6450d4e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x462c3db84510de216cc6368c5d18b231a49be8c4c8de329d45618a951542362c378498d8bd6151c2cf93d7233653f2378c50b0de122ce27a8c8a8b5329cc2d488b3199e353432785a9173e00945fd48b394e615548cf85db0bd217ac4598b75174e2e8c5b38fff0c9e4522459c8b319ae32ec58b84ab03d626345e948b3916607948d2c4b529264aea8cfd1850aa929ce2aa859f14e6295454684b502222aec2ff919f03ca3f9400391c3236d29ce8e18a729d1b197c7464a7394e615548d285db27ca46da8d2c5551c5a29ce539941d0aaa151c2cf856b28864692539c4b5097a29ca8d2c5db2349470e546849d152925fe53b84f912fd46e627a897ca36f29548d2ca8315862a3427a92148ba312ec2558a908aff17442d3857f092e167c1df457f8ba215fc0f291a5237145c6a218add06fd15fe2aa859f0ba2169c8db86610ade15cc31a86370c521a5c34f85eb08fe2b7417f91710afe0bec07c812b233b562c1a55171a33a0ef256ec6290c6e18bc31a864915ba03e409580c9034e45c28dcca551586263453151b78ba2169c330859f28a915fe18c833d01822b0c2bf9352957f1a0455f51b1842e0a6c13c51a78d3e1a5c1a447fd85361ff28d2c5a917f62e7c4c68d4ca33b3f942b7854b042e23ce05c80cd0895169e2d38a750b52319a2d3c5b30b4e2ada2e8c5d111e6167c1de5199a9264702479c5550a8e167c4798661099a15542a3865f0b3e46649eb859923372cac24051998aaa151c2cf88b303ca15aca219199281650742ed860e91674f5c2aa47b78c9200142cf856b0d2222ca19cc3390f6d466651e85b321f743ec546517f842a180a411c5470cbe166410a88228ba3167c2aa918b22fe4f9422588070ba1462e20f85d0a30b151c2cf856aa2ff167ca228444a2f3109429e517789da13e46435175822a11fa8b8c54b042e06b28b5c1b50ad94576281950a85d30a6c1744cb7895612d465b514989ea47028a3c31b22e144de27a89dea267006c04e512d8c0e0342697cd2f1a11446649e809d1421445e1ea8033048543ee27784f514f9080e05b943c8117022c10150e18c9620b446b50c1aa8a2032820c09528093f368d8813320dd3bee230847a99df09e485c827c8f67193c27385010f6522ce459847e96db3ffc2558b6c913312ac25d8cee907306ac06745558cc215542d045af907214fa2aac8990cc216b42aa8d1d0b5e2a542558fcd151a12fc54a934f0cbe167c5508ac30fd24d449f585ef1df6164a0b1c0fb02c53f3622981110ca6252c3f5879108e6156c8cf4555913216bc3308aa9152a3f345468d1d0b5e2b0c53184a30ca64e843f487eb0c7e26342aa954a895b140c2564fcd8cc2128c7e68d1ca07f18e45518852a04f12ec2558cea9feb11641e5c4ed079535c62768d709ec713dc7b145958cbe0a7414f85949fcf19d46aecd5d0dc1396e0848fc91ab21eba44cccf10ca6226433085ad1cb61adc5cc934f1fce1fac66587a3097e3d3429f84fb087a327c68a8de91a81396e557934f0fea1c342558c371a8e2fd45cc903f131938560128a5c913322646954963842653f244ccb99155e226467886530946258c5fa87eb059a385439d810927ee2cd45fa86851ab2327c3d78e5a9fcf00945fa4fcd89de4ae27c7c115002d38ae18d93529a8719fc3408d42913334ac50d8bf517320b3467886531131275619580ce93a738ac4e989d49f1b31a42a1830314e91b3625a86cc9e5f0c54783c0970309009625a80249e0b1adc0ab4247a37241e4099922283ab09f40ea90b883bf077c1234e9d8c964dba73bc4ab18b138ae27684f91891274e27589d28fff02e43ff4cbd8c9642241fd4885910a32f48fc813722e932f6442900c900b20141a44c63a34e46341128fea98b74f245084bd997b214fa60ec1091ab12a762738ff4947f07048bf4153862a054a058c0b104f125ce9ef818292af18d42ce49438ca629b200bc017218122ce00b88b29263005c73b484f802e213a48cc01712ad234600b88d08713005c1c44903802e5102020c0170081235e00b94b69157005c54e48a5802e4672444c0172a4521ee00b94dc90bb005ca624439802e10e2429c017298d211600b9040819f005c0674839802e4d6201ac017006920b600b8c1c90373c344ba4817836a0434429473592b614f2371c5dd18d10cce1998231055a392a271c5ed22c50be665e8f2e85ef0c5404b9531030e0f0c27141538bda025c13f415182a2054c9f942bb809a11fa10ecc6318b505763408c68823b046408d80ff08f5031e0759474804f24c40954017802e009c17e82ba818b0d4c1b940b58212447a04dc4531511018698192a10b024c5a00bc01710b9017e35b8313069d00960888e14802f005ca0340238432363200bc2f902ba017c0118017115604440638918802f008c084882d02120184012801703f2031405a82c50182167c01386b70626055c0c188d7114a1cd418c8147027612fc444939d0615008e012801703f2031405a82c50046026c063811d114a018401388d706261adc05a801729fe240c0c186e3013a21ec2f4954e8137009400b81f90046205c08c881b03d6240a02fc027043a1adc51f806100be0bdc04d87750c4a18747c782fb067a235c371c06100be1b8c0618e2b043e35fa061c133025a35ea04dc027062205740618023002e) (ReplayFast.packedGroup 6 0x43a61b790e8a3fb178c54151b9897612ac58d5195a3fa4654099903894f7139c2788a7a941f46e45075257a4ae34aa8f1d39f1c6d448698391e325f9411689081849da3076ca5d4ea3aa661cd2693cc4b0e6a0cb2651cd271959325e7518ed0839f34ac2f18c968133501402681cf01320fec05d9044915f22bc6514e2b99ae48d47158bd29893312427b84e9141145ee5fa85e515d535e65e384f517a52156a1f94708a0b21542828d7884f7106413d4ca39946179c59c501589ea327a2cbd5150b2d3fb680a813f026a3fb280ad015026e45ea92cd49b293d34466888b42a4af1794597524b89d213dc4fb51a1a342100291accd71f6f3edc66851778c7245da88dd11b1a8946ee33f9434a237178c6564a0ba46a09e24f9ca0b198213b44f950df8d66146a855c6412375345ea868d16a13731c47294d2786de3352688c5e51a89239668888e51a4e13f4683508b895612ec63e4f85aa7209da1d0c5c307410ec60e690aa831f06340c780ad27be0f821d0c5ad07a50e6e1d0839b07610ece99a83b322363e12205c4150816422a1d0c3b121be0ea41d0909aa1bf42141d79328a19b17745575081955210ac5414953a19a254c86f4eff8a8e2b721d8c3b11dfe0e8c1d2909e9dff425c1d59346868f4f446cb8346843b3bfc10e504788f6216c4164effa816495a1d8d32d264e0ec4840483190623bfc81a821f24bd20c6949883124952cb682392a907264aba2fecb2d1ee101be03785fc9f0b0ecc7c251db883a14ea400c0eb1001452627f84d3071a13527a5cd031a46142c6ab48b7a292476a449c893116e3d2c8375257897212a46764d0b8bd24f12360cd0b0d8145de31b8362941713dc2748a0a9f9f10ac65646c199d634e428586c09a17509ca3586c0991f1c74117471b8e3608ba3dcc7b9028931e68118fcf203d312665f84ed13e122ce459948c940f216c63c49df93a62a6c50389df190e31247bd84ed13c9321e63d84ed13b12d865b08272941b342c64384e71925281e27584f9141a27dc7bd8a0693bf45dc4ef4c49991e31247bd8c8696c3216c2f49251280a013c00b9207013202ec0748d6f271d268e2a285f125ee120c2c24993934613e45b0498f931e13e42758992931f263c2768b04a4a7494c27c84eb1369494e5df84ed13612a6e3298ce309da13ac4ec4985930a13b454d43899ac60e2446b4169949605a4a6a51df887a3b8a6dbd1df2a85185603e80791b6d11d630a847482bb0da40ae524f84e6481c8efc1f7002d24de7c382f782120bda2e9c54323be3dc200acbad0ba624dc14880149a131a7caa04a0f9a1213b45075245a2ca129c626523f8cc217021e7c5df079d48c62f08ad69347267427589a2a45326a42768b88a4471a042a193f10cf548762f48f679ece3f9254fca810d4a2a7a7d9c6690fea1c343f8871d05621d5c0f5822f02723eca90ac1b522cd48461588b1ea3ff0edc2e151f9822e04544554ac984e64f4c08b811510b622aa517ca2f108607b45644af78bc22bda8f1c39320e9477e0f291e2934b06d44d249dd8bbe263a4edc9dd13b5459e4e781c1142930a68ef81b522ce30a254ec6452529165614d8594886b039421a44918cae1242251c4a3153947be35b853ea1a71524a214e5d80e6434a719c18d1cba063c9ef8e32a3db1a4c34891eb8502145413f4daf8c8a552a091c0590245246623c891892571a046d7471f8cfe1c7a486c5e312551236145848c81df036407748eb8bd2243230dc6410c351b1e07088ea838703840e144b789d612da14ac2950d8d022610f808883af1a140eb51e382a65244a9851df9392070450749a5838226925b0c4ed16c1476e97e9307071a4c42820c01f2081165e77c8596a3a31df4a0d4c1793a213e460b4d138126014a366c6110d02334c3668a229433344c27384ed1431473e49d941a9967279c2768cb2a38702340c451b989ce13cc5024d01892e14fc0784c958d02334c24e8d0094274f2c50984f919293e3e7c78034a36f53fc07d8a10a26f1a5c34c8278916713a44594e839d062e82164c26d05912ff62ef8d1e93db17a45fe49dd89ce2772413c9ed104e44da4cfd1b7133e13d44ce51b789ee13e45ae49efa36e27bc27a89e0a36f13dc27c8c72a36319fc55f519f89f2286a8cdc4ab16fd462e2518a94a2eb12ec69551659902177c67e4e8d9d1a31d427c89f0a16f01442404d338232005a697d1651a5d31e631a9175115527b641389ec93eb12ec69949c5938a27d427a89e4938b13dc27c8c789387271427b84f5138525f685b8a7d09e625f20cfc419033d2f6e2558bda94274f2c509497f92fe13dc8dc4d0b89d613c4685507d8bda4f124f1d07d13c613ac504507d89f213b46454d8b82aa14f2037c06f1b1641f41d1908aa293532c837839f260130460748c10a017046c0004fff9d0e2e22746c4f709ea278a574c6850d022ba2720c31511d9358615091b0965712d48264b159c820b6a539d00b1741263602780510311234606480268f6f35242ef8ca48e47045408b88d08de307ac58b46cf89e21b3c7d745a99fca32ba2d3c6b726dd15fe2bf8723198915fe2778d608aab167c2bf85a90aaa169c2d9c4bf077d15562aa85a90afe467c2f5859f0b661e0458a8b2b1d1916ce2aa85a9233e17ac2f485470cbe18fc2cf93d7131a208c3fd88cb092e)) (q (ReplayFast.packedGroup 6 0x3bfcaa147b78e46027c2aa86690fe61bdc2ff87b7104e1a0473b4827942624ec8e047b78bbe42bc61e91652176457469a477da1622c0a391c55502aa277c70886350bfe24ec15293cd132d1b3664489da874f0bfc16e433b8a3a076ca5a41558aaa18fc2ff86650fd61fc43f486e726a205541d3904d0d9a0cec4f78827134627121d3c1550bfe155433287eb093a2cac19d84f509ee27620aac555074e0552366c9e718de4a5465c45afa9d2539413c43a78d162a7a19dc63f0d5e049464a415da836182433187eb074e2c0c0ae8cd282cb03349d2409f813e21b40b2833b0b5e17ac591802b00f23b522d7c09f067605942aa86cd06320ca419585af0efa1c8c0ef477d8cc21df22d7c6b71c0612fc2d746cd813e0cec0b285550cc21b346d381cd2b1615fc2b787b70efa027c19d86cd039a0594ac58da70afe15bc3db85ff0aaa077c33187eb0fda0d023dbc51f21291b360b28f050aaa1984366877d9662507c44c8bdb25261742366c33b02ca3c14189855503be1df4366857f8c6a47e423f43418e7618fc53d8b0d120a534c5f1433b82ca0cec2bf8c2102ca0cec1a0857f8bd619242d384cf8c5e0a921a0c5550afe24eca0d904d257229ca19dc5550cc24964459887e83bf4f348e74165813e21b40ef83290c920d0419e833b099e17ac152857302ca18d431786370c5254e43db44cf94161554267434183be282c2aa84cf0bd60c4442e827885bb18d43178fd883bf0d0404f81df05ba125c4368a0b0aaa133c2f582a5057e18d42a5847d12163b52267c97d0fd627021a0c09f05ba21b45058555131e1fac3328df30ca227d216ec555013e21b450586690fd6263c858834105ba17ac26785728683155433487eb131e0d041a189b7054a18bc47649b78aaa282c540498f83be282c2aa864912fa17ac188828104f20a9431a862f0c5254e405c890b2a8525f649d863f141a4d7c9b189b712fa4a4c4c746cd9caa15c2267c5eb099e0a920efca0b18421b320aac1550c12077a506d3cd0d5d282e04f86b7141a125c505832906563a1c3c08e1108c6326a505c6b7013e3a1c7088635054a316c04f8a0b1d0f526c506c6b7013e1b3425f87811c22118c50683290656326e08c80190b5d283604f86cd1c2218d415286b7141a316e0e6958b0a3e5482506c09f0d9a282e70886350ae21a7c50647b7a9b6006c50546cd8d9a17ac04f8f6b0aaa24ec62d86510f6e077a62dce8d12762a7c1d34a0d8d6e0d2a42ec2a50a9653a2366c09f10da17fc9e6855502ab3a340ef8f330d99027e25e866118b6198450681551936217404f4dfb822e062242ecda710ba039c04e801d12ad2176ac58da714224f24017801b0062133442e4d8ba26622320aac09f0c9205542f58775224e28f6010833d06b5055604f81cd100254bc0aa8a3c9937198462d93cd0aaa326c2bf91ce9937027c33088010d6e132c29f4abf86264462506ca0d13bd2a7e8268c9d14e528f6ac4851e932f278c1d342dda39e4ffc327918905b921fe49d93cd2105133e0b281ac85bb28f44cb41df9d1a506a04fc09f0a8e0a9464d809f099e0b7433085470aaa192443f915b0d22077c3a18957899a24f62408117114921fe9e68a9e85bb0c4c32f85470c92017c7018f0505ba0cac17193e312ae1a4405f8c4729f624f2267cc9b062619848ad8697069e326c330809f22b621fc34b93cd0aaa133c55f831306960b8c4184abfa1f62afa43fc6910626017c78282dd0656311c9ad887e9a1b0b7c2ce4c9b813e28362a382a514192b5635b8d8a953f20748e84a0d92764f342aa89e32835255e35b86490d42449c7cb474385a237ea0efc65f03b20c044ab81de8e47343464d87431419027e4ef8661013e380c2e08e870c6a1c8c23f49df8cc2316c4ef4a81a79a24ec73b49df8aaa17fc33187f10dce1fac39d87ed279a277c49d898f14da265e56a89972a2643324efc5ff127618fc536899324a6277ca698a9e947b2b5486685e10bce534c540439ba24e008204fc661013e1704748409f813e155433084cf088a4f342e08f9b073628f4a0d50838bfe0e9a62dc5eb22b5027e2aa8661013e017c78282e50b82132c841488da36e316a04fc661247e046c2f586910d6e155432485c11d0e18d431481df099645b404f90e5111948fe91f8572a52707aca57528d8bce2d12482cba315aa2e444828b66960f13c40924b05960e13c42738b04a51730146bc81249bbb2b545c486a516cd2c8e15291f92a852c3657493cd0c7e2cbc6ee8b0c960f2c8c3528b06a15f177c6a94fff9ffe2dd24eec6112835265e4ee89969cef42c4a0d4abf824a2afca0d4cab96ea3e1c5c44c89991242bc3574b038c7e1abc7998681195512f625e8e7688df0694067421188de2c0c7998cd681630a8410880b0a12b3d341db952e9c5738ac60c4e878b8215ba25ac4b11d0d0be625a82f89477425451d51b98c9e19fc6f98a6d0fd628ec99d85e314612f0625293ce947728ec2f38a7e936f26dc5e050cda57a2baa862c4ab1a093ef68628ac09b0f194c6c34845908a100a0f1d0cd157502fe0f1863a816701f403c80b3017e3ef20f1c1e310592cc68dc8b30847b520411e409f813e14fa1dcc4c9077143168628c408593013c1644a7b94f651b28fed1fd155d49be1b2801497b712ec5ed526182122d8292dc5e318e9) (q (ReplayFast.packedGroup 6 0xcc7d847bba9aa2d9418547b784ea50523bec1a50e691b2e55f8d8b279114461db847a896b26a427b8b7487a307c457443a7930a13cc4c142a7854e139c2768a14854f343c2798a0883cf0db425a41df98be1f7c3dd40b5813e02d464f80b5013e467c0f38555074e250c0ef41e7816a027c6a141df8aaa0e9c09280b5013e33d20aec50b03cd02d60ae80b516d615544f28bcb059a3214086911e82bb077c05a85550246027c3d781251be61fd438687eb0e8e1cec3f4864f054e13b41e8815d02d22efa153c9e1133a0a9c4d843d196a62eac13dc10d2035077e0ef89c503be02d42aa827b13ca0f44877877d022629da1e8c5dd18e63d8c63f427b96ba2e8434085dd04f5077e05a855507a21a2c0ef899e87a337cc3f587910e7604942ee8ba118e606fc4f0427b94b62d7a0dfc11305b6157473a415d969206d48074015859e005205ac1bf0bc61554091827b07a20574894860b09f207a492980b50a2247746ba45118aaa288c41e864f20860c6c80789fd1f861d8c36581930a220a4481d43d1824606fc13d855507a213e460b89cd135e193c05a8d7487a324ec2f18555024a308c536427b8bc615541e890ef02ba44a427c84f513de27144d9882b105e193c821831b201e08e47e187630d96064c13d43d18bc6270c0928bb713a2306c61f8f911c0e547a0dfc5550bc60f444c981be816b0dac7f982cd13a62a6c05a878082bb178c8778555024a24ec0ae41bf8d0a04940df43d193320f445a8477d92421824309911e8e8712fc35b81ab0a7e10ec28f47238222206a364c54f0e8517fe5c68b008acf1a3c28b853f087a5144010843b1569054603981508a0b1a0c3f244b7822a24620cfc297033d1256197916a87c713d448642e985d20bea17cc88d04e2169a16bd3850311078611a81e0854f150c6d74211a25229020f3c459096d048e2aa812282bb2a64536412383ce0574091821121de2b0a108c5e3195d079e0ae809f1a8d0576091809f02ba12540f38b0704222a0a0f3c12302ba0a9c5f88fad1551057604f8c9f05ae13c40f38df30fd61e8c39d812302ba0c4404f8bf529aa049408484bb1a2a1ecc1f18183028e138216bc2a7013e34aa153c1e71be61fac3a3873b0f7a048c0ae809f0cc20a9c3d782f917ea298c0f782d70f7a3dc42b388cd06d604243c08bba85f31adc18894d5021253fc0c1814706160c647828271228618c436483a0854f37cc3f587bd0cfe048c28285ff054e0be22ffca8d1f5a07bc7b88bd08a0b027c3d78c9f024a13d466542a789ea0a9a24ac5e3042247f21d3c09f0f5d0be654182d79f5a07bc7b88bc483cf048c04f87af03ce0b5c8778a8285af43bc09284f91311079e64f919f03cd0a9e2f1933e84233eb45e341e78c9e19fc3d78a6c83bf43bc4bf81248247048c5d341bf9ee629b2091c09f0cc234740ef821117422d9c6f987eb0f7a397c7b8804b27d22eb43f986f70fd21e6c9a8864f1cae0d945c88a5509e2079c25d8b7f0a0a3ebc2818e0d0be217d440481bf0246371c24a421183be37cc3f587a30f7a1adc5b382111742395c5ad952116fe13ec6f48b888423193c17c8b7483bf027c5cc415d813e0e9c0ae81df115e155489490ef1489077e5d3815d874e15540ef821120120b5c04f82a70aaa40242ff815d147117fe2aa90091f5a2baa153c55520122c2415382d794623eb457042a78aaa402452090091be61fac3de8fad03de23342b3810906d61e0456f42118aaa37cc3f6863f1bb9077e2aa8df30fd619fc1d3809f042240240ef8a3b05ad077e2aa90091612077a108c5ff0aaa0a9c6f987eb0f7a08422ffc5550c9e2b2c17c8acc874f027c6a3809f166a2e6404f85551be61fac39d8aaf29a62fd2153ca3b0cfe37cc3f582a705ae402452a42d7946228ac51984f5267d0a9e53f8a8b09ea46e2108ce2916ea0dbc5b341dfa1de049456684f51595057627891b882ab0aac1a5409f816640bc059886d0166027c0aa85470cc20bfc0ef8497281611ec31886390ae21a5c0ae41df81660554330809f05fe4f342a385550c7e19a43f587ed0e7624ec15385710d221a5c0ae8639059611fc08482d71bb9057632f8547188e44d423182151a4e0bd4751812a82ab02cc4368555189e22cc9e6815d0cd21fac3c889dd042102ce0aa80b3062a17fc1d340b38166409c0ef434183d649520efc0b30aaa19a43f587ed0682077a2ffcdcb16450a9e31f941b17c62d8c58294d314f502ce0aa809f0cc20e9c05984bf0f02384408b811505fe18d415285710d2e1a7c2d78607054e533404e90448b5f54cc29d40b3813e0e9c0aa85af01662c8a2d7c5550c7e17fc33287f10fda1b9c9e687230efa1a9462e8cdf1a363dec68f43a7a936055404f86490cc21edc2f58315054a18dc314854b01620bfc1d381ad29b604a42d740b1816235823dbc09f0aaa38ac2ff87b712764f34a0d84f5004a2d9a3dbd3cd25151df66408caf194e31347bd8ca48e473494657928d0d491b365e384eb17d5129e8ed853e88fb0bfc98a415582aa155431f8723094e17fc33287eb08fa24ec5368ff30d9911f624b809f0cc2176c2b8863508fa0bfc56e44a78e4605542aa85ff094e24ec4f18a6c894f176c25392d71c21129e92285df22ca129c634472382aa155433487eb0e461edc3be809f0cc2176c9e6857105fe) (ReplayFast.packedGroup 6 0x50e42e7841315021342005c5eb283202a4663898707ba032405b80cb031603ec018940529c235bca4181ab0fba0fec51b84d3014608ec20383e10a1a0c9c28786bf0f12002c07080592a8e1de207dc5eb283202a43498b6f01f6520c0fb810706560d2a0fbc62f0c624fbc1b14107a906032c05b80c92832331c4c381070a2e07dc3ee89c7014608ec055850d09fe101c1988bae83ef520c28b818b198e261c00184d5138e028c11d850d07c2102c05282852981041e06483dd0a4214f40d48c4b09aa08ec05590cf229213fc20380a508121b1c21740fb8d2602a41ee85eb04fa100ca76850f07ae135426989c70146017420b804505223d7420340a98152356418a8f0701f62794a9840a99ab20c5478380fb0152392ca5f93c8815326343a98ee32a62106c0fa81f70c92025c18a85eb1ab23c1c07d81071ce2206c9e493df27ea032405b81a5146a26dc08083250c0218cc28680a905f527967ab93c8931b0c5404b854b145d1ff631886270c5e18cc4c647538ea601fca984753a1a60c5450a8d5901f63c1a199cd590212535439c873b0e8a1d7419987c88c870c6c04b86430eba1cec3a394d520960c2a321c6e1055a3c1c87a81470ea514563218bc288eb1bb423a40a989f60b8c17386b706260bf4782952f0ffa433c2e1824b11da101c0109547031e1454190945113960f7426983d7008a02a24c6c6490ae21a4431d47b791f626343db89e503fd15960888bf30ac91ede3db81fa85ef12a49db407b88aa13a44a587eb0f221e8c17b807a8823140c6048fae86ab0d541f4841128fa021a41cc41d1071278632089e08fb300743ec48ab9156510a5dec04122f129de0fd8ebb148729dc5214b37931a07e253bca771d524e4456c4aff8b1a1b8a53bcab11d522cda371c6e318d6155463686e318d62f145ad86e318d637cc3f5873b14ee079433a8bbc94ef2d6c3718c6b0c9e027c5de901b021209cc0128c5294eb4f4c04f475f8d1a1d7c53641dd83ba5352519c1e52439141622c850b0a09274632d8a768dc72d6c5de8bcb18c21b8c629811113a1275e0e08f2293a3219462c46e398da1b8c57f82cd1796318432e89d1181a0bf471e859f13ae319475c8c6893af31642818cb518ce29d49fb873926a24bdc63446e3979631844eb86e318da28cc35a8be2946731b42f58c6118ba140451946e393ae2f2c6308c6d0dc62f8e60689d183822f6c62c46e398da319418a86450d6a0bf43718c59139a13c44e88c4c93af2f2c63089d7036e0434a8b8c5c97b73e0c4af4bcb98b22f6c629895117952f6e5ad8111093e035462e4bcb981a31b45ad864514ea130462c86b30636535c40b8aff13ae0c546348c5d08b2142c9b68c4d26c211ea5e2cc6d0c9e31945ad86e31f1906fe3c8873b1dee13dc0df41df8be217740ef4bc183ca048a5ddc10d036e545a5dbc55520112eae2aa8124869b07ac76f834d29a52e3652d8c3696e32ca41588aa096df07dc0fa803496d7197417f4b658a06378a174c6290c6e0ba4a804af380ea0a4485f4375871a1b7c3b5946706a6019c1ba85751c71241632e8522908729440e0856d920a210c5aa81eb15e512562b68495036e30aa5b1d167036e48546174b5d926211fa5a9d0890b392d26836907309b24012598d34b26824adc99c92e9213a104c2c08088960f2c1c6978cf4965715543278a6c95c32b841c883ab2031204624c850309de114c7d7948b101a20443c886f728ae377a591c64522492c3608d9138960f34bc68b48919fee22445838eb102763f8a583c8911f8e3f2a582cb1705623062123cfed048d2c0e2528a9496032a5457bd211183d2ba682992c707264b12570d225073e405a2bcc2c30fc203ac2bc4adf819a564a2bcc0cd0af12b7689f901d025e4602566c65d21bd2b2e20c841726092afe816855b20d12ad608b8d12953f0b4c9cd40b384e602ca54dc2cd29aa1c2430d49858c56261254cd29b082a4a8a3b1c5550ec52a0602d828c94ff16f42d083d294ef16d42924a5b955e0ac459a4a45a7be423a51dc54b141a384251cc1710a1d0a360e5828d16dd28ce4e991429463130c9d84a2f8bd647aa511c51718e223948eb4a15a9ea00d40fb8fe4942716ec78b454b8bd6152c0fa8570941b18d47ac882c941719743598524923b197448e49fd8a8a24aa4fcd3c31449194e329865119cd27d657b8c3c93df06d44fc49e5a9c651724f0c6430c8a2dca486c65f1219277e9ae94fa932307c44c8491d8d6624724eec1ef16e10a660a990f505321f8477149db83de46f24eccc2727562f024e9c5170a19274635a89930622025c4b249cd8a06195c68c877e938b0ac456b49c3938650ac52049c383da07c452a49c1a9b64f446c782f5019204aa4dbd1a1088926ce2f28a4093631974323912d05e126be33f91be93471e744b94551804e1544095499f8ede49424cec6970d3e0d3a4cbccf92751264e189832b0691263e69b84f11959261631a86392261260e32084f521d1250e2f2894292ff19fc803497da1823eba4a1c1f12155248669b8fcf18d52466638817126992436a9d920e920b154c51748cd9f6a2e82457d191018922660488dfa90ff084ca6d486da37a2e8242ec47b20fe120241ec73b0e8e1eea069c0d30da920ae21f93c0904f432ca02481b876e3b8a404c6271f251f9607c945c8fbf)))) (q (q (ReplayFast.packedGroup 6 0x1a8e5318989036a03cc56145d7a9aa298a209cac11312295408685551586406c5314173821a13cc0b943e993862aba1a2c98912a22a345318a5509ee065e6e88a9482df18fc3af40d78bba174a005c68f001501260f885430bc20b3411a86751f123bd439f873900920d14374874512ee3b7c2ea85d70f92035c0b783e9052e104c0cb94788bf717ec5614659a1a62852326d3d305fe3bfa31bd0590ce24192319c1ef0562291c38d462d998a215439145c79aae0c6c62045619b72155e7bf83931ed9135e56c8111163111ce786847280df01bc37144b191261b8a244d237245a0e4c811408f8b6a023a08ec781097e014408e4455887a0eea218c62b0c72118c4e0442f89ea377c42b836918b1102e02887da84d709ac00588ec87af195432c8d0686c72bb45a3831b15f10d6652c8ab3167207ac5ce4355a886216c2bf4241a002402a102c3191c2d01ee1028b75171213a43418ba700f62e849188b2a80f701ec5d385551be61fa49a88b8927d62dfa03dcba70aaa37cc3f58791174201ec2f5864f169a08145ba8b8909d223347168b5b09623ffc1b48b67015209042e288d484832e9c3278b4d171208145ba89a9029a248c3d287ed0aaa199203dcb9916fe08145ba849d12961fac3c8824116ce2e24655868309d24cec56b807b0ed90d0618d8b4c864b15546ba4205a3362e245d3820516ce13ac5398e66840b0d041028e59064a2e9a1a0c2051cb20d02102c355174e0c3c1024355a336524c2aa83551cda198a1aad22917122d8408485e91352267ca02808102ea05345a64341974e48a45d543258aaa37cc3f593e90f7a2e841028b991ee2174c4e142058aaa37cc3f886e70e3a193c5d088a90bd202a42bf93d303ca0c9429c8b5b16fe3dec5cf8a5500d608b41178205055a27145ab86b706263c14404831926ad0c962aa8b91024a139c5c4430f974239640549230830f115449b4153862a025c0c38152860b41dc10f92dc85db552483b428f8b8e090e18d87628423293c0f68ace83fb07ec0fe8b3517320bfc14741fd85da090c4e181fd15ae3f2430541fd84860bb410889c303f60b0c1828b57138a07f2182c24305da44a2108c21114a90bb62aa8242851f0b0c5c68341155d090e1618fbd03f6290c0fec2ff24a90716353886c83274634816813323e10526002807900fa369c0a4888282d71a7c34b880513390566997911507d24d12081c0b9053e2b4a07ac3a90dc5036e21586e2810f10241f6838d010d03661af804507da22ba008c0112401031603586e2810f0364218808680731be40a24011a07a00e409f92a1064a4a8c09c914d157203e406d929b0206478418780110236119c94c8e47007e0d4c08c876f009a43b40b583550daa0fb494e83dd238e4a7a008c1a702ce032c8f092a301f2036c94c8e47007e0bcc326865d0022432ca2d84c9099643b4847871506aa0f5494e4011a5360d4c01f8167034e4a5c06580c923c22a64951819301b6015c233801121da06140fe83550daa0c540ac929d07ba445a008c46702ce069c94b80c92536064c06d8057002212240ac83d706a600fc0d39297019601cc0c980db00ae074c1218383018a1b4c0368e9304c2562a062c1d3248e07140198353252e01cc7648ecd0d7a19e4062837701ea0f742ab855b07aa35f4351929d251e0584a0b42438ee2519c35e946f018a0a241ee8d7d251d0046233929b06a600fc94b819301b6015c62c87cd002212fc3b8952507ae2dec35e86d903a60ddc03681ef248d040e9ef8ab880730c9455c8ecb1d9e18b431b810321da0bb41688e4325362a6446883632546064c06d816b252e00e49518057060a090c0acd289051e0562121c07104863be412592a7010a0a5ca3b4305a53207f694b803900e2015c1ac87cd0ee2519ca47946f010a0a2412582c5251d040e1928139229a2ae406d805703fa040a008d29b25121fbc474801128ce391c1c041fd8342478403981a7252e032402680792546064c07c82d110a604641a8816707ae4a24147815925362a647238d9a82b30c1403981fd060a01cc0ac87510e061b6a1ebd2970486092c1308265251e05847498331038629ac27e8a6882072ae4081812a864b4804192903c870f0ef43714363a7be47821acd03d240202dc1874325957204e4a9b914c861f2ae409c879d22990a6670e8e1b0d41097e76f8e010e51062e35a85bb0f3d061e0c3823121b505b6a6a87390e8a0b3418a815304620c3c0a38f06820f19c497140fb8ac2079414c40e383521fda047c65b0b05022e0458020801702a41ee824b001654543fe81f504be0994a748ef902da1354a3084d3138e08ec1eb850f082e01141ac8fba801718bca948693015217ac0058d5f04fd002e349862f0c4e02a42f594190016023c13e880b080653b420d80eb0a1e135406780c7138e028c14e84d10b3a02ac2c0830517f5023e0fb80a9290617ac005808f049603ec07183fb020e062ca30823b138e028c05584ff014a13542688305081251ea0c5c3870a1d041e26989c7014602ac8a480a509aa0c147a38af281c70feca418cc7130e062c7a194390f12041c78a8f1b1cf638cc7888ec70b02038c86a41079e86041c0fbc18f080d062e15584d6820f5184663898707ba452424684fe81f7520c9f78021138e028c11d8407064e28dc0c680e10a1e) (q (ReplayFast.packedGroup 6 0x12040f2810909f20b6c38487f51be6321433244f989562d7a24ec32509d6327a192c2a708aa1274192853909f2155467186650fd64fa43de868b0b46174c2978afc864b13e42aa8ce308aa168c19286650fd61ef47b8804b0c7e125c3f492230a864fa42558b7918f6246c8948daf059e0f9c93745a38956337227cc4550aaa13e42558cda89f3338c33287eb0e76125c1f781e50902042416d84ab16f11156a5084eb09d231d415384970cc2115462a449d895612742768cde893b12744d092911301127624b849d0ca613e44fb89fb09d6168c64344f98ca613e42768c7b0b46336a329d24b1965127624b849d0ca613b465f84ed13c6168c68a465393e2278c2d18a1a854f0a9c330821d10aa1c6c24b855509563364275908b1df6120484c810917222c6c5f89129059a45d488f93e50ca51c96a6a8bf08e3719842738eb28e1f267c04c4703a38a421c099922e8db74fe439840c181820022367d0252166461a35ed17d202e04bc89d456586da1592353c67517e1186e250897e8c2f15044a145d78cb64cf22d1cb6120c6014442e452fa27a0022181c303001113ce17e835a88eb07bc16d878308ea1d02244c645112a075c34682ad03ca1c2c87f82788827177459543efa0c6027a0f1c3110016342a0bbc5e309e2287208bc7bd03de185a031cae109110026004898914aa03ec5548a6317762a8201dc00908250076004898901f62aa40db8a55007604242eb803b021203ec55487410dda007436d8a8c803b00244c4803b021203ec55484f30e821bac0bb80810e121fd402a81e3022e018c00e91ed09c6104a08bc7090e822954004898901f62aa42798645016a2b041f791fd022d0fbe07d8aa90dee17fc3718aa12102360c56141e380760424004898901f62aa427987410dd605dc38487f50dee01440318a8303c60fbc2978aa10a022b0a0f1c70914aa00244c480fb155213cc3228117a3621a32031ca550012262407d8aa909e600ec0848ac30cfe1a9c0f18055158617b4188800b240e30048238a671581015602a800994c603ec0318a7b0076042452a8685059a00249d1406394aa298c01d810901f62aa4a6a873926a2018c56081170d6a29c4561895f1529045e52a803b0212298c07d8aa9022e2a344328a94822f018c5608a550076042453194d50e120b343428a95022e17fc3ca861f155e114430d8ab6822f2a5407d86e3022e1b044e941178d7a295401d810914c653543a086f701f62aa46b681170bd23a7453881c10d9d045e01d81170d7a018c560864714aa042453194d50e7e1b94342864501f62aa44308aaf03f626cc4e185a3156e24c4381847927622a8451f8a708e07295401d810914c6535439f86e51366270c2d18ab714820b3443088d711c62aec11a8d731d720eac81446bd81f62c0c554406394c600ec0848a5501f62aa42aa918b11fd0156538898900aa295201dcaa1152a116407d8aa909fa018c5418a550c8a00ea2e8c1c117b5018e53186bd14aa018c56085550ba219a43f5873b0e8e19d40f28273155e270c0a984128ba303ec2e840638d7a295453182cd01f62aa454a806303ca0b5439c93510e0629c44af8ac28e070bf438181fb196a1b9e218847e80c71af452a8a63059a03ec1398aaf0dce3c5c2cf870300c62902381c2fd09c6145c3608f3e8dcf1af41398aaf14aa29c43738d5900aa2622373c0fb1552295453189b31386075c2738aa08db7309c54a46cf8e4a2a8206cc38d01b11b1e18a889883c318a40f0465189d21f8a2a7c54f12c50f5e32883d6832b06545d846bf90b6493a351c07b174909ae66386930d1e538c59b826d12ca068c38781ff04d633ea333d0b5144916bea22917087d303e42d74345a832211216ec67f0d9d078631082dc832f152c6db40fb94aa001c4c4819714e2015608686a2800f298c00387990e12015454680fb29aa2952003c1e11582001c02a8a8d159a125c07d8f871541078602a8a8d158603ec3338aa081f7044452a4087808a021a02ac0fb1582015455040fb800e247202aca951586142c0cb8a71158612ac7be8a6280774db455d4007832e29c401d8a8d000e290452a811115862aec53182cd29aa0c6c0f08738800f0c5401d8a8d032e29c452a8abb0222001c55781e300aa2a0c53186431585015608884f506de1452003c6810152001c45986a6807700ec1f4865d00aa02a41a2405580760fa455d865d1dd6167c52a84c10d662abc07d8a830cc6120454a84510a861a0452a81090d7e0154371861f156e2a6c53146bf8f8a1c242eb4663898211ea07dcabb155e150c0f186b3062a065c07d93610f8a370c531870922090fa60cb82fe8077065c5208a5505fe00ec557865d1dd6167c53182cd00c73ae455d403b8cba3bac26086b3032e0b0c0b388610b7616d43718ab7152a0d14254837d127a17a48318509003a00bc0e8848120ae546c971908d0b5e2cb40bf8ae900c600ec4a943459dd616d455b85bb0dc62a54254837d09821acc29f895b211a48cc6e091c8832f0d1435f8ac10d8e125c52a8197151a524c2aa86630fd61d1c531904f15b604240f2812304e6054c1f446c78d7e2b0452a8197151a155454a84ab29261204084904f14c51afe9d884c10d7b2a340cb8a54868b0d142094197832e13a4550436986d21b8a0cbc19714c51a9e9d182cd14c5) (ReplayFast.packedGroup 6 0x435c5f845138b6e37dc289841f1045144e2db83bc89cb197ca7e917f0b2513867329010873717ac005839a89670f242df4107820e4b9a245c4b30ac911be5b88c2488930b6c345873f0dca05e2217cb8b19c22fb46e88cc0872b1934139438d8cca1fac39d838d05b649841ca438d8cca1fac39d8675136a0e345e643958aaa19943f5873b0cea26d45f48a9d177d0e3e63b91df13e50e3608982db19c6367a1a6c63720c10cae04f9431140e29d2193c1111fb90be6a2e811a85ef0d842ce42a38f5235aa134c3950dc5099e1c786e284c7155480042558b1a0eec371423589160b6a0ccc41d08dd047e77186b70a7a3904a29851300424e142f7833d05ca525486840eb98060c4c0cc81090306047ca9780eb046a09544ad411f911a047c9e4802f0036380c00b8235846a1a8a075cf4d2a5e0c4c35b843d09961a8c1318189021203aa131c3f91d3a3d2c286423599aa04440758c0283331a8c075d4d50e821bb439c87450f423d34a978263033203ac01d41999a0654bc4b5832b065210e46568d231e9637a46a840eb8d6e055c15680eb033235444ae834d028e3cbc5a140ebaa5e1adc0ab80eb04aa192c40087350892106c01082f88333354411a81991685098e6818cd50996377c21e84f51959096e70c8d7b026e37c212ac6b72a41070e35b8a110efa22320ccc6b70bda02a404b91df1ab20e846b688268093001c02441798b4a47320a9c10902a5020e5b489ab01062b620b9cec31a95022e3678135027e3ff203ac7d900a21dbc17f81f9102a002c1ec808b18222b544854007800e01d4009407783d600ea03ac8dd0fd61d1c4ca807b000d004e2aa82a70cd1001e0b988ef000e004c4404007800e229c039c1eb0011001e453800700e30ac40044007800e01c403a82550e524e5c08682da8027004c4b74007800e2102009c96102e6004c03b807300ea222c592888e80ef004c4ca88dc802701dc03a874b0dd22eb42ec8955114e23744a6896900e601d42f5801303ca3e22003c00712d105d625f88a4800f05cc003807300ea05d44b788ef11ba3a5c32b892882eb25244b78503125104ee1c686e2800f01cc03b8075000e0c540ba9057033209a412d91e502f2453c90681c302764b2a0e1c175062a1acc0e1425b82ea191c35982c128a61acc29d853d098a272a0ccc6470d6605d416090f30332430c85486b300e201d4a29945121e243dc29b838d098a23dc47a4199862a05d435981990387130412d41998d6614ec03880770332397418a817520ae099c871826321fa092c151910d00e201dc290816721ba070c1128fbe8547191c2af82a30cba3e120ccc31505ee06120bac07700e201d44c381751ba60bdc6f24175930e538c04b817529d2092401080cd09b505d64c393df00ee01d47178efd0ee6429c7804007914e001c039807710ea21ac4ca874d0dea21dc2728886800f237403980751f1207ac003417382e61adc4b493b1098205d40cc8313064e21c443481110e9221aa193c07700ea096c4c380a3064e0bde89589e484b7191c82b82c1127e245c27a8910833305cc4b48199114e13840ba93b1098a125c12d84e3085e0bda12dc07300e2206412d887489c3331c4c3442f80e601c40888ae5085e20d43cc870114bd0bde03980711052241c12dd1e314bd06660b989692762130444b882f021a1d244614175a762130448b88a72762125c0ba824b00e201d4088874904b6207c18982f7033213d449f905685ef066446783130d6e0f2445e419980ea261ca6180a282eb13dc0ba8705272e1e4c0cc81131d01066671b889a82eb13dc0398071021e05d20b9c94912d21bac0cc88a709ce24fc03b807302e6302c270892e82e701cc3d287ab0e4e1c043858173132a1e9c4aa889d118a116427e82f7117122769d884c311851e9e3d385b91e2d1e9e9d884c70d6a207c2798e9c8333139c49f807300ee01d449187a70dd206645d08bad116222842ec817b12a9066603b807312461e943c981988dd71bac48f474995f62652375c89d0d6a01cc03a88a9122a23244ca8f890e921d2c3a681e5272e1ba437594d502e6042441a88b704e624d45d68932916f242449f8e9d115f18c423f48a989de3744464489983822ee244ac6610aaa44a4351488396ee127c5c0486d86522752392c7251721219664b8adc90c354b487a41d583aa09e242bc5ed20812116a958280901315547424805a6aa07fa3fed2172442156c8f8433f9ac20cfc17d47ef972226940db899a8fc7270c59a46a78d4e2e423eec68d27461c2416682db14ca07ac57647cd993a50ca3cfd503069d1e267048e0b0d411de60e890b88ec7111457f417d94a206dc0be415f82be11ea1d9c3b30dc51d7e08d8d6b119623ec00582c08ea702e4a9a475183d607bc59a471b89661b8a329c1ef0b4a2c422e9c49d04222df224ec1ef0939168e36091588acf23ec6b5452f83de489a27cc8b70dc512f65b58eea89571a3c2b3853a893b07ac58e42a7a04e431424b949b054e0fbc0f285550cc237cc3f5873b097a1e04084845585b61a8a153c2a7095633c2153c2a7095633f2153c5dd0d020a9c192c555292629b2153c2a7093a0c942758455092e1a2c2558c7f0a8612040848b5f11ce29e2153c45509f20a9a24ec455054e127427cc5390979127619284eb08aa125c2aa849d07de))) (q (ReplayFast.packedGroup 6 0x294c70a8a8a804b19241ac864f0b3e06845899009004a28b20d0c895145504a632380cf00ca004c3f587a30f220bfc091864b0c921a740948b6d02060d640d081ed042227742568b91212a13ec26f8ad08343004c3f587a30f22192434e864b16fa2dcc2568b91212a13ec26f8b868253192c2cf864903de32dc0818b1306b2044480d87a68207206c6ac8e8f1b6204a40998e48819f1a7432591ab2829019608180ce80830104325811b0eda35ea020c0410c96046c34e86950d3601946fc8789026604d61738df080cb04bc09c87271cf90106325811b0c8e019402084c901e23a3c09c8e1880cb18743128647149a544417f404181721a54325811b008214f432486470d3606a4a9980cf005e006c42c82ff026a0a7c21280651112039c38a812320021ca209ac6490c4218743238ed8808302e432486210c3a1a5432383b70a7622440d480411db104a634e864b27be1f92081cd991cfa1a7434a864b0d361dbc09c81a10f1203e417c40cf9cfa1a7434a869b1b321dbc09c879d0f1102e608180b90aaa3a54067869d0d2a1a6c3ce8299027236e2081c64b01721a7434a869b0aaa040c08d876d0531040e2aa8e950d3a192c081945d0342033a081c5551d2a04a4067c7d51c9d030e737869d0c9604e43f88dfd034204a417c40b9819e0a6ca5f80b90d3a1a5408180c30692069c3b740c38c92191c3258cd51a3a04442d094bf0c4a0cf41a2915f0186046c40c882129aa1d0437681351c4636141148137077104d63238111104253543a086ed0c9204d46bf8229027e0ee65588a970ab6440209ac6470222192c09a813301aa36c426491df18ee10ba061c6490c8e192c66a8d1d022237e40618df0868b191c324864b19aa3474088869d034204a4a2e8c0302361df44f98df5029a10ba14dc6470d3a1a54325869b1d2a1f5472781a10252517408d90010531033e32380b90c920d14521829b019e0ee42d0877287731a54323864b24ba107c5de83b8868b02e41a2829b019e191c34a864b0f42125c25380f08537191c14d82bd05fe1e4a3d0c6470172192434e864b019e2074a7c88fb1ad6505409587a120021ea240ec6490d2a191c3258ebb1d6a16842648bbd24b90d1608180b98c8e192405c80b70176039c41382bf103a0d145218e6f1b1220a63f881390f3a37f21a2c69b0689209e05b864705fe39f442681390ede1e7443348238b321682410c6490c8e2fdc5a781ef14c91df63238a2482071924310861d0c8e562c0e682c50efa040c2d0481f8c8e32b21a2c345024520763248db3111207ea40cc649103235fc6c28d892092030a40cc6490fe2388c737812f209237e23f8c6490c9604e40998df10ace389a3b7c76f1c691f560998db88f5335ec0998df88f4f19245738a5d03d62d2a3d0c6470c96393c1318df08f271874312953e8efb19243238a768ee7191c0b88c711f511dbe6cc81331cf91d3632385a08e97191c351874983de007239acd410be2351a394ca431bf91c9e1738e228e3b35ac0c4410f821e2762387c5e51321172e81b91fb0266464a25ec4bd0b951c167938b908deb0c6c3dd46ef8b820d5233ec2d90d6e390478282c90735163618a8642833b0674247858c8cf3004c3f5873b00f619d48bd461980261fac3c885550f9a506c308930f19a5182649d93fa87a3004c3f585550c7e1abc3048ba307a2350a307c7eb0025182631f86af0c122e8a2f0ca730cea400a23ec4cb08f90386070864c816717a46968a750e1e02ca1f2c68307c90b5e18982d71421151e52886a682ab0a7c0aa423d847a083a24dc5bb047d08b6425822c889b1a0c3ea43c58cda19bc84f41f5a74618645444197873a1b8a08fc461078901de0fa85e90a8e01ec00987eb0e7601dc7fd867480ef07d40cb80a915d6047c03d866100ed047e03d811f234a2f4a1e7caeb0bc22ffa0fac07b00261fac39d81f5013e079433a8bc683eb01ec00987eb0e76027c0f28675023e144c3c88bd317ba126c3714197823e01ec00987eb0e7607d404f81e5032d0b660058814845f1db4a6a41f58bd2151c7fd811f00f6004c3f5873b032f19d458a411f80f6151c00987eb0e7629d40f2811f032e0b6c0848b6100261fac39d81e50cea155486686ee832f01ec00987eb0e76151c53a81e50cea047c0cb855510b6207446c88bf10420a9c1e741978a8e29d40fa811f03ca01ec00987eb0e76283416c867d0016004c3f5873b0cea494c801855502dd047e3308513089a151c53a81f500f6004c3f5873b03ca19d43f8871d0aaa237c50682d90006047c156822f0039047e0fa8a0d04760d6c0cb942105fe3c140fb811f146e1b0a16cc5470c92197c16c863a889b183c42d851300f6004c3f5873b0a8e29d40f286610c1e1fec46582d9286200d448082130bd2197c3fd9405011a151c324847f0c622d4c9c783ad083e11342d386788c1f0a9c03d80130fd61cec2a38a7503ca19d486686cd0c1d0b6631c82cb05b11bbe92986088dd7004c3f585550c7e1abc0928bee8dd321e444a89448cf337245b082ff286221ea33bc3130b4e060ca718b368c1305bc3048613292d001e00390be8cd3001c6e3419f800e067a053c007014d1236003848c8ccb001c377464d800e4fca31bc0070cf117be00386768bb3001ca8c458d800e50ea2b2c007286d157e00393dc8a6f) (q (ReplayFast.packedGroup 6 0x19c003877728ce1cdc362878b057210347cf84350bce0fac28381b11ad1003e125802b004a15d400686490c8e003c6dc858f0b8636f46d6828b0716369420480e51ab618f46d083bb00ce001c24b877728ce1cdc362878b057210342fc8f9f086a177c1f58507036635a2007c02b004a0034324864700ae003c7ba8f7f0b1e170c7c0838b001208947968ead0ef20b8c1738f5b1bc23d2471f83ed03361232007c025001a003c2c780659cd60e1a007c24b005615d400686490c42187432385930b860e2c01e800f1ede00fc03387712a4a523c36c880301e237b43bc8ebe801f00640068b8f005615d4324869d0d2a191c34d86a3001208940078ea51e561de40328dd900da1e22007c24b0c920b8c173800f1c4e38ec3bc80651b8a37c4036c10d010d003e1458649001e3a9c7a2877901de376a007c28b00ae066c0cf848d0cd2001c0078f6907ba0d449ec8f5e807b00645c78f951ec20a2c0038f3505c60b9c7a7819b1c8900ae0128575001a00647908f191b2a163c06f8f131e4a0e6478482e305ce3c2c71882970336001c7874025801a0064324869b004a3c6401e87791e1e100c0158dd4807b00640128d950c8e3a84114803a804b00940068dad0c921a6c00482271b121de42018d771b4200ae1f68555103d00961158040801b009400682a914690036006859f0c92188430e86470b261682012c00d0b3e1924310861d0c8e208a006c02b071600f41db8db9004a02e400c8f211d7603c43689403001a191c325806d0a661322036c3b71efe3db41a9838b1f4210541c183810aea123c727808505de022201ec02b004a1924323806d1f323ad401e85bc80db01b4015800d004a029c05c8135071604a436894032822033c1c5801901863c4c7628f0f06a6086c05740c38716089410580c31da60d4c46983831dca105c7f48eec826b003403682e3027e39f2094c019027e39e473780f1844a0f02067c38b1d5a3aac1a988d307063adc20b8fe91d7d029e01583bf0aea033a036c6470c9236e48e5802b1b7236946d080251b1236c400c8d95001a1924310861d0c8e01b46c68ed90556029c10c8aee814f0e2c1c2896d11a61e346d48db5088606ac481406d801a0b8c6cc402b8dc61924323806d0b8600aa036c6490c8e170c6dc400d80da00346dc83b719850036036800d0032188430e80a702520e2c1db85991e42089406e87f90dae1cdc0788e948253330c7a080190d3a1a54323952681870064789820b1dad029e03680250c92191c8ff8eba80db00342ba8025003204a41c5806d1d42362475d8ead1d6a02e47558353014e1b44a018383082e3afc2c780c31d35029e00c8ea10e5e3a6c09b8ea505ce389a036c129071600342ba801900da36546dc8d9d1b4a01746d08353001208646c6858f1b7a105c1c194670032365409a80a71b0904d60c88d8480db0034094803d00da006409f8e7880db0894004403d871615d400c8f991b623c747bc803d044a03747b2806d06a61b44a0194110706105c7ce858f1dc202be0e380ae8253192432381290b863e62094c6e31f4a1b8c1d4839d1eb500360678db9004a3aec7aa80b9001a3a52078c0191e423d5441282b51e06092c0ec400d832200647908289044a03747bf802b00da003436b8417081e1cdc7d48f8b104a1bcc78140cf8c92191c2de40b9817236840258d88811315dc3cb407d8032088c1108d94804b01f42cf80250c92188430e81290112033c2cc90490269033e067807c8113009403e81290b3e1924310861d011203c46bd41298b3e006432486210c3a1a54323864b0b42098c2cc82e302ae0bfa078d0490b32033e324874c8113048409781331bf215542cf86490c42187431286472092166417d8d4b0aee021620f87b480fb01f41c580250d3a1a5434d8089019e3db47bf803f06a6021414c812f1c9e0b9c078410399de07ea078c0191e4203747bf86210c3a1664774821f052a3ea407887ad1e0503c620f814a810b006479080dd0c92192c82482a302363ba46b5824b02ce1cbc07686d3090a523c781808504ca37aa067c07d0c92192c1db88fb019e35ac090812f04b5033e324864b0ace191c32480250b7a15d403e838b019e383c6f8803f0032381417380c31bfd033e323802500fa0edc00c869d0d2a0bfc06782e50695033e09e8e48811301f46dc83b71b62192432591a30ace35ea03ec6e3198601f2012c0190c92188430e86470c961f7c7848d99004a3d042e185bd076e0e2c2ba8f2d1e72033c008859d043e02242078f310fce10f442440cf8d3a1a5434d8065027a1e22061c21f050e0834397402580323c2411580088033009406180190c92191c2d68db881870094061402b8056155a061c0190dc6191c3258c5509963d941d58f98817300fc01e8eaa80fb1584015c02b0c0a3692015c391073e3682012ccc30033009400c807d005601e46dd8da680cb014411b40418c8e00ea012c041019e00946c48e6f018620a2012c0b90082191c2cf864b004a040c07880650252220a081c0b90082191c32480251486040c324864714861d2c03241298c8e192c0f78a8f152e2a14088845307c62af2032c6490c8e192c6798ca1199a2e6c27a8dd117ed0096067864700ca0bfc3248123025203c4081802503420d62078c6950c8e192c24b8e2501e1068632786490c96) (ReplayFast.packedGroup 6 0xb7c173863b2892525405184d30a1e029457984d481f7001c32f835b05d607f46e6816110560b12078c0ef08c2039434883f7005a00c62de83bc805b001c00f8031005a45dc1c440ef800e118400f8031005a039405f84031ea20ff43488361077a16f432f859d05d60e2416f91a703f9039626183ba81bf07ec161888509c20d6452888431602139c25289ae817f001c05f879509861974318863921120fec34b85d702e102fe0038539077a037c23f862b0c6218d431c9089197a4e3c1fe85db0b7a07ec03c858f0602558c05f8029012602e4067c6eb019d037e1dd8539077a05c49f2916103f63f242c4800f08ce0f741c580df07fa201c28b84230fa235bc1a8899f02ce039400988e5148649d481b90e71b021b52072c7eb0fda1cec226854681bf125c03c8fc902e20424007830103f61b24ab1880700524eec25b83c3019e004c3f5873b0f46151c60584e71ea602ca067c51703f6239452185ca818700fc025900c81730e9c50b937f2522283a059cacf112a2df2057c6390576214a053cb81021a2802044cab512624382014c79d005204aa042c7eb0e761152033c00726aa080201bc0070d6e0c442f682c1012e3cbc82094e303fe47aa00ac65d0a49003e03386e3002a003c01b83130d6a0bf44c984f301120f2404284451125021618986b50792017c44690f3010902260448575002a019c01b85bf1e2d022600a80371e2e167c0448d1f1a2a2e245f58fd50011022600a85b51a35021607386ca80cf019c00a84c5276200de01b8c2480cf337c01b8c25002a28c442a8cbf17d637445c44055830a0c3413e4037971200dc02a80850382019c692867f0c8a0054007870f0bca022400481f10bca0ac43ab875d0e321cec523825d05b616c404081090dc643e430f40898a4219fc42a9209150d01560338037010a070468d8721065e0152042c03700ce092c692867f065e00542a985e503e2343c0428cbf0222122c59182db0dc61cfc26286e50cba08fc0fd846f0586167c92f846d10dd021600a84c100ce07c42a9824b065e1974775859f03f611bc1618a4724be01f63ae8337027e40aa033ccdf00ce07046928bdb17d5019e0338d0e80db12e437140679652019c3718037003a16c468f8fd517d5019e692806706362faa033c0371a4a005432e823f0b3e516468f80fb1a3607bc0ef40658636122201bc0371652005468a8065001e43cc31886631a2a003c0548d2519be019c5f580a90bd60c5433f831b11661222033c68b209a374480140659a2a343c00a8d2500ca1b8c2ff8cbf13ae337a032c00f006e2ca40548c8b17fa003c01b8b290152343c645842b09e23494322861b19bd00de692824b065e11bc00481eb1fce2faa00ac0650d46003c01b83150496348c03380130fd64fa43a3873b0f7a1fa42aa863f1a4a24ec3278c251272347c68a85dd0c16150c72f81f30826035c64588b3215a1bd41b283e7002a19ea035caa302e9019e691806700261fac3de855500d6048c0f28f711a3d01ae01b8d2300ce004c3f593e90f7a155400780d71a3d019e68a806580ca00de6918d250aaa37cc3f5873b006e2e22032cd231712003c054809f03ca34942aa94af17d5015e60e816c8083130423d90630902118c3ec884e807b0db4371402b8b76197411f400f94122e240868d25001e30940da80f317d5008e2aa83ef225e09ca007cb890056003c69180130fd63a7c01e80231892182201ecb890056003c6918d2516522edc68a4037965200eca698bea805700f401b802b001e348c692855517ca09ec502403d806e003c6918d250c9e19fc00987e90fd628245f58d1f037e150c6d78cbe806f003c03d8d228057003c691802b05b202d40f28d250c9e15541c6402b9a1e00ac29086c08057003c6918555089e2822011c00f1a4634943278555071a079405980b480330c9c3d8400f8032008c08d8b8905fa145c00785a28047282451886e3171200646878beb20a2002200cc1310dc64ec426082fd0012046c03587131fa5003e086811113d100360888cd6800f191c01d802b001e001c0068023003200dc6d68d8d1b220a1c072864903f6092c2ba884d065e083ca548733057100de324864b043e159c6ff81391ce500660158019000e003c0068f191de23b14787857500323c4c033857b0eed00ae003800d00321924323802b03f6074ca8e824b10b200dc020803d1e323b146ea8f0f00fa200c1f68f2106ea3c4a01ec0410056074c42c80370c9207ec125951d000e0034323803d0456087c76e8dcf1da63ba440183ed06ea3b5a01ec00d0056547402081d310b200dc32481fb0496001c3238dad1b1a35dc6d0807d10060fb46dc83751b4900ae00386470076008e01580231b12087c74d4023844a008a015c0191b2a3a8410d8ec4801f001c00c86490c8e16f42d08db91e423ba410f803a800f0064324869d0c8e1a6c00385bd0b420a846dc8f21001e00ac75d8279044a2902015c0190c921a7434d81d10205003e324824b03f600647908ebb049a3c0a003c6490c8e003c0fd80071b12009635187510011001e3238649001e07f419781fb005600942ba800d00ca163c2e18007071600f47ba4007817200640068b8f0aea1924310861d0c8e164c2e1838b0776125c0038f811ede3afc033814f01e1001e31e828b001208947568d651d56))))) (q (q (q (ReplayFast.packedGroup 6 0x101c0c7823b0d8605540cccfe9146a54ba060c07f026200dc15e80c10c4e18bc53f81912a5e425451a85928323514c51e40c1857a0afc7018313011209c40c280c123de06647a640c180fe0c4c0448271030a003c0a3826f026200dc24b84bf0246351466a8d510f1e32b203fc19103360bf418981910d6e06743cf83a100fe170c060419d832209c41d080e48337017c1ad82710111064601b81c2802f00bc00b417d8aaa203a0bac11b0eda45120b9c5ed011105860f786e30b620dac93b816103de1b8c1b585530f7e499a0b6c58b0b22019a0b0c6e303de0dac0b0903082c74bec97a84d923cd0586938839d24e5055e7b88c5f1a91054e10f8008829f0c54a0a413d8c6e1dc209bc0770ddd04d633a94d503ca054a097c0310ddd001e00386768253001c3af4103800e0752080c0070f6d03f6003898481f7001c54f40f1800e1542068c00701a103be0038e6881cb001c2d34027800e009a069c0072a71033e00381008173001c61940b3800e0b02057c00701f902660038eae8127001c29a4089800e1dd2042c0071ac501fe003827480f3001c3504067800e18ea029c9bf25ee26e2018c053006217fc17f80788063019c018843d00a607f4261851703f6003c03f8085110a4f7c04486c1206e04fc93f4089a3f6476426c91f6810b0b0c1ac8a511086140491d9213094a2c0203fc0670062014c0fe84c32351014e0338031087a10a4518807f00a61204007810903f6145c0428a4311ca40dc93f813f23f502162aa80130fd61cec2a384a3097602cc3d988ff17c1014e518807f00ce00c421e8429092e014c00786c10112344492b807b0aaa19e43d9844f1315014e0298031076e01fc033843d086e0212044c00f0d06458404484e72332003c273868311ca1cc2044c5470e121fd40098d36810b003c24b8a311f92021404481710132004c04987eb0e76151a04cc51703f6290c4728c712509024e00784e707a102262a784e51262005a042c68303f600140a4941b09ce1ba2029c06700fe07ec0188ab5076e28c421e843700a6013423f863509ca0212029c06700fe07ec0298109001e1a0c033807f03f600c455a8a31087a02e48b08fc901120f443ee8d1c811b0b7c1e640858b4207ec28b86c1250605f4920407f8062021403f804f216e0edc4754085a0c60edc7f2407f800e00c421f8079086e216c43685e927ca28c4033843d071607e446587fb03a222aca7083b70fae11ec42e8e8b0a2e4f7c6df80c91422180c1fa807f11ca31c459890a5027e490a03fc517054e1b045984079a7ca00c42d783b708f610c48314067806210f423383dd0716019c03c84c3076e0bfc2d7807f02ce025c04285a120ea4bf4983910b06a6034a042c54f010a165c725407f85fe01fa042c5950fc101fe28b86c1243e202498c407980f23bec84c40678bda5064188806708f618c483e807f012e24f4422834313be284203fc06700f3215c42e4067806201e421e80670d82025c18885ed0a2e1b1c286907d10c20d0c50893df11b5019e018843d010a1b040b18031087a28c403c8497076e0c442f69419087e10dc436899f29c241f403f846707ba0e2c00780b90a2e019c405828107860d0c0469109218e41cc97d845f01a5019e04287d9006210f45188079092e0edc2f69419087e10dc436899f29c201fc04a80af1a6603e404985a10cbe019a049d0a323aa04cc9204085806210f45188079092e0edc2f6941900fe10a423f800f0172145c2288463010a239404683c308020254699854f0b422462042c5170aaa004c3f986f70d824a0c8b790a30a5604bc5c88d87236901fe3ac847f0a2e1144315863500fe155436090a322de04e4920407f8a2e02e400785ed11ca02341e184010ef216640b8817280f3001c018843d146217b4a0c843f086e21b4125857d0a961afc0058a0d021211ec1db8e910cb2510c8c1817103ca03e431482e905f6363c06482830fee01e44728c71269a1c0c97582b7214900c601885ed1dc650642018095010a0eec26184bf077a267c05785bd0a961afc69980f901260c440f1809900fe0a94314833e80ff16f435f80f90212079403f40bf970228045dd8bde80ff05c403f40998a2e1b0446d4093800e00c404285ed08060eec26183bd0b7a002c25f83950d7209d2042d3e5006217b4201809506465064771899f015e0212046c4dd0f4a1e8c3f687b1002627e469b408590ba130c6b783bd019a032c20284230052021423f83ad002d021600384790fb2046412480ed010a0bfc1888cef0fae0cf46a780a509aa0c840ce83e0810b001c1ad920f0b16235a033c31110da41f417a82fb0686545489b4031800e03bc07280bf0a7200c49f285e9271e35bc06680cb0052019c6c7808508fe18c44c28e8b06720bfa042c1e5021201fe5118079810a004a033c5e910b64f4c139857f013100c607780e50a7200c403f8d6f077a03342cf85bd03f602241228ab50d923e3a018c0ef01ca02fc29c83fb07fa1a4434b8031077a167c033842700f207f40fd8089011a024c436882d0d9253bc0ab40899f92003c34180b907a2290c0e28d4480cf001c32f80791f9214e423f8eaf00ce013404480b92712033a018c0e5006103be07785e9124903be003925101de118400f80e5017e0e2c07883fb06c20ef42de85750cbe0bdc10a81d901f6) (ReplayFast.packedGroup 6 0x2b60058a84814b002c590409f80162a5a040c00b15b101ee0058a5680ef002c66a405380163932011c00b1685007639a8d3c80272cec1588c3a8017007403b800f003a01ec011832b03ca002c330812f00261fac39d86a70fda18fc2f0844c8047014c49d800b1432004c3f5873b00f600742aa8661016a0a9ca0d81e50045014e029893b00261fac39d807b001600742aa8661016a079435381230047008c930845480a7193c00987e926a201ec005801d0aaa02d415390bd03ca05f44668adb00a626ea03dc09f00261fac040807b0e7608bc5e9409f801601ec42a8c9c810301ec00e800b10aa0a9c30c893b00261fac39d88550c7e02a404f81e50bc21aba011c09f03ca1782005c01d014a17a405687150102506406b882b087a4e3c00580230012198400987eb0e321a8c07b82ad0bf63c14a97842110d903de9fe8b4503d60972056c6610aaa0074005807700261a8c05285c10fd61cec2f482a701ae02b47f281e505b60424003847c81af002c052801d0cc2035c05a803116c2216c03b80511196170445540d78046002c9fe80090c7e035c00987eb0e761abc309868116824fdc5d140d78c1e1a249fe8a271dee335a005c0a500460074054800b026e0a9c3308cd7144e1cb435140a58cc21a8c00987eb0e76007404f81e5004619d46024023804615546f987eb0e76002403d80a505b607ac4a340a581ee029400e81090eda2d8406b40f78046029400e855500f604949e687cd016a102c5b040d78d16155433f80d70039008e00e802305b2027c0f280a50aaa37cc3f5873b0cfe178406bc09f03ca01ec4f1816e8047029403d814f0d16008c06b829315e22f7206bc5551be61fac3a3873b2a3e0b3451080f7139d008e00e807b014a15546f987f50e1a1fac3a3873b02a2008c00e900301ae2f4a0a7c01d00f602942aa8df30fd61cec31f814f02a20f940074023804605a460c4151937a008c4f8414f8c9e19fc2aa8a6d1be61fac3a3863f1dee28844e789bd2036292c121904308d6173418340a5814a007404f81e50aaa01eca578df30fd61cec327867f0bc20542052c01d0152003c0568555001201ec0528e6127ca10f41e1814f09f6142ca9783bb092e307c7d98b1e814b0074054807b001e02b40528555003a198451994ae814b0f3c0528bd282a31b34536414f8aaa37cc3f587a302fa194491a4137902a035a07ec7db08fd007609b801d17ea03f400e85551be61fac39d866114361a8c08694d4824737cc70987ea81fb048c07e81370aaa007403d8bf51be61fac3a3873b295e04d45e04123801204dc2aa8df30fd61cec00e81231732534c59a4137803a351a07ec66103fa00746a380fd062a004c3f587470e7600745cc86f5024700745fa40f7851e52e205ac66101ee02d207ec01d186d008e33a81e5004503de2f480311ecd035e01886610dc6155403b85c105fe4482056c661006204da011c023013d007600e85e300f643bc004406796ba019a00ec01d195e193c00e85530f5e329c2a1830300f5007600e807b00261fac39d80ad0e9219d200ec07b01ee07bc00e80ad00261fac06b893b01fa29842ee832481fb003c276897881ef155400987eb0f7a3dc45ff40d78bda025c06b92512809035e04b83150bda04242cd81e523d600cca02401d80261fac3c8801d0dc6003c0f3893b27d21ef42aa80ad17a22f5c2ee80d7249a2caa060c2cf0cf500760568031003a01ec00987eb0e8e1cec09a93e90f7a155406b80c10b3604445e840c180261fac9f48555015a007403d87470e7604d43de80d701810076018876d00f6004c3f5859b03de007405640c183de2982056c89500261fac3de855513863dc459e40ab8c6203f2052c4e90dd5028e4c589ac80ff4f4c139847b0ce23bfa034d40f0bb1016e0348691062601fc13c95150d1e092c197823b06b6134402d8287294a07dc1a594990d8608242af407f80d20c4c03f82bd00d200dc04b8261014606442198407014a51249ef83db025a0f82052c4070a1a072400780ad0a32136c9f7957b07b2135420284ff014a134c287835100ba14a4025829102a22fc203fc69123d6538c0c2406986b60c4c197807f018202ac01080f700d21b8c09193ef2291048e07b83130d222114463818881ef0c4c136826b030901a626a805d049608ec144942f01ee136ca29840500d2159207bc031012e392c895871c818301fc01b824b05ae0cf417182e503ee099411d84d1288e028c36194991fd214340e580f7065e4f5478f84050b3e157c14688fd160e3f545bd407f83ca02a403f80c100420cf417181f704761b0c0b885b71e3d03061c5869109b60f6421184d5019a38b41a8850f2812363c051876909a101fe01b844509fe1c1429b86750e121fd417e8013124100de01b8815015201fc0e1867d080e063c060826d00be08ec36183290331030601b84cf102901fe01b80a9102a17ac098807f1ed6027c84d839a80ff00dc7018a3b102a053c1368154806f0304782819b00fe00dc70187430342048c0ce819e83431adc1898100833f066c03f813101823c140cf87430d6e34042cf84fb006e1ebc18c8d45071e11046518cd5164e38844068d55212633fa0cfc0c11e0a066c03f8e03033a0ef403f419d883a110c436419b80fe03047828e032a5e110c21d886c82ab017c78286b70626)) (q (ReplayFast.packedGroup 6 0xae475e927907e227f201dc1b100ee00c411b85d50fa61c1c87582592206086401d40458aa6119c1188233008a43ac88791110096093402e8353053e440c3b3958b039a500c2f780ed0a3e444c20a8299091e04ac38840458aa6119c128824f24f249ec931804500ba0d4cac581cd053e1d9ca0185ef01da036494088d30a3e4a1206cc03108ce12fc4ac851d025649f49429197091e0362050c077055a00c411b80d7048606c40b882230a8a3e9c0ac81490ade4a1c31a857f08fe07cc050892b0046094488a415980ee00c43fd82b725da073416483d502b2071a15bd32f00ee00c415b83d5268a0ae40ac83df158e4d2215cc0770062071a15bc0770062033405d80cb12824b341de8ac71206056488a824f03a90ab6121820f0b82002415680c521210ad6222823b266e0ab6139820080eb01dc1aa89ed00ea13320b4c00b0012276c0d840d78b421a8c005800902d204ba03dc07b03ae035a155c4bf09550a3606493b284c70da444f4205840a0c22124d17302d501de3518077025e082c6e8820084831a34384802329a604ba115c31b0cfe1a34384870b0f7508360a88517267103a69d8867112a216e4115820d12b2138c1d886b5133a0d3c189824101d2100405d899f1add09065ca8029136e4eec526422b8b724ec4113c6710961088618991c2841b0d6c318867108f507e667781d1226d074e98291e909b24bfa00dc01b22a506962ef8c3c83230884106414f815a074c0a782a703ad060e32286a282e747cc8188133231d05ae29d84a70a3d0496901817c823b108c26d410d825e09740ec83330d4503de0f986830c820f1c9b58190806b12fc85b81d1006903ae0eb812e81070794003821b023a090411b81f30105022635b80eb01120c44476839b0446394a044c00701d600dc07b811d023617ac1ed808881ef090c2e0820f01d617ac11181711f560222075c0f70b7a16840758173044605c47d540eb8b42090c0058007045603aa07bc00b045e002412180070ca61a8a075c541004652ac35140cf800e02de0e1812f1fea0802053c4f50e360da423b40498a8207e430b401b9fa60a3c8aa4007800e029c3b6400782121adca7f83131c0600dc0c180490a7a03a413180b70d22530c9f793c90042006c04e8439053a001c88e40b782121adc18994ff016a0bf4075804982120c4c0c180490176069428f404982120c4c0c180b7014e53fc06793df214e00dc29981a5219e09249e4801b013a4e3c00581b10d4601240888124819f0c4ca7f86b705fa0d6c05a40b78626060c9ef8890816b0d3c03c80e704e205aa053c0a702120434a7f805f0c0200dc9f340a7851a02dc35b853d01ee2544084847f0c62003c06780a729fe0c4c74e83f90306256ca7d40a7814e142c05a40cf9146033c7fc812d2041033e084828f02721af205bc28d02120b9445786b70a7a03dc4a88029016e032c067958b1e0a089a146c28d035200a2146c109090214cc07b886505561af4146813b20310aae09c812d1fde04ec7f8410d92a2089a07bc1090f0102d607b810d01690aa6143800881072c8c04141918322302c10042a7801607bc351426d84da1042045c08b0d9e474c09990a0854b254425e420f851200220a8c20f02a213f40aa41c589ce13ac0e242a387160dca14fc38b06ed0a6e1c5838285330e2c1c04297876a1b8a14ac3790dc50a4e1bd86e285230e5c371428f87261b8a146c3a50dc50a2e1cf86e2851316ac37142878b621b8a141c3a30dc50a061c886e284f70eac3714279875e1b8a13ac4a90dc509ce1be86e284db1284371426b8cae1412132c30f14e5098624c8260830f13a40c3426383464672130c4ef12f9082e274800e8413191413041a189e206820fcc68b295507ce00784ed038501d601886e30bd215cc1bf8075224105a67ea81b082474864338923280c7018c3714005800a048c0d8800b02d2082a0cec3bf076505a67ea819c80af186c371405580621b8c0d8805502d22fc40fc84a100ae1ec444c800e80af177434081c90d5d015604b831500ae03dc5c881f306362d944af82ad101a1d1c02a4057862a1774321805702a207940eb81c989ce003a09ac73b0e8e04d20d9c5430bba1a04104818f039206cc0f381ed0cae13c428182dd1b560b340eb877f0bea17cc084804726d207a418f86db08ba116c216864c8017002c6a240bf801602fa053c00b014d020e005808281d7002c075426180161f7212ec00b0b8d096e005898e8493002c26b414980160522120c00b0481091600583628487002c6a5423b8016248211bc00b167d08be005911a8457002c68842298016199a113c00b0e2d088e0058c708443002c1ab421b80165092108c00b1951083e0059386841b002c489420b801622b2104c00b11e108060058d0283f3002c5ef41f7801633b20f9c00b170107b60058bb483cf002c61841d9801631020eac00b161d074e0058b688397002c64141c9801630520e3c00b195907160058c988387002c51241b380162d620d8c00b1aa106860058aaa833f002c562419d8016218a0cdc00b15f106660058b468323002c69b418f801631120bec00b1aad05be0058cb082d3002c60341558016341a0a8c00b1a75053e0058bc8826f002c576412f8016300a092c00b17a9048e00588e081ef002c5d440d78016299205ac00b1451) (q (ReplayFast.packedGroup 6 0x167c0338075010201ac2d28077010615ac31485250d3215cc0b8885503ca01ec77f81e1183e341467e8973038217c40ba408396ea2e9c5bf88cd102100e6088832700710206002859f0b9201d442a8067098e144c03b808116fe2d5c5d385d116990206002859f0b92125c0f7807b1a0a32ec33f811112e21564794407b80f630646e88bb280f71c8c66b85d117a501de6658cf1186e2e644eb8d4680eb0014033859f00ea01ac32d85c90a4a130c34b828700ee33c461b8d470ba22fd203bc17b000901d6002859f041e130c482406b9a9a30ec67b85d117f5019e033806b10a9019e0338cc500d700142cf865d002a148c34b84c3050e083c69591851a61019e6758b9100cb37445f840558af2024a029c0c520d501368339265044a4b3a023cb49051e074a022c0050bfe1112017c4fd0a022e0a012c6350c6218ac00f8025004e2e5412a402588c6224408c804d04aa11148d4880a803f001426089510d6614ec27d815f003e003c0b582490352120442e847b02121f64028804d08a2283440583c3110a091c012802f133626b418d8998805f13b426e87ab0e022d340a6896707e5009601283cb005b00240f78bf4804b028c012831b137900964bd81ef1391008e5f38004803f0014260800b800a1acc1ae895b02d5001600f80050016008c054822880471a8c3228025001d007e011800f0422007a012c20102fa071c22c850b00f5007e0be801f025e08040c19146803f0014005807703e613ac00f80a503aa04dc12280810cae142c56493a9059a07949f0401f825e13ac0f9800b00ee1a8c02981e51592071a005c17d003e04bc0e380230636007c117800b0c820804a56800e803f001411486a3003e04bc012858d02f90096002810d000a07b4166818f00ee307c01880250016066c0f882d504ea1ce43cd8491001d0096005800500ee017401286a3003e04bc016802f006204d43d8880d008a011c60f818f03ce1d5414982730a0619cc7d7852b0a5a0c7409d82910cca415436e4047804a007c016802f0bda01dc005864100a90116012801f005a00bc2f680770016190402a80050392079a017c02d025e1a8c117802f054e01d2017c02d001601dc35180250c8200bc002801f062a06c40d9822f025e067c022822a805f002c0e585e3000a00b40978025003e0c54351800b0c82307c0aa81cb03ee13c4115402d82fa019c0978025003e0c543518005005a09744cb883d101900b6011800f025e0c6c01680670d460b34012801f062a086c0058641005e1a440d8822f00ca150c27581cb0cae116438f402f805e00b40978025003e0c5435180770016190404c822f04560644275806b008e072a017c02d00ce002c3208451001e01ec0e3402d825e009400f86a3000a01dc018858d183e09cc121802f0059011e18d804680cf003c2858200805b009400f80970bda0c548f581ff0fbe00b40dc402f8cbe001401782d105fe21fa029c6750e724d44166831b116a027c32b804a808f014c32b805d05260a54023804b80964ea2029cde30097142c0074047901a204c39d87470e1a19d4a6a87c9061653640f4804702160a140c680e0804b04bc012817d0386003c6b88200804b04bc002825c804700140ec401f83fa00160078005000e080400f86a3006e05f428580b6803f008c029801f009606c4351806703ca34b40124067800a1adc00382db0e721d1409782cd040a097a029c6a3040200140be850b019d012e0e384eb0bce1a0c002800704121a8a016c5ed012a45a2002c009005a00142f485eb04b6086c2ed86a30c8a0902002c02d0bb60014351825b00cd01160d080ac800b00b403b8691003e012c04c80310d4601140028956809701dc00781510a2e012c01885ed0b8616b401281fb2505012e007815108a245842ed8088805b012c0299161045e00b4042808308a2003c0a88089838a01ec0a7406780ce03aa042c00f02a2145c79f4083805a014c00f80770132003c0a88517100a019c936402d8096014c1179161001e05440e2814f005a114403dd36d0361019e1538008805b003c28b81510a1a014c025822f001e07140a7817d22c2002c00f865f00ee06c40028543078e00b403d806701ed01ee03b82cb207e09ac05f81f6805b197c016854d010a0474686407584b6075a029c01f1c5a456c0f2804b003e38b411d8445099a087484b800f018a0714029807a80e741c497c828f2605012e03b8031099a087412a800f172a1fdc0a8820d26560a3c84e404583e616b40b4401f82e2035c00f8089009601dc01882430446003c02981b100ee0f5c0a88045023e0f0c092404580a60112025c2430b82083c03a82b4807709cc419401f80ee0ab400f859f0b66090c00f80d700ee0ab42cf822302e200c411b83d700e615bc2a4804a803f088c0b882ad00ee090c1eb80d70076007c01886b7097e1e040268bd8803f01dc0188237009601dc018801f023e027405d84da8077028401d8077055a00c406b856900e60aac072808280e7090c3fd8077055a00c411b83d70097003c022c1b107b2054428b81c526863e8c8dd83c702dd00ee03b82ad0062090c0d885450076066405281d502ba003a01dc24300ee035c0d8854501420ab4018823707ae01142ea87cf0fa61cac38385870076012c351807304ad012e03b81b104860ab4018823704a6) (ReplayFast.packedGroup 6 0x6a40eb406180c233dc0428d4c80c305c427d93172606018405092f10be20bbc8d9848f19f9028611293150142028c34b80b08147028c058c163023d028609280a081471a6415080a30162365c0fc42258b3e06960b18120820f0a345fc40f5820e41ac07a92f2820f099c0cb906880f701ec0d281070419088e0b4853a844309e4134906a820f0a3c08341a584ce03d482f407ba0ba4b7c0cb92e08003000403d4077800201da035c00100d501560008054805700040d2400580560012009c0010025005600a8004843b000442140418082001210dc49b0009037e00080de84330a94002421180021252107c3c5000908361a6800482cb00040b2420980022c02102c0012245041e0838004811f023c00242018bae00120ffc0010fdd07f600085fa83ef00045b541f380022e320f8c00115bd07b60008af683d30004a5f41e7923a00120f1ca0b000907664e8800483af26c400241d5800227d20e9c0010c2907360008c2c8397000461441c98bfe00120e3cec10009071687980048387416c00241b9800220da0dbc0010ad906ce00088f883633bac00241a180023b6a0cfc001124d066e000892c833308fc0024193800253320c8d4b30009063e6468004831b00043f0418b80021e1a0c1c61f000905f600093b482f71724002417580020c5a0b9c4c5000905be2c1800482d719b400241698d6600120b1c65d0009057e32d800482bb130c0024159800229ba0aac001183105460008c12829f00044e7414d80020cb20a4c001186d051e00082c6828300045aa413f800230f209dc001186904de0008c3a826b16d400241318b720012097c001058504962dd8004824719c400241218a46001208fc51b000904760008c2e82330004621410d800230e2085c66b000903f6337800481f3130400240f780022eca076d143161103ae0008b6281d3142c27e8d3881cf00142cf823f050d039601b89f081c300dc4f340d9806e27aa06bc001183d033e3dc8530817f1c6c01e829681770d7400240b7803a07bc74140b1800202c205ac01d007a48d2021c4b1000a0004837921b027e04e47e6930d22ae130c07c87cb1ad6516c05a879d25de49ac8838167297e4b541128042816b41bc08d921b0272455a056cacd0009019e00080c500ce41d2052c005092e018c2cf8671024631e41479216814700040fd83590bf60b0c92f40a184e6341203ac00116ad017e000834116ad00de0008c19006e2dd202dc0f317a501460008b04806f1db466b8fc117a5001e000876d00e9000600282fd006e01443b68009000a000401b80510236017c9d88497000e114c050813110aa11c46e887990dfe016c0a08bf1036e26f202dc03700a204840ad4007800a014401b811b014204c40288cc5006e046c89c81b713e1000602d805f022200140038a13000a017c003800900a200dc08d93b1014a092c1888f17076e455c7e9915522a61d9400080a3229607bc67840a3800a00dc028811b01461ad41a394830022087c8a840a5801200dc028811b00be07ec24e914a800f00140048051006e046c9d884c7000e0282051c0050012243c01b805102361db4050409f807a11d2023c047001d02769349267051e40b2049c6550cae33da042c5031a61016e0288cba806f001402d80512762021401b84c6810b001402d808506261ad4049834e80b7001402d809d06261ad41a4834f053a0b140738a1080b7001404e83130d6a016c05a8a10813307ec0c9809911b5027600286b506260d241a7829d27be051c18c805f14260d6c04f82c5014609bc138809c8147458c002409f800a1ad41898349069e4f7c50981470632017c15f80e703f602760c48109118200b40c94085800a1ad41898349069e0a7404f808503460b147318220810b001418986b506920d3c14e809f2729017e0428b67000a027402f8a13173102760288b75174200145bf93b1092e017c098836f08a6177c340805110aa368a02fc00505fa0014028805f02364ec4263800722a60274050c0c51fa502760428051149101fe139915480bf001402893b1098e021401b807f00be024e40084b0810b00149d88085000a028404e809f06261ad41e48b9901262b5a050c005013a027c1898051031627847e48b7f000a04c45c8805110aa1ad417e89cd174d027e00286b500b602ca04ec005013a027c509800502622e440288b7d16e6269c0878b9c813f027404f8b99196a001204fc00916fe03145cf800500a24ec42638007023609cc7eb409d800a014404e813117222dfc5ba89a9021e2e9a04ec2a9000a01449d884c7000e2dfc25a8b7508a600f45858ba08127002400293b1018a0a1c62881fb207219c48164083a11e0fe4222403f807e3a6203fc005276219c40414051800a020c9d88671098612c400293b1010619c402880e90dce00149d880830ce2130c1ad895100a203a435a85bf088a34246854051800a4ec40418671098612c400293b108f2020c07480930986254435a85bf088a01fc0f1805081330d642808a5080a3014407e4097a32a05cc13d82812065024e00280931e2d025614084d48127001418993b10986254435a867101d20d6c04984b30889024e00293b10986089a023c04702c502269bb84b0810b020c338835a81073c5c002408183de1c8a03acb631619019e002859f00ce1a5c00a4067800a)))) (q (q (ReplayFast.packedGroup 6 0x1c40b180e71faa013c0918173018a40e2027c00102d214ec27d888527520b9c1728655047a4922026c07115d5011e01b84f7008e19fc342861317c248145a84047807e06d401b84f70012011c0df81ef0eba1c8c0d08334808f06d427b8ba7169a53643ae947316fd00fe5cc8d471f822fd200dc21b018a3f4200ac23501ad00460008255024601ba003c00104aa048c1de4001800e04245268001002205cc2588533000e04240f393df008e272c0c0876c800f00040f1801102e600542df801b06b6001c16980ff02da2432003c0110002079c0048015000e006c2b3811b02e60d6c0b4831500f2516c52284b10a660154a2e803f04ee0814026401b802205cc00d4015800e00040f3801102e605a41ad8e410236006a003c0090002079c008817302d204bc027800703b20054a148eff0e9e15c474984b10bd21ffc10b404f825e079c00881730aa607ec062902d036e07bc4ee89c5007a4b4200ac12f002205cc8a8801300fe0822003c01102e604bc0f9905900c24b42000c001000e004407580a4800f001c000c04f06b60004029806709622e5403580730b16005434c89a280e7058c013406b82c601aa033c053009e00043038a4d00e6019c004407386b6058c008810b026a02e425880a5013a1114059821c80a7014c027800102c604c403993df024e0bd2039c00102620054008815d009e1a640b1945d00e60b4c17a405380a6013c1ad8001146a558c10a807680a7013c0b18053035a0bc41ad9563004d014e000858f00a501de0b182f100d706b40134053877a13e2027c001009e04c41de8001009e144c0b2819302fa112c02981a703463cbc04c800e80a700440a6818b042a3bca027c4b100871d4c5ca814c8067035c0cd89ee80030044000855300a60574019804311f635ac5264043806607840b180530022057442a8001092e013c1db835b008601ac73f9217202647c490c80c30aba0d4c6c9815b149a059c057945b21b20fb43e086df28ce1dac1af809b054501ae0088053000205740b18033009e0edc021835b03c201ac8d791ad02b629340b380af28b6021c864406b80a60004019801102ba058c02783b700860d6c0f0813302b62934439906b02ce02bca2d80871f71013e7f087fd02662afc83a4033a7be01ac0b180530002154c004835b00ee04ac05e81a703d200cc0558e93009e02e40c0403380ee04ac0648053002205741ad816301a2085c0198464809f058c0a38e9305e6013c429407782c600042a9835b020a03ea039c6990fca2e12035c053000f00440ae800680a700042a980530b7e13e2029c011098e0d6c3a98b95005205340eb40018002021403b8053023235340e082732431014e000808500ee014c1398073026d014e03b80850a060004982820301110006042807700a600440ae885500d624ec092801102ba02845d38cd71aa6000435d81e50bbe16a2050c0a102aa04fc2f888108143140c00884970ba2070429687b10f222f4c6f38b4c810b01dc0298d31010a09cc0b880b0810b2e44008815d024a18b400a81e51a4101de6758d0519ee035c0e080770be233f203bc09301ae47d45ee40539a56014c008815d00ed014e029810d1a7201ce0e080730011014e042805302b2035c062827320d5014e28b80850142014c5498289018a16fc83a405384e6140c0298aa48143487c0e08ce504e64c12042c01119ee2e5c694813b1a7e275c0e08cc902ba2ab4039c0c52025018614792d2807f00440b980a5018a3fac839905920d60cc424780d6802302b40508085007e004403081a5024a07ec0048073018e49a4243848318c6038c93640c798a21f8a042c011025d004e0098008807f00fc0af817b026205dc08f403f807e0282039c01103f604bc2e9820924a900fe0088163024204942cf80ad025e010c01f8073010a03d496c408582c6047c34780ad051a0212039c01103f60184097852714a249a40399254807f058c09081250196033408f868f02ca03c40eb4011802205940b1811f002207c406681210142049434c868f0d2e031c7bb80d30205004600881e9018e09540c6829d05e206440954011818e004401f92d302a641aa01fc0c7002202b403080a101b6052c0d4803f090633dc0838008807f4c1498d907325f64b641a98acb01ba00fa0a5c0a101b606cc0a541a9815a031c19d414b82c60484050812501b6047c34c868f0d2e031c3da814b1eee040a050c0ad0141051e41d8e93024a1f7a063c0c7028e07a40f88f36828f06a40b1811f0d321a5c09080ad028e07e20d4c163024202b40d440c782c602b408f812100c21a5c34c80c703530a8409880a0818f074c13f827d03d207c40638d97008604c4110417782d202820a3c1250141041e008830505da1604744403f8b020a6ca92907325f61b6410f803e81eb4c6409281fb03e6270c936408583b6021428e40db826205ea058cfc52611028607a806080e7120c104406180c205ec098807280c301849898203051a041c0a393170012089c96180a1023206a498585cf1aa50286030931304060a340a38107262e3cf40508009044e4b0c0218f3b016206a49858fc5119a173c1128163262a047c06d869707f6329a06dc0db02ee049400e4227854248f20d4c4211da102c60309313020e4c5c09b80a38be204fa050c203051a22ec3fb8839010b) (q (ReplayFast.packedGroup 6 0x5240f780148023000400d8155004612bc42a800b004e004401581510152053c08780d6804f000400d8155004612bc42a81d50015008e08e801b8036009c0118ceb00022154032401b801200040b480270022058c0cc871b005e04bc014802d15d62f7402681eb08a611cc01e8bf5003617a40948572805b53540278d5c8053000438d8029219a00b2017c163033200ba018c4f7036a00e2017c0c5004e1c6c008802f006203cc18d8fc1066606f40ee883f13fe288411c80548063009c38d8bdd17fe00c434585dd0e462fd40f28fe48063082c005402f80021c6c0149003005b35e40054029818a1c6c07994d5037a1d0439d86fd0dda1d740a180a70dc2016464082af00a9009e00080110c8a03940138bd306365354199939718ea4134352800e804f0004004802580d22c5c0f58fe717a5008e00880230002148442a8011095e0c9c4eb875d03424eb2011c0010382016a00fc001172621540628039028a033c07286fd0852512c3b080671dc631d200bc287013d00460008cd71a0a127c60280d5001d002e0fa86110c26375a003c0e50003001c0028163000205740b781830392011c25382230a22120431c846308c20fa428f8249017a032417d8847006a002444280b70115001e000815d08f6001c0058109000200c4002818303921144318800f0d06005c0088b9109ce00bc5a68b91003e1904357880d174e2e7c001807a803f2e740a085d116f9004600f801117e1007e2738dab0d0600b45914017800a176c0764011a9aa4e5c16686450d06073c3528a7d18fa324c5998c90801700040ae8480800f002c0038000801700140b1800102ba05bc01881830a2223cc4a78639090236fc0a682fb0fb2085a000c01f00520044000800b002e1ce43cd800502c605bc24b800f0362145c69c806b01d2124401181fb14a24a0c145903680470d54022401f8002007a00bc16303621c942a3810906fe0112005c163000206c4008800b002e007e0b181b101d6018a00bc851062a356442f8189088e024400b93c8801700a40b1800103622fc45c882cd1a7200140b7800f0022042423c87250e721e6c031806f000a058c0b784970362002c0598444801700cc02b80e90cae00ec108400180e611ec011801108c601cc2cf80250a2e107428f9533001602f40f4801f008207ec00081f313862212012c023002201cc002853b088a009c2f683ff0049009e0088073000a14ec5ca86350c62058c0138029172219142228023001e05d403c8d0b0bb6037a011c01100e6003c0148005004614ec5f88d3900d6010c038831b0239008e23180050a2e107428f81ab2a66002c05e8e8b127a084c0e89063004501ae0148bf1172234e432280d715220c6ca6b8b1b06660c5463e8ce909d6177c11540578372021c62381cb039a0a1c6f740298a4201b4039800f0a2e00a402b807f01d601aa03fc52101d2140406b8be1170606ec501406ba4724904141922a80af125c21480a509ce148401981ff033e1164322826d00ae2bd42e281cc805301b4039852100d600a4052808328a2106c0b1835507ea3cbc0c281fb043a1a4c03f80ef1add01fe03f809681070214041847e810b4f7c0528073000a11848e380850c46024a014c06b0a4200a4041847f172a53ea041c115011900a6290806b172a0014290806b001e01b428b851901060c5434f8073011e0294014847f0c6a15ac049c1fb043a025a047c0050a4201ac00785170a32020c0bf808e8107020c03c408f8a4201ac8478401088902365ca93c880d701ac036408580e60d541ec406b80e601aa036c06d001e148428b8009018a407c84e81c101d2035a038c51701d241ec98f81972639011e00280f90a7d001603880770339000e002859f0be217dc2ba867f174202340928009027e00740f78049000602145ff4003800a02342f8867f0b3e2e84004813f0aea049400e8049167a07bc03b8003011e0b6c39f86e502ae1ebc01880b3008e2882047c005011a17c45d08009027e15d4092801d03de04e439e8bfe809318cc39081390091023600480c50be202341398cfc811b0014039908d0be209d467e40859fce52c439e822d056606bc5404005810a00140468009051215d406280b5210902160048005051202342f8857519a2233408880c50e36023c0f282db010a3f7c3a081290dda029c653408f80120314144903903d63a4459e40058be2023c0028ba0811f02342ba8fb6800b023c00280a3011a21542ba8fc5038212bc00c83270d52359a00cc1c1095e0064777408f811a002405185f10aea00746688163119a06640f781111f8a166c0e084af0eba1ec477786a92759023610c80a30be215d467e8fc50ba22ffa044c49f163d01ee04986aa800301ec0004087811a0002042c20f000101fe170800080ef05ac000407382460002038c0fd000101be1e9809509a501ae1de801080d305540388b1680cf055458b8071066d01460628fdb1fa21c6c02840618e3609d4070405383822e42027c071168a07b400081f700e2014c597804f043603140b4887d055e0acc13a8055162e03e4047801304e6423202ac6570636205c1668dd102221e1427480f311821be440681af02861ab49d48195083201a2029c5d103d9013e03881f31c3e1ce49a8804f165e257c0f6404f800207cc70f873926a20c6c06394b103f6) (ReplayFast.packedGroup 5 0x32008c00f00e603ac62b9140801b0314018400380062d1400a801b000600240fe81eb0002003c2cf800d1a8e0b6c011873f018a323a001c009004e000c2ba80290056003c011859f00e6004438d802c8023003c03980230aea0ac404480c5002100ae0148027003600540f98111001e04bc0fd8015018e0b6c0e3873b00f900a60148027000600540888001001e01cc09780230aea00ac0f2871b018a0144850883128525322015c001001e01cc09780230e36031402890352852232c6e4884e8053006c0a440278012005401380010de20052013c00102aa000c32a8ee717a500860008c748037000400d802124b6000400d8155004e000c00a8655001207bc77385a5004219fc3668a1c8043002400280010036055401380030caa00542d281ef1dce00a400380b317a2077c2fe831907860082014c001003605540138003002a19540f78ee70cfe00042d2815500922b8a013c01b0002335a00dc01502220054004802b0b4a07bc2cd85410c8a006c013849f005e05e42b1868706ce0dc423482db0e72341432a80c1005100be00a852f001100ae0f78448804f006c2d281ef0b361504013856306ce0dc430682db0e821bb44ba847108ae3414014c80d0f8e000c35585850b0e105402e8207027a0a62013c7c30f8a1bb4384920a803716942a0803d0f0500560048015001e00a409a8b9e802b006c013801500462e6200ac01500062e9a00ac575005603148508e51002a41e2016c0c5041a06cc850402b801e00a400081250e362dd2014cb99004f00045d38b75004e000c5cf820b00022dd4007807300ee080401e859f20aa2e82013cba7001e01dc0398015004e08040008b75007a003c039859f00522e4411184fb0d6220343de8e5f174100a60008b7504c22dfa013c001174e2d345ba80750cfe003c2cf85530b7e2e7c32a898323ea2d9c0c78052804b04c40074023824a003a00dc073001d00460b890a0801f000400d8011001e0444084876d00460c546ac8025209a00040aa864504562f4a012c0012919008e00080090022006c0078111004a055200dc001001e0034008401580be2e9a007cba700be0004008800f10aa2e445d38b75095e2dfc249812d181d003e0078b7f15ae2e9c03a8009285a195c3ad93510095003e5d38b7f00022dd432b804b093e00444068791001e058c0cc8b6709ea098a007c001101a1db43d18791030e003a008c001002200245d38b7500ea19fc5a68015018a1c6c00d81b513522dfc132820b0135006e37d94d8802b2e9c03a816303322e442e88b7e8023000400d801102c605540b480f70386003a008c0010036055401180090022))) (q (ReplayFast.packedGroup 4 0xc09b802b0222070400f40059276001400a8111002e006c0028011000e00546a3802714b60082013c029004e327a014c58d17e9009e1ee83690f5e1452010c00f001201cc00280c703f604bc38d925e8037082c0024017801200140088015001e167c01e81170ef601cc00b8031017610a400d4017801e167c00b8e5b14390016014800f0022005400481ef0b3e001c0628633004e0c540028161086600bc010400180023312018c00110a900160028001020100be00280b2805b00040aa402b8002333a013c001162d00760008bce8023000400880d9000e0054004800d1435004600280010022003c0398015001214fc21480e5001e167c01e81170ef6006e06280be8023000442a80090002039400080150eda005a003c01502920024007859f01ee3f5409f40038036000c00381488007001c01380150006006c50d8575062a05c400e802b0022351a015c0050a1e02ca008c7af00224054014c00119950046322822b17e9001e00080070006008c2ba871b172600440e2923514710046000802300c1001e0008009001e01cc0018023002a03140088509038a046c7ed8111000d00460008023000600a408d80070eda0042014c023001e01cc0548762804f000400d80150012059c0138037022600fa013c00102ce00dc011800d8e36) (q (ReplayFast.packedGroup 2 0x13d46524001800600340188cf70002001c0048d29000200c400a8081154d001e0048503002a00640034001805a00042e8801c801b000c6a64009804600160088005001e04d4039859f002a002400180c5026e00ac38d800d143e14240e28013025e0832008c005001e04d40018d31000a003c09a80150012) (ReplayFast.packedGroup 0 0x1401280030056000c67b800500120004001849f002a04440c787af0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37349 : (runProg 6 (evenMask 217) (s37349,get4 s37349 0) p37349).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4109 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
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
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5875 := (m.poolC false [3] [57, 60] 1 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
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
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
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
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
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
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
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
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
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
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 54] [57] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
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
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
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
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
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
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h56 h64 h68 h76 h80 h84 h90 h91 h93 h98 h99 h107 h109 h110 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s37349 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3876,(R Z6765 u68 68),(R u1 Z4 1)⟩,⟨(R Z915 u90 90),(R Z5027 u107 107),(R (R Z7413 u28 28) u80 80),(R Z915 u90 90)⟩,⟨(R (R Z1975 u98 98) u110 110),(R (R (R Z5583 u93 93) u117 117) u127 127),(R (R Z1975 u98 98) u110 110),(R (R Z1975 u98 98) u110 110)⟩,⟨(R (R Z2874 u117 117) u120 120),Z6120,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨Z247,(R (R Z4243 u56 56) u120 120),(R (R Z6859 u68 68) u98 98),Z247⟩,⟨Z1128,(R (R Z5144 u84 84) u117 117),Z7563,Z1128⟩,⟨(R (R Z2188 u98 98) u110 110),(R (R (R Z5722 u56 56) u107 107) u120 120),(R (R Z2188 u98 98) u110 110),(R (R Z2188 u98 98) u110 110)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R (R Z6312 u28 28) u80 80),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u65 Z424 65),Z4491,Z6990,(R u65 Z424 65)⟩,⟨Z1458,Z5256,(R (R Z7749 u28 28) u99 99),Z1458⟩,⟨Z2404,(R (R (R Z5813 u107 107) u117 117) u127 127),Z2404,Z2404⟩,⟨Z3443,Z6484,Z3443,Z3443⟩⟩,⟨⟨(R (R Z700 u80 80) u110 110),(R (R Z4912 u84 84) u107 107),(R Z7197 u80 80),(R (R Z700 u80 80) u110 110)⟩,⟨Z1787,(R (R Z5388 u90 90) u107 107),Z1787,Z1787⟩,⟨Z2632,(R Z5964 u68 68),Z2632,Z2632⟩,⟨Z3665,(R Z6650 u99 99),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4068 u93 93),(R (R Z6790 u68 68) u80 80),(R u65 Z24 65)⟩,⟨Z977,(R (R (R Z5051 u56 56) u117 117) u120 120),(R (R Z7451 u28 28) u80 80),Z977⟩,⟨(R u71 Z2018 71),(R Z5623 u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2951 121),Z6172,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z298,(R Z4291 u90 90),(R Z6880 u68 68),Z298⟩,⟨(R u71 Z1167 71),(R (R (R (R Z5169 u56 56) u84 84) u109 109) u120 120),(R Z7593 u28 28),(R u71 Z1167 71)⟩,⟨Z2247,Z5741,Z2247,Z2247⟩,⟨(R u126 (R Z3210 u110 110) 126),Z6358,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨Z493,(R Z4594 u107 107),(R Z7045 u98 98),Z493⟩,⟨(R Z1574 u27 27),(R Z5283 u107 107),(R (R Z7798 u98 98) u99 99),(R Z1574 u27 27)⟩,⟨Z2454,(R (R (R Z5834 u109 109) u117 117) u127 127),Z2454,Z2454⟩,⟨Z3519,Z6526,Z3519,Z3519⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4943 u90 90) u107 107),Z7223,(R u71 Z742 71)⟩,⟨Z1829,(R (R (R (R Z5412 u56 56) u90 90) u117 117) u120 120),Z1829,Z1829⟩,⟨Z2668,(R (R Z5998 u68 68) u98 98),Z2668,Z2668⟩,⟨Z3733,Z6702,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4111 u56 56) u120 120),(R (R Z6810 u68 68) u98 98),(R u1 Z40 1)⟩,⟨Z1049,(R (R (R Z5070 u56 56) u84 84) u120 120),(R Z7486 u80 80),Z1049⟩,⟨Z2071,(R (R Z5650 u56 56) u120 120),Z2071,Z2071⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6208 u99 99),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4382 u93 93),Z6897,(R u71 Z326 71)⟩,⟨(R Z1229 u84 84),(R (R (R Z5190 u56 56) u84 84) u120 120),(R (R Z7645 u28 28) u99 99),(R Z1229 u84 84)⟩,⟨Z2280,(R Z5766 u109 109),Z2280,Z2280⟩,⟨Z3321,Z6400,Z3321,Z3321⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R (R Z4648 u109 109) u127 127),(R Z7078 u80 80),(R (R u12 Z569 12) u28 28)⟩,⟨Z1643,(R (R Z5309 u117 117) u127 127),Z7837,Z1643⟩,⟨(R u57 Z2509 57),(R (R (R Z5857 u56 56) u117 117) u120 120),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3569,(R Z6562 u28 28),Z3569,Z3569⟩⟩,⟨⟨(R u12 Z777 12),Z4979,(R Z7269 u98 98),(R u12 Z777 12)⟩,⟨(R (R Z1869 u68 68) u99 99),(R Z5535 u93 93),(R (R Z1869 u68 68) u99 99),(R (R Z1869 u68 68) u99 99)⟩,⟨(R (R Z2717 u84 84) u120 120),Z6030,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3780,(R Z6727 u68 68),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4180 u56 56) u84 84) u120 120),(R Z6835 u68 68),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1105,(R (R (R Z5111 u84 84) u93 93) u117 117),Z7520,Z1105⟩,⟨(R u121 Z2117 121),(R (R Z5690 u56 56) u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3071,Z6260,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z342 7),(R Z4416 u93 93),Z6948,(R u7 Z342 7)⟩,⟨(R u91 Z1370 91),(R Z5224 u93 93),(R Z7708 u98 98),(R u91 Z1370 91)⟩,⟨Z2319,(R (R Z5794 u107 107) u109 109),Z2319,Z2319⟩,⟨Z3378,Z6434,Z3378,Z3378⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R (R (R Z4711 u56 56) u117 117) u120 120),(R Z7149 u98 98),(R (R Z649 u93 93) u109 109)⟩,⟨(R u65 Z1704 65),(R (R Z5365 u90 90) u109 109),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2582,Z5890,Z2582,Z2582⟩,⟨Z3618,(R Z6610 u98 98),Z3618,Z3618⟩⟩,⟨⟨(R u65 Z856 65),(R Z5008 u117 117),(R Z7322 u28 28),(R u65 Z856 65)⟩,⟨Z1926,(R (R (R Z5558 u93 93) u107 107) u127 127),Z1926,Z1926⟩,⟨(R u62 Z2781 62),(R Z6074 u99 99),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3837,(R Z6748 u68 68),Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3880,(R Z6775 u68 68),(R u1 Z11 1)⟩,⟨(R Z938 u27 27),(R (R (R Z5033 u56 56) u109 109) u120 120),(R Z7421 u80 80),(R Z938 u27 27)⟩,⟨(R u7 Z1984 7),(R Z5589 u107 107),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2938 57),(R Z6130 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z270,(R (R Z4258 u90 90) u93 93),(R (R Z6863 u68 68) u99 99),Z270⟩,⟨(R u7 Z1137 7),(R Z5150 u84 84),(R Z7568 u28 28),(R u7 Z1137 7)⟩,⟨Z2200,(R (R Z5728 u109 109) u117 117),Z2200,Z2200⟩,⟨(R u62 Z3182 62),(R (R Z6324 u80 80) u99 99),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z440,(R Z4523 u109 109),(R Z6998 u28 28),Z440⟩,⟨(R Z1469 u30 30),Z5262,(R (R Z7753 u28 28) u99 99),(R Z1469 u30 30)⟩,⟨Z2412,(R Z5817 u109 109),Z2412,Z2412⟩,⟨Z3458,(R Z6494 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R (R (R Z4918 u56 56) u84 84) u120 120),Z7202,(R (R Z704 u80 80) u110 110)⟩,⟨Z1791,(R (R (R (R Z5394 u56 56) u90 90) u109 109) u120 120),Z1791,Z1791⟩,⟨Z2640,(R Z5974 u68 68),Z2640,Z2640⟩,⟨Z3690,Z6664,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4079,(R Z6794 u68 68),(R u65 Z28 65)⟩,⟨Z986,(R Z5056 u127 127),(R (R Z7464 u80 80) u98 98),Z986⟩,⟨Z2030,Z5632,Z2030,Z2030⟩,⟨(R u121 Z2955 121),Z6180,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z311 7),(R (R (R Z4304 u56 56) u90 90) u120 120),Z6885,(R u7 Z311 7)⟩,⟨(R u71 Z1174 71),(R (R (R Z5175 u56 56) u84 84) u120 120),(R Z7608 u98 98),(R u71 Z1174 71)⟩,⟨(R u12 Z2251 12),(R Z5748 u117 117),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3231,Z6368,Z3231,Z3231⟩⟩,⟨⟨(R u91 Z531 91),(R (R (R Z4611 u56 56) u107 107) u120 120),Z7050,(R u91 Z531 91)⟩,⟨(R u91 Z1584 91),(R (R (R Z5289 u56 56) u109 109) u120 120),(R Z7810 u98 98),(R u91 Z1584 91)⟩,⟨Z2463,Z5838,Z2463,Z2463⟩,⟨Z3530,(R Z6536 u28 28),Z3530,Z3530⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4949 u56 56) u90 90) u120 120),(R Z7240 u98 98),(R u71 Z749 71)⟩,⟨Z1833,(R (R Z5417 u90 90) u127 127),Z1833,Z1833⟩,⟨Z2675,(R Z6006 u68 68),Z2675,Z2675⟩,⟨Z3739,Z6710,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4123 u84 84),(R Z6815 u68 68),(R u1 Z44 1)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5076 u84 84) u90 90),Z7492,(R (R Z1075 u93 93) u117 117)⟩,⟨(R Z2079 u120 120),(R Z5655 u109 109),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6218,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4391 u93 93) u109 109),(R Z6907 u28 28),(R u71 Z330 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5195 u90 90),(R Z7672 u99 99),(R (R Z1234 u84 84) u120 120)⟩,⟨(R (R Z2291 u76 76) u107 107),Z5774,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3328,(R Z6409 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z605,(R (R Z4663 u56 56) u120 120),Z7084,Z605⟩,⟨(R Z1655 u80 80),(R (R Z5329 u90 90) u93 93),Z7848,(R Z1655 u80 80)⟩,⟨(R u121 Z2541 121),(R (R (R Z5863 u56 56) u117 117) u120 120),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3593,(R Z6574 u99 99),Z3593,Z3593⟩⟩,⟨⟨(R u1 Z817 1),Z4985,(R Z7274 u99 99),(R u1 Z817 1)⟩,⟨Z1885,(R Z5540 u93 93),Z1885,Z1885⟩,⟨Z2729,Z6040,Z2729,Z2729⟩,⟨Z3787,(R Z6732 u68 68),Z3787,Z3787⟩⟩⟩,⟨⟨⟨Z160,(R Z4191 u90 90),(R (R (R Z6840 u28 28) u68 68) u98 98),Z160⟩,⟨Z1112,(R (R Z5118 u84 84) u107 107),(R (R Z7524 u28 28) u99 99),Z1112⟩,⟨Z2138,(R (R (R Z5702 u56 56) u117 117) u120 120),Z2138,Z2138⟩,⟨(R (R Z3097 u28 28) u64 64),Z6276,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z364 71),Z4448,Z6957,(R u71 Z364 71)⟩,⟨(R u91 Z1376 91),(R (R Z5231 u93 93) u117 117),Z7727,(R u91 Z1376 91)⟩,⟨(R u62 Z2354 62),(R (R Z5798 u107 107) u117 117),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3385,Z6442,Z3385,Z3385⟩⟩,⟨⟨Z653,(R (R Z4723 u56 56) u120 120),(R Z7156 u99 99),Z653⟩,⟨Z1723,(R Z5371 u90 90),Z1723,Z1723⟩,⟨Z2599,Z5906,Z2599,Z2599⟩,⟨Z3633,(R Z6618 u98 98),Z3633,Z3633⟩⟩,⟨⟨Z873,(R Z5013 u109 109),(R (R Z7355 u28 28) u99 99),Z873⟩,⟨Z1931,(R (R (R Z5562 u93 93) u109 109) u117 117),Z1931,Z1931⟩,⟨(R u126 Z2815 126),Z6092,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3858,(R Z6753 u68 68),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3885,(R (R Z6782 u68 68) u80 80),(R u1 Z16 1)⟩,⟨(R u91 Z954 91),Z5037,(R Z7440 u80 80),(R u91 Z954 91)⟩,⟨(R u7 Z1992 7),Z5598,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2943 57),(R Z6140 u98 98),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z290,(R Z4264 u90 90),(R (R Z6867 u68 68) u99 99),Z290⟩,⟨(R u7 Z1145 7),(R (R Z5158 u84 84) u107 107),(R Z7581 u99 99),(R u7 Z1145 7)⟩,⟨Z2210,Z5732,Z2210,Z2210⟩,⟨(R u126 Z3197 126),(R Z6336 u80 80),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u12 Z456 12),(R (R Z4543 u56 56) u120 120),(R Z7021 u99 99),(R u12 Z456 12)⟩,⟨(R u126 Z1541 126),(R Z5267 u127 127),(R Z7761 u28 28),(R u126 Z1541 126)⟩,⟨Z2418,(R Z5821 u109 109),Z2418,Z2418⟩,⟨Z3498,(R Z6504 u98 98),Z3498,Z3498⟩⟩,⟨⟨(R u7 Z713 7),Z4927,Z7211,(R u7 Z713 7)⟩,⟨Z1821,(R (R (R Z5400 u56 56) u90 90) u120 120),Z1821,Z1821⟩,⟨Z2648,(R Z5982 u68 68),Z2648,Z2648⟩,⟨Z3708,Z6682,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4084,(R (R Z6798 u68 68) u98 98),(R u65 Z32 65)⟩,⟨Z1023,(R Z5062 u84 84),(R (R Z7469 u80 80) u99 99),Z1023⟩,⟨(R Z2053 u56 56),Z5636,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2959 121),Z6190,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4311 u90 90) u127 127),Z6889,(R u7 Z317 7)⟩,⟨Z1193,(R Z5181 u84 84),(R Z7615 u99 99),Z1193⟩,⟨Z2256,(R Z5752 u127 127),Z2256,Z2256⟩,⟨(R Z3235 u64 64),Z6380,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u12 Z550 12),(R Z4624 u109 109),(R Z7061 u99 99),(R u12 Z550 12)⟩,⟨Z1614,Z5296,(R Z7822 u99 99),Z1614⟩,⟨(R Z2480 u64 64),(R (R Z5844 u56 56) u120 120),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3546,(R Z6546 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u12 Z765 12),(R Z4968 u93 93),(R Z7252 u28 28),(R u12 Z765 12)⟩,⟨Z1837,(R (R Z5517 u93 93) u117 117),Z1837,Z1837⟩,⟨Z2682,(R Z6014 u68 68),Z2682,Z2682⟩,⟨Z3759,(R Z6715 u68 68),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4140 u84 84),(R (R Z6822 u68 68) u99 99),(R u65 Z69 65)⟩,⟨Z1082,(R (R Z5081 u84 84) u90 90),Z7508,Z1082⟩,⟨Z2083,Z5665,Z2083,Z2083⟩,⟨(R u57 Z3020 57),Z6228,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z334,(R Z4400 u93 93),(R Z6925 u99 99),Z334⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5200 u90 90) u109 109),(R (R Z7689 u28 28) u98 98),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2297,(R (R (R Z5783 u56 56) u117 117) u120 120),Z2297,Z2297⟩,⟨Z3351,Z6416,Z3351,Z3351⟩⟩,⟨⟨Z615,(R Z4690 u127 127),(R Z7118 u28 28),Z615⟩,⟨Z1659,(R (R (R Z5339 u90 90) u93 93) u127 127),Z1659,Z1659⟩,⟨(R Z2556 u117 117),(R (R (R Z5869 u56 56) u117 117) u120 120),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3608,Z6584,Z3608,Z3608⟩⟩,⟨⟨(R u65 Z840 65),(R Z4990 u127 127),Z7288,(R u65 Z840 65)⟩,⟨Z1895,(R (R Z5547 u93 93) u117 117),Z1895,Z1895⟩,⟨Z2738,Z6052,Z2738,Z2738⟩,⟨Z3806,(R Z6737 u68 68),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4215,(R (R Z6844 u28 28) u68 68),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1118,(R (R (R Z5124 u56 56) u84 84) u120 120),(R (R Z7539 u98 98) u99 99),Z1118⟩,⟨Z2159,Z5712,Z2159,Z2159⟩,⟨Z3117,(R Z6296 u80 80),Z3117,Z3117⟩⟩,⟨⟨(R u1 Z392 1),Z4461,(R Z6974 u98 98),(R u1 Z392 1)⟩,⟨(R u91 Z1388 91),(R Z5239 u109 109),(R Z7737 u28 28),(R u91 Z1388 91)⟩,⟨(R u62 Z2362 62),(R (R (R Z5804 u56 56) u107 107) u120 120),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3425,Z6450,Z3425,Z3425⟩⟩,⟨⟨Z663,(R (R (R Z4728 u56 56) u120 120) u127 127),(R Z7180 u98 98),Z663⟩,⟨Z1732,(R Z5375 u90 90),Z1732,Z1732⟩,⟨(R Z2611 u98 98),Z5934,(R Z2611 u98 98),(R Z2611 u98 98)⟩,⟨Z3644,(R Z6628 u98 98),Z3644,Z3644⟩⟩,⟨⟨Z882,(R (R Z5018 u56 56) u120 120),(R (R Z7401 u28 28) u80 80),Z882⟩,⟨Z1942,(R (R (R Z5569 u56 56) u93 93) u120 120),Z1942,Z1942⟩,⟨Z2836,Z6102,Z2836,Z2836⟩,⟨Z3862,(R (R Z6757 u68 68) u99 99),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4055,(R (R (R Z6786 u68 68) u80 80) u99 99),(R u65 Z20 65)⟩,⟨Z971,(R Z5041 u127 127),(R (R (R Z7446 u28 28) u80 80) u99 99),Z971⟩,⟨(R u7 Z1997 7),(R (R Z5614 u56 56) u120 120),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2947 57),Z6154,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z294,(R (R Z4278 u90 90) u107 107),(R Z6875 u68 68),Z294⟩,⟨(R u71 Z1158 71),(R (R (R Z5164 u84 84) u107 107) u127 127),(R (R Z7589 u28 28) u98 98),(R u71 Z1158 71)⟩,⟨Z2243,Z5736,Z2243,Z2243⟩,⟨(R u126 Z3203 126),(R Z6348 u80 80),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4582,Z7039,(R (R Z487 u76 76) u90 90)⟩,⟨Z1553,Z5275,(R Z7766 u28 28),Z1553⟩,⟨(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R Z5828 u109 109) u117 117),(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127)⟩,⟨Z3505,Z6514,Z3505,Z3505⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4938 u90 90) u93 93),Z7216,(R u7 Z720 7)⟩,⟨Z1825,(R (R (R Z5405 u56 56) u90 90) u120 120),Z1825,Z1825⟩,⟨(R Z2663 u99 99),(R (R Z5990 u28 28) u68 68),(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3715,Z6694,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4098,(R Z6804 u68 68),(R u1 Z36 1)⟩,⟨Z1038,(R Z5066 u84 84),(R Z7480 u80 80),Z1038⟩,⟨Z2058,(R Z5642 u127 127),Z2058,Z2058⟩,⟨(R u121 Z2963 121),Z6200,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4375 u93 93),(R Z6893 u98 98),(R u71 Z321 71)⟩,⟨(R Z1206 u56 56),(R (R Z5186 u84 84) u127 127),Z7630,(R Z1206 u56 56)⟩,⟨(R u12 Z2260 12),(R (R Z5757 u107 107) u117 117),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R (R Z3315 u120 120) u127 127),Z6392,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u12 Z557 12),(R (R (R Z4637 u56 56) u109 109) u120 120),(R (R Z7072 u28 28) u80 80),(R u12 Z557 12)⟩,⟨Z1633,(R Z5302 u127 127),(R Z7827 u99 99),Z1633⟩,⟨(R (R Z2502 u80 80) u110 110),(R (R (R Z5851 u56 56) u120 120) u127 127),(R (R Z2502 u80 80) u110 110),(R (R Z2502 u80 80) u110 110)⟩,⟨Z3563,(R Z6554 u28 28),Z3563,Z3563⟩⟩,⟨⟨Z773,(R Z4974 u93 93),Z7261,Z773⟩,⟨(R (R Z1865 u98 98) u99 99),(R (R Z5524 u93 93) u109 109),(R (R Z1865 u98 98) u99 99),(R (R Z1865 u98 98) u99 99)⟩,⟨Z2700,(R Z6022 u68 68),Z2700,Z2700⟩,⟨Z3764,(R (R Z6721 u28 28) u68 68),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4171 u84 84),(R (R Z6829 u28 28) u68 68),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1100 u30 30),(R (R (R Z5087 u84 84) u90 90) u127 127),(R Z7515 u99 99),(R Z1100 u30 30)⟩,⟨(R u57 Z2095 57),(R (R (R Z5677 u56 56) u107 107) u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3032 57),Z6244,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4408 u93 93) u117 117),(R (R Z6936 u28 28) u80 80),(R u7 Z338 7)⟩,⟨(R Z1312 u28 28),(R Z5206 u90 90),(R Z7694 u28 28),(R Z1312 u28 28)⟩,⟨Z2310,(R (R Z5789 u107 107) u109 109),Z2310,Z2310⟩,⟨Z3359,(R Z6424 u99 99),Z3359,Z3359⟩⟩,⟨⟨Z623,Z4704,(R Z7134 u28 28),Z623⟩,⟨(R u1 Z1674 1),(R Z5350 u90 90),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2572,(R Z5874 u68 68),Z2572,Z2572⟩,⟨Z3613,Z6600,Z3613,Z3613⟩⟩,⟨⟨(R u65 Z849 65),(R Z5003 u107 107),(R Z7293 u80 80),(R u65 Z849 65)⟩,⟨(R (R Z1922 u109 109) u117 117),(R (R (R Z5551 u93 93) u107 107) u109 109),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨Z2745,(R Z6062 u28 28),Z2745,Z2745⟩,⟨Z3825,(R Z6743 u68 68),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4228,(R Z6852 u68 68),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1124,(R (R Z5139 u84 84) u107 107),(R Z7545 u98 98),Z1124⟩,⟨Z2166,(R Z5716 u127 127),Z2166,Z2166⟩,⟨Z3121,(R Z6306 u80 80),Z3121,Z3121⟩⟩,⟨⟨(R u65 Z415 65),(R Z4478 u107 107),Z6978,(R u65 Z415 65)⟩,⟨(R u91 Z1392 91),Z5245,(R (R Z7744 u28 28) u98 98),(R u91 Z1392 91)⟩,⟨(R u62 Z2368 62),(R Z5809 u107 107),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3433,(R Z6464 u98 98),Z3433,Z3433⟩⟩,⟨⟨Z683,(R (R Z4907 u84 84) u93 93),(R (R Z7192 u28 28) u80 80),Z683⟩,⟨Z1767,(R (R (R Z5382 u90 90) u107 107) u109 109),Z1767,Z1767⟩,⟨Z2620,(R Z5956 u68 68),Z2620,Z2620⟩,⟨Z3651,(R Z6638 u99 99),Z3651,Z3651⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5022 u107 107),(R Z7407 u80 80),(R (R Z911 u84 84) u90 90)⟩,⟨Z1966,(R (R Z5577 u93 93) u117 117),Z1966,Z1966⟩,⟨(R Z2848 u56 56),(R Z6110 u80 80),(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3868,(R Z6761 u68 68),Z3868,Z3868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3877,(R Z6767 u68 68),(R u1 Z5 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5028 u107 107) u127 127),(R (R Z7416 u80 80) u99 99),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R Z1976 u98 98) u110 110),(R (R (R Z5584 u56 56) u93 93) u120 120),(R (R Z1976 u98 98) u110 110),(R (R Z1976 u98 98) u110 110)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6124,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z267,Z4248,(R (R Z6860 u68 68) u98 98),Z267⟩,⟨Z1129,(R (R (R Z5145 u56 56) u84 84) u120 120),Z7564,Z1129⟩,⟨Z2194,(R Z5723 u107 107),Z2194,Z2194⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6316 u80 80),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4502 u56 56) u120 120),Z6991,(R u65 Z427 65)⟩,⟨Z1459,Z5258,(R (R Z7750 u28 28) u99 99),Z1459⟩,⟨Z2407,(R (R (R Z5814 u56 56) u107 107) u120 120),Z2407,Z2407⟩,⟨Z3446,Z6486,Z3446,Z3446⟩⟩,⟨⟨(R (R Z701 u80 80) u110 110),(R (R Z4913 u84 84) u109 109),(R Z7198 u80 80),(R (R Z701 u80 80) u110 110)⟩,⟨Z1788,(R (R (R Z5389 u90 90) u107 107) u127 127),Z1788,Z1788⟩,⟨Z2633,(R Z5968 u68 68),Z2633,Z2633⟩,⟨Z3666,(R Z6652 u99 99),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4072,(R (R Z6791 u68 68) u80 80),(R u65 Z25 65)⟩,⟨Z980,(R (R Z5053 u117 117) u127 127),(R Z7457 u80 80),Z980⟩,⟨(R u71 Z2019 71),(R (R Z5624 u107 107) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2952 121),(R Z6174 u80 80),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4294 u90 90),(R Z6881 u68 68),(R u7 Z304 7)⟩,⟨(R u71 Z1169 71),(R (R (R Z5171 u84 84) u109 109) u127 127),(R Z7594 u28 28),(R u71 Z1169 71)⟩,⟨Z2248,(R Z5742 u127 127),Z2248,Z2248⟩,⟨Z3228,Z6360,Z3228,Z3228⟩⟩,⟨⟨(R u12 Z497 12),(R Z4595 u107 107),(R Z7046 u99 99),(R u12 Z497 12)⟩,⟨Z1577,(R Z5285 u109 109),(R (R Z7799 u98 98) u99 99),Z1577⟩,⟨Z2456,(R (R (R Z5835 u56 56) u109 109) u120 120),Z2456,Z2456⟩,⟨Z3521,Z6528,Z3521,Z3521⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4944 u90 90) u109 109),Z7224,(R u71 Z745 71)⟩,⟨Z1830,(R (R (R Z5414 u90 90) u117 117) u127 127),Z1830,Z1830⟩,⟨Z2669,(R (R Z6000 u68 68) u98 98),Z2669,Z2669⟩,⟨Z3735,Z6705,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4112 u56 56) u120 120),(R (R Z6811 u68 68) u99 99),(R u1 Z41 1)⟩,⟨(R Z1072 u117 117),(R Z5071 u84 84),(R Z7487 u80 80),(R Z1072 u117 117)⟩,⟨Z2074,(R (R (R Z5651 u56 56) u120 120) u127 127),Z2074,Z2074⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6212,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4383 u93 93),Z6898,(R u71 Z327 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R (R (R Z5191 u56 56) u84 84) u120 120) u127 127),(R Z7648 u28 28),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2282,Z5768,Z2282,Z2282⟩,⟨Z3322,Z6404,Z3322,Z3322⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),Z4650,(R Z7079 u80 80),(R (R u12 Z570 12) u28 28)⟩,⟨Z1650,(R (R Z5310 u56 56) u120 120),Z7841,Z1650⟩,⟨(R u57 Z2512 57),(R (R Z5859 u117 117) u127 127),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3570,(R Z6568 u28 28),Z3570,Z3570⟩⟩,⟨⟨Z782,Z4980,(R Z7270 u98 98),Z782⟩,⟨Z1871,(R Z5537 u93 93),Z1871,Z1871⟩,⟨(R (R Z2718 u84 84) u120 120),Z6032,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3782,(R Z6728 u68 68),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),(R Z4184 u84 84),(R Z6836 u68 68),(R u12 Z156 12)⟩,⟨Z1106,(R (R (R (R Z5112 u56 56) u84 84) u93 93) u120 120),Z7521,Z1106⟩,⟨(R u121 Z2119 121),Z5691,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3092 u64 64),(R Z6264 u98 98),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4418 u93 93) u127 127),Z6953,(R u7 Z343 7)⟩,⟨(R u91 Z1372 91),(R Z5225 u93 93),(R Z7714 u99 99),(R u91 Z1372 91)⟩,⟨Z2320,(R (R (R Z5795 u107 107) u109 109) u127 127),Z2320,Z2320⟩,⟨Z3380,Z6436,Z3380,Z3380⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R (R (R Z4712 u56 56) u117 117) u120 120),(R Z7153 u99 99),(R (R Z650 u93 93) u109 109)⟩,⟨(R (R Z1706 u98 98) u99 99),(R Z5366 u90 90),(R (R Z1706 u98 98) u99 99),(R (R Z1706 u98 98) u99 99)⟩,⟨Z2584,Z5898,Z2584,Z2584⟩,⟨Z3619,(R Z6612 u98 98),Z3619,Z3619⟩⟩,⟨⟨Z859,(R (R Z5009 u56 56) u120 120),(R Z7325 u99 99),Z859⟩,⟨Z1927,(R (R Z5559 u93 93) u109 109),Z1927,Z1927⟩,⟨(R u62 Z2789 62),(R Z6076 u99 99),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3839,(R (R Z6749 u68 68) u80 80),Z3839,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3881,(R Z6778 u68 68),(R u1 Z13 1)⟩,⟨Z940,(R Z5034 u109 109),(R (R Z7427 u80 80) u99 99),Z940⟩,⟨(R u7 Z1986 7),Z5591,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2939 57),(R Z6132 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z271,(R (R Z4259 u90 90) u93 93),(R (R Z6864 u68 68) u99 99),Z271⟩,⟨(R u7 Z1139 7),(R Z5151 u84 84),(R Z7571 u99 99),(R u7 Z1139 7)⟩,⟨Z2204,(R (R (R Z5729 u56 56) u109 109) u120 120),Z2204,Z2204⟩,⟨(R u62 Z3191 62),(R Z6328 u80 80),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u12 Z443 12),(R Z4524 u109 109),(R Z6999 u28 28),(R u12 Z443 12)⟩,⟨(R Z1470 u30 30),(R Z5264 u117 117),(R Z7755 u28 28),(R Z1470 u30 30)⟩,⟨Z2413,(R Z5818 u109 109),Z2413,Z2413⟩,⟨Z3469,Z6498,Z3469,Z3469⟩⟩,⟨⟨Z705,(R (R Z4920 u84 84) u127 127),Z7204,Z705⟩,⟨Z1818,(R (R Z5395 u90 90) u109 109),Z1818,Z1818⟩,⟨Z2643,(R Z5976 u68 68),Z2643,Z2643⟩,⟨Z3691,Z6666,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4081,(R Z6795 u68 68),(R u65 Z29 65)⟩,⟨Z989,(R (R Z5057 u84 84) u90 90),(R (R Z7465 u80 80) u98 98),Z989⟩,⟨Z2041,Z5633,Z2041,Z2041⟩,⟨(R u121 Z2956 121),Z6182,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4306 u90 90),(R Z6886 u80 80),(R u7 Z314 7)⟩,⟨(R u71 Z1175 71),(R Z5176 u84 84),(R Z7612 u99 99),(R u71 Z1175 71)⟩,⟨(R u12 Z2252 12),(R (R Z5749 u117 117) u127 127),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R Z3232 u64 64),(R Z6370 u98 98),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R (R Z4612 u56 56) u107 107) u120 120),Z7051,(R (R Z541 u76 76) u107 107)⟩,⟨(R u91 Z1585 91),(R (R Z5291 u109 109) u127 127),(R Z7812 u98 98),(R u91 Z1585 91)⟩,⟨(R Z2475 u64 64),(R (R Z5840 u56 56) u120 120),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3531,(R (R Z6538 u28 28) u98 98),Z3531,Z3531⟩⟩,⟨⟨(R u71 Z751 71),(R Z4950 u90 90),Z7244,(R u71 Z751 71)⟩,⟨Z1834,(R Z5510 u93 93),Z1834,Z1834⟩,⟨Z2676,(R Z6008 u68 68),Z2676,Z2676⟩,⟨Z3741,Z6712,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4124 u84 84),(R Z6816 u68 68),(R u1 Z45 1)⟩,⟨Z1076,(R (R Z5077 u84 84) u90 90),Z7497,Z1076⟩,⟨(R Z2080 u120 120),Z5656,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6220,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4392 u93 93) u109 109),(R Z6909 u98 98),(R u71 Z331 71)⟩,⟨Z1235,(R Z5197 u90 90),Z7674,Z1235⟩,⟨(R (R Z2292 u76 76) u107 107),(R (R Z5776 u56 56) u120 120),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3333,(R Z6410 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z606,(R (R Z4682 u56 56) u120 120),(R Z7085 u28 28),Z606⟩,⟨(R Z1656 u80 80),(R (R Z5334 u90 90) u93 93),Z7850,(R Z1656 u80 80)⟩,⟨(R u121 Z2542 121),(R (R Z5866 u56 56) u120 120),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3594,(R Z6576 u99 99),Z3594,Z3594⟩⟩,⟨⟨(R u1 Z823 1),Z4986,(R Z7275 u99 99),(R u1 Z823 1)⟩,⟨Z1888,(R (R Z5541 u93 93) u127 127),Z1888,Z1888⟩,⟨Z2731,(R Z6044 u80 80),Z2731,Z2731⟩,⟨Z3789,(R (R Z6733 u68 68) u80 80),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z4199 u93 93),(R (R (R Z6841 u28 28) u68 68) u99 99),(R u12 Z161 12)⟩,⟨Z1113,(R (R Z5119 u84 84) u109 109),(R Z7526 u28 28),Z1113⟩,⟨Z2143,(R (R Z5705 u56 56) u120 120),Z2143,Z2143⟩,⟨Z3114,Z6284,Z3114,Z3114⟩⟩,⟨⟨(R u71 Z370 71),Z4452,Z6958,(R u71 Z370 71)⟩,⟨(R u91 Z1378 91),(R (R (R Z5232 u56 56) u93 93) u120 120),Z7731,(R u91 Z1378 91)⟩,⟨(R u62 Z2356 62),(R (R (R Z5799 u56 56) u107 107) u120 120),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3386,Z6444,Z3386,Z3386⟩⟩,⟨⟨Z654,(R (R Z4724 u56 56) u120 120),Z7167,Z654⟩,⟨Z1724,(R (R Z5372 u90 90) u127 127),Z1724,Z1724⟩,⟨(R Z2607 u98 98),Z5918,(R Z2607 u98 98),(R Z2607 u98 98)⟩,⟨Z3635,(R Z6620 u98 98),Z3635,Z3635⟩⟩,⟨⟨Z875,Z5015,(R Z7359 u28 28),Z875⟩,⟨Z1935,(R (R (R (R Z5563 u56 56) u93 93) u109 109) u120 120),Z1935,Z1935⟩,⟨(R u126 Z2816 126),Z6094,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3859,(R (R Z6754 u28 28) u68 68),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3886,(R (R (R Z6783 u28 28) u68 68) u80 80),(R u1 Z17 1)⟩,⟨(R u91 Z958 91),(R Z5038 u117 117),(R Z7441 u80 80),(R u91 Z958 91)⟩,⟨(R u7 Z1993 7),(R (R Z5605 u56 56) u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2944 57),(R Z6144 u99 99),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z291,(R Z4266 u90 90),(R (R Z6868 u68 68) u99 99),Z291⟩,⟨(R u7 Z1146 7),(R (R Z5159 u84 84) u107 107),Z7584,(R u7 Z1146 7)⟩,⟨Z2212,Z5733,Z2212,Z2212⟩,⟨(R u126 Z3199 126),(R Z6340 u80 80),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z459,Z4548,Z7035,Z459⟩,⟨(R u126 Z1542 126),Z5271,(R Z7763 u28 28),(R u126 Z1542 126)⟩,⟨Z2425,(R (R Z5822 u109 109) u127 127),Z2425,Z2425⟩,⟨Z3500,(R Z6506 u99 99),Z3500,Z3500⟩⟩,⟨⟨(R u7 Z714 7),(R Z4929 u109 109),Z7212,(R u7 Z714 7)⟩,⟨Z1822,(R Z5401 u90 90),Z1822,Z1822⟩,⟨(R Z2660 u99 99),(R Z5984 u68 68),(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3710,Z6684,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4088 u107 107),(R (R Z6799 u68 68) u99 99),(R u65 Z33 65)⟩,⟨Z1030,(R Z5063 u84 84),(R (R Z7470 u80 80) u99 99),Z1030⟩,⟨(R Z2054 u56 56),(R Z5637 u127 127),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 Z2960 121),Z6192,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4312 u90 90) u127 127),Z6890,(R u71 Z318 71)⟩,⟨Z1199,(R (R Z5182 u84 84) u127 127),(R Z7617 u99 99),Z1199⟩,⟨(R u12 Z2257 12),(R (R Z5753 u107 107) u109 109),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R u126 Z3302 126),Z6384,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u12 Z551 12),(R Z4627 u109 109),(R Z7068 u80 80),(R u12 Z551 12)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5299 u117 117),(R Z7823 u99 99),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2485,(R Z5846 u127 127),Z2485,Z2485⟩,⟨Z3547,(R Z6548 u28 28),Z3547,Z3547⟩⟩,⟨⟨Z768,(R Z4969 u93 93),(R Z7253 u28 28),Z768⟩,⟨Z1838,(R (R (R Z5518 u56 56) u93 93) u120 120),Z1838,Z1838⟩,⟨Z2686,(R Z6016 u68 68),Z2686,Z2686⟩,⟨Z3760,(R (R Z6716 u68 68) u80 80),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),(R Z4142 u84 84),(R Z6825 u68 68),(R (R Z87 u68 68) u98 98)⟩,⟨Z1088,(R (R Z5082 u84 84) u90 90),Z7510,Z1088⟩,⟨(R u57 Z2086 57),(R (R Z5669 u56 56) u120 120),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3021 57),Z6232,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4402 u93 93),Z6926,(R u7 Z335 7)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5201 u90 90),(R (R Z7690 u28 28) u99 99),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2304,(R (R Z5785 u117 117) u127 127),Z2304,Z2304⟩,⟨Z3352,(R Z6418 u98 98),Z3352,Z3352⟩⟩,⟨⟨Z618,(R Z4692 u127 127),(R (R Z7129 u28 28) u98 98),Z618⟩,⟨(R u1 Z1663 1),(R Z5341 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2560,(R (R (R (R Z5870 u56 56) u117 117) u120 120) u127 127),Z2560,Z2560⟩,⟨Z3609,Z6592,Z3609,Z3609⟩⟩,⟨⟨(R u65 Z843 65),Z4991,Z7289,(R u65 Z843 65)⟩,⟨Z1897,(R (R (R Z5548 u56 56) u93 93) u120 120),Z1897,Z1897⟩,⟨Z2740,Z6056,Z2740,Z2740⟩,⟨Z3809,(R (R Z6738 u28 28) u68 68),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4218 u107 107),(R (R Z6845 u28 28) u68 68),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1119,(R Z5128 u84 84),(R Z7542 u98 98),Z1119⟩,⟨Z2160,(R Z5713 u117 117),Z2160,Z2160⟩,⟨Z3118,(R Z6298 u80 80),Z3118,Z3118⟩⟩,⟨⟨(R u1 Z398 1),(R Z4467 u127 127),(R Z6975 u99 99),(R u1 Z398 1)⟩,⟨(R u91 Z1389 91),Z5241,(R (R (R Z7741 u28 28) u98 98) u99 99),(R u91 Z1389 91)⟩,⟨(R u62 Z2364 62),(R Z5805 u107 107),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3427,Z6452,Z3427,Z3427⟩⟩,⟨⟨(R Z675 u30 30),(R Z4730 u127 127),Z7184,(R Z675 u30 30)⟩,⟨Z1734,(R Z5376 u90 90),Z1734,Z1734⟩,⟨(R Z2612 u98 98),Z5942,(R Z2612 u98 98),(R Z2612 u98 98)⟩,⟨Z3645,(R Z6632 u99 99),Z3645,Z3645⟩⟩,⟨⟨Z884,Z5019,(R (R Z7403 u80 80) u98 98),Z884⟩,⟨Z1953,(R (R Z5571 u93 93) u127 127),Z1953,Z1953⟩,⟨Z2839,Z6104,Z2839,Z2839⟩,⟨Z3863,(R Z6758 u68 68),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4058 u90 90),(R (R Z6787 u68 68) u80 80),(R u65 Z21 65)⟩,⟨Z973,(R (R Z5044 u56 56) u120 120),(R (R Z7448 u28 28) u80 80),Z973⟩,⟨(R u71 Z2007 71),(R Z5616 u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2948 57),Z6162,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z295,(R (R Z4279 u90 90) u107 107),(R Z6876 u68 68),Z295⟩,⟨(R u71 Z1161 71),(R (R Z5165 u84 84) u109 109),(R (R Z7590 u28 28) u99 99),(R u71 Z1161 71)⟩,⟨Z2244,(R Z5737 u127 127),Z2244,Z2244⟩,⟨(R u126 Z3204 126),Z6350,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z4589 u107 107) u109 109),Z7040,(R (R Z489 u76 76) u90 90)⟩,⟨Z1557,(R Z5278 u107 107),(R Z7767 u28 28),Z1557⟩,⟨(R (R Z2451 u109 109) u127 127),(R (R (R Z5829 u56 56) u109 109) u120 120),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3509,Z6516,Z3509,Z3509⟩⟩,⟨⟨(R u7 Z722 7),(R Z4939 u90 90),(R Z7217 u28 28),(R u7 Z722 7)⟩,⟨Z1826,(R Z5406 u90 90),Z1826,Z1826⟩,⟨(R Z2664 u99 99),(R (R Z5992 u28 28) u68 68),(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3716,Z6695,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4104,(R Z6807 u68 68),(R u1 Z37 1)⟩,⟨Z1044,(R Z5067 u84 84),(R Z7483 u80 80),Z1044⟩,⟨Z2061,(R (R Z5644 u56 56) u120 120),Z2061,Z2061⟩,⟨(R u121 Z2964 121),(R Z6202 u98 98),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4376 u93 93),(R Z6894 u99 99),(R u71 Z322 71)⟩,⟨(R Z1207 u56 56),(R (R (R (R Z5187 u56 56) u84 84) u117 117) u120 120),Z7631,(R Z1207 u56 56)⟩,⟨(R u12 Z2261 12),(R (R (R Z5758 u56 56) u107 107) u120 120),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3317,Z6394,Z3317,Z3317⟩⟩,⟨⟨(R u12 Z559 12),(R (R (R Z4640 u56 56) u109 109) u120 120),(R (R Z7074 u80 80) u98 98),(R u12 Z559 12)⟩,⟨Z1634,(R (R Z5304 u56 56) u120 120),(R Z7828 u99 99),Z1634⟩,⟨(R (R Z2503 u80 80) u110 110),(R Z5852 u127 127),(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,⟨Z3564,(R Z6555 u28 28),Z3564,Z3564⟩⟩,⟨⟨Z774,(R (R Z4975 u93 93) u117 117),(R (R Z7265 u98 98) u99 99),Z774⟩,⟨(R (R (R Z1866 u68 68) u98 98) u99 99),(R (R Z5528 u93 93) u117 117),(R (R (R Z1866 u68 68) u98 98) u99 99),(R (R (R Z1866 u68 68) u98 98) u99 99)⟩,⟨Z2706,(R Z6024 u68 68),Z2706,Z2706⟩,⟨Z3775,(R Z6722 u68 68),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4172 u84 84),(R Z6830 u68 68),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1101 u30 30),(R (R (R Z5107 u84 84) u93 93) u109 109),Z7516,(R Z1101 u30 30)⟩,⟨(R u57 Z2097 57),(R Z5678 u107 107),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z3046 121),Z6248,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4410 u56 56) u93 93) u120 120),(R (R Z6939 u80 80) u99 99),(R u7 Z339 7)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5207 u90 90) u127 127),(R Z7695 u28 28),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2313,(R (R Z5790 u107 107) u109 109),Z2313,Z2313⟩,⟨Z3372,Z6428,Z3372,Z3372⟩⟩,⟨⟨Z625,(R Z4706 u127 127),(R (R Z7145 u98 98) u99 99),Z625⟩,⟨(R u1 Z1677 1),(R (R (R Z5360 u56 56) u90 90) u120 120),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2576,(R Z5875 u68 68),Z2576,Z2576⟩,⟨Z3614,(R (R Z6602 u98 98) u99 99),Z3614,Z3614⟩⟩,⟨⟨(R u65 Z851 65),(R Z5004 u109 109),(R Z7296 u80 80),(R u65 Z851 65)⟩,⟨(R (R Z1923 u109 109) u117 117),(R (R Z5552 u93 93) u107 107),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨Z2772,Z6066,Z2772,Z2772⟩,⟨Z3830,(R Z6744 u68 68),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4230,(R Z6853 u68 68),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1125,(R (R Z5140 u84 84) u109 109),(R Z7551 u99 99),Z1125⟩,⟨(R (R Z2183 u98 98) u110 110),(R (R Z5717 u107 107) u109 109),(R (R Z2183 u98 98) u110 110),(R (R Z2183 u98 98) u110 110)⟩,⟨Z3123,(R Z6308 u80 80),Z3123,Z3123⟩⟩,⟨⟨(R u65 Z418 65),(R Z4482 u109 109),Z6980,(R u65 Z418 65)⟩,⟨(R u91 Z1393 91),(R Z5246 u127 127),(R (R Z7745 u28 28) u98 98),(R u91 Z1393 91)⟩,⟨Z2401,(R (R Z5810 u107 107) u127 127),Z2401,Z2401⟩,⟨Z3434,(R Z6468 u99 99),Z3434,Z3434⟩⟩,⟨⟨Z684,(R Z4908 u84 84),(R Z7193 u80 80),Z684⟩,⟨Z1770,(R (R Z5383 u90 90) u107 107),Z1770,Z1770⟩,⟨Z2623,(R Z5958 u68 68),Z2623,Z2623⟩,⟨Z3653,(R Z6640 u99 99),Z3653,Z3653⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5023 u107 107),(R Z7408 u80 80),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R Z1971 u98 98) u110 110),(R (R (R Z5578 u56 56) u93 93) u120 120),(R (R Z1971 u98 98) u110 110),(R (R Z1971 u98 98) u110 110)⟩,⟨(R Z2850 u56 56),(R Z6112 u80 80),(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3873,(R Z6762 u68 68),Z3873,Z3873⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3878,(R (R Z6769 u28 28) u68 68),(R u1 Z6 1)⟩,⟨Z917,(R Z5030 u109 109),(R Z7419 u80 80),Z917⟩,⟨Z1977,(R (R (R (R Z5585 u56 56) u93 93) u120 120) u127 127),Z1977,Z1977⟩,⟨(R (R Z2876 u120 120) u127 127),Z6126,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z268,(R Z4250 u127 127),(R (R Z6861 u68 68) u98 98),Z268⟩,⟨(R u7 Z1132 7),(R Z5146 u84 84),Z7565,(R u7 Z1132 7)⟩,⟨Z2196,(R (R Z5724 u107 107) u127 127),Z2196,Z2196⟩,⟨(R u62 (R u57 Z3131 57) 62),(R (R Z6320 u80 80) u98 98),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4510 u127 127),(R (R Z6994 u28 28) u99 99),(R u65 Z428 65)⟩,⟨Z1461,(R Z5260 u109 109),(R (R Z7751 u28 28) u99 99),Z1461⟩,⟨Z2409,(R (R (R (R Z5815 u56 56) u107 107) u120 120) u127 127),Z2409,Z2409⟩,⟨Z3454,Z6488,Z3454,Z3454⟩⟩,⟨⟨(R (R Z702 u80 80) u110 110),(R Z4914 u84 84),(R Z7199 u80 80),(R (R Z702 u80 80) u110 110)⟩,⟨Z1789,(R (R Z5390 u90 90) u109 109),Z1789,Z1789⟩,⟨Z2634,(R (R Z5970 u68 68) u80 80),Z2634,Z2634⟩,⟨Z3668,Z6656,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4074,(R (R Z6792 u68 68) u80 80),(R u65 Z26 65)⟩,⟨Z982,(R (R Z5054 u56 56) u120 120),(R (R (R Z7461 u80 80) u98 98) u99 99),Z982⟩,⟨(R u71 Z2023 71),(R (R (R Z5629 u56 56) u109 109) u120 120),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2953 121),(R Z6176 u80 80),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R Z4302 u56 56) u90 90) u120 120),(R Z6882 u68 68),(R u7 Z305 7)⟩,⟨(R u71 Z1171 71),(R Z5172 u84 84),(R Z7595 u28 28),(R u71 Z1171 71)⟩,⟨(R u12 Z2249 12),(R (R Z5744 u56 56) u120 120),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3229,(R Z6362 u28 28),Z3229,Z3229⟩⟩,⟨⟨(R u12 Z500 12),(R Z4598 u107 107),Z7048,(R u12 Z500 12)⟩,⟨(R Z1578 u27 27),(R Z5287 u109 109),(R (R Z7801 u98 98) u99 99),(R Z1578 u27 27)⟩,⟨Z2458,(R (R (R (R Z5836 u56 56) u109 109) u120 120) u127 127),Z2458,Z2458⟩,⟨Z3524,Z6530,Z3524,Z3524⟩⟩,⟨⟨(R u71 Z746 71),(R Z4945 u90 90),Z7237,(R u71 Z746 71)⟩,⟨Z1831,(R (R (R Z5415 u56 56) u90 90) u120 120),Z1831,Z1831⟩,⟨Z2670,(R (R Z6002 u68 68) u99 99),Z2670,Z2670⟩,⟨Z3737,Z6708,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4114,(R Z6813 u68 68),(R u1 Z42 1)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R Z5072 u84 84) u127 127),Z7490,(R (R Z1073 u93 93) u117 117)⟩,⟨(R Z2077 u120 120),(R Z5652 u127 127),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6214,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4387 u93 93) u107 107),Z6899,(R u71 Z328 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5192 u84 84) u127 127),(R Z7663 u98 98),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2285,(R (R Z5771 u56 56) u120 120),Z2285,Z2285⟩,⟨Z3325,Z6406,Z3325,Z3325⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),Z4652,(R Z7081 u80 80),(R (R u12 Z572 12) u28 28)⟩,⟨(R Z1653 u80 80),(R (R (R Z5311 u56 56) u120 120) u127 127),Z7842,(R Z1653 u80 80)⟩,⟨(R u57 Z2518 57),(R (R Z5860 u56 56) u120 120),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3589,(R Z6570 u98 98),Z3589,Z3589⟩⟩,⟨⟨Z811,Z4981,(R Z7271 u98 98),Z811⟩,⟨Z1876,(R (R Z5538 u93 93) u117 117),Z1876,Z1876⟩,⟨Z2722,Z6034,Z2722,Z2722⟩,⟨Z3783,(R Z6729 u68 68),Z3783,Z3783⟩⟩⟩,⟨⟨⟨Z157,(R (R Z4186 u84 84) u127 127),(R Z6837 u68 68),Z157⟩,⟨Z1108,(R (R Z5113 u84 84) u93 93),(R Z7522 u28 28),Z1108⟩,⟨(R (R Z2131 u107 107) u109 109),(R (R Z5695 u56 56) u120 120),(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6268 u99 99),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4420 u93 93) u127 127),Z6955,(R u7 Z344 7)⟩,⟨(R u91 Z1373 91),(R (R Z5227 u93 93) u109 109),(R Z7715 u99 99),(R u91 Z1373 91)⟩,⟨Z2321,(R Z5796 u107 107),Z2321,Z2321⟩,⟨Z3382,Z6438,Z3382,Z3382⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R (R Z4719 u117 117) u127 127),(R Z7154 u99 99),(R (R Z651 u93 93) u109 109)⟩,⟨Z1718,(R (R Z5369 u90 90) u117 117),Z1718,Z1718⟩,⟨Z2585,Z5899,Z2585,Z2585⟩,⟨Z3620,(R Z6614 u98 98),Z3620,Z3620⟩⟩,⟨⟨Z864,(R Z5011 u127 127),Z7337,Z864⟩,⟨Z1928,(R (R Z5560 u93 93) u109 109),Z1928,Z1928⟩,⟨(R u62 Z2790 62),Z6080,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3841,(R Z6750 u68 68),Z3841,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3882,(R (R Z6779 u68 68) u80 80),(R u1 Z14 1)⟩,⟨(R Z942 u27 27),(R (R Z5035 u109 109) u127 127),(R Z7428 u80 80),(R Z942 u27 27)⟩,⟨(R u7 Z1987 7),(R (R Z5595 u56 56) u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2940 57),Z6136,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z288,(R (R Z4260 u90 90) u93 93),(R (R Z6865 u68 68) u99 99),Z288⟩,⟨(R u7 Z1141 7),(R (R (R Z5154 u56 56) u84 84) u120 120),Z7577,(R u7 Z1141 7)⟩,⟨Z2206,(R Z5730 u109 109),Z2206,Z2206⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z6332 u80 80),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u12 Z452 12),Z4528,Z7003,(R u12 Z452 12)⟩,⟨(R Z1471 u30 30),(R (R Z5265 u56 56) u120 120),(R Z7759 u28 28),(R Z1471 u30 30)⟩,⟨Z2415,(R (R Z5819 u109 109) u117 117),Z2415,Z2415⟩,⟨Z3472,Z6500,Z3472,Z3472⟩⟩,⟨⟨(R u7 Z707 7),(R Z4921 u90 90),(R Z7205 u28 28),(R u7 Z707 7)⟩,⟨Z1819,(R (R (R Z5396 u90 90) u109 109) u127 127),Z1819,Z1819⟩,⟨Z2644,(R Z5978 u68 68),Z2644,Z2644⟩,⟨Z3696,Z6672,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4082,(R (R Z6796 u28 28) u68 68),(R u65 Z30 65)⟩,⟨(R Z994 u28 28),(R (R Z5059 u84 84) u93 93),(R (R Z7466 u80 80) u98 98),(R Z994 u28 28)⟩,⟨Z2045,(R Z5634 u117 117),Z2045,Z2045⟩,⟨(R u121 Z2957 121),Z6184,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4308 u90 90),Z6887,(R u7 Z315 7)⟩,⟨Z1182,(R Z5178 u84 84),(R Z7613 u99 99),Z1182⟩,⟨Z2254,(R (R Z5750 u56 56) u120 120),Z2254,Z2254⟩,⟨(R Z3233 u64 64),(R Z6374 u99 99),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u12 Z547 12),(R Z4614 u107 107),Z7054,(R u12 Z547 12)⟩,⟨(R (R Z1603 u93 93) u127 127),Z5292,(R Z7813 u98 98),(R (R Z1603 u93 93) u127 127)⟩,⟨(R Z2477 u64 64),Z5841,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3534,(R (R Z6542 u28 28) u99 99),Z3534,Z3534⟩⟩,⟨⟨(R Z754 u80 80),(R (R Z4951 u90 90) u127 127),(R (R Z7249 u28 28) u98 98),(R Z754 u80 80)⟩,⟨Z1835,(R (R Z5513 u93 93) u109 109),Z1835,Z1835⟩,⟨Z2680,(R Z6010 u68 68),Z2680,Z2680⟩,⟨Z3754,(R Z6713 u68 68),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4136 u84 84) u93 93),(R Z6817 u68 68),(R u65 Z66 65)⟩,⟨Z1077,(R (R Z5078 u84 84) u90 90),Z7499,Z1077⟩,⟨(R Z2081 u120 120),(R (R Z5660 u56 56) u120 120),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3018,Z6224,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z332 71),(R Z4396 u93 93),Z6913,(R u71 Z332 71)⟩,⟨(R u57 Z1242 57),(R Z5198 u90 90),Z7687,(R u57 Z1242 57)⟩,⟨(R (R Z2293 u76 76) u107 107),Z5777,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3337,(R Z6411 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z609,(R (R Z4683 u56 56) u120 120),(R Z7097 u28 28),Z609⟩,⟨(R Z1657 u80 80),(R (R (R (R Z5337 u56 56) u90 90) u93 93) u120 120),Z7852,(R Z1657 u80 80)⟩,⟨(R u121 Z2547 121),(R (R (R Z5867 u56 56) u120 120) u127 127),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3595,Z6580,Z3595,Z3595⟩⟩,⟨⟨(R u1 Z828 1),(R Z4987 u117 117),(R Z7276 u99 99),(R u1 Z828 1)⟩,⟨Z1893,(R (R Z5543 u93 93) u109 109),Z1893,Z1893⟩,⟨Z2732,Z6048,Z2732,Z2732⟩,⟨Z3803,(R Z6734 u68 68),Z3803,Z3803⟩⟩⟩,⟨⟨⟨Z164,(R Z4200 u93 93),(R (R Z6842 u28 28) u68 68),Z164⟩,⟨Z1114,(R Z5120 u84 84),(R Z7528 u28 28),Z1114⟩,⟨Z2147,(R (R (R Z5706 u56 56) u120 120) u127 127),Z2147,Z2147⟩,⟨Z3115,Z6292,Z3115,Z3115⟩⟩,⟨⟨Z387,(R (R Z4458 u56 56) u120 120),(R Z6961 u28 28),Z387⟩,⟨(R u91 Z1379 91),(R Z5233 u93 93),Z7732,(R u91 Z1379 91)⟩,⟨(R u62 Z2358 62),(R Z5800 u107 107),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3388,Z6446,Z3388,Z3388⟩⟩,⟨⟨Z656,(R (R (R Z4726 u56 56) u120 120) u127 127),Z7168,Z656⟩,⟨Z1726,(R (R Z5373 u90 90) u107 107),Z1726,Z1726⟩,⟨Z2608,(R Z5926 u99 99),Z2608,Z2608⟩,⟨Z3641,(R Z6622 u98 98),Z3641,Z3641⟩⟩,⟨⟨Z877,Z5016,(R Z7398 u80 80),Z877⟩,⟨Z1937,(R (R Z5564 u93 93) u109 109),Z1937,Z1937⟩,⟨(R u126 Z2818 126),Z6098,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3860,(R Z6755 u68 68),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4052 u84 84),(R (R Z6784 u68 68) u80 80),(R u1 Z18 1)⟩,⟨(R u91 Z961 91),(R (R Z5039 u56 56) u120 120),(R Z7442 u80 80),(R u91 Z961 91)⟩,⟨(R u7 Z1995 7),Z5606,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2945 57),Z6148,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z292,(R Z4274 u90 90),(R Z6871 u68 68),Z292⟩,⟨(R u7 Z1148 7),(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),Z7586,(R u7 Z1148 7)⟩,⟨Z2214,(R Z5734 u117 117),Z2214,Z2214⟩,⟨(R u126 Z3200 126),(R Z6342 u80 80),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z473,(R Z4559 u109 109),Z7036,Z473⟩,⟨(R u126 Z1546 126),(R Z5273 u117 117),(R Z7764 u28 28),(R u126 Z1546 126)⟩,⟨Z2427,(R (R (R Z5825 u56 56) u109 109) u120 120),Z2427,Z2427⟩,⟨Z3501,(R Z6508 u99 99),Z3501,Z3501⟩⟩,⟨⟨(R u7 Z716 7),Z4931,Z7213,(R u7 Z716 7)⟩,⟨Z1823,(R (R Z5402 u90 90) u127 127),Z1823,Z1823⟩,⟨Z2661,(R Z5986 u68 68),Z2661,Z2661⟩,⟨Z3712,Z6686,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4091 u109 109),(R Z6802 u68 68),(R u65 Z34 65)⟩,⟨Z1032,(R (R Z5064 u84 84) u107 107),(R (R Z7471 u80 80) u99 99),Z1032⟩,⟨(R Z2055 u56 56),Z5638,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2961 121),(R Z6194 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4372 u93 93),(R Z6891 u28 28),(R u71 Z319 71)⟩,⟨Z1203,(R (R Z5183 u84 84) u117 117),Z7622,Z1203⟩,⟨(R u12 Z2258 12),(R Z5754 u107 107),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨(R u126 Z3303 126),Z6386,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u12 Z553 12),(R (R Z4635 u109 109) u117 117),(R Z7069 u80 80),(R u12 Z553 12)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5300 u56 56) u120 120),(R Z7824 u99 99),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2497,(R (R (R Z5847 u56 56) u117 117) u120 120),Z2497,Z2497⟩,⟨Z3548,(R Z6550 u28 28),Z3548,Z3548⟩⟩,⟨⟨(R u12 Z770 12),(R (R Z4971 u93 93) u109 109),(R Z7254 u28 28),(R u12 Z770 12)⟩,⟨Z1844,(R Z5519 u93 93),Z1844,Z1844⟩,⟨Z2694,(R Z6018 u68 68),Z2694,Z2694⟩,⟨Z3762,(R Z6717 u68 68),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4154 u84 84) u107 107),(R Z6826 u68 68),Z88⟩,⟨(R Z1097 u30 30),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R Z7512 u28 28),(R Z1097 u30 30)⟩,⟨(R u57 Z2089 57),Z5670,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3029 57),(R Z6236 u80 80),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4404 u93 93),(R Z6932 u80 80),(R u7 Z336 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5204 u90 90) u117 117),(R Z7692 u28 28),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2306,(R (R Z5786 u56 56) u120 120),Z2306,Z2306⟩,⟨Z3353,(R Z6420 u98 98),Z3353,Z3353⟩⟩,⟨⟨Z620,(R (R Z4699 u56 56) u120 120),(R (R Z7130 u28 28) u99 99),Z620⟩,⟨(R u1 Z1666 1),(R Z5346 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2564,(R (R Z5871 u117 117) u127 127),Z2564,Z2564⟩,⟨Z3610,Z6594,Z3610,Z3610⟩⟩,⟨⟨(R u65 Z845 65),(R Z4994 u109 109),Z7290,(R u65 Z845 65)⟩,⟨(R Z1920 u117 117),(R Z5549 u93 93),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2741,Z6058,Z2741,Z2741⟩,⟨Z3823,(R (R Z6740 u68 68) u98 98),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4219 u107 107),(R (R Z6846 u28 28) u68 68),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1121,(R (R (R Z5135 u56 56) u84 84) u120 120),(R Z7543 u98 98),Z1121⟩,⟨Z2161,(R (R Z5714 u56 56) u120 120),Z2161,Z2161⟩,⟨Z3119,(R Z6300 u80 80),Z3119,Z3119⟩⟩,⟨⟨(R u1 Z404 1),Z4471,Z6976,(R u1 Z404 1)⟩,⟨(R u91 Z1390 91),(R Z5243 u117 117),(R (R Z7742 u28 28) u98 98),(R u91 Z1390 91)⟩,⟨(R u62 Z2365 62),(R (R Z5806 u107 107) u127 127),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3428,(R Z6456 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R Z677 u30 30),(R Z4904 u84 84),(R Z7188 u80 80),(R Z677 u30 30)⟩,⟨Z1735,(R (R (R Z5379 u56 56) u90 90) u120 120),Z1735,Z1735⟩,⟨Z2613,Z5950,Z2613,Z2613⟩,⟨Z3647,(R Z6634 u99 99),Z3647,Z3647⟩⟩,⟨⟨Z897,(R Z5020 u127 127),(R (R Z7404 u80 80) u99 99),Z897⟩,⟨Z1954,(R (R (R Z5574 u56 56) u93 93) u120 120),Z1954,Z1954⟩,⟨Z2840,Z6106,Z2840,Z2840⟩,⟨Z3864,(R Z6759 u68 68),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4060 u90 90),(R (R Z6788 u68 68) u80 80),(R u65 Z22 65)⟩,⟨Z974,(R Z5046 u127 127),(R (R Z7449 u28 28) u80 80),Z974⟩,⟨(R u71 Z2012 71),(R Z5618 u107 107),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2949 121),Z6164,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z296,(R (R Z4283 u90 90) u109 109),(R Z6878 u68 68),Z296⟩,⟨(R u71 Z1163 71),(R (R Z5167 u84 84) u109 109),(R Z7591 u28 28),(R u71 Z1163 71)⟩,⟨Z2245,(R Z5739 u117 117),Z2245,Z2245⟩,⟨(R u126 Z3206 126),Z6352,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4590 u107 107) u109 109),Z7042,(R (R Z490 u76 76) u90 90)⟩,⟨Z1568,(R Z5279 u107 107),(R Z7779 u99 99),Z1568⟩,⟨(R (R Z2452 u107 107) u127 127),(R (R Z5831 u109 109) u127 127),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3512,Z6518,Z3512,Z3512⟩⟩,⟨⟨(R u7 Z723 7),(R Z4941 u90 90),(R Z7219 u98 98),(R u7 Z723 7)⟩,⟨Z1827,(R (R Z5407 u90 90) u127 127),Z1827,Z1827⟩,⟨(R Z2665 u99 99),(R Z5994 u68 68),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3719,Z6698,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4105 u117 117),(R (R Z6808 u28 28) u68 68),(R u1 Z38 1)⟩,⟨Z1046,(R Z5068 u84 84),(R Z7484 u80 80),Z1046⟩,⟨Z2067,(R (R (R Z5647 u56 56) u117 117) u120 120),Z2067,Z2067⟩,⟨Z2965,(R Z6204 u98 98),Z2965,Z2965⟩⟩,⟨⟨(R u71 Z324 71),(R Z4379 u93 93),Z6895,(R u71 Z324 71)⟩,⟨Z1210,(R (R Z5188 u84 84) u117 117),Z7639,Z1210⟩,⟨(R u12 Z2262 12),(R Z5759 u107 107),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3318,Z6397,Z3318,Z3318⟩⟩,⟨⟨(R u12 Z561 12),(R Z4644 u109 109),(R (R Z7075 u80 80) u99 99),(R u12 Z561 12)⟩,⟨Z1637,(R (R (R Z5307 u56 56) u117 117) u120 120),(R Z7830 u99 99),Z1637⟩,⟨(R (R Z2504 u80 80) u110 110),(R (R Z5854 u56 56) u120 120),(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,⟨Z3566,(R Z6556 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R u12 Z775 12),(R (R (R Z4976 u56 56) u93 93) u120 120),(R Z7267 u98 98),(R u12 Z775 12)⟩,⟨(R (R (R Z1867 u68 68) u98 98) u99 99),(R (R (R Z5529 u56 56) u93 93) u120 120),(R (R (R Z1867 u68 68) u98 98) u99 99),(R (R (R Z1867 u68 68) u98 98) u99 99)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6026 u68 68),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3776,(R (R Z6724 u68 68) u99 99),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4178 u56 56) u84 84) u120 120),(R (R Z6831 u68 68) u98 98),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1102 u30 30),(R (R Z5109 u84 84) u93 93),Z7517,(R Z1102 u30 30)⟩,⟨(R u57 Z2099 57),(R (R (R Z5684 u56 56) u109 109) u120 120),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 (R u91 Z3048 91) 121),Z6252,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4411 u56 56) u93 93) u120 120),(R Z6940 u80 80),(R u7 Z340 7)⟩,⟨(R u91 Z1368 91),(R Z5222 u93 93),(R Z7696 u28 28),(R u91 Z1368 91)⟩,⟨Z2316,(R (R (R Z5792 u107 107) u109 109) u117 117),Z2316,Z2316⟩,⟨Z3373,Z6430,Z3373,Z3373⟩⟩,⟨⟨(R Z646 u93 93),(R Z4707 u127 127),(R Z7147 u98 98),(R Z646 u93 93)⟩,⟨(R u1 Z1678 1),(R Z5363 u90 90),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2579,Z5878,Z2579,Z2579⟩,⟨Z3615,(R (R Z6604 u98 98) u99 99),Z3615,Z3615⟩⟩,⟨⟨(R u65 Z853 65),Z5005,(R (R Z7300 u80 80) u99 99),(R u65 Z853 65)⟩,⟨Z1924,(R (R (R (R Z5556 u56 56) u93 93) u107 107) u120 120),Z1924,Z1924⟩,⟨(R u62 Z2777 62),Z6068,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3833,(R Z6745 u68 68),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4241 u56 56) u120 120),(R (R (R Z6856 u68 68) u98 98) u99 99),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1126,(R Z5141 u84 84),Z7560,Z1126⟩,⟨(R Z2186 u98 98),(R Z5718 u107 107),(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨Z3124,(R (R Z6310 u28 28) u80 80),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z421 65),Z4486,Z6986,(R u65 Z421 65)⟩,⟨(R u91 Z1427 91),(R Z5249 u107 107),(R (R Z7746 u28 28) u98 98),(R u91 Z1427 91)⟩,⟨Z2402,(R (R (R (R Z5811 u56 56) u107 107) u117 117) u120 120),Z2402,Z2402⟩,⟨Z3437,Z6472,Z3437,Z3437⟩⟩,⟨⟨Z686,(R Z4910 u84 84),(R (R Z7194 u80 80) u98 98),Z686⟩,⟨Z1773,(R (R Z5384 u90 90) u107 107),Z1773,Z1773⟩,⟨Z2625,(R Z5960 u68 68),Z2625,Z2625⟩,⟨Z3661,(R Z6644 u99 99),Z3661,Z3661⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z5025 u107 107) u117 117),(R Z7409 u80 80),(R Z913 u84 84)⟩,⟨(R (R Z1972 u98 98) u110 110),(R (R Z5580 u93 93) u127 127),(R (R Z1972 u98 98) u110 110),(R (R Z1972 u98 98) u110 110)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6114,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,⟨Z3874,(R Z6763 u68 68),Z3874,Z3874⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3879,(R Z6773 u68 68),(R u1 Z7 1)⟩,⟨Z921,(R Z5031 u109 109),(R Z7420 u80 80),Z921⟩,⟨(R u7 Z1981 7),(R (R Z5586 u93 93) u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6128,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z269,(R Z4251 u127 127),(R (R Z6862 u68 68) u98 98),Z269⟩,⟨(R u7 Z1135 7),(R (R Z5149 u84 84) u109 109),Z7566,(R u7 Z1135 7)⟩,⟨Z2198,(R Z5727 u109 109),Z2198,Z2198⟩,⟨(R u62 Z3181 62),(R (R Z6322 u80 80) u99 99),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4519 u107 107),(R Z6996 u28 28),(R u65 Z431 65)⟩,⟨Z1464,Z5261,(R (R Z7752 u28 28) u99 99),Z1464⟩,⟨Z2411,(R (R Z5816 u107 107) u127 127),Z2411,Z2411⟩,⟨Z3456,Z6492,Z3456,Z3456⟩⟩,⟨⟨(R Z703 u110 110),(R Z4915 u84 84),(R Z7201 u80 80),(R Z703 u110 110)⟩,⟨Z1790,(R (R Z5391 u90 90) u109 109),Z1790,Z1790⟩,⟨Z2635,(R (R Z5972 u68 68) u80 80),Z2635,Z2635⟩,⟨Z3689,Z6660,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4076,(R Z6793 u68 68),(R u65 Z27 65)⟩,⟨Z983,(R (R (R Z5055 u56 56) u120 120) u127 127),(R (R Z7463 u80 80) u98 98),Z983⟩,⟨(R Z2024 u99 99),(R (R Z5631 u109 109) u127 127),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u121 Z2954 121),Z6178,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4303 u56 56) u90 90) u120 120),Z6884,(R u7 Z306 7)⟩,⟨(R u71 Z1172 71),(R Z5173 u84 84),(R Z7596 u28 28),(R u71 Z1172 71)⟩,⟨Z2250,(R (R (R Z5747 u56 56) u117 117) u120 120),Z2250,Z2250⟩,⟨Z3230,Z6366,Z3230,Z3230⟩⟩,⟨⟨(R Z519 u27 27),(R (R (R Z4610 u56 56) u107 107) u120 120),Z7049,(R Z519 u27 27)⟩,⟨(R Z1579 u27 27),(R (R Z5288 u109 109) u117 117),(R Z7808 u98 98),(R Z1579 u27 27)⟩,⟨Z2459,(R (R Z5837 u109 109) u127 127),Z2459,Z2459⟩,⟨Z3528,Z6532,Z3528,Z3528⟩⟩,⟨⟨(R u71 Z748 71),(R Z4946 u90 90),(R Z7238 u28 28),(R u71 Z748 71)⟩,⟨Z1832,(R (R (R (R Z5416 u56 56) u90 90) u120 120) u127 127),Z1832,Z1832⟩,⟨Z2674,(R (R Z6004 u68 68) u99 99),Z2674,Z2674⟩,⟨Z3738,Z6709,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4121 u84 84),(R Z6814 u68 68),(R u1 Z43 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z5075 u84 84) u90 90),(R Z7491 u28 28),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2078,Z5653,Z2078,Z2078⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6216,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4390 u93 93) u109 109),Z6900,(R u71 Z329 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5194 u90 90) u93 93),(R Z7669 u99 99),(R (R Z1233 u84 84) u120 120)⟩,⟨(R (R Z2290 u76 76) u107 107),Z5772,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3326,Z6408,Z3326,Z3326⟩⟩,⟨⟨Z599,(R (R Z4662 u56 56) u120 120),Z7082,Z599⟩,⟨Z1654,(R Z5312 u127 127),Z7844,Z1654⟩,⟨(R u121 Z2535 121),(R (R (R Z5861 u56 56) u120 120) u127 127),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3591,(R Z6572 u98 98),Z3591,Z3591⟩⟩,⟨⟨(R u1 Z814 1),(R Z4982 u107 107),(R Z7273 u99 99),(R u1 Z814 1)⟩,⟨Z1879,(R (R (R Z5539 u56 56) u93 93) u120 120),Z1879,Z1879⟩,⟨Z2723,Z6036,Z2723,Z2723⟩,⟨Z3786,(R Z6731 u68 68),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),(R (R Z4188 u84 84) u127 127),(R (R Z6839 u28 28) u68 68),(R u12 Z158 12)⟩,⟨Z1109,(R (R (R Z5114 u84 84) u93 93) u127 127),(R (R Z7523 u28 28) u98 98),Z1109⟩,⟨Z2136,(R (R Z5699 u56 56) u120 120),Z2136,Z2136⟩,⟨(R (R Z3094 u28 28) u64 64),Z6272,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),Z4422,Z6956,(R u71 Z363 71)⟩,⟨(R u91 Z1375 91),(R Z5229 u93 93),(R Z7716 u99 99),(R u91 Z1375 91)⟩,⟨(R u62 Z2351 62),(R Z5797 u107 107),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3384,Z6440,Z3384,Z3384⟩⟩,⟨⟨Z652,(R (R Z4722 u56 56) u120 120),(R Z7155 u99 99),Z652⟩,⟨Z1720,(R (R (R Z5370 u56 56) u90 90) u120 120),Z1720,Z1720⟩,⟨Z2586,Z5902,Z2586,Z2586⟩,⟨Z3632,(R Z6616 u98 98),Z3632,Z3632⟩⟩,⟨⟨Z868,(R Z5012 u107 107),(R (R Z7354 u28 28) u98 98),Z868⟩,⟨Z1929,(R (R Z5561 u93 93) u109 109),Z1929,Z1929⟩,⟨(R u62 Z2792 62),Z6084,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3854,(R Z6751 u68 68),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3883,(R (R Z6780 u68 68) u80 80),(R u1 Z15 1)⟩,⟨(R Z943 u27 27),Z5036,(R (R Z7437 u80 80) u99 99),(R Z943 u27 27)⟩,⟨(R u7 Z1990 7),Z5596,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2941 57),(R Z6138 u98 98),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z289,(R Z4263 u90 90),(R (R Z6866 u68 68) u99 99),Z289⟩,⟨(R u7 Z1143 7),(R Z5155 u84 84),(R Z7578 u28 28),(R u7 Z1143 7)⟩,⟨Z2207,(R (R Z5731 u109 109) u127 127),Z2207,Z2207⟩,⟨(R u126 Z3195 126),(R Z6334 u80 80),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u12 Z453 12),(R (R Z4542 u56 56) u120 120),(R Z7015 u98 98),(R u12 Z453 12)⟩,⟨(R Z1472 u30 30),Z5266,(R Z7760 u28 28),(R Z1472 u30 30)⟩,⟨Z2417,(R (R (R Z5820 u56 56) u109 109) u120 120),Z2417,Z2417⟩,⟨Z3473,(R Z6502 u98 98),Z3473,Z3473⟩⟩,⟨⟨(R u7 Z710 7),Z4926,(R Z7207 u98 98),(R u7 Z710 7)⟩,⟨Z1820,(R Z5397 u90 90),Z1820,Z1820⟩,⟨Z2646,(R Z5980 u68 68),Z2646,Z2646⟩,⟨Z3707,Z6680,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4083,(R Z6797 u68 68),(R u65 Z31 65)⟩,⟨(R Z996 u28 28),(R Z5060 u84 84),(R (R Z7467 u80 80) u98 98),(R Z996 u28 28)⟩,⟨Z2052,(R (R Z5635 u56 56) u120 120),Z2052,Z2052⟩,⟨(R u121 Z2958 121),Z6188,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4310 u90 90) u127 127),Z6888,(R u7 Z316 7)⟩,⟨Z1187,(R (R (R Z5180 u56 56) u84 84) u120 120),(R Z7614 u99 99),Z1187⟩,⟨(R u12 Z2255 12),(R (R (R Z5751 u56 56) u120 120) u127 127),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R Z3234 u64 64),(R Z6376 u99 99),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u12 Z548 12),(R (R Z4619 u107 107) u127 127),Z7055,(R u12 Z548 12)⟩,⟨Z1606,(R (R Z5295 u56 56) u120 120),(R Z7817 u98 98),Z1606⟩,⟨(R Z2478 u64 64),(R Z5842 u127 127),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3545,(R (R Z6544 u28 28) u99 99),Z3545,Z3545⟩⟩,⟨⟨(R u12 Z764 12),(R Z4966 u93 93),(R (R Z7250 u28 28) u99 99),(R u12 Z764 12)⟩,⟨Z1836,(R Z5514 u93 93),Z1836,Z1836⟩,⟨Z2681,(R Z6012 u68 68),Z2681,Z2681⟩,⟨Z3756,(R Z6714 u68 68),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4138 u84 84),(R Z6820 u68 68),(R u65 Z67 65)⟩,⟨Z1079,(R (R (R Z5079 u84 84) u90 90) u107 107),Z7501,Z1079⟩,⟨(R Z2082 u120 120),(R Z5663 u107 107),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 Z3019 57),Z6226,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4399 u93 93),Z6916,(R u71 Z333 71)⟩,⟨(R u57 Z1245 57),(R (R Z5199 u90 90) u107 107),(R Z7688 u28 28),(R u57 Z1245 57)⟩,⟨(R Z2294 u76 76),(R (R Z5780 u56 56) u120 120),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3341,(R Z6412 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z612,Z4688,Z7112,Z612⟩,⟨(R Z1658 u80 80),(R (R Z5338 u90 90) u93 93),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u121 Z2548 121),(R Z5868 u127 127),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3596,Z6582,Z3596,Z3596⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z4988 u56 56) u120 120),Z7287,(R u1 Z830 1)⟩,⟨Z1894,(R Z5546 u93 93),Z1894,Z1894⟩,⟨Z2735,Z6050,Z2735,Z2735⟩,⟨Z3805,(R Z6735 u68 68),Z3805,Z3805⟩⟩⟩,⟨⟨⟨Z194,Z4206,(R (R Z6843 u28 28) u68 68),Z194⟩,⟨Z1115,(R Z5121 u84 84),(R Z7529 u28 28),Z1115⟩,⟨Z2157,(R Z5708 u107 107),Z2157,Z2157⟩,⟨Z3116,(R Z6294 u80 80),Z3116,Z3116⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4459 u56 56) u120 120),(R Z6964 u99 99),(R u1 Z389 1)⟩,⟨(R u91 Z1384 91),(R Z5238 u107 107),(R Z7736 u28 28),(R u91 Z1384 91)⟩,⟨(R u62 Z2360 62),(R (R Z5801 u107 107) u127 127),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3390,Z6448,Z3390,Z3390⟩⟩,⟨⟨Z657,(R (R (R Z4727 u56 56) u120 120) u127 127),Z7170,Z657⟩,⟨Z1729,(R (R Z5374 u90 90) u109 109),Z1729,Z1729⟩,⟨(R Z2610 u98 98),Z5930,(R Z2610 u98 98),(R Z2610 u98 98)⟩,⟨Z3642,(R Z6626 u98 98),Z3642,Z3642⟩⟩,⟨⟨Z879,(R Z5017 u117 117),(R Z7400 u80 80),Z879⟩,⟨Z1940,(R (R (R Z5565 u93 93) u109 109) u127 127),Z1940,Z1940⟩,⟨Z2825,Z6100,Z2825,Z2825⟩,⟨Z3861,(R (R Z6756 u68 68) u98 98),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4054,(R (R (R Z6785 u68 68) u80 80) u98 98),(R u65 Z19 65)⟩,⟨(R Z966 u84 84),Z5040,(R (R (R Z7445 u28 28) u80 80) u98 98),(R Z966 u84 84)⟩,⟨(R u7 Z1996 7),(R Z5607 u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2946 57),Z6152,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z293,(R Z4275 u90 90),(R Z6874 u68 68),Z293⟩,⟨(R u7 Z1149 7),(R (R Z5163 u84 84) u107 107),(R Z7588 u28 28),(R u7 Z1149 7)⟩,⟨Z2242,(R (R Z5735 u56 56) u120 120),Z2242,Z2242⟩,⟨(R u126 Z3201 126),(R Z6344 u80 80),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z484,(R (R Z4579 u56 56) u120 120),(R Z7038 u80 80),Z484⟩,⟨(R (R Z1547 u90 90) u93 93),(R (R Z5274 u56 56) u120 120),(R Z7765 u28 28),(R (R Z1547 u90 90) u93 93)⟩,⟨(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R Z5827 u109 109) u127 127),(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R Z2448 u107 107) u109 109) u127 127)⟩,⟨Z3503,Z6512,Z3503,Z3503⟩⟩,⟨⟨(R u7 Z719 7),(R Z4933 u117 117),Z7214,(R u7 Z719 7)⟩,⟨Z1824,(R Z5403 u90 90),Z1824,Z1824⟩,⟨(R Z2662 u99 99),(R Z5988 u68 68),(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3713,Z6688,Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z35,Z4096,(R Z6803 u68 68),Z35⟩,⟨Z1034,(R (R Z5065 u84 84) u109 109),(R (R Z7472 u80 80) u99 99),Z1034⟩,⟨Z2057,(R (R Z5640 u56 56) u120 120),Z2057,Z2057⟩,⟨(R u121 Z2962 121),(R Z6196 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4374 u93 93),Z6892,(R u71 Z320 71)⟩,⟨(R Z1205 u56 56),(R (R (R Z5184 u56 56) u84 84) u120 120),Z7627,(R Z1205 u56 56)⟩,⟨Z2259,(R Z5755 u107 107),Z2259,Z2259⟩,⟨(R u126 Z3306 126),Z6390,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u12 Z555 12),(R (R Z4636 u109 109) u117 117),(R Z7071 u80 80),(R u12 Z555 12)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5301,(R Z7825 u99 99),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2501 u110 110),(R (R Z5850 u56 56) u120 120),(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3550,(R Z6552 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u12 Z771 12),(R Z4972 u93 93),(R Z7255 u28 28),(R u12 Z771 12)⟩,⟨Z1861,(R (R Z5520 u93 93) u127 127),Z1861,Z1861⟩,⟨Z2695,(R Z6020 u68 68),Z2695,Z2695⟩,⟨Z3763,(R Z6719 u68 68),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4162 u84 84),(R Z6827 u68 68),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1098 u30 30),(R (R Z5086 u84 84) u90 90),Z7513,(R Z1098 u30 30)⟩,⟨(R u57 Z2093 57),(R Z5673 u107 107),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z3030 57),Z6240,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4405 u93 93) u117 117),(R Z6935 u80 80),(R u7 Z337 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R (R Z5205 u56 56) u90 90) u120 120),(R Z7693 u28 28),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2308,(R (R (R Z5787 u56 56) u120 120) u127 127),Z2308,Z2308⟩,⟨Z3357,(R Z6422 u99 99),Z3357,Z3357⟩⟩,⟨⟨Z621,(R (R Z4700 u56 56) u120 120),(R Z7132 u28 28),Z621⟩,⟨(R u1 Z1672 1),(R (R (R Z5349 u56 56) u90 90) u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2570,(R (R (R Z5872 u56 56) u120 120) u127 127),Z2570,Z2570⟩,⟨Z3611,Z6596,Z3611,Z3611⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4999 u56 56) u120 120),Z7291,(R u65 Z847 65)⟩,⟨(R (R Z1921 u109 109) u117 117),(R (R Z5550 u93 93) u127 127),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨Z2744,Z6060,Z2744,Z2744⟩,⟨Z3824,(R (R Z6741 u68 68) u99 99),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4223 u109 109),(R (R Z6847 u28 28) u68 68),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1123,(R Z5138 u84 84),(R Z7544 u98 98),Z1123⟩,⟨Z2162,Z5715,Z2162,Z2162⟩,⟨Z3120,(R Z6304 u80 80),Z3120,Z3120⟩⟩,⟨⟨(R u1 Z405 1),Z4475,Z6977,(R u1 Z405 1)⟩,⟨(R u91 Z1391 91),(R (R Z5244 u56 56) u120 120),(R (R Z7743 u28 28) u98 98),(R u91 Z1391 91)⟩,⟨(R u62 Z2367 62),(R (R (R Z5808 u56 56) u107 107) u120 120),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3430,Z6460,Z3430,Z3430⟩⟩,⟨⟨(R Z678 u30 30),(R (R Z4905 u84 84) u90 90),(R Z7191 u80 80),(R Z678 u30 30)⟩,⟨Z1736,(R Z5380 u90 90),Z1736,Z1736⟩,⟨Z2619,(R Z5954 u68 68),Z2619,Z2619⟩,⟨Z3649,(R Z6636 u99 99),Z3649,Z3649⟩⟩,⟨⟨Z909,(R (R Z5021 u107 107) u109 109),(R Z7405 u80 80),Z909⟩,⟨Z1960,(R Z5575 u93 93),Z1960,Z1960⟩,⟨Z2842,Z6108,Z2842,Z2842⟩,⟨Z3866,(R Z6760 u68 68),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4067 u93 93),(R (R Z6789 u68 68) u80 80),(R u65 Z23 65)⟩,⟨Z976,(R (R Z5048 u56 56) u120 120),(R (R Z7450 u28 28) u80 80),Z976⟩,⟨(R u71 Z2013 71),(R (R (R Z5622 u56 56) u107 107) u120 120),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2950 121),Z6168,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z297,(R Z4286 u90 90),(R Z6879 u68 68),Z297⟩,⟨(R u71 Z1165 71),(R (R (R Z5168 u84 84) u109 109) u117 117),(R Z7592 u28 28),(R u71 Z1165 71)⟩,⟨(R u12 Z2246 12),(R (R Z5740 u56 56) u120 120),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u126 Z3208 126),Z6356,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z4591 u107 107) u109 109),(R Z7043 u28 28),(R (R Z492 u76 76) u90 90)⟩,⟨Z1569,(R (R (R Z5282 u56 56) u107 107) u120 120),Z7791,Z1569⟩,⟨(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R (R Z5832 u56 56) u109 109) u117 117) u120 120),(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127)⟩,⟨Z3517,Z6524,Z3517,Z3517⟩⟩,⟨⟨(R u7 Z725 7),(R Z4942 u90 90),(R Z7220 u99 99),(R u7 Z725 7)⟩,⟨Z1828,(R (R (R Z5409 u56 56) u90 90) u120 120),Z1828,Z1828⟩,⟨Z2666,(R Z5996 u68 68),Z2666,Z2666⟩,⟨Z3722,Z6700,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4109 u56 56) u120 120),(R Z6809 u68 68),(R u1 Z39 1)⟩,⟨Z1047,(R (R Z5069 u84 84) u117 117),(R Z7485 u80 80),Z1047⟩,⟨Z2069,(R (R Z5649 u117 117) u127 127),Z2069,Z2069⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6206 u99 99),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4380 u93 93),Z6896,(R u71 Z325 71)⟩,⟨Z1222,(R (R (R Z5189 u84 84) u117 117) u127 127),Z7641,Z1222⟩,⟨Z2279,(R (R (R Z5765 u56 56) u109 109) u120 120),Z2279,Z2279⟩,⟨Z3319,Z6398,Z3319,Z3319⟩⟩,⟨⟨(R u12 Z564 12),(R (R Z4646 u109 109) u127 127),(R Z7077 u80 80),(R u12 Z564 12)⟩,⟨Z1639,(R Z5308 u117 117),(R Z7831 u99 99),Z1639⟩,⟨(R (R Z2506 u80 80) u110 110),(R Z5856 u127 127),(R (R Z2506 u80 80) u110 110),(R (R Z2506 u80 80) u110 110)⟩,⟨Z3568,(R Z6560 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R u12 Z776 12),(R (R Z4978 u93 93) u127 127),(R Z7268 u98 98),(R u12 Z776 12)⟩,⟨(R (R (R Z1868 u68 68) u98 98) u99 99),(R (R Z5534 u93 93) u109 109),(R (R (R Z1868 u68 68) u98 98) u99 99),(R (R (R Z1868 u68 68) u98 98) u99 99)⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6028 u68 68),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3778,(R Z6725 u68 68),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4179 u56 56) u84 84) u120 120),(R (R Z6832 u68 68) u99 99),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1103,(R (R Z5110 u84 84) u93 93),Z7518,Z1103⟩,⟨(R u57 Z2100 57),(R (R Z5686 u109 109) u127 127),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 (R u91 Z3059 91) 121),(R Z6256 u28 28),(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4412 u56 56) u93 93) u120 120),(R Z6942 u80 80),(R u7 Z341 7)⟩,⟨(R u91 Z1369 91),(R Z5223 u93 93),(R (R Z7705 u98 98) u99 99),(R u91 Z1369 91)⟩,⟨Z2318,(R (R (R (R Z5793 u56 56) u107 107) u109 109) u120 120),Z2318,Z2318⟩,⟨Z3375,Z6432,Z3375,Z3375⟩⟩,⟨⟨(R Z647 u109 109),(R Z4708 u127 127),(R Z7148 u98 98),(R Z647 u109 109)⟩,⟨(R u65 Z1703 65),(R (R Z5364 u90 90) u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2581,Z5886,Z2581,Z2581⟩,⟨Z3616,(R Z6606 u98 98),Z3616,Z3616⟩⟩,⟨⟨(R u65 Z854 65),Z5007,Z7309,(R u65 Z854 65)⟩,⟨Z1925,(R (R Z5557 u93 93) u107 107),Z1925,Z1925⟩,⟨(R u62 Z2780 62),(R Z6072 u98 98),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3835,(R Z6746 u68 68),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4242 u56 56) u120 120),(R (R Z6858 u68 68) u98 98),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1127,(R Z5142 u84 84),Z7561,Z1127⟩,⟨(R (R Z2187 u98 98) u110 110),(R (R Z5721 u107 107) u117 117),(R (R Z2187 u98 98) u110 110),(R (R Z2187 u98 98) u110 110)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R (R Z6311 u28 28) u80 80),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u65 Z422 65),Z4490,Z6988,(R u65 Z422 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5255 u56 56) u120 120),(R (R Z7748 u28 28) u99 99),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2403,(R (R Z5812 u107 107) u117 117),Z2403,Z2403⟩,⟨Z3439,Z6476,Z3439,Z3439⟩⟩,⟨⟨Z695,(R Z4911 u84 84),(R (R Z7195 u80 80) u99 99),Z695⟩,⟨Z1779,(R (R (R (R Z5387 u56 56) u90 90) u107 107) u120 120),Z1779,Z1779⟩,⟨Z2630,(R Z5962 u68 68),Z2630,Z2630⟩,⟨Z3663,(R Z6646 u99 99),Z3663,Z3663⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5026 u56 56) u107 107) u120 120),(R Z7412 u80 80),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1974 u110 110),(R (R (R (R Z5581 u56 56) u93 93) u117 117) u120 120),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6118,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,⟨Z3875,(R (R Z6764 u68 68) u80 80),Z3875,Z3875⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37349 ok37349)
