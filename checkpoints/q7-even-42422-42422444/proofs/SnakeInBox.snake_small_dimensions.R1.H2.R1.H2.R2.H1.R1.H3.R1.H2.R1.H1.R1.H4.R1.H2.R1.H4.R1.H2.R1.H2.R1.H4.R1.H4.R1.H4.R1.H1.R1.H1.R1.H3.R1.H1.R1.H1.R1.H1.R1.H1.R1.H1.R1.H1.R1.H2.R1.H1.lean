import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s38692 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 125354794778648) (lf 90117) (lf 90117)) (node (lf 1335331) (lf 1117002671636152384) (lf 1335331) (lf 1335331)) (node (lf 57729796874309) (lf 1130512369932877872) (lf 57729796874309) (lf 57729796874309)) (node (lf 140203773386943) (lf 101165002522644) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 900799099506311300) (lf 105563585773596) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 90068884478223274941366282) (lf 16644784218) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040714443) (lf 7010438362724686807048) (lf 16040714443) (lf 16040714443)) (node (lf 3178801) (lf 7453205266386399789082) (lf 3178801) (lf 3178801))) (node (node (lf 792721505079361672) (lf 14228553782) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 132503030833297) (lf 1130507969201946632) (lf 132503030833297) (lf 132503030833297)) (node (lf 1144037465621381278) (lf 8191237149027105013768) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 9328574488) (lf 90166933454884) (lf 9328574488) (lf 9328574488))) (node (node (lf 981871590655615114) (lf 868406) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 106115221553312) (lf 1130507970409906202) (lf 106115221553312) (lf 106115221553312)) (node (lf 69826572574799) (lf 7305703363693911605260) (lf 69826572574799) (lf 69826572574799)) (node (lf 16644137018) (lf 999906881764573252) (lf 16644137018) (lf 16644137018)))) (node (node (node (lf 1597573) (lf 475160) (lf 1597573) (lf 1597573)) (node (lf 11611185315) (lf 1144039662563606592) (lf 11611185315) (lf 11611185315)) (node (lf 972888033719779464) (lf 1130514569895690302) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 3514795) (lf 828750302432985110) (lf 3514795) (lf 3514795))) (node (node (lf 81000834017453136398098442) (lf 136349911695388) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 130304007577765) (lf 139654083887216) (lf 130304007577765) (lf 130304007577765)) (node (lf 14698586323) (lf 7305631303900850290696) (lf 14698586323) (lf 14698586323)) (node (lf 3522881) (lf 7010510433512864399392) (lf 3522881) (lf 3522881))) (node (node (lf 10182728842672787832836) (lf 131955623886960) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 99517749035156) (lf 1130496974353940492) (lf 99517749035156) (lf 99517749035156)) (node (lf 15369789603) (lf 5682263784414951669772) (lf 15369789603) (lf 15369789603)) (node (lf 10470121500) (lf 8191246172719034187814) (lf 10470121500) (lf 10470121500))) (node (node (lf 86321998758028) (lf 136355548889142) (lf 86321998758028) (lf 86321998758028)) (node (lf 112713432342723) (lf 1130511269347491872) (lf 112713432342723) (lf 112713432342723)) (node (lf 1080995317645164718) (lf 882782499758440460) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 981894679258415176) (lf 7305793463174249873470) (lf 981894679258415176) (lf 981894679258415176)))) (node (node (node (lf 4630585349) (lf 1080976068271767576) (lf 4630585349) (lf 4630585349)) (node (lf 10846928735012479320070) (lf 9371927884122838220872) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8043708269824413548682) (lf 138001997692998) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 3244303) (lf 747680008495218710) (lf 3244303) (lf 3244303))) (node (node (lf 1187979) (lf 918828887084318764) (lf 1187979) (lf 1187979)) (node (lf 4228243495) (lf 1080990361923174502) (lf 4228243495) (lf 4228243495)) (node (lf 123709622493385) (lf 747672310303211528) (lf 123709622493385) (lf 123709622493385)) (node (lf 3277151) (lf 7969849211738563002400) (lf 3277151) (lf 3277151))) (node (node (lf 84022336846697872777953286) (lf 109955995090998) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 35738356211759) (lf 1130496974890811412) (lf 35738356211759) (lf 35738356211759)) (node (lf 131407143526599) (lf 7305586270103599759372) (lf 131407143526599) (lf 131407143526599)) (node (lf 126455917928550) (lf 1071957877793341482) (lf 126455917928550) (lf 126455917928550))) (node (node (lf 10671579287) (lf 1144024264971190330) (lf 10671579287) (lf 10671579287)) (node (lf 8412634141899923931268) (lf 1130512369127571492) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16175186096) (lf 5903651739295679725588) (lf 16175186096) (lf 16175186096)) (node (lf 15435874315) (lf 1071961172301643838) (lf 15435874315) (lf 15435874315)))) (node (node (node (lf 73735) (lf 136354877718552) (lf 73735) (lf 73735)) (node (lf 12416491657) (lf 8855473095452583051340) (lf 12416491657) (lf 12416491657)) (node (lf 129756131049612) (lf 6493884492663606050824) (lf 129756131049612) (lf 129756131049612)) (node (lf 3375389) (lf 7305766419586253045782) (lf 3375389) (lf 3375389))) (node (node (lf 1140957193) (lf 131952938975276) (lf 1140957193) (lf 1140957193)) (node (lf 35737416605713) (lf 16845766704) (lf 35737416605713) (lf 35737416605713)) (node (lf 9224371956382669815962) (lf 972878683709308936) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3252619) (lf 7969759141945038684196) (lf 3252619) (lf 3252619))) (node (node (lf 48929945329673) (lf 1035933474257109046) (lf 48929945329673) (lf 48929945329673)) (node (lf 1144019871287591070) (lf 138001058545686) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 199018987479114) (lf 738667310071709708) (lf 199018987479114) (lf 199018987479114)) (node (lf 16644137014) (lf 882802290967740464) (lf 16644137014) (lf 16644137014))) (node (node (lf 87046200935750735069642768) (lf 123152416636986) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 8486430125394151096454) (lf 137999850209318) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 139654621749478) (lf 6493992585651732906004) (lf 139654621749478) (lf 139654621749478)) (node (lf 126453166194790) (lf 8191327255104513048646) (lf 126453166194790) (lf 126453166194790))))) (node (node (node (node (lf 286727) (lf 1008900880973791256) (lf 286727) (lf 286727)) (node (lf 11208532131) (lf 14228652096) (lf 11208532131) (lf 11208532131)) (node (lf 57729259970569) (lf 11812012080) (lf 57729259970569) (lf 57729259970569)) (node (lf 1148555359906676926) (lf 7453367392674450538516) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 352267) (lf 109961632350236) (lf 352267) (lf 352267)) (node (lf 95669055742090) (lf 131956428636256) (lf 95669055742090) (lf 95669055742090)) (node (lf 1071978770998051014) (lf 7969669054559328321544) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 3309873) (lf 8781397861293667696666) (lf 3309873) (lf 3309873))) (node (node (lf 1812127763) (lf 1474618) (lf 1812127763) (lf 1812127763)) (node (lf 132504104607889) (lf 137997836746760) (lf 132504104607889) (lf 132504104607889)) (node (lf 53332690018337) (lf 7969885227341442498568) (lf 53332690018337) (lf 53332690018337)) (node (lf 109960491499544) (lf 8781415882289246978086) (lf 109960491499544) (lf 109960491499544))) (node (node (lf 18143888236565) (lf 1035947767908483126) (lf 18143888236565) (lf 18143888236565)) (node (lf 5033746499) (lf 137999044706330) (lf 5033746499) (lf 5033746499)) (node (lf 69826438324271) (lf 8781442889593360089100) (lf 69826438324271) (lf 69826438324271)) (node (lf 12886040640) (lf 999907981276201030) (lf 12886040640) (lf 12886040640)))) (node (node (node (lf 1597575) (lf 12885426200) (lf 1597575) (lf 1597575)) (node (lf 125906229436579) (lf 9371981922920320254016) (lf 125906229436579) (lf 125906229436579)) (node (lf 50032947060803) (lf 138001460822078) (lf 50032947060803) (lf 50032947060803)) (node (lf 3227913) (lf 720658409120333846) (lf 3227913) (lf 3227913))) (node (node (lf 6346382602072256233604) (lf 98967589666860) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1062946280693907620) (lf 136354744451162) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14698569875) (lf 720650714149552136) (lf 14698569875) (lf 14698569875)) (node (lf 3227975) (lf 7453277327278972731424) (lf 3227975) (lf 3227975))) (node (node (lf 117110136283283) (lf 15033860192) (lf 117110136283283) (lf 117110136283283)) (node (lf 136902151184565) (lf 1130511268005314572) (lf 136902151184565) (lf 136902151184565)) (node (lf 130307497681093) (lf 7010429357724455305228) (lf 130307497681093) (lf 130307497681093)) (node (lf 864785695783780396) (lf 999890383050244134) (lf 864785695783780396) (lf 864785695783780396))) (node (node (lf 2214846487) (lf 12885426234) (lf 2214846487) (lf 2214846487)) (node (lf 125907840311491) (lf 137999447359520) (lf 125907840311491) (lf 125907840311491)) (node (lf 1974385) (lf 8781541968785162420236) (lf 1974385) (lf 1974385)) (node (lf 136353133191244) (lf 891817185193279550) (lf 136353133191244) (lf 136353133191244)))) (node (node (node (lf 4630814725) (lf 15033171992) (lf 4630814725) (lf 4630814725)) (node (lf 88859811120685952352403462) (lf 1117019164847685704) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 981897982089117834) (lf 138002266128458) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 3195157) (lf 7305703369191469744150) (lf 3195157) (lf 3195157))) (node (node (lf 1695889) (lf 136350985044012) (lf 1695889) (lf 1695889)) (node (lf 11879702695) (lf 1144050660230021222) (lf 11879702695) (lf 11879702695)) (node (lf 123159866671304) (lf 6494019600652427411464) (lf 123159866671304) (lf 123159866671304)) (node (lf 3514795) (lf 882793493264105504) (lf 3514795) (lf 3514795))) (node (node (lf 86871553228934) (lf 15301296182) (lf 86871553228934) (lf 86871553228934)) (node (lf 69823216705591) (lf 1130511268542185492) (lf 69823216705591) (lf 69823216705591)) (node (lf 135805726941351) (lf 8781325796003048243212) (lf 135805726941351) (lf 135805726941351)) (node (lf 9328607286) (lf 8781505956480817807402) (lf 9328607286) (lf 9328607286))) (node (node (lf 14966579351) (lf 136353132675130) (lf 14966579351) (lf 14966579351)) (node (lf 1630279) (lf 137999715991588) (lf 1630279) (lf 1630279)) (node (lf 2023635) (lf 7453178241490100633620) (lf 2023635) (lf 2023635)) (node (lf 2031627) (lf 909834882237677636) (lf 2031627) (lf 2031627)))) (node (node (node (lf 1122439) (lf 139654620758040) (lf 1122439) (lf 1122439)) (node (lf 96768164659336) (lf 1144050658485190732) (lf 96768164659336) (lf 96768164659336)) (node (lf 5436465227) (lf 7453115184498247565320) (lf 5436465227) (lf 5436465227)) (node (lf 3244321) (lf 7453367393773962166294) (lf 3244321) (lf 3244321))) (node (node (lf 2214731785) (lf 1117012565898772524) (lf 2214731785) (lf 2214731785)) (node (lf 11216124826914795126800) (lf 2056272) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 105785658228184424664121374) (lf 7231979435594699227144) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3359103) (lf 7969786163542802956324) (lf 3359103) (lf 3359103))) (node (node (lf 50029725442067) (lf 136352864206902) (lf 50029725442067) (lf 50029725442067)) (node (lf 35738356162593) (lf 1130514567211335702) (lf 35738356162593) (lf 35738356162593)) (node (lf 16175177901) (lf 7305658327697637818380) (lf 16175177901) (lf 16175177901)) (node (lf 105562444922938) (lf 96764003221552) (lf 105562444922938) (lf 105562444922938))) (node (node (lf 106113677910173) (lf 16644866106) (lf 106113677910173) (lf 106113677910173)) (node (lf 1646665) (lf 104465013653546) (lf 1646665) (lf 1646665)) (node (lf 136905708208312) (lf 6494001592850987663380) (lf 136905708208312) (lf 136905708208312)) (node (lf 1144040757645852683) (lf 1071965570348154950) (lf 1144040757645852683) (lf 1144040757645852683))))) (node (node (node (node (lf 286739) (lf 1474584) (lf 286739) (lf 286739)) (node (lf 11476983971) (lf 8486484164185122619456) (lf 11476983971) (lf 11476983971)) (node (lf 57730333745161) (lf 138001998348358) (lf 57730333745161) (lf 57730333745161)) (node (lf 3219847) (lf 8781541973183208931348) (lf 3219847) (lf 3219847))) (node (node (lf 1400971) (lf 9371927859933582409756) (lf 1400971) (lf 1400971)) (node (lf 26941055131685) (lf 16107995248) (lf 26941055131685) (lf 26941055131685)) (node (lf 53331750395977) (lf 828747002958528520) (lf 53331750395977) (lf 53331750395977)) (node (lf 3473723) (lf 101165405175834) (lf 3473723) (lf 3473723))) (node (node (lf 14161191059) (lf 13423247432) (lf 14161191059) (lf 14161191059)) (node (lf 98968060313746) (lf 81373255860236) (lf 98968060313746) (lf 98968060313746)) (node (lf 1585320401457250336) (lf 909801896888844296) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 119856096296984) (lf 999900283486847014) (lf 119856096296984) (lf 119856096296984))) (node (node (lf 1279039888305635348) (lf 139653278580790) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 15235326147) (lf 1130534358689366042) (lf 15235326147) (lf 15235326147)) (node (lf 110621361578709332299202606) (lf 101164465651724) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 105562445267008) (lf 999910180299456586) (lf 105562445267008) (lf 105562445267008)))) (node (node (node (lf 1335443) (lf 13422362648) (lf 1335443) (lf 1335443)) (node (lf 12148056197) (lf 1117024661869035584) (lf 12148056197) (lf 12148056197)) (node (lf 58829979607107) (lf 1130514570298343492) (lf 58829979607107) (lf 58829979607107)) (node (lf 3178765) (lf 6272631657866327261206) (lf 3178765) (lf 3178765))) (node (node (lf 7527046286980775231620) (lf 864785690750533676) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1433647) (lf 1080983764853407834) (lf 1433647) (lf 1433647)) (node (lf 117112149942421) (lf 7305649318299359805448) (lf 117112149942421) (lf 117112149942421)) (node (lf 3195211) (lf 891813892027105312) (lf 3195211) (lf 3195211))) (node (node (lf 117110136283269) (lf 16107602032) (lf 117110136283269) (lf 117110136283269)) (node (lf 34638576050203) (lf 1130525561656688652) (lf 34638576050203) (lf 34638576050203)) (node (lf 125909249589412) (lf 666609716033650700) (lf 125909249589412) (lf 125909249589412)) (node (lf 94567328989228) (lf 828759099868315690) (lf 94567328989228) (lf 94567328989228))) (node (node (lf 6375596059) (lf 105560230330426) (lf 6375596059) (lf 6375596059)) (node (lf 125908377215173) (lf 137999447556128) (lf 125908377215173) (lf 125908377215173)) (node (lf 62129454063665) (lf 5682272796012252938260) (lf 62129454063665) (lf 62129454063665)) (node (lf 16644735115) (lf 8781541996272953114686) (lf 16644735115) (lf 16644735115)))) (node (node (node (lf 13221568645) (lf 17046683672) (lf 13221568645) (lf 13221568645)) (node (lf 11879637157) (lf 9372026963314640552008) (lf 11879637157) (lf 11879637157)) (node (lf 42336231399437) (lf 16845176912) (lf 42336231399437) (lf 42336231399437)) (node (lf 3227927) (lf 855785094336987158) (lf 3227927) (lf 3227927))) (node (node (lf 1302663) (lf 1026926279699988524) (lf 1302663) (lf 1302663)) (node (lf 12819226795) (lf 16845438984) (lf 12819226795) (lf 12819226795)) (node (lf 1794139) (lf 7010555456314998652936) (lf 1794139) (lf 1794139)) (node (lf 3342697) (lf 891800694129475616) (lf 3342697) (lf 3342697))) (node (node (lf 18143619768341) (lf 16643473462) (lf 18143619768341) (lf 18143619768341)) (node (lf 96111964126363120197550110) (lf 1130525562193559572) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1108016365720846502) (lf 693631315408535564) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 112159514787894) (lf 101166881570864) (lf 112159514787894) (lf 112159514787894))) (node (node (lf 18144022470681) (lf 14630469690) (lf 18144022470681) (lf 18144022470681)) (node (lf 12027736542807803314182) (lf 12349390886) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 2056371) (lf 828750302298767380) (lf 2056371) (lf 2056371)) (node (lf 119856096428122) (lf 107759119499332) (lf 119856096428122) (lf 119856096428122)))) (node (node (node (lf 1122313) (lf 12080873500) (lf 1122313) (lf 1122313)) (node (lf 1400875) (lf 15302557802) (lf 1400875) (lf 1400875)) (node (lf 5302214727) (lf 828743704423596040) (lf 5302214727) (lf 5302214727)) (node (lf 3162407) (lf 891795196571336726) (lf 3162407) (lf 3162407))) (node (node (lf 5436088337) (lf 8855473077860397006892) (lf 5436088337) (lf 5436088337)) (node (lf 132503030849709) (lf 1130485978969063432) (lf 132503030849709) (lf 132503030849709)) (node (lf 140202833862863) (lf 7969849198544423469064) (lf 140202833862863) (lf 140202833862863)) (node (lf 3506559) (lf 855774096133701668) (lf 3506559) (lf 3506559))) (node (node (lf 85231410240267290920763402) (lf 981896874993221686) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115691389105) (lf 1130534358420930582) (lf 106115691389105) (lf 106115691389105)) (node (lf 1080994217999302828) (lf 828755799320117260) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 119856096297018) (lf 104465953325118) (lf 119856096297018) (lf 119856096297018))) (node (node (lf 123705863938193) (lf 136354877718586) (lf 123705863938193) (lf 123705863938193)) (node (lf 40136939708425) (lf 1130514568553513002) (lf 40136939708425) (lf 40136939708425)) (node (lf 2056411) (lf 6494019607249497178132) (lf 2056411) (lf 2056411)) (node (lf 139647305891946) (lf 118754235842640) (lf 139647305891946) (lf 139647305891946))))) (node (node (node (node (lf 1106053) (lf 442392) (lf 1106053) (lf 1106053)) (node (lf 15235113123) (lf 9371927879724791709760) (lf 15235113123) (lf 15235113123)) (node (lf 119310502109321) (lf 16845832296) (lf 119310502109321) (lf 119310502109321)) (node (lf 3293443) (lf 999880488116797460) (lf 3293443) (lf 3293443))) (node (node (lf 42334217805837) (lf 1035913683316555804) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318390292645) (lf 16644882534) (lf 97318390292645) (lf 97318390292645)) (node (lf 101553310987325458780586000) (lf 693629114774667272) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3375425) (lf 882790194729222170) (lf 3375425) (lf 3375425))) (node (node (lf 12013756563) (lf 1080976072835465292) (lf 12013756563) (lf 12013756563)) (node (lf 101716973625493) (lf 87970325725196) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101313184) (lf 74773770665992) (lf 15101313184) (lf 15101313184)) (node (lf 131950455947288) (lf 855775195645329446) (lf 131950455947288) (lf 131950455947288))) (node (node (lf 88521223348365) (lf 1144040757645852726) (lf 88521223348365) (lf 88521223348365)) (node (lf 14161633475) (lf 1130500274231050272) (lf 14161633475) (lf 14161633475)) (node (lf 140203907735727) (lf 8191210129628363997196) (lf 140203907735727) (lf 140203907735727)) (node (lf 1144019867797536832) (lf 130854232637520) (lf 1144019867797536832) (lf 1144019867797536832)))) (node (node (node (lf 1089541) (lf 1080973869248479256) (lf 1089541) (lf 1089541)) (node (lf 125906229502117) (lf 125358554284104) (lf 125906229502117) (lf 125906229502117)) (node (lf 99740291233317385788735498) (lf 1130534361507938372) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 3293453) (lf 8781388851895389683734) (lf 3293453) (lf 3293453))) (node (node (lf 385055) (lf 136350985011244) (lf 385055) (lf 385055)) (node (lf 7449485359) (lf 1080990369707851878) (lf 7449485359) (lf 7449485359)) (node (lf 117112082825364) (lf 828753600028393480) (lf 117112082825364) (lf 117112082825364)) (node (lf 3211601) (lf 101165808025632) (lf 3211601) (lf 3211601))) (node (node (lf 954862087049461892) (lf 131956697628784) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1564735) (lf 1130488178797658132) (lf 1564735) (lf 1564735)) (node (lf 61029942616135) (lf 6272568601973985820684) (lf 61029942616135) (lf 61029942616135)) (node (lf 14228553867) (lf 792726999885283370) (lf 14228553867) (lf 14228553867))) (node (node (lf 10805829787) (lf 13422362682) (lf 10805829787) (lf 10805829787)) (node (lf 117111747289221) (lf 1130500274499485732) (lf 117111747289221) (lf 117111747289221)) (node (lf 132507192107185) (lf 675621313334919188) (lf 132507192107185) (lf 132507192107185)) (node (lf 15033524320) (lf 104460584615998) (lf 15033524320) (lf 15033524320)))) (node (node (node (lf 11074183301) (lf 136354475016216) (lf 11074183301) (lf 11074183301)) (node (lf 11879637129) (lf 16644669516) (lf 11879637129) (lf 11879637129)) (node (lf 130305886871693) (lf 138004682096744) (lf 130305886871693) (lf 130305886871693)) (node (lf 3195163) (lf 972878684648833046) (lf 3195163) (lf 3195163))) (node (node (lf 1695903) (lf 125358554054700) (lf 1695903) (lf 1695903)) (node (lf 16040583343) (lf 16845635616) (lf 16040583343) (lf 16040583343)) (node (lf 1126021967331868874) (lf 882806691161735176) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3285391) (lf 747687703466000420) (lf 3285391) (lf 3285391))) (node (node (lf 48930482233367) (lf 12885426230) (lf 48930482233367) (lf 48930482233367)) (node (lf 140200686117023) (lf 1130493676490096662) (lf 140200686117023) (lf 140200686117023)) (node (lf 9076870067985174806694) (lf 7305631306099873546252) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 123154362794038) (lf 7305766433879904206896) (lf 123154362794038) (lf 123154362794038))) (node (node (lf 53330676293661) (lf 1035947767908483130) (lf 53330676293661) (lf 53330676293661)) (node (lf 127007083520195) (lf 1130512369261789222) (lf 127007083520195) (lf 127007083520195)) (node (lf 1126035161941164210) (lf 720657309608706068) (lf 1126035161941164210) (lf 1126035161941164210)) (node (lf 1144034161448697946) (lf 8781560015069509140550) (lf 1144034161448697946) (lf 1144034161448697946)))) (node (node (node (lf 9740205143287027277830) (lf 136349911269404) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 58827831877675) (lf 139654621462654) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449731143) (lf 666607518621007880) (lf 7449731143) (lf 7449731143)) (node (lf 3309863) (lf 999881587628425238) (lf 3309863) (lf 3309863))) (node (node (lf 11879456909) (lf 1144008871808679980) (lf 11879456909) (lf 11879456909)) (node (lf 12953460909) (lf 1130494775062216712) (lf 12953460909) (lf 12953460909)) (node (lf 1144037465621479630) (lf 7305793433487435923464) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 123154362793995) (lf 891802891542118436) (lf 123154362793995) (lf 123154362793995))) (node (node (lf 120407194837147) (lf 1144026463994478646) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115624272048) (lf 93468823470106) (lf 106115624272048) (lf 106115624272048)) (node (lf 62129856929871) (lf 7969759128750899150860) (lf 62129856929871) (lf 62129856929871)) (node (lf 9060565050) (lf 1071961177267748926) (lf 9060565050) (lf 9060565050))) (node (node (lf 1008894837821505680) (lf 139646433312826) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 57730333745223) (lf 138000118644778) (lf 57730333745223) (lf 57730333745223)) (node (lf 69826438225983) (lf 8781442893991406600212) (lf 69826438225983) (lf 69826438225983)) (lf 774704900767711256))))) (node (node (node (node (node (lf 155653) (lf 136349911056408) (lf 155653) (lf 155653)) (node (lf 2617548835) (lf 9371846814931498893376) (lf 2617548835) (lf 2617548835)) (node (lf 44535120437257) (lf 1130514568956166192) (lf 44535120437257) (lf 44535120437257)) (node (lf 1148555360443678942) (lf 999900282278887444) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1138699) (lf 8043645193033766928412) (lf 1138699) (lf 1138699)) (node (lf 90068884532267570048622602) (lf 139652607492186) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14966972615) (lf 7305586267904576503816) (lf 14966972615) (lf 14966972615)) (node (lf 3211569) (lf 7010510430214329516058) (lf 3211569) (lf 3211569))) (node (node (lf 1204243) (lf 1474614) (lf 1204243) (lf 1204243)) (node (lf 12953460881) (lf 1130511267736879112) (lf 12953460881) (lf 12953460881)) (node (lf 1144036915530023070) (lf 882780300735184904) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 9328607256) (lf 999889284209819684) (lf 9328607256) (lf 9328607256))) (node (node (lf 981870491076804746) (lf 17046683702) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1597507) (lf 1130511268944838682) (lf 1597507) (lf 1597507)) (node (lf 69826438324327) (lf 792710505600253964) (lf 69826438324327) (lf 69826438324327)) (node (lf 139647305891898) (lf 107764488405060) (lf 139647305891898) (lf 139647305891898)))) (node (node (node (lf 1138823) (lf 7114014744) (lf 1138823) (lf 1138823)) (node (lf 12148056227) (lf 1035933474525855808) (lf 12148056227) (lf 12148056227)) (node (lf 118760746303624) (lf 138001460625470) (lf 118760746303624) (lf 118760746303624)) (node (lf 3383707) (lf 7010483406417541988374) (lf 3383707) (lf 3383707))) (node (node (lf 81000834017453136196747268) (lf 1144000075715657756) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 130304007577741) (lf 1008926170412744794) (lf 130304007577741) (lf 130304007577741)) (node (lf 14295916739) (lf 720650712538939400) (lf 14295916739) (lf 14295916739)) (node (lf 3547567) (lf 8191102054232423186464) (lf 3547567) (lf 3547567))) (node (node (lf 10182728842672787832836) (lf 16644735156) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 101167217803412) (lf 1130500272888872972) (lf 101167217803412) (lf 101167217803412)) (node (lf 15504007363) (lf 5903624713299868942348) (lf 15504007363) (lf 15504007363)) (node (lf 136349911965724) (lf 891803992664358950) (lf 136349911965724) (lf 136349911965724))) (node (node (lf 87971467526284) (lf 1144046255204073526) (lf 87971467526284) (lf 87971467526284)) (node (lf 117111478853827) (lf 1130512368859136032) (lf 117111478853827) (lf 117111478853827)) (node (lf 1144046262788145326) (lf 891789697402585100) (lf 1144046262788145326) (lf 1144046262788145326)) (node (lf 1008916276754251848) (lf 882809985938522174) (lf 1008916276754251848) (lf 1008916276754251848)))) (node (node (node (lf 1409392645) (lf 136353132675096) (lf 1409392645) (lf 1409392645)) (node (lf 10847144907794593103878) (lf 136354744303688) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 927853687049044106) (lf 1130534361642156102) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 3260687) (lf 8781397859094644441110) (lf 3260687) (lf 3260687))) (node (node (lf 1187975) (lf 981879282807029804) (lf 1187975) (lf 1187975)) (node (lf 7449468967) (lf 136354877751398) (lf 7449468967) (lf 7449468967)) (node (lf 136904298930389) (lf 8191102041038283653128) (lf 136904298930389) (lf 136904298930389)) (node (lf 3318163) (lf 8191210140623480274976) (lf 3318163) (lf 3318163))) (node (node (lf 10256524826167014998022) (lf 112155286782006) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 69823350956087) (lf 1130500273425743892) (lf 69823350956087) (lf 69823350956087)) (node (lf 131407143526567) (lf 7453160222693544607756) (lf 131407143526567) (lf 131407143526567)) (node (lf 12080734314) (lf 7305766430581369323562) (lf 12080734314) (lf 12080734314))) (node (node (lf 12819095707) (lf 981896874993221690) (lf 12819095707) (lf 12819095707)) (node (lf 8412670170696942895236) (lf 1130514568150859812) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16175169712) (lf 6272586620770541846548) (lf 16175169712) (lf 16175169712)) (node (lf 15436177510) (lf 891820483728162884) (lf 15436177510) (lf 15436177510)))) (node (node (node (lf 188423) (lf 131948912394264) (lf 188423) (lf 188423)) (node (lf 12416589961) (lf 9371981929517390020684) (lf 12416589961) (lf 12416589961)) (node (lf 1062962225558880396) (lf 7010393326728413020168) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 3391773) (lf 7969849206241004863510) (lf 3391773) (lf 3391773))) (node (node (lf 2214731789) (lf 16644407340) (lf 2214731789) (lf 2214731789)) (node (lf 62126769446957) (lf 16845881406) (lf 62126769446957) (lf 62126769446957)) (node (lf 1826911) (lf 999900281473581064) (lf 1826911) (lf 1826911)) (node (lf 3187075) (lf 765702103586127908) (lf 3187075) (lf 3187075))) (node (node (lf 48930482233353) (lf 105560230330422) (lf 48930482233353) (lf 48930482233353)) (node (lf 1144019871287591070) (lf 1130507970141470742) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 199018987479082) (lf 7969732107153134878732) (lf 199018987479082) (lf 199018987479082)) (node (lf 139646432886795) (lf 891809488611885104) (lf 139646432886795) (lf 139646432886795))) (node (node (lf 87046201075363972919820304) (lf 136354475016250) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1035937878814244998) (lf 1130534359494672422) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 136905775325369) (lf 7305649324896429572116) (lf 136905775325369) (lf 136905775325369)) (node (lf 1080990361923141643) (lf 972886378143219782) (lf 1080990361923141643) (lf 1080990361923141643))))) (node (node (node (node (lf 548871) (lf 125355868651544) (lf 548871) (lf 548871)) (node (lf 11476967587) (lf 16644571200) (lf 11476967587) (lf 11476967587)) (node (lf 57730333810761) (lf 138000521297968) (lf 57730333810761) (lf 57730333810761)) (node (lf 3162371) (lf 882786896194338836) (lf 3162371) (lf 3162371))) (node (node (lf 614411) (lf 1117002669220233244) (lf 614411) (lf 614411)) (node (lf 94569476931722) (lf 16644833376) (lf 94569476931722) (lf 94569476931722)) (node (lf 44535523156041) (lf 8191029983444245594120) (lf 44535523156041) (lf 44535523156041)) (node (lf 3326257) (lf 828755800259641370) (lf 3326257) (lf 3326257))) (node (node (lf 10134659219) (lf 12886376512) (lf 10134659219) (lf 10134659219)) (node (lf 8855301943827497320592) (lf 1130525561388253192) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 53332689952801) (lf 8191246156226359771144) (lf 53332689952801) (lf 53332689952801)) (node (lf 112159246352408) (lf 855785095410728998) (lf 112159246352408) (lf 112159246352408))) (node (node (lf 18143888236557) (lf 1144034160575987766) (lf 18143888236557) (lf 18143888236557)) (node (lf 13356277955) (lf 1130522264061280282) (lf 13356277955) (lf 13356277955)) (node (lf 69826438291535) (lf 882806691430170636) (lf 69826438291535) (lf 69826438291535)) (node (lf 981890277923356679) (lf 108864000032838) (lf 981890277923356679) (lf 981890277923356679)))) (node (node (node (lf 1204363) (lf 125357210992664) (lf 1204363) (lf 1204363)) (node (lf 12148121765) (lf 1080969471202246720) (lf 12148121765) (lf 12148121765)) (node (lf 58829979623499) (lf 130854635290686) (lf 58829979623499) (lf 58829979623499)) (node (lf 3260681) (lf 7969714098252183502870) (lf 3260681) (lf 3260681))) (node (node (lf 7526974222789667537028) (lf 116560313548844) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1062946280693907596) (lf 1035947768177016922) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 981901281160872082) (lf 6125057697579801018376) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3260743) (lf 8781442900588476366880) (lf 3260743) (lf 3260743))) (node (node (lf 99516339626117) (lf 1867956) (lf 99516339626117) (lf 99516339626117)) (node (lf 16711622837) (lf 1130512367516958732) (lf 16711622837) (lf 16711622837)) (node (lf 130307497435301) (lf 7231790286609372577804) (lf 130307497435301) (lf 130307497435301)) (node (lf 11543863340) (lf 8191327237512327004198) (lf 11543863340) (lf 11543863340))) (node (node (lf 4228128799) (lf 981890277923356730) (lf 4228128799) (lf 4228128799)) (node (lf 125908377182403) (lf 118757993938976) (lf 125908377182403) (lf 125908377182403)) (node (lf 62129856913489) (lf 76972793921548) (lf 62129856913489) (lf 62129856913489)) (node (lf 1144026464867303500) (lf 7969885257028256448574) (lf 1144026464867303500) (lf 1144026464867303500)))) (node (node (node (lf 9463472261) (lf 1867800) (lf 9463472261) (lf 9463472261)) (node (lf 15503515811) (lf 9371981927318366765128) (lf 15503515811) (lf 15503515811)) (node (lf 1679437) (lf 1130534361910591562) (lf 1679437) (lf 1679437)) (node (lf 3227925) (lf 792716003158392854) (lf 3227925) (lf 3227925))) (node (node (lf 1302667) (lf 1144008871808286764) (lf 1302667) (lf 1302667)) (node (lf 12819243183) (lf 136355548889194) (lf 12819243183) (lf 12819243183)) (node (lf 136354476007636) (lf 7010528434717234380808) (lf 136354476007636) (lf 136354476007636)) (node (lf 3539297) (lf 882793494874718240) (lf 3539297) (lf 3539297))) (node (node (lf 86871553228934) (lf 126450682773558) (lf 86871553228934) (lf 86871553228934)) (node (lf 69823216705583) (lf 1130512368053829652) (lf 69823216705583) (lf 69823216705583)) (node (lf 131407143297191) (lf 6272586616372495335436) (lf 131407143297191) (lf 131407143297191)) (node (lf 105562176487478) (lf 891806191687614506) (lf 105562176487478) (lf 105562176487478))) (node (node (lf 14966841503) (lf 1144026463994478650) (lf 14966841503) (lf 14966841503)) (node (lf 56630151028807) (lf 1130534359360454692) (lf 56630151028807) (lf 56630151028807)) (node (lf 2023603) (lf 693635711844433940) (lf 2023603) (lf 2023603)) (node (lf 2031755) (lf 909834883848290372) (lf 2031755) (lf 2031755)))) (node (node (node (lf 1237127) (lf 7084324429206577840156) (lf 1237127) (lf 1237127)) (node (lf 101166211170440) (lf 1867988) (lf 101166211170440) (lf 101166211170440)) (node (lf 5436465223) (lf 630578719991365640) (lf 5436465223) (lf 5436465223)) (node (lf 3277089) (lf 882787995705966614) (lf 3277089) (lf 3277089))) (node (node (lf 3288473609) (lf 1026943871886295084) (lf 3288473609) (lf 3288473609)) (node (lf 91882494649641645491191824) (lf 16846143582) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 12913288357382577569822) (lf 7305766411889671651336) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3383707) (lf 8191147092427720228900) (lf 3383707) (lf 3383707))) (node (node (lf 50031738724379) (lf 1144024264971190326) (lf 50031738724379) (lf 50031738724379)) (node (lf 175926223028272) (lf 137998776270870) (lf 175926223028272) (lf 175926223028272)) (node (lf 15906676941) (lf 747674509326467084) (lf 15906676941) (lf 15906676941)) (node (lf 112159514787898) (lf 999895881279586352) (lf 112159514787898) (lf 112159514787898))) (node (node (lf 123705863954589) (lf 139653278580794) (lf 123705863954589) (lf 123705863954589)) (node (lf 44535120453701) (lf 1130507971483648042) (lf 44535120453701) (lf 44535120453701)) (node (lf 136905708208312) (lf 7305658332095684329492) (lf 136905708208312) (lf 136905708208312)) (node (lf 1144040758518464614) (lf 111057654382666) (lf 1144040758518464614) (lf 1144040758518464614))))) (node (node (node (node (lf 548883) (lf 3892756504) (lf 548883) (lf 548883)) (node (lf 12013854883) (lf 981890278997311552) (lf 12013854883) (lf 12013854883)) (node (lf 119310502125765) (lf 138002266783818) (lf 119310502125765) (lf 119310502125765)) (node (lf 3227907) (lf 909808493958610964) (lf 3227907) (lf 3227907))) (node (node (lf 1663115) (lf 1026943870812553244) (lf 1663115) (lf 1663115)) (node (lf 26941055131661) (lf 2031844) (lf 26941055131661) (lf 26941055131661)) (node (lf 62127843418185) (lf 7010456377123196321800) (lf 62127843418185) (lf 62127843418185)) (node (lf 3244351) (lf 999900282681540634) (lf 3244351) (lf 3244351))) (node (node (lf 10403111059) (lf 125357748813896) (lf 10403111059) (lf 10403111059)) (node (lf 101716973740197) (lf 1130484879725854732) (lf 101716973740197) (lf 101716973740197)) (node (lf 1585320401054597152) (lf 909801898499457032) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 123154362794008) (lf 1071957877524906022) (lf 123154362794008) (lf 123154362794008))) (node (node (lf 88521223397525) (lf 126450951569462) (lf 88521223397525) (lf 88521223397525)) (node (lf 13624729795) (lf 1130493677161185312) (lf 13624729795) (lf 13624729795)) (node (lf 140203907735783) (lf 972878683977744396) (lf 140203907735783) (lf 140203907735783)) (node (lf 1080969471201902599) (lf 118759604551760) (lf 1080969471201902599) (lf 1080969471201902599)))) (node (node (node (lf 1597587) (lf 125357747929112) (lf 1597587) (lf 1597587)) (node (lf 15369412773) (lf 9372026958916594040896) (lf 15369412773) (lf 15369412773)) (node (lf 99739700883462732043010058) (lf 138001863278660) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 3195149) (lf 6493992586751244533782) (lf 3195149) (lf 3195149))) (node (node (lf 647185) (lf 981879282806997036) (lf 647185) (lf 647185)) (node (lf 3288719403) (lf 1144034160576118874) (lf 3288719403) (lf 3288719403)) (node (lf 119311307415701) (lf 8191093033839028895752) (lf 119311307415701) (lf 119311307415701)) (node (lf 3260747) (lf 101165807829024) (lf 3260747) (lf 3260747))) (node (node (lf 810733704834072708) (lf 2031796) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 172627486793770) (lf 137998105378828) (lf 172627486793770) (lf 172627486793770)) (node (lf 1062975421309026468) (lf 666609717644263436) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 136350985707564) (lf 7010555475006696325162) (lf 136350985707564) (lf 136350985707564))) (node (node (lf 4228112407) (lf 1080969471201902650) (lf 4228112407) (lf 4228112407)) (node (lf 117111478853765) (lf 1130534359092019232) (lf 117111478853765) (lf 117111478853765)) (node (lf 1657386792662138960) (lf 6272568606372032331796) (lf 1657386792662138960) (lf 1657386792662138960)) (node (lf 14630871130) (lf 909831585313407038) (lf 14630871130) (lf 14630871130)))) (node (node (node (lf 10000375941) (lf 1144034160575987736) (lf 10000375941) (lf 10000375941)) (node (lf 12416508069) (lf 1144050658216755272) (lf 12416508069) (lf 12416508069)) (node (lf 44535388872717) (lf 138004682096720) (lf 44535388872717) (lf 44535388872717)) (node (lf 3277079) (lf 882806692101259286) (lf 3277079) (lf 3277079))) (node (node (lf 1433735) (lf 1116998272247398444) (lf 1433735) (lf 1433735)) (node (lf 16040452267) (lf 16845471756) (lf 16040452267) (lf 16040452267)) (node (lf 52232909840411) (lf 7305703361494888349704) (lf 52232909840411) (lf 52232909840411)) (node (lf 3457387) (lf 87967910199328) (lf 3457387) (lf 3457387))) (node (node (lf 13745439023113) (lf 139646432919606) (lf 13745439023113) (lf 13745439023113)) (node (lf 96114251527134608856825886) (lf 1130534358286712852) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1071983720075411622) (lf 6272613637970259607564) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 1105974) (lf 972878686393663536) (lf 1105974) (lf 1105974))) (node (node (lf 53328528793625) (lf 15033172026) (lf 53328528793625) (lf 53328528793625)) (node (lf 12027736546106405347334) (lf 138001058676774) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1859795) (lf 7010483405318030360596) (lf 1859795) (lf 1859795)) (node (lf 1080983766665396314) (lf 972885278631592004) (lf 1080983766665396314) (lf 1080983766665396314)))) (node (node (node (lf 9739988966106397196292) (lf 864776894657511452) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 32438747504683) (lf 16644866260) (lf 32438747504683) (lf 32438747504683)) (node (lf 6375989323) (lf 7305577260705321746440) (lf 6375989323) (lf 6375989323)) (node (lf 3211559) (lf 8781541974282720559126) (lf 3211559) (lf 3211559))) (node (node (lf 5436219409) (lf 1117019162968637484) (lf 5436219409) (lf 5436219409)) (node (lf 12953460911) (lf 1130488177992351752) (lf 12953460911) (lf 12953460911)) (node (lf 140202833862815) (lf 8191210127429340741640) (lf 140202833862815) (lf 140202833862815)) (node (lf 3539327) (lf 7305793448880598712356) (lf 3539327) (lf 3539327))) (node (node (lf 85232590831888008332066826) (lf 1035940071326974006) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115691389089) (lf 1130491477735243802) (lf 106115691389089) (lf 106115691389089)) (node (lf 1957999) (lf 7010528436916257636364) (lf 1957999) (lf 1957999)) (node (lf 123154631229498) (lf 972881985465417790) (lf 123154631229498) (lf 123154631229498))) (node (node (lf 123708011454621) (lf 1144040757645852730) (lf 123708011454621) (lf 123708011454621)) (node (lf 48933703852103) (lf 138000118448170) (lf 48933703852103) (lf 48933703852103)) (node (lf 2056429) (lf 7305703368091958116372) (lf 2056429) (lf 2056429)) (node (lf 136355549110384) (lf 122052770775120) (lf 136355549110384) (lf 136355549110384))))) (node (node (node (node (lf 1138821) (lf 16643440664) (lf 1138821) (lf 1138821)) (node (lf 8338730055520019054755) (lf 1026943873228472384) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 118760746303684) (lf 138004682702958) (lf 118760746303684) (lf 118760746303684)) (node (lf 3318163) (lf 5903651740395191353366) (lf 3318163) (lf 3318163))) (node (node (lf 80999653353768227677749252) (lf 8855473069064303984668) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318390292621) (lf 139653412798566) (lf 97318390292621) (lf 97318390292621)) (node (lf 101553901283135817486237712) (lf 693629116385280008) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3408193) (lf 882790196339834906) (lf 3408193) (lf 3408193))) (node (node (lf 14161240211) (lf 1736884) (lf 14161240211) (lf 14161240211)) (node (lf 101167217918116) (lf 1130491476795719692) (lf 101167217918116) (lf 101167217918116)) (node (lf 15101264032) (lf 8191327221019652587528) (lf 15101264032) (lf 15101264032)) (node (lf 16644136984) (lf 8781505954281794551846) (lf 16644136984) (lf 16644136984))) (node (node (lf 720662262378037388) (lf 131948912394294) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15235375299) (lf 138001058627616) (lf 15235375299) (lf 15235375299)) (node (lf 140203773452495) (lf 855760901994168332) (lf 140203773452495) (lf 140203773452495)) (node (lf 918844284475113544) (lf 122058139566174) (lf 918844284475113544) (lf 918844284475113544)))) (node (node (node (lf 872488965) (lf 136352864206872) (lf 872488965) (lf 872488965)) (node (lf 125905692565637) (lf 15302459464) (lf 125905692565637) (lf 125905692565637)) (node (lf 113813212455107) (lf 1130514570432561222) (lf 113813212455107) (lf 113813212455107)) (node (lf 3326221) (lf 6494001593950499291158) (lf 3326221) (lf 3326221))) (node (node (lf 647199) (lf 1144008871808253996) (lf 647199) (lf 647199)) (node (lf 3154468903) (lf 136354878750822) (lf 3154468903) (lf 3154468903)) (node (lf 118761551593620) (lf 7010510420318724866056) (lf 118761551593620) (lf 118761551593620)) (node (lf 3244369) (lf 1071957877122252832) (lf 3244369) (lf 3244369))) (node (node (lf 954862087519248516) (lf 16644866228) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 35738356244535) (lf 1130491477332590612) (lf 35738356244535) (lf 35738356244535)) (node (lf 61029942616103) (lf 6493929530858903093260) (lf 61029942616103) (lf 61029942616103)) (node (lf 1474695) (lf 855785095679164458) (lf 1474695) (lf 1474695))) (node (node (lf 10805829783) (lf 981894675969933370) (lf 10805829783) (lf 10805829783)) (node (lf 125908377182341) (lf 138001058660388) (lf 125908377182341) (lf 125908377182341)) (node (lf 16175186156) (lf 8191029990041315360788) (lf 16175186156) (lf 16175186156)) (node (lf 1867911) (lf 8191327250706466537534) (lf 1867911) (lf 1867911)))) (node (node (node (lf 13221666949) (lf 15301689368) (lf 13221666949) (lf 13221666949)) (node (lf 12416508041) (lf 1117012568046256204) (lf 12416508041) (lf 12416508041)) (node (lf 130305886822541) (lf 6051162634893771505672) (lf 130305886822541) (lf 130305886822541)) (node (lf 3244315) (lf 999900282413105174) (lf 3244315) (lf 3244315))) (node (node (lf 1695919) (lf 136353670332460) (lf 1695919) (lf 1695919)) (node (lf 8781505959783715651750) (lf 16845668388) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1126021967331868826) (lf 891813890416492552) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3309935) (lf 828755800930730020) (lf 3309935) (lf 3309935))) (node (node (lf 48929945346057) (lf 981890277923356726) (lf 48929945346057) (lf 48929945346057)) (node (lf 105565935485086) (lf 1130494776001740822) (lf 105565935485086) (lf 105565935485086)) (node (lf 62129454243913) (lf 7453205258689818394636) (lf 62129454243913) (lf 62129454243913)) (node (lf 126453166161974) (lf 7453340386469849055280) (lf 126453166161974) (lf 126453166161974))) (node (node (lf 35736342700049) (lf 119853881704506) (lf 35736342700049) (lf 35736342700049)) (node (lf 127007486189767) (lf 1130514568285077542) (lf 127007486189767) (lf 127007486189767)) (node (lf 17114800375) (lf 8191075026037589147668) (lf 17114800375) (lf 17114800375)) (node (lf 1080987064931844192) (lf 972886377069412422) (lf 1080987064931844192) (lf 1080987064931844192)))) (node (node (node (lf 9731907717) (lf 918820090991296540) (lf 9731907717) (lf 9731907717)) (node (lf 58827831894059) (lf 15302606938) (lf 58827831894059) (lf 58827831894059)) (node (lf 7449862223) (lf 5682272789415183171592) (lf 7449862223) (lf 7449862223)) (node (lf 3162411) (lf 6272613645666841002010) (lf 3162411) (lf 3162411))) (node (node (lf 10805715081) (lf 9372026947921477763116) (lf 10805715081) (lf 10805715081)) (node (lf 11879686289) (lf 1130496974085505032) (lf 11879686289) (lf 11879686289)) (node (lf 1008928926708908190) (lf 7453367386077380771848) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 16644136967) (lf 8191246171619522560036) (lf 16644136967) (lf 16644136967))) (node (node (lf 120407060603027) (lf 14630469686) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115624272032) (lf 1130496975293464602) (lf 106115624272032) (lf 106115624272032)) (node (lf 62129856929839) (lf 765688909446594572) (lf 62129856929839) (lf 62129856929839)) (node (lf 7114014731) (lf 891820490707484740) (lf 7114014731) (lf 7114014731))) (node (node (lf 1008911880453079196) (lf 136355548889146) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 48933166964745) (lf 1130534359763107882) (lf 48933166964745) (lf 48933166964745)) (node (lf 210015244632126) (lf 855785094202769428) (lf 210015244632126) (lf 210015244632126)) (lf 85765531074584))))) (node (node (node (node (node (lf 286725) (lf 94561624227864) (lf 286725) (lf 286725)) (node (lf 2885984291) (lf 8265060184905422045248) (lf 2885984291) (lf 2885984291)) (node (lf 57730333745221) (lf 138000521101360) (lf 57730333745221) (lf 57730333745221)) (node (lf 1148555360443678910) (lf 101165002719252) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 106507) (lf 1026926278626246684) (lf 106507) (lf 106507)) (node (lf 90068884532267569981440010) (lf 15302656096) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040714439) (lf 7453160220494521352200) (lf 16040714439) (lf 16040714439)) (node (lf 3244337) (lf 7305658335394219212826) (lf 3244337) (lf 3244337))) (node (node (lf 1543675923) (lf 15302295606) (lf 1543675923) (lf 1543675923)) (node (lf 16174817457) (lf 1130512367248523272) (lf 16174817457) (lf 16174817457)) (node (lf 1843297) (lf 7453376393276635529224) (lf 1843297) (lf 1843297)) (node (lf 105562444922904) (lf 7305676356389798494246) (lf 105562444922904) (lf 105562444922904))) (node (node (lf 981871590588432522) (lf 1008926169741606966) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 4765294659) (lf 1130512368456482842) (lf 4765294659) (lf 4765294659)) (node (lf 61030076833871) (lf 7969786150348663422988) (lf 61030076833871) (lf 61030076833871)) (node (lf 900825487650652224) (lf 1071964475802632260) (lf 900825487650652224) (lf 900825487650652224)))) (node (node (node (lf 1204359) (lf 16643473432) (lf 1204359) (lf 1204359)) (node (lf 15369281699) (lf 8855473088855513284672) (lf 15369281699) (lf 15369281699)) (node (lf 118760746287240) (lf 1130525565012131902) (lf 118760746287240) (lf 118760746287240)) (node (lf 3178761) (lf 7305631311597431685142) (lf 3178761) (lf 3178761))) (node (node (lf 112710479126669) (lf 9372026939125384740892) (lf 112710479126669) (lf 112710479126669)) (node (lf 130303739076749) (lf 1117015867520712794) (lf 130303739076749) (lf 130303739076749)) (node (lf 14295916691) (lf 7969714090555602108424) (lf 14295916691) (lf 14295916691)) (node (lf 3162439) (lf 6494019613846566944800) (lf 3162439) (lf 3162439))) (node (node (lf 99516339626131) (lf 139652205281406) (lf 99516339626131) (lf 99516339626131)) (node (lf 34638307581975) (lf 138001058463756) (lf 34638307581975) (lf 34638307581975)) (node (lf 15504007331) (lf 6124985642184786214924) (lf 15504007331) (lf 15504007331)) (node (lf 94567328563244) (lf 909818391173873702) (lf 94567328563244) (lf 94567328563244))) (node (node (lf 1302559) (lf 139654620758070) (lf 1302559) (lf 1302559)) (node (lf 125907571876035) (lf 1130514567882424352) (lf 125907571876035) (lf 125907571876035)) (node (lf 9372026984762097385646) (lf 8191246158425383026700) (lf 9372026984762097385646) (lf 9372026984762097385646)) (node (lf 13691314252) (lf 8191237178713918963774) (lf 13691314252) (lf 13691314252)))) (node (node (node (lf 2483134469) (lf 16644735000) (lf 2483134469) (lf 2483134469)) (node (lf 10847144912192639614982) (lf 1035937872572366920) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 981897982156300426) (lf 138002265931850) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 3293455) (lf 6494019608349008805910) (lf 3293455) (lf 3293455))) (node (node (lf 1302673) (lf 125355868766252) (lf 1302673) (lf 1302673)) (node (lf 7449600047) (lf 1117024664419172454) (lf 7449600047) (lf 7449600047)) (node (lf 136903762026697) (lf 747672311913824264) (lf 136903762026697) (lf 136903762026697)) (node (lf 3473761) (lf 855771897110446112) (lf 3473761) (lf 3473761))) (node (node (lf 10256632915856673923078) (lf 475190) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 34638576148527) (lf 138001058529300) (lf 34638576148527) (lf 34638576148527)) (node (lf 127008828350631) (lf 675616915288408076) (lf 127008828350631) (lf 127008828350631)) (node (lf 16644472971) (lf 7453340383171314171946) (lf 16644472971) (lf 16644472971))) (node (node (lf 14966579355) (lf 1035940071326974010) (lf 14966579355) (lf 14966579355)) (node (lf 8412670172895966150788) (lf 137999715794980) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 2056439) (lf 7010456383720266088468) (lf 2056439) (lf 2056439)) (node (lf 1138794) (lf 7969885260326791331908) (lf 1138794) (lf 1138794)))) (node (node (node (lf 319495) (lf 16643866648) (lf 319495) (lf 319495)) (node (lf 828759099600830600) (lf 136353132920908) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 129756131000460) (lf 7231754255613330292744) (lf 129756131000460) (lf 129756131000460)) (node (lf 3178785) (lf 8191210135125922136086) (lf 3178785) (lf 3178785))) (node (node (lf 3288473613) (lf 139649520484396) (lf 3288473613) (lf 3288473613)) (node (lf 62125695672337) (lf 16845946950) (lf 62125695672337) (lf 62125695672337)) (node (lf 69825498701915) (lf 101164197412872) (lf 69825498701915) (lf 69825498701915)) (node (lf 3219847) (lf 828759099465662500) (lf 3219847) (lf 3219847))) (node (node (lf 1269787) (lf 136352327270454) (lf 1269787) (lf 1269787)) (node (lf 139650795946142) (lf 1130511268676403222) (lf 139650795946142) (lf 139650795946142)) (node (lf 16175177957) (lf 738667311682322444) (lf 16175177957) (lf 16175177957)) (node (lf 139647305891894) (lf 8191246178216592326704) (lf 139647305891894) (lf 139647305891894))) (node (node (lf 87046201075363972919787536) (lf 1144037459110920250) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1035941177416278150) (lf 1130500274902138922) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 16712122584) (lf 738671708118220820) (lf 16712122584) (lf 16712122584)) (node (lf 1080990363735162982) (lf 999907975907491910) (lf 1080990363735162982) (lf 1080990363735162982))))) (node (node (node (node (lf 286731) (lf 136350984929304) (lf 286731) (lf 286731)) (node (lf 12013838499) (lf 139650862661696) (lf 12013838499) (lf 12013838499)) (node (lf 48933703852041) (lf 1130534360165761072) (lf 48933703852041) (lf 48933703852041)) (node (lf 3187075) (lf 891794095449096212) (lf 3187075) (lf 3187075))) (node (node (lf 1155211) (lf 1117004868243521564) (lf 1155211) (lf 1155211)) (node (lf 95668988559498) (lf 139653010145376) (lf 95668988559498) (lf 95668988559498)) (node (lf 53331750412361) (lf 675614717875765256) (lf 53331750412361) (lf 53331750412361)) (node (lf 3359035) (lf 7010555466210603302938) (lf 3359035) (lf 3359035))) (node (node (lf 10403094675) (lf 136352328220736) (lf 10403094675) (lf 10403094675)) (node (lf 12148170915) (lf 137997836943368) (lf 12148170915) (lf 12148170915)) (node (lf 53332287299617) (lf 891787499989942280) (lf 53332287299617) (lf 53332287299617)) (node (lf 1105944) (lf 891813892429758502) (lf 1105944) (lf 1105944))) (node (node (lf 15944730714125) (lf 136354475016246) (lf 15944730714125) (lf 15944730714125)) (node (lf 13624713411) (lf 1130525562596212762) (lf 13624713411) (lf 13624713411)) (node (lf 110620845065368920025317422) (lf 891813890684928012) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 1035933476740448320) (lf 1071965575314260038) (lf 1035933476740448320) (lf 1035933476740448320)))) (node (node (node (lf 1335435) (lf 136352327270424) (lf 1335435) (lf 1335435)) (node (lf 11611185285) (lf 136352327614528) (lf 11611185285) (lf 11611185285)) (node (lf 58829174300739) (lf 1130534361105285182) (lf 58829174300739) (lf 58829174300739)) (node (lf 3293449) (lf 8191075027137100775446) (lf 3293449) (lf 3293449))) (node (node (lf 7527046280383705464964) (lf 12081004588) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1062944631225090188) (lf 8855473103149164445786) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 119311307530437) (lf 6272631650169745866760) (lf 119311307530437) (lf 119311307530437)) (node (lf 3293511) (lf 855785095008075808) (lf 3293511) (lf 3293511))) (node (node (lf 117108525670533) (lf 15436513382) (lf 117108525670533) (lf 117108525670533)) (node (lf 16711688377) (lf 1130514566540247052) (lf 16711688377) (lf 16711688377)) (node (lf 129757741859012) (lf 7305577262904345001996) (lf 129757741859012) (lf 129757741859012)) (node (lf 981879286095626284) (lf 8781623047872106397734) (lf 981879286095626284) (lf 981879286095626284))) (node (node (lf 2080595991) (lf 125357210992698) (lf 2080595991) (lf 2080595991)) (node (lf 117111747322053) (lf 1130525562998865952) (lf 117111747322053) (lf 117111747322053)) (node (lf 62129856913457) (lf 1071933684510752780) (lf 62129856913457) (lf 62129856913457)) (node (lf 1736839) (lf 8191246185913173721150) (lf 1736839) (lf 1736839)))) (node (node (node (lf 10000343173) (lf 868376) (lf 10000343173) (lf 10000343173)) (node (lf 15503581351) (lf 136352864485448) (lf 15503581351) (lf 15503581351)) (node (lf 44535388921925) (lf 138003205521488) (lf 44535388921925) (lf 44535388921925)) (node (lf 3277077) (lf 792716004769005590) (lf 3277077) (lf 3277077))) (node (node (lf 1433739) (lf 8043645201829859950636) (lf 1433739) (lf 1433739)) (node (lf 16040468655) (lf 139654620758122) (lf 16040468655) (lf 16040468655)) (node (lf 136354006204616) (lf 7305676339897124077576) (lf 136354006204616) (lf 136354006204616)) (node (lf 3178857) (lf 891800692518862880) (lf 3178857) (lf 3178857))) (node (node (lf 10134634630) (lf 7114014774) (lf 10134634630) (lf 10134634630)) (node (lf 69823216705567) (lf 1130514567077117972) (lf 69823216705567) (lf 69823216705567)) (node (lf 135805189808295) (lf 7010456379322219577356) (lf 135805189808295) (lf 135805189808295)) (node (lf 105557411676171) (lf 8781541985277836836906) (lf 105557411676171) (lf 105557411676171))) (node (node (lf 8191210140627843104918) (lf 15302557754) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12027628456416746422278) (lf 1130496976098770982) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 2056419) (lf 6125039689778361270292) (lf 2056419) (lf 2056419)) (node (lf 17046790270) (lf 972885277557784644) (lf 17046790270) (lf 17046790270)))) (node (node (node (lf 1368199) (lf 8264916049926136627228) (lf 1368199) (lf 1368199)) (node (lf 101166882275464) (lf 2031828) (lf 101166882275464) (lf 101166882275464)) (node (lf 6376005711) (lf 630578721601978376) (lf 6376005711) (lf 6376005711)) (node (lf 3178789) (lf 891795194960723990) (lf 3178789) (lf 3178789))) (node (node (lf 5435957257) (lf 136354744074284) (lf 5435957257) (lf 5435957257)) (node (lf 11216124835161333678096) (lf 1130480481410842632) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 140202833862875) (lf 7453340364479616499720) (lf 140202833862875) (lf 140202833862875)) (node (lf 3408255) (lf 792723701350400036) (lf 3408255) (lf 3408255))) (node (node (lf 50031738740763) (lf 116561923375158) (lf 50031738740763) (lf 50031738740763)) (node (lf 175926223028256) (lf 1130525562327777302) (lf 175926223028256) (lf 175926223028256)) (node (lf 15906676909) (lf 747674510937079820) (lf 15906676909) (lf 15906676909)) (node (lf 1138746) (lf 882809992917844030) (lf 1138746) (lf 1138746))) (node (node (lf 123708011454623) (lf 126450951569466) (lf 123708011454623) (lf 123708011454623)) (node (lf 48933166964805) (lf 1130511270018580522) (lf 48933166964805) (lf 48933166964805)) (node (lf 16711876792) (lf 8191102047635353419796) (lf 16711876792) (lf 16711876792)) (node (lf 16644137066) (lf 1071967769371410506) (lf 16644137066) (lf 16644137066))))) (node (node (node (node (lf 548899) (lf 105557411676184) (lf 548899) (lf 548899)) (node (lf 15235080355) (lf 8855419045659984740416) (lf 15235080355) (lf 15235080355)) (node (lf 110514274869385) (lf 16845832272) (lf 110514274869385) (lf 110514274869385)) (node (lf 3252619) (lf 81370840432660) (lf 3252619) (lf 3252619))) (node (node (lf 1155085) (lf 1117015863359963164) (lf 1155085) (lf 1155085)) (node (lf 24741897609229) (lf 17047519358) (lf 24741897609229) (lf 24741897609229)) (node (lf 62128917192781) (lf 7231817306008113594376) (lf 62128917192781) (lf 62128917192781)) (node (lf 3277119) (lf 7305766421785276301338) (lf 3277119) (lf 3277119))) (node (node (lf 12013723795) (lf 1080973873812209736) (lf 12013723795) (lf 12013723795)) (node (lf 101716973740181) (lf 1130485979237498892) (lf 101716973740181) (lf 101716973740181)) (node (lf 123710025179297) (lf 972852292208951304) (lf 123710025179297) (lf 123710025179297)) (node (lf 123154631229464) (lf 7305766428382346068006) (lf 123154631229464) (lf 123154631229464))) (node (node (lf 88521223397517) (lf 1080990361923141686) (lf 88521223397517) (lf 88521223397517)) (node (lf 14161600707) (lf 1130494776672829472) (lf 14161600707) (lf 14161600707)) (node (lf 132507192058031) (lf 999900281742016524) (lf 132507192058031) (lf 132507192058031)) (node (lf 136352327884864) (lf 122058139484240) (lf 136352327884864) (lf 136352327884864)))) (node (node (node (lf 1597603) (lf 1035937872303685656) (lf 1597603) (lf 1597603)) (node (lf 15369281669) (lf 1144050657679884352) (lf 15369281669) (lf 15369281669)) (node (lf 99740291179273090748661770) (lf 1130522266879852612) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 3244301) (lf 7305649325995941199894) (lf 3244301) (lf 3244301))) (node (node (lf 385035) (lf 125355868733484) (lf 385035) (lf 385035)) (node (lf 3288719399) (lf 9372026973210245202010) (lf 3288719399) (lf 3288719399)) (node (lf 118761551708356) (lf 738665112659066888) (lf 118761551708356) (lf 118761551708356)) (node (lf 3342667) (lf 972878685319921696) (lf 3342667) (lf 3342667))) (node (node (lf 954848892909928580) (lf 17047126142) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 172627486793754) (lf 1130534357749841932) (lf 172627486793754) (lf 172627486793754)) (node (lf 129757741613220) (lf 6051207673089068548108) (lf 129757741613220) (lf 129757741613220)) (node (lf 1144008872681259052) (lf 7305703380186586021930) (lf 1144008872681259052) (lf 1144008872681259052))) (node (node (lf 6375596055) (lf 136352327270458) (lf 6375596055) (lf 6375596055)) (node (lf 125907571875973) (lf 1130494776941264932) (lf 125907571875973) (lf 125907571875973)) (node (lf 1657386792662138928) (lf 828744804740546580) (lf 1657386792662138928) (lf 1657386792662138928)) (node (lf 15033491552) (lf 972881979022901310) (lf 15033491552) (lf 15033491552)))) (node (node (node (lf 11074117765) (lf 125359358738456) (lf 11074117765) (lf 11074117765)) (node (lf 11208532105) (lf 1144030867275890764) (lf 11208532105) (lf 11208532105)) (node (lf 130305886871749) (lf 138003608305758) (lf 130305886871749) (lf 130305886871749)) (node (lf 3293463) (lf 891813891356016662) (lf 3293463) (lf 3293463))) (node (node (lf 1695879) (lf 9371810775139363586092) (lf 1695879) (lf 1695879)) (node (lf 12819226791) (lf 16845553686) (lf 12819226791) (lf 12819226791)) (node (lf 122610245066955) (lf 792708308187611144) (lf 122610245066955) (lf 122610245066955)) (node (lf 3539307) (lf 8191327234213792120864) (lf 3539307) (lf 3539307))) (node (node (lf 48929945346069) (lf 900825483422728246) (lf 48929945346069) (lf 48929945346069)) (node (lf 96114251527134608588390430) (lf 1130488178931875862) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1108012517094375590) (lf 828750301761896460) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 1138742) (lf 999900284157935664) (lf 1138742) (lf 1138742))) (node (node (lf 35736342732825) (lf 17046683706) (lf 35736342732825) (lf 35736342732825)) (node (lf 12027736546106338197510) (lf 1130507971215212582) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1859763) (lf 7305631310497920057364) (lf 1859763) (lf 1859763)) (node (lf 136354072715354) (lf 999906876395864132) (lf 136354072715354) (lf 136354072715354)))) (node (node (node (lf 79791760533807327459983364) (lf 918820090991263772) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 58827026571307) (lf 16644735082) (lf 58827026571307) (lf 58827026571307)) (node (lf 7449731147) (lf 666607517010395144) (lf 7449731147) (lf 7449731147)) (node (lf 3227943) (lf 909809593470238742) (lf 3227943) (lf 3227943))) (node (node (lf 9731940489) (lf 9371981911925203976236) (lf 9731940489) (lf 9731940489)) (node (lf 16174686383) (lf 1130491476527284232) (lf 16174686383) (lf 16174686383)) (node (lf 140202699612367) (lf 855758702970912776) (lf 140202699612367) (lf 140202699612367)) (node (lf 9059893259) (lf 882795692287361060) (lf 9059893259) (lf 9059893259))) (node (node (lf 85232590957989897477251082) (lf 112157300195382) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 106115691323553) (lf 1130493676758532122) (lf 106115691323553) (lf 106115691323553)) (node (lf 62129856929895) (lf 7305676342096147333132) (lf 62129856929895) (lf 62129856929895)) (node (lf 126453166161978) (lf 999903583229689918) (lf 126453166161978) (lf 126453166161978))) (node (node (lf 123708011454609) (lf 131948912394298) (lf 123708011454609) (lf 123708011454609)) (node (lf 57729796874311) (lf 1130522265135022122) (lf 57729796874311) (lf 57729796874311)) (node (lf 2048236) (lf 792714903646765076) (lf 2048236) (lf 2048236)) (node (lf 1144046255204073479) (lf 1071978764487688286) (lf 1144046255204073479) (lf 1144046255204073479))))) (node (node (node (node (lf 1204357) (lf 139646432886808) (lf 1204357) (lf 1204357)) (node (lf 1315075282931302404) (lf 1117015865775882304) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 972888033719779464) (lf 1130511271360757822) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 3350935) (lf 7010456384819777716246) (lf 3350935) (lf 3350935))) (node (node (lf 81000833945388945089052676) (lf 1117019161894895644) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 95119232770189) (lf 2031722) (lf 95119232770189) (lf 95119232770189)) (node (lf 101553901350691461298487312) (lf 828750301493461000) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3473729) (lf 891797393983979546) (lf 3473729) (lf 3473729))) (node (node (lf 7748434236364146507923) (lf 15302557876) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101167217918100) (lf 1130493675819008012) (lf 101167217918100) (lf 101167217918100)) (node (lf 15504023779) (lf 972852293282758664) (lf 15504023779) (lf 15504023779)) (node (lf 139647305891864) (lf 7453376409769309945894) (lf 139647305891864) (lf 139647305891864))) (node (node (lf 87971467575444) (lf 16643866678) (lf 87971467575444) (lf 87971467575444)) (node (lf 8338874188302428700867) (lf 104464342564896) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1144046262788341966) (lf 7305793435686459179020) (lf 1144046262788341966) (lf 1144046262788341966)) (node (lf 13422878792) (lf 1071978769453793374) (lf 13422878792) (lf 13422878792)))) (node (node (node (lf 1409359877) (lf 1144024264971190296) (lf 1409359877) (lf 1409359877)) (node (lf 125906229436549) (lf 131954818023496) (lf 125906229436549) (lf 125906229436549)) (node (lf 120410282221763) (lf 138001997496390) (lf 120410282221763) (lf 120410282221763)) (node (lf 3162383) (lf 7305658333195195957270) (lf 3162383) (lf 3162383))) (node (node (lf 647215) (lf 864785690750566444) (lf 647215) (lf 647215)) (node (lf 4228243499) (lf 16644866154) (lf 4228243499) (lf 4228243499)) (node (lf 1777753) (lf 7305658325498614562824) (lf 1777753) (lf 1777753)) (node (lf 3293521) (lf 7305766425083811184672) (lf 3293521) (lf 3293521))) (node (node (lf 1237015) (lf 139650057355370) (lf 1237015) (lf 1237015)) (node (lf 35738356244527) (lf 1130493676355878932) (lf 35738356244527) (lf 35738356244527)) (node (lf 57731273252903) (lf 828744804203675660) (lf 57731273252903) (lf 57731273252903)) (node (lf 1474571) (lf 972878685991010346) (lf 1474571) (lf 1474571))) (node (node (lf 12819112095) (lf 125357747929146) (lf 12819112095) (lf 12819112095)) (node (lf 8412670172896167502018) (lf 1130507971080994852) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 132507124990128) (lf 675621314945531924) (lf 132507124990128) (lf 132507124990128)) (node (lf 1867915) (lf 999903577860980798) (lf 1867915) (lf 1867915)))) (node (node (node (lf 13221798021) (lf 16644866072) (lf 13221798021) (lf 13221798021)) (node (lf 12416589989) (lf 9371927886321861476428) (lf 12416589989) (lf 12416589989)) (node (lf 129756131049668) (lf 6124949611188743929864) (lf 129756131049668) (lf 129756131049668)) (node (lf 3277083) (lf 101165136936982) (lf 3277083) (lf 3277083))) (node (node (lf 7600842271574581133446) (lf 119858310889516) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1450033) (lf 16845684774) (lf 1450033) (lf 1450033)) (node (lf 1126021967331803290) (lf 909828288926007304) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3457393) (lf 7010528450110397169700) (lf 3457393) (lf 3457393))) (node (node (lf 18143619751945) (lf 1008911876090232886) (lf 18143619751945) (lf 18143619751945)) (node (lf 139650863194286) (lf 1130496975025029142) (lf 139650863194286) (lf 139650863194286)) (node (lf 197919140266056) (lf 828752500785184780) (lf 197919140266056) (lf 197919140266056)) (node (lf 7113981963) (lf 7305793455477668479024) (lf 7113981963) (lf 7113981963))) (node (node (lf 53330676293657) (lf 1080983764853276730) (lf 53330676293657) (lf 53330676293657)) (node (lf 127007486173379) (lf 137999850012710) (lf 127007486173379) (lf 127007486173379)) (node (lf 16712130791) (lf 720657311219318804) (lf 16712130791) (lf 16712130791)) (node (lf 136354475368544) (lf 999907975236288582) (lf 136354475368544) (lf 136354475368544)))) (node (node (node (lf 13490004101) (lf 981870486714007580) (lf 13490004101) (lf 13490004101)) (node (lf 58827831861283) (lf 14630600794) (lf 58827831861283) (lf 58827831861283)) (node (lf 13893198023) (lf 6493929528659879837704) (lf 13893198023) (lf 13893198023)) (node (lf 3195179) (lf 7010483408616565243930) (lf 3195179) (lf 3195179))) (node (node (lf 11879456905) (lf 1144050656337707052) (lf 11879456905) (lf 11879456905)) (node (lf 16174686381) (lf 1130500272620437512) (lf 16174686381) (lf 16174686381)) (node (lf 1144037465621479582) (lf 882780299124572168) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 85771235328024) (lf 891802893152731172) (lf 85771235328024) (lf 85771235328024))) (node (node (lf 711654513434574986) (lf 15033172022) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 106115624206496) (lf 1130500273828397082) (lf 106115624206496) (lf 106115624206496)) (node (lf 69826572574823) (lf 828759097855049740) (lf 69826572574823) (lf 69826572574823)) (node (lf 9329000506) (lf 909834889216999492) (lf 9329000506) (lf 9329000506))) (node (node (lf 1008911880453079184) (lf 1144046255204073530) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 57729259986953) (lf 138001058758704) (lf 57729259986953) (lf 57729259986953)) (node (lf 210015244501054) (lf 882806691967041556) (lf 210015244501054) (lf 210015244501054)) (lf 116558701756440))))) (node (node (node (node (node (lf 548869) (lf 864785690750451736) (lf 548869) (lf 548869)) (node (lf 2886000675) (lf 1117004870659440704) (lf 2886000675) (lf 2886000675)) (node (lf 48933166948361) (lf 1130525564072607792) (lf 48933166948361) (lf 48933166948361)) (node (lf 1148555360443547838) (lf 855765300040679444) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 221195) (lf 1116998271173656604) (lf 221195) (lf 221195)) (node (lf 783720904639398026) (lf 15033253984) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 16040845519) (lf 675614716265152520) (lf 16040845519) (lf 16040845519)) (node (lf 3260721) (lf 8191102050933888303130) (lf 3260721) (lf 3260721))) (node (node (lf 1812111379) (lf 131953475846198) (lf 1812111379) (lf 1812111379)) (node (lf 16174686353) (lf 1130514566271811592) (lf 16174686353) (lf 16174686353)) (node (lf 53332690018385) (lf 891787498379329544) (lf 53332690018385) (lf 53332690018385)) (node (lf 109960223064088) (lf 8191120071929467584550) (lf 109960223064088) (lf 109960223064088))) (node (node (lf 1286173) (lf 125358956036150) (lf 1286173) (lf 1286173)) (node (lf 5033730115) (lf 1130514567479771162) (lf 5033730115) (lf 5033730115)) (node (lf 69826438324303) (lf 792710507210866700) (lf 69826438324303) (lf 69826438324303)) (node (lf 12886007872) (lf 108863999836230) (lf 12886007872) (lf 12886007872)))) (node (node (node (lf 1335431) (lf 139646432919576) (lf 1335431) (lf 1335431)) (node (lf 125905692565667) (lf 1117019164310814784) (lf 125905692565667) (lf 125905692565667)) (node (lf 1663051) (lf 12751536190) (lf 1663051) (lf 1663051)) (node (lf 3211529) (lf 7453205264187376533526) (lf 3211529) (lf 3211529))) (node (node (lf 112711552966797) (lf 1144050655263965212) (lf 112711552966797) (lf 112711552966797)) (node (lf 792728653582860428) (lf 9371954915616207143002) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14698569923) (lf 8191075019440519381000) (lf 14698569923) (lf 14698569923)) (node (lf 3211591) (lf 7010528447911373914144) (lf 3211591) (lf 3211591))) (node (node (lf 117108525670547) (lf 14631207002) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953526453) (lf 1130507969470382092) (lf 12953526453) (lf 12953526453)) (node (lf 1035953273856082082) (lf 6272559594774731063308) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 94567328596012) (lf 8781559997477323096102) (lf 94567328596012) (lf 94567328596012))) (node (node (lf 2214846491) (lf 900825483422728250) (lf 2214846491) (lf 2214846491)) (node (lf 117111747289283) (lf 10738073632) (lf 117111747289283) (lf 117111747289283)) (node (lf 1144045712428351662) (lf 891789699013197836) (lf 1144045712428351662) (lf 1144045712428351662)) (node (lf 981896878281670732) (lf 882809987549134910) (lf 981896878281670732) (lf 981896878281670732)))) (node (node (node (lf 2483200005) (lf 14630469656) (lf 2483200005) (lf 2483200005)) (node (lf 10847144912193109417990) (lf 8855473093253559795784) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 981896882577490058) (lf 1130525565817438282) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 3326223) (lf 7010555464011580047382) (lf 3326223) (lf 3326223))) (node (node (lf 1433745) (lf 94565114003500) (lf 1433745) (lf 1433745)) (node (lf 11879702699) (lf 9372026979807314968678) (lf 11879702699) (lf 11879702699)) (node (lf 136904298930377) (lf 8781397851398063046664) (lf 136904298930377) (lf 136904298930377)) (node (lf 3490145) (lf 7305793446681575456800) (lf 3490145) (lf 3490145))) (node (node (lf 10256632915856606773254) (lf 119852807700534) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 34638576148511) (lf 1130507970007253012) (lf 34638576148511) (lf 34638576148511)) (node (lf 135805726941383) (lf 675616916899020812) (lf 135805726941383) (lf 135805726941383)) (node (lf 139650057461886) (lf 855777394668585002) (lf 139650057461886) (lf 139650057461886))) (node (node (lf 12819095703) (lf 112157300195386) (lf 12819095703) (lf 12819095703)) (node (lf 8412670172896167501956) (lf 1130525563267301412) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 2023651) (lf 7305604288900155785236) (lf 2023651) (lf 2023651)) (node (lf 2031751) (lf 891820485338775620) (lf 2031751) (lf 2031751)))) (node (node (node (lf 581639) (lf 136355548889112) (lf 581639) (lf 581639)) (node (lf 101166882275492) (lf 9372026965513663807564) (lf 101166882275492) (lf 101166882275492)) (node (lf 1695823) (lf 7305541231908302716936) (lf 1695823) (lf 1695823)) (node (lf 3211553) (lf 855766399552307222) (lf 3211553) (lf 3211553))) (node (node (lf 5435957261) (lf 981879283881033772) (lf 5435957261) (lf 5435957261)) (node (lf 11215908654132681342992) (lf 16845979722) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12913153249393756454942) (lf 1071957875511640072) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3416479) (lf 7305703376888051138596) (lf 3416479) (lf 3416479))) (node (node (lf 32437539397651) (lf 1144019866924613686) (lf 32437539397651) (lf 32437539397651)) (node (lf 1581121) (lf 1130512368188047382) (lf 1581121) (lf 1581121)) (node (lf 16175177933) (lf 6494001588452941152268) (lf 16175177933) (lf 16175177933)) (node (lf 105557411708939) (lf 891809490222497840) (lf 105557411708939) (lf 105557411708939))) (node (node (lf 87046201075363972785569808) (lf 15301689402) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 1035941177349128326) (lf 138001058709546) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16712122552) (lf 8781388850795878055956) (lf 16712122552) (lf 16712122552)) (node (lf 136354878021734) (lf 8781650087062056714310) (lf 136354878021734) (lf 136354878021734))))) (node (node (node (node (lf 548875) (lf 14228553752) (lf 548875) (lf 548875)) (node (lf 15235063971) (lf 8265123235300205346880) (lf 15235063971) (lf 15235063971)) (node (lf 57729796874249) (lf 138001461477438) (lf 57729796874249) (lf 57729796874249)) (node (lf 3195139) (lf 891794097059708948) (lf 3195139) (lf 3195139))) (node (node (lf 1269899) (lf 16644276252) (lf 1269899) (lf 1269899)) (node (lf 1417261) (lf 1867882) (lf 1417261) (lf 1417261)) (node (lf 62127843434569) (lf 8781325793804024987656) (lf 62127843434569) (lf 62127843434569)) (node (lf 3391803) (lf 882806692369694746) (lf 3391803) (lf 3391803))) (node (node (lf 12013707411) (lf 918844287226576968) (lf 12013707411) (lf 12013707411)) (node (lf 12148170899) (lf 1130534357481406472) (lf 12148170899) (lf 12148170899)) (node (lf 1585320401457315872) (lf 8781541966586139164680) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 1138712) (lf 972878685722574886) (lf 1138712) (lf 1138712))) (node (node (lf 18143888187405) (lf 16644866102) (lf 18143888187405) (lf 18143888187405)) (node (lf 14161584323) (lf 137999044902938) (lf 14161584323) (lf 14161584323)) (node (lf 110621361578709332567638062) (lf 909828289194442764) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (node (lf 105560230330375) (lf 111063023091786) (lf 105560230330375) (lf 105560230330375)))) (node (node (node (lf 1597579) (lf 1144019866924613656) (lf 1597579) (lf 1597579)) (node (lf 15369347237) (lf 1144019866924957760) (lf 15369347237) (lf 15369347237)) (node (lf 58829979639883) (lf 1130512371275055172) (lf 58829979639883) (lf 58829979639883)) (node (lf 3326217) (lf 720658410730946582) (lf 3326217) (lf 3326217))) (node (node (lf 7527046286980976582794) (lf 94561892745260) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1062946280693858444) (lf 9371981937213971415130) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 119311307530389) (lf 6493992579054663139336) (lf 119311307530389) (lf 119311307530389)) (node (lf 3342663) (lf 882806692772347936) (lf 3342663) (lf 3342663))) (node (node (lf 117110136348821) (lf 1474666) (lf 117110136348821) (lf 117110136348821)) (node (lf 136352328261812) (lf 137998105182220) (lf 136352328261812) (lf 136352328261812)) (node (lf 129757741858980) (lf 7453151215494289850380) (lf 129757741858980) (lf 129757741858980)) (node (lf 1035922481624170540) (lf 8781650069469870669862) (lf 1035922481624170540) (lf 1035922481624170540))) (node (node (lf 4228112411) (lf 1035933474257109050) (lf 4228112411) (lf 4228112411)) (node (lf 125907840344261) (lf 10738270240) (lf 125907840344261) (lf 125907840344261)) (node (lf 62129856716849) (lf 1071933684510949388) (lf 62129856716849) (lf 62129856716849)) (node (lf 1736843) (lf 891817186803892286) (lf 1736843) (lf 1736843)))) (node (node (node (lf 11074084997) (lf 2031640) (lf 11074084997) (lf 11074084997)) (node (lf 1035923583015338118) (lf 1144024264971468872) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535388921869) (lf 138003608223824) (lf 44535388921869) (lf 44535388921869)) (node (lf 3162391) (lf 8781442895090918227990) (lf 3162391) (lf 3162391))) (node (node (lf 1695883) (lf 8265006130714777223212) (lf 1695883) (lf 1695883)) (node (lf 11745452199) (lf 1144050660901109872) (lf 11745452199) (lf 11745452199)) (node (lf 136354476007624) (lf 765686710423339016) (lf 136354476007624) (lf 136354476007624)) (node (lf 3211625) (lf 8191246169420499304480) (lf 3211625) (lf 3211625))) (node (node (lf 10604437638) (lf 131948912001078) (lf 10604437638) (lf 10604437638)) (node (lf 69823216672815) (lf 137998642053140) (lf 69823216672815) (lf 69823216672815)) (node (lf 1108016365720846534) (lf 7305604284502109274124) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 105562444922934) (lf 855785096081817648) (lf 105562444922934) (lf 105562444922934))) (node (node (lf 1318945) (lf 16644735034) (lf 1318945) (lf 1318945)) (node (lf 98531217785703672605851654) (lf 1130500274633703462) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2056403) (lf 6272613642368306118676) (lf 2056403) (lf 2056403)) (node (lf 1008926172627337306) (lf 999906875724660804) (lf 1008926172627337306) (lf 1008926172627337306)))) (node (node (node (lf 1630343) (lf 1116987276057215004) (lf 1630343) (lf 1630343)) (node (lf 101166882259080) (lf 125359359688800) (lf 101166882259080) (lf 101166882259080)) (node (lf 7449747535) (lf 5682263782215928414216) (lf 7449747535) (lf 7449747535)) (node (lf 3227941) (lf 8191246163922941165590) (lf 3227941) (lf 3227941))) (node (node (lf 3288604689) (lf 1035922479409578028) (lf 3288604689) (lf 3288604689)) (node (lf 11879702701) (lf 1130484879457419272) (lf 11879702701) (lf 11879702701)) (node (lf 123710025195679) (lf 855758701360300040) (lf 123710025195679) (lf 123710025195679)) (node (lf 3473791) (lf 101166076264484) (lf 3473791) (lf 3473791))) (node (node (lf 50031738707987) (lf 13690830902) (lf 50031738707987) (lf 50031738707987)) (node (lf 175926222913568) (lf 137998776467478) (lf 175926222913568) (lf 175926222913568)) (node (lf 15906480301) (lf 8781397853597086302220) (lf 15906480301) (lf 15906480301)) (node (lf 119855827861562) (lf 891817192172601406) (lf 119855827861562) (lf 119855827861562))) (node (node (lf 106113677893777) (lf 1080990361923141690) (lf 106113677893777) (lf 106113677893777)) (node (lf 57729259987013) (lf 1130512369530224682) (lf 57729259987013) (lf 57729259987013)) (node (lf 2089211) (lf 8781397857995132813332) (lf 2089211) (lf 2089211)) (node (lf 139646433312779) (lf 999917870841004112) (lf 139646433312779) (lf 139646433312779))))) (node (node (node (node (lf 77978150488493595035746308) (lf 112155286749208) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12013887651) (lf 1117012567240949824) (lf 12013887651) (lf 12013887651)) (node (lf 119310502125705) (lf 138003608961118) (lf 119310502125705) (lf 119310502125705)) (node (lf 3285391) (lf 1071938082557263892) (lf 3285391) (lf 3285391))) (node (node (lf 42333143932933) (lf 136354743943196) (lf 42333143932933) (lf 42333143932933)) (node (lf 26941055082509) (lf 15435907174) (lf 26941055082509) (lf 26941055082509)) (node (lf 62128917192777) (lf 7305604282303086018568) (lf 62128917192777) (lf 62128917192777)) (node (lf 3350935) (lf 8191210137324945391642) (lf 3350935) (lf 3350935))) (node (node (lf 14161207443) (lf 13691682892) (lf 14161207443) (lf 14161207443)) (node (lf 99517816152213) (lf 1130488178260787212) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101313240) (lf 999873890375827464) (lf 15101313240) (lf 15101313240)) (node (lf 126452897726488) (lf 8191210143922015158310) (lf 126452897726488) (lf 126452897726488))) (node (node (lf 86322065875085) (lf 136354877718582) (lf 86322065875085) (lf 86322065875085)) (node (lf 15235342531) (lf 1130496975696117792) (lf 15235342531) (lf 15235342531)) (node (lf 140203907735759) (lf 1071957875780075532) (lf 140203907735759) (lf 140203907735759)) (node (lf 1144019866924613643) (lf 12348883024) (lf 1144019866924613643) (lf 1144019866924613643)))) (node (node (node (lf 7158066364012550996100) (lf 109958276907032) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 99517413499013) (lf 112163608428616) (lf 99517413499013) (lf 99517413499013)) (node (lf 99740291233317385855918090) (lf 1130525565414785092) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 3260685) (lf 738672807629848598) (lf 3260685) (lf 3260685))) (node (node (lf 647175) (lf 94565113970732) (lf 647175) (lf 647175)) (node (lf 4228259887) (lf 1144050659827368032) (lf 4228259887) (lf 4228259887)) (node (lf 118761551708308) (lf 6272640657369000624136) (lf 118761551708308) (lf 118761551708308)) (node (lf 3178833) (lf 999900283084193824) (lf 3178833) (lf 3178833))) (node (node (lf 954862087519248530) (lf 126459139489894) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 172627285327898) (lf 1130485979774369812) (lf 172627285327898) (lf 172627285327898)) (node (lf 1892455) (lf 6124994649384040972300) (lf 1892455) (lf 1892455)) (node (lf 14228553863) (lf 7969786166841337839658) (lf 14228553863) (lf 14228553863))) (node (node (lf 6375858207) (lf 1144019866924613690) (lf 6375858207) (lf 6375858207)) (node (lf 125908377247941) (lf 1130496975964553252) (lf 125908377247941) (lf 125908377247941)) (node (lf 1657386792661942320) (lf 7305586274501646270484) (lf 1657386792661942320) (lf 1657386792661942320)) (node (lf 15033171979) (lf 999903577189777470) (lf 15033171979) (lf 15033171979)))) (node (node (node (lf 13221601413) (lf 1080987063388209176) (lf 13221601413) (lf 13221601413)) (node (lf 12416589991) (lf 119860458373196) (lf 12416589991) (lf 12416589991)) (node (lf 112713566560397) (lf 1130534363252768862) (lf 112713566560397) (lf 112713566560397)) (node (lf 3162395) (lf 101165136740374) (lf 3162395) (lf 3162395))) (node (node (lf 1433759) (lf 1117004869317263404) (lf 1433759) (lf 1433759)) (node (lf 16040452263) (lf 16845586458) (lf 16040452263) (lf 16040452263)) (node (lf 122610245001371) (lf 855785093397463048) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244399) (lf 999887085186564128) (lf 3244399) (lf 3244399))) (node (node (lf 18143619768329) (lf 918839882200645686) (lf 18143619768329) (lf 18143619768329)) (node (lf 140200686117039) (lf 1130491477466808342) (lf 140200686117039) (lf 140200686117039)) (node (lf 1108016365720617126) (lf 7010483400919983849484) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 119856096297014) (lf 1071957878195994672) (lf 119856096297014) (lf 119856096297014))) (node (node (lf 53328528777241) (lf 1008926169741606970) (lf 53328528777241) (lf 53328528777241)) (node (lf 113812943986883) (lf 1130511269750145062) (lf 113812943986883) (lf 113812943986883)) (node (lf 1728691) (lf 7453205263087864905748) (lf 1728691) (lf 1728691)) (node (lf 1144034161180262490) (lf 909835983359918150) (lf 1144034161180262490) (lf 1144034161180262490)))) (node (node (node (lf 9740205138888510980100) (lf 1035913683047727132) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 32438613270563) (lf 139652204839018) (lf 32438613270563) (lf 32438613270563)) (node (lf 6375989319) (lf 8191020976244990836744) (lf 6375989319) (lf 6375989319)) (node (lf 3260711) (lf 82470352060438) (lf 3260711) (lf 3260711))) (node (node (lf 10805715085) (lf 1080958476085968940) (lf 10805715085) (lf 10805715085)) (node (lf 132504104607919) (lf 1130493675550572552) (lf 132504104607919) (lf 132504104607919)) (node (lf 140202699612319) (lf 8781505937789120135176) (lf 140202699612319) (lf 140202699612319)) (node (lf 1105931) (lf 882795693897973796) (lf 1105931) (lf 1105931))) (node (node (lf 85232590957989897410068490) (lf 136353132675126) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115288670369) (lf 1130494776270176282) (lf 106115288670369) (lf 106115288670369)) (node (lf 69826572574827) (lf 7453250294686092181516) (lf 69826572574827) (lf 69826572574827)) (node (lf 7114014727) (lf 104465953521726) (lf 7114014727) (lf 7114014727))) (node (node (lf 864779649745649808) (lf 16643866682) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 44535120453641) (lf 1130525563669954602) (lf 44535120453641) (lf 44535120453641)) (node (lf 2089087) (lf 792714905257377812) (lf 2089087) (lf 2089087)) (lf 139654620864638)))) (node (node (node (node (lf 1335429) (lf 105557411708952) (lf 1335429) (lf 1335429)) (node (lf 1315075282931302404) (lf 136354744238144) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 110514207752328) (lf 1130512370872401982) (lf 110514207752328) (lf 110514207752328)) (node (lf 3482023) (lf 8191048005539336503318) (lf 3482023) (lf 3482023))) (node (node (lf 81000834017446539126980612) (lf 9371981903129110954012) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318390243469) (lf 16644964464) (lf 97318390243469) (lf 97318390243469)) (node (lf 101553901350691461298454544) (lf 7010483398720960593928) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3506497) (lf 84669375315994) (lf 3506497) (lf 3506497))) (node (node (lf 1220629) (lf 126458065748070) (lf 1220629) (lf 1220629)) (node (lf 828761849185206420) (lf 1130494775330652172) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 15369789635) (lf 999873891047030792) (lf 15369789635) (lf 15369789635)) (node (lf 98966516621340) (lf 891803991053746214) (lf 98966516621340) (lf 98966516621340))) (node (node (lf 87971467575436) (lf 139646433312822) (lf 87971467575436) (lf 87971467575436)) (node (lf 1613893) (lf 1130507970812559392) (lf 1613893) (lf 1613893)) (node (lf 1144046262788341934) (lf 882782498147827724) (lf 1144046262788341934) (lf 1144046262788341934)) (node (lf 13422911560) (lf 130854232637544) (lf 13422911560) (lf 13422911560)))) (node (node (node (lf 2483101701) (lf 1008918473160097816) (lf 2483101701) (lf 2483101701)) (node (lf 8412526040113556504708) (lf 16644636744) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 120410416439491) (lf 1130525565549002822) (lf 120410416439491) (lf 120410416439491)) (node (lf 3211535) (lf 8191102048734865047574) (lf 3211535) (lf 3211535))) (node (node (lf 81605370723245044590002182) (lf 900814488306401324) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449468971) (lf 136355549839472) (lf 7449468971) (lf 7449468971)) (node (lf 53332287234073) (lf 7453232278088559411208) (lf 53332287234073) (lf 53332287234073)) (node (lf 3342673) (lf 855771895499833376) (lf 3342673) (lf 3342673))) (node (node (lf 30238650343447) (lf 105557411708982) (lf 30238650343447) (lf 30238650343447)) (node (lf 69823350956091) (lf 1130494775867523092) (lf 69823350956091) (lf 69823350956091)) (node (lf 61029808136231) (lf 7231799293808627335180) (lf 61029808136231) (lf 61029808136231)) (node (lf 1474699) (lf 999900283755282474) (lf 1474699) (lf 1474699))) (node (node (lf 14966595743) (lf 1035937872303685690) (lf 14966595743) (lf 14966595743)) (node (lf 7822338331541218279556) (lf 1130511269615927332) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 132507124990128) (lf 8781325800401094754324) (lf 132507124990128) (lf 132507124990128)) (node (lf 15436144742) (lf 8781650082664010203198) (lf 15436144742) (lf 15436144742)))) (node (node (node (lf 1105927) (lf 1080990361923141656) (lf 1105927) (lf 1105927)) (node (lf 11879620745) (lf 136354744336460) (lf 11879620745) (lf 11879620745)) (node (lf 112713499443340) (lf 6272523563778688778248) (lf 112713499443340) (lf 112713499443340)) (node (lf 3326235) (lf 1071957876451164182) (lf 3326235) (lf 3326235))) (node (node (lf 1187857) (lf 123156845821996) (lf 1187857) (lf 1187857)) (node (lf 35737416622125) (lf 16845717546) (lf 35737416622125) (lf 35737416622125)) (node (lf 1126020317460381850) (lf 101164197216264) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3482023) (lf 7305676355290286866468) (lf 3482023) (lf 3482023))) (node (node (lf 48930482233365) (lf 125357210992694) (lf 48930482233365) (lf 48930482233365)) (node (lf 139650863194270) (lf 1130500273559961622) (lf 139650863194270) (lf 139650863194270)) (node (lf 61030076604459) (lf 7305649320498383061004) (lf 61030076604459) (lf 61030076604459)) (node (lf 9329000502) (lf 882802289357127728) (lf 9329000502) (lf 9329000502))) (node (node (lf 87045020344130017658339344) (lf 1144034160575987770) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 927851487757353094) (lf 1130525563401519142) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 17114783975) (lf 6272631656766815633428) (lf 17114783975) (lf 17114783975)) (node (lf 16644866187) (lf 108858631127110) (lf 16644866187) (lf 16644866187)))) (node (node (node (lf 13490069641) (lf 136349911302172) (lf 13490069641) (lf 13490069641)) (node (lf 90067113590792198824411146) (lf 131956025983066) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14966972619) (lf 828744803935240200) (lf 14966972619) (lf 14966972619)) (node (lf 3244331) (lf 7305631313796454940698) (lf 3244331) (lf 3244331))) (node (node (lf 11879587985) (lf 112162266251318) (lf 11879587985) (lf 11879587985)) (node (lf 132504104607917) (lf 138001058430984) (lf 132504104607917) (lf 132504104607917)) (node (lf 9371954918371161129118) (lf 7969876220142187741192) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 12080701464) (lf 8191264186018032074788) (lf 12080701464) (lf 12080701464))) (node (node (lf 8043492070650799079562) (lf 1867830) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 869299194036617376) (lf 138001058578458) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 62129856897103) (lf 7010555458514021908492) (lf 62129856897103) (lf 62129856897103)) (node (lf 131948912001031) (lf 107764488208452) (lf 131948912001031) (lf 131948912001031))) (node (node (lf 1008911880453062800) (lf 139654620758074) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 48933703852101) (lf 1130507971886301232) (lf 48933703852101) (lf 48933703852101)) (node (lf 140204310388959) (lf 891813891221798932) (lf 140204310388959) (lf 140204310388959)) (lf 10469212184))))))
set_option maxRecDepth 524288 in
private def p38692 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9d636c865c801700c48568035003e17cc16a808d21b60aa432b85f10bde092c1ae906b06ca0d9c05680a901b206940e581c7037a112c0c384490702096c2de800b04ea2d7c5ac8b5516d22db4148855f09a6239a13ac5ef00c61a1c2af827511f223dc2be88ee84eb157c23a85f104ea0a445ba8bc71792134c2d68ab084eb2e645be8afd180e055c07482748017002c5ae48dd977e2bdc1f88bc08d0f0afc0448c0317862e94623829101de11ec83f400b972e2f945bd8bf717e203bc15c8087021211ec269800a8caf17cc46e8657011a1a1c84582d5212a0aa486dc2110519435e29b83d4a17b17bc85e508b8d0e23742f985ef21ae06948458bb321820aa486cc2d106c9435e86b8c0d212b17bc84a835ca1af1a1c5f18657011a237414785f305ba0aa4168828d006242b45c8808721ae43540778bb32172306a86bc2d10cae0234146802720d6119c83880dd0396315a86ac2b500ca17bc869907e8d0f1a1c0d2865711ba0a745fd8089053e303415981cb18ae41c40e38b7100c606f45d980ef017e18f43068681051e0b9c2f790d386ce0d72343c5ef0d0e420e16a83648d0f1a1c0c3906b1836420c5d9837303ed420e32b88dd053e303414e8bfb17c601941598089051e17bc845908306b942460ca90be8d0f424434390d3161d1a1e32b88dd053a2fec84f82d517c6034c14f8c0d056602242f7835d06ce1a1a869c2611835195e32b80cb21a5195e59a88dd219e43045d980e3010a17cc32b8bfb055a434c0e581c70386315c5b88b9121ae055c86a50d780c641c484590b1017e0aec1288be2a1a7237486782cb0bde434a86ac25f161d434e84a8360a1a31b9432c4657966a237486790c11766038c84582cb010a0a3c2f885ef05320a345e58031006a01148568b910316026c318860d0cae43441b080d90396071c2248c5716e2312c08484d302e5434646e9095219f17cc15582af01220b4486550cd855e432e105828ca19317c42f7903b08ae310c61c8c53070a0fac8618c57218f11fc28150c58dc61a92861c46b00ce06c4359c0bf0c82185435483cc8c2f1b9431f400b82e6196432e86110c2e18fc35980bf001610ca860c1bd0bde0b2c1ba836091bb237460d42758212018c04485f10bde42c405f827304ea27e40b889db0cae1394306866503c142c60848063216142fe2f890b7811e060283ad0750316023459a50ab86ca0b2c1c048dda1262fec2f788dd00d203440698b0f06c242e41b88bb3216e303246ec5ef215642e446e8c0d217b0dc41ae50bb8c1a189403950b98bde06f41b9836091bb424c5fd88dd05222f2c8558bb304c22c3c85bc06101de422c1598089213e072c0e381c318ae2dc45c8907102ae42d608490b3817e42c632090af8c2a19440a150ad83864192855c8dd21262fec04485ef018e033406b82b105aa0b2c5f18c0d05220a4c5e58b3500aa02a40c3835d06ce0dcc5d9868704c22c3a343c68702ba055c5a98b712153042c0a4468781de422c03281df0cca19a4335860d0c2a185c31e86290d0e02fc03c82ed091e314a853c241214b194c36c8676a1470504039864f0dc6189246fc6670dca192246ec8df0be2237246fd09317f6237c2f788e4a12b0dc460d50938122425246fc089212e0d9c46f90930bde0d9415882d505962f8c60680652101428606d8502a13f17bc1b2501d8126407284ec655040e090484dc61b0cf1237e0e581bd18ae139428c88dea13319e405f861b0c89425e2f7835ca10b17c4842509585a20a22849d08b21232ecc60d908f8bde42361b9835ca11706942f881a703522e445b8808f210942261038240a10f140c62b508582260612841c367210341dc629507f85ce41f605f907b8d0241e6371863ca0ef17c407982e70d02183431e80bf08d211ac8375075830e06240c58b53166a41ce02980a8a0e317c423b847320df310c81d8c4aa0db17bc06880d306c941ae2f79069818a1b7606383648c3f187c36e5067846640e2832c5f120c7023c0c250618906140a1afc5cd0b8a15421aec35f01ae0d7282fc5930c0941761d684b48427084c10a85d89ce739cc71e853b1ce1416e2ed9059865a179a82bc4c50bc941560b58190a0a70774405505181b61402311c6230d31188636386210d3e0db2827c6230d320db2826c5ef0bb61812825c11b02321762824d0470bb10bde18482f701b9411e01880330a4d411605281f1033d410e2e685f4a0830b3c143503f8986179281ec01d00660efa81dc09308fa0e4c2245039864e0c6a81bd0371a2a0fd46845037a05234641fc8d06a06b0ba4819c67120631b8c340502f818a032427d502d8bde17d2815c0c901b207e2814c40b07e63432813c06f07bd409603480fb0101408e35590218db2194a107c0cf01aa00da106c20d041e176280fc06f08fa0f7a80ec47f0891406e2ed84f8a0330c64099501780de17942ee83e6a02b121c06e5013822212aa808c1bf09f517ae2ee85eaa01f11a424e451189ca14420ffc0fb00d2106404041fb83fe03140fd500d898e17b2805c5ef13f1402607f830aa00f1b8c35b5005859a169227ecb0709a62c2a27cc4fd01b213e2801c23d045200da800c2d305113ffe2e78ffd8ade17d2374c6eb0dd13fee25184a5006d15ee2bc857b017d3fe619d83329f7f3efc7d6853f1e2d3fde10882cf049d) (ReplayFast.packedGroup 6 0x46062f985cd0b8a16f42a88b6f22cf16b429d8ac0a11b42145b0910722ea036c0de85ef06ba459c0d681b50be217bc5bf908d182d459e842910722ea0b442f7835d06ce06f432b84750b1a2f9c3438b252122459c5bf517f89a629f28bec18702e5459e32b910722ea0b445f3855f10c611d4045858d057217cc2df8c1501e616bc8b3517b85222c728bcc04d2049266e2f7899f133615f44c948638016218c5e95177807a01ca897c5f10bde06b40da8b7717be423689790be90c7002c2f78863211a2e52431c657001616348429177179a157c5ad806308ea022c15c85f301de06a42de8be10b5a41f41488bb504c22be40ab8862a2ef2d6c031847501160ae404882d105120a341478031215a2ddc0d69175172a03bc83e85ad17c145d62f79116a2e72f6c29f8c3aa2e31b94319507da0fa0ba28b7cbd90a722f828b6c53f0a7631028b3c20700ca17c42f78ab122ce183434090d305d945ae2f88b77170e14fc81d8b84a2d303cc5ee51678c7a19ec05f816d0509459661e9149189d458e2be85751565458602a80a8a2bf0224032820721b20a04339915d8dca19f287ed0fd0ce9456e0f98380a293120c47b42e5857217c42d7915305ca09e4555808922662f7461e8b8921b211e48a48674a25344a456050358aee2aba47acbdb160e4364075903491df17bc47788f50aee02da8acc63d0dc618c28abc05701594556046804b0151454e2f789f30aee27b28a8c5f1155a27bc0b5889aa29f012c02681a0a29b00ec8a380770486189400a860d0d4a0f3a8a5c47508f230ea8a4c61502da450a30ec6af017e187432351478ce219e4306861b0c4a1ab487851458c2a450e32080bea28343ac15c85f121da2dec5f78bf315f611e42d78aad13de05b489fc0bf0c7a190430686150c4a1aa4878d0f100ed44f605f83cf0c8244ee37086a8a2730b445f35137838e427a89ac29d051144ce032806717b144b604482b90be244b423785af15822ab44f7827905d21a04306863d0ce202fc86c816d16ed44b62f885ef17ba30f486c84790cf2186c35683cf0712431c6225123848643a6100828ca1b3081c1215085838e23c6035814e8b1b42142c68afd01d243a45cc46d7833207da2c6c00b0cae448c86c8bfd179e2f94103911f058601942f985cd0b8a09842de855118160aa429d82430cea185436b8c050b5623c42c6912984f227ba891d085037a2e640788c04a20f17bc883512187120f52842d121011a195c88f800b179e0b0c032908501ae06940e18b7d010e02fc32086150cea302c29d82430402081c1468be4a10b4484046800b179e195c89690d917ca427c06d9129210a448a894c2070586019489488fb16fa447c16180650cea185432080bf036223dc60350d98bde4362898c53f079d44b6043808916fa2f9483282d1225700c41465123a23e0b0c03285ef017e190430a867506ca0b445f28207225143a62f7912306b94216046908521d244968488b98a243195c88f800b179e0b0c03285f10bde433c5919093010a2f941ae91252256448405f8365019a036c8428b99225a2d7c87481b5217e301c897c1f309fd42160d381a916fa42145af512d8be217bc47d8b7d0362140c603512b840e0b0c03286410c2a19d4894c243224f14ec60551258bde0d7459180e31732448e1b98bfca24302140d281bd017e038c5cc511f8be211d423c911d980640ec600511b81ba00ac0a551198abe0e24269843891f7023c84248f78be217bc281400b8bde0b5400581a506c9239e2d785ad18a102de2f788f111f623da005c65711ce002c16a85ef016e445e0de836491f7160c47d40b78bde441c15f8089219e424c16a85ef04a6096c1ae836506ce072c0e380b7222e1a1c58d8b15163a4374576511797322ee457e90dd16bd1a1e044829301ca002205bc5f1016e11d423d84790d0e445681d8c3e91cf002c867909305aa195c2f788e706c9444e3288140a22311bc5f9510f820604248568b7aa21b01cc0018140a1eb03cc23790f485d70bac05f510b81360b9c884c63321ef1b94341400b8016094c2f790f7037a441e1c0835ca20b43fc05f50fba1f602fa881c6e10ca128962f78a331456160c51251018be616f287fc65121fb1b8432050fb8c8643e68108140a1ef0b5484f50f5817e16bc175c64505d643ce30d8688a1e3001c1e74009857217c4173907f0d02002403180670c1a2d745b3867b20760a04877c55f16d143b6043808916f543ae07980eb1611002e16a85ef00160d92874cb7d035a2d7a873cb7b035a2d72871d0e317754396046819920e5438e1488be6a1c31b8c327400b85aa023486d8657034a072c0e381c3037a239c04482bf00162ee45ac8b7517262f1c077847b216a055c5dd825b15ed437e0468187031202a40298b3c8017195c16a808d21b6239c15f8089037a071c0e581a500162e645af8c0708f6437486f8afca16b018c85a50df84b62ff286ec063007e03a40ab909580e641e605f8bbfa0f21892005c65705aa023486d800b11ce081415f8089037a071c0e581a500da17c42f785cd0b8a0a445df835d049e0d9c173854f0d0240ec306867b0502157c5b480630d0d2efe07780f31751239e0de81c3038e072c0d28be516f62d745fb8b970572021c031847b01de02fc31e860d0d020ae42f7835d06ce0bb432ec5ad17f1)) (q (ReplayFast.packedGroup 6 0x467e0e18364a33b0a2c144803101ae41928ccc201051526062f7898106920cec8cc8a2ea33709c41bb909111ea2c8c14a8bb8a33317bc2e291990bce2b328ccc5ef065a2b328cbc1b9212146568728380a327098c1308b7d05222dd20e9c0f1017e074c24c48fb838223ea0cbc08f0be2065a8c8c08f0be200ec01e8b27168e065e08681970305462e23b847308da443c5c3458da31e17bc0e1918b0b1a0d828c7c2d9231b0b2c05b458d838617bc2c682f306c916360e1858d05b2427a8c5c1c30bde0b7405b918985b20d92872c0f721c9192632486e50c4d461e5bd855f170d13f627e8af2a30b17bc2f984872271460e2e685c50bde46062aa85a6a2f70acc15a8bcca22f445c1c051778712005a8b3c2dd0bde17cc05b82d9213e451606c91398b86168a897c47708e61832894c0f522a941ce06280cb20e5441e88391291626062458b5129831e062c59c510796762dcc0c68b1aa1f32cf40a88b58a1d717bc2cf85a70b52119c17550d5834a2e5c0d381a916f623ec5ae458ba1f201943218677017e162c12448f591ea45ec59050cf82ae01ca847c5f117e240ec5f7508d86ce0bb2835c2070a7e09225e4c6e10ce92ae65ae8b4115f62a5e0a9814094c303ac0728aec91eb0a5c1498bb691df19a436bc6e10c51186e03291768c2b157c5ed46118be211d423c860d97b640ec5ec42e580c602fc87f8146816f17bc1ae80b7001618445ed86570b1a4214306908d179a02242f8903b17b211e42e285cd0ab245a45ad82e50be60d9c1b98b95035200242de8be104f216b429c89ee8c1b17c481d8bd908f22d6c0319169057217bc883835d037a45d41b380db05a244bc5e68089017e18f45ee860d0b5e1a0417640b7a10a195c2c682b90be2019405b906d220e41ac8ba80cd01b60b4436b903b089200840198383071a42b430a8b6716ca2d7423c853f21b219e430d86ad079e0fa41f8808115e1185687685f12076019415c8be718222dfc10384790a7e06b412186750c2a190460a87e381e602fa36bc0b70c22304a05bc06505ca184484286570b1a0ae400585f30b9a171405b82610b7a154436b8b69160e31242d6853b10be055c5d290b905a22fc489488f48daf09842f8903b22da1b5c477822f11ce2ae2375c6eb0d191b5e2f8903b22da423487582b90dae16b48a9827917f11b5e03285ef158e1f8c42f91290b0e2bec5f78b5d17f2423c0a983fd172e2d048a681bd21720dcc59080c70dad02de17286110b1a002c32b85f30b9a17142de8551016e2f0c5e4908d0b5a14ec1548bb7225223ba05bc5cd0be614bc54b8a61211a0aa405b85ad0aea2fe414888ee816f02dc1488bef0a7e2ae2846c0930be217bc8464a618406019415c85f322e63124530824311de16b433882a90c1a0b44340917505d203bc5d24a978be240ec62485ad0a762ae2530c28f0522424c5f842e58bde0d7430890850be217bc1728a6116d22d74049908c94c30b94308858d0016195c2f885ef0b9a171453080932076156454b8bcd211b0b44146803508922b0606c8364952f2b0489c8a96958317c481d809300c60ae41b98a9701b60b442248bef172e00cc1c184790a7e03bc0d490ad07aa1aa48769144952f17c481d80930bde0d9406c8449006a0a345f7853f152d29862f78bf117b602441688289051a45d41478031174a42b407781a9170e0d9404381cb21aa11ec62342e58c222984609800b14c2441c8ba80db019a195c2c685f1089200cc8568bd30b8a17342f8903b0ab217cc2df82b9182214fc56082e522bd29860448611210a163400586570be617c42e685c506e616f42a8908d2302459c86781a9189203bc530903b08f23102887c5f121cf40ec61e508d8be22f6c5f0903b0b5a2f6429c8ac090c703bc0758af48c231634005865710c64234308855f21ce03bc84b8373219d439e32b86110abe460c846886308ea022c2c682b9001629840d281a9035a439c14990cf06e617cc2e685c50b7a154451182e3158214ec5999091171d288e2f78a23144a15f451750e7840e17bc140867b0c1a1a0486982e6a19f17cc2e685c50b7a15448b38bb094c3019415c85ef017e18f4320860d0c2a1a0433a90d906ba0d9c19382ed0afa24f2308d183211a218c032865708ea022c2c682b914c2424c8678611172e06a405f86410c2a19d48478afb04c22fe45db853b0406090a847c065035202fc32086150cea18f4306862502ae01cc0028bf90a76090a308c6570b1a4214045847510c642348c18a61219e423c849910f00ca0ae400585f30b9a17140de90b906e6031c06d81f7030e1844848819316422d0414b8bb704c216f42a88bf915f616b429d815310bd184604585f10bde439c5bd80bf0c7e184432c817309a6140c5fb50cfa12603cc5f9508fa126433c0d4908f172d433e03282b90cba41f2530d183211a218c032865708ea022c842858d057217cc14790cf14c20aa41308bf915f616b4075907d034a06a48739091172d2986867808d051e460c431865708ea022c2c6800b0be617c42e685c505a20a348ba8031215a461486a80ef16e616f42a88bb10b5a14ec5569151158210ac0538a60a30b06a40d68b72a307218c32b8475011642142c6800b23062d7404882d105120a348ba828f00622d5c85680ef16aa069c86a51838abe460287bd0f705d1) (q (ReplayFast.packedGroup 6 0x2c528e4c5f108e611dc5b4903b16cd02d60dc81c301ae032c03085f1064a46445cf80e902ae01cc31286270dc61b9431e864f0c66472405a82b505762ffc5f5919d237a0a341478b270062026c8e6c187030547260e181b9173e055c0d2806123922d1c0828142a39711cc05f51c9838606e45cf80e9038a30940d28061032e2c9c04291a7017d471e5ff832516bd467e2f782cb233d185e00b80bf0c2e183a8e2cbb917ca024486551c1a3822e4214cc20b0531470e03581c9029547061988bfaa37f1a5c35751bd811a0a6c14451bba2b202fa8dcc6e5236f18fc05f5007817e127c803863c8c930b342dd41218c9204828cbc0e901c22e548cb8b1ea36b041c0828b7711f62d6a8d9cbe506622ffa8d8c091059d0a660488299051540c60a99030a35f23bc0ef51ab932a0d24563477b8b9a17142f7877aa3530cc40b84b3d80c203848d44b13807600f459e8b13118e2d0a8d4c09b00ea468636b8634a33704240a05193811209fa8afd065021a068a87bc2c7051943d632280bf08da11cc23b910f1749436e376868f8dce1a3a827c06101d206a40ef8141220619a2818c15d16ad2efe34b863a950f1b0c31c48c7811a03e414f9160859f0844167828c916f0fc45c147798d8618623aec8fb0bde03640e285a30e632db42fc8b708d1b0fdc341c0bf177e01d233dc01d0096068c0c1458d8db2190a1a3d04f0d190b7e5c088fb16c506062f885ef05be1de42c68731068e23ec3ae8bff16c6018c33d8b9f01de06a40c080d701b20714612868317d60a3486d803517aa112415a8c21011611cc83e85a90b4624f2341c0ef0bde02241598683185a168c2d385a90a6e41f48af847717aa152c60f468388f61a0a0c0c8fb0eba2d8c33d8b9f0352018c5ff87310be206140c08031006604340d188c717d622dc5438c2d0d06119c23a900b88923082341c2b3011203bc3414a87973e279c2438c23184a14642858a8693cf17bc4cfc5f3227122de5ff8beb0566022407787310be217bc06d8449184222dc16b8bd522be081c29b82810b3a19f42d490f6916f2ffc5f582b3011203bc45b8c2c918f23ec5b181a901de018c2f8919d051a029c06d82b105a611146168c21011622de23a8683918e41f233dc7310eba2ffc2f881b9030a06048488031021a061c5938b47010a0394021809b0c6618c437286e30d0619ec45b828d05620b4c174893d985a231e2d78c22916f2c9c0428bff17d60acc1408207040a2f545de8253181d208e5ff85f106ce0df40dc818503024244018810d030e2c9c5a3808501ca010c04d86330dca1a0c17382b105661fbe1468bea8ebb17bc170898106f20cb4193893d13ee0d244ce43478b1a2e041a382e186ce208c170900a868f0b7c2c68b81116e1de45be82b70be626041bc834716f643b446382a916ee09841038af3050203ac33d903105cd0d1e3bc858d1702279c5be82b705be17bc16782d316ee2e4403291930eba1fbc4cf834721e91d7615b8349069a1d7487ad0f51711464e5c88b7d0be62e242df91378b5e27d24f3c58d0ef20b7c89b89e716ed44de39890db118f2e042f988b70552094c5bf48b78bde22dc46349e785be1de4398858d13ce0d9c1bc832d226d1cc62f98091011a0aac39851378ef22df42c68b81056e0b7c89b89e10ce21b8c34082e701e62e2289bc9f70b1a2e042f783491599279e2c68b8113ce44068cd900a93cf16344118b8093c30194844824121d22dea4c0c823136116363bc858d22ce2df23bcc2df0ef2163416f877911f317bc1ae837116fd1de63bc85ef15c6208c17c88b791f20d2445b48238bde208c19d8349145d208e2f7899f067e258a311c36b0c461a323bcd00b118e0be417789b10ef2279c8d0477b8aa2155424285a28ef317bc1b081c30ef50b7e3bc858d0ef20b7c4c0877b96fe43045b9918f04c644dc8d488228ef30b7c4c085cd0be61de43bd8b7e8ef3402c4f3894d0ef2464c4d847798ef21df42f889db201617cc1bd82f3060a0c0c0dc89f50302424406e81f313c2139460b847f08c2305424a89c693cf17342f9877b84ba14bc4f342df9302402c8d7910105be2ffc3bd919b85c226c23bdc28f233a2f9447d8b5f17fe46c41be894d0372466c1928253179d0b7e8d882df13620cb44fb42dfa362402c16f82e18686253216fc2e105be0a3c8ce88fb0ef61ddc5b18beb23560a441498bd5177a2c9c1038261032e0a145808b470cfe46440a986e10c5201ca8d8d00b06f226c48d0c94d23270d0c607510196fe2df44c091af17021df4805828f0be217bc8c980c701ae036c8d08b7505220a5c5bd8b1705160b4c00f8b91015217e45c684ff220227d417189b103e60df28d0c981235e2e045be91930efa0a3c129826115e603ac8d08b7701b62e045be82b70ef61ddc80585ef16f60b6c10382850cfe19f437086e50cea1a0c84490d9068614dc17685a90b39464e15b89810ef61df43bb900b051e17bc1448b7b0522464c5ba8af304a603ac5bb8b8f040e0a1433f867d0dc21b9433a8683211243641a185370a760bb45c885a90b3d46be1479093231e16345bd8b7f217244dc8c9882316e646a65aa815715e526064c091a915ad46b660791ab84a6095c5de829117fd46a62c68ae2a34f11cc23b846d234b443c61051a3984211d4616519d811e46728d0c20b0515) (ReplayFast.packedGroup 6 0x2e5c0ab80e9217540c63a681b9038623ec0d280cb00c217c48f791052062055c5cd8b9f23e22cec15e803b021a02fc0c1863d030e1b8c318809b0526478a882d1ef06821d340e181a500c247cc001919102820af488251f580c24252159c2bd05662ffa8f9c3d102ca06040dc81c50386069403091ef217602fc15e827b173e1464611850b13a542ee03090baa3e32c6c0cb8b3aa3df06e48f6c0e90ecf03b45d443d1a3620d043a681b9038a070c0d28061184a2eb45fb80e901120af41e880bf0c7a190437186e10cca19443b38369182e095c60343d1838a17c48f58c47207630fc2358c4e86831d3405a81b9038a070c0d280d901ae034406580610be20d045ef8c25175a46c4074815717ee305c04482bd04a62f1c01f90dd00e6189437186a523d6311c81d8449187e00d41c1838d049e30dc29b83f107a147ae06c80d70bde11c423a8c3f18ae47a62a585a6a19f157c62343418e9a02d40dc81c3034a036406b80cb00c217c4867919717aa2e540ab912f23be47945e6919d051a0a3c0188035030611240c38bdb01160d04372863301362c7c8de8bcf06d20adc83f43418c7e199c05f834103bd479605a91df225e1d340dc8b9502ae070c5ea9197034a018404482bd2129477e01d803d163e065c59f512f8be244ba867c0d901ae17bc86790f188f611b423b90710b4e152c61e50cf8e9a06e40e1806121e21a94371862523be00fc8f290cf173d47968ef803f21e21a94371862523621d340dc806123ca2e5c867c0e9219d479e1628bfaa3cb43c435486e10c8206e40d2806100e2022415e91e5017e03a443191e384ae2e628efd0f10d521b8432081b90386069403091df04a647745de8b9301120af48f151dfa1e21aa43708641236206e40e181a517ce477c04491e51779477e8d88be702ca060406c80d701a217bc2f98209049e09448ef8c130abe44e48e451e580c20af45cd91e381d202fa8f0c36905d9477e06c80d70be217342e285ef2076267c2a751cf8be6170a878c0d901ae034406580610be243c48e788dd0412094c1278c130a6e40ec2248c1918220e0c1fe83ce91bb0364065806100e217c45e1903b08922f041c1838d11ba0f328eed1b117ce094c5db51cf80c2070c87890d72362036406585f123ba2fc48478449239e2fe286bc0d901ae034406585f1184240ec2248c1f006a0e0c86b824ea3bb0224878874d0372069406c80cb00c217c415e90dd174a40ec2248bb11746473e1c183fd079943c68d8874d02ca06040dc81c3034a022c878855f17d62e5c1628be704a643d686e8bb6a1e3018487890f50a6e44848e4854b1782094c60851c99796094c60d50f581b2035c06885ef049e169c1048bcaa1e3022c8d8874d0372070c0d280d901ae17bc87a85a7011646c403085372242152c60f8ba321e22fba87acc2d17662fec878c2bd21b91d3605a8165030206e40e281c311f606940308b5b16ae2d8c5b691b101d247245ae8089057a02fc31e86410dc61b8431286a921e22da42af874d16e143c606c80d701a2032c03085f1207611245b3803507060e341278b650a6e43a61f883ce8e9b036406b80610bde169c2a5853716ce2dbc1fe90f0828b142c24f40b5837207140e188fb034a035c03080b5028a2d5c5b18b6d01d20b048e4874d239e02fc32086e10cea1d8e06b80cb211209048748b5c8e9b23ec0e1814516c60b040dc8b5701d202d40b2818100c20df45af83690e9a1d720a2c1b900e21d8c0a280e910c62e620a2c0b50372071447d81a500c2051416090a32062055c59d8bad032e2c6c04291db0cf21b0c87a51db81ae032c8448241214b43a45cb50a380c2443436186790482004400290a28ec702d40dc81c5034a035c0658061028a0b048528763175a055c88686c30cf2422412091d9a1d22fda886c0610c5a195488650a5828a0b0405a81b9034a035c03080e901c22c6c0cb91bd16762e5c0a98105211242940a04763828a0b0405a81a501b2035c03085ef0ec61b6432186770482091c0068537017e169c8ebc47b20e11d8e0a282c1016a05940c081b9034a036406b80610bde475c8e891d90ec6476c17e85a313462ecc2ba857b21fb43f412351db8bde254c8ce88bb04f22e5a8ecc0b503720714272851912f9475e3358653028a02d40dc80d901ae17c42f7898b23aa17e44ad8767060a168c5d94145816a070c0dc81a500c246445cf80e902ae01cc31286e30c9e05128eac5f10bde262c19f8946a3a72e9481d8ba2a3a3194c0d2806102ae05121aac0bf06aa190c36c8694a39b2e5c14c8b928ecf069406580610be2055c0a081df0206473205ac0b502ca06040dc81c311f601842f78b5716c603a416091d106fa471c1b4875d0ece0d243cb475d91f606e45ab81c316c60da40e28b6d2392069406b85ef017e41fc31e828f0dc646743408b5d05da09e42d4875d136d474647d81c516da47240e18b63058206e45ab80e9034a036406b80cb00c217c48e780bf0c7a1b8c31891d1162a00ec8e99031166e04340c18187013a112c2228b69089e2daa8e9c8fb23a22c5401d81c516da47240e18b63058206e45ab80e9034a018406b91cf212942ee85d863ca3a323ec0e28b6d2392070c5b182c103722d5c07481a500c2035c8e780bf0c7a1b8c3128197166e00f40ae8072a39f02240428b5d237a)))) (q (q (ReplayFast.packedGroup 6 0x6fc0d2806101da11ac85750b1837e021c0d280610be240ec5d2842f175203b4857c0bf0c821b8433a91daa0332e340df8b7296730c942f78945067e260a19ec245016a036406b80cb0be217bc5bb8b9522ea06fc5ea8bdf067a193c2698bdb089200d41468bcd066225141a189d48c9f17c42f791d506760d0c4ef433d848a2e540df8bdf225e035c8ba8bd5016a2ddc04381a501b2032c03085f10bde0cf45f185a30b52193c5e6828d051200d4147844917b6134c4ad82ff179e03ac15b82ea92b717c42f7895b14320d244d5464f848a2e5406b917517aa02d45bb83311352035c1228b9522ea2f5415e80d90bde0cf45f185a30b5206fc5ef912f03d2193c5e789d386ee2f4a327c0b516ee021c0d280c50196018407582eb051e0a4c1488b1f22c22ed219ec245172a06fc5ef80d722ea2f5405a8b770bde17e419e8bcd0aff0cc44ea433d848a2e540df8bdf01ae45d45ea85f9058a44bc05a8b77010e069406c80cb00c217c42f7828d051200d4147844917b6134c50c8bd306ee2f3c075907e848b091419e857f0c9e42f45e9464f867a036406b85ef0be644e405b457f82ae03a4030857f0cd21b84314865100e6055c0d280610006050a2bfc9d30396055c07481a500c207940ef81871672193c32986e30db2189434086430cee01cc01c8001000a00ec2bf8c070a1630122bfc1a501b2031406b80cb0bde0ad417382ed017e090c14785a90afe02a42d18b3496730694074815703be061c85885ef06ba073c4e98381016a01848578b750286040c0828b3900b24062858c9d302ae03a405a80d70196018433586250c521b8c370864f0d0a42bc5be82b505ce0a3c148828916f542be0d2810902852f5e147907293a7072c0ab80e9016a069403090bd16fe305c08489d3177619ac31286e30c9e050a4e9c0b516fe021c0ab80e9034a018414c8be721620aec05f846d08e611dc8878c128cd701844e9433d848a055c07480b5034a018419e866b17ae42bc5c08bff0212466c827864f030e062c3719113164e189403a88c7007e2ef2857c1a5067a19ac0ab80e90582428a335c33d039e04f405a81cd048a055c07481a501ae01845bb8bd50212466c335904f0ca22c7c0c381890dc22cfc3499073215e2f3415e90f186620d4219ec245067a2b72857c28f00c246f414e8bcf176a0adc01f82e700e61b5c342466b816a2ddc043824502ae03a40d280d70196062c0ef90790cd60cc436c8bcd0c6e0a24147803b013541e60848087206205c219ec0b502ae03a40d28061064a2e04084833d030e42bc0ef433d816a0c945c080870fde03a409e81a5018a032c030911318460e1c01c803b007e01045938bbd183a02a405588c7051e115c8e38c21056a11a483f424582ae03a409e80b5034a031406580610bde0d9c122835d067a0c945c0808721e2444c3f78c23070e00e401d803f00822c9c5de8c1d0156231c22b91c718420ad4234907900f10e1e05a8b810212021c0e7813d039a055c07480d901a2032c03085f10bde01d431286e30c16005c1c1844909f2308428d83870712307460f841307bd1fbe06b80cb0402081c3f75113a226308a878c0b50bde0d741928b810212055c07481a500c2061c87881e1215f42bc334511387d2036406883f70806307c60e910587160f7a878c1cf016a17bc1ae813d039a17c41a050318be217bc32c86e50cce196e0f083418a0a13e219ec3670bde09141ae815717aa0cec1a18826848b055c07480b5034a018419e824516ee021c8cd864f0ca61b8c36c86250c860d0405f865b176a274e01f80728cb703a406280cb00c201cc01c803b163e231c0548bcf053a45ea1e8c03b13a50d0606c80d70be217342e285ef0c2244bc5f18bdf0b4e072c5ea91d505c210bc5ed903b0aa909160ab80e9016a06945eb834116fa09145ba829907a22dea122c15701d202d40d280d901ae01842f782032146443416186c3172219e41224341834a2f5c1a0815701d201848cd864f0dc6189432d8b23007601ca5ebc15701d20ad4851465b80c2055c0d2919b0ca61b6433b864f0dc6189407480d901ae17bc32d90a300e60b0c002803f0e9a09161228a8d8a6e169a4e9c18b01351d365fd82991795196e0ab81a501d20f4615d90a2867b0cf40e780b5033e0d060308157034a0d048cd864f0dc6189432986d90cee055c07481a501b2035c03085ef214601cc15a82bb0586001401f91c5048a46f429b85a717f50d060ab80e9016a069406b90a3056a0aec5be91bd16f50cf60e780b5033e061c0ab80e9034a036406580610be22ddc04381092336193c32986510dc61b6437086250c86196c0b88173067a2f6c81d844508ae2f645ee8bd707ee010403a433d810e06942698bdf03962f54170833d085e02fa05ac1a501b2035c06585f1038607140dc80b50e9a0d041e8919717aa2f7c5ca91df23ca2f348ce828d051e00c401a81830892061c5ed808b13a60da45e791d1237a1b6458f86370135274e0ab91df232e077c827866b236a1b6459f8637032e026c58f43d18372071406c80d70bde46c41e887b721e2274a3dbc089172e14645f9850b0f6d274e1e891b106821d340dc81c503860694030903117d62e5c074815713a602fc32091050dc2000c88949d3a3622e5c2f7851917e6142c546834b13a544163a681b92362) (ReplayFast.packedGroup 6 0x2c72509c5f909a613aa4f0c5f10bde2fac5f885f909a62aba349c0d901ae032c03085f1084e112401a8383071a0a345f68bcd10e6423a343c58506a2071c2f885cd0b8a1a1c81d85590d25258e29f90d890e714fc8744693819603642f88351038e06ec23d81a500c2021c05f868708920e0c81d86410dc21aa43498b9517522e8c1fb91308d2709141a881bb0a32032c2f880d9038e11ec0d28061010e02fc3438445089640ec31e86e30d6e17bc34985f9066227cc4f2850b221e1d8e29f8bdc8d27308c60f850b07ee1262343cae30be217bc2fc833113be1a162698ae68af717c42bd8b9e8c5b157c4ed458586a206ec8f6457b974a0cc42af84d313b50d5684c824286a3000456a433d96e217c42e685c5050a27b433e85590dca40ec31f8b6908ea02fa122c00103922d6c1a880b516aa021c0e58b63058206fc5ab80e90b8a069406c80d700c217c42e685ef048a0b84327833d16e2169c29b82430aaa2dac33c903b0d862da43228469017d0cf61a880b516aa021c16080e9034a018419e86790d86191405f842f08de11e48878b68867b0b04121853b16dd091600081c916b60d4405a8b55010e072c5b182c1037e2d5c07481a501b2035c03085f10bde0914121853706aa169c5af8b710a7e2d9c81d8b6908ea02fc31e863f0dc61b94318867d067a2d74198855f05090d561a880b516aa021c5ab80e916c6069403082dd06fa260484b8b710b0a288a1a8c0d701960804103828d16b9091603080010392072c5b180b516aa2d6c0df8b5701d2091404382c1034a036406b85ef0cf219c436186e30c8a1a041a891c706fa0bb44c085a90af6168c5b84351839200040df8b5701d202d45aa808716b6072c5b182c1034a018433c86c30c8a02fc33a86e10d2619fc31c80d901ae17c42e685c50bde0cf45ae820706620d4c142858716e2169c2aa8b6b207611a45b4433d816a07245aa8087037e2d5c07480d701960a248de828f07a22c52122c0870582069406c80d7019617c43b186790cea1b0c37086450d2602fc1a8833116ba0a3401a844916d211a45b54001834a035c0308245067a2ce434282c1064a00041aa862d01c21a1c0df896323b62c6c33a91bd0dc22e5c34990f08d0f0c9419c813d016a07344398109064a0b0406c80d7019601842f7894506621a1c12382410a6e080410185a7051a47145db8bfb164217e446381e912cd1a1e0d291d08c5b0c94000810905820ce409e80b5034a018431681cd10e61a1c10191e48c5b069419282c1000201840df896323b619e433a86c30dc218b434983510662473401f8ba900ee103c5d8495d8be211d423c91d290e70ce405a81cd182e301c1bb895b150e24fa1aac245067a2ce4342832500020b0403082dd01d621cc1aa896312ba315a4b1c32500020ce40df837d12b642bc4b1495d810e0b042f885ef12ba2fdc198894712a6465c4a6495d834a036406b80cb0be20a341448035051e112483f8475188d0d5603082c1064a03ac4398001010e02d40d280d7019625144ae85f908f60d524aed08123822336147828890e7036406b85ef0b4e168c29b85a92066091a000c2c1016a035c065901913c219e436186450c5a02d40d2806117122e3c076846d081e02fc00080768d0f035c2f7894506624714343837712b6259c0b584e510e607ac4ae468797ce0a645dd4685816a1a145c08245173e0cf43f7813d01ae47dc8da8b3900c2478c6078687214a30b446691c701d6425a466c0d90bde035c2d185a7019617c42e685c50aaa40ec61084d31356284c17e8289119a09e45f550a5816a2e0404387ef027a069406b80610be20b0c23d8a23238e47bc12186790d86191435680bf23e603846108b2709a646f4509855f17d5288e161806101d602fc31e86410dc61b84340867505da090c2d485750a6e288a343c0b51702021c3f781a5018a035c065806103d20ddc8e380eb056a425c616847b20fe0a3c1448beb0d0e0a4459391611779425e15a80d901ae17bc2d385a30a6e16a41219033a0660bb2342c0d7048a2ce419e80d90bde45d484b8685056a0aec1618b99172e2ecc84982ff0b451a1606c80d7019601842f78b9b06e22e6407591d51766169c2d185370b520bb434286e10cea090c86c90a4a3f70a345cb51d58ae602da59cc245016a035c59c91f723aa2e048ba8b72a3ef06fc0e58b9ea3ab035c09e8245167246d41b3833d01b2032c2f7909723c647dc15a82bb058647548e351f78fde042404381a501b2035c06880610be217bc61180ed08da02fc31e863f0c821b8c37286e10c4a183c32c86b10cea090c29b85a7185a14fc60f903b1842134c0b9818723ee0e0c00391f987c20fa403b51f7818a032c0308017086600e401d844b01562c9a8f9c0d9019617c481d8449183e0e0c23b83d4a3df14ec61451e38fde04240d2806123c647968e88240a3c7036406b80cb0bde0ad415d82c317fe47565f58c2d05120bf42d151d18cf21b0c32a8146a36b30948ba8bac96732ce419e5197834a036406b85f1232e091c33c86c30c8a02fc2178587188e315c81d9182a32f036406b85ef0a6e160c2d38c56950f021c16080d701960184198816b17ee0a3414491bd04020a3c598824101c200ec04d8a870cf142be19282c1215d45ee103833121630a3c13f50af837e021c8588ba31752)) (q (ReplayFast.packedGroup 6 0x2b8c2bf8b91176647040dd81bf16e2315c0849071017e18fc32086e50dc21964354817709a6312c81d844918860e0c1c68a15879a0fc461c457f80c202d40008579001646c41a88ae321da069406c80cb0be20b8450a855f127a02fc32086e10d5228ac2bf8b87207611245c288b787060e3445b83cc945724f406c80cb00c217c42fc85830d2606fc5d2903b08922e8c1c1838d079e0fc45d0469381b2032c03085f1188e40ec2248c3f07060e34349493d8be2257423d893c8aff17bc2bf4a15a1da06942f78b9716f644440dd81bf017e2d745fb8641021217e43708651028e0cec4ea493d88f206fc511465da076311a2c0c1a5234e02fc32086e10d52435a140c00123622fac05a90ed01b2032c03085f1007e081400b82810706157c80545798002036406b85ef239e168c0058a150af20da449e4579a39e000406c85ef01ae168c00581cf06fa285432e91b106a202d487681a500c2420405a8001236243b40d2806120fe17bc2bc8581145d197606c85ef01ae168c49e82e313020b8c06c85ef01ae168c00091b10cba26dc2bb8bfb0522472232ec0d90bde035c2d180b5000246c48e082790cb928560e7800101b217bc06b91cf0b46002c1be91b1016a17c4898914b146628544d98a2b04f22fec5bd8beb0bf205bc0b5834917ee07245ae8157209d452e8d88369235a2faa898c001236203642f780d7239e168c0058351039e0df405a81a500c244c487685ef05d628cc4d98a2b0b0e4704616513186d230b4898846f08ea11e48d25131816a00048d890ed034a018483e5115a296310c2388c4aa1d330940e48b62a15f0a445f54a878c7a02fa46ac00500ed22f645e88d5069222c21e8c369066222f21a8c2b3056e2faa122c0bf20fa18f4371868123c22fac1488bbc80030d440dd8001172a03a405a8b77010e2a1c0d28061048a2f7c89780bf0c7a1b8c35b80d90bde035c1e885a30b522f845ee90998a16103c24f4001950e036406b85ef07a2169c29b83510376091405a806100022e345d6808701d24264852c0d90bde035c2d385f10b9a17142aa8c4f207611a46235099834a02fc32086e10cea035c065835521b24762000ca8701b2035c2f783d10b4e14dc1a881bb016a069406580610be200045b980e92316425c1468035040211241aa808b170d425e8768b7b0ecf081c1aa4001950e036406b85ef07a2169c29b83510376069403085f1010e000483d876706aa11cc23b91d2a0f7035c0658201040e47ea000c08700022a1c06c80d70bde0f442d38537034a032c03085f10b9a17140748555079240ec83d820100220014103828d211e11cc26980bf0c7a18fc32086430dc61b9437086d90c4a196433a86c100e605dc0b982470692075c274507b86aa11b4819c473188930de05f8369167341ec1764ad587ee127a3f7c33113ad000654380d901ae17bc1e885a70a6e0d440dd81c7048a00040d2806105be2e7c3f78c25010e03a48d38354950f03642f780d707a2168c1a881c701962a1c16082b505762fac3438bfe950f03642f780d707a2168c1a881c701962f5415e82b7179a2f3c343c2fd05110f461a881c707a216162c282c3058a2f522c2cbe3058230b21e8c58506a206ec0e38245016a069406b80cb00c20f445f18b91176630b462b9071010e02fc31e86e30cda1a1c5fd828d05120804105828f17961e5e01f821e8d0f02d45c88087034a018483880bf0c7e1b9433e865901b2031406585f10662081c13f828f20ea05c40ba801309a6312c81d844918860e3461c83f12186314a1e8c58506a2071c12280b50be20f445ef8c25171a1a1c5fb83310f2e11d423c8a23a22a311a3cbc68717ee081c05a8b8d010e069406c80cb00c217c405f863f0c821b94370867d0d520a142af8c472076112461f8383071a14fc349d0e9186d1a1e05a8b8d010e069406c80d701a2032c03085f1051a00d4100820b08922f1c623803f08ea0d5405f85370a7e18f461f86e30cd50f462c283510376071c0d280610be217bc23d83d106fa1a1c3cb8087017e190437086a90d26288c5ca8bd517b62f3c2fc8a869447288c0e381bb06fa035c06585f10bde080410187ef051a47142fc8b9717e22a1e1b484d31431288e23d81a500c2021c0e381bb06fa0d5429f8ad50bf22a1c5118ba509a6193a56ac53701b2035c06880cb183e2fac146803507cd2a1e2fc8a2306d22a1c3274a23810e11ec2f885ef1432288c543c4d318051e5e1a881c703760df423d80b5034a035c06585ef16ee2e045b98b7d16f617e41b4828d0f2e0804511468786a2071c0dd83d106fa11ec05a81a501121a1c5bb8b8116e62df4103836914450f4623d8585016a069406c80cb00c217c41e8818116ee2a1c8768b7b230e02fc2af903b089219048b58b8507060e343708b830d5243a2543c0b5034a036406b80d10196018414691bd006a080458b8085007602fc1aa863d0a6e14fc3718b850cd718948fc43d186a206ec06b80d101961a1c1e88b97051a00c40a643d188f616140d28061010e02fc32086e10d521a1c34986430db21b0431e86e30c4a18c41a881c701ae032c54385f90cd6134c5f88289237a0a3c1e88b2c950f021c06b80cb17d60a248de828f07a22c9a335c58506a206ec0d284e90a162fcc05a80d70be217bc8de8299033e22440eb818b0cd6) (q (ReplayFast.packedGroup 6 0x45840bb8011020e09fc5a4828f00ae02a25dbcb9703122d025d0cb13030e02d400091b121da0d3c0d28061028e408c05f863f0dca19f432c8009018a032c5d0833122ea05dc8d28011232e09fc14780a921be0fdc5974ba1830e02d400091b121da0d3c0d28061028e408c05f863d0dc61adc3128009018a032c5f98b9707ee062c59088c700a602ac5db844b007e12640eb80749627061c05a8001236243b41a781a500c2051c81180bf0c7e1b9433e800905ba05ac8ba91a51742001401f8b13176e2c745eb827e974302d400091b121da0d3c0d28061028e408c05f863d0dc618945d08519039246d48e48ba916ae2cec1fb815300e947260b480b5000246c4876834f034a01840a39023017e19043708651239146d65d08519039200048d880b521da051c811834f034a018405f863f0dca19f40b580090c821b848ba91a502d2061c32891b4974317c42f784f9174147360a98142a39306248d68b36a36b02d400091b121da06948df91ad16362e5c8da8b92a37f2d7458a8b59236b41cc858c205216146b60308157028546960c58b971726081414a827e974300240a380b502d645d40c38339039a2e840c4818b234a17bc5a78b5316a2142c2fc89e4a34b002400085d10216465c09982570635466e06c80c5019617c422280ab165a134c5985197800246c40a39023069e02d487681a500b6014c8b08b28974300048d8814720460ce41a780b521da069406c80cb0be22ecc5cb8bad22c215ec5d0917d871a11228bac2510001306686f83fd04ae306286fc0b5000246c4876834f034a01840a39023017e18fc37286590c7a1b8c3128009018a094403b8003007600fc0b88b9321be2c728b0c061200d452e030803900ed44fe5b68b51166204240c68170a26300048d880b5222306048c38b908873157c21c5079816a00048d88b7b034a018483c4891800246c45cb80b516f606940308b21033e062c4488bf720f307245ae8157233641e419d81de912317c42f785f909a6224286bc1a5037e284c5fb5023857a479a803c9bd017d2dbe2f789d4937b18f4371862500c21a4e02083f100ed0e1e09a9106869f051c23c846b18a50d160ab9078828f0f2400091b1016a036406580710be217342f9814708ee11c42358c4f17e62e246288c4503960ff42248c23071a0cc420f852d1379051e06c85ef01ae168c2d485a70a6e000405a91b121da069406580610be20e1c0a38bf918a20af41fb80bf0d76190424d86e108961aa422283cf071231220a3c38701b217bc06b85a30b52169c29b80b5000246c487681a5019601841fe86bb16de1a4c1e990ed034a036406585f10bde1aa435586e10db2190432980bf057a2e5c5bd8bf30376126c5ae844b021211140a38bf1069e0d1426989de8d27018406580d9034a00048d880b521da035c2f785a70a6e0e1c1fe86bb0b4616a480381bf17ee1a4c627500796de018406580d9034a00048d880b521da035c2f785a70a6e0e1c1fe86bb0b4616a45cb8ba90d270af424f80bf0a0a191c8df869296df018406580d9034a00048d880b521da035c2f785a70a6e0e1c1fe86bb0b4616a42f8900716de127c28286930d521b8432080bf057a13e45fb469380c217c42f783cf071213e43494b6f87fa0e1c06c85ef01ae169c29b80b5000246c487681a516dd401e03080cb01b2069400091b1016a43b406b85ef0b4e14dc1c383fd0d76168c2d4814516df2fcc15e857e8d7717c435d86bf0dc21a5c3548647079e02fc1c18389057a23e62248bf08d4b142c8034387801202d41c388f917010e1e06c85ef01ae169c29b81a5070e30a462881bd038e0fdc5d8902316dd0e1e00480d90bde035c2d185a90b4e14dc05a8001236243b40d280cb00c217c41fe83872016435c5cf8c2303762d8c08483d30d4a1a9c37186e50d6e196424d849f089614142228c0f18420ddc269917d03f5435e00490bd037a2e6a805d1f7184a06f45d6438787fa03642f780d70b4616a42d3853700c217c480584e3039643a46118387079e1a94840c6e30d6e0d0424f4387800e00541c3500b8012402c61290bd182d402e1fe80d90bde035c2d185a90b4e14dc0d280612016071c84090238212408a805c0d9019617c4611850b093e1aec37086a9079e0e0c1c4900aa103073c00480b5039a41c685e8b60a04701840ab814320460f4a004c00915c1413e2f791e894670af41988013002a05dc2188284945f17e44ea400981b2035c2f785f322720022515c3fd0aff018489f45798c3a0f4a004c00100162b8c2bf80012362002c1a88579016a43b40d280610bde28cc49e80bf001219045b98b9706fa1b8419889b713621aa42af8a2a927b11d449e4009837e15e4000800b23620d442bf8a33016a43b40d28061017e18f43718681001217e45fb8c1704a628bc5e34009816a00048d890ed00160d440d28061017e190c36c8695037615fc1a9800916ba0cc45aa4009816a00048d890ed00160d440d28061017e190c36c86950afe0d4c31e86e30d0218940dd8579146617cc0048be723ba094c01f82a905ce01cc47a815321ca2d02004c0b5000246c487681a50662060413c8008946702d400091b121da06940308bb317f606fc62b9071017e18f43718681239228be14882e68aff00048d8800b06a215e405a90ed034a036406580610be2) (ReplayFast.packedGroup 6 0xd4e0a380b5000246c487681a500c217bc0b3873106a607344de8657057e02fc31e86e30cca15ec46e8b6d16ca2eb246ec0012362051c0b380b506a607344de8657057e1cc487681a50be2134c594903b174a23745b44b29828e02d400091b121da06945d18b6711bb055c85a457b816a00048d890ed028e1cc40d2806102ce0d4c0e689bd0cae0afc05f863f0dca19f42f8818702d623742bd8c3e91bb05ac0c380b5000246c48768009028e1cc40d2806102ce0d4c0e689bd0cae0afc05f86410dc21944354863f0dca19f42f884d3165240ec5d2818903162d3459688c711ba41ca594c169034a2e8c8d68b66937b002400080b5039a42f40a380d901ae413c60840798c5201e21a9c001028e1cc48d88167016a43b40d280610be2071c1408331057a02fc1a9863d0c7e1b8c37286b70cb219f41a7817100220a144de8c3f18ae40ec86749bd8002051c00485cd0bde17cc26985890bf2094429789ea8e63036406b85f10e62475c61f91eb0cb91cc68278c3f08da30f21a9c187000246c40a38167038e0a0415e8331016a43b40d280610be202fc31e863f0c861b8c37286d90d6e19f434a834f06a630fc62b857b975a40ec0c4818b188e2d44598855f20e60a3c141435385020af419885f109a616242fc83530e622e8c81d857a8e6317bc0ea88268b1317c4837434f828e000406c80d70bde168c82785a9187e2e8c620909918790a062f88c1f184a40ec2698c2082cf423c2698bf6828f02d400091b121da06940308147069e059c5c88b7b17420afc05f41678e62051c00091b10be216240b3828113b626f40e58beb185a2ca4589c55f184126f62f8858902ce0a044ed85ef13be2edc0a383c9016a17342e281cd0cae160c2a789d8850316240b38bb70e62069414089bd039647dc1a28b62937b16245db834f028e02d400091b121da069403081cd0cae26f405f82bf21a604245ae49bd850216244de42818b122edc1a7814702d20a040e590d3162516263988147000246c42f881cf037a402c5f58c2d165230842af917e82cf059c5db8731069e051c05a8001236243b40d28061189a41c405f90df0be217bc0e685890cad41c65db8731001202d400091b121da069431f86e50cb205cc084907116c531360b38bb70e620d3c0a380b5000246c487681a500c205bc62680bf21a6437e0e590d797d60afc61650d3800246c405a81a501b2032c03085f1039a195c15f8b9716ba2fdc26991ad17e2194c22486d907060e3435583cd07e22fb2626c731034a17c42f7863d0dc619944de84e3039647dc32dd0e902ae196a4dec63d0dc619945db8009016a06942f781cd217a2e6c4de8b6582ae434c0ef49bd976e036406585f116da134c5b48449137a0e345b24bb78e620d3c0a380b5000246c487681a500c204f40e390e917d630b415f80bf0c7e1b943588b2922323082594c0b5000246c4876834f034a01843988147185a2fac15f80bf01b2032c2f88581889226f41c68c1c82cf1cc40a380b5000246c487680610be205ac0b38b29039e06f48058beb185a0afc53e855f0b012ca60a382810cae17c42f78b130b1329f42c48a8296270a040e38009000242f41a780b5236243b40d28061017e19043708651173646b45b04281830e1cc41a78147001202d400091b121da06940308beb185a2e7c15f8189031602fc5a38b270c7e231c83986e5177a0a3c307867d05011cc61a78147001202d400091b121da06940309023017e18fc32086430dca1b8436c86590cfa1aa43608ba1162606ec0df8731165231340b88bb70022041c084827f166e0a3c12890e516b20a5458a4c4d800246c405a80d9019601842f891c10662435c5f98bf107ee11241c183cc8e6343b42f885ef189a277c0bb81090e6131368e0833117ee13ae2fc84ea9653061c05a8001236243b41a781a500c2051c81180bf17422c4c0df81bb0c821b84354863f0dca19f432c800902d62edc5948c4d04a2437c88388dd851e2372883c0d9018a032c2f885f3015202bc01080570892117286fc5ef227e28bc59a4c4d8bde02540c6913f145e2d4a594c1a5000202d48d890ed00120d3c0a3902300c202fc5d08b13037e2edc8b086410dc21aa431f86e50cfa036406585f10be609446269197233623741479073165245f423048dd816a00048d890ed04fe0a0c1028bcb0abe2372626c0d7000200240a380b5236243b41a781a500c2408c05f8ba11626094406285f3012a0ab462681ed0b760c2a626c001028e02d48d890ed069e0694811803b22c2437c1f483fb07ee313461984b30991437e05a8001236243b41a781a500c2051c8118c19817e2f5e31e86e30c4a01da5dbc5ef17f628bc5fb4ba1828e02d406c80cb0be244c422489bd071a2e0a589c0b5000246c4876834f034a01840a39023017e190c36c86c10c821b84328863d0dc619945898bb717f62fcc5cb8ba120f22fdc2fc850b09d12ede58980b5000246c4876834f034a01840a39023017e18fc372867d0cb200241988171002209fc1478c1897432c4c05a8001236243b41a781a500c2051c81180bf0c821b84328863d0dc61adc33280d9019617c45f98b9707ee41e45fb84d30a162fc424c8b4988961112589c0b5000246c4876834f034a01840a39023017e18fc372867d0cb20314065818716262e848838bb70662))))) (q (q (q (ReplayFast.packedGroup 6 0x5b40438331028e059c04882cf05a60a3410089bd145f0244169828d006a17c42408448937b01842f78c3b188a2f6c24280ed08da0b0446ec5a7112314dc1aa4147866205b405ec0bd08ee134c04380010be217cc05a809309021114224803507060e34232814701ee184c06e82d317e502d60308bf1188a024416782d301da02d205ec47709a6021c00085f10be602f40498481088a112401a8383071a11940a3861317e60b4c1464613810e15ee07683f72185051e15882b701ba0a3407c8be4817b01845d28bf1188a03a404882cf05a602d614683f717b6082c1608bc3001302fc01f8bd6800302d400480ed171222442f889d10af6035c06c8001001203b40a387311122443c05e81bd0be20cc43098c2c8af7035c06c8001001203b40a38731112202f40df81bd236215ea448c00901da03640a3910f017a06fc0de80012362035c2f7828102ce0cc43988629112228bc6234891817a134c00480ed037e313a398d04f1879184e5898a7c8af717c42f78beb17ee2fec2fc8a82869f17e45b74147817a06f400480ed000246c45f981470be2308c1a2c33113a1051e00091b1001203b45f980bd037a308c19880bd001203640df83c901da038406580710be2313c5978c5109a60ff462289b9088a115c20f40bda3da002600080b501b2035c2f8814700122e1481d904f226100260a380b5000246c487681a501b2035c03080bd001206ec0de81bf0cfe1cc405f863f0c861b9436c86590cfa1ac43608345209e17c41a2903b069e01e44de810902ee0cc4571407996e201e4616434f97d6423c5fb8a1317f50d165b38bef183e01e6084833102ed002605e8147016a00048d890ed034a036406b80610be217bc1a781cb039219fc03c80090af640ec30988910cb21b9431f80bf2016468c19889df13b60d142c38bb2912305cc0ba810906622d8a309c0d701b200040a381cb0cfe02d48d890ed034a01845948613017d002603c834f039602f40a385f10bde061c448800911ba40ec8d1833113be276c2c38c4c91bb310c88a846f221d00260c3889100f2035c06c8001028e0d3c0e5867f039202f400480b5236243b40d280c500c217c405f863d0c7e1b8c37286250cb219f4358903111ba40ec4de810902ee0cc45cf8c212226055c21c800700e926f65b18b69146610e246ecc1f06622372448c07901ae03640008147069e072c33f81c923622ca4448407981ae03640008147069e072c33f81c92362413c5f7857b183e0cc403c434f800246c44de834f01ae03640a3867f0cae0afc004906fa17a2f9a4dec34f000200240a38731017a02d48d890ed034a018405f89bd217a071c32b907120de2e6c2f8903b016a00048d890ed034a018405f863f0dca1ac431e86e30c4a02f45b0815720ea10e4609507581b203440308383000e0f7c1f48074a0e3051c608506f800246c45f349bd8c861b64360863f0dca1ac433e865921da06942f889bd02ea05cc009906f0662307c616903b08723082837c6430db21b045f58b9717ee2fec2fc84e90a162fca4dec1a5018a032c2f88187137a40c48378c1f173e40ec0c4818b18422d1c593855f00a610dc22580aaa0df17c42f7833111ba277c4ed903b0bf2433a818cbb3185a41d4198828f02ee004413f49bd8be217bc5f58b9717ee2fec2fc84e903ae214a1a7c001028e1cc405a91b121da069406c80d700c20d3c4de86bf038e1a5c33f83538c8e02fa05ec147001200042f880bd037e0d4c81d8ae7127b134c575465b96da134c5b4462998ae134c2c4435384ae304205ec1470002069406c80d70be20d4c0e581c9017a19fc32d893d0af640ec82791a30662402c1a28628a0172dc423a8b688af707240e58147016a00048d890ed034a2e8c5b3857b02ae40c249ed1b117de413c594467f8cfe0af415f8c1f209e30b233fd1b117d62fbc82790228cb702f41a981c90396051c05a8001236243b40d280d901ae01842f880bf0c7e1b9432c867d0af640ec82786130cb605c40088109050a43bc5b8465b86a602f4309863d0dc619940e584e3034a17c42f783310cb62e7a309c6410dc2194431e86e30cca072c00091b117d641e45cb457b96ce2fbc60f8109235102f61a981c902d615ec05e80790c2618a649e8bb28c2700048d88147165202f40b4816b030e002405a90ed01b203440308189031631342378475221e2da45a68b2d1876055c463907317860a3c01f820504fe19fc37086130c52005c03a838307d20f7a626c589176f11a46294ba18dc2184a594d08f08ea2fea03cc147001202d400091b121da036406b8061209e31045d18b6717de30f4207815711ba19fc37080788af70d4c0e481cb000246c42bd8b2916cb408c86b4b2986a6072c0e4857b02d6061c0a38009016a00048d890ed034a031406580610be202fc31f86410dca1b8432c867d0d62194444888dd20762ca45d991f7174a28cc2af84350506112c04c828f015e2c6a594c16902d6061c0e48009016a00048d890ed034a06240c591ad166e2c5446391be91bb061c5d1818903162d2c59588c720e642c45e04891816a00048d890ed034a018405f86410dc2194431e86e30cca051c0048beb211e2e5c5ae8bfb1122231c87a457b830e051c00480b5000246c487681a501b2035c8278ba316ce2fbc60f818b057a2cac46390dd1781) (ReplayFast.packedGroup 6 0x18405f816b21d2433a87ac5f1207600042f788991823307c1b08371182143a631e86e30cca00048749083983e420c860850b1745433e00085ef17aa433c1b050e98c821b84354853f17ad437e00085ef06ca308a841c5ef183e0d84860836703c62e8a46ac0bd0d0a184c0d880870662420c46a50d7871a42c607c8464a10717e42f789f90b8a17c481d85cd0ab227cc2ba89fd0be616ea46ac8d501da314a46acbe3057a17142f8903b0b9a15648eb8061017e18f432086e30dc21adc35485f12076310c8eb88d51132314a47cc8f90891226603083f7113123562f789f3114b14f462c4899812617c427283cd09320e0c22584468c2700042f788a50c2646c48418bea8c2702f44528c2d0d0a024c8eb81b1010e17c4309889901b60ac416882c708920a045ea8bff071a14fc07588d51839226630980bd114a30b434280010bde42c444c858505720b0c1b08bcf219f0dc45e948998be2024c1468035088e112c144828f0b8a40ec2e6855923ae06c404380610be602fc31e86e30c621adc86990cf08ae46f405385bf21be139444c9151093a2f7429f8c3c913315dc2be915302d62262616c6571859184e4528beb162602f45fd8bcd0586059c34280930be2036c22483830c2522963428093017a475c0d8808700c217c445280db056211241c690d723620b240b38bed17ca01041f880eb1831435e34280930be2229406d8449006a0ac486b82c7051643a4877c0eb01da3012874c0bd0b8a17c4342903b0b9a15640498449071a11148eb81b1010e018405f863d0dc6189434985f921bf17bc2f984650b7e029c451816b13f227cc2ba89fc914717bc451469380c2310c3498c38a1af1a1404985f1114a036c22483830562059c309c61317e5229605e90b1114a46c486b8166a1bb17c481d85f30b7641e286bd1b117e6475c04381b100c2408c05f86410dc21aa45fd8bd7218714e45fc50b181d603840768bf3180a46f459748a5817a0ce42c285c50be21a1481d85cd0ab2024c8eb81b1010e01842f785f3017e18f43718631216217e48618289051a0a3c01a8447089622940b589f913e615d44fe85bf237a433c869c03b013d2296225828f00c202fc31e86e30c6217142e685590bde17cc05090cf237a029c2df88a3914a228c2ba889ea19f2cbc58f8b2b07ee432629f857ea18702f48eb808703620ce42c28061017e190437086a902ce2f3429f8bd717e542c60498087000217c45fd8289051a0a3c01a820b088e2f2c22590c9007e027c59a50998a72312283cc5ef13f217342e289fd0aea41d62a789f2a0e3312c2e685c50bde15648b989f2a0db31142f78519174a279628589e48cd7018404882cf051a2f6c01380350402082c1618bc3017e00fc31e83550dc614dc3359172a06303ac2388a2a817b02f45754b2988d201841c48b28a00f17bc2d3853708d203b40438061057a02fc31f86410dca1b8432c867d0d5219d45198c33187e413c86c8bde98670184594c3f7079d2c4e000909e95cf0a3c8ab4a7d80c20b3c1468bdf04160b040048bc682df03ac0708b22828f03ac23b853d145502f60a382d90562036c06684d30be202f41408c21184611241c18612817b051c16b82cd0562036c06684d30362021c03085f10bde02f4573903b088a11242258383071a05bc29b859d0b5229f46028c3d186603ac23b900694fb06c4043806101da11b430980bf185e18f420186e3137b1adc24d416f8362021c0b78c05187a30cc075847711ab0fc42bf416f8362021c03080ed08da184c3b38bd8817b051c16980d309a606c405e4147800217c42f989bd028e024c46a41478bde26f42d1814702de134c0008c21188a0d848e790c114fa14645d2850b0ee529f683682f6937b05bc26980010bde12042bd416f800217c42f9816f0126120446ac445089200a4589416f82de0af459484d30362051c04380610bde196c622810901da11b405f863d0c7e190437186e50dc2189435b86590cfa1aa433a817111aa169c29b8c4d1876413c5ed8325040e092246acc4501da033c064848518760fdc46a8a7d04fd05be26981b1010e17c40b789bd012612040148448a0170a4c1e84b2980d6051c00085f10be626f415e8b29012612042228449162703741c68b1308c92ca626981b1010e01842f78c4501da11b405f86410dc21aa433a8b290b4e14dc6268c3b209e43645ed4c4d88da2f5e0308b6f87ee0f4a594c08709a6311407681b100c211b405f863f0dca19f432c863d0dc61adc312806b0002033c064848518760fdc46a827f14fa05c4081814a91ab018446a4a7d830e17cc1478a7d015202bc02b845c94fb311423685ef0be6118459680991396139424c49bd89a606c4043816f145e02f605e908e82df31145f8846d01220b3c14680b5040226f20a3c16d02de051c59482d914fa3092594c0010bde29f41b28c2491f300a406e457b86ca30820a3c147010e17c447c8093090211241c18b2905620b64611857b05012ca62f988f9012617c4240844508920e34232802900020374589c0f913cd23e60a384d3000217bc8c48c20828f134c2f88331028e009c011802901a6035414688f894fb021c1988bf701220b3c1698a2f051a2f7c623820104160b045e3803f189e01842f780ed08d20d5405f85370c7e169c37284850c1e45dc61f414789a6)) (q (ReplayFast.packedGroup 6 0x190437086a90c7a1b8c3128ad3213230ca569c061086b001c03b42838a0a127a102c331057a06bc0438a330abe10d4142877d0506112c0088205051e05c40c3809915a62b6c02a80b08ecf45cc3b34ad5817a17bc2f98ad522a2452c625848722eb0b5c89c5151963a0af404381af00c202fc32086e10cea45d45ed90d90a7a312256acb1d057a021c0d78061017e18f437186b7017a00042f885ef231a0b248a58c4b090e168c27f85a9188a141456a514b963a0af404381af00c202fc31f86e50cfa18f437186b70c4a0cc405e80010be217bc8a883f70682112c215844f22961df41418503051e032424380ad166946361e480bd0b9a17142f791751896121c8c0c2cd230145d658e82bd010e06bc03080bf0c7e1b9433e863d0dc61adc19880bd22a200042f885ef068210ac1428503040e121c5f15151800217c42f785032187121c62943418be217bc1fb834109312c7605e90c3163944fe2358bf2a18717c42f78001218d2c7605e800121ba454489f82c5035e02f4043800100c217c42f780bf0c821b843548b1d23622fc45e0917491ef000447b4bc1a3622fcc8618b28963b44fc05e9177163a2f028bfd06118752f065e080bca14300042f885ef20c22f625e0c0010be217bc8308ae4963b0b140d78797810e018405f80010be217bc58e90a1012218f4371866d05120a34147820104161e5c5da4b1d8122018400085f10bde14fc28180db051a10a6100835482d302440438061017e02f400082c7053215fc144828d051e08040b49149187618fc372860f0c7a1b8c318808700c22f04595803f085105a60438061017e18fc372860f0c7a1b8c3188b1d007e45f45ed8b1f071205a28bec06112c52c7631f86e50c1e18f43718631010e01845e18b1d071200ec0b4c169013545de1628087035e018405f86410dc21aa400085f10bde2fc45e6915722eb41845f751578a7e2ca45f9513f817a4374000913f22a3452488a513f97f6024416783390b0a06bc043800100c217c42f780bf0c7a1b8c312913520c2310a89ad13507ee314a89ac091000201842f885ef00ee00ec01f8503166a2f2c06d9134a2631904370867517f602441678be30672161400080610e9a0b1c101828d0482009c0188325224705245b85119864a428a889d113187611a461e511388e211ac62250f5856e0b045e750ef8bde17cc1699138a1d301845ec8bef01220b4c89150dd8be217bc0009082a19f17c42f79083890e140a83cc10916df0c9417249638a7e0d5244cc899010e06bc198896293fb17bc2f985af0b7e27f44f2c58313e9258e2f8903b12c6315c61f8479057e018405f863d0dc6190437086a90c7e1b9433e86b7189e2794619853918a9279615f80930be20e0c00a8447050a112c86e85770935258e2f8903b187e0fdc627489981da313a439c53913d91d8e5ef8c570b9a171461f86858ab2184e29f89ec8aff0b1c8de40bd817a2baa214d0d3013610a40b4c169002d02f605e86850c261d8c439857f01d203b461190cf001515fe30980bd0d0a1d8c4398c2d057e475c0d8808700c202fc31e86410c8a1b8c37086c30d6e1aa436d857f00162ffc1408c230b1f22642d78a770b1d15fe05e91d7010e06c430986850ec621cc61682bf00c202fc32086e10d5218f437186b7059215fc4b185f1207617bc87a89f913ca29de04980610be20fdc5eb857514ed15fe04381b1057e05ac2bf8963984642f460a457f8592018405f863d0dc619942f8903b0002420c03080bf0c7a1b8c33286b70c821b8435482c912c6024c2f883f70afe285453bc49b08960f341c18446942b17142f78575149e2b8c5668a77217a13142f44963800217bc27290f518460d84867836703c521ce0d88087066221cc16490ef10e60b2415e91d700c202fc4b186410bf21b843548a1490e717c481d887301da314c2fc8b6f01da17c481d8c3d20eb14e46284b6f8b9a17142f7907490e70af44394a15942a17bc2f985bf180a239c4fe4a158bde27e42f8903b23ae01842f985bf13fa15d42d78b6f1801258e8eb82bd00c202fc32086e10d5218f437186b70be240ec2f785f31886303462988990b7e27f446ac5b118b121ce8eb8061017e191436186db0be240ec2f785f310e617e44fc88d50aea16ec4fe48d58b2216a483c4873a3ae018405f863d0dc6189403685f12076310c62983f70afe14dc1278209179600fc03b457f87ee15fa3b1c6130d0a02f446a876310e603ac0768c2305963012439c0bd0d0a184c46a8763012617c406d8449071a0e0c15891d70362021c03080bf0c821b84354918d017a30b4030828117aa21cc60e4763812617c406d8449071a0e0c15885c5207617342ac827123ae06c404380610bde0ce419882db12c602fc076910f18a617e43b189f292c717142e685590bde258c2fc89f313f215d417a89fc92c7190437086a923ae018450a8c4291ab23544b190df81d203ac0768c23180a433e8608ba892c7184c05e88d50be21a1481d90cf21be475c04381b1185a0afc03080bf0c821b8433a8963016e2f5286fc0b7183d433e05e91d7010e06c430988d5185a0afc03080bf0c821b84354863d0dc61adc2e285f10d0a40ec2e685590bde437c87a90cf13e627e42ba90e913cb307c8608ba30a322792874c3f70a7e05145ea90c11729433e04381b1057e) (q (ReplayFast.packedGroup 6 0x15fc5934a7d88ce02d405e808700c217c42f781af225a161405f863f0c861b9436c86b10d8244e481d8a7d22f6466c8d683310872277c8dac5f9188d46b62f885ef0be646a42fc84e9092210cc52e908f0afe11828d4cc4717ee10cc2bf844f1661466e05a8061017a44b42338087035e161405f91390c861b6436085f12076466c53e83e90c821b8433a80d5070600541f18537048545ee31f86e50cfa19640d780870b1244c4519917aa33706bc2338bdf17b6284c5f14a7d8be240ec31f86e50d6202f42f785f322ae45ec53e85f9156629041ed8aaf0aea16ec55a4a7d835e119c06d80cf017a021c53e517b8c7e1b943588659035e119c06480cf017a021c2c4913108660cc4225844d089e05d461c8b35030e015c0554a7d94fa311c21c8bf6a2af18f4371862515a545061bb81f6a273036c06780bd0be217342e285ef187e310c2ac85f913be2acc55783310aea2fbc3438ab4a25b06bc23380db019e021c240848518762f6416080bf0c7a18fc37186e50c62196433e86b1185e10cc0038a3321bf2fbc2bf828916560a3c04f4c2f858203240678087089611342278c2f165615fc02b8bef22f602b205ac08700c20f2423583f7016a46042c2912d184a06c486f512d879202d48c0858507ee11ac0438061035e437e05f86410dc21aa42bc50d58872113c869cbcd0afe2c7a5dfc8a517c51fbe28c80bd0be2315c5d991310a161fba2bcc3c9079a0f4c1c1838915aa45cc62540b587ee11ac0438061016a30945ea81b1177e30b42c2853f0af12efe23580bd010e01842408c2107122efc594853d18512efe35386a90dca1b843588641086602fc22782bb0d5f2c9c2bf8bea816b11ac1e4808700c206bc05a8585091202fc32086e10d5218fc37286590c7a1b8c35b8625035e032406783f708d602f4043800100c217c41e683d30706001c009844700ea05dc0b9844b0662061c24c91310a0a075c29f81f9172902d624081af01b6033c1fb846b010e018483780bf057a0b0405a8bcd071215fc14483cd163e0a3c357844f177e434a837c0610c7e190437286e10cb21aa41e6841d835e02f40438013071205dc19880b4817b107486f80bc96270b64589416985b244e205ec0bd0be217bc00081690a0510d605f863d0c821b8c37086250d5210d41e64c118bde069c1b28b9e95ab17c450ac093089115ee2d485ef13f215f44f74169883a02f4241848702d2307c05b80010bde036c20e80bd090630440b4c41d017a121c0b48c23016e00042f780db083a05a4611836106e230520b4c41d017a121c2bd816900162b8a0b4c0bd090e17cc2bd85bf083a30b40b482bf07ee11fc2418467010e059403085cd0b8a17bc2ac8a150abe0a0c05f816d13de27e42be89f4942b00040308c0322e644b2141c6410dc21aa431e86e30d6e0fdc2f885ef165214fc5e784f90b5e0a0a2bdc41d017a11fc2bd8c21217a304a2bdc57b083a02f42438c2d02d2120c2f785f30abe27e450a89ed0afa16ec4fa4a158b9a17142a7457b817a11fc06d841d000217bc2bd8467010e107405e8487185a05a415f806102da02fc32086e10d5218f437186b707ee17c42f78b2909f2141424f857d142905a605e8487083a05a456a91b100162faa56ac0bd090e17cc0b485bf07ee1074616848308ce05942e685c50ab21ae43cb816d13de14fc4fe8bce93df454c4f74797938e1e5a4e5c5af20f9271e15c82c3179d1ae6030807117ca2f3429f914082d310740b491b120de2faa0b4c41d017a121c616847f0906119c06d80cf010e000403085cd0b8a156435c89c7138a05a42bf8beb179a4304161915721aa18720b4c41d164e05a486081a7163527162f98095089e11844e249c78bde2fc48b98c210512454c1b082ff13dd27162f789c71396160c4e246b9883a02f423380db010e00042f7816d02d62b5435c81690afe2fac1b0837117cd05a620e80bd090e30b423f8467164205a458f4ad5883a02f42438c2d08fe119c5f88bdb02d30b0c0b446b98076113c04e86330dca1ae41a0441d817a000456a80ed083a30d28b2c32520eb157c4a64c3589c645924dfc4831879107605e8ad501d203840768b2f011a03ac60291970662037c00080710be217342e285ef079241d427f91a52302466c6298559088a2ea45ee84570a2a14fc61a841d137d469603682c901b941d605e847f20e9466e1e491810d0b3114629855f0d09465e597857f17e546365fd857f166946062e685c50bde460283acad501da038407580b3017a01848618c45180a2cbc1c4857f17e6081437286a7231a41d41e7518d81da46161fe8c50840b196433e86b104091a161e485cd0b8a1a145ee4c3587f60fc461a4ad58be202f42f78001218e2b52858c0930be211241c68029088a17cc16490b101b92b5605e80010be217bc56a84670a05413e16b904ea2ff0da44d84b1d8b9a17142f782cd0b4e45242aa4ad5963a0af40d780bd010e000403085f10bde02fc31f86e50cb219f43588ad5230a08148bf518595aa02f400085f10bde454656d8502a29717c42f7800109fe141416b918518830b242f78731209e168c2d4849f081e310284cc061112141e60d7808720f1237603085ef11b92b6e241848718852b5658e82bd010e06bc03080bf0c7e1b9432c867d0d622b541028c4507ee021c0d78061017e) (ReplayFast.packedGroup 6 0x311a352c3f7079202d416491b111ee309405e80710be22fdc80383310f9e311a2c0c4eb016a46c405e808700c217c43528b65017e18fc37286b10d762fac61684391842024c2c046bb89d602d416491b100da02f40b280010be217bc35d80ff01ba1dc43ec85f923811aee32186d90d82138c05a91b1017a17c42f787ef0bf2277c27483310a162e5a352c3f709d602d416491b100da02f4043800100c217c42f785f30b4616a435d86a5173e03fc06e808d01262c9c2308c210f4f113c3d346a589c6237435246bb816a0b2427585ef0b4e14dc2d185a9236201b405e8087000201842f886bb01fe037404987710fb210741a580be8d77138c1fb83c9017a021c03080710be2146435d8a11172e02fc198841d0f9f1dc44dd844508920e8420f46bb8be2142c0a287cf0d7513ae05a82c9000217bc1b284ea88730e2421c4a7d8be22742275c4eb14fa06bc5698483183d29f657180b5236229f45b2808700c202fc32186d90d8213ac05e85f10bde17cc8bd8a1316660cc44ed89df0aee16ec4ee4b3397ee120c5f74a13a36217c42f785f913be0cc4509908e89d702d427581af166513ae05a91b114fa2d9405e808700c202fc275863f0dca1ac45e08c25185a11fc610838922592f0605a91b114fa2d940438061017e18fc37286590c7a1b8c31284eb07ee02f45e0833117db05dc0018076978346c45fb847f0c821b8435491b122622f045f844eb94fa02d42758b3384ae303a275c08700c202fc31f86e50cb20f24271848907ee033c05e85f10bde13ac19889df22c226ec0ba81770bf230e40c38103020e0e345a9844700b60eb409a44eb8c861b6436080bd09d644c253ec487090a2b4c53e8ae495a706bc0d88c2494fb021c0308ad3017e29f459982bd181d2cce05a91b114fa2f9a46ec1cf0a16146446e4ad394fa12041fb906f181d29f612b80b494232e7c15e8b9691bb17c42f789d7154e2a8c13d834b17d5107632086e10d5218fc3728659165230cc20e8c208faf00042f782cb06c20dc48608b9a8cbb43f405f40b5816a00042f7821d85960d9205ac0b5184602d405e80010be217bc10e84670a06119c2f888dd23ae315c23c84750cba1f5a46ec4670be2460481d9033189d087610e80b511ee02f42f885cd0b8a17bc06780db0906121c23f90c3137e2f7462285590a7e2aac4ec8aaf0abe0cfc2bb917714222ab4336c2ff051108760d7808700c202d410e866d0b0a02fc32186d90d82314c62781af017a13aa336c0010bde460416685a300de0c045ee8bf30582081c46e421d835e02d405e808700c217c42f780cf01b629f42c280bf0c7a1b8c3368c4f18a617e44ef833117e6465c14c828d051200ec5e28201051e087253ec1af016a021c0308481090a31145ee8c3d07120b0405f86410dc21aa41a09185079d0d0629e8c50816b02d41a0846711ed0d061a08bd5016a00042f885ef0a0602f40438483090e11fc60f8c2d184214fc1c48b29225a1a9c37286b0868302d4000834108ce11ac2378469163a16221a0c0b5000217c42f783410a0515e60498444868b01841fb8578868306bc05a80bd010e0184241848708fe161405f863d0c7e1b8c37286b70d620d145ec8bdb17c60e2486a8340868b021c0d78061017e18fc37286b10cfa18f4371863108fe120c06d80cf017a0d141fb8adb187630bc21b84330abe001c86f4345810e06bc03080bf0c7e1b94358867d0c7a1b8c31285c5090e1734241855908fe035405e8345187630bc448cad308650d1604381af00c202fc31f86e50cb202f400085f1068a0cc40bb89d90206042429f9122868b021c0d78061017e432489840b5817a021c03085f1016a29f43358345184a2f5460f81b100de40ec6108b330b0a30b405f863d0c7e1b8c37286250d6244b41c1801515a60fa44484b33800217bc16685a30b4e0c0429b8c2917d6103c15d919a8cd717c4236846914450d160d78a7d016a02f4043800100c217c42f783450b0a02fc32186d90d821f5c037866b17be2f8c2fc89df0fb213a4198850b179a2e541638a4181fe0372335c5f12076021c0d78061017e18fc37286b1017a17bc3358a4117da0cc44ef8b33035e021c05e863f0dca19641988177020601bc0008079829601e25f6c6430db21b0431f86e50d6206bc05e8087235a44c2520c3e900de021c0d7806107060054448c89107c119ae2f8903b0c7e1b943588659035e02f404385ef22ae19ac19889df02ea061c5208b33887246d2520c0010fde2ccc60d466b8be240ec03786430db21b0431f86e50d6206bc05e8087000217bc89891a90bf213a4520850717da0b1c33583010866125455a4beda11e2fd42198413089a2fb2599c0ff22811f5e2f885cd0b8a17bc61f8c430ab217e455789df15661f5c2ba8331156a2fbc1638300868b02f400085f10bde460416685a30b4e01bc81d85a90a6e0c0489c8b33068a2f32599c1af017a021c00080610be20b0405f863f0dca1ac48cd840f18922fe4219844f06622ccc3b880f901b9466e03080bf0c7a1b8c3128077000a0d5289cc1af010e0184009913917be2f842078bcd23360af405f430181220a2418080dca33702f404380010c7a18fc37186e50d6e196424f814502e614145ca818701fe07e289cc015035e021c03082c106a929f653e8ae2a25b10e42198beb089e)))) (q (q (ReplayFast.packedGroup 6 0x36c067843705121cc6147860d810e018405e864f20fd10de0438061017e18fc37286b10cfa196431e86e30c4a02d42f9800b0b7e002405e81650be218b416783d38b122fec8e08a330f2e27742498432859f17c42f785af0bf22ad20b4c5cd0b8a310c2ac8434802702d42f9800b0b7e002405e85f10bde2ffc6008c0d0e6240ec601816911ee301c2fc8013035e021c03082c5017e191436186db0c861b64360863f0dca1ac431e86e30c4a02f42fc84e90b22125c24a889082d302d404882cf179e0b140d780bd010e01842f885ef01b6120c1468c07040217e41aa8013956615d455a400b800217bc8c48009016a002c20e848515c9002e004800b000217c42f781690cfe00240058169016a02f404380610be217bc0098c1f17aa40ec87782b518422fac05f82070c7e426437285a70b3a196435880cd018e16a483e828f05260a445938bbd00aa02b4054844b030e10dc13c8174802702d42f985c3010e0184004800b056e02fc31f86e50d62196431e86e30c4a05a405e85f10bde16741e983310f2e05dc4ee80130022124c84c84330c190f4e2f78009001605a42d182d307a6103c5fc4169817a021c03085ef01b6121c2428ad317b2307c16080bf0c7a190437186e10d0219d40b485370b3e1f4e2d4864f05d905a65ec806121b243a2005c0b5010e17bc2f98bff180206bc24290ef209e2f945e790f5040e42642e1859c801302d405e85f10b9a17142f785f3079205a42df80090016422c2ac843508ae2f3c29f8439a06a2aaa004c009000217c42f7867f02d2271c8d88b65017a02d42f985bf0e6200241fb808700c217c405f863d0c7e1b8c37286b70d6228446168beb0b5e10e43e9849b16923082508c169138e46c45b2808700c202fc31f86e50cb218f437186b70c4a02f405a85f30b7e1cc400483f7000228441988796942317c42f78bfb0b5e2ad424f85f90a0a13fc5fb49c7816a17cc0b485bf00120f2405e808700c217342e285850ab20d1405f81af185a10d45ff43458c821b843548344886b16bc22b42838bf214fc5574169801202d42f785f302d202d4004841d000217c42f7867f050510762f785f322e90a0e1fb80b5010e018414182b308690a0e05a8283083a43d415a8bd4883b0a0c00483f7010e01842f780bf07a628bc1698a8d08390f4e0438061017e190437086750c7e1b9432c863d0dc61a0431280bd0bde2f345f5919b00ee14dc00180050b3a05dc12085a906760bb2141c0b517fe2f9451782d31481002605a80bd0be217cc00491b10506002c2df873107a606bc5698c2d17d611fc2d786939842157c55843d3817a02d400491b10506002c2f985bf0e622d941fb808700c217c42f780bf0c7a18fc32086e30dca1b8431286590d521a4c3cb8331185a16bc55a8ab10b060f4a3cbc0bd010e01845f647318be217bc8d98c0d13b6277c35cc57713b91a4e2f985bf0be217bc5f58be517f616bc55a8ab10bf2160c5fb8b2908fe2fc2141c0db000217bc2438ae701b600042f783650902036c05a808700c217bc2f9828305662842141c481001246c406d80b5010e01842f785f317d62f9415b8a1080130f2405a80bd0b9a17142f980090b7e156414181af185a115c2d7873117fd115e2f885ef156a2ac42c18aac850702d400480b7016a0024349845704e2021c03080bf079217142e685590be616fc1fb87970d722f7c5ea8be308fe0cc4141917313dd1e5e13880b50d2602f435c8bd50d762f8a35cc08700c202fc31f86e50cb218f43718625017a05948cd80770a7e000c61691c102ed1a4e2c289c72115115e2f980b501b6033c0b283f700121ae4144828d04160abc01a83c9010e018405f863d0dc6189435b8ae908ae12243cb913488af0fdc1e485f1088e112c22b849b0b5e1a4a35cc3c90b8a17342ac85f30b7e1ae45fd4ae9979e4714606820322f9002606d80010bde121c0048ae786ca2b4a004c0db000217bc1b280088e6300042f784eb81b60d92004c48101b6033c1fb80b5010e018439884eb051a082c5208bd517fe2ef415a8008948302d404380610bde17cc87a8a11817e10744dfc5371377170c2cf47318902032406d80cf07ee02d404380610bde0acc05f863d083a1b8c29b86b70b3e16a424d906f089630845ff844f089a41f45938ae7183913ae24080b5010e01845f28beb056e41bc05f40b5800202d48d882c909d6119c44c89bb0e6226fc616847511b926fe8eb80bd000230d431649bb9132119c23888dda162311244cc46708d611bc2348589209e42c461d47ef937e16045f986a5184618b435dc5f10bde0cc42fc89de8d4b314c2c0c485187913ae57480b5059200042f885ef09d616040d78c11218219fe2818ad28b03160405a80010bde0b241b2458189d602d41648087000201842c0867f017e18f437186b70d4a1aec3f78c252292307a3f7d1b1017a00042f885ef0f9f140c316c5f1187e2fdc62b903b066218b462346bba09e452c61f46a5810e018427580b50592160433f80bf0c7a1b8c35b86a50d762b8a352c4eb016a0b248d8806d017a00042f8904f1882307c5f7850b06622e8c3b88a408b0313ac05a91b1017a021c00080610b021a945b280bf0c7e1b9435887cf17d630b421c90b118411f3e31f86e50d6202d48d880010be217bc28180bd010e315c5fb88990872) (q (ReplayFast.packedGroup 6 0x460481d88f7011e02345bb8b8708c211a4215876b0f560d3484b48f78be2277444c9181207601bc39885ef059a168c2d3853706820af404480090002018458e80dd0c3a19ac07f80bf0c7a1b8c35b88f717b63124207919a91ef16a44ee8009030210ac807849b081e31542858bb08e6317bc16689dd1132168c2d485a70a6e0d0415e8089001201842f8846b07ee23dc30e80bf0e6218f432086e30dc21adc3548c4d09362e34623844b011e11124eec009000203a407080ed17522cbc8488b8891330024243861d090a120423380cf06820af404482cd000201842f880bf0c7a190437186e10c4a19444de8899171223ec0c28b6b020604344e3d1cd169d26f6004800100c217c45c288fb030a2d9c0868b4b12b700f4452c15300e52266004800100c217c43988b8711f606145b48103021a47345a647d791f606145b4810316dd0d061668009000217c43eb834123622fcc5bd8899011e42fc0c2810d114a469446ec0f901fe068a452c00916f623ec5ae85f1011e00040c2810d1682054c01e818100c2120424287970fa6224621883cd87ee01d41e687cfa18a18923b7c009000217c45c08beb011e1dba1a0c7d7059a002400085ef068246042d385a300de0f2429b8301211e2fcc5e68bf9011611a4160840f229218748cd43418fae0b3400480cf0902121c24287cf0fa61e5c30e82c106811f5e07080ed232d0d060458467059a018405f86410dc21aa4398834122411f4e00480010be22e143b78bee8f9f002400085f116ee1dbc5e64797801200042f88b8717e21dbe89581848e6300240c0842b0b0118760d981b716da23ec5c6458181160fdc03085ef016a02fc29b863d0b3e1b8c2d489bc816b0184045861d1651002600480eb01da301405a800901d21f5a05ecbd5185a17c42e685c50ab2307c29f8aaa816f2f8c4528c42816b000405e800901d6038407680b50be217342e285ef180a308c629919706621aec4ed89df189e157c2c18c4513b240ec23f88dd0ab102d600480ed01c203ac06f80bd000217c46028c23165e465c1668331011a1dbc06e80b504ae305205ac4850b0217c42e685c517ba0d042aa89d8801302d400480b71626002203cc3691355002603c8467000217c42f78009234e1ae62818c248013002419880bd14f910e6327895a801310e400446b186d2256a349c5f11445002603c80090be2314c23c84750c2b30f481d8c448c1b447c606443980f202d41e9913f211e11cc86e8bf687a7119c8774079816a01e405b8b1300f30024611807907a6002405a80bd066217bc2f889df13b617cc2df86b918a510d62d68ab480f301e48d8800917e50f4e0048693010e018421a80b500f246c41a880bf0c7e1b9433e865907a6308c00480b5017a021c2f883310ee205dc0ba8011020e061c13f828f05260a445a78b2f178a107402c80c901510f4e8d88bf280f300243498435010e01843068585017e18f431f86410dc61b9437086810cb219d421c83d3184602f400485850be20cc44ed910f00f210de30a8be280f300243498087017a0cc40bb81030be21dbc2f789df0002018486c843700f10f4e0048c230872183405a80bd0be61ac45f190a107a62f7a358c0090d26021c030860d0b0a10d405a80bd0d6110de2f885830afa10dc4ed46b18be217bc2f98bf30b7e314c358853722c6115a358c091017e18f4371868106aa0804327828b051e0b9a21cc0090c1a02d405e84388cff0a2c147907c887317142e683c90ab217c42f785f317ba16fc629853f08722ab2306c0090d26021c03080b50c1a0acc05f863d0dc61a0433f8581086a02f42f78bdd1846081c84c87d30b391a4e0d78c228cff183405a82b30012021c0308bdd1846081c0d7834106a9183621a800917ba2fcc61182c101220b4c14481af0e6110d600480b518090f4e2fc85bd0be217bc55985cd0b8a2ad42ba81698aa22aba004c00908d611bc234866b21ba1622009c331064a251a005c5f12239002605a800b016e02d42f9800b0b7e002405e80010be217bc009879702d246c434983d3059e1f3a1e9c00b02d246c45b2808700c202f400480b50be616fc0098693035e02fc31f86e50d6219f432c863d0dc618940b285f107a505a63cb80010be217bc33f800b0b0a004c05a85f30b7e002405e808700c205a46168bd50d2616bc21a80910a6e41f41aa828f233105a60058585010e018405f863d0dc61a0400980b50be616fc05e85f10bde05a42d78ab513ba10de19f82ec82d310dc048800b0b0a021c03080bf0c7a1b8c31280bd001202d42f985bf002605a403787970b12183403b83e90806441461c460d810e018405f863f0dca1ac432c80bd0072001c001803b086605cc3068b350896061c14780b0886f002c2c285f100261e5c00085ef0a0610da3cbc013016a17cc00585bf001202f43cb91b116ca1a4c0d788908d2717c46168c1f17d616bc81d86929123021c03080bf0c861b64360863f0dca1ac433e86590c7a1b8c31291b1016a17cc00585bf001202f40b285f11122120c3168a1307a522462f88c4317de16bc19889dc8f2f004c05a85f3001616fc00480bd02d2120c56985f1017a002400580b50be616fc00981692076161406d80cf010e01843cb8c2d184216bc558907d0abe0a3c1448bea8f2f02f4004800b016a17cc2df81690906) (ReplayFast.packedGroup 6 0x1b6432180bf01d203845cb909116410e0e004861d0be2023c0008185021a040c47d806117f6315c46e808923ae194c36c86430d4a02fa1a2c00900022e142c8806f01220b1c14482fb01b90b1601f80010be217bc28185c5068217341e485590b0a00fc004800100c217c42f7861d058a109c049844900660e0c1c6906517062e445c6916b07e211e42fc83cf0fd21aa4370864113ba02fa162c5c5068217341e485590b0a00fc0048181000217bc88a83450fa623ec30a82c700ea02243d5855f22e60b1462347ab8be2023c0008185020623ec004861d16e22f8c19282e50d4b03a407087d6868b0d041e49115001218742c2803f0002018407686a511f61854163807501120d1405f46a581da0f2488a800917222ddc5c3853f016918562f887aa8b230024888403f801206042f8803f0b2246c44de86a517e6157c30a49bd81b603541a087d30be2033c00081850062093c2e685c50792153a3e9c00917111646004803f0d56187406d80cf068200042f885850b222e2447d81850062040c086828d21ce27743cb46ab81b6033c0048181000217c4861847f171231140c2855f00620a345f945918b8a0d042e683c90ab200fc2f78c5317ba313c29f82c58bf22a6a03ac5c50b9a0f242ac8bf70d661aaa01fc0db01aa033c1a08009000217c42e685c5058a1f4c30e89bd2362408c01f88fb030a00c4086824f00ea40ec2a740758a6e46c481180090c3a03b4233818100c212241ed89d1011202fc31e86450dc61b0c31286db00ea157c3498c490bf216ac2c8407581da01845b88b5318b200f40a9840f00e927462f985bb0bde2fec5fb8bf90bf216ac2078a50937b002416287d30c3a0d042c289bc8fa7036c06780090302000456d914908fe1f4c2af8c3a937b03b423380db019e000403085f1007e23ec0c28031020604341468797084e40ec8478bd916ce2d2c044832502a643ea3cbc467001206040308797011202fc32086e10ca223742af8bdb16d21cc45a648dd80c22dc45a9873117c51e5e23380db019e01840388797179a2d740458325017e43fc55c403f81da119c06d80cf0012060403085f1170a2e4481d9187170e0a642bf828901162dd458b828f017e00fc2279159013d10de1fb80ed08ce036c0678061016a1e5c5b48b4d011200f40a98682858b17141a082c5069603542f880cf0002061401885cd0792036c2a7824e8697036c06785f100020614018828d021a040c47d800903020d2c23f8437113306cc5b88b690b17157c5ae4437a04603b42338009030201842c586b3011202fc32086e10ca210dc030853f16e22d4c398c325152d162e1e485c50b9a1564076846701b6033c03085ef016a312c5ed879716d22d3410380890b150d2e47d83c901b6033c2f88001030a00c4146810d020603b423380090c3a12241a587308faf2ecc8488b348e63002430e83c90b8a17342ac902300c217bc62b8bf717be2db45a880890a7e081c2c5c32502a6162c4cc434ba04603b4004818100c20d2c3598089017e18f432086e30dc21adc3548a7716e22dbc5f146b397f614fc5e6434b879217142e68559204603b403086ab01120d2a355c5ef17f62f345ae85f9064a2662162c0ed08ce00240c0806117220b1435591b121da461c23f861d017e18f432086e30dc21adc3548a768d5700245c882c507ee03b4233818116ee14fc355918708fe0f32355c00900c215fc8a68b16879b00245c88b770a7e0f242e285cd0ab20b14076846700c217bc30e8b8d0bf21fa41a5c0bf0c821b843548bd68683002400085f1059a27741a08b811846023c85f8185004a0434398800905be2e042f8808f000206140868b4702a646440308467090212146108c1f07120f321a0c2cd001200042f8834b11ba0d2c1a080090d661f5c2f782cd0d56168a3ebc5ef059a0d2c2d183410002460403782f708711ace2f885f3011e02340498b1708c21e9c5c346ab80020c1c8d2434b8682277400480010be217bc06784670902121c30e87d70d562e2462288fb030a022c5b58103150627441a586b28faf0024243861d090a119c06789dd059a01843e98089057a02fc31e86e30c4a26f2355c009090e18742408467019e0d044ee82cd000217c42f786ab0f2e2e1c04482bd11f606145b4810315062744359c34905c91aae35991b10012121c30e846701aa033c4ee82cd000201842f887d711f606140188103021a093c29b8b29016a1aac15e86d916ba2d0432991cc8faf1acc8d88009090e187423380c9019e277416685ef16f60af42c080b508961134227853717062c5c2cf805705fa02b2359c009090e18742408467019e277416680010be21acc5ed8797170e0b0404487d68d670024243861d08ce033c16680010be222640c28031051a1acc15e88f785822f32359c38901160fdc4ee80610d65226600484870c3a119c4ee8b77058202d4448c53d171d0d064ee82cd001200042f883411702308c04790bf030a0094086873100120b7c5c085f1011e00040c2810d168e054c8c8818100c2119c24084851842224460f434193ba0b3400480010be222641a088dd97121eae04790bf030a0094086873191ba03721a0c9dd1132002400085f10e620d048278b85011e42fc0c291a5021a23721a0c5ef059a277444c85a70a6e0d0415e82710012060403085f10be6))) (q (ReplayFast.packedGroup 6 0x1b8436186b70d521b6c1238ad50066052a123c009172211e45be80eb0be611fc5c485bf171a163c16740b589021072020c5f1000a002400085ef008201d6863861c808300fc87a85f1000a40ec049842700120004020800b170a2f6407588fb030a04341a24041807e001487a80410be2024c00085ef00ea23ec0c2803308920d2c23f8b6b17ba314c62783250bf2260a03ad0f50082109c004806117222df45bb916b08f203ac03a8ad5071a2e0c1f8919b228e00341214075801211fc1e68b88808317c481d8009000201842408a2f15aa00cc1c6906517062df45c28b7716f601041f880eb00ee1894371867111224362002c009030202d400291b10b2223ec44c80b5000a46c42c885f1011e00040c2810d007e05bc47d902300c217bc03a8b69169a2fc401e8153011242ec05f846723ae140c6234075816a00148d885910be2023c0008185021a00fc0b788fb204601842f7808b00ea02fc233847308ea421a03ac009030246c416280610c7a1b8c31280750abe256c5a040758c7a1b8c312806112b62d4a002c075016a00fc00480010be217bc2c282bf11f600140d9861d20c22d9a002c03f016a01d42c282bf0be2023c0008185021a05bc47d8437016a161401f8075057e0bc40028475176d00168ce808b0be2023c0008185021a040c0b788fb00c202fc31e86410dc61b84312865111ba0d0400291df16b6229459f40058116018405f86410dc219d431e86e30d0218c4147800903020ba483f85750c9e0d54123842b000a080c192809f16b20a7458a434180c22d7c5a18731179d0bc62f8808f00020614086810311f61a9432942bf801200045c8859116fa2e1c5c28b77011611d415f91490c390afe07580910012060403080bf0c7a190437186e10d0219d415f8b55064a19741208575040219fa15fc0eb0122002415f803105160a3c17485af17110afe000806f029501d605a803f0012060403a91b10b2223ec0b78899204616442f8808f00020614086810311f60f2488a80090302018415f808b017e19043708651058a0bc42af91cd16a50bc603091cd16810b162c58b70857f01845f88b69169a02240a990b2828f300c5f2855f181901d605a803f001216140a380750c3a0bc41a586aa80eb00fc05a8585028e17c40478001030a0434081803111f605bc2f782c50a0602d42c2803f028e023c47d816f0be200040c28103021a0f2488a8061070602fc32086e10ca20d0405a803f0b0a051c47d83830be2023c0008185020605bc1e4911500ea0afc8ce828f06a10e0e2e283c90b9a15640458c4b22e61f021a8c3c90b8a17342ac80610f5641fc83e853f22a60cec32e42bf9806471c5af808b05c901d60a388fb02de0f2488a8061057e01d41c180890ecd0b1606d828d0f2d051e1e485c50b9a156488a80090bde17cc5c88b7d170e2ddc29f81470b7e2e244f785af069a2b1a0a3c53f011600245be80eb14562e3a05ac03f016a107405a82f1016a00042f885ef0a0600fc05a82c5011e23ec000816f0be2061408689e705a643d40308147179a477c5ad8b3f17be02240a9912f2129051e01f80b5028e0b1404788fb000205bc2f88185004a04344f382d3006643d4222834507ce0d44103808900c214dc84c90d908e619e45b68b510d860c940a9910c868b2d9c1a28b4a888b2d041a28b5c858b002456b4147816a00fc20e80b5028e23ec178803f02de17c40478001030a043487a82c505a60afc21bcbdb06a32da45a68345864a054c85142f1801200042f885ef0a0618720b7c00101d203ac892816e857f0e24238808b21ea17c40478001030a043408188fb00c202fc31e863f0c821b8c37286e10c4a183c3288675057e0bc41a0cb5b239a2cfa178c5f1011e00040c2810d020623ec0308207002e00f459b832521110afe2f8808f0002061408688fb16822d7415f8bcc828f02d401f8009170e107401f800916fa00042f885ef0a0600245bb808b056e18745c68147171d0b161e49182816b00fc004800100c217c406780db08ce121c24289dd0c3a02d447d81850062043414682b3058a30ec5b38b4b011600f40a99094858b00fc06d80cf0be2000405a818500620a34159810d11f60024243861d058a14dc17842b385660d445f242f1886e31445f98c45180a022481842c58bde17cc4dd42bf82a6186a05ac009090e18744ee848508ce032406d80cf000201842f78b7d170e2e245c68b85056e022c2c080b507ee02fc225844d089e14dc31e8b83162e167c3718057015a16a435b828f093e0514875850516e60d9c0fe403f8012060400080610be20d0401f8b8105be30b40478185232200cc0868b4702a60b1404482bf0abe308481d8449183e119c23f89dd184630941fb81b50d050b1601f876f058e2faa01fc341000217c42f9803f058a46c416486150b22024c222844921ae4692162c03f001200042f882c505e2024c81d8449170a00cc0c242f1858a0d042c2803f000217c42f783450c2a140c178465380c22dc45fd8be303660c9484e88dc85e30b1c2f8808f00020614086810311f600240c080610bde18741c186a5211e1a4c5ed8b69169a081c2fc832502a6254c0a082790ca622ec36c82f10cee268c2ba82488d4b17c40478001030a043408188fb00120604030808b08ea157c5e68b4116ba054c19281410ca6) (q (ReplayFast.packedGroup 6 0x5245b18109002e183c37286a722410a0e00280130afe09c42f785f305060f248a4814906be16ec2c78c4917b6312c62286930b5614ec2fc8ac68b1f17cc2dd846106a2163c309857b064a115c5ee85ab17c1184e2f786131336160c2ba89a28b1f2f8c19285f118a64634314844f12e105b60008b0f08ea2be4032816c850700142c280130afe44540a4828317b62da46228b2d01ce41e2141c5f30afe11840488299058e0a24147828d010e06bc14185c50b9a1564899820104e2163c30a862704c62f4a313c5f308c217bc1928b6b162a2d9c22789c50a7e0d2453146158afe09c42f786130c4e434c30a8bdc8c2717c430989888c4f17bc29f8c3d1656185622789750b0625e2309c993085625ca2c7c08716e2314c8c6874d188604242c74301860215ec30943018be224f44bd4283a22a44cc000816d160d05260098091058e052414640b78b8a17342ac80010be217bc57c8b0f160a13f41418b0a800b004c04882c7051a15fc2f98461000a2e045c38b7717122c5c0a4844f16aa0c944b74005802602dc24284870be615fc23082710be200146108c230d5e309422784d314ad02de04882c7051a009c2f783010b45001604380b700260244163828d0afe444c0a4800517b62da46228b2d05820c94084859181ce0b92002c0052266021c2bf8091058e0a341008289051e0a641a881090b22134c309c2f9087116466278c3f178e2cc42c7c389008a113c073809f002e162e5d0863486a317cc23085f10bde196c5b58b15067b113c4e18a5d069225c20a4c031004e05220b6c00115f22c2457b8aed0582011422780e7017b46ec04f40138b9a171400980b7222206bc5698c2117aa2fac61691490abe156460f80bd0a7e05b44f640b7867a2e0405b861c867b2b4c05bd1490009004e876800111e2004c8888adf016e0b842f885ef06620cf45ed8b6918960c944a985f920c2311a19ec331079217c419e83510b16276c162855f064a2f8a2c5c3c9067a17c42f785030af516261318b6086a30f2424183510b0315ec31684390d760ddc60d457b89a6196c1928bde867b0cc42f885ef128e2534269855f22a2315a05bc001016e0b862bd8b00816f171400985cd0ab22b7c88888f1066202dc5ed8b69189645cc192894a816f2b7c009911111e2091c8768331067a02dc2e285cd0ab20e0c5f1855f05c22f4c1bb89b087070c945b38b71058a184a19ec331222a44cc05b833d17c62f741c18b94867b44cc103832516ce2d5c5b58b71058a14fc078833c816f17142e68559129a252c2af80b68893000457c8af122ca2c3a222c5f10bde2fdc0b385f91315004e56b88f1088a112403783c9090a452416685f10be6004c07e80dd011a11842c08c210502308c3d38b268b0317c419887490ee21df43b5865b08560c945ed4449800a004c224857b84c6303a224c005066229f432d857b08922f6a2bdc65b09a62f7c224c3251289004e00085f115f22bc458084fd0025111616680010be217cc57d8beb17e22f345ae806901fa0c94222848501ba02343af875708c210ac3a844458be200145fb84d312f50d3e1a78c56886f0bd406e434b866217bc1a5855f13f217e43b1434b8b8a17342ac8c4318ae134c1a5434f8a320d3c62943cd8abe15ec4fa435189120f241a88c21188e312c19885f920d90d4628c8467048e0d446128bdf18ae2eb46278065070703c48dc820486a317c426987ef069e2e7c616850b0abe2a8a1a7c5f106621aec4eb850b17650d2e2f883310d762efc4ec43458aaa167a1a0c0f106a90bc662280f117490afe0008af501e22c2214ecbfb0b9a17145f785590d662782123c247057a0aec5ea424791ee2faa0bbcaf304c62dfa0b7c001087213f41318c13016b134c60b404189a610e201fc27f0022081c0bb8bdb09a62f7a005c77b0b3d002636c864c800b121c8c04001800a463c000909f000b002400080610be200fc0028b8117fe0b7c04788fb030a05bc0188033020604340058c21207611242238c1f01b6119c240847f08961dbc1468b65185a309404481b5068202fa005c009000a0b7c5c085f1011e00040c2810d168e054c01f816f23220604045800b17aa46c45f582b30abe30b402091f5036a309403ac487083901062338471209e307a005c08b0012001416f8b810be2023c0008185021a2d1c0a990bf030e00fc0b791910c36189c3728633001606a45cf8c2321222c9c227809c801700fc0028bff00120b7c5c085f1011e00040c2810d168e054c0b7861b0c4a1b8c31e82b5011601842f780bf08ce11cc35c4005807e002400085f10bde0014020806d23620acc05a80750be240ec0498427001200042f785f3048e16240058b85030a00cc224847f187a16fc34985af0bf22a82123c5f101260004030829d048e42fc0c2816f0066040c0868449088e119c23f844b057e0bc41a080bf011202145fb8b2121221eda1a0c0610c7a190437186e10d6e19441a089c716d50d061fb85af09350bc60308bfb16e22d4c6298089007a054c34642bf830e00240c085ef180e2d7c5a18be5181a30142fc834f007a054c04483f704f22cf447280a71645091e004806116fa43b45c880eb08f202fc31e86410c8a1b8c37086c30d6e1aa436d8247116e2b5214ec0090002018447d8b7d21da2e440758479017e18f432086450dc6) (ReplayFast.packedGroup 6 0x3cc05f863f0dca196433e827f051e4554872818716a205c6083817084e3012c04680fb00d243d40d780870be62f945fb8bf301e611cc26980bf067a18f413086e301020aa435b83e9015a2fe422585b1093505d62f885f3055611840ba8331068209c46028c4f0526134c46143418be60aac2f88b231662134c46188f504c20cf61bc843884e317c422788c113860a4c2698c0682eb17c42f78b2117ee2fcc269833c816f001400990f50be217bc1be80b7210605b607a8065035e021c0a48331040e05dc31f86e50cb219f413f828f22aa05b40c3817502e2042432d417782de30145d48c4f01de472a0b7c469017e03cc0788b9882db03d40349155215206720a4c5190be22f945cb8bf717e605161b484d30a16283a05bc00506fa17c42f785f308c2067c84185f3055617c428c80b706620d2c269887d1386275c4d588c30132076458d40b78a322f945908b9717ee2fcc22783690a162812009d0f5035e021c0008af916122bec57e806501e611a41988207017e18fc37286590cfa09fc147829305222bb457b808d00aa004c87280f715de02a4083818702e1004e19885f10bde420c14e40058bde001406580d7034a004c5c08b8716ee022c03282c1016e44445c882990afe0a2423a8b75162e0a3c0228145017a038c80c8b730bf206ec5aa8325130505162278b88816f2ddc1608065170e022c0d280d901ae032c2f785a7171214dc23480b70afe0a3458b8201028902de5c38b8908d2035c06c85ef0b4e14dc8c08b7700022bcc0d280c501a2032c2e885cd0b9e02dc07380f1162e2dcc0258149037605b205bc2c100ca425a009c013016d05b60cc808104be04741ec821b006d052606c85ef01ae0f7c2d1414581ce0d52009c01300022c1c1318c128027001406b80cb02ee0a3401a8031003e0a24147816f037e15fc0cf829904e217140a481450026021c0d280d901a217342f985cf02da11842dd85510a5e0f8420b84150bca12d4180861306820d441928bdd138a434a1a0c19f06920e1c451430198a62cd42278a5e82ef00140b78149028a16140bb8012839b157c880417782ee17342e285f30b7615440e68331079a17342e285510be616ec5f18b7118b20c944a58283129e11742ad8415128107365fd8bcd060214ec5fc416f8292051400983c9000a07340b782710afe0f242e685c50aa2163a0b7c341066216040b7434197f62f345ae8325088905be2f8894d128e157c3144149800a07240dd81450292098c1bd816e82cf134c35d834e8293146400085f10bde2c3c27e8b0b16122bd42fc850b154d05160098087000a069406c80d7019617bc2d385a30a6e16a40a48bdb18920194160814516d2059c3438bf082cf0c9408482c100ca081c8e88248828b31141e481a501b203440dd81c9174a0bc4623866b017e18f437186b7028a0fa420091051861052600280d90bde035c2d180cb0d0e0d0400280d701b217bc2d385370b46004c04381a5048e05240df816706020cc41af8b5b17ba2e54031810908d203c405f863f0dca19640b8818707bf0bf4883435f837e00041af83250b122bc21afc20700ca035c06c85ef0b4e14dc0d280d10be217cc141894d128e092422e842f0cf20e2c3618645017e0afc20a83de860306fc04381a517e62e5c5e68b5d08d203c403283250cb9059e2f98461033e059c198828306a20c945ee8b9506022c7a1a8cb5716d60c0458a416797e62e5c5e68b2116ba113c0c5832510e905261a080130792001406c80d1000217cc0e6814906a210e427e81670af60cc4141845d082a44121a8c0d90bde035c2d181e905fe441a0a4c5f306a211841af8331050615ec192814886bf17c45f98bcd1642059c227832512e10d0600280d90bde035c2d180cb0d0e00140e481bb00260f24043824706be0cc414e844917be081c1a044498376134c21c826306f50d0603281c90376035c06c85ef0b4e14dc0d290a5175a0d04627435f8a3217c42f78bf3172e059c5fb850b130a2a9c1a489d686972cc45d68c4f0603062c227887a853b146400085f109fa2c2c5848af50a16275a141c5f1129a251c21589428027004c05bc00105c1004e2e2800501b246042e6855901ae032c2f7801317b6312c8b9835f01b2460462591730b8a17342ac85f10bde06ec0e48c470bf241c4557833102d62fc444f857f033d004e00280d9230216142e285cd0ab244548998087034a035c06580b7002606fc180828304e20a642bf8289051a067c1478201053a0d2c5ec8b5b172a434c5da83890212062c02280e3002e162c04d434b864a2d9c5ab8b150a7e038c1aa429d853a45bc8b6829d8be2252c4c4816b10ed0a0e2e285cd0ab20a0c14e8bd9179a2f84198855f10e50c062e285cd0ab217c45f18b7118860c9462c853d129626248e0816b0afe067c43b4013816e001406c918101ae032c1a5801306020a2205bc00501b246040dd81c9016e098c1bd8383816a10e21afcb69064a252c4c9899906620cfc2bb8bf112c219b44ca429d864a0e0c1988b5c85072b7c140c33120e905de0008afb066211220a4c9d30871004e14e8bf6800b00140008176800b00142f98283185a004c1e4914906be0a0461185bb185216ac22b4013802609c414186af05322ef40228bd500ca00148d18c2d1842021c04882c7051a080460f83890a7e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x45248b6427184e20d244f289ee84e326542c1899a840b02fc2d78b3882df000457d8b090662157c89b416986ce17c42f781bf00022c3c6068be318a603ec130846901e62f2c0b78281166a0a3c148915517f607cc10284fe8083004c00280411896311c2fc8c4b18062f6c2e685c50bde17cc1a0404184e2004c002804102d20b6c5ef85cd0b8a17bc2f985bd0aa231542d6853b144a0d164f7833f158d0b6e2e685c50be60b6a020c04118ad09c600980050b9a17142f785f304e22f6c6018c4b188e17e41a0c5bd0aa231242d6853b158d09c60028379007e004c2e685c50be609c41a08bdf05b716f42a882da868309c40b485cd0b8a17bc2f985bd0aa20b6c62a85ad0a7646ac4f742eb852e039483f42db8be217bc26985f908ae2acc13fc575155d09c600085f10b9a17cc5878be318ae0984269852f130e0c945b881bb00022c3c034814e82df2f2c0728297050105a66068c0709a617e46068bcf0be217342e285ef224e05a20a4c291118500fe009800521ea06bc04385ef06fa00fc06580d702922f6c6018c4b174a01941b480ef02de311c0e48b6913020c9449f89670662161c2bb8bf1119a0baa0a4c03f01ae032c002837d002605240e4827105122b64147843921ea06bc0438ae106d203bc4c0842f04fe2b72140cbe304ff019483f427186fa43d40ed8271172a2e5c5d98b57064a0a02138c439035e021c1b480ef130210bc1628063017e190c36c869504e2157c83c8bcc84e306bc5f18bfb064a43c20edc147236644020a4c00506fa004c0ed8bcf173218346068c0700ca052201fc00506fa004c87a81af010e17c42f7803f17b6300c5d2806506d203bc1a0816f188e140c233827e82df2e9462581af010e17c42f791d70bf202fc50c89b70c7a05ac371866503c6142c622416d866226a201fc00506fa004c87a81af010e17c42f7803f02de076c0b68b951766140c032895d0122036c1448ba9051e03cc4e5416da1ea17c42f7836904e205b42814285a29244ca0b6cbe30b9a17142f984830b7e2f742ac816c84e303bc1b481af010e17c42f7827108ea140c13fc0650122036c144828f20fd09c61b481af010e17c42f78503040b019404880db21860a24147907683b700141be80130be208141b481db17c618445ef84d30f160522102c5f10bde17cc5d98bad09a617e42de84351761076e1be81db00ca11d41be814915d5076e62b84d30d6105be1be90f5035e021c2f885ef179e2e643068c0d00ca0524603816f0a0505de032824282df01945cc809101b6120c1468c0518020804078896282cf02442f990cd0511052687a81af010e17c42f784d30bf2286442981dd03b6051627480bf0b1a1b0201fc00506fa004c87a81af010e17342e285f305b6051401f80b700d2052404680f501ba119c24185bf226615640b7833102ce0cf431f86e50cfa05dc103820517c505de142855f17660da446a89b282df2fec5cb8bf306d205b62d78a2482930014009837d028a17cc1558adf04e20014009837d028a2b7c01f85f10bde140c1038065066243d40d7808708ce120c0a486e50c7e05bc0b3c6851879052619880870cfa081413f8293166902de0008b0f15f62bd42af833122fd00fe002801306fa00fc05b807921ea05b40b38bde828b43d42f78147179e2f948d9860d181a1ddc4fc89b10bf20d0c1028c070dca19cc8a4906b1801004e00285f3002602441698289051a009c10582af028a03dc0a485f3000a004c16985ef2289052606e84850b9a17142f785f30b860d120a2c01305a60244144828f000a43d40d78087028a2f6c6018ba500ca0da407783d320fd0516002801305a617bc0a280d9133d05162f9809105a60a24146820b055e0804013828f21ea06bc043800107a6051424380dd01ea0d2c57e414586fa43d40d780870be205241a580f501ba121428c913302ee2f745ca814517bd05de04381af21ea05dc32086e10cea17bc2f989bf04850d2e0008af915ea218c032836920fd05262f885ef1732301c2698519180a142c50789d7067e2a9a009c01301b217bc06b81490b4509c65ca900b163d052600291ce807f00141be81488027001487a81af010e00042f98013160e2f6c5f88065040e0cc41a0834b007e121c13882a904c2304a01fc33117b6019460190f5035e021c623803f0dca18fc622817181e611b405f403f80022c1c07d80870cb219f401f828f22aa43940c3817116990d2e5f88c0300022c1c2f982ab165a0a4c072827f0cfa1b9431f80bf188a118423588c11876122c22988bf082a30c21a0cbf10662300c1be8ba506d226a20bac643017d02de2f982ab033e02dc19881750682134c5d6900b16610d062f889ab11860da41498b1a82eb17c45cc8b23180e062c269887c816f17c45f28b21172e2fdc0c5836909a6220a03cc0010be22bec57e8af509fa0cc403c4013800a17cc00980b7179a0cc40ba8341090e0d2c13882a904c22f4a1a5cbcf179a2f742f982ab08c22c7c227829311810d065e6833106822f7a0bac0b7179a0cc40028bcf0be217bc1be8b9506d226ac269908317bd02de0028013016e433c0ba433d88d21f8a138c04b011a03ec03485cd0b8a17bc2f980ad08ba020420a85c30aaa16720bac06521ea06bc0ba82710662081c1a08c4f08d20cf21a0c4d314f90cf607d8087180e) (ReplayFast.packedGroup 6 0x29845768aef056e018c0d9804302e2026c31986e50c7e0cf4584417180020a3c149919d15f500fe8d880670f1e2d9c01f82c4828300045684079820a05440a0400b8002002c12b825915fd004e02380168017001404780010be2004c0dc8185006243dc12382e1011e17c40dc8185006243dc07f909102ca060447d8079016e002c0b885f308c20732005c8fb02ca06040dc909100f217140b785e70b9a097c2f9852f016e0bcc182800b0ef6304c2f984610c260c0203cc37704c601e20b8c5f1011e0614081802502ca060447d85f3059a03742308467090e18740a38bf116d2311459680890b21051e0a38438816f02dc5b0416f80022bfa03cc439000217cc57c8b0715e20c94215846100f1004e00082e1000a059447d81810026098c1bd81710afe17cc230816e8293052421c4171800a004c131825f01fa05c20e9c04d03a507360e68c1283a7023c2f8867a839b10e4162842b00f20c945e6855f17c505c61bd8005048e304c2e685d1043610e403488fb00ea05940c0808f0be6022c217843108562f9c5b081b3016e01e4230845d032e012c5e98207211219e436186450c321af40b8808107d20e8401b8103002e073459d8047172507360e98c1482e3191432a80bf0282041459d80f1169d002e2f7800a82df10e4609814988562d8405b8078828f10ac03c40b7864a2f4a03cc28312ad01d6031806516b5004e0b2818111f6023c00085f10bde2be45838af515e20194160808b03560c940098b0f08ea157c57d919d053215fc163828d051e2bdc576803101c6011405e9065085607144c585f91615004e045806500020b3458482bf08d202fc32086e10cea004c1248201040e0a3457d4013859a00042f785370b4e1214586853d16090016000800500262bcc12d8b7e802700140008079002600148d885f3016e05c4198814904b609541548c1302de170c03a81470be6170c0df85c50b9a45242a78c1b182a27f44f741479816051c6068c050b5627d20b7c3310be22ff460b84d311860a445dd414982e20cc405b8005236200040b781cd0292094c57f414980022bf42f885f315ee0aa40a441cd800201d427e416f80022bf458385f3161e16fc0b74171800a46c40008afb04b62f9a05bc00504b202da0b6c1bb01b902de000825715fd004e0098005000201e6580825b181d004e009837d000a46c403c8c03174a2fc41b4816c80f3004c1be8005236217cc03c80b702e2095415481db039a2ecc5e5829107a105c60d7837d23620acc87685f317ca2fec5cb847501de0da412a85bd17f216b43c9824482d303bc0718b22816f0014009837d00f21074243825b070501e68d8800115fa01e403a80b6802700140008171000a00040b48013000a09640008b0f000246c457d825706f60732009c005000205c400282c90bde004c24385a30b5200fc8d890ed0be206bc1388bf1188a0bc461d8c49057a019c23583f5017e420431e4271835e001416485ef0026121c2d38537007e46c4876825900022bec15f8b09160a2c3415e846900ce0e241fa913c80270014000801302e30964580416984b22c1a009c00523620964009403f890a413a009c00115f60cc414e40058be600140098b81170e2df487a808b007e05c45c4846901e605a45c885bf0b5e2dfc5c88b7700ca000457985cd0b8a17bc1308b750aa22e3c101853b158e0d541a689ee82e300fc0098b7700ca2e1c0458005170243d430e8b8d04e22e442fc8b8701162df40008af3030217bc2f985bf17120b3c07981710b5e10ac31e8a670dc6118422e86b7009607fc8078507171509c65c6918b170218745bb806521ea2df40008af30bde17cc5c480f302e218f437186b705022dfc1308b750b862e3c10185b106aa09c429b80d70b3d0a065c0861d16fa01945c681710c7a1b8c34080f306ce0a04176403f80262ddc0328b87011600145c090f516fa06041be8b7303560da40778285007e44445c8809108ea02fc31e86e30d0241fc8f0828f0aea10a4145403f97022ddc0c0803f085e1ac201fc08b007e03bc0d58065186d0b6e0489000850b00140098b8106fa2ddc87a8b7d16e603bc5c3808b035601945c6918b017e18f437186b706d22e345b980ef170e06042f88b890a32142c507842b201e0a062d88b8e82d306fc8674041840603cc23482b500ca17bc19e83550c7a14dc371859d0b4e1a042d482d3215e0ba2009c01315c500fe24385f10bde16a42d180d70a05004e0438005000206bc87a8013007e01040df8169160e2f6c6018c4b188a019423780f30b5e02fc31e86e30d021adc140827181f601a40fb81fd229e14141384281a11a300a0b4c005002600fc02081bf0bde05a41408ae108ea17cc2df90f5035e021c000828505b62be48b48bdd00d203ec2d781f703fa453c282808107d2127c35f86970c8e0cf43bf833f0fe90b6e0028013007e17bc02085f30b7e05a40df828115c20a142e685c50aa2239c8a4916d06890a162e685c50aa2239c51242838bde0a0c19f8978839b0cc40e64281a1ea06bc0438c0d17c6314c032846901e602fc31e86e30d6e03cc0008b0f01f601a40fb81fd18b2453c28285b104e302041f4849e82d317cc2df81bf21ea06bc04385cd0b8a0d9c1bc816915c21544473827122d22f7417686890d861914142833c84e306fc2f78271158e)) (q (ReplayFast.packedGroup 6 0xe542ec44fd8b2e0b121c3c62508da0e1a274c1bd06b513868d0809c82db01ac0b644df81ae07da26ec1cb06b5136e2b385f489b306f40fb4475839611d224dc1350276043c18d448b890601d223ac2d92029119e241827088af23bc0f044498906409a223c0c7018a0d6a222c3c30ad61182221c38b204d11061c583be887300d41e0443585b21692219c031047d10c60928223006d107620e835a885f0674054442d871601d2214c20d047d107616c82c4882b036c1ad41158062045418e823e87cf1b5c03943e587060db21c8c391071e17621f1c62521c2050a152c2a50be90f8615a83df81ca011414b83de84832f2412043df810a442a175c08505d502f604280bc86ab01941aa42c1858241e21eac40d205101de030807680e70184039424180ca090204fc085013d05ce0438172879f019c1e7409b810a026a1e9c06707a9050e031814287a3022c219409d810a0272050c08501410f36373866287931b8432543878dc62a1a1a2c6e306890e0e35186a086bf1b2436343518dbe1b4a1a7c6970da10d3634b86be86971b6436040178dca183c00b43458c16005a0b3c0e900c2059a1a0c5dd20ad0cf62f7905e8603024482042f181261102058c08d016102b604680ac85cf024c22142e18126111a127c06d049d0a36048828c850f0244143428981220a22145c09105150b7e2f78608859f17bc30242c58bde180a15fc5ef0c0d0ade2f884da856717c426e429d8be2137a142c5f109b10a0e03783e0810301a404040ab811a02aa054c08d015102be04680ae829701ac0a5417f811e05fa0bec08f02f9060e0478182850317c4270427f80de0f8a138c06f07c9002e213800a849317742f242478726407a0ffc05103fd09160368ff680030004584424380022c1a10fc001160908060008b0283bf000457e41db80022bd20e9c00115e107360008aee832f0004576418580022c020c0c001161905c62b585f482cf46bc039414f80d642a20a6c10b029301ac0a6414781d6186a0a0c5f50ad60c9c11f40bf811a02ac7fe80a8816f02dc0c581891a5d02de6ad818d1bad02d603581bb029d028e2b7845c80f306fc28a81f880eb01bc1f34047837e140a020c515007f06fc280400b800a467c00282cb0bde0d9406c835d0be217342e2800b00822acc18285a31562154401f86568083002c02081808017001485e8b7f000a0b2c2f7836501b20d742f885cd0b8a010418285a30015010600282cb0bde0d940e590bd016900fe2be8aaa80271a5c35a400b8aa2195c22b857704fd00160208c13000a01046074005802600140dc90bf03264244045816511f601040c0800b06f205c421c842f085600fc8d882b316c2018c0d9807504aa23d45dd8b45164a011c07280bc80eb002c0208bfc807f00140b288fb008206040058379002606e484885f3016e11840a340138082303c002800b008205bc045816503020de421c842f002646c412a82b3007e0acc5fe8b9b0366018c077836921c641fa01fc08b11f62d5c5af81cd06d200fa009c00502ca23ec020818100160de421c842f02de022c0478075016e43d40a480130146035c0d2814117fa059c5cd90cb01de0da483f80bf127e190413c86e11682194403c4167800a17cc0cb8460828323ec5ab8b5f01de1d72051c8fb02ca06040a481d300d2023c2f885d10b9a17cc85f8185006204340d1831d01ea029c11f852d075e0202020c00b000a23ec0008041160e30846018b6904b6098487a806317b62f0c1928203048219e43618639014606e484890bf165a061c04280e5052e011404d40a3800a002c0208001160e096c5ed82611786080c61090f511f62da40318325048219c43718681180605940c0837d174a03bc1b4893f05ce09e4147919d17e101060b2818111f6023c2f885d10be6022c0a0806904b6098403a80410372424407d90bf030a0abc0c38193003a46741908081048e059c05188f503b60d9c0f98823011617c42f781b303be41fc2338473085e13fc5ef83251165077e07980e5165d076e2e281fd065e05a626385e48147091c2f982af00ea022c2f88bcf16862c8c5dc8be5238e011c14a8203048222cc33c842b0d8618e4051416796b62d7c5ac8b15166e23d410180e50086026c31a86e10cde087a020c8fb00ea022c0b285ef00260b7c5ea8b9f17fe30a45de81a9056a03bc101804120ca035c06c81c5184a469c1aa85370a76169c616404184060ad404581650302040c0868b47008e01041aa8243085a0912020c08b0a7614f46168c1f090a0104611401386fa23ec03a8141011605940c090f5087210bc218842b039a06cc10080d7018a059c5cc8b9517260c9483d91db0cf21b0c3228619017e03948f881050025059e0d990f511f601d40b3819703b603bc1b480bf20fe18f414786e3233a4554332818703bd059e0b4816704920da447a907e84932c8c5dc8be5052a011405e420191f601d487a81cd011e17c40c28103021a08045ca8b9316760c9410180470482091600b87790cf108062f8808f030a043485f8187036643d447d807503b603bc1b480bf20fe18f414786e3233a19940efc1df02a243e41488b4083b701d45e78b431772471c10190a700f1073647d8b5716be2d640d580ef06d241fc1478291233a2d720b8c08b037242fc0c98187212223ec0008afd15e2) (q (ReplayFast.packedGroup 6 0x1c3406880c300d607740fe8e2c8ef71bfc3c387b501a2030c0fe870d03ba056c76a477980d601b40348f2b198638fc0ad870c8ed71bfc3b5806f00da3e2478885e90bba1dde3df876f8a7a3e6a3b5c0d501a217a43b1c5db0a011c1e670815918fd1bfe06a80d10dfe1404383475d82a231fa3acc75902ae05746da47599ba2054c7104737990e054463a470781a2030c7ca87590e1a1cdc7ca80691a2e1d7419687068ebb01bc0ab8ed71d9e0ff43ce475582ae3ada383c06f00d639e47378e2d07fa1c1a39bc70d0dfe035406880c3098a14043aa87370ec61d6619681fc8e6f034406a8501004a00643ac813906521cda3acc06b00d21d64645815118ed1d66035875d02ba36ea39bc0d101aa14043ab80d300d6009400c83630e6e1d9c3ae815d0eb236ea3b3c06b00d2322c1928cf28ec701ac0348ca70eba38b23aac0d10dfe035428086b70eaa1efa3afcce31cb6054c701475d81a2030c012801902a6055c19681fd1bb61d6619581388eaf0344061806d00d601a40128019198638fc0a981571e2237b47518139065207f23aac06f00da3fcc7ee853d1e511d460378f888e970dac390c3830de51bfe35c832b0dfe1c843a581dd0f691d2e2ed90590f0d1cde3ac81dd0e951c8639080d10186176c82c81fd00d2328a390c6b906561c8439b47078f461c1c0ee87848e9b055c0ae8db88e43176c82c84c50e411cc63da81dd0f0d1c8606880c303fa1c84398879c8e4301ac73b87211da51cc606880c303fa01bc03583fd1cda3b34390c1570e1918a62b682390c520c6a378c06f00da1bae28e85548dcf0ad41aa46e584060b0c0bb46e3809603d404046e181b203240fe42f1871a0bc236fc107031a05ca1cdc39b0bb11b6e02d83c1078a1b6625984228daf01ac88d46d3900a02643fd46d18bb61792364c5930d8f177c16246c389460f02360c4c520b91afe0cf819d00a602b235ec51d0a591ad6187812906411ac61d283b5006d1aae1a1836c8d47015c05846979f0a339c1f88f8c8d071a0c1404689811a02442b6823905591a0e046809105f208ac153467b84560c8a140c76d0eaa0a04341872b0d121c84356867b02d61a8c048808f1d151116049808d005e006c222845e8cf71ab433d86a30d2d19ee1a4867b0d221f3233dc3390cf6176c1bd85e90a2a0afa34bc0cd0196024479d83650d221eca341c2810d121d5435680cf019a032c04887330e461a0c35587f30d2e1f5434883650fee168c35887ec8d2f1ccc344872302d61a5c3f646838f52026434182790fd91a0e04680911ae10a0614086b50fda1a143ea8733011a023c13c868302d61c8c3a2812f03411ad614087b0867b177c19e46b3852e35c2140c6ad05021acc3d780cf01960234048808f0d0a067c39584fb1b2a3a4c79f833105263dd41ba8f548d671c8414086ad0d66033c065808f0f6613ec35a42818d5a0a0435685e70bb61ecc3dc84e50f991aee35d8d45089a34fa35dc44f08a239aa35cc5db0bcd1ade2ee85e68d6b05ac74946b38d5a0a062f380cf0196024c04785c90bb6140414046b186921912357c5650be91ab619687ca8d57159c34a46a9898212d2353c22f054d0aae046809105fe0aaa352c08d011e0682344c08d011e1a22351c2790f891a866cd82951de11a5e13c86828d2b024c04684608d2709e433f46918126023c27682b28cff024433f8691031606346e746918cfe02340488d270312354a346c0cd0196024c2f7836500091a260f9819e8d0b024c04786848d0f0234047819e8d0b128414e46838122023c5bc42ab8ad20aaa19bc279066e158c340c3510d2119fe0468091011e352c73d818f1b8519f633e8765067e1d3a33ec33b06921e6233dc7d906921d5a2c3c4710b0d19e611582ac8ce7023404786718ce619c46e9818d1aad19ce3398e7c8cef097c1c046758056032c0a546739b8a063c6a646718312062c694466f89ca1dc210cc0570159085e10b82190bb10d160328203068919b607f866b837a0372332c4550be9198e07f8661837e037232ec48504e1196e0de82cb06ea0d6a027c04f01011966227844d1a55195e02c81388b5716ac523465385960d6a328c09105a20372327c0eb00e5046608c906280c7018c859464d80ba00da176d10905d107062d782ec82270704089814a8c6311f4318464b83860b441ad42a38546191e07c80ac8c8b09e42bb8f488a1f143c321c35f0de1190617c83808c7f0cb42f6463d84560c6a09dc10d02f904de09d801d026d18e62e9852c8c67121c2d2463187260a0a1e3c5650b850ef61de8021078d18b62f285c70a5d18a62ea85328c4f128425b4625894212e230ec2390641186e11983228c330edc299461583e60dea309c305070118461d784648c1f0774289460d8a42147c01b460b89420a12304c5990b2e181428c46078b320372302c1f103d60372301c1cf0a3116fe09783208b6308cc18d45a9876212d22c8c6eb0cc1163e17c8378801b0194356913b2136450c00681768b1b023407b80dc8b170e2c20990268b1315e450a838d08c906be0d781ad0b1106be0d78e1d036a3a5a0d7c1b3035e06dc70f4589836206bc732458787120ff41e787cf00ed161687086308b0304640be457f821a06e40c9817c823705f485b811b050915ee0de81fc8a8f134427d45418a82151c2ec4559872e) (ReplayFast.packedGroup 6 0x1ac1fb83fd1ced005e2ab80f10f0e005c1fd8713004a155c38681530f8e178c3dd806d00d21bc43df8d190a7a330200bc557002e05443864017802e00941fa83f70e2601a406a87b7003202fc63640198e260fa401283f507ee01a40148019078231b43db80c300321d9c0564017804a0fdc1fd8557020a1c4c02180bd013e1c5c00b83f507ee01a4689844f0f49005e28a80e7012a02141fa846b07ee034c036806900be009c230856f050e33146898ccf0ed60e2415d8017036a46da04fc3e90052006401380d50f6e1de41bb85f50e1604fc1e0844b0ade050407383f507ee01b4034805f198a335404f8cb4827f039c1fa83f700da01a402f852b198a344c66a8cb5089e027a06ac3f70e2d02f605e802901aa2b542fa40bd81aa00a422a82e6813f080c15a809f017a18d409f82408287135c0bf412189561762078c1530e1903b61af869e81133e747c8855f1e7d018e0d4810502850096031806f0f4600943da8062804b155c0318089004902fe22d85f4811302fc037806d0112054c08286f501e20dcc3bc851501da103c78f8f631fba051c0da83e281db054c037806d00be3c8c7ef8f671fca0ad40768147036a0e1a078c08900de01b40788f231fbe3d9c7d782b501da0f2a078c06f00da103c78f8f631f520ad407583ca811301bc035808881df0b8c1b740bf8f8a0ddc1f4806f017e03463ce840308123f7a05fc0d3018600a400c8753061615bc2b683c0804b018c012806f1d9a01bc2078ed0811339b42078e70804b03440448063081e00942ab80e9007a02fc07740898a0a0222077c06f00d639c2068c02500c6155c035806f1cda04140ae80e9007a048403940258aae03440378025030e0624077817d1d3903be2ab818700c6103c0c7806f1b4e030c00c80ab015215bc3e240bf8352115a03cc3e70cd1018e03780690aae336c03c8ca100c6341c282806900de01ac64181a9020a05440a191030cd2087c061801901e207840c3818f017e319a031c06900de01ac641855719b601e465081a9020a05440a191030cd2341c078808903c2061c0c7806318cd022628586fe80c703c4034806f00d6320c0d4810502a2050c32a90f3204201b465e80c300be00640548063199a03bc14d8497091e334c37c82b502e9018e078806900de01ac64181a9020a05440a191030cd201b465e80d1004a022415d8063091a07840be8189192d03be061801901520a3c036806f00d232f414d8cd3056a03bc1744207831e0b0200bc089040e005a160c0e3013901e603780690f6634240358c83020a1bdc683877900d201bc0358c8306e633ac0d9806d197a0ddc66982b5064a01e4079846905ca0b040428c97032a319a234c06900de087c2468469091e34143ed87190be91bde034806f0f6634243cb87c680f301b40378069197a01ac64180d1018601e40fb8d0b06ee0dcc0da8cd319d6341c15a80f3064a11b437b82e48f6701a4037806b19060554386418d80860634091479780d201bc10f83e909861e1c3cb85f48f5f172425b477b8ba612e22abc77b0aae1e1e03780690f0e33e468384011a191e1e03487870f16340a3c3c3ef07d61e1a3c7c4011a0d1e2e1fa878a88af055c22b80728ef71ebc20484030f1e1dea04fc297013d1ebe3c7855700de1e763ce8fc28f1f0ff41fb83f11fa2155e38983fb07d200a401280190aae12cc3d783c302720c6429785cd0f65155e3eb878f0aae01a463a47d78f1e01a41fb87d387ea31e23c7c06f00d21e3c0378069043e0fec1f487b28f9f09e47fc47a7868617ea389c0690f9e1c4c3d38cde8e271f3c1fb87128f9f01a40378cdb0f471e8c7c347c580de01a410f85f48f6f0354069802915aa42e400243fb80de01a43db83d507f61ed468343fb87f20fec68c47b78f8a1edc3da47c580de01a481b8d1c8f730fec3dbc3fd07ee3fc23dac06f0f250f2e0d9911882ef15a42fa40bd856a080c14b80bd013e0f2c31a8bc902ed1ece2fa87af89661e5a3d6c00b04851eae688845118d51e9e1fe8f968f47103c7c5479d881e3f1a3cbc02900320f0c2b583be8f271e4c206840f1fc51e4e7ed84111fbd1e3e6398e0d081e383a3c5c3ef19f91e1e0348d188f0b1474297477f87e23f423bdc06f1fbd155e1fe8e148aa7155c2e385528ef3034406181fc8eef00ec84a476f9ca6055c75747638ec639fc0c68d588ec7063c0c48d4e8dff1bfc3e3475784061b9a3a9c0290032159c2b283c08e33035401487188e6306b485a47198ace0b9a389c06f00d2336c1fa8ce48dff1bfc3a9879d098a1eb237fc0d10e26030c38681fd0dfe1c6439887168ea301bc0358069191a0fd4641471980de01ac20783f71ce2055c768471780de01a465483f519411c4e19687570bce17743b187170ea201b43b78f108e171c4c38c84910ace1c2a3abc7530ef2131419685e70bba1d8c3a887770ead1de63ce832d0dfe01a42f387630ea21dae1fb83f51a3d1d9e2b685f48ea71d9c37f87530ed601bc0348d1b07ee3f823b5c7630bc91c6638984970e311d4e3a9879c8ecf1d9c3a9c06f00d2108a37fc7530ec61bfc2f247678e1a1ed425f879c8ec7035406887628ea71bfc3b580690f6a1de43bd8d1b0ea61e1c38680d1018601a40ee81fd194d1d4e035806919161c343a981590ece0dcc653477b8ed60cb43da87870ef6)))) (q (q (ReplayFast.packedGroup 6 0x32a20c6c2b90319018e0a880628d5f17bc35743e78ada0f9a30cc56b0c31089e2b68226831317740c44a4185fa08ac1374a338a46409a517c5db058a0b641e54a2b845e1e12512c04d010123be2b288ee9447016c1df4a1989e61462509c1f5141d181e2cb860694230b343314a0f86b20d5c06e4a0589da14622fec4e50bf927f606380c90b4527e606b80d90b4505be2b2816f046627d24fbc08d0126118a4b1c08f011a0304065896285eb0bd42ca85c093eb410c29749f181ea02b24f7c51f075614b24f6c5350a5e147c1df49e582ba054463e416f8aca05bc2e148238aca0eec411416f8aca27943c2825f04ba05bc2fa49e593ca279e12f825d02de1aba4f2c2f5060e0c1449185650a6a14bc1dd8521049e0cbc040826a93c315242ec49df83e6068a409c33f102525ee1dd897a93bb031c22b49db8372418a4ecc05b027126ce4d98a3492f308f44bc49d38346067c09289d28ebb1d6464e875d18e1237e46f812283bf459c0ef49d78756128c25c49d3811e00da4e8c5650a5d1ace79886b31db5272e79e8f530526364a4e3cf6d1f0217e47c249c5930217024ddc0931375246648c8f371b0a0a54774491992320a4414b8d789233358c1498ee0915f0d0c19f88ae82f705ec48c42c7858e0a224e1c5f522be067a4dfc50105650cde2c183368417082c14549bd8386418a4ddc38d006d26e64dc8c8902ba38aa4dcc15102a632924dbcad5000923ee06288fa932b265447e49b393fe0cec4d249b1867e0db24d5c4a902f626ac43b829c93570a1415b82e702f6083a4d1c179056d25e68018985134525be4b789789347049418e499f867e26e24cdc38b13092656566827913fd264e1fa840f19b5262e29785d50635262629785d50a3e14841908987824a00da4c2c30d061e00da4bdc3ab12f5260606380c90b4d25ee097897492f326d41a4896492eb1ad4190830d006d25ce4fb858313e125c60978322928b0cfc1a1894492cf1e9c4b385fa86d33dcc7a983691d69209e19d8826908f211c424496f8686259e19f8950821f043c08885d892c707f40cd491989520ada48ac919092224524aec4a705cd16262308589087640724adc5d70969255e06380c506c5254e1c5827e91bb120446e494f83e625361938612928f23dc18d4943803604e4352494186520dea49fc7210bf524f61a183e587ca1e9a487c5dd02d123ee0648502810f148c04348758a4a21d247cc3a7097123de1118231006d23d62b3846491df164c2dd44e78ae217d21a5c1750696139a473c2e30e95239626286d091830f2c46084fa91bb024c47c450f8a1e17f246ac32b0bd123362728a7e908f139442348c3865a0dea460d04d090e0f2a255c035095522fe19586b88fd31fa414e41898a3a062208bc117029122de19486b8916711fc2bc48a5846614c2451c12b047a0c82448c7851122179a44fc85500ae068244cc5770f4d224602e851d077e0e2c12985549107172c2f345b585c616d243ec3b50a6121ee064850090ef11fc173487584961552439c5650f09218e2b2853490ab06740d080f70159214e00f8035077d20ae0288268904708d429a480581b6409c2a947fb892a125c48747f588fe120437847ef84660c823f4c47f0a011f8e2aa854f049a168a3edc911097e20423ecc49712211f5e1bd825d06f9143624390108a13030406581fd0d0d141e2838fb70a1a3b0a283c5090a0e3afa3e2cec11f6a142c7dd47bf890e0b3a3dcc0db09f51ede1db87b5871a0b9a3d9c2530bcd1e962e484ad0bc91e8e2aa8551090a409a3cec56b076e1af23cbc51d0a611e4e1db878b8ad614b23c3c4cf09691de616183548ed7169c2e047538986145a3a8c4e514f51c66029871781f202a21fcc40b080a0fe47e14713894212d4313838d00b60f02386c521044a14ba113c521044e14ba385c1d90d55195602e8059097111562c184550ca919262b385ba8b3b19242ce46ff8b9617542a746f9860a170237bc5c9057d1bd618283788c9319242e146f3860e170221bc307086d1bc62ed82c48d3f176c0b4466d80aa02c21cdc399073519562c185608c9f120406e46358b920ada2cfc39308fa0b9a2cec4810b4d0f961f286f2879b0f3434d42ff85fe170a2abc1d903aa21521eac3d51109123e01980210271123624085a288d3147423443e385f20f8a234c5dd0a9d034e2ed84fc8187034c061445781ae07f222ac3510dde17ea218c57d0bf50fee0dc80dc87cf08bc29a43e3845e0aba1eac1d7105506460ec81908797176c15f438785fa170a1bbd0db0bf507061188430822b042c08a418d81e60702083c10703190dbe1fe878a86bf0b2c33643018ace170a0a1c1c50285081e021820685d30d0c2fe42e5864e186a160c5f1030600cc85b80d9142a070c00242bb8af20b9c250838d09710a6e13185c0851f121c16980dc8483120c2c5421f806a093a108c4c10a2d07860f985188313179c2f285510a9e120c2c582530a61051e2ee9058828317542aa413f8ab62aea078c3f701a1035606a8a4b0aea293a06ac57d0aee2912069c0bf206d030e05f8d1907aa347205fc7b90f2502f625082b6813f071409d40878a4a00da035c2110601017e01e864e8053082412740278b3a036c2cf402580ae02a200cc087021206b430b401780d601a400b80190ea2321a00cc025002e) (ReplayFast.packedGroup 6 0xb453183110d5a094c3758707878e1682356c68d019a00b4134824f0a861e5c2ec84ad0e7118b606780cd0182006c3e586ad0da21ae4826808104c218b420c85650f2e1682356c7070eda024439a833f0d5a298c3a1872b84f22fa2356c6ad0e551cd63b287470d5a1cd23a3c33b0fe2023404882791ae63ccc14b8edd04661d1a316c0c1003618b2383c6a70ed21a9c3c8874f019e0334356872904f21dec2b287070f820d243cc85db209a168428e825b0aa91f060488be88ef71e4439482790182006c383862d84c2020431684190a691c1e3c880cf019a024435c85e70f3217741a487070f191a9e04680910d4e0a02356c08d01221a9a345c6ad0d151de606680cb05020d6a0a0c5cb02811d5e049808f0b920a72390c4c50e711c1e2d385831e911b9e06680cf0b4e0334016824f012632fc0488707198e14e43f046e58cea0334016824f019e02442d386e50dce1c1c29e875b0fd60d243ba4707996e157c66346e79996157c67b46e5819a00b4127809319da321465f818b064a1d6a36fc4b307851aae1a18cd68d17163c140466998be32b414b8cc88ccf0cc4675463b9a1e14ec65e4623812233340498d051a1e157c3f684690fc1180e01a8033062116ae1db877b0c31135601984a701730a7405c8284893f0ab407c80aa893b0cfc49f89b0893303ec02742ab85560a0223ac7d9126111be423885088d70c9c37a43998732135450a4439821e00da04fc29d013e0a121f0c01f08710f7e02980b0879308bc2b682ae86e308bc2b6852e83130624378434d876e12d2178c48714210bae2fa845b0ada0862025c04b13e10b4e4db838d00090ad61a48332850f15b451542058ad614d2101c10d02220ada0f3cf6f0a7a3c2a0f1ca29135e0d244b041d3804e168424382be839b0b4c14641a99ff20cec31141a78e421aaa0c6c18b1e4a3f5c29f8fec8317062c78e85391e4d062e29e853b1fb1059e6968dd50316371a083c70702c6055c72c400d839e0034259851a81c700c40994079805e0f02021c10902e5005e10b8286801b073c28d8167020e038c00681cd0a0a0d9c54180790c06090403380e3012a073c1b38505190e074c641875d08d6010c0d581a7190231ec1b8808f020227940c68c85089e081c31d834d0932127400b85af08ea323a0c6c665028711fc26b82f08087010c07181e30cce43448b8809d0896113c642847f05e2134426b86df18f5041e071800d039a02544ef8167008614141b38a8300f2073c0f386690cce0f248b88123020e027408185192386321c63d844f0286321203cc50506ce038c0b38043039a057403c81e682cf073c071800d039a146c26082eb056a073c28c851b048200ec0c6816700ce08120c6c1a70352063408982031b71059e1b38166856b038c00681cd039e146c26082eb0a32090415a42eb812a277c444429b82ae36f20bfc4d102fd079619485ec839b073c28d84c1098628fc071800d039e146c26084b3039a1464120818f0316061c0c681c5053615b42b781e48537038c00681cf0a36146412084b309860bac14d83b710b90bae0c5818f031a044c10282b598e61f4c63a41cd831e07342fa429b90860264406420582ae1d34101c3f71b6d07960be81d1803a29fa0c6cdc71b960fdc63740b9838a05f2033c1c911e100466d8815718dd00360e7851b098200540e78a7b0a36130407a84b313be146412080fd06ce141446f825b04c22a1c14d8553001a004403380b9035239347258e491c7614f41fa85aa8173021405c8df51bc237dc6f48df308d6080c29e87788173063c54181e31c9a39247198e3b0cd214f45e486e480cf393c5418df8802302e40338065056a00440e8818d1c2107460c78a8307c238e20c6ce171bce11ac1754011856a019404281d10a7e11e4373818d05d6004471b81e51bc9074615a806503a2063c54183e11c6907466f18e0d08de0baa033c1d100ce37ac5418e3c80cf0ae4042806708f20bac0c68ed883a3390c5418dee831b0ae410240b98aa602ec0d48757017206342d7868b07be0d340e8849f07ea39021efc5531b6e39cc0c7889a817306a405c8e3707be36e23abc1a9017238e46df83df831e0f7a0e8c53f0b5e226c0e8885e801b154c54687c1056a1d5c00681a91a8a35246a385af07ea14fc52347c19ad6349469b8d6d1ad235bc2d783f502a220e2006c00d08d611e46d647579a8234b46d18da71b5205442d7853b10bd00360068d331b5636bc2d7853f10be05446a3400d8a7a1f04006875707ea3582546cd3b1b02360c6c48d871ace06a423583f50a720b0c0064a87839e29ec28c80fd018a031c1be860106c92a0e08281e494ff00cc1e04a7d806a00cc53e48df839e29ec07e838083cb06a40a8818f0086237c0f24a7d86220e4253dc1cf0f89220678683251edd1f1602880810832146a283c5070f8920a6026813886ab03ec0fe401591e20524062801d0101003e23e839300e9003600683cf001e00541aa47ff905207740ec87fe905320a40eb888094ef13b415b4a6780ba08fa531c32b04662986441831a94bf0bd41ad4a5d81f607e21a9c53f0a763e2a050c1b902f9022e1c4847100ce022c0d68353236e004c8ae917107a2464c0b580a094af018460c4a519e1e0c947b94a4f8ada1af2525c15302ba38b23aace5b0eaa338a522c15302a2)) (q (ReplayFast.packedGroup 6 0x384c2288d3088d3114c2268d2e842b00d410a89d1078910ae02e83c487c7204c40a43c993aa260c19d8a0c8713075449e436780a202021b1c3f707d6340a198c4011fb50ba63218510857b0c14137427b825e1a9213bc4950a2509ce13c81a985c606a20c5c56b031506ae13c8093011a024404780991aee352c215816b0ef9069e119887283170edc4fb4175898212da015c0cd01960d943454019834e0ba2008c0110032062c3ea40238d0a008c046802f0056006c016817483171a143d84175826a274c09c4019802205d43918019031606363418508831700443a2417580221fb4008871b00321f740eb80cb0182061c0fc818b011a0244047842b0f5205d473d87450f0209e4399856f0cf1062e049808f1d0205d60b5878082c3033c0658093011e26fa008c011019e00bc03a81670e7d022e14a82931bc1006600880cf005e1f2c813890f00e9004600c8011019a032c016824f0d060d6c04587810ed21dd419586b90f060f8c0f3408b80221a0c00c808b00e205843ca81750f19058600c8011011601c41b381610f9605d606680cb06b600b412780cf01260244047832b0d7209ac33e822b0792179c3ab85030b4e06340ba8fbf09a609ec3964161819a032c008836706b60064016824f011601c43f3875b06560cec135816104561cbc13c87e08033004400c816786561ada0b0c08d0122059a00cc5370022022c04680910f021d8400c85530dfe058414087330ef21e5419d87ed04f2059e6b9803b01c2024c0488f450b0e3d0a0b0c08d012208ac31e8257054d0066045801100321a243ef40198cea1d843c08061019a0304049808d0122023c14087330ef21e5419d81610fe60c2c1718e8d1e663d646bf8f5b1c8e09dc13984710712038401d801882c315cc2c987ed0fee09e415a90db0f4d02de75681571ca1020e0a98dfa8023022c3e58161016e11cc0c580cb0056052c06680c1011a006c047813303ee020c1b186d100221bf40b383fd0e421c22008c07108d20042041c01b005604cc065814b011e020c39c833103560af4234c15302ba386a15ec71d06861c020d5c08f1c3a19cc0a986fc8107024c0468083011e11a46908dc91b8a371c6e080e100760af40d583fd08e2295a239c1610f1100460088dc087c70cfc1a1874887933a5429e8e82816f02dc0c5c18b0d0d0cc636883310795062e0b080cf019a032c060802b005a07f40a583e308e616f42f685e50bba1d5c127850303161c3c3b6878907920cec19f876487931f341e487408b7b00bc00d80cb018207f426184c7088a0efc3cf80d187fa0342239c6d10a2a0f2a1f1c0cd019600ac1b185db207e250a05bc161019603040fb80b682c3033406590590d16176c1b240b7803600ac09980cf019a032c06080b70e721b5c342808d011e0584262833108e61bf41f1870888e7024c0a9815d1496389c71284d308e5058603885bd02c226e22dec6d1019a032c046808f0dfa1c7431f870106c61c141a18670816f006c015813301260234047871f02ce02dc38785bd0f120334046802d03aa348c070803b0b0e14dc29e824f1b9916f6065802b065a052c3ac447387fa1e82234c0910cfe373c6d981570df90f8e1fe8166879314ec29e849d02ae3982198c0cf01961a1426184fa8317033c0668091011e17742f185a703163c847838f171e5e3a1c19885390ee9062e06680cf0b4e1f0c049808d010602440478175031611cc1e48d6f1d12390c78d8f2d01c20af40ad87308793023c29c855f1d0a134c3e842fd8ad61a5213dc77104f21f420bac1750a7614e478241759e9a14f4784408b8f7a033c066808b02ea09ec12f825910e60bf213dc51d04f60dc414042fd8dd6154c2ef85a284f7147406680cb06b60dc406680c1061621cc19e825d08d21d843ca86ab0fed05d604587bd019a0234048802d049e05d417e83c90ef216f41f1825d0c2e09ec311862d052a1c9439386ad0e5118b6658853d1955188e666853d196d185e3bc80910eea1d6c3c687e10e5e09e419d8cca8b7b0bf43bc87bd011605d406780cd0b4e18ec372862287c71ef40458175019a00b412786b90fce32e429e8cda87930a0417ec7bd0ada022c0ba80cf019a032c04683e306e20bf42e385a106b60b3c31d87430f1905d604683c90ada0f8c1b8826302e90f2612f8263019a0304140830b0aca14bc0bac5c70bce0334065835b005a093c3b087950f021f9c19d81e681171ef40ba808a84fb175429841678ec6059a13dcc670a7a31720bac08d07921de204bc669012e316c1488c60812f0a4c14a8cae81171ef4049808d0106024404786a70c5a16f437d87610fda1e5433a87810cce0cec6498ccb18c633b46688c8104f609e413e80e508e20e240d68109011605d430b842b04ea025c0b946ad8cce0cec29e8cba8b7b1ef431686a7019e03342de86ad0f1a18ec383904c8d5b1cd423445bd8f7a18b4015802d0b7a176c36886b9209a1b9c28e855504a6298c18886ac8dcf413406780cd0e0d16f63de862d019e033423485a70c761d0c2b285bc8c77033406785a7005a093c373863a8e87033406785a70fca1fac3ad87e10aee0d0c67b4469819e033423487430aca168a372c6e50dce1f82333c091011e33343338c968dcf14f437347438a3a17742aa87b30f091cd682686b90da2176c06780cd0056) (q (ReplayFast.packedGroup 6 0x1b8c0d147e78e4a0c8207cc0f9015d1cee39d87e6851f1cec14740e78e76039a1b1c73b06c51f9639d87e48fb31cec3ec42f18e760bc2110c73b044108b639d822c8f431cec3d045498e76152221bc73b086d1c3e39d870e8dcb1cec372471f8e761c7a330c73b0cc1021e39d808686fb1cec1be464d8e7619321e8c73b07a1183639d860c93571cec50749a18e76284a303c73b0c0d262639d898893371cec4dd49798e7625e24c2c73b130925ee39d897a92eb1cec4ba48f78e7623da358c73b0d61198e39d86628ca31cec328435f8e760d7a2c6c73b0b19181639d86048c131cec30441c18e76070217bc73b05ed266639d900281bb1cec06e40378e7600da4c8c73b1ff525762768a7712ba0aca0f0c4ed03c1046e08d82b285a30a340e682d1059d261e2f784da92b30c9c17c822b12b1260e2b7902c92c313c40f040a78ade029c156495f8b261be24acc67b04de45e41c044ab806212aa3eec73b06c60c0c3ee494b9faa3f2c2698e9a9293130c4a3c4ed0a2d250e27682c4927f1cec4a346218c42144a46fc9db0345232e2b58464917b06e40c981f68f8f0e9c25a47bb8e7604ac4c347318e62319239dc73b0f8e298c3dd48af915e0c7243ec12f10f916fe09788af0b7d22ee19088af8bae12da44dc12f0971222604b891902b602523d7d03f09861eba43ec5bf10e7175c25c485f9f823c6c29e8fb0908f04bc25d4843814e1aaa41cca511cb120be097877f8972175c18e4363941e1522078c0f11a321dfc7ef40f181e20d8c686482780ce42141e5481f875e1e2a2d4c5c9098a16a21fdcfc11f66157c7a340f3814644a2073c08f07f503960728d9101e635f2072c0e501ce3d4240ec2911ab920561e183bf0f0b15ac3c24813858a0d92198c3ef06611fc67e98fe307d63fc21b0c0cb06c11fae26084ba8fcf3fec25c47e58952129c01b472f934228c419d89fa8d771aec3978d4308a639d23f0c2cf0a051f7e28d81bf0a2d1dc625890128107020c66b443989020b9a147c091051d03ae0e1858080c303ac03082b908f24252034c069009a10e2045c08b16210bc616782f1057d01ce01e80e902ba01ca3b7c7710edd1f761bc8a1307011f362e1846101f21f32116c56d045a089c35847d98bae128c25288f70b7d1f4e4278a3f097e2a2a3e8c5cb0baa15423e6c461004a11723e1c0c901b207da1a3c16b066b0cec1a383348f83267c4e04079803601e211dc1bd083908b6296860d047614d2110c221045a00da3dec2130622151203bc3e900ed0cd619d83348f6737745228e2e8b5f3dc47a785af1ef11ec62c0904902f912762c1849c8cb3070c20e433f867e196213ec23304f90d8e1fa836289ab10f426a46a780621a9a308c56b0c21014e0cc80528d4f00744d5458781d6161a08ac01d0229188e1c586a685db188c136409b81ca0bb404d47a1825a049c04346c18d82172482b479f860607bc1c044fd89ea13f23ccc5dd0f0a094c3754791884a10b4211478d83b200623c4c4870b451df62ee851d0f0a1ecc3d1477b898618fa3bbc4ed0de11dd67a08d9705263d5a3b8c771158a160c56547718aee15f4561476f95922b3c2ba8acc816f02dc66b476d9d76397c0ab8ce68e5b021403080e10eed1b7e259872c8a97016c36f4095812a152c69c476981fe07f23b2c6030ab11d8e16a824e8eb70ca43ac459182d6075419d90550b220cd23acc31b0b9617a239fc4c30bd9152639f82be86fb0bdc1be45438a92150c10983108e9f10641de474986060e023a3c601039646223a2c5b90be91d0e0a384dd0aa51d062ef84f10b360b12102c3af04091cfe1bd837905e20b3a376c6ed0d1e0cd2037c06f13351cd60be8183038a0a12398ccfd089e33ea397c6bb1cd11cb602d848f0785025604a854b1c620a5c7224729812a0a4c35947278ab2409a392c01f006204d226ec2d509b9137e06384de8e4320a4086819e87a711dc1e946818bbe0afa20ec41d057d158e19d834914050cce2b1868106651c7e30682390a651c3e11c897480a703dc02980aa8e13220c18e47078ab209fa382c5e70626176237dc94512b111d623a8928827f290c09f8abe8ccf15a433346e783960cf2372c60d0a610bfe2b482fe84fb09f483346d78a62175419043b9877212e2356c51d10f91aae2b782ae8c9f00cc010813280db024c03682d70c9d1986049847f0cc119ae3558d871aca0a446bd46179cae38040a98cde820f041c30b465f861e049430e45338ada14ca31bc279056918b60e58500846f08dc098832087c707541718ea91d56157c75243d185b219aa13ac1370eb902761f1862d06860d2440f401388da039c22784d302e6197c13a80130c6e0f44003809c8d571aac79c82951dd91aae14b82931dc51a9e1ca84b885930b2412745458a8a15342ec45438a862782345c02101011a1e01981488cff085c1464679890a01d2339c0ff02d919a603480fd01b919361c8864c873311fc1cc46678ace1afa0f1c1e313e60cec4cc46599322288419d89ea867f0cfc4af834913590cfe1a1833f1291190e0f18343067e252a31dc8bd115e22ec19d88ca8c5b0f8c413882e8c4700a413743e387c6207230bceb5193a056c71045bd92de26ca2a5c54b052a0a4469d454b9a6a0a4c719421f8a96121416b821f00e914463b78cd888e71964705446988d2) (ReplayFast.packedGroup 6 0x154c246839c8aab1c9c2aa4a578156031c33f47278ab2083c3934a1385b2284a078c26d0ec60de2068c0d101e1292e1c086dd06f1157e2af840f07fa368a2afc55f07ee36aa38bc5710e2e117a51ec2530f45157e7f48fd70abe3d2a314c629147a103c2008cd8947b33942018f829327013c040813106451a5e4c9869692d712cc1d3896a927f2a2c25f884e916f1c9425a84b7074e04a4157c2af127d19de45b86771495035606a8a3c916f130c0f24677865217b433b8a568d2f33947cb83f71f1519de45b8147004e0ca40a38677128240ac13885e70b960c6c18e849909661a5a33bc147065218b413885e70b960c6c18e823109661a5c8128676919b23345444a5794c62a42292c5d50a461494528c9b906391976233865d0de127364e68a6c8d2f1a5c2ba8577153527365318a6a91b3273413c88d89497298c51d4a3190d22adc0eb88a6943709e446d48cd919a2a82316c0db158113ae0e584eb0c59283616685a093df3e34789853d1f3d26264c48a9c8a97016c2a5803302692756233839c92f7264c4bd46299f2e337c2048f7e846f18a42598236847318a411c884390860c8a4c4ca63151d25e6364859313a91a2616b82ce8c3b160452843a584721a24314831b074a0ed44c242378d1208e411b861d13ae0eec4c2496b855e0c7221ec43d0539233e0eb88ce91370eac4c2488582921d723efc12d024e183238fc7df03ed14be344856d0a5e17540dd46f389be163232fc193056d06ee451898880cf23c403381bb0a3118e6344865f045918661198643063516ae4b5889a847b08cc11e45578c32062c37985aa8a67119c28c42378d6a1c7c29985d5046d14d6344856d13de089c29a83bb0c710f56442855707aa286a1dcc27f072a12d2157c5d70771082613d8a56836308240d8423d855e08f2075c5cb01d508f613d823c91f309ec525480584f620123b8c38f0ee11a9e01986a68e53147c50642dd894623e210ac2dd0e5106c600f8214802706c400942eb81ee0baa38fc6890e3d224e4bc8a30910b221440081dd112525ee7c18f8b07d63e5a323c12f05ca09ec19387d9129e191a421c05b09350bbe0a68149061e0c72157c27b12f50ab615782ef0559029e053884305df0bbc1464aa78bae0c54553447f813e0b9c06c813b08fd03ae2eb80eb14ed07360e6855293e3177c2f789f0944717641c884b114451f663ec88f914652abe0ba86a8955b164c2e040478a2e1f0c02342c7858e099a4f8c08713e10d860668360955708c402d8322954f23e41dc4aa384f628cc1d3882e952f12842768a770cb20afa4e9c9b911ee0c8a1dcc30d13720ee44c2497589da281411dc23b057d21f62ef85ef0e4a0c9c81c831d0bb208c44e94725864e175c25283b3894624fa0bac3b3074626e44c8817484fb09f439246bf818a1afa11ec12f10fa12e411e8974951b072c10e4647864e07cc8ad861514660be41818033004215c405685f5215a067a321c5d5061a0c3c35888a484fb0b94833827d0256190a02ac055053f0a7c3234a8787621c3a392c2e520ce09f4392830f0d611f7619386488d5b00cc17346498bbe1d043ee4643874a261211ac2350d590d362b5834c83931d4454241c78392071c15f41e38c86078a080c07f0c920402541c32f05d929fe2cb85c094f70044119898894af0c9c5254029860a09bc136802905aa0de2528c13b0639292e097882f148f0c74521c3b307462612519ca310462088c5154a3186360c8c095898494571eec4c2831c85eb0c1437a8381037a0bd41b24999818e031406481ef06ca0df240bc3d9083d13be0f684ee8da71b4c40b47e7861a1f9a4bac2291321201609789d70b7e12dc252899881d713b4075421b87760eac4ba89851372092c10d82db100a0a223c7c8fb0a3103ae07582be86df0eac18689b881a303441b7878f19f1264e4c98cdf07fa3e1a514c56b20592886361817909da1072509c9f906c91e161198784942303241854a0f8cf2122c1624a0d87521e2a501c10f0269015602a8059034527ee28e86eb07161e8a387c2330e1d27de06480a88f9b08d411280368caf195c4ec85308e1f004429886d70de7147c29089b88c7326e438744ef89de14621a6c3b70c720d32324c6a3009602bc058841f0de6008433c459d8c92159c2ce87cc93e7122c20f447f817a11fc04f46bf83d205e435f409f8942027a4f8c9910bb121ee062887a8db71b6c20f49eb894e12a417380a1056526e609889b893cb029406e49e19cae055c66f49d58aa615442418a3293a704a4043482b80ba20aa4e0c5030a3126fe1ed8552937704340c149b9825200da4d3c1f50e911bb61a485fd02d61bb24cfc46b129a1b760de86dd03f125ae13d87d88f8304bc13d87c092ab006419a84e302ca02f23e0c7d9096d158e3e089550f82158c4d347c18f820cec4cf896a8f73398c67881571d81085e10b828a8f57026458c473b83a21cea2b4c4f70796070c05e43878ad20e1a0e9c1d3059d13a63dc835a88a34024176444f89d20b7a226c4510f56113c2268d8a8f573df42298d8e8e631cc43d5844d08a631a2228cd911f1e11447bf48df8ef226aa361c9bd20c613cc15f41a191be0682286c2bf0a1a0b3a25dc12f0b7e12ec25b805d0d8526de2b8902c936729f41e049b184d6099c07e8080935f180c39349ad83fe))))) (q (q (q (ReplayFast.packedGroup 6 0x22418286130dea08244cf4089801a0c9c044831d0b96179c14c88f914d90a6614c83270112101418e82ef0b96179c11986dd1496097c3ae885c85330c9c044800d063a172c2f3840504560a041188985053223e4265833306fe0f5c1bc825f0f210dfe265840d06f10cce1ec814104aa108a14cc3270112003418e840504560a04118898505320ccc1bf440d84be10841d18a6c86ff0de43eb825f20561e42199c5d50b960f640a087e304a22b1a14cc32701121014115800d063a172c2f382810bae132c52184b883930e8420d800f07ae279422f4089880a08ac193828101120c1430986f5039208264cc862d07a217020e4c99f011105e613c858306650226202822b0502088c20687bb0412022418b8231064e07242f881790fca10f42bf837f157e13ac2f0839b05090726206812f05320c9c206812f080a022411984bd09962afc1bc81cf067229bc54a81c90a1d10f63f482b6841300342068209064e1adc53641f983f2117a206c3270112292a1d4c8a714621eac5344089881a00341048089053318fc5364179894e05e421e86be838307a406e83d7084502263418405081a0704006820906060bcc19384cb0bce17240448299075203742bf843f05390a660f489a303962502044c327080a003420682090996179c119829905de1a0c0e082512036022410e8411064a25fa044c327080a003410484cb0bce406c11986b704be03640f490051282070c208875510b611641c9808888b30c9c2f3901b0b8e17142e4800d08d20e842fa819f08b20e72234c579011111066728eb902ae3972208ca850ea22a52206c327080a088c1188683081a29441198a6a881b101412f8683062e08c40068033026a1c941d184110c7e10342104411801a10141188033026a0e8c341872504be0c5c262841f081b0f6400783970bc2002c2ec44079232238a202c00d064e0c6c2e585e70d06190c549404f809e0204026832287e319fc153424381260234226879a8107020c72841df8be217cc00282d31539002e002824303be094400543a987522afa1e0c08d0126117a1d4c21d12810ca618d826b061a093a17ec3bd15810bd62698d1285433b4c1fb8ed085371ecc0ae829a849b030c220811982320bd42088405081633f20f2c1e5049a0fc42018fa883cb3e8c67483f71f4105be23484731c11046617a8119080e0ffc68c41199a0610347e840ab80660f0a02ac49915750036006832700aa2b14191400d864e0154006812b22f21d24040405585fa298c006816f03ca0bf402a832901561324177861503e614643a386b90d6e119c34b883301aa1db2055c27b12d620ba02ac00d05fa0ca4055805514c6046202ad15b03e60c8c02a89de8233003409582fd01560ca430a915b03e605bc08c829f033e070c4e182a10ae10466194861522b607cc18d85d10bea0a8c0cf81c30232078410e40ab801a0bf419481e5099202ac41742fd878207960f2800d08d6147c1938a9307520bf4449451f88d6003428f8805064e2aac54d8a3e8a3f1f041de446b801a211c53643ab8a621b5c290851f0f750bd655c82f50802100c68e42f59a2a10247f8416f875600340b783c108d60ca4055416f83ca0eac006816f14da04bc2df82f5096d0eae1d5800d07820ca4417846b929e13221e0c00d099a191c26743ab83ca0c9c3148a3e801b0c9c0064365948a323217ac5cf0946017426d83c0857b1b5c09886e4849b33ac1f58cee801b27340068993060603ec1c04229a22e0de20edc4f9017e11bc7f740bf9082215c249883e8157179c2f685cb09660c72006c9cd12b2003418d83230502174418681310bea294405583a706de0af42b840ab939a02fc006831b0bae12d426185d10bea0c8c09885d512b209bc1828531151628fa006c0bf12b200341408305015609b20cbc1531ca902ae23582230ec6192417a400d92b22734126805d050208a44ac8281139a02fc126805d06ca088c4d388b714a202ac2b8838d0bea065c002800d03be0dd40ed436589660c7414085d1130a25ac2fa83ab0ae109364e68959049a12d41408724849b256405f89cd0efe04c426182330446093409f80f1030217d433b8716849b273411180bf0efe04c43418a51046612bc18b895910fa093413682f30a46091c38b87ad0be90936128824d07020de40f683648cef091c0688a3a83f3231c8ca40bf92b2273405f831b06460c34140813114a207e405f831b139a175c25a8a61099d07e6259838b0eb62ac205fc9cd017e19dc26782330462088c4a6846b037a07e40608a510f0e0e2c0618a3a8f0f273405f894d08d606f40fc80c10e4a1e1c33bcaa1017f2b2c4c486770fa608cc09f893f1a3a28ec4a980be95172a2c38b4acb939a26242f5823104462b2c3418a5107162ac2565c9cd13121a0c39284b4845308a41d58a509313133c33bc9cd0cee2622545c24701a124fe51d893f15152b1e815838094a3261452848418922125c4204ac584be12641c04ac3889a28da560c0d1147d2afe1948380957745e4191498b8aca262a55ccfd31f9a103c67f4a618652298255bc05b14052ad602d83c2956712643094ab1818628fa550c6b700510c967ba8e5b064a3c4254ec4650af12a2e7e98a8b1a392a6e1df838b01852a46019802102692a3e24d83229517100c7f84727818e035c0fc45238a46) (ReplayFast.packedGroup 6 0x27433886fc8017002c31e85cb00d203c42f48a6c81e31324034c00b0c7a174411585d70b96076c520830d0cf600ac0fd89b900d20b943e380890bd2175c0ba40898e26027a034c00b0cf618f418689b90ba208ac2eb85cb03b600ac1ae830f0966052413e897b0726027c27c806908de02747db8fa5080633ca034c2370c7a00ac187814903f60942005c00b00d217b453640698016132200bc97b14922804445896914a629342c18388801700ac0fd835d001617b40348323063a08cc11885d70ba20c3c4c287c710ba02c40a487d3002d01a600585ed00560d740fd8129026201a489480a920e6031c0a58289020e02744068803104a2164416886504f207647534069826204a40158089001617b41ae81fb00d2088c119831711ee264451f87c710ba052417981071ee2013c12f80c90b823ddc0ef898108160fd42a08faa80d3002c2f6831b01e2175c2e885cb009e03f410b806881e304c4094811f00560d740fd831b0bae172c4c282e50bce1f1c42e82f3020e044c8e180bd0a0e278c552898d143a164444a400b801603c418e400b826a088c1188a510066022401584b3001644a4058907302c2159c0a5845d04fa40ec4bd400b826a0c5c111823114a200cc4c8802b06ba0224005804f04be095406485c103be260429282ef0aa9002e25988f5062e00cc119822300560d740fd814904fa25ec1c983970016027c2ec84f905de09c406d824f067e02dc2378d99064a1b4a09ac31b01e3172c2f384ce817f27244bb8a5b0b22281a044c0bf009e031430e8089044608c44c88233005621ec21e835d067e10447ba40bf8112088c1188a51006608cc01581fb026a02fc16e86270162221407840bf8066088c1188991046600ac1ae81fb0d0e041c04e8833017e12d209ac089044608c45288033132208cc01581fb026a07e416e875d016203c4312899b017107e601580890466088c118813504fa12cc15e85c505de17d42b8897b03f227dc13842ef8bba133a15ec4b301120c5c0158233044608c409a827d14a20d7419f81850ab225ea09ac68714a10226015835d03f60c8c18d81310bae17442e5830d042e04d417282bd05de013c07e80c701121b8c01585eb0fa624641b488d285df053408342e58bae0dbc25a42bd8bd2217205fc99b074e027c05f84f905dd04d618d86b5064612cc09a804f057a0b92179c1fb0c7625bc1d442e593fa03142c0802b06ba03f42eb887b087a0cfc17242ef88de3eda172c5af119a3dd209ac32309660c6c18686b513a60af4191802b029a09f409a871904dd0a66063824e84fb0d740fd8563016e20c209ac32304de00ac0a684b3026225ec09a827104db036c5084135822212cc1ae81fb12f60e4c1ee809f0e2e118c2808251013a11bc09a425186ba082619f80b683f3117c318897a83b7013c37180fd018e0fc200bc31d0b96175c3ae804f04be095406383691072005c4e588b0822b04540a441c9867e07067bb81839ede0fd47b84175806605243e984cf020e20ec3e381da826b02fc7db411181ae031418540f1813a0d740fd81830ce22002044c24f136101a63e98406805700ac19386830112269c034861512c226aa034c08900561a0c0348233044605d445f8a7280d303c401583270d0602243ee85ef064640e42e585d5061a15240348357065103c60158327001a1a0c04489a704da17bc01a8033004205d409a827d0cf60c742eb85cb0baa03ac2a4836306ae0d6427883d7102623741ce83a109cd0226341802b001a22fc1938405044608cc11881110bbe0bbc0448a511456132c0fc802901e20bcc18182092056041c42e4089864e044401585df080a1a0c00688bf011223e43cf84cb04da0704128835706b20722136c3050dea29fc4d54089864e00ac08885cb063a177c202822b044608cc341800d03f200a42f785f50ae203c41798303041210ec044420993560374506837b037e0b7a088c02b064e1014111823104661a0c00688bf0bde1524104803714a228ac4c284cb03f20c745018111208e108c1ed854513560c0c136420980560c9c3418549080a08ac111800d117e17bc019820911f21e7c265836307ae106c1d0864d04320c5c0d1837514fe09460158405045608cc4db4209841200ac10ec8bf14d90826193800d00561a0c20281f90a920d641ab83a30412189440b821d158e13ec16280290b410876181836307ae107a104c00d006600ac1938683046208cc11582230bde0c5c4f8839b0052022427341f980fe097c56389ab06f107063cf837b06f20bcc12f81c082c313540b0803681130e840fc402b864e00ac37a8613037a0c148c485c080570c9c04489a7001a00ac172867b06460c743418223046217442e58175130a08242f380a904a2139c1d0845f084e10ec10e83390ede2af42b083510dde17ec53c42518baa172c1ec854f0282284c1288378843b269c1bc87d705e607b406e402b8056022400682230d0605d4193900d14d905d600681750e4a1aa2015c089001a0c9c81c85d70ba2172c2ea830d00562abc1048a0300fa0874193826e843b0a641ba821d039614640444333889a296214cc327011200ac00690390baa175c1868aaf0b9617441048a0300fa0bcc55b89a706f607b406e829907b60ca214cc41f0019082630a915b03e608740e5851881130c9c202822b0502)) (q (ReplayFast.packedGroup 6 0x21544d68165010620944328869101a0cdc430406f808e08cc115800b022a00ac1ae81670b7a29b4097882f097626b4041885c809f07240d0404780160c6c2e585e712e229b2016c09100fa00ac1ae8027005a4034047402d8016011c519802d00361a3413d80cf018200ac1ae80910506013c0378a630bea0f0c0b080d5014e079412140d5888a15c2037c5bd06ba01ba023c02b00fa011c80685bd06ba024403740478016024402384a7016e00ac1ae8161004e3ddc7bc818301a902de0ba84670509011e13e870900fa09f4531803300560d74048800b00aa042431e8161030a17d42b885ed0bce011c2e485c720c6411405b81750716119c22f81990a3102de01990630ae200d41458149005e009c1ae8187016e0a641c6845b033e145424480dd056228ec0d78237026a11ec42680130e5a157a14cc39d01a2109c41b8299106902de01381871eee02dc0cc85151eea3de406a80b9071a004c20783fd1f510426441827c802733b46408c9319de318c08480128533115441e427d8122009c015835d011d015602780550f1d09be05b819903ca2b0a078c29f015a012c07841c9815a0314831414180d226c414c804e812302440058167063a024e0978a6c8123059c005802b012628cc06780cd0b460242049c1670392024c3118a6c8127072419185d702ce1bfc0a082d704aa27e43c4848d050a024a0e4c00b025e0722135c12f14e509462d18250812700ac00585bd0cf60c3c0a48021005e0d7483188550fb2020c42240918022024c048835d0fda16f41fd425181220d743f687330f021fdc3f985bd0c8908e6503897711ae1f3c53242379f823ec41fe8cf6841325cc4ff40418dc201020fcca751436273a053c22b014d07de47c8a7283b714ec29c8f1481e3031c17640b981e202e47d084011f5103c67d780f11f71075e6cd8fb908a63e9a0e4c16714d905d60498393146501f6015835d001605d453185e70b9618f418d831d044604bc145807c8383031c06485a482eb002c0ba87c114d905d600584cf11f2132a03ec07d02c30f2437d8349128a26a20a5c16107f2052c7e883f31f8d05863f883311f9a0fd47e2414b87fe0fb47ef413f99ea3ee41fb8fae826b33cc7d683f71f6d032e24f82a880fb2fa446c8a7080d309bc164826a802f1dbc5648a270f4e265a005c00b00d2403400b807d074a29ca03ec07d019608cc4c541118e3e146a03ec07d0466032e00b8a7280df009c037407d80fa005c18d85d51086229442e407d8056002c00b8a8f00fa032c191831b0baa210c452835d029a0822065c4df201209ba034c069046600ac1ae833f03f6032a07ec1d703aa2872034c01700d20c6a065c3d5173901a62e5806911aa29b2034c5cb0bce132a00bc00b002e03f40158223046217b4088831d00d200440654069932201a2065c35d019504462eb8317096d03f600b800b098a02761198a9280d326e41d184b4802f002c18d80170056172c46a835d12b6290c00880ca802f0c6c2ea83230966229400584c51525002e005801700aa146c00b804f005601ec0348a8f046603244ab80c701fa13340b389c5013903c61f58fa681730fd41f78fa2813b09c42d281c90ac603547bc4069802e013c064802b12ae1b8c0ef80c701fa01a431e822b0bae172c1f84069802e013c00584c3019200ac4ab86e303be031c06080fd00aa027418d831d044608cc4dc84af147e01a42e0876b0a8216f40e0409d802e013c00584c3019200ac4ab86e303be01542eb830f013a136c28c8a3f11f616f405c859f0381027600b804f0056255c060807b130a002c261809d0646188c4eb8255028204fc065c5bd1eed027600b804f0056255c37180c100f6261400584c300aa12cc18b80690f2e27f40474069818a0324034895703be139a034c4d51381011e06b811105d9005e005801700560d7406580c103ee01a401180cf1381005e023809d063a172c2f4801714d9027600b809d017f298c536409d802e2a440238ab50bda28fc08c8047802e011c33d822b093600844218239099a059c13f897b1471011e00b804706460c742eb85d10b96175438284cc808f027400b804714c6152c01584df02ce1f0c1ae90e503be02fc26d8450817f00ac00581670f8609c4872857f0a2a25ec2f385c9056e28dc2bc844c813b0274191831d0bae17442e585d50e0a011a04ec047029a298c015835d067e02dc425408f8b7a01be3b78f78808f133400bc0170456011c3ac8017008e19ec31e85d7026212d40378ab0808f005c33d811f0c7a0c3c2e885d70056002c26182370966011c3e180a10a2a0adc7fe80530af221742268089817e2232023c02b098619ec0a6835d0b7a023a00bc017115e005c005802b025203c425a809d026a0224023800b002e146a09ac36f0b6103c62eb83b2813b0e9c1574017801600ac1ae84c3002e0c7418781490b7a020c42740178016130c015835d0966005c87285bd147e0794123845f0665005e00584b3095e04c409484c30056027411985570f2e183418d8985020e027c1c980f1002e20ea083c51911662752078c53312f50276005814d098600ac1ae833f011f02dc427400b805607ec00580c106c2013c03480230cea033c06581fb09fe023c05b87550cfa1dcc3378782811f1c0438a871d0e061bf4376871080d319d4046808f0eba) (q (ReplayFast.packedGroup 6 0x8c2f7802b06460c6c09581250b960c340fc8a210122026413387450cb60b3a04cc04f00460c6c2e5832302560c340fc902d0ae226c40e98642812317d40cf804b05460992044c8f9014d008e0278023001501f602786b88027004c55e402d89020b12011c8bf14da013c044802d005601f40fd8023094211fc01a81290262027c4cd84b5099e18645494089917e00b403e8a6d009e1a143128627148e133a03ec0b1005901563f687230f021ccc3d481ab0fa900b610e802d00aa013c35c8a930056047c0bc804f0c32133c172884f0c7a282c1ef808902e900b610e804f00aa1ae4027867b005607ec50588e3109e223c0c18a59013200b43368d54805b0c7c2eb830d096e00b403e84ce80ab013c35c8a93017e08cc53185ef009e1d9c02a809113a2208c09487cb0c190156531804f0056015408f8129026205e430686190b62175c2e5836f05ca2614057810680ab08cc53185ef009e00ac18f89d7005a175c2e582e100de085c25b80af00a9050618681408127223c0fb8a58811f0cec02340558182033418581ae809f0154027832b0125013e1958055009e08ac2978a92809f0cac04e8055009e0cac047404f809e015400b802b03ca06a419041e580aa013c00b84ed205a1a94119825d0ae218242e041a989da05ec2eb85cb0351013e027832b0139013e1958055009e023e190830f14da0cac04780a6833b26dc00b416b8e9a1cda027c0550d4a005c195802b033a088c119823104c22154027803302d60f140f28a3b099a09320f2c1e5084a145420f80750cf2081606d844e833b01543528017065600ac19085cb061e1b0c0d08855033a227c0258021015e0eac2d5842504fe0bf2058c02b0161015602a832b152608ac29a8a6c83f3093c3b18688811302240fd888f03ef060c3d541e593e614620b5c991155e1cea058ca0509da1f0c4f5895d050a1ab405040558656015454940af8a2a08ea02ac0170d5e042400b89b7065602c40988129029a0c5418c80af0056005c2f7805500221c3c543860d0966288c0dd8a0b02d607ec3e98183175505ae28b85ff0a3613c426f866322f2079202aca9f037605ac0fd805503062eba0b5c1f9137607dc0b541f98d0a251c25986e483ef047c0ba817905c61b94259851709e2146c26f8663181101560fd805481f3047c42e8897143e263c554859113d102c600b81f7136d02be33680f9225202bc0588269018e007c127416b91a6221c5038a17136a05ac04c8d5083ef005c11986d70fde172c03781d3819a1de40e941e58f860f7c08f857f03ca25740ba41e589be113c14485151111073616d9093059d072644b81d51552225c4f48347131d06ee4128867101a206c416827310c906be06680cf0e461c6c3ca87330fda1fcc2d083e280ab015446941a9944229da0bcc7230e361e043b087950b221f5202ac887140e01543d5417591a6232440688b910de1644474412fa16e070c0e282be8243022c6ef40fd87220482046c1dd011903c62be85b4811f09ec2d5812f0746290c47b8320811b0754436401782ea00ac005832b002e03c411985bd13a217542b2870d034e218c1ae828b011a1674351808f01fa23f4453899514d202646b940fd835206bc07e8879133a265c0ea849c81fb06ec07e88a102f222720ddc8b901fa21ba0d7c95110fe08241c441a9904a20343958864811f16f44698a27145a28d40bc89b4811b08cc0dd88a314f602340478732830707740ea889482eb0e1c00b40fd83aa0db419a869b02d61a3c15a81f912aa2a0202ac82d01fa221a023c1dd0c41005e005832b153e00ac078800b06560d742de804700aa009c3b78c2d1f822a1c065801702e9032e11982050ada18e41f38371044e0ed42e985c7055a295c06540178b7a060c46d801705c61d2c21840558056002c19580f10466011c2de8797050e0ec40ba81830352236c4738966808f00ac005832b008e1dbc1ae85bd004e30aa023c0f1008e08f4015800b065616f43c2828702ea060c0d48a7511b60b8c1b5869b0d3a1a64347861f0dd201542db8899092625a2023c02b00160cac2de835d008e009c3b78c2a808f03c4119800b065600ac28e8797050e011c10d85bd06ba1f9c14581f917d106a62bb8a74830728b40c1857706ed005e4cb801711e60d0c4734185a36207320c1ca2d12ca234c31b89b482eb23f44ff8acf146a26944ca81a882df05bc0b18159190105be64f815b1c4504d60b7873102a61aea08ac1571ccd04261958a6c81e3002c1958a9281ab092c1344095812a054c04b40b9a04e034200cc1d5003102de14d836518f1029e26787c0812308cc4e885d5063d023e3508f4680fb1064034406f8776226a023c0cd019e0942016c873063d004e4f4827911d9002e015802d06ba011c00584db0b8a179c2de818504be0c02005c013008e01f4806823303ee002a02ac2391391004e03e800b008e08cc1158115046200ac037808f0bda179c39f80f10b92172c2e383bd063a004c05b875714660e7402a85150cbd01560cf84d70a31004e015807d0016011c119822b04620454037808f0e7e179c2e5831d02c204941de85c70b9203c42f6822306ba061c02a8013041e0a0c17080b904de20c2009c161077a0d74083851513b619dc7bb8f75089a004c51b8409081e3e8a047c35d0b7a29b4097882f0976) (ReplayFast.packedGroup 6 0x165c16c860706be03ec5414085837a002c00b85f11286172453b864b0cb60d6c06d832f01d605dc3ba88e280db019434884ed057e0b7c08485c90b2e16641428a770c0a0284019830105cd0196049809f013213b415f85c9050a003c08d84ed05be0afc2e48285090202a4158801714ee06e403681130796002c26880eb065e0194192898e80cb2f4403280e50bee14140738e571a7a39442368085036e0512073cbd100ca039428280e71102263a073c1b508ee1f241a54099813e13b415f85c9050a003c1e5800b0126005c07d832f0132084448e409f823613b40be80c7019203ec04f80e682fb06f400b817d05b20d6a0bec1bd02fa0b5427686f10016005c19789430b920a1400782ae82fb13b400b8691040a037208dc65b021303fc27682bf05be17241668285090202a2049c01709da024c15982850372172420e40eb832a1bca049c4ed0126005c10280eb0f6e1892075c4ed01261bc4005892281270a3c24080930b41039e0058017150502a634884ed01ce0f4437b8a76812707dc24084ed145e003c16b82d90ae6109c51482bb002e2a64005828f039e0cbc49781e70ac21cbc36a8383121a03bc46d40178d2213b42f88017012628140f981ed134207d408d83cb057e002c2e48a770afe028400e803301520b9c28b810901d6184448e4109899a199425c4093940a042406c80c901b613b40f9811b090211f43fa802d0a2e0b7c2e482b50375005e276809303c2005c14282ad01b20424240847d0fea05f450282df056b00c41b98763055f09ec54c42ad83c2260c2768093002e0a14173803309de05f200bc5c90952005c15f409389da29dc1598093094e3ffc21c42a98bba40fa150c4c70c7d0a7e0a88c8285370ff410d428f8aca170c4f3828e85330d7410d8161027d0a3e2b289f4819b033406785a6831706f43938a5d05d901f63c983b7031601f20cdc6e3144a066a145c04b041906ae371820c827f04fc0d58fa907fa33ba11fc51d0a5a162c3cc4035806a008411f42898bba224435e411599ea045476242838c0a09f6276894305b20afa13dcbd106a627ba0f3c1e71eed09e6201821a84e7103c10d426f89a2285204dc297057216b404d426b8cce17d2079c0f308bd0996085823884a3002c09b40f581ea067a126c0271f3d07f60e481fc849706fc3b442438bba133211ec651051e1f8208ec5d30baa047211cc4b313b108de005891a8467002c48e42319226156c49b412183920d6a04ac4ad0785022e04a808b0241038e00f80e28457002c495420f841e08ac1fe83f5194508ae766840f1941089e26884f884470df40f780dc844314742ee8a3c843b1af412087988437002c48842179e063bec6598eff0b0e3baa0d0c4a50942172481f81a103f5024600d8090841f0a84654420d8e42068a105c7a10971082666e8ce309a632420fbc7670b9a0dc2002c35d000907964d790268147117c051842e83a712ac10641c9837a06fc1e541c18dc2070422b85a482df05bc3dc41bb8a2a028415b41afa09a137437841ab881e0fd467540ab803a02aa0d4c2cb2099069e6ec8ca302a638a20cec27104fe0324345418d91a2414c475418384160b1a0bcc921124a15f448f409f813e1bc20bac221054d059e14a8f348283266c23041338ffe144a045cb1101160a5c6f8413186020ef4068412b81ae03642d34129a1560dea092c45f033212e2016c6610059042627a859b0d8d041e2e285f481f33ebc29f8f1881d70eb410884c10d521fac28d839921ca117a02cc059086604ca065c00b126903060058902817f16a482b40b180161ef2057c2c10f61029e0058542813b002c21440938c6a0b12044c603073501f62e987df097101be068841f1475015625582128057036417340238b3626fa00bc35902f9002e005816714da01f400b868500de2a4a00bca6d002e01f4044807d1526002c143878500aa01ba00bc00b01261e1403e8017154629ca00bc09300161e14539800b002e177c04987850bde3ff40158a97017e008a049c00b00fa024c1158287013a25c4539409d80fa024c31e801701d600ac005828701f219ea049c02b0016005c05f809d012640b42b8823d14d902763a085df014d024e015800b002e01542ef85ef00fa024c119851d0f2e01bc55b861a812702fc058406f801608cc2d8806f0f2d01f6536807d047a2a4a03ec00b00fa1e14549407d8056002c00b807d0baa02740498287152502762ef86c9067a164c0604093833a00ac04e88e303f601f4189800b034e1e5c0dd86a30126282a04ec07d001602743c28a73002e17bc7fe8313062a002c2ef802b154e22ec39187330f021fb40578692818313742a8409d9526002c00b807d01d60c4c143879700aa01bc084407d813a01f454940bf8d920cf42798a5e81631d042ef8023014f13b44ae86590d0101f600580170bbe17bc3c2851d0f2e17641c88321021211fc3b8400b80160cac35c80168017002c00b404f886e170a011ca0b039206ea005ca931452013c00588bf0046013c03e822b12e217bc05380cb14e5029e011804f00fa19ec095863d0456050204fca2f0b410246060808080fb01f404e809081331a5c51d409181222a4c011804f031a0c6c3218023009e0c8c095814106350246011804f00560244119823104d60c7442a85cb061e06a43614091809e)))) (q (q (ReplayFast.packedGroup 6 0x415c02780af0d4e002c06d801b09fa10dc01a8269035e07e40d8821f083d00d6005803504c210ac507841e8037006c140813912c5013e0ed804b0bb6415c0058739015e076c0258987070e176c27e804f00f61704303905b0046036c0fd810080f702bc0ed85db09fa16e403d904c815f076c4c3809f02d613dc159404b83b6176c2f281db0bb60e1c27e80f3009641343bc85c100f70bdc329404b8046076c2ed80fd094201ec4c3809f0c161804079859909fa1a14147829d015e088c06e83870bde07cc32e80db001610dc025407b8bde084c0fc404b843609a4025835500f626cc02e818d004903f606d84c881e7076c06d80f2813f176c00585ef0112027a079c5690991008e0118aac81cb3b7c6af82931dcd008e07e80f30d6e03940bb843704ae008a07ec0e501e6177c82b800b0e7103ce477820281cb164c2dd8565028a2a4a06dc017051e2a4a066c491043502f60bd811a8173128408d40ab86221762054c0c90359029610585d881470a1408d409d817a046a04ac05d011a0092017cf811efa134c74740178da2131c10d8017005e0344368809d09e2131c107402f813a13c427986d1098e024401780a90cd100be01786d1098e1ae41308017013a130c00584670f2e2472017c6d1098e086c00b86e30d72098402e802f001622b202ec09500ba10041f58da71dfa0a5c7b3405d847a01741fa8da1052e3bda04ac09501460fbc7af8ef5052e367a051cf691e020a5c6d540959b463d8c14b8ef8804b00947668ed307de3b22012c0251d960fd4763402588020fac7684017804a1b4426384c3207a0ef400b85db001617bc8168529019a03f2012c6d1013a145426384c3005e005c2ed85ef014a031c05480db0146090401287c5017211842b580ab209a0b5c04a40ab8156176c00585ef0c0229f41e1801f062203f43a181f48173028c2f786648147036c05286d10986131c04e851509e2005c063821b0bb604bc0518247142a008404080d08147002c09b821b01e6028c01080b881b71b4426184c7013a1454278821b0016036c0d5820f01a1036e368809d0a2a002c072902c814b1b4426184c7088a027428a84f109e6005c00580dd01b6029409880e50b1104c6052845f0346123c80e40db8da2002c261891d0da2027428a84c70436130c00b856b01b6090441381310dc61622098c00b026e02dc40840db8ad61b4404e84c7043600bc46586bd2252119c068409d8bb6416411d8518812b20ac13480950139033e24281e480bb3bcc14b8d9c805f00bc3684055992a134c67d402f805e015413086b880ab131c02a865d0e82110c52784c30465015601785ef054a00bc2f780170bb6130c0e984c70436015406883bd00ba02ac2b7814080ab08bc017c05505f61b4402a802f019e13c4098402f898e086c26180db003600bc048902702fa0efc068417d8ade1a5206dc0a90bb6037406d8a18826328bc37885db057e17bc2fa856f0ece04c406e83d1143104c637884850262098c35c4131898e130c1de822880ab005c2ed85ef042a0a9c02a817d0a2e28bc261813082fb005c279817c80ab002c36884c3002e085434f805501f6146411c83e7123908f67b083f51eb908e603d84c304721d3c2b689ec847315bc2c440558da2130c34f80c9042a015410782390d560ef211cc69f0453034410d42158da2131c26186e30466015600b85db050e0154134420f8bb6002c2f781e4840f1b040ed420586ba05840db4203801624ea0fbce651d86055c67941f5803e008429341f38caa02720f6c55b0435079e25f821a80c7018c2c28206835303a40d441918e160f340c841e1830624a20edc00b126501562f7805503f104263598109103a35f20e2c7bf057d06ee17485fc836f06d407cc0f910bd05b6370816c836b002c4964013865a004a07cc1db01f103be12d808481db09dc07680ee816f039c05b820f081e0fd414f8c72835b255c0ef40cda07a214c1884061819a01820d4c0cd23e9069e066834483071fec48a417d89e208f20a2c6b704ae05120bbc6e70d9105ae0e181c5079505162ed8978826319fc255828c8237002c493411985260a5c76f41098d66085414a8ee481eb102410d40c38186086a072c45b033e068c0868238819b002c39e40298016242a009c3050b82004c4af83050b2a08a2009c029060a0bfc009807f019a29fc46f86f4819b0c1430985c106f2033403f810880272acc37182ff01ea039418283c711da004c35940e58d6e0aac82d830501ca1be41c08379021318b41e840f580d6060a075d17901ea0202073c16b034d030e06189530231039606380c906121daa06dc35f05e1034e8bc84b881631a5c10d40a9859a06a2050c1c906a9023604687f9100e0764404408d811a233c4354099813206543e1409f8fea0b9a042c51d010902660dc80ea812b0e3c04a4043835a010a049c54d016102162ee89fb0a61019635c824c805b01944554017805a005c2ef897480cb022c408402d940a1a442768065010a07c40c98a770566172413e802d0505021627680650406005c11d89470b9206ea036c97b0435019634884ed0126019403685171292034c2638777079619741e8835f147603ec098406d802e0194276800b153201b40de8099128602142e48285001e0d6c16a832f06a62f4204cc06d037a002c00b80650d22) (q (ReplayFast.packedGroup 6 0x17a014c1db001a002c0408eb3002a403449481dd005101a60408eb31f2605640af80691cad02060ed80fb019a403405a8a2501020d9c72b8e0100423dfc0aa8f93098603447c3813f04fd03460728f96819b076c006809506aa06f40b08f70818301c40ae89e100d30534700404792a60ee200cc019126a00340ed881100b20754034801703f6011c06081db0682005c06681e1174d03363ce8938818300340ed8017125201a402c81fb008e0d0440881d501ba2e9a023c0a503b6005c49488110fb624c40ed80171252176c06e860f008e1b1419c861f059e15cc0a581db002e05ac49440a591ca076a034c019003624d200cc1db0032130c034834d125500660348019001a24a401481d9014a0a3c49540a5801a00a4494893108ea1f6c28986c50c3e24ac1db879d07ce06d405288ac80d3030400c8069001a076c261851b022203ec0614069803201a2060c1db00320aa4034c00d12521f6c48b80cd02661b2c1c1800d00521c2c4814059801a00a200cc00d0052030402c800b12520064271821080330064408405b8f5e076a02cc1db098a1e3427184e5013a05140b2811f0321009e2218247204e00841ca902501e2028a00ec6b903b5004e13d81b4801b076c00981db0016007448b800d054224a44988495125e01640da857520b20cb42ed80271f310076006822b075e007202cc14703b500760ed90590b8e1e2a006c1db001a18fc00e84c88097016c40a402f81c201da006c1db065a0032015c6b703b500360ed81470c7e00ac262800d0ef6004c01783b7126224a40c1814b1f2d00be0ed80130c7e131400681470ef624c4494823101ba3e5a015c1db065a034c1c081db20b2172431f84c50606012c0ed90590b9212e40ed810720b203f414085c5065a1ae40a3802f0c7e1314006864f01c601a402c87cd02e2043401580d1151a0152083c1db1186034e0ed90590b920cb40a3802f0c7e13143bd902b04e2034c03640fd83b6051c196802f0ef60be4320818b0b1d03c6123902700aa00cc0bd402f83b60cb40174097812e09cc079811919f1025e04b8d0302363432000c181040203cc000405581e203f402a810701ea05dc64c41079f92134c74c405584e603cc02a40fd81fa09cc0798d0081fb345c07a8fce81e3048c4a582790275025e13c80fd1f8d00be0ed81c70c7e131435c85e70d6e172425c802f012e03c40948125001e01b2078c1db038e179c2e484b90c7e131404b86b701b209c4036402f83b6071c2f385c9097204b4083802f03d20dec1c081c30546067a017c1db0d7204a40ed81c70bce172425c86b90c7e13143bd917901e2089c0ed84c500da091c0c9802f0319071e0ed832d03b618fc26286b70f3e0d9c058c953016106be0a081af1f1507164a98f6d04f23dc20d5c1ab10a106c673880fd1ced06be1398f86835b064c0fd41ab89ca21220cbc41d032e10542a341a38bda076a0cdc1cb01b503c605c819303de027405480f10cc1049e1138f94805702e401540f181ae4142052c1ed01e100ae01580ae812712e405281270dfe024c3e841978a8e0714113418d895e064c02f80a282ff03f40cb8dfe805f00bc13c82088283050414d811919bd05060a08ce4815f02a443b80ae82fb079c023417b837205fa09dce9f1fe6134c7f5402b821a1cd4015813a82f3395c7c9815b02b2337c8bc8eb282ef34442698d1682d703742d940978f3e289202fc05f1f1d019670280651bfa254c6ff81191c0101960798e00803b025c005801d0016025c4918017028e247c196816b02f224840f6806482db002c408416b8016025c15089228247347c17a8c9a820b04147668ed30536328a082c10501fa04646544105994209cc76840978ef6076a039ce5702a23aca02fcf9509a63a42004ce0d1a0e39b401e810502a6048c004862b00e6017c7668f6313ba4022027c0970536013a0b3ccf305363eb206ac22501a9052e0f681b4828b02e425b414181fa3e5a09fc4cd0486179a09cc1bf0a8d04c605c80a2825f0fa42ae412187d20f3a08dc3eb043504661fa821a82030fcc10d40fd87ee086a079c401043503961f7821a81bb125c10d40db89a2140a068c4d105c102de2689062815f0adc08d40ab8566046a054c29d023502862f8811a813727740b64095802e0282022c0450135024600b81fc811b17bc05440058bde001203dc9dd0241017600d876a809f03940278d7505223602027c11902cd012e51284b8806b106c0a5821a804b07443264023944a12e4264401b8016006c00ec28f1239006e01a801b03b6176c06d801d0a1a0724274841c803b076c2ed85e70046076c2ed90570cba086c01a801b051e036c005801d0796230481781c7003e009436f8367027e02dc0254025806a076c01185db20ae006c06d801d118205ac1e5902f0cba0092025c82100520cec40c402584360e1c068802504c60984371819b009d007e36881da803b076c2ed9057051e008c00585ef003a1e944c389b307c207440fa80aa803b076c01a84470046176c82b865d0436006c06d804b04c6024413086e30102007c00e802105a205d44de819b0129013e02e808c8097076c01185db20ae1974147806e806b416c0ed401b83b6176c82c800b01b60e1c0ed85db0096415c0278987015e006c1aa828a8037008c0ed828f0bb60e1c4c3804b0d72) (ReplayFast.packedGroup 6 0x2c010848f015a00f4042806b005900f6001856b0082002c28e80b304a614ac0a78551048e15cc4078135010225b449e8a548067049c394812e80630bac016402b8006002c28e828f009202cc070812d0be607943f140018006000485c82d2803b0514014809c802706c46464003800623c406c80130056052401980750062035c127801b036a169c13d4015848e162c02a80aa8027000c0a48033006223c40d280d901ae02d4842814d021a004c03980b3049e169403a8bd104f603bc7bc8cd71bf63dbc7568479058600f40ae81a8802700ac0d18003002a00740a4803111e2036406b8417049e169400940659f7a09cc679400380b200ac0da801d001624d4001828f001624c403280b1000600741478071151225f42be81ed06863ddc0ad8f9e80cb002c0d1809b1235000e005891d1096068c04d80970bee00ac038800b00ca0384008827100061b7c8bc806c8007000c0d1809b01c209c42fb802f026605fc05b811d010607fc0af89c681071d7c04185f919cd02de0d1809b04e201cc02e85c9060e12e41cf83670282055a032c02b0346026c05b819d000601947c580f3018101960d1809b0232046c72e8eb91f06054425980648183068c72a8f7b1d6212cc0a88dfe816f002c0d1809b0eba1b7c288800301e61102058c0dd0005025e005801d126901c609f80970346030400b8071033a09c431681c519ad01c600580970162204400581a300be01c409b801704ea020c83481388163068c02f800b0162240448f8017124a025c060810917a2055405b853d1cb9055603881a300be030400b81551ca90426371800b048a095412c8109054e22aa0aac6e31ede363483481391d6205440c787fc816f247c408853f02a20f9402c40b18016068c02f8071026e030403240978016068c02f8017124a24041a1808080e301c4058813f03460304038809700da0304299409780e2068c00181eb0a2a04fc0608073012e1724123827f02aa00cc05b805480e3068c06086e300be002c03881ff041901c60d180c1027e0674371805f001608340f8800302be01c209fc1a300be030409f415f823603cc7c5407180e2068c060815702323e0a058c1a300be030409f80b082b718b421a41598c5a066a0abcf7b06ce336a008d0690021055612384670145053e05986ea829704440db4147816621d20a1c48300ea10b425184b4801b00340cb409f813e076a004c00d00110236006808c802f005c0ed413d841e076a09dc00d040904e600684d8826700344ee4095801a02540ed4005801a0012097c77d03b5021604281da8133003404c412d847e076a094c00d0531049e14481da824b076c00681a08123076c0068090824708740ed41218442076a03dc00d00f6076a08fc00d088d047600681c0822707240ed4111801a0582086c82703b5042e00687c2820f003445e40bf817e076a081c75303b503f6006841c81e3003419f40ef801a078a075d03f03b503a60c481da81c700341aa40e1801a1b8206fc16903b5034e48781da81a3003428440cd8796076a062c34103b5030626381da817b17940ed40bb8bc6076a059c5dd03b5026e26281da81030034504407f801a0d7203bc00d03f501ce2f381da80d30034468405f8986076a029c00d0495013654a84e51509012612481da8087076c2ee825704ba0a1c37587970086104c1ec901680870034136404183b60984077403b83b6095c12e8084805f00340204029801a06b2008c00d0af5001e7dc80e505363e8c0ff8cee800705b40148cdf0006001c12381ae800f001c7598003002200a430b8179005e14542bf805f015500be00680071d66000c00880290c2e05e426481fb0dc212bc0c68193027202a2008c043000f000c005802919be058c0ae89e11f263804132810b00da470c1238113029e017c06c809d091e409a001c00d03b6002c0148cdf201a000c00386e1016a395c30b815b1f26131424786b700e9001e0148cdf01823aca001c00b0052337c20f842300063acc0ae89e104ca3802001c00d03b63e1c7cb80030a723e6429e8bd105ae14dc80680290846131402680110d721b840e0828f00ba00ec3398e568007076c006900d0052108c262804d1f0e107c7cb801119be01241d7812f0d9a0d3c862862f00060484003802f00ee364406f80e904323acc11683710136014c0ca811c8007076c7cb900d0052108c262804d009204bc1a7862f0d9e434420f83af030e3e1c35c8cdf017602cc23b847100ee3e547c78003044e050c0b98e90809b0034005802919be07ec09b8eb302ba3802024c0290846107c0058cdf0076395c1328e0102ba010e05a8eb28077076c0c38029084613140058cdf027a055c30b8eb30332123c36d8d910896038401d84e1005d00a60ed800b182a020403480291cae01cc700804d201a01fc20c84c5082e1ae47cb82511efe20a47c38187070a040c0868e9104d6012405e825517a214f402140bd83b63a441c281871f2e1ae48068267008614dc29c8f9905ae1694319848100be02f2021c12f0d9e1b3486890c500860f4c0934049870a3e5c12f82591dde2f44024853d034e1b34097404d83b6002c040802900e638040268069018a130c4148137021a03aa062c1db00d2020401480731c0213242598f7f144a032406286b91f2e14040728f87204e091c0198131016e))) (q (ReplayFast.packedGroup 5 0xae7d48fb9053633ba014c07f00260d9c01080c7019201742d1814a804f01fc25981110012309a012c0bd0b9202cc25b80470186004c0108a25018e032402e85a502750036013800d0049009e00580291251009600589288023026c00880270969003602f80010a2e050c02d8035004a0032014c05f0a35004600884b7004f172405e4025802212dc2e480de80230e8c000801100ea122c08180e080230e8c25883b100020044010809501f6041c01280270206038c095813a804f00040df815901b6121c0da80f101f1009610380ae80070104001402184b6000a00ac0bb0005004e131800280231b64006c00122f2030a000c0b3000201dc00580eb004d000600680b3000203ac1194009801203cc0728fa880133e8c08c8fa0800f001c00480f304f233d2004ccef01ea3ee2003cfa319d209cc7d3400180420124070800d099200040038033001200a48bc80148013049425c400781c200bc04a813d00dd000600480490042001c07081330016003405981ff07c201e40e8858b000200440df80530b1a17d453e818502ea15c2008c04901c2008400384c9095a1ed400481870166028c008811301f90046001804901c204cc0ff80010b1600340e887b500f20f8426484b3016a02cc29b80110b461f8c37f8553010e009412b803900ae013410b802b00263fd47de8d1f1c323dac7f281b302a60182015c02b1b4a3d940228fe68057046414d8d168013012401080e10036004401f802b00921324070800b016600cc0ef81e5045245e407d81250045001e010804901c2001c00d8567007e0024019846480130384003801b00220b4c26d4007809202d401084c901c2061c005800d016600b404a80911306073409e80f701fe047c0a3806f14ce12cc01880071016013c3354007899212cc05a808b11c2132425980b501ba00240038069118a0cec45a40319092022c475402d8042012426480e1026602cc00885a3007e00b41e0803303be00c405c8092806702643718015802a08a2018c00b03be117c044826e805b01240708021005707fc2c58128804f003448e402180160034024809b123900360018049016614740058287001a034c04d881f046a01dc070812d0be60344010865710aa009c0dc80e2804f000c11a828f008603543588817006d0086087904b10a9003600180490042005c089807b019a048c2b5809f01d2005c2f7800b0a3a02cc264800d019e02e4054814f2096029a010c28f00921474059802b0a2a008408580270fc5008600180b3005603ac01985f3008200ec0338287001614740e781f100421e8c090806b0f2e012c0184021800615ac020803b050e) (q (ReplayFast.packedGroup 4 0x6c00b881108ea00143b3807d00b2006c005801f097a005c49481dd000e241c47f80ed1151001e00f84bd001624240058017011e24a2002c00b003221c2001c001014a002c484805900162414000800b002e006c408847512520cec0be400180fe0034282800300020444070803f002209c40658007000a139404e81b901c604a2003c0010a0a038413881cf003a13942878fad020206ea002c02d1f5a3ef40ff80e51f49000e001809b001a14140028227028a05340628143017e01fc02c8111036a212c04d816f03ba00847628ebd0a7a3a82002c0030136003403f81110a0d000e012800d0a0a000c113887b017200141b38022800b009400a8003001a141411380a10252002c3b284488007009400a807f0006173c2e985d7095a12bc08b84a30222001c37180210f461c1c0048d9b03ae3b1473380631c0d000e00780050222002c0128015001a01fc01380130042000c613855300121b8c0288367018e032404689b30602168a013c02b02090016012801500160034282807f048e001409881e5019203644788111004e12cc1b3802901ce06ac7db40298a0a00a40d58064805304540fb82730a16327a013c023000d003e01280150016009c007827f000a1d92013c025001a01fc01384b900520414088802b8056142c016c1671f79) (ReplayFast.packedGroup 0 0x2370002002c2f78003017e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38692 : (runProg 6 (evenMask 217) (s38692,get4 s38692 0) p38692).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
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
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4725 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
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
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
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
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6593 := (m.poolC false [30, 51] [57] 0 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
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
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h43 h46 h54 h58 h61 h64 h76 h84 h91 h93 h94 h104 h107 h110 h116 h117 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u58 (R u57 Z2933 57) 58)
  have u49 := (R u58 (R u57 Z2935 57) 58)
  have u25 := (R u58 (R u57 Z2937 57) 58)
  have u122 := (R u58 Z2965 58)
  have u62 := Z3177
  have u126 := Z3178
  have u60 := (R u62 (R u58 (R u57 Z2966 57) 58) 62)
  have u50 := (R u62 (R u58 (R u57 Z2970 57) 58) 62)
  have u42 := (R u62 (R u58 (R u57 Z2971 57) 58) 62)
  have u26 := (R u62 (R u58 (R u57 Z2972 57) 58) 62)
  have good : Claims4 f s38692 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4745 u50 50) u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z811,(R Z5596 u60 60),Z811,Z811⟩,⟨Z1830,Z6508,Z1830,Z1830⟩,⟨Z3257,(R (R Z7132 u28 28) u104 104),Z3257,Z3257⟩⟩,⟨⟨(R Z189 u76 76),(R (R Z4982 u43 43) u107 107),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1046,(R (R (R Z5794 u43 43) u60 60) u107 107),Z1046,Z1046⟩,⟨(R u71 Z2019 71),Z6755,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3545,Z7301,Z3545,Z3545⟩⟩,⟨⟨(R Z386 u104 104),(R (R (R Z5317 u26 26) u42 42) u91 91),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1224,Z5996,Z1224,Z1224⟩,⟨(R Z2452 u107 107),Z6860,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨(R (R Z3992 u76 76) u91 91),(R (R Z7559 u104 104) u116 116),(R (R Z3992 u76 76) u91 91),(R (R Z3992 u76 76) u91 91)⟩⟩,⟨⟨(R Z649 u93 93),(R (R (R (R Z5477 u43 43) u91 91) u107 107) u117 117),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R (R Z1658 u94 94) u128 128),Z6260,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2833,Z6985,Z2833,Z2833⟩,⟨(R (R Z4416 u60 60) u93 93),(R Z7745 u28 28),(R (R Z4416 u60 60) u93 93),(R (R Z4416 u60 60) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R (R (R Z4817 u43 43) u76 76) u93 93) u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z891 84),(R Z5642 u50 50),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1868 u116 116),Z6580,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z3337,(R Z7192 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z271,(R (R Z5052 u60 60) u117 117),Z271,Z271⟩,⟨Z1115,(R (R Z5815 u43 43) u107 107),Z1115,Z1115⟩,⟨(R u121 Z2115 121),Z6786,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3619,Z7414,Z3619,Z3619⟩⟩,⟨⟨(R Z461 u26 26),(R (R Z5379 u26 26) u42 42),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R (R Z1339 u94 94) u122 122),Z6056,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R u121 Z2542 121),Z6885,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨(R (R Z4088 u43 43) u107 107),Z7615,(R (R Z4088 u43 43) u107 107),(R (R Z4088 u43 43) u107 107)⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z5506 u60 60) u91 91),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1739,Z6320,Z1739,Z1739⟩,⟨(R Z2874 u117 117),(R Z7014 u116 116),(R Z2874 u117 117),(R Z2874 u117 117)⟩,⟨Z4484,Z7769,Z4484,Z4484⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4856 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z938 u20 20),Z5686,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1919,(R Z6648 u116 116),Z1919,Z1919⟩,⟨Z3385,(R Z7225 u116 116),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z318 71),(R Z5224 u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1146 7),(R Z5863 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2279,(R Z6813 u104 104),Z2279,Z2279⟩,⟨Z3754,Z7457,Z3754,Z3754⟩⟩,⟨⟨Z514,(R (R Z5419 u91 91) u93 93),Z514,Z514⟩,⟨Z1558,Z6124,Z1558,Z1558⟩,⟨Z2651,Z6910,Z2651,Z2651⟩,⟨(R Z4296 u26 26),(R Z7651 u28 28),(R Z4296 u26 26),(R Z4296 u26 26)⟩⟩,⟨⟨(R u71 Z742 71),(R Z5531 u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1761,Z6376,Z1761,Z1761⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),Z7053,(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩,⟨(R (R Z4603 u43 43) u107 107),(R Z7796 u116 116),(R (R Z4603 u43 43) u107 107),(R (R Z4603 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4896 u60 60) u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1010 84),Z5744,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R Z1974 u104 104) u110 110),Z6720,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨Z3451,Z7258,Z3451,Z3451⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z5282 u43 43) u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1196,(R u58 Z5910 58),Z1196,Z1196⟩,⟨Z2347,(R Z6844 u28 28),Z2347,Z2347⟩,⟨Z3854,Z7508,Z3854,Z3854⟩⟩,⟨⟨Z561,(R Z5438 u91 91),Z561,Z561⟩,⟨(R Z1603 u93 93),(R Z6196 u28 28),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R (R (R Z2740 u49 49) u54 54) u61 61),(R Z6954 u104 104),(R (R (R Z2740 u49 49) u54 54) u61 61),(R (R (R Z2740 u49 49) u54 54) u61 61)⟩,⟨(R (R Z4364 u60 60) u91 91),(R Z7710 u116 116),(R (R Z4364 u60 60) u91 91),(R (R Z4364 u60 60) u91 91)⟩⟩,⟨⟨Z780,(R (R Z5568 u93 93) u117 117),Z780,Z780⟩,⟨Z1814,(R Z6444 u116 116),Z1814,Z1814⟩,⟨(R (R Z3069 u91 91) u107 107),Z7084,(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩,⟨(R Z4696 u117 117),Z7827,(R Z4696 u117 117),(R Z4696 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4777 u76 76),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z840 65),(R (R (R Z5608 u42 42) u43 43) u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1834,(R (R u58 Z6525 58) u116 116),Z1834,Z1834⟩,⟨(R Z3261 u128 128),Z7146,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4993 u43 43) u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R Z5799 u43 43) u107 107),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R Z2024 u104 104),Z6760,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3550,Z7331,Z3550,Z3550⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R (R Z5331 u26 26) u43 43) u93 93) u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1228,(R Z6012 u104 104),Z1228,Z1228⟩,⟨Z2461,Z6865,Z2461,Z2461⟩,⟨(R Z4004 u76 76),Z7577,(R Z4004 u76 76),(R Z4004 u76 76)⟩⟩,⟨⟨Z653,(R Z5483 u91 91),Z653,Z653⟩,⟨(R u1 Z1672 1),(R Z6276 u104 104),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2840,Z6991,Z2840,Z2840⟩,⟨(R (R Z4436 u43 43) u107 107),(R Z7751 u28 28),(R (R Z4436 u43 43) u107 107),(R (R Z4436 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4829 u43 43) u76 76) u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z899,Z5646,Z899,Z899⟩,⟨Z1876,(R Z6596 u116 116),Z1876,Z1876⟩,⟨Z3353,(R Z7197 u104 104),Z3353,Z3353⟩⟩,⟨⟨Z294,(R (R Z5193 u26 26) u91 91),Z294,Z294⟩,⟨(R Z1124 u94 94),(R (R Z5826 u50 50) u60 60),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 Z2128 121),(R Z6791 u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3645,Z7438,Z3645,Z3645⟩⟩,⟨⟨Z476,(R (R (R Z5383 u26 26) u43 43) u107 107),Z476,Z476⟩,⟨Z1433,Z6072,Z1433,Z1433⟩,⟨Z2592,Z6892,Z2592,Z2592⟩,⟨Z4204,(R Z7624 u104 104),Z4204,Z4204⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5512 u43 43) u93 93) u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1744,(R Z6332 u104 104),Z1744,Z1744⟩,⟨Z2878,Z7021,Z2878,Z2878⟩,⟨(R Z4548 u60 60),(R Z7777 u104 104),(R Z4548 u60 60),(R Z4548 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4869 u43 43) u76 76) u107 107),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z943,(R Z5700 u60 60),Z943,Z943⟩,⟨(R Z1923 u117 117),(R Z6668 u116 116),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z3413,Z7241,Z3413,Z3413⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z5233 u60 60) u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1161 71),(R Z5868 u60 60),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2290 u76 76) u107 107),Z6818,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3763,(R Z7463 u104 104),Z3763,Z3763⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R (R (R Z5425 u50 50) u91 91) u93 93),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨Z1566,Z6140,Z1566,Z1566⟩,⟨Z2657,Z6916,Z2657,Z2657⟩,⟨(R (R Z4316 u91 91) u93 93),Z7659,(R (R Z4316 u91 91) u93 93),(R (R Z4316 u91 91) u93 93)⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5540 u60 60) u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1765,(R Z6396 u116 116),Z1765,Z1765⟩,⟨(R u121 Z2956 121),Z7062,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R (R (R Z4615 u43 43) u60 60) u107 107),(R Z7803 u104 104),(R (R (R Z4615 u43 43) u60 60) u107 107),(R (R (R Z4615 u43 43) u60 60) u107 107)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4903 u60 60) u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5752 u60 60),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u7 Z1981 7),Z6725,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3471,Z7266,Z3471,Z3471⟩⟩,⟨⟨(R u7 Z339 7),(R Z5290 u60 60),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1205 u20 20),(R (R u58 Z5934 58) u104 104),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2425,Z6848,Z2425,Z2425⟩,⟨Z3880,Z7518,Z3880,Z3880⟩⟩,⟨⟨Z606,(R (R Z5452 u60 60) u91 91),Z606,Z606⟩,⟨Z1614,Z6212,Z1614,Z1614⟩,⟨(R u126 Z2813 126),Z6964,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨(R Z4372 u93 93),(R (R Z7725 u104 104) u116 116),(R Z4372 u93 93),(R Z4372 u93 93)⟩⟩,⟨⟨Z787,(R (R (R Z5575 u50 50) u60 60) u93 93),Z787,Z787⟩,⟨Z1818,(R u58 Z6457 58),Z1818,Z1818⟩,⟨(R (R Z3120 u122 122) u128 128),Z7096,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩,⟨Z4707,(R Z7832 u116 116),Z4707,Z4707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R (R Z4790 u26 26) u43 43) u76 76) u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z849 65),Z5627,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1838,(R Z6544 u28 28),Z1838,Z1838⟩,⟨Z3320,Z7157,Z3320,Z3320⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z5035,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1077,(R (R (R Z5804 u43 43) u50 50) u107 107),Z1077,Z1077⟩,⟨Z2041,(R Z6769 u28 28),Z2041,Z2041⟩,⟨Z3594,(R (R Z7357 u28 28) u104 104),Z3594,Z3594⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5354 u26 26) u43 43) u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1282 u91 91) u93 93),(R u58 Z6029 58),(R (R Z1282 u91 91) u93 93),(R (R Z1282 u91 91) u93 93)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6869 u104 104),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨(R Z4020 u76 76),(R Z7594 u28 28),(R Z4020 u76 76),(R Z4020 u76 76)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5498 u50 50) u91 91),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u65 Z1695 65),Z6292,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2850,(R (R Z6996 u28 28) u104 104),Z2850,Z2850⟩,⟨(R Z4456 u117 117),(R Z7756 u28 28),(R Z4456 u117 117),(R Z4456 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4840 u43 43) u76 76) u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z904 84),(R Z5650 u60 60),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1888,Z6608,Z1888,Z1888⟩,⟨Z3372,Z7203,Z3372,Z3372⟩⟩,⟨⟨Z298,(R Z5209 u91 91),Z298,Z298⟩,⟨Z1129,(R Z5832 u117 117),Z1129,Z1129⟩,⟨Z2171,Z6799,Z2171,Z2171⟩,⟨Z3663,(R Z7446 u28 28),Z3663,Z3663⟩⟩,⟨⟨Z486,(R (R (R Z5387 u26 26) u43 43) u107 107),Z486,Z486⟩,⟨Z1461,Z6092,Z1461,Z1461⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z6896 u104 104),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨(R Z4240 u117 117),(R Z7633 u28 28),(R Z4240 u117 117),(R Z4240 u117 117)⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5517 u93 93) u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1752,(R Z6344 u116 116),Z1752,Z1752⟩,⟨Z2897,Z7037,Z2897,Z2897⟩,⟨(R (R Z4584 u42 42) u60 60),Z7781,(R (R Z4584 u42 42) u60 60),(R (R Z4584 u42 42) u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4875 u43 43) u76 76) u107 107),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z997 84),Z5706,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1931,(R (R Z6684 u104 104) u116 116),Z1931,Z1931⟩,⟨Z3425,(R Z7248 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z327 71),(R Z5241 u50 50),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1169 71),(R u58 Z5874 58),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2295,Z6830,Z2295,Z2295⟩,⟨Z3800,(R Z7472 u116 116),Z3800,Z3800⟩⟩,⟨⟨Z547,(R (R (R Z5429 u60 60) u91 91) u93 93),Z547,Z547⟩,⟨Z1574,Z6160,Z1574,Z1574⟩,⟨(R Z2661 u116 116),(R Z6930 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨(R Z4328 u91 91),(R (R Z7692 u28 28) u104 104),(R Z4328 u91 91),(R Z4328 u91 91)⟩⟩,⟨⟨Z759,(R (R (R Z5551 u43 43) u93 93) u107 107),Z759,Z759⟩,⟨(R Z1789 u43 43),(R u58 (R Z6409 u28 28) 58),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u121 Z2960 121),(R Z7072 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R Z4636 u117 117),(R (R Z7810 u104 104) u116 116),(R Z4636 u117 117),(R Z4636 u117 117)⟩⟩⟩,⟨⟨⟨Z141,(R (R (R Z4943 u26 26) u43 43) u107 107),Z141,Z141⟩,⟨Z1023,(R (R (R Z5775 u42 42) u50 50) u117 117),Z1023,Z1023⟩,⟨(R u7 Z1990 7),(R Z6738 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3498,(R Z7276 u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u7 Z343 7),Z5304,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1212,Z5964,Z1212,Z1212⟩,⟨Z2435,Z6852,Z2435,Z2435⟩,⟨Z3885,(R Z7537 u116 116),Z3885,Z3885⟩⟩,⟨⟨Z620,(R Z5456 u91 91),Z620,Z620⟩,⟨Z1637,Z6232,Z1637,Z1637⟩,⟨(R Z2821 u117 117),(R Z6972 u28 28),(R Z2821 u117 117),(R Z2821 u117 117)⟩,⟨(R Z4392 u93 93),(R (R Z7736 u28 28) u104 104),(R Z4392 u93 93),(R Z4392 u93 93)⟩⟩,⟨⟨Z799,(R (R Z5579 u60 60) u93 93),Z799,Z799⟩,⟨Z1822,Z6472,Z1822,Z1822⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7107,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,⟨(R Z4720 u117 117),(R (R Z7844 u104 104) u116 116),(R Z4720 u117 117),(R Z4720 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R (R Z4804 u43 43) u76 76) u91 91) u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z856 65),Z5631,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1859,(R (R Z6564 u28 28) u116 116),Z1859,Z1859⟩,⟨Z3325,(R Z7170 u116 116),Z3325,Z3325⟩⟩,⟨⟨Z267,(R Z5047 u117 117),Z267,Z267⟩,⟨Z1103,(R (R (R Z5809 u43 43) u60 60) u107 107),Z1103,Z1103⟩,⟨Z2052,(R Z6774 u104 104),Z2052,Z2052⟩,⟨Z3614,(R Z7372 u104 104),Z3614,Z3614⟩⟩,⟨⟨(R u65 Z430 65),(R Z5370 u26 26),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1328,(R u58 Z6041 58),Z1328,Z1328⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R Z6876 u104 104) u116 116),(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩,⟨(R Z4038 u76 76),(R Z7603 u116 116),(R Z4038 u76 76),(R Z4038 u76 76)⟩⟩,⟨⟨Z689,(R Z5502 u91 91),Z689,Z689⟩,⟨(R u65 Z1703 65),Z6308,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2860,Z7006,Z2860,Z2860⟩,⟨Z4468,(R (R Z7762 u28 28) u104 104),Z4468,Z4468⟩⟩⟩,⟨⟨⟨Z35,(R Z4846 u76 76),Z35,Z35⟩,⟨Z908,(R (R Z5666 u42 42) u50 50),Z908,Z908⟩,⟨Z1897,Z6628,Z1897,Z1897⟩,⟨Z3378,Z7214,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z5220 u60 60) u91 91),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1139 7),(R Z5854 u50 50),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z6808 u28 28),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3690,(R (R Z7451 u28 28) u116 116),Z3690,Z3690⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z5405 u26 26) u50 50),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1553,Z6108,Z1553,Z1553⟩,⟨Z2619,Z6905,Z2619,Z2619⟩,⟨(R (R Z4276 u26 26) u42 42),(R Z7641 u116 116),(R (R Z4276 u26 26) u42 42),(R (R Z4276 u26 26) u42 42)⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5523 u43 43) u93 93) u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1756,Z6360,Z1756,Z1756⟩,⟨Z2908,(R Z7048 u104 104),Z2908,Z2908⟩,⟨(R (R Z4596 u43 43) u107 107),(R (R Z7789 u104 104) u116 116),(R (R Z4596 u43 43) u107 107),(R (R Z4596 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4887 u60 60) u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1002 84),(R (R (R Z5723 u43 43) u60 60) u107 107),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1960,(R Z6712 u116 116),Z1960,Z1960⟩,⟨Z3443,(R Z7253 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z5271 u42 42) u50 50),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1175 71),(R u58 Z5894 58),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2342 u110 110),(R Z6840 u28 28),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3823,(R Z7496 u104 104),Z3823,Z3823⟩⟩,⟨⟨Z553,(R (R (R Z5434 u43 43) u91 91) u107 107),Z553,Z553⟩,⟨Z1589,Z6180,Z1589,Z1589⟩,⟨Z2665,Z6939,Z2665,Z2665⟩,⟨(R Z4342 u91 91),Z7698,(R Z4342 u91 91),(R Z4342 u91 91)⟩⟩,⟨⟨Z774,(R Z5561 u93 93),Z774,Z774⟩,⟨Z1794,Z6424,Z1794,Z1794⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z7077 u104 104),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,⟨Z4648,Z7822,Z4648,Z4648⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4964 u60 60) u91 91),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1032,(R (R Z5788 u42 42) u60 60),Z1032,Z1032⟩,⟨(R u7 Z1996 7),(R Z6746 u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3505,(R Z7290 u116 116),Z3505,Z3505⟩⟩,⟨⟨(R u71 Z363 71),(R Z5309 u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1219 84),Z5980,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2448 u107 107),Z6856,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3947,(R Z7547 u104 104),Z3947,Z3947⟩⟩,⟨⟨Z629,(R Z5463 u91 91),Z629,Z629⟩,⟨(R (R Z1654 u94 94) u128 128),(R u58 Z6245 58),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2828,Z6978,Z2828,Z2828⟩,⟨(R (R Z4406 u93 93) u117 117),(R Z7740 u28 28),(R (R Z4406 u93 93) u117 117),(R (R Z4406 u93 93) u117 117)⟩⟩,⟨⟨(R Z806 u76 76),(R (R Z5583 u93 93) u117 117),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1826,(R Z6488 u116 116),Z1826,Z1826⟩,⟨Z3231,Z7127,Z3231,Z3231⟩,(R Z4734 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4749 u60 60) u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z814 1),Z5597,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1831,Z6512,Z1831,Z1831⟩,⟨(R Z3258 u128 128),(R Z7134 u28 28),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z194,Z4983,Z194,Z194⟩,⟨Z1047,(R (R Z5795 u43 43) u107 107),Z1047,Z1047⟩,⟨(R u71 Z2021 71),Z6757,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3546,Z7323,Z3546,Z3546⟩⟩,⟨⟨Z387,(R (R (R (R Z5318 u26 26) u43 43) u91 91) u107 107),Z387,Z387⟩,⟨(R u84 Z1225 84),Z6000,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z2453 u107 107),(R Z6861 u116 116),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨(R (R Z3996 u76 76) u93 93),(R Z7564 u116 116),(R (R Z3996 u76 76) u93 93),(R (R Z3996 u76 76) u93 93)⟩⟩,⟨⟨(R Z650 u93 93),(R (R (R Z5480 u43 43) u91 91) u107 107),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1659,Z6264,Z1659,Z1659⟩,⟨Z2836,(R Z6987 u104 104),Z2836,Z2836⟩,⟨(R Z4420 u93 93),(R (R Z7746 u28 28) u116 116),(R Z4420 u93 93),(R Z4420 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R (R Z4822 u76 76) u93 93) u117 117),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z892 84),(R Z5643 u117 117),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z6584 u104 104),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨Z3341,Z7193,Z3341,Z3341⟩⟩,⟨⟨Z272,(R Z5053 u117 117),Z272,Z272⟩,⟨Z1118,(R Z5819 u117 117),Z1118,Z1118⟩,⟨(R u121 Z2117 121),(R Z6788 u104 104),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3620,Z7420,Z3620,Z3620⟩⟩,⟨⟨(R Z462 u42 42),(R (R (R Z5380 u26 26) u42 42) u60 60),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R (R Z1340 u94 94) u122 122),Z6060,(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨(R u121 Z2547 121),Z6886,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨(R Z4116 u60 60),(R Z7616 u116 116),(R Z4116 u60 60),(R Z4116 u60 60)⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5507 u91 91),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1740,Z6324,Z1740,Z1740⟩,⟨(R Z2875 u117 117),(R Z7017 u104 104),(R Z2875 u117 117),(R Z2875 u117 117)⟩,⟨Z4486,(R Z7771 u104 104),Z4486,Z4486⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4857 u60 60) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z940 u20 20),(R (R Z5696 u50 50) u60 60),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1920 u117 117),Z6652,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z3386,Z7226,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z319 71),(R Z5227 u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1148 7),(R (R Z5864 u60 60) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2280,Z6815,Z2280,Z2280⟩,⟨Z3756,Z7458,Z3756,Z3756⟩⟩,⟨⟨(R Z515 u43 43),(R (R Z5420 u91 91) u93 93),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1560,Z6128,Z1560,Z1560⟩,⟨Z2652,Z6911,Z2652,Z2652⟩,⟨(R (R Z4300 u26 26) u117 117),Z7653,(R (R Z4300 u26 26) u117 117),(R (R Z4300 u26 26) u117 117)⟩⟩,⟨⟨(R u71 Z745 71),(R Z5534 u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1762,Z6380,Z1762,Z1762⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),Z7056,(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩,⟨(R (R Z4604 u43 43) u107 107),(R Z7798 u104 104),(R (R Z4604 u43 43) u107 107),(R (R Z4604 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4898 u76 76) u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1013 84),Z5746,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z1975 u110 110),Z6722,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3452,Z7261,Z3452,Z3452⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z5283 u43 43) u60 60) u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1197,(R u58 Z5918 58),Z1197,Z1197⟩,⟨Z2401,(R Z6845 u28 28),Z2401,Z2401⟩,⟨Z3866,(R Z7510 u116 116),Z3866,Z3866⟩⟩,⟨⟨Z564,(R (R Z5439 u91 91) u117 117),Z564,Z564⟩,⟨(R Z1604 u91 91),Z6200,(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R (R (R Z2741 u49 49) u54 54) u61 61),Z6955,(R (R (R Z2741 u49 49) u54 54) u61 61),(R (R (R Z2741 u49 49) u54 54) u61 61)⟩,⟨(R Z4367 u91 91),(R Z7713 u104 104),(R Z4367 u91 91),(R Z4367 u91 91)⟩⟩,⟨⟨Z782,(R (R Z5570 u60 60) u93 93),Z782,Z782⟩,⟨(R Z1815 u107 107),Z6448,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z3107,Z7088,Z3107,Z3107⟩,⟨Z4699,(R Z7828 u116 116),Z4699,Z4699⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4778 u50 50) u76 76),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z843 65),(R (R (R Z5623 u43 43) u60 60) u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1835,(R Z6528 u116 116),Z1835,Z1835⟩,⟨Z3317,(R Z7147 u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5000 u60 60),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R (R Z5800 u43 43) u60 60) u107 107),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2031,Z6761,Z2031,Z2031⟩,⟨Z3551,(R Z7333 u28 28),Z3551,Z3551⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5343 u26 26) u43 43) u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1232,Z6020,Z1232,Z1232⟩,⟨Z2463,Z6866,Z2463,Z2463⟩,⟨(R Z4006 u76 76),(R Z7588 u28 28),(R Z4006 u76 76),(R Z4006 u76 76)⟩⟩,⟨⟨Z654,(R Z5487 u91 91),Z654,Z654⟩,⟨(R u65 Z1689 65),Z6280,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2842,(R Z6993 u28 28),Z2842,Z2842⟩,⟨Z4437,(R (R Z7752 u28 28) u116 116),Z4437,Z4437⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4832 u50 50) u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z901 84),(R Z5647 u117 117),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1879,(R u58 Z6597 58),Z1879,Z1879⟩,⟨Z3355,Z7198,Z3355,Z3355⟩⟩,⟨⟨Z295,(R (R Z5198 u26 26) u42 42),Z295,Z295⟩,⟨(R Z1126 u94 94),(R Z5828 u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2131 u107 107),Z6793,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3647,Z7443,Z3647,Z3647⟩⟩,⟨⟨Z483,(R (R (R (R Z5384 u26 26) u43 43) u50 50) u107 107),Z483,Z483⟩,⟨(R u84 Z1435 84),Z6076,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2605,Z6893,Z2605,Z2605⟩,⟨(R (R Z4220 u43 43) u107 107),Z7627,(R (R Z4220 u43 43) u107 107),(R (R Z4220 u43 43) u107 107)⟩⟩,⟨⟨(R u7 Z713 7),(R Z5513 u93 93),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1746,(R u58 Z6333 58),Z1746,Z1746⟩,⟨Z2884,(R (R Z7029 u104 104) u116 116),Z2884,Z2884⟩,⟨Z4552,Z7778,Z4552,Z4552⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R (R Z4870 u43 43) u50 50) u76 76) u107 107),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z947 84),Z5701,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1924,Z6672,Z1924,Z1924⟩,⟨Z3415,(R Z7243 u104 104),Z3415,Z3415⟩⟩,⟨⟨(R u71 Z324 71),(R Z5234 u93 93),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1163 71),(R (R Z5869 u60 60) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2291 u76 76) u107 107),Z6820,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3764,(R Z7466 u116 116),Z3764,Z3764⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z5426 u91 91) u93 93),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1568,Z6144,Z1568,Z1568⟩,⟨Z2658,Z6920,Z2658,Z2658⟩,⟨(R Z4318 u91 91),(R Z7671 u116 116),(R Z4318 u91 91),(R Z4318 u91 91)⟩⟩,⟨⟨(R u71 Z751 71),(R Z5541 u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1771,Z6400,Z1771,Z1771⟩,⟨(R u121 Z2957 121),(R Z7063 u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R (R (R Z4616 u43 43) u60 60) u107 107),(R Z7806 u116 116),(R (R (R Z4616 u43 43) u60 60) u107 107),(R (R (R Z4616 u43 43) u60 60) u107 107)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4924,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R (R (R Z5755 u42 42) u43 43) u50 50) u107 107),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u7 Z1984 7),(R Z6726 u104 104),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3472,(R Z7267 u104 104),Z3472,Z3472⟩⟩,⟨⟨(R u7 Z340 7),(R Z5292 u50 50),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1206,(R u58 Z5942 58),Z1206,Z1206⟩,⟨(R Z2427 u43 43),Z6849,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3881,Z7519,Z3881,Z3881⟩⟩,⟨⟨Z609,(R Z5453 u91 91),Z609,Z609⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6216 u104 104),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2815 126),(R Z6966 u104 104),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨(R Z4380 u93 93),(R Z7730 u116 116),(R Z4380 u93 93),(R Z4380 u93 93)⟩⟩,⟨⟨Z788,(R (R Z5576 u50 50) u93 93),Z788,Z788⟩,⟨Z1819,Z6460,Z1819,Z1819⟩,⟨(R (R Z3121 u116 116) u122 122),Z7100,(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩,⟨Z4708,(R (R Z7835 u104 104) u116 116),Z4708,Z4708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4799 u76 76) u91 91) u93 93),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z851 65),(R Z5628 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1846,(R Z6548 u28 28),Z1846,Z1846⟩,⟨Z3321,(R Z7158 u104 104),Z3321,Z3321⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5036 u50 50),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1079,(R (R (R (R Z5805 u43 43) u50 50) u60 60) u107 107),Z1079,Z1079⟩,⟨Z2042,Z6770,Z2042,Z2042⟩,⟨Z3609,(R Z7359 u28 28),Z3609,Z3609⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z5357 u26 26) u50 50),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1316,Z6032,Z1316,Z1316⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6872 u116 116),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨(R Z4022 u76 76),(R Z7596 u28 28),(R Z4022 u76 76),(R Z4022 u76 76)⟩⟩,⟨⟨Z679,(R (R Z5499 u91 91) u117 117),Z679,Z679⟩,⟨(R u65 Z1698 65),Z6296,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2856,(R Z6997 u28 28),Z2856,Z2856⟩,⟨Z4457,(R (R Z7759 u28 28) u104 104),Z4457,Z4457⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4843 u50 50) u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z905 84),Z5651,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1893,(R Z6612 u104 104),Z1893,Z1893⟩,⟨Z3373,Z7204,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z306 7),(R Z5214 u91 91),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1132 7),(R Z5834 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2177,Z6803,Z2177,Z2177⟩,⟨Z3666,(R (R Z7448 u28 28) u104 104),Z3666,Z3666⟩⟩,⟨⟨(R Z487 u76 76),(R (R (R (R Z5388 u26 26) u43 43) u60 60) u107 107),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R (R (R Z1469 u25 25) u30 30) u61 61),(R Z6096 u116 116),(R (R (R Z1469 u25 25) u30 30) u61 61),(R (R (R Z1469 u25 25) u30 30) u61 61)⟩,⟨(R Z2611 u122 122),(R Z6899 u116 116),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨(R Z4248 u60 60),Z7634,(R Z4248 u60 60),(R Z4248 u60 60)⟩⟩,⟨⟨(R u7 Z722 7),(R Z5518 u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1753,Z6348,Z1753,Z1753⟩,⟨(R (R Z2899 u54 54) u64 64),Z7041,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,⟨(R (R Z4592 u43 43) u107 107),(R Z7785 u116 116),(R (R Z4592 u43 43) u107 107),(R (R Z4592 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4882 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z998 84),(R Z5707 u60 60),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1937,(R Z6688 u104 104),Z1937,Z1937⟩,⟨Z3427,(R Z7249 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z328 71),(R Z5245 u60 60),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1171 71),(R u58 Z5878 58),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2310,Z6832,Z2310,Z2310⟩,⟨Z3806,(R (R Z7481 u104 104) u116 116),Z3806,Z3806⟩⟩,⟨⟨Z548,(R (R Z5430 u91 91) u93 93),Z548,Z548⟩,⟨Z1577,Z6168,Z1577,Z1577⟩,⟨(R Z2662 u116 116),Z6934,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨(R (R (R Z4334 u43 43) u91 91) u107 107),(R Z7693 u28 28),(R (R (R Z4334 u43 43) u91 91) u107 107),(R (R (R Z4334 u43 43) u91 91) u107 107)⟩⟩,⟨⟨Z765,(R (R (R Z5552 u43 43) u93 93) u107 107),Z765,Z765⟩,⟨(R Z1790 u43 43),(R Z6412 u28 28),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u121 Z2961 121),Z7073,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨Z4640,(R Z7813 u116 116),Z4640,Z4640⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4953 u91 91),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1025,(R (R (R Z5777 u42 42) u50 50) u60 60),Z1025,Z1025⟩,⟨(R u7 Z1992 7),Z6741,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3500,Z7277,Z3500,Z3500⟩⟩,⟨⟨(R u7 Z344 7),(R Z5305 u60 60),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u84 Z1213 84),Z5968,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2437,Z6853,Z2437,Z2437⟩,⟨Z3886,Z7539,Z3886,Z3886⟩⟩,⟨⟨Z621,(R Z5459 u91 91),Z621,Z621⟩,⟨Z1638,Z6236,Z1638,Z1638⟩,⟨Z2825,Z6973,Z2825,Z2825⟩,⟨(R Z4396 u93 93),(R Z7737 u28 28),(R Z4396 u93 93),(R Z4396 u93 93)⟩⟩,⟨⟨Z800,(R Z5580 u93 93),Z800,Z800⟩,⟨Z1823,(R Z6476 u104 104),Z1823,Z1823⟩,⟨(R u126 Z3197 126),Z7121,(R u126 Z3197 126),(R u126 Z3197 126)⟩,⟨(R Z4724 u60 60),(R (R Z7846 u104 104) u116 116),(R Z4724 u60 60),(R Z4724 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4811 u60 60) u76 76) u91 91),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z859,(R Z5632 u50 50),Z859,Z859⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z6568 u28 28),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨Z3326,Z7173,Z3326,Z3326⟩⟩,⟨⟨Z268,Z5048,Z268,Z268⟩,⟨Z1105,(R (R Z5810 u43 43) u107 107),Z1105,Z1105⟩,⟨Z2053,(R Z6777 u116 116),Z2053,Z2053⟩,⟨Z3615,(R Z7375 u116 116),Z3615,Z3615⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R (R Z5373 u26 26) u42 42) u43 43) u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1336 u94 94) u122 122),Z6044,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨(R (R (R Z2506 u104 104) u110 110) u128 128),Z6878,(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128)⟩,⟨(R (R Z4044 u60 60) u76 76),Z7604,(R (R Z4044 u60 60) u76 76),(R (R Z4044 u60 60) u76 76)⟩⟩,⟨⟨(R Z700 u110 110),(R (R Z5503 u91 91) u117 117),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u65 Z1704 65),(R Z6312 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2868,(R Z7007 u116 116),Z2868,Z2868⟩,⟨Z4472,(R (R Z7766 u28 28) u116 116),Z4472,Z4472⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4847 u60 60) u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z909,(R (R (R Z5674 u43 43) u50 50) u107 107),Z909,Z909⟩,⟨Z1898,Z6632,Z1898,Z1898⟩,⟨Z3380,Z7216,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z315 7),(R Z5221 u91 91),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1141 7),(R (R Z5855 u50 50) u60 60),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2188 u110 110) u122 122),Z6809,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3691,(R Z7452 u28 28),Z3691,Z3691⟩⟩,⟨⟨(R Z492 u76 76),(R (R (R Z5406 u26 26) u50 50) u60 60),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1554,Z6112,Z1554,Z1554⟩,⟨Z2620,Z6906,Z2620,Z2620⟩,⟨(R (R (R Z4278 u26 26) u43 43) u107 107),(R Z7643 u28 28),(R (R (R Z4278 u26 26) u43 43) u107 107),(R (R (R Z4278 u26 26) u43 43) u107 107)⟩⟩,⟨⟨(R u71 Z736 71),(R Z5524 u93 93),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1758,(R Z6364 u28 28),Z1758,Z1758⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),Z7050,(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩,⟨(R (R (R Z4598 u43 43) u50 50) u107 107),Z7791,(R (R (R Z4598 u43 43) u50 50) u107 107),(R (R (R Z4598 u43 43) u50 50) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4890 u50 50) u76 76) u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1004 84),(R Z5730 u60 60),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1969,Z6717,Z1969,Z1969⟩,⟨Z3445,(R Z7254 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z5275 u42 42) u60 60),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1177,(R u58 Z5898 58),Z1177,Z1177⟩,⟨(R Z2344 u110 110),(R Z6841 u28 28),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3824,(R Z7502 u28 28),Z3824,Z3824⟩⟩,⟨⟨Z555,(R Z5435 u91 91),Z555,Z555⟩,⟨(R (R Z1600 u91 91) u93 93),Z6184,(R (R Z1600 u91 91) u93 93),(R (R Z1600 u91 91) u93 93)⟩,⟨Z2672,Z6940,Z2672,Z2672⟩,⟨(R Z4352 u91 91),Z7699,(R Z4352 u91 91),(R Z4352 u91 91)⟩⟩,⟨⟨Z775,(R (R Z5562 u93 93) u117 117),Z775,Z775⟩,⟨Z1797,Z6428,Z1797,Z1797⟩,⟨(R u121 Z3045 121),Z7079,(R u121 Z3045 121),(R u121 Z3045 121)⟩,⟨Z4662,(R Z7823 u104 104),Z4662,Z4662⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4968 u93 93),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1038,(R (R (R Z5790 u43 43) u50 50) u107 107),Z1038,Z1038⟩,⟨(R u7 Z1997 7),Z6748,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3517,Z7295,Z3517,Z3517⟩⟩,⟨⟨(R u71 Z365 71),Z5311,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u84 Z1220 84),Z5984,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2449 u107 107),Z6857,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨(R Z3966 u60 60),Z7549,(R Z3966 u60 60),(R Z3966 u60 60)⟩⟩,⟨⟨Z632,(R (R (R Z5473 u43 43) u91 91) u107 107),Z632,Z632⟩,⟨(R (R Z1655 u94 94) u128 128),Z6248,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2829,(R Z6980 u116 116),Z2829,Z2829⟩,⟨(R (R Z4407 u93 93) u117 117),(R Z7741 u28 28),(R (R Z4407 u93 93) u117 117),(R (R Z4407 u93 93) u117 117)⟩⟩,⟨⟨(R Z807 u76 76),(R (R Z5584 u60 60) u93 93),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1827,Z6492,Z1827,Z1827⟩,⟨(R (R (R Z3233 u59 59) u61 61) u64 64),(R Z7128 u28 28),(R (R (R Z3233 u59 59) u61 61) u64 64),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,(R (R Z4736 u76 76) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4769 u76 76) u91 91),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z817 1),Z5601,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1832,(R Z6516 u104 104),Z1832,Z1832⟩,⟨(R Z3259 u128 128),(R (R Z7135 u28 28) u116 116),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4985 u50 50),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1049,(R (R (R Z5796 u43 43) u50 50) u107 107),Z1049,Z1049⟩,⟨(R u71 Z2022 71),Z6758,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3547,Z7325,Z3547,Z3547⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5321 u26 26) u50 50) u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1226 84),Z6004,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2454,Z6863,Z2454,Z2454⟩,⟨(R Z4000 u76 76),Z7571,(R Z4000 u76 76),(R Z4000 u76 76)⟩⟩,⟨⟨(R Z651 u93 93),(R Z5481 u91 91),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u1 Z1663 1),Z6268,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2837,Z6988,Z2837,Z2837⟩,⟨Z4422,(R Z7747 u28 28),Z4422,Z4422⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z4824 u60 60) u76 76) u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z894 84),Z5644,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R Z1870 u104 104) u116 116),Z6592,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨Z3351,Z7195,Z3351,Z3351⟩⟩,⟨⟨Z288,Z5055,Z288,Z288⟩,⟨Z1121,(R Z5821 u60 60),Z1121,Z1121⟩,⟨(R u121 Z2119 121),Z6789,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3642,Z7423,Z3642,Z3642⟩⟩,⟨⟨Z472,(R (R Z5381 u26 26) u42 42),Z472,Z472⟩,⟨Z1358,(R Z6064 u28 28),Z1358,Z1358⟩,⟨(R u121 Z2548 121),Z6888,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨(R Z4196 u91 91),(R Z7621 u116 116),(R Z4196 u91 91),(R Z4196 u91 91)⟩⟩,⟨⟨Z705,(R (R Z5508 u60 60) u91 91),Z705,Z705⟩,⟨Z1741,Z6328,Z1741,Z1741⟩,⟨Z2876,Z7019,Z2876,Z2876⟩,⟨(R (R Z4518 u43 43) u107 107),Z7773,(R (R Z4518 u43 43) u107 107),(R (R Z4518 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4866 u42 42) u60 60) u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z941 u20 20),(R Z5698 u117 117),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1921 u117 117),(R Z6656 u104 104),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z3388,Z7227,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z5229 u50 50) u93 93),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1149 7),(R Z5866 u60 60),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2282,(R Z6816 u116 116),Z2282,Z2282⟩,⟨Z3761,(R Z7459 u116 116),Z3761,Z3761⟩⟩,⟨⟨(R Z518 u43 43),(R (R (R (R Z5422 u43 43) u91 91) u93 93) u107 107),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1564,(R Z6132 u28 28),Z1564,Z1564⟩,⟨Z2655,(R Z6912 u104 104),Z2655,Z2655⟩,⟨(R (R Z4308 u26 26) u60 60),Z7654,(R (R Z4308 u26 26) u60 60),(R (R Z4308 u26 26) u60 60)⟩⟩,⟨⟨(R u71 Z746 71),(R Z5537 u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1763,(R Z6384 u104 104),Z1763,Z1763⟩,⟨(R u121 Z2954 121),Z7059,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R (R (R Z4608 u43 43) u107 107) u117 117),Z7799,(R (R (R Z4608 u43 43) u107 107) u117 117),(R (R (R Z4608 u43 43) u107 107) u117 117)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4899 u60 60) u76 76) u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1017 84),(R (R Z5748 u60 60) u117 117),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R Z1976 u104 104) u110 110),Z6723,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨Z3469,Z7262,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z5284 u43 43) u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1198,(R u58 Z5926 58),Z1198,Z1198⟩,⟨Z2404,(R (R Z6846 u28 28) u116 116),Z2404,Z2404⟩,⟨Z3868,(R Z7512 u28 28),Z3868,Z3868⟩⟩,⟨⟨Z599,(R (R Z5441 u60 60) u91 91),Z599,Z599⟩,⟨(R (R Z1605 u91 91) u93 93),Z6204,(R (R Z1605 u91 91) u93 93),(R (R Z1605 u91 91) u93 93)⟩,⟨(R u126 Z2809 126),(R Z6957 u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨(R Z4368 u91 91),Z7715,(R Z4368 u91 91),(R Z4368 u91 91)⟩⟩,⟨⟨Z783,(R Z5571 u93 93),Z783,Z783⟩,⟨(R Z1816 u107 107),Z6452,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),(R Z7090 u104 104),(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩,⟨Z4700,(R Z7830 u116 116),Z4700,Z4700⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4782 u60 60) u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z845 65),(R (R Z5624 u43 43) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1836,Z6532,Z1836,Z1836⟩,⟨Z3318,(R Z7153 u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5010 u60 60),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5801 u43 43) u107 107),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2035,(R Z6762 u116 116),Z2035,Z2035⟩,⟨Z3589,Z7344,Z3589,Z3589⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z5350 u26 26) u60 60),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1270 121),(R Z6024 u116 116),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2472,(R Z6867 u116 116),Z2472,Z2472⟩,⟨(R (R (R Z4014 u43 43) u76 76) u107 107),(R Z7590 u28 28),(R (R (R Z4014 u43 43) u76 76) u107 107),(R (R (R Z4014 u43 43) u76 76) u107 107)⟩⟩,⟨⟨Z657,(R (R Z5492 u60 60) u91 91),Z657,Z657⟩,⟨(R u65 Z1692 65),Z6284,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2848,(R Z6994 u28 28),Z2848,Z2848⟩,⟨Z4452,(R Z7753 u28 28),Z4452,Z4452⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4836 u60 60) u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z902 84),(R (R Z5648 u60 60) u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1883,Z6600,Z1883,Z1883⟩,⟨Z3357,Z7199,Z3357,Z3357⟩⟩,⟨⟨Z296,(R (R (R Z5199 u26 26) u43 43) u107 107),Z296,Z296⟩,⟨(R Z1127 u94 94),Z5829,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2164,Z6794,Z2164,Z2164⟩,⟨Z3649,(R Z7444 u28 28),Z3649,Z3649⟩⟩,⟨⟨Z484,(R (R (R Z5385 u26 26) u43 43) u107 107),Z484,Z484⟩,⟨(R u84 Z1438 84),Z6080,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R Z2607 u116 116) u122 122),Z6894,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z4224,Z7629,Z4224,Z4224⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5515 u50 50) u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1749,Z6340,Z1749,Z1749⟩,⟨Z2885,(R Z7030 u104 104),Z2885,Z2885⟩,⟨(R (R (R Z4554 u42 42) u43 43) u107 107),Z7779,(R (R (R Z4554 u42 42) u43 43) u107 107),(R (R (R Z4554 u42 42) u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R (R Z4872 u43 43) u76 76) u107 107) u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z950 84),(R (R Z5703 u60 60) u117 117),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1925,(R Z6676 u104 104),Z1925,Z1925⟩,⟨Z3417,(R Z7246 u116 116),Z3417,Z3417⟩⟩,⟨⟨(R u71 Z325 71),Z5239,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1165 71),(R (R Z5871 u60 60) u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2292 u76 76) u107 107),Z6822,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3793,(R Z7469 u104 104),Z3793,Z3793⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z5427 u91 91) u93 93) u117 117),(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨Z1569,Z6148,Z1569,Z1569⟩,⟨Z2659,Z6923,Z2659,Z2659⟩,⟨(R Z4319 u91 91),Z7672,(R Z4319 u91 91),(R Z4319 u91 91)⟩⟩,⟨⟨Z754,(R (R (R Z5545 u42 42) u50 50) u93 93),Z754,Z754⟩,⟨(R Z1787 u43 43),Z6404,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u121 Z2958 121),Z7069,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R (R Z4620 u43 43) u107 107),(R Z7808 u104 104),(R (R Z4620 u43 43) u107 107),(R (R Z4620 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4930,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R (R (R Z5759 u42 42) u43 43) u60 60) u107 107),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u7 Z1986 7),(R Z6729 u116 116),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3488,(R Z7273 u104 104),Z3488,Z3488⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z5301 u50 50) u60 60),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1207 u20 20),Z5956,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2430,Z6850,Z2430,Z2430⟩,⟨Z3882,(R Z7520 u116 116),Z3882,Z3882⟩⟩,⟨⟨Z615,(R (R Z5454 u42 42) u91 91),Z615,Z615⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6224,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2816 126),(R Z6969 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R (R (R Z4388 u43 43) u93 93) u107 107),(R Z7733 u28 28),(R (R (R Z4388 u43 43) u93 93) u107 107),(R (R (R Z4388 u43 43) u93 93) u107 107)⟩⟩,⟨⟨Z794,(R (R Z5577 u93 93) u117 117),Z794,Z794⟩,⟨Z1820,Z6464,Z1820,Z1820⟩,⟨(R (R (R Z3123 u116 116) u122 122) u128 128),Z7104,(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z3123 u116 116) u122 122) u128 128)⟩,⟨(R (R Z4716 u60 60) u117 117),(R Z7842 u116 116),(R (R Z4716 u60 60) u117 117),(R (R Z4716 u60 60) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4800 u76 76) u91 91),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z853 65),Z5629,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1848,(R (R Z6552 u28 28) u104 104),Z1848,Z1848⟩,⟨Z3322,(R (R Z7165 u104 104) u116 116),Z3322,Z3322⟩⟩,⟨⟨Z247,(R Z5040 u60 60),Z247,Z247⟩,⟨Z1082,(R (R (R Z5806 u43 43) u50 50) u107 107),Z1082,Z1082⟩,⟨Z2044,Z6771,Z2044,Z2044⟩,⟨Z3610,Z7363,Z3610,Z3610⟩⟩,⟨⟨(R u65 Z427 65),(R Z5360 u26 26),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1317,Z6036,Z1317,Z1317⟩,⟨Z2487,(R Z6874 u104 104),Z2487,Z2487⟩,⟨(R Z4024 u76 76),Z7598,(R Z4024 u76 76),(R Z4024 u76 76)⟩⟩,⟨⟨Z680,(R Z5500 u91 91),Z680,Z680⟩,⟨(R u65 Z1700 65),Z6300,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2858,(R Z6998 u28 28),Z2858,Z2858⟩,⟨(R Z4464 u60 60),(R (R Z7760 u28 28) u104 104),(R Z4464 u60 60),(R Z4464 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4844 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z906 84),(R Z5652 u60 60),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1894,Z6616,Z1894,Z1894⟩,⟨Z3375,Z7208,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z5216 u50 50) u91 91),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1135 7),Z5836,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z6804 u116 116),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3670,(R Z7449 u28 28),Z3670,Z3670⟩⟩,⟨⟨(R Z488 u76 76),(R (R (R Z5389 u26 26) u43 43) u107 107),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R (R Z1470 u25 25) u30 30) u61 61),Z6100,(R (R (R Z1470 u25 25) u30 30) u61 61),(R (R (R Z1470 u25 25) u30 30) u61 61)⟩,⟨(R (R Z2612 u116 116) u122 122),Z6903,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,⟨Z4252,Z7636,Z4252,Z4252⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5519 u60 60) u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1754,Z6352,Z1754,Z1754⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z7043 u28 28),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,⟨(R (R Z4594 u43 43) u107 107),(R Z7787 u104 104),(R (R Z4594 u43 43) u107 107),(R (R Z4594 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4883 u50 50) u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z999 84),(R Z5716 u42 42),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1956,(R Z6704 u116 116),Z1956,Z1956⟩,⟨Z3428,(R Z7250 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u71 Z329 71),Z5246,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1172 71),(R u58 Z5886 58),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2332,(R Z6837 u116 116),Z2332,Z2332⟩,⟨Z3809,Z7483,Z3809,Z3809⟩⟩,⟨⟨Z550,(R Z5431 u91 91),Z550,Z550⟩,⟨Z1578,Z6172,Z1578,Z1578⟩,⟨(R Z2663 u116 116),(R Z6936 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨(R (R (R Z4336 u43 43) u91 91) u107 107),(R Z7694 u28 28),(R (R (R Z4336 u43 43) u91 91) u107 107),(R (R (R Z4336 u43 43) u91 91) u107 107)⟩⟩,⟨⟨Z770,(R (R (R Z5558 u43 43) u93 93) u107 107),Z770,Z770⟩,⟨(R Z1791 u43 43),Z6416,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u121 Z2962 121),Z7075,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R Z4644 u60 60),(R Z7815 u116 116),(R Z4644 u60 60),(R Z4644 u60 60)⟩⟩⟩,⟨⟨⟨Z163,(R Z4955 u91 91),Z163,Z163⟩,⟨Z1027,(R (R (R Z5784 u42 42) u60 60) u117 117),Z1027,Z1027⟩,⟨(R u7 Z1993 7),(R Z6743 u104 104),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3501,(R Z7278 u104 104),Z3501,Z3501⟩⟩,⟨⟨(R u71 Z361 71),Z5306,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1215 84),Z5972,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2441,(R Z6854 u116 116),Z2441,Z2441⟩,⟨(R Z3895 u76 76),(R Z7541 u104 104),(R Z3895 u76 76),(R Z3895 u76 76)⟩⟩,⟨⟨Z623,(R (R Z5460 u91 91) u117 117),Z623,Z623⟩,⟨Z1640,Z6240,Z1640,Z1640⟩,⟨Z2826,Z6975,Z2826,Z2826⟩,⟨(R Z4404 u93 93),(R Z7738 u28 28),(R Z4404 u93 93),(R Z4404 u93 93)⟩⟩,⟨⟨Z804,(R (R Z5581 u93 93) u117 117),Z804,Z804⟩,⟨Z1824,Z6480,Z1824,Z1824⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u110 110) u122 122) 126) u128 128),(R Z7123 u104 104),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u122 122) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u122 122) 126) u128 128)⟩,⟨Z4725,(R Z7852 u116 116),Z4725,Z4725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4812 u76 76) u91 91),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z885 u20 20) u26 26),(R Z5636 u60 60),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨(R Z1866 u104 104),Z6572,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z3328,Z7179,Z3328,Z3328⟩⟩,⟨⟨Z269,(R Z5049 u60 60),Z269,Z269⟩,⟨Z1108,(R (R (R (R Z5812 u43 43) u60 60) u107 107) u117 117),Z1108,Z1108⟩,⟨Z2054,(R Z6783 u28 28),Z2054,Z2054⟩,⟨Z3617,(R Z7378 u104 104),Z3617,Z3617⟩⟩,⟨⟨Z436,(R (R (R Z5376 u26 26) u42 42) u50 50),Z436,Z436⟩,⟨(R (R Z1337 u94 94) u122 122),Z6048,(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨(R u121 Z2535 121),(R Z6879 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨(R Z4048 u76 76),Z7612,(R Z4048 u76 76),(R Z4048 u76 76)⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R (R Z5504 u60 60) u91 91) u117 117),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1706,(R u58 Z6313 58),Z1706,Z1706⟩,⟨(R Z2872 u117 117),Z7009,(R Z2872 u117 117),(R Z2872 u117 117)⟩,⟨(R (R Z4478 u43 43) u107 107),(R Z7767 u28 28),(R (R Z4478 u43 43) u107 107),(R (R Z4478 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4848 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z910,(R (R Z5677 u43 43) u107 107),Z910,Z910⟩,⟨Z1902,(R Z6636 u104 104),Z1902,Z1902⟩,⟨Z3382,Z7220,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z316 7),(R Z5222 u93 93),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1143 7),(R (R (R Z5858 u50 50) u60 60) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2242,Z6811,Z2242,Z2242⟩,⟨Z3694,Z7454,Z3694,Z3694⟩⟩,⟨⟨Z493,(R (R Z5414 u26 26) u117 117),Z493,Z493⟩,⟨Z1555,Z6116,Z1555,Z1555⟩,⟨Z2623,(R Z6907 u28 28),Z2623,Z2623⟩,⟨(R (R (R Z4279 u26 26) u43 43) u107 107),(R Z7648 u28 28),(R (R (R Z4279 u26 26) u43 43) u107 107),(R (R (R Z4279 u26 26) u43 43) u107 107)⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z5526 u50 50) u93 93),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1759,Z6368,Z1759,Z1759⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z7051 u116 116),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,⟨(R (R (R Z4600 u43 43) u50 50) u107 107),(R Z7794 u116 116),(R (R (R Z4600 u43 43) u50 50) u107 107),(R (R (R Z4600 u43 43) u50 50) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4892 u50 50) u60 60) u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1007 84),Z5731,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R Z1971 u104 104) u110 110),Z6718,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨Z3446,(R (R Z7255 u28 28) u116 116),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z5277 u43 43) u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1182,(R u58 Z5902 58),Z1182,Z1182⟩,⟨(R Z2345 u110 110),(R Z6842 u28 28),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3829,Z7503,Z3829,Z3829⟩⟩,⟨⟨Z557,(R Z5436 u91 91),Z557,Z557⟩,⟨(R (R Z1601 u91 91) u93 93),Z6188,(R (R Z1601 u91 91) u93 93),(R (R Z1601 u91 91) u93 93)⟩,⟨(R (R (R Z2690 u20 20) u50 50) u60 60),(R Z6949 u28 28),(R (R (R Z2690 u20 20) u50 50) u60 60),(R (R (R Z2690 u20 20) u50 50) u60 60)⟩,⟨(R (R Z4355 u91 91) u117 117),Z7705,(R (R Z4355 u91 91) u117 117),(R (R Z4355 u91 91) u117 117)⟩⟩,⟨⟨Z777,(R Z5563 u93 93),Z777,Z777⟩,⟨Z1803,(R Z6432 u104 104),Z1803,Z1803⟩,⟨(R u121 Z3046 121),(R Z7080 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨(R Z4668 u60 60),(R Z7824 u104 104),(R Z4668 u60 60),(R Z4668 u60 60)⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4971 u93 93),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1041,(R (R (R Z5792 u43 43) u107 107) u117 117),Z1041,Z1041⟩,⟨(R u71 Z2016 71),Z6753,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3519,Z7298,Z3519,Z3519⟩⟩,⟨⟨(R u71 Z366 71),(R Z5312 u60 60),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u84 Z1221 84),Z5988,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z2450 u107 107),(R Z6858 u104 104),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨(R Z3976 u76 76),(R Z7550 u116 116),(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩,⟨⟨(R Z646 u93 93),(R (R (R Z5474 u43 43) u91 91) u107 107),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R (R Z1656 u94 94) u128 128),Z6252,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2830,(R Z6982 u28 28),Z2830,Z2830⟩,⟨(R (R Z4408 u93 93) u117 117),(R Z7742 u28 28),(R (R Z4408 u93 93) u117 117),(R (R Z4408 u93 93) u117 117)⟩⟩,⟨⟨(R Z809 u76 76),(R Z5585 u93 93),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1828,(R Z6496 u28 28),Z1828,Z1828⟩,⟨(R (R (R Z3234 u59 59) u61 61) u64 64),(R Z7129 u28 28),(R (R (R Z3234 u59 59) u61 61) u64 64),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,(R (R Z4741 u42 42) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4771 u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z823 1),(R Z5606 u60 60),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1833,Z6524,Z1833,Z1833⟩,⟨(R Z3260 u128 128),(R Z7143 u116 116),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4989 u60 60),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1072 u117 117),(R (R (R Z5798 u43 43) u107 107) u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2023 71),(R Z6759 u104 104),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3548,Z7329,Z3548,Z3548⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z5324 u26 26) u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1227 84),Z6008,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2459,(R Z6864 u104 104),Z2459,Z2459⟩,⟨(R Z4002 u76 76),Z7575,(R Z4002 u76 76),(R Z4002 u76 76)⟩⟩,⟨⟨Z652,(R (R Z5482 u50 50) u91 91),Z652,Z652⟩,⟨(R u1 Z1666 1),Z6272,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2839,(R Z6990 u116 116),Z2839,Z2839⟩,⟨(R (R Z4434 u43 43) u107 107),(R (R Z7749 u28 28) u104 104),(R (R Z4434 u43 43) u107 107),(R (R Z4434 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4825 u76 76) u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z897,(R Z5645 u60 60),Z897,Z897⟩,⟨Z1871,(R (R u58 Z6593 58) u116 116),Z1871,Z1871⟩,⟨Z3352,Z7196,Z3352,Z3352⟩⟩,⟨⟨Z293,(R Z5056 u60 60),Z293,Z293⟩,⟨(R Z1123 u94 94),Z5822,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2126 121),Z6790,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3644,Z7425,Z3644,Z3644⟩⟩,⟨⟨Z473,(R (R (R Z5382 u26 26) u43 43) u107 107),Z473,Z473⟩,⟨(R u84 Z1431 84),Z6068,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R Z2556 u117 117),Z6889,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨(R Z4200 u93 93),Z7622,(R Z4200 u93 93),(R Z4200 u93 93)⟩⟩,⟨⟨(R u7 Z707 7),(R Z5509 u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1743,(R (R u58 Z6329 58) u104 104),Z1743,Z1743⟩,⟨(R Z2877 u117 117),(R Z7020 u116 116),(R Z2877 u117 117),(R Z2877 u117 117)⟩,⟨Z4524,(R Z7774 u116 116),Z4524,Z4524⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4868 u43 43) u76 76) u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z942 u20 20),Z5699,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1922 u117 117),Z6664,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z3390,Z7239,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z5231 u93 93) u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1158 71),Z5867,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2285,Z6817,Z2285,Z2285⟩,⟨Z3762,Z7461,Z3762,Z3762⟩⟩,⟨⟨(R Z519 u43 43),(R (R Z5423 u91 91) u93 93),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1565,Z6136,Z1565,Z1565⟩,⟨Z2656,(R Z6915 u116 116),Z2656,Z2656⟩,⟨(R Z4312 u26 26),(R Z7658 u116 116),(R Z4312 u26 26),(R Z4312 u26 26)⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5538 u93 93) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1764,Z6392,Z1764,Z1764⟩,⟨(R u121 Z2955 121),Z7061,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R (R (R Z4614 u43 43) u60 60) u107 107),(R Z7801 u116 116),(R (R (R Z4614 u43 43) u60 60) u107 107),(R (R (R Z4614 u43 43) u60 60) u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4901 u60 60) u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5751,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1977,Z6724,Z1977,Z1977⟩,⟨Z3470,(R Z7263 u116 116),Z3470,Z3470⟩⟩,⟨⟨(R u7 Z338 7),(R Z5288 u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1203 u20 20),(R u58 Z5930 58),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2423 u43 43),(R Z6847 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3875,Z7515,Z3875,Z3875⟩⟩,⟨⟨Z605,(R Z5442 u91 91),Z605,Z605⟩,⟨Z1606,Z6208,Z1606,Z1606⟩,⟨(R u126 Z2812 126),Z6960,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨(R Z4371 u93 93),(R Z7716 u116 116),(R Z4371 u93 93),(R Z4371 u93 93)⟩⟩,⟨⟨Z784,(R (R (R Z5573 u50 50) u93 93) u117 117),Z784,Z784⟩,⟨(R Z1817 u107 107),(R Z6456 u28 28),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),Z7094,(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩,⟨(R Z4704 u60 60),Z7831,(R Z4704 u60 60),(R Z4704 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4789 u26 26) u42 42) u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z847 65),Z5625,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1837,(R Z6536 u28 28),Z1837,Z1837⟩,⟨Z3319,(R Z7156 u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z5027 u43 43) u60 60) u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1076,(R (R (R (R Z5803 u43 43) u50 50) u107 107) u117 117),Z1076,Z1076⟩,⟨Z2036,Z6763,Z2036,Z2036⟩,⟨Z3591,(R Z7354 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R u65 Z421 65),(R Z5352 u26 26),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1271 121),Z6028,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6868,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨(R (R (R Z4016 u43 43) u76 76) u107 107),(R Z7593 u28 28),(R (R (R Z4016 u43 43) u76 76) u107 107),(R (R (R Z4016 u43 43) u76 76) u107 107)⟩⟩,⟨⟨Z663,(R (R (R Z5497 u50 50) u60 60) u91 91),Z663,Z663⟩,⟨(R u65 Z1694 65),(R Z6288 u116 116),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2849,(R Z6995 u28 28),Z2849,Z2849⟩,⟨(R Z4453 u117 117),(R (R Z7754 u28 28) u104 104),(R Z4453 u117 117),(R Z4453 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4837 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z903 84),(R Z5649 u117 117),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1885,Z6604,Z1885,Z1885⟩,⟨Z3359,(R Z7200 u116 116),Z3359,Z3359⟩⟩,⟨⟨Z297,(R (R Z5208 u91 91) u93 93),Z297,Z297⟩,⟨(R Z1128 u94 94),Z5831,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2166,Z6795,Z2166,Z2166⟩,⟨Z3651,(R Z7445 u28 28),Z3651,Z3651⟩⟩,⟨⟨Z485,(R (R (R (R Z5386 u26 26) u43 43) u107 107) u117 117),Z485,Z485⟩,⟨(R (R Z1443 u76 76) u91 91),(R Z6084 u104 104),(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,⟨(R (R Z2608 u116 116) u122 122),Z6895,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,⟨Z4236,Z7631,Z4236,Z4236⟩⟩,⟨⟨(R u7 Z719 7),(R Z5516 u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1750,(R (R u58 Z6341 58) u116 116),Z1750,Z1750⟩,⟨Z2888,(R Z7036 u116 116),Z2888,Z2888⟩,⟨(R (R (R Z4556 u42 42) u43 43) u107 107),(R Z7780 u116 116),(R (R (R Z4556 u42 42) u43 43) u107 107),(R (R (R Z4556 u42 42) u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R (R Z4874 u43 43) u60 60) u76 76) u107 107),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z969 u91 91),(R Z5704 u117 117),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1928,(R Z6680 u104 104),Z1928,Z1928⟩,⟨Z3422,Z7247,Z3422,Z3422⟩⟩,⟨⟨(R u71 Z326 71),Z5240,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1167 71),(R Z5872 u60 60),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z6827 u116 116),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3794,Z7471,Z3794,Z3794⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R (R Z5428 u91 91) u93 93),(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨Z1571,(R Z6152 u104 104),Z1571,Z1571⟩,⟨(R Z2660 u116 116),Z6925,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨(R Z4320 u91 91),(R Z7688 u28 28),(R Z4320 u91 91),(R Z4320 u91 91)⟩⟩,⟨⟨Z758,(R (R (R Z5549 u42 42) u60 60) u93 93),Z758,Z758⟩,⟨Z1788,Z6408,Z1788,Z1788⟩,⟨(R u121 Z2959 121),Z7070,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨Z4624,(R Z7809 u104 104),Z4624,Z4624⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4935 u60 60),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R Z5768 u42 42) u50 50),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u7 Z1987 7),Z6732,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3491,Z7275,Z3491,Z3491⟩⟩,⟨⟨(R u7 Z342 7),(R Z5303 u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1209 84),Z5960,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2431,(R Z6851 u104 104),Z2431,Z2431⟩,⟨Z3884,(R (R Z7526 u28 28) u104 104),Z3884,Z3884⟩⟩,⟨⟨Z618,(R (R (R Z5455 u43 43) u91 91) u107 107),Z618,Z618⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6228 u116 116),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2818 126),Z6970,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨(R Z4390 u93 93),(R Z7734 u28 28),(R Z4390 u93 93),(R Z4390 u93 93)⟩⟩,⟨⟨Z798,(R Z5578 u93 93),Z798,Z798⟩,⟨Z1821,Z6468,Z1821,Z1821⟩,⟨(R u126 (R u121 Z3151 121) 126),Z7106,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩,⟨(R Z4719 u117 117),(R Z7843 u104 104),(R Z4719 u117 117),(R Z4719 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4802 u76 76) u91 91),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z854 65),(R Z5630 u60 60),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1853,(R Z6560 u28 28),Z1853,Z1853⟩,⟨Z3324,(R Z7166 u104 104),Z3324,Z3324⟩⟩,⟨⟨Z265,(R (R Z5045 u50 50) u60 60),Z265,Z265⟩,⟨Z1088,(R (R (R Z5807 u43 43) u107 107) u117 117),Z1088,Z1088⟩,⟨Z2047,Z6772,Z2047,Z2047⟩,⟨Z3613,Z7367,Z3613,Z3613⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5364 u26 26) u43 43) u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1322,Z6040,Z1322,Z1322⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),(R Z6875 u104 104),(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,⟨(R Z4030 u76 76),Z7602,(R Z4030 u76 76),(R Z4030 u76 76)⟩⟩,⟨⟨Z683,(R (R Z5501 u60 60) u91 91),Z683,Z683⟩,⟨(R u65 Z1701 65),Z6304,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2859,(R Z7000 u28 28),Z2859,Z2859⟩,⟨Z4467,(R (R (R Z7761 u28 28) u104 104) u116 116),Z4467,Z4467⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4845 u76 76) u117 117),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z907,(R (R Z5654 u43 43) u107 107),Z907,Z907⟩,⟨Z1895,Z6620,Z1895,Z1895⟩,⟨Z3376,(R Z7210 u104 104),Z3376,Z3376⟩⟩,⟨⟨(R u7 Z313 7),(R (R Z5218 u91 91) u117 117),(R u7 Z313 7),(R u7 Z313 7)⟩,⟨(R u7 Z1137 7),(R Z5852 u60 60),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2185 u110 110) u122 122),Z6806,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3689,(R Z7450 u28 28),Z3689,Z3689⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z5403 u26 26) u50 50),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R (R (R Z1472 u25 25) u30 30) u61 61),Z6104,(R (R (R Z1472 u25 25) u30 30) u61 61),(R (R (R Z1472 u25 25) u30 30) u61 61)⟩,⟨Z2613,Z6904,Z2613,Z2613⟩,⟨(R (R Z4274 u26 26) u42 42),Z7639,(R (R Z4274 u26 26) u42 42),(R (R Z4274 u26 26) u42 42)⟩⟩,⟨⟨(R u7 Z725 7),(R Z5520 u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1755,Z6356,Z1755,Z1755⟩,⟨(R (R Z2902 u54 54) u64 64),Z7046,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,⟨(R (R Z4595 u43 43) u107 107),(R Z7788 u104 104),(R (R Z4595 u43 43) u107 107),(R (R Z4595 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4886 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1001 84),(R (R Z5717 u43 43) u107 107),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1957,Z6708,Z1957,Z1957⟩,⟨Z3441,(R (R Z7252 u28 28) u104 104),Z3441,Z3441⟩⟩,⟨⟨(R u71 Z330 71),(R Z5266 u60 60),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1174 71),(R u58 Z5890 58),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2336,(R Z6839 u28 28),Z2336,Z2336⟩,⟨Z3821,(R Z7486 u116 116),Z3821,Z3821⟩⟩,⟨⟨Z551,(R Z5432 u91 91),Z551,Z551⟩,⟨Z1588,Z6176,Z1588,Z1588⟩,⟨(R Z2664 u116 116),Z6937,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨(R Z4340 u91 91),(R Z7696 u28 28),(R Z4340 u91 91),(R Z4340 u91 91)⟩⟩,⟨⟨Z771,(R Z5559 u93 93),Z771,Z771⟩,⟨Z1792,Z6420,Z1792,Z1792⟩,⟨(R u121 Z2963 121),Z7076,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨Z4646,(R Z7821 u116 116),Z4646,Z4646⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4961 u91 91),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1028,(R (R Z5785 u42 42) u117 117),Z1028,Z1028⟩,⟨(R u7 Z1995 7),Z6745,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3503,(R (R Z7285 u104 104) u116 116),Z3503,Z3503⟩⟩,⟨⟨(R u71 Z362 71),(R Z5307 u117 117),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1217,Z5976,Z1217,Z1217⟩,⟨Z2443,Z6855,Z2443,Z2443⟩,⟨(R (R Z3939 u43 43) u107 107),(R Z7544 u116 116),(R (R Z3939 u43 43) u107 107),(R (R Z3939 u43 43) u107 107)⟩⟩,⟨⟨Z625,(R (R Z5462 u60 60) u91 91),Z625,Z625⟩,⟨Z1649,Z6244,Z1649,Z1649⟩,⟨Z2827,Z6976,Z2827,Z2827⟩,⟨(R (R Z4405 u93 93) u117 117),(R (R Z7739 u28 28) u116 116),(R (R Z4405 u93 93) u117 117),(R (R Z4405 u93 93) u117 117)⟩⟩,⟨⟨(R Z805 u76 76),(R (R (R Z5582 u60 60) u93 93) u117 117),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1825,Z6484,Z1825,Z1825⟩,⟨Z3211,(R Z7126 u116 116),Z3211,Z3211⟩,(R Z4732 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4813 u76 76) u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z887 u20 20) u50 50),(R (R Z5641 u50 50) u60 60),(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨(R (R Z1867 u104 104) u116 116),Z6576,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z3335,Z7185,Z3335,Z3335⟩⟩,⟨⟨Z270,Z5050,Z270,Z270⟩,⟨Z1114,(R (R (R Z5814 u43 43) u60 60) u107 107),Z1114,Z1114⟩,⟨Z2055,Z6784,Z2055,Z2055⟩,⟨Z3618,(R (R Z7390 u104 104) u116 116),Z3618,Z3618⟩⟩,⟨⟨Z440,(R (R Z5377 u26 26) u42 42),Z440,Z440⟩,⟨(R Z1338 u122 122),Z6052,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u121 Z2541 121),(R Z6881 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨(R Z4060 u26 26),(R Z7613 u104 104),(R Z4060 u26 26),(R Z4060 u26 26)⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z5505 u91 91) u117 117),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1712,Z6316,Z1712,Z1712⟩,⟨(R Z2873 u117 117),(R Z7011 u104 104),(R Z2873 u117 117),(R Z2873 u117 117)⟩,⟨(R (R Z4480 u43 43) u107 107),(R (R Z7768 u28 28) u116 116),(R (R Z4480 u43 43) u107 107),(R (R Z4480 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4852 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z915,(R (R (R Z5678 u43 43) u60 60) u107 107),Z915,Z915⟩,⟨Z1908,Z6644,Z1908,Z1908⟩,⟨Z3384,Z7224,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z317 7),(R Z5223 u93 93),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1145 7),(R (R Z5860 u50 50) u60 60),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2260,Z6812,Z2260,Z2260⟩,⟨Z3696,(R Z7456 u104 104),Z3696,Z3696⟩⟩,⟨⟨Z499,(R (R Z5418 u91 91) u93 93),Z499,Z499⟩,⟨Z1557,Z6120,Z1557,Z1557⟩,⟨Z2632,Z6909,Z2632,Z2632⟩,⟨(R (R (R Z4280 u26 26) u43 43) u107 107),(R Z7649 u28 28),(R (R (R Z4280 u26 26) u43 43) u107 107),(R (R (R Z4280 u26 26) u43 43) u107 107)⟩⟩,⟨⟨(R u71 Z740 71),(R Z5527 u93 93),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1760,Z6372,Z1760,Z1760⟩,⟨(R (R Z2928 u104 104) u128 128),Z7052,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩,⟨(R (R Z4602 u43 43) u107 107),Z7795,(R (R Z4602 u43 43) u107 107),(R (R Z4602 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨Z88,(R Z4895 u76 76),Z88,Z88⟩,⟨(R u84 Z1008 84),(R (R Z5741 u50 50) u60 60),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R Z1972 u104 104) u110 110),Z6719,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨Z3449,(R Z7256 u28 28),Z3449,Z3449⟩⟩,⟨⟨Z334,(R (R Z5278 u43 43) u107 107),Z334,Z334⟩,⟨Z1184,(R u58 Z5906 58),Z1184,Z1184⟩,⟨(R Z2346 u110 110),(R (R Z6843 u28 28) u104 104),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3830,Z7505,Z3830,Z3830⟩⟩,⟨⟨Z559,(R (R Z5437 u50 50) u91 91),Z559,Z559⟩,⟨(R (R Z1602 u91 91) u93 93),Z6192,(R (R Z1602 u91 91) u93 93),(R (R Z1602 u91 91) u93 93)⟩,⟨Z2735,Z6952,Z2735,Z2735⟩,⟨(R (R Z4356 u91 91) u117 117),(R Z7707 u104 104),(R (R Z4356 u91 91) u117 117),(R (R Z4356 u91 91) u117 117)⟩⟩,⟨⟨Z779,(R Z5565 u93 93),Z779,Z779⟩,⟨(R Z1813 u107 107),Z6440,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u121 Z3055 121),Z7083,(R u121 Z3055 121),(R u121 Z3055 121)⟩,⟨(R (R Z4688 u50 50) u60 60),(R (R Z7825 u104 104) u116 116),(R (R Z4688 u50 50) u60 60),(R (R Z4688 u50 50) u60 60)⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R Z4977 u60 60) u93 93),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1044,(R (R Z5793 u43 43) u107 107),Z1044,Z1044⟩,⟨(R u71 Z2018 71),(R Z6754 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3521,Z7300,Z3521,Z3521⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z5316 u26 26) u91 91),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1223,(R Z5992 u28 28),Z1223,Z1223⟩,⟨Z2451,Z6859,Z2451,Z2451⟩,⟨(R (R Z3986 u26 26) u76 76),Z7554,(R (R Z3986 u26 26) u76 76),(R (R Z3986 u26 26) u76 76)⟩⟩,⟨⟨Z647,(R (R (R (R Z5475 u43 43) u50 50) u91 91) u107 107),Z647,Z647⟩,⟨(R Z1657 u128 128),(R Z6256 u28 28),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2831,Z6983,Z2831,Z2831⟩,⟨(R Z4409 u93 93),(R (R Z7743 u28 28) u104 104),(R Z4409 u93 93),(R Z4409 u93 93)⟩⟩,⟨⟨(R Z810 u76 76),(R (R Z5586 u60 60) u93 93),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1829,Z6500,Z1829,Z1829⟩,⟨Z3254,(R Z7130 u28 28),Z3254,Z3254⟩,(R (R (R Z4742 u43 43) u76 76) u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38692 ok38692)
