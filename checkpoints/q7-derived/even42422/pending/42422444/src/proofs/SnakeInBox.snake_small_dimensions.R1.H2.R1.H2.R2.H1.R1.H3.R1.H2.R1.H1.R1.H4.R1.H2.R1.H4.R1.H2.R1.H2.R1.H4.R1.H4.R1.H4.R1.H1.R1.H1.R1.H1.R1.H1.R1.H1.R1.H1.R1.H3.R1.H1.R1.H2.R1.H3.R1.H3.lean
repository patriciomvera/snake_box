import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s21283 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14227767336) (lf 57349) (lf 57349)) (node (lf 11068532859376786243596) (lf 693629113969360904) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 104576584825607806998102042) (lf 936859785516154954) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3162431)) (node (node (lf 647199) (lf 864793391492759610) (lf 647199) (lf 647199)) (node (lf 855785096216887446) (lf 7969660049559096819724) (lf 855785096216887446) (lf 855785096216887446)) (lf 15571132642) (lf 3375481)) (node (node (lf 5972877321) (lf 13422477384) (lf 5972877321) (lf 5972877321)) (node (lf 57730333745221) (lf 7674755343157132083220) (lf 57730333745221) (lf 57730333745221)) (lf 1007735) (lf 1008922874092453972)) (node (node (lf 15235063971) (lf 1117015860944044118) (lf 15235063971) (lf 15235063971)) (node (lf 114912858317001) (lf 1071975465952673824) (lf 114912858317001) (lf 114912858317001)) (lf 3195149) (lf 918820094346887196))) (node (node (node (lf 1597603) (lf 1117018059967332392) (lf 1597603) (lf 1597603)) (node (lf 7449468967) (lf 7969732104954111623176) (lf 7449468967) (lf 7449468967)) (node (lf 6241820701) (lf 1044949469739221060) (lf 6241820701) (lf 6241820701)) (lf 3195211)) (node (node (lf 3288473613) (lf 102263037804602) (lf 3288473613) (lf 3288473613)) (node (lf 105015911276699) (lf 936849886958714892) (lf 105015911276699) (lf 105015911276699)) (lf 16040911015) (lf 3359103)) (node (node (lf 6862900449933387776138) (lf 112157300277324) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 128107132035209) (lf 7010510428015306260502) (lf 128107132035209) (lf 128107132035209)) (lf 1728691) (lf 868363)) (node (node (lf 94569074278532) (lf 14630600794) (lf 94569074278532) (lf 94569074278532)) (node (lf 14698569923) (lf 999900283352629284) (lf 14698569923) (lf 14698569923)) (lf 3522841) (lf 8265123215508996046876))) (node (node (node (lf 188423) (lf 105564659515436) (lf 188423) (lf 188423)) (node (lf 35737416572945) (lf 936849886690279432) (lf 35737416572945) (lf 35737416572945)) (lf 1843297) (lf 3490139)) (node (node (lf 1812111379) (lf 900825484362317888) (lf 1812111379) (lf 1812111379)) (node (lf 864796144299262110) (lf 855765297221861396) (lf 864796144299262110) (lf 864796144299262110)) (lf 128108608659657) (lf 116553870016523)) (node (node (lf 86321998758028) (lf 13691076684) (lf 86321998758028) (lf 86321998758028)) (node (lf 51132458688581) (lf 828753601236353050) (lf 51132458688581) (lf 51132458688581)) (lf 136905775456441) (lf 1116978477548240924)) (node (node (lf 57727112241189) (lf 15301689444) (lf 57727112241189) (lf 57727112241189)) (node (lf 12618104422856315822162) (lf 855785095410728998) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 3211559) (lf 85770363551772))) (node (node (node (lf 1400971) (lf 123156845821996) (lf 1400971) (lf 1400971)) (node (lf 12550824099) (lf 8560262102494514708488) (lf 12550824099) (lf 12550824099)) (lf 7181492323) (lf 3309929)) (node (node (lf 5704491029) (lf 1008911878103760960) (lf 5704491029) (lf 5704491029)) (node (lf 46734412161093) (lf 6494019607249497178132) (lf 46734412161093) (lf 46734412161093)) (lf 7315742765) (lf 102260353220615)) (node (node (lf 14966841503) (lf 8486529211176512684116) (lf 14966841503) (lf 14966841503)) (node (lf 1712335) (lf 101166881308704) (lf 1712335) (lf 1712335)) (lf 69826438225983) (lf 7527136358968959959068)) (node (node (lf 6862972516324592599178) (lf 6051162634893771505672) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8120901717) (lf 101166881472560) (lf 8120901717) (lf 8120901717)) (lf 3244337) (lf 12885426216)))) (node (node (node (node (lf 286731) (lf 704552) (lf 286731) (lf 286731)) (node (lf 95119232770189) (lf 747672307484590088) (lf 95119232770189) (lf 95119232770189)) (node (lf 122060489244874) (lf 1044953873154637912) (lf 122060489244874) (lf 122060489244874)) (lf 3309887)) (node (node (lf 1433745) (lf 8412634134196832010298) (lf 1433745) (lf 1433745)) (node (lf 1107989974287171734) (lf 7010438364923710062604) (lf 1107989974287171734) (lf 1107989974287171734)) (lf 15571132580) (lf 3473785)) (node (node (lf 5972959241) (lf 9150593976835685220424) (lf 5972959241) (lf 5972959241)) (node (lf 48933703852041) (lf 8781587009179482718228) (lf 48933703852041) (lf 48933703852041)) (lf 1007715) (lf 119852807929863)) (node (node (lf 12013887651) (lf 15435874390) (lf 12013887651) (lf 12013887651)) (node (lf 123709085524113) (lf 7010510435711887654948) (lf 123709085524113) (lf 123709085524113)) (lf 3326221) (lf 8412670146501176623132))) (node (node (node (lf 4630585349) (lf 8456585256) (lf 4630585349) (lf 4630585349)) (node (lf 12819243183) (lf 6494001586253917896712) (lf 12819243183) (lf 12819243183)) (node (lf 53332690034775) (lf 8560226109981379395658) (lf 53332690034775) (lf 53332690034775)) (lf 3244369)) (node (node (lf 5435957257) (lf 981886981804605498) (lf 5435957257) (lf 5435957257)) (node (lf 1532077) (lf 6051207677487115059220) (lf 1532077) (lf 1532077)) (lf 66527500755045) (lf 3539327)) (node (node (lf 8043618172539877081226) (lf 981896876067078220) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 58829979623499) (lf 855785094336987158) (lf 58829979623499) (lf 58829979623499)) (lf 8121147479) (lf 1138814)) (node (node (lf 1026915284114751620) (lf 8486529217773582450784) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 51133264076869) (lf 8560145024297365651492) (lf 51133264076869) (lf 51133264076869)) (lf 3277083) (lf 9150566931048665137180))) (node (node (node (lf 4899282953) (lf 8043699245025388494892) (lf 4899282953) (lf 4899282953)) (node (lf 105564995961004) (lf 7969849198544423469064) (lf 105564995961004) (lf 105564995961004)) (lf 12986944728738600517664) (lf 3408225)) (node (node (lf 12013707411) (lf 112163071557696) (lf 12013707411) (lf 12013707411)) (node (lf 175926223028256) (lf 999880487445200916) (lf 175926223028256) (lf 175926223028256)) (lf 136355080093896) (lf 837764092583575563)) (node (node (lf 4228128799) (lf 13691240524) (lf 4228128799) (lf 4228128799)) (node (lf 13960323274) (lf 1044919782925172762) (lf 13960323274) (lf 13960323274)) (lf 136905708339384) (lf 8264916049926136627228)) (node (node (lf 26940786647049) (lf 15435907174) (lf 26940786647049) (lf 26940786647049)) (node (lf 48934106603593) (lf 972878685722574886) (lf 48934106603593) (lf 48934106603593)) (lf 3326247) (lf 918828887084204072))) (node (node (node (lf 80999653353768227677749252) (lf 125355869110316) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 169328146415636) (lf 5534689831825006821388) (lf 169328146415636) (lf 169328146415636)) (lf 15504007363) (lf 3441003)) (node (node (lf 116558702747794) (lf 126456722931776) (lf 116558702747794) (lf 116558702747794)) (node (lf 97926681079912863791333380) (lf 855785094202769428) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1957999) (lf 12482723851)) (node (node (lf 6509830173) (lf 116556689129556) (lf 6509830173) (lf 6509830173)) (node (lf 14966972619) (lf 104465953177632) (lf 14966972619) (lf 14966972619)) (lf 3227907) (lf 105563585773596)) (node (node (lf 837765199679471754) (lf 6493920521460625080328) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 123709622493385) (lf 1071957878195994672) (lf 123709622493385) (lf 123709622493385)) (lf 3375413) (lf 13422362664)))) (node (node (node (node (lf 1204357) (lf 1026940568519524392) (lf 1204357) (lf 1204357)) (node (lf 3288719403) (lf 972852292208558088) (lf 3288719403) (lf 3288719403)) (node (lf 6510321755) (lf 7969930293024530235454) (lf 6510321755) (lf 6510321755)) (lf 3440961)) (node (node (lf 1695883) (lf 918836587021303866) (lf 1695883) (lf 1695883)) (node (lf 1531963) (lf 101164465258508) (lf 1531963) (lf 1531963)) (lf 15638257891) (lf 3219847)) (node (node (lf 1261056276323008520) (lf 136352864600136) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 14564335817) (lf 792716001010778134) (lf 14564335817) (lf 14564335817)) (lf 811059) (lf 8456421383)) (node (node (lf 3020234789) (lf 16643981398) (lf 3020234789) (lf 3020234789)) (node (lf 1008921229187940496) (lf 828755800930730020) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3260687) (lf 954848891365916700))) (node (node (node (lf 4630814725) (lf 7822257251347178405932) (lf 4630814725) (lf 4630814725)) (node (lf 16040452267) (lf 8560036922513145774088) (lf 16040452267) (lf 16040452267)) (node (lf 69825364451415) (lf 8560289163674697580624) (lf 69825364451415) (lf 69825364451415)) (lf 3391829)) (node (node (lf 9731940489) (lf 126456320278586) (lf 9731940489) (lf 9731940489)) (node (lf 1417373) (lf 7010438369321756573716) (lf 1417373) (lf 1417373)) (lf 57731273269289) (lf 954848888546885643)) (node (node (lf 15944730714125) (lf 1008918473831350348) (lf 15944730714125) (lf 15944730714125)) (node (lf 120410416455883) (lf 8560145016600784257046) (lf 120410416455883) (lf 120410416455883)) (lf 16712130791) (lf 954848888546983964)) (node (node (lf 88859811084653856798556166) (lf 1035951068054077536) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12544182333624451366932) (lf 8191327236412815376420) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3391773) (lf 9150593952646429409308))) (node (node (node (lf 13422895236) (lf 9150503889449974857772) (lf 13422895236) (lf 13422895236)) (node (lf 105564995944592) (lf 999873890375729160) (lf 105564995944592) (lf 105564995944592)) (lf 123709958062288) (lf 3539297)) (node (node (lf 14161207443) (lf 954868682575216704) (lf 14161207443) (lf 14161207443)) (node (lf 5033730115) (lf 828752501322055700) (lf 5033730115) (lf 5033730115)) (lf 61030076801067) (lf 11543085063)) (node (node (lf 6375596059) (lf 1035944469373567060) (lf 6375596059) (lf 6375596059)) (node (lf 1695823) (lf 101166075904032) (lf 1695823) (lf 1695823)) (lf 1040507) (lf 774704906270769180)) (node (node (lf 10920688686960707141640) (lf 16643981418) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 66526963769431) (lf 855775193229410342) (lf 66526963769431) (lf 66526963769431)) (lf 3244331) (lf 1116987273641295912))) (node (node (node (lf 112710479126669) (lf 11543593004) (lf 112710479126669) (lf 112710479126669)) (node (lf 12819308711) (lf 6124985642184786214924) (lf 12819308711) (lf 12819308711)) (lf 57731139264549) (lf 3309935)) (node (node (lf 1237015) (lf 12885934144) (lf 1237015) (lf 1237015)) (node (lf 126457663258818) (lf 999900282278887444) (lf 126457663258818) (lf 126457663258818)) (lf 13503584176538181550126) (lf 105562445103168)) (node (node (lf 87046201075363972919820304) (lf 1026940568519524438) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 16040845519) (lf 972881979022753824) (lf 16040845519) (lf 16040845519)) (lf 3350935) (lf 8043681221830785957916)) (node (node (lf 24741897609229) (lf 8559955857719852957704) (lf 24741897609229) (lf 24741897609229)) (node (lf 123159866671304) (lf 7969930285327948841008) (lf 123159866671304) (lf 123159866671304)) (lf 3506485) (lf 1008918473160097832)))) (node (node (node (node (lf 1335435) (lf 15033172008) (lf 1335435) (lf 1335435)) (node (lf 3154468903) (lf 6272631650169745866760) (lf 3154468903) (lf 3154468903)) (node (lf 6510321749) (lf 936859778536783940) (lf 6510321749) (lf 6510321749)) (lf 3195205)) (node (node (lf 927837191354318986) (lf 116560715481146) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 11585104751532957909018) (lf 828755799320117260) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 15638257831) (lf 3441021)) (node (node (lf 85232590957989897477251082) (lf 116561923440716) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 14564270217) (lf 7010501420816051503126) (lf 14564270217) (lf 14564270217)) (lf 2023635) (lf 15033171979)) (node (node (lf 6778298373) (lf 123159932829786) (lf 6778298373) (lf 6778298373)) (node (lf 6107619411) (lf 7969786163542802956324) (lf 6107619411) (lf 6107619411)) (lf 3277079) (lf 85769021210652))) (node (node (node (lf 10000375941) (lf 9150422824656682041388) (lf 10000375941) (lf 10000375941)) (node (lf 1450033) (lf 7969786148149640167432) (lf 1450033) (lf 1450033)) (lf 1008928926708908190) (lf 3359063)) (node (node (lf 14026940553) (lf 12483280954) (lf 14026940553) (lf 14026940553)) (node (lf 11732417495893935505438) (lf 738671705165398036) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 66527500509225) (lf 85769020735495)) (node (node (lf 10478164982626875818004) (lf 1026932872340865100) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 981897982089117834) (lf 738675003700281370) (lf 981897982089117834) (lf 981897982089117834)) (lf 1693419988264484952) (lf 1026906483658653724)) (node (node (lf 15503581351) (lf 15033417824) (lf 15503581351) (lf 15503581351)) (node (lf 118761551708308) (lf 828759099599880230) (lf 118761551708308) (lf 118761551708308)) (lf 3178785) (lf 1035913683316555804))) (node (node (node (lf 352267) (lf 11543429164) (lf 352267) (lf 352267)) (node (lf 417811) (lf 7969930263337716285448) (lf 417811) (lf 417811)) (lf 1859683) (lf 3359079)) (node (node (lf 1946329107) (lf 8412697187890150195264) (lf 1946329107) (lf 1946329107)) (node (lf 14161633475) (lf 828753600833699860) (lf 14161633475) (lf 14161633475)) (lf 109412288167125515646877738) (lf 94566456066059)) (node (node (lf 12819095707) (lf 8265123246295321624660) (lf 12819095707) (lf 12819095707)) (node (lf 6375989323) (lf 999889283538255904) (lf 6375989323) (lf 6375989323)) (lf 1007725) (lf 8043618171436002656284)) (node (node (lf 58827831894059) (lf 666609718919331852) (lf 58827831894059) (lf 58827831894059)) (node (lf 8120901719) (lf 8560226090190170095654) (lf 8120901719) (lf 8120901719)) (lf 3440941) (lf 1116994970222805032))) (node (node (node (lf 112711552966797) (lf 11543756844) (lf 112711552966797) (lf 112711552966797)) (node (lf 12819259543) (lf 7010429357724455305228) (lf 12819259543) (lf 12819259543)) (lf 13134568226422340206660) (lf 3391859)) (node (node (lf 2214780949) (lf 954873077937373256) (lf 2214780949) (lf 2214780949)) (node (lf 1646665) (lf 7969849205141493235732) (lf 1646665) (lf 1646665)) (lf 131407076245678) (lf 13422911560)) (node (node (lf 2886000675) (lf 119855223881814) (lf 2886000675) (lf 2886000675)) (node (lf 12396576851988690042896) (lf 936859778536783904) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3178761) (lf 8265060165114212745244)) (node (node (lf 59926403915789) (lf 828744803935240200) (lf 59926403915789) (lf 59926403915789)) (node (lf 1794139) (lf 936853188446388286) (lf 1794139) (lf 1794139)) (lf 3440955) (lf 116554004594728))))) (node (node (node (node (node (lf 90117) (lf 116556688949288) (lf 90117) (lf 90117)) (node (lf 97318390292645) (lf 7674539163777948139528) (lf 97318390292645) (lf 97318390292645)) (node (lf 122610245066955) (lf 1071967774337515594) (lf 122610245066955) (lf 122610245066955)) (lf 3211583)) (node (node (lf 81605370723245044590002182) (lf 109963645616186) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1107989974287270054) (lf 8191020978444014092300) (lf 1107989974287270054) (lf 1107989974287270054)) (lf 127558718603428) (lf 3408249)) (node (node (lf 2214764553) (lf 1117002666804428872) (lf 2214764553) (lf 2214764553)) (node (lf 48933166948361) (lf 7969930269934786052116) (lf 48933166948361) (lf 48933166948361)) (lf 974947) (lf 14227767307)) (node (node (lf 11476983971) (lf 123153758814294) (lf 11476983971) (lf 11476983971)) (node (lf 123709085573325) (lf 1044957166320730144) (lf 123709085573325) (lf 123709085573325)) (lf 3244301) (lf 954848888681562140))) (node (node (node (lf 873787397950750852) (lf 125352782102568) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 7449600047) (lf 8191093033839028895752) (lf 7449600047) (lf 7449600047)) (node (lf 6241755165) (lf 1044953867785797700) (lf 6241755165) (lf 6241755165)) (lf 3342667)) (node (node (lf 5435957261) (lf 8265123232001670463546) (lf 5435957261) (lf 5435957261)) (node (lf 105015911211163) (lf 855760899578249228) (lf 105015911211163) (lf 105015911211163)) (lf 16577781927) (lf 3383707)) (node (node (lf 8043492070650799079562) (lf 13690912844) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 128107668906121) (lf 7010555464011580047382) (lf 128107668906121) (lf 128107668906121)) (lf 135255098540210) (lf 16643981323)) (node (node (lf 125355869642914) (lf 119855224012890) (lf 125355869642914) (lf 125355869642914)) (node (lf 14698569875) (lf 1071957877390688292) (lf 14698569875) (lf 14698569875)) (lf 3162395) (lf 8412697168098940895260))) (node (node (node (lf 319495) (lf 9150449846254446313516) (lf 319495) (lf 319495)) (node (lf 91880723694654925561987088) (lf 999900281473581064) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 53332689952801) (lf 3342685)) (node (node (lf 1812127763) (lf 109964048269376) (lf 1812127763) (lf 1812127763)) (node (lf 1581121) (lf 909808493555613716) (lf 1581121) (lf 1581121)) (lf 136904835915977) (lf 327687)) (node (node (lf 1302559) (lf 1117004865827848268) (lf 1302559) (lf 1302559)) (node (lf 42336231399437) (lf 101165405077530) (lf 42336231399437) (lf 42336231399437)) (lf 136905775325369) (lf 7527046286976412385308)) (node (node (lf 26940786663433) (lf 125352782151780) (lf 26940786663433) (lf 26940786663433)) (node (lf 12618104419557713788950) (lf 101166210383910) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3227943) (lf 136349911810076))) (node (node (node (lf 1663115) (lf 9150593961442522431532) (lf 1663115) (lf 1663115)) (node (lf 12550824083) (lf 8781623031379431981064) (lf 12550824083) (lf 12550824083)) (lf 15504023779) (lf 3342697)) (node (node (lf 117108525670547) (lf 8486529200181396406336) (lf 117108525670547) (lf 117108525670547)) (node (lf 55530505183301) (lf 828759098391920660) (lf 55530505183301) (lf 55530505183301)) (lf 7315693645) (lf 102263910219834)) (node (node (lf 4362346527) (lf 125358553464916) (lf 4362346527) (lf 4362346527)) (node (lf 14966989007) (lf 855780690384781344) (lf 14966989007) (lf 14966989007)) (lf 14093884496544902529118) (lf 7822284264148849655836)) (node (node (lf 783720904639398026) (lf 6272523563778688778248) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6510288969) (lf 936849889374634032) (lf 6510288969) (lf 6510288969)) (lf 3260721) (lf 918844280247222312)))) (node (node (node (node (lf 286739) (lf 136347495612456) (lf 286739) (lf 286739)) (node (lf 11879686285) (lf 792708304429383688) (lf 11879686285) (lf 11879686285)) (node (lf 122060489244826) (lf 972881979022803006) (lf 122060489244826) (lf 122060489244826)) (lf 3350935)) (node (node (lf 1695889) (lf 918836585679126586) (lf 1695889) (lf 1695889)) (node (lf 1107989973884518550) (lf 6272586616372495335436) (lf 1107989973884518550) (lf 1107989973884518550)) (lf 1892455) (lf 3506553)) (node (node (lf 1261056276323024916) (lf 125357748158536) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 57729796874249) (lf 8560262109091584475156) (lf 57729796874249) (lf 57729796874249)) (lf 1007699) (lf 123154631229526)) (node (node (lf 15235113123) (lf 126452293746774) (lf 15235113123) (lf 15235113123)) (node (lf 1008921229322191048) (lf 7674593222366639472676) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3162383) (lf 8486457122796149047324))) (node (node (node (lf 1409392645) (lf 16643981352) (lf 1409392645) (lf 1409392645)) (node (lf 16040468655) (lf 828753600028393480) (lf 16040468655) (lf 16040468655)) (node (lf 69825498701915) (lf 8781650089261079969866) (lf 69825498701915) (lf 69825498701915)) (lf 3260753)) (node (node (lf 3288604689) (lf 123157785346106) (lf 3288604689) (lf 3288604689)) (node (lf 1532061) (lf 6272568606372032331796) (lf 1532061) (lf 1532061)) (lf 57731273498665) (lf 837755296490422283)) (node (node (lf 1286173) (lf 119860458373196) (lf 1286173) (lf 1286173)) (node (lf 99739700883462732043010058) (lf 936849887629803542) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 8523800679) (lf 774704900767809564)) (node (node (lf 125355869642884) (lf 125359358771296) (lf 125355869642884) (lf 125355869642884)) (node (lf 48933972254741) (lf 936838887815807012) (lf 48933972254741) (lf 48933972254741)) (lf 3293467) (lf 8412724189696705167388))) (node (node (node (lf 79791760605864921497911300) (lf 8412634126500250615852) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 97318457409680) (lf 909801896486141960) (lf 97318457409680) (lf 97318457409680)) (lf 12986944727638820388896) (lf 3440993)) (node (node (lf 14161191059) (lf 918839885556187200) (lf 14161191059) (lf 14161191059)) (node (lf 175926222913568) (lf 1044916484389994516) (lf 175926222913568) (lf 175926222913568)) (lf 136355080077512) (lf 954857684640038923)) (node (node (lf 6375612447) (lf 1117004866230616140) (lf 6375612447) (lf 6375612447)) (node (lf 114362968260748) (lf 8560226083593100328986) (lf 114362968260748) (lf 114362968260748)) (lf 136905708208312) (lf 8412490002516081475612)) (node (node (lf 57727649128485) (lf 136354877866086) (lf 57727649128485) (lf 57727649128485)) (node (lf 66526426882133) (lf 999900283486847014) (lf 66526426882133) (lf 66526426882133)) (lf 3408169) (lf 1008900880973791272))) (node (node (node (lf 81000833945388945089052676) (lf 9150611975841031946284) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 20669825044) (lf 5682263784414951669772) (lf 20669825044) (lf 20669825044)) (lf 15504007331) (lf 3457387)) (node (node (lf 116558232961156) (lf 12885770304) (lf 116558232961156) (lf 116558232961156)) (node (lf 15503794371) (lf 101165002424340) (lf 15503794371) (lf 15503794371)) (lf 69826438324327) (lf 12483387450)) (node (node (lf 53330676293661) (lf 136353669906516) (lf 53330676293661) (lf 53330676293661)) (node (lf 16040714443) (lf 114361557975072) (lf 16040714443) (lf 16040714443)) (lf 3252619) (lf 864776898818342940)) (node (node (lf 1417261) (lf 828743704423596040) (lf 1417261) (lf 1417261)) (node (lf 136904298930389) (lf 855780690787549232) (lf 136904298930389) (lf 136904298930389)) (lf 3391797) (lf 954875276826345512)))) (node (node (node (node (lf 1335429) (lf 14630469672) (lf 1335429) (lf 1335429)) (node (lf 3288719399) (lf 1044909887320227848) (lf 3288719399) (lf 3288719399)) (node (lf 6241869909) (lf 8560226103384309628990) (lf 6241869909) (lf 6241869909)) (lf 3506497)) (node (node (lf 1433759) (lf 8043735281518988918842) (lf 1433759) (lf 1433759)) (node (lf 34638576050203) (lf 828752500785184780) (lf 34638576050203) (lf 34638576050203)) (lf 16040927463) (lf 3375485)) (node (node (lf 1269787) (lf 13422805064) (lf 1269787) (lf 1269787)) (node (lf 15638077641) (lf 101165136347158) (lf 15638077641) (lf 15638077641)) (lf 679987) (lf 1008926172627337306)) (node (node (lf 55528357437477) (lf 1032278) (lf 55528357437477) (lf 55528357437477)) (node (lf 1728595) (lf 8560054952304818077732) (lf 1728595) (lf 1728595)) (lf 3293455) (lf 981870486714236956))) (node (node (node (lf 9463472261) (lf 8412553061706957799468) (lf 9463472261) (lf 9463472261)) (node (lf 12819226791) (lf 6494019600652427411464) (lf 12819226791) (lf 12819226791)) (node (lf 69825364418639) (lf 8781695128555888640080) (lf 69825364418639) (lf 69825364418639)) (lf 3424597)) (node (node (lf 11879456909) (lf 12483117114) (lf 11879456909) (lf 11879456909)) (node (lf 105565599924380) (lf 7674521155976508391444) (lf 105565599924380) (lf 105565599924380)) (lf 66527500738633) (lf 954848892238331932)) (node (node (lf 18143888187405) (lf 123158993305676) (lf 18143888187405) (lf 18143888187405)) (node (lf 120410282221763) (lf 8560226081394077073430) (lf 120410282221763) (lf 120410282221763)) (lf 2040055) (lf 85767678656540)) (node (node (lf 10847144907794660253702) (lf 15033253984) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 12544200348022960848916) (lf 8560262117887677497380) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 3440925) (lf 1008892086894460956))) (node (node (node (lf 13422952585) (lf 918828890439909420) (lf 13422952585) (lf 13422952585)) (node (lf 1466419) (lf 1044909887320522760) (lf 1466419) (lf 1466419)) (lf 15101313240) (lf 3391845)) (node (node (lf 12013756563) (lf 981890277923536960) (lf 12013756563) (lf 12013756563)) (node (lf 1663171) (lf 7010501419716539875348) (lf 1663171) (lf 1663171)) (lf 61030076604459) (lf 11543085067)) (node (node (lf 4228112407) (lf 116555346788436) (lf 4228112407) (lf 4228112407)) (node (lf 5436465227) (lf 909817289648668704) (lf 5436465227) (lf 5436465227)) (lf 1007723) (lf 7084387479601361141788)) (node (node (lf 10920940892388331913224) (lf 1032298) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 6510288983) (lf 7969849215037097885734) (lf 6510288983) (lf 6510288983)) (lf 3260715) (lf 94566456066088))) (node (node (node (lf 112711552868493) (lf 1116987273641803820) (lf 112711552868493) (lf 112711552868493)) (node (lf 12819308695) (lf 6272559594774731063308) (lf 12819308695) (lf 12819308695)) (lf 59930430971941) (lf 3342703)) (node (node (lf 10256777031044682629126) (lf 8043699260418551283784) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 15436677314) (lf 1071957876316946452) (lf 15436677314) (lf 15436677314)) (lf 110621361574202983892762670) (lf 981890281211904064)) (node (node (lf 1335331) (lf 119853881704534) (lf 1335331) (lf 1335331)) (node (lf 1712209) (lf 1044939574134423584) (lf 1712209) (lf 1712209)) (lf 3449251) (lf 109961632350236)) (node (node (lf 26941055082509) (lf 6051207670890045292552) (lf 26941055082509) (lf 26941055082509)) (node (lf 136354476007636) (lf 8560226095687728234544) (lf 136354476007636) (lf 136354476007636)) (lf 3522869) (lf 1026932871938015272)))) (node (node (node (node (lf 1597579) (lf 1117015860944044072) (lf 1597579) (lf 1597579)) (node (lf 4228243499) (lf 6493992579054663139336) (lf 4228243499) (lf 4228243499)) (node (lf 6510321741) (lf 1044946171204288580) (lf 6510321741) (lf 6510321741)) (lf 3227973)) (node (node (lf 1187857) (lf 981886979388653626) (lf 1187857) (lf 1187857)) (node (lf 11585104751532957843482) (lf 8560054939110678544396) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 16040911075) (lf 3473789)) (node (node (lf 85232590957989897410068490) (lf 954875279644983372) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 15638012041) (lf 7674584207470803320854) (lf 15638012041) (lf 15638012041)) (lf 2023603) (lf 1117015860944044039)) (node (node (lf 88255274378863047984037892) (lf 9150593986731289870426) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14698586323) (lf 8560081973902582349860) (lf 14698586323) (lf 14698586323)) (lf 3408153) (lf 10469687324))) (node (node (node (lf 11074117765) (lf 837764097147093036) (lf 11074117765) (lf 11074117765)) (node (lf 35737416622125) (lf 8560081958509419560968) (lf 35737416622125) (lf 35737416622125)) (lf 123160269373598) (lf 3359067)) (node (node (lf 14027202705) (lf 1116994970625966138) (lf 14027202705) (lf 14027202705)) (node (lf 11732696719620923834398) (lf 765693303332274196) (lf 11732696719620923834398) (lf 11732696719620923834398)) (lf 13282128667113555558440) (lf 10469212167)) (node (node (lf 10478164980977407000588) (lf 125358016593996) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1679437) (lf 765696601867157530) (lf 1679437) (lf 1679437)) (lf 206716307161192) (lf 1035913683047612444)) (node (node (lf 126455515504802) (lf 1117015861346893920) (lf 126455515504802) (lf 126455515504802)) (node (lf 14295908500) (lf 7674638259462424887334) (lf 14295908500) (lf 14295908500)) (lf 3277089) (lf 126454307012636))) (node (node (node (lf 614411) (lf 1116987273641639980) (lf 614411) (lf 614411)) (node (lf 1532083) (lf 8191291192222633558024) (lf 1532083) (lf 1532083)) (lf 6913040483) (lf 3408231)) (node (node (lf 237589) (lf 119859653066816) (lf 237589) (lf 237589)) (node (lf 15235375299) (lf 7010510426915794632724) (lf 15235375299) (lf 15235375299)) (lf 109412288176132714901618730) (lf 864793392365174842)) (node (node (lf 14966579355) (lf 119860995244116) (lf 14966579355) (lf 14966579355)) (node (lf 7449731147) (lf 792724797103849504) (lf 7449731147) (lf 7449731147)) (lf 1007709) (lf 8264979100320919928860)) (node (node (lf 90067113590792198824411146) (lf 693635714730115092) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 66526963769429) (lf 828759099868315690) (lf 66526963769429) (lf 66526963769429)) (lf 3457325) (lf 105558888153128))) (node (node (node (lf 6346382602072256233604) (lf 1116987274044571692) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12013854871) (lf 666609715228344332) (lf 12013854871) (lf 12013854871)) (lf 13134568226422340206628) (lf 3424627)) (node (node (lf 1543675913) (lf 116561655005256) (lf 1543675913) (lf 1543675913)) (node (lf 48933703852101) (lf 8560145015501272629268) (lf 48933703852101) (lf 48933703852101)) (lf 16040706222) (lf 981896878281670732)) (node (node (lf 11208532131) (lf 1026943867054456918) (lf 11208532131) (lf 11208532131)) (node (lf 12396644407632502292496) (lf 999913472794427424) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 3227913) (lf 8486421093999130017820)) (node (node (lf 11068262641749675245580) (lf 7674521149379438624776) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 52232909840411) (lf 972881985465417790) (lf 52232909840411) (lf 52232909840411)) (lf 3473723) (lf 1008922871206674472))))) (node (node (node (node (node (lf 286725) (lf 123151745466408) (lf 286725) (lf 286725)) (node (lf 97318390292621) (lf 8559982879317617229832) (lf 97318390292621) (lf 97318390292621)) (node (lf 122610245066907) (lf 972891881070067792) (lf 122610245066907) (lf 122610245066907)) (lf 3244351)) (node (node (lf 1187979) (lf 8043699252721969889338) (lf 1187979) (lf 1187979)) (node (lf 1107989974287270038) (lf 8559955859918876213260) (lf 1107989974287270038) (lf 1107989974287270038)) (lf 127558718603428) (lf 3424633)) (node (node (lf 5972959253) (lf 119860189937736) (lf 5972959253) (lf 5972959253)) (node (lf 57729259970569) (lf 8191291198819703324692) (lf 57729259970569) (lf 57729259970569)) (lf 974931) (lf 14228217940)) (node (node (lf 12013854883) (lf 15301640278) (lf 12013854883) (lf 12013854883)) (node (lf 123709085556937) (lf 6494001601647080685604) (lf 123709085556937) (lf 123709085556937)) (lf 3260685) (lf 8043735265026314502172))) (node (node (node (lf 1089541) (lf 15435874344) (lf 1089541) (lf 1089541)) (node (lf 11879702699) (lf 8560027915313891016712) (lf 11879702699) (lf 11879702699)) (node (lf 105180088500219139439820828) (lf 1044957166320730180) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (lf 3178833)) (node (node (lf 2214731785) (lf 981886980462428218) (lf 2214731785) (lf 2214731785)) (node (lf 855786745484361882) (lf 7969849200743446724620) (lf 855786745484361882) (lf 855786745484361882)) (lf 9076870068535266394278) (lf 3408255)) (node (node (lf 8043618172539944263818) (lf 112158642454604) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1044953874766045320) (lf 7674638250666331865110) (lf 1044953874766045320) (lf 1044953874766045320)) (lf 8523817079) (lf 16644137080)) (node (node (lf 1026915284114751620) (lf 136354072559706) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1744981) (lf 855774093717782564) (lf 1744981) (lf 1744981)) (lf 3195163) (lf 981870487788011548))) (node (node (node (lf 1122313) (lf 900814489246040108) (lf 1122313) (lf 1122313)) (node (lf 11215841098488869093392) (lf 1044936277747367944) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 53332287299617) (lf 3318163)) (node (node (lf 10134659219) (lf 7822338327135587500096) (lf 10134659219) (lf 10134659219)) (node (lf 35738356162593) (lf 936830091722489876) (lf 35738356162593) (lf 35738356162593)) (lf 136904835899593) (lf 327691)) (node (node (lf 2214846491) (lf 112158642618444) (lf 2214846491) (lf 2214846491)) (node (lf 51132727140421) (lf 936849887898239002) (lf 51132727140421) (lf 51132727140421)) (lf 136904835801273) (lf 7822194192156302082076)) (node (node (lf 57727649128487) (lf 136354743648356) (lf 57727649128487) (lf 57727649128487)) (node (lf 1777753) (lf 909828290939273254) (lf 1777753) (lf 1777753)) (lf 3260711) (lf 10470015004))) (node (node (node (lf 1155085) (lf 1008900882987483180) (lf 1155085) (lf 1155085)) (node (lf 20669939748) (lf 8560289124092278980616) (lf 20669939748) (lf 20669939748)) (lf 15369789635) (lf 3359083)) (node (node (lf 117108525670533) (lf 125357211287616) (lf 117108525670533) (lf 117108525670533)) (node (lf 55531042054213) (lf 7010555462912068419604) (lf 55531042054213) (lf 55531042054213)) (lf 7315693613) (lf 1008908580441292858)) (node (node (lf 2214830097) (lf 126458065109076) (lf 2214830097) (lf 2214830097)) (node (lf 16040730831) (lf 936845484885409824) (lf 16040730831) (lf 16040730831)) (lf 14093884496544902529086) (lf 8412580074508629049372)) (node (node (lf 837765199746654346) (lf 6493884492663606050824) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 8120967257) (lf 999900284157935664) (lf 8120967257) (lf 8120967257)) (lf 3309873) (lf 954873077803057192)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8456421416) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 792728653582860428) (lf 101164196823048) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 122060489179290) (lf 1044939574134472766) (lf 122060489179290) (lf 122060489179290)) (lf 3375425)) (node (node (lf 1302667) (lf 112162668904506) (lf 1302667) (lf 1302667)) (node (lf 16711688377) (lf 828747003226963980) (lf 16711688377) (lf 16711688377)) (lf 61029942616103) (lf 3539321)) (node (node (lf 1261056275651919880) (lf 126457259802696) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 57730333745161) (lf 8781623037976501747732) (lf 57730333745161) (lf 57730333745161)) (lf 1007667) (lf 704523)) (node (node (lf 1351717) (lf 868438) (lf 1351717) (lf 1351717)) (node (lf 941365585509941392) (lf 7969741127546529169444) (lf 941365585509941392) (lf 941365585509941392)) (lf 3211535) (lf 954848890023739420))) (node (node (node (lf 2483134469) (lf 1032232) (lf 2483134469) (lf 2483134469)) (node (lf 11745452199) (lf 7674593206973476683784) (lf 11745452199) (lf 11745452199)) (node (lf 69825498701911) (lf 8781695125257353756746) (lf 69825498701911) (lf 69825498701911)) (lf 3293521)) (node (node (lf 5436088337) (lf 125356808634426) (lf 5436088337) (lf 5436088337)) (node (lf 1581229) (lf 6493929535256949604372) (lf 1581229) (lf 1581229)) (lf 66527500755017) (lf 837755301926486044)) (node (node (lf 18143888236565) (lf 8412724216084984234060) (lf 18143888236565) (lf 18143888236565)) (node (lf 99740291179273090748661770) (lf 7674701301061115166742) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 8523800663) (lf 837755296490520604)) (node (node (lf 1368103) (lf 9150612004428334268512) (lf 1368103) (lf 1368103)) (node (lf 12544200349672429731908) (lf 7969930278730879074340) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 3326235) (lf 1008892085552283676))) (node (node (node (lf 9664798852) (lf 918828889097732140) (lf 9664798852) (lf 9664798852)) (node (lf 864788446912544912) (lf 936823494653018120) (lf 864788446912544912) (lf 864788446912544912)) (lf 123710025179345) (lf 3490145)) (node (node (lf 10403111059) (lf 954868679890862144) (lf 10403111059) (lf 10403111059)) (node (lf 106115624272048) (lf 6272631656766815633428) (lf 106115624272048) (lf 106115624272048)) (lf 61030211084331) (lf 94563771711499)) (node (node (lf 2080595991) (lf 981901273039814740) (lf 2080595991) (lf 2080595991)) (node (lf 13758972044) (lf 747687700647411744) (lf 13758972044) (lf 13758972044)) (lf 1121531562716496056) (lf 94568469331996)) (node (node (lf 57727112224777) (lf 15436071014) (lf 57727112224777) (lf 57727112224777)) (node (lf 5973401685) (lf 1044936279760633894) (lf 5973401685) (lf 5973401685)) (lf 3457321) (lf 1026915279751708712))) (node (node (node (lf 81000834017446539126980612) (lf 1026915281496997932) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12416606375) (lf 666609712812425228) (lf 12416606375) (lf 12416606375)) (lf 1035953273856082082) (lf 3162479)) (node (node (lf 954848892909928580) (lf 105561572851776) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 15503843529) (lf 936849887495585812) (lf 15503843529) (lf 15503843529)) (lf 13503584176538450182190) (lf 1116994971498381370)) (node (node (lf 4362346513) (lf 14228111444) (lf 4362346513) (lf 4362346513)) (node (lf 1827023) (lf 122058139484192) (lf 1827023) (lf 1827023)) (lf 3318163) (lf 7527172387765978988572)) (node (node (lf 26941055131685) (lf 7674512142180183867400) (lf 26941055131685) (lf 26941055131685)) (node (lf 136903762026697) (lf 7969849220534656024624) (lf 136903762026697) (lf 136903762026697)) (lf 3424565) (lf 112155958018088)))) (node (node (node (node (lf 1597573) (lf 1026943867054456872) (lf 1597573) (lf 1597573)) (node (lf 4228259887) (lf 1071931485487104008) (lf 4228259887) (lf 4228259887)) (node (lf 6241869901) (lf 8560262132181328658494) (lf 6241869901) (lf 6241869901)) (lf 3522881)) (node (node (lf 1695903) (lf 8486457139288823463994) (lf 1695903) (lf 1695903)) (node (lf 32439015923739) (lf 8560027917512914272268) (lf 32439015923739) (lf 32439015923739)) (lf 131407277777063) (lf 3391869)) (node (node (lf 50031738724379) (lf 8486457149184428113996) (lf 50031738724379) (lf 50031738724379)) (node (lf 14027399305) (lf 936831191234117654) (lf 14027399305) (lf 14027399305)) (lf 13651140118577370775602) (lf 14630469643)) (node (node (lf 6778331173) (lf 136347898544214) (lf 6778331173) (lf 6778331173)) (node (lf 5839167571) (lf 828759099465662500) (lf 5839167571) (lf 5839167571)) (lf 3326223) (lf 1008892084881113116))) (node (node (node (lf 10000343173) (lf 837764095804915756) (lf 10000343173) (lf 10000343173)) (node (lf 16040452263) (lf 828759097586614280) (lf 16040452263) (lf 16040452263)) (lf 123710025195727) (lf 3490133)) (node (node (lf 14026940557) (lf 102263037968442) (lf 14026940557) (lf 14026940557)) (node (lf 1564735) (lf 6272586620770541846548) (lf 1564735) (lf 1564735)) (lf 66527500738601) (lf 85771235803164)) (node (node (lf 51129505521677) (lf 9150593979034708475980) (lf 51129505521677) (lf 51129505521677)) (node (lf 8043708269824413548682) (lf 8781623039076013375510) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 2023655) (lf 981870486713860124)) (node (node (lf 10847144907794593103878) (lf 1117015860944126048) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 119311307530389) (lf 8781695104366632828964) (lf 119311307530389) (lf 119311307530389)) (lf 3490077) (lf 125354795368476))) (node (node (node (lf 106507) (lf 116559775957036) (lf 106507) (lf 106507)) (node (lf 483379) (lf 7674755336560062316552) (lf 483379) (lf 483379)) (lf 15101313232) (lf 3424613)) (node (node (lf 14161240211) (lf 12885606464) (lf 14161240211) (lf 14161240211)) (node (lf 1728707) (lf 7674584206371291693076) (lf 1728707) (lf 1728707)) (lf 109412288176133265261609034) (lf 11543863340)) (node (node (lf 6375596055) (lf 14227783764) (lf 6375596055) (lf 6375596055)) (node (lf 6376005711) (lf 936838887815544864) (lf 6376005711) (lf 6376005711)) (lf 1007707) (lf 7527109337371195686940)) (node (node (lf 1400875) (lf 136347898544234) (lf 1400875) (lf 1400875)) (node (lf 66526426882121) (lf 8560145025396877279270) (lf 66526426882121) (lf 66526426882121)) (lf 3309867) (lf 102261695397928))) (node (node (node (lf 112710479093893) (lf 94566456573996) (lf 112710479093893) (lf 112710479093893)) (node (lf 12416508055) (lf 6493920523659648335884) (lf 12416508055) (lf 12416508055)) (lf 57731139018789) (lf 3482023)) (node (node (lf 10671546515) (lf 8412634141893413404744) (lf 10671546515) (lf 10671546515)) (node (lf 15436726472) (lf 855765297624760340) (lf 15436726472) (lf 15436726472)) (lf 16040902862) (lf 12885426187)) (node (node (lf 2617548835) (lf 14630469718) (lf 2617548835) (lf 2617548835)) (node (lf 53331750395977) (lf 118753161936928) (lf 53331750395977) (lf 53331750395977)) (lf 3514795) (lf 918820091662532636)) (node (node (lf 59926672416805) (lf 6124994647185017716744) (lf 59926672416805) (lf 59926672416805)) (node (lf 136354006204616) (lf 8781623053369664536624) (lf 136354006204616) (lf 136354006204616)) (lf 3359035) (lf 13690830888)))) (node (node (node (node (lf 1335443) (lf 1035953265466703912) (lf 1335443) (lf 1335443)) (node (lf 7449468971) (lf 828752500516749320) (lf 7449468971) (lf 7449468971)) (node (lf 6510321693) (lf 972891874627551300) (lf 6510321693) (lf 6510321693)) (lf 3408201)) (node (node (lf 1140957193) (lf 12482953274) (lf 1140957193) (lf 1140957193)) (node (lf 11585104749883086422042) (lf 828759097855049740) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 15504007335) (lf 3506557)) (node (node (lf 120407060603027) (lf 981896874993303628) (lf 120407060603027) (lf 120407060603027)) (node (lf 128107668971721) (lf 7969732112650693017622) (lf 128107668971721) (lf 128107668971721)) (lf 1859795) (lf 15301640203)) (node (node (lf 125905692565667) (lf 125358956118106) (lf 125905692565667) (lf 125905692565667)) (node (lf 14295916739) (lf 8781442902787499622436) (lf 14295916739) (lf 14295916739)) (lf 3424537) (lf 1116978477548617756))) (node (node (node (lf 11074183301) (lf 8043645201829859950636) (lf 11074183301) (lf 11074183301)) (node (lf 35737416622121) (lf 8781442887394336833544) (lf 35737416622121) (lf 35737416622121)) (lf 123160269275294) (lf 3391835)) (node (node (lf 936845489248239752) (lf 7527172407557188288576) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 11732696719070832476190) (lf 792714901499150356) (lf 11732696719070832476190) (lf 11732696719070832476190)) (lf 13282196222757367775272) (lf 10469212171)) (node (node (lf 10478164982626875768844) (lf 1026932873683042380) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 44535388921925) (lf 101165404782618) (lf 44535388921925) (lf 44535388921925)) (lf 206716307161176) (lf 85769020833820)) (node (node (lf 26940786663461) (lf 126459138850916) (lf 26940786663461) (lf 26940786663461)) (node (lf 14497259668) (lf 7969786164642314584102) (lf 14497259668) (lf 14497259668)) (lf 3227941) (lf 10469851164))) (node (node (node (lf 1155211) (lf 119858310889516) (lf 1155211) (lf 1155211)) (node (lf 1466531) (lf 8560226073697495678984) (lf 1466531) (lf 1466531)) (lf 7181475939) (lf 3457383)) (node (node (lf 5704491029) (lf 8412724209487914467392) (lf 5704491029) (lf 5704491029)) (node (lf 55530236715075) (lf 7674593213570546450452) (lf 55530236715075) (lf 55530236715075)) (lf 7315742821) (lf 954865381221548043)) (node (node (lf 12819095703) (lf 8486511196778003169364) (lf 12819095703) (lf 12819095703)) (node (lf 7449862223) (lf 101166210138144) (lf 7449862223) (lf 7449862223)) (lf 893021) (lf 8412553052910864777244)) (node (node (lf 90068884478223274941366282) (lf 81372115107860) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6510288981) (lf 8560081977201117233194) (lf 6510288981) (lf 6510288981)) (lf 3178801) (lf 981890277923356712))) (node (node (node (lf 253969) (lf 7527136375461634375738) (lf 253969) (lf 253969)) (node (lf 12819161239) (lf 7453151215494289850380) (lf 12819161239) (lf 12819161239)) (lf 13134550210374361710628) (lf 3539315)) (node (node (lf 2214780937) (lf 9150539933640156676168) (lf 2214780937) (lf 2214780937)) (node (lf 57729796874309) (lf 936830091722784788) (lf 57729796874309) (lf 57729796874309)) (lf 131407076245678) (lf 1008918476045942860)) (node (node (lf 11476967587) (lf 1035951066443415638) (lf 11476967587) (lf 11476967587)) (node (lf 12396644407632502259728) (lf 1044949469739221024) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3293449) (lf 918820093004709916)) (node (node (lf 11068532859376786292772) (lf 8781325793804024987656) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 104576584825608357357961290) (lf 111063023042628) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3506491) (lf 1026937269984591912))))) (node (node (node (node (node (lf 155659) (lf 125351037157416) (lf 155659) (lf 155659)) (node (lf 11611234469) (lf 738665108095631368) (lf 11611234469) (lf 11611234469)) (node (lf 122610245001371) (lf 999913478834339920) (lf 122610245001371) (lf 122610245001371)) (lf 3277119)) (node (node (lf 1302673) (lf 8265060181606887161914) (lf 1302673) (lf 1302673)) (node (lf 1107986675349635222) (lf 8781316788803793485836) (lf 1107986675349635222) (lf 1107986675349635222)) (lf 15369781412) (lf 3449251)) (node (node (lf 5972860937) (lf 123158724870216) (lf 5972860937) (lf 5972860937)) (node (lf 57730333810761) (lf 8560226080294565445652) (lf 57730333810761) (lf 57730333810761)) (lf 974899) (lf 116556688949255)) (node (node (lf 15235080355) (lf 125352782102614) (lf 15235080355) (lf 15235080355)) (node (lf 114912724066449) (lf 828753601907441700) (lf 114912724066449) (lf 114912724066449)) (lf 3293453) (lf 8265096193911231774748))) (node (node (node (lf 872488965) (lf 868392) (lf 872488965) (lf 872488965)) (node (lf 11879702695) (lf 8781388844198808289288) (lf 11879702695) (lf 11879702695)) (node (lf 1826911) (lf 1071984262045827140) (lf 1826911) (lf 1826911)) (lf 3211601)) (node (node (lf 3288473609) (lf 119859250413626) (lf 3288473609) (lf 3288473609)) (node (lf 1581243) (lf 8560145011103226118156) (lf 1581243) (lf 1581243)) (lf 1908841) (lf 3441023)) (node (node (lf 8043618171440365453450) (lf 8265123241897275113548) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1663051) (lf 7969786155846221561878) (lf 1663051) (lf 1663051)) (lf 8121147495) (lf 1032203)) (node (node (lf 125355399856260) (lf 14630764634) (lf 125355399856260) (lf 125355399856260)) (node (lf 51132995624981) (lf 7969849213937586257956) (lf 51132995624981) (lf 51132995624981)) (lf 3244315) (lf 119857237147676))) (node (node (node (lf 4899086345) (lf 109962706092076) (lf 4899086345) (lf 4899086345)) (node (lf 11215908654132681310224) (lf 1071957875511640072) (lf 11215908654132681310224) (lf 11215908654132681310224)) (lf 12986944728738600517712) (lf 3375457)) (node (node (lf 10403094675) (lf 8412634137495366893632) (lf 10403094675) (lf 10403094675)) (node (lf 175926223028272) (lf 972858889278324756) (lf 175926223028272) (lf 175926223028272)) (lf 128108541542600) (lf 136348770959400)) (node (node (lf 2214846487) (lf 136353133035596) (lf 2214846487) (lf 2214846487)) (node (lf 44535388872717) (lf 936833390257668122) (lf 44535388872717) (lf 44535388872717)) (lf 136905708339416) (lf 8043555121041219354652)) (node (node (lf 57727112241161) (lf 15301853284) (lf 57727112241161) (lf 57727112241161)) (node (lf 53332287348821) (lf 936849888703545382) (lf 53332287348821) (lf 53332287348821)) (lf 3309863) (lf 864785690750451752))) (node (node (node (lf 42334217805837) (lf 1026915280154820652) (lf 42334217805837) (lf 42334217805837)) (node (lf 20669939732) (lf 8781695088973470040072) (lf 20669939732) (lf 20669939732)) (lf 15369789603) (lf 3391851)) (node (node (lf 85771907383428) (lf 1026926276613275712) (lf 85771907383428) (lf 85771907383428)) (node (lf 55531042086981) (lf 7674638249566820237332) (lf 55531042086981) (lf 55531042086981)) (lf 7315497005) (lf 102263910383674)) (node (node (lf 4362346525) (lf 14227947604) (lf 4362346525) (lf 4362346525)) (node (lf 1695947) (lf 999895880608120864) (lf 1695947) (lf 1695947)) (lf 14093884496544902398014) (lf 864776897476165660)) (node (node (lf 837764100167843978) (lf 666607513789169672) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 8120901705) (lf 1044936280431722544) (lf 8120901705) (lf 8120901705)) (lf 3326257) (lf 1026930672914726952)))) (node (node (node (node (lf 1138821) (lf 1008926169741606952) (lf 1138821) (lf 1138821)) (node (lf 1433647) (lf 936823494652723208) (lf 1433647) (lf 1433647)) (node (lf 120410617757850) (lf 1071961172301348926) (lf 120410617757850) (lf 120410617757850)) (lf 3408193)) (node (node (lf 1433739) (lf 9150503897146556252218) (lf 1433739) (lf 1433739)) (node (lf 16644571321) (lf 765688905285763084) (lf 16644571321) (lf 16644571321)) (lf 13208400242012188368994) (lf 3187075)) (node (node (lf 1261056276323024904) (lf 13422641224) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 99135754527527676485861384) (lf 738672804677025814) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 811091) (lf 1138774)) (node (node (lf 6778298403) (lf 8456585302) (lf 6778298403) (lf 6778298403)) (node (lf 1008921229322158224) (lf 8560036937906308562980) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3244303) (lf 116558702215196))) (node (node (node (lf 4630618117) (lf 136347898544168) (lf 4630618117) (lf 4630618117)) (node (lf 12819226795) (lf 7969741112153366380552) (lf 12819226795) (lf 12819226795)) (node (lf 52232909938767) (lf 8560262142076933308496) (lf 52232909938767) (lf 52232909938767)) (lf 3342673)) (node (node (lf 5436219409) (lf 1026922978078392378) (lf 5436219409) (lf 5436219409)) (node (lf 1581213) (lf 828744804740546580) (lf 1581213) (lf 1581213)) (lf 66527500754985) (lf 954848888546885639)) (node (node (lf 18143888236557) (lf 8486511192379956658252) (lf 18143888236557) (lf 18143888236557)) (node (lf 99740291233317385788735498) (lf 7969849206241004863510) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 7986798679) (lf 918820090991149084)) (node (node (lf 10846892702916925472774) (lf 126458870415456) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 12544200349672429731860) (lf 8560226089090658467876) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 3375389) (lf 123155772080156))) (node (node (node (lf 109960827576452) (lf 112161729380396) (lf 109960827576452) (lf 109960827576452)) (node (lf 105564995960976) (lf 972852292208853000) (lf 105564995960976) (lf 105564995960976)) (lf 123709958062288) (lf 3514795)) (node (node (lf 12013723795) (lf 116561118134336) (lf 12013723795) (lf 12013723795)) (node (lf 1597507) (lf 6493992585651732906004) (lf 1597507) (lf 1597507)) (lf 59930564976683) (lf 981879282806915083)) (node (node (lf 4228112411) (lf 1026937269984608340) (lf 4228112411) (lf 4228112411)) (node (lf 13960323212) (lf 792723697592205344) (lf 13960323212) (lf 13960323212)) (lf 136904768684216) (lf 9150359765465805717532)) (node (node (lf 57727649128457) (lf 1117019159881777254) (lf 57727649128457) (lf 57727649128457)) (node (lf 53332287348809) (lf 1071957877524906022) (lf 53332287348809) (lf 53332287348809)) (lf 3195179) (lf 11543085096))) (node (node (node (lf 81000834017453136398098442) (lf 126455380754476) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 12416606359) (lf 6051198665889813790732) (lf 12416606359) (lf 12416606359)) (lf 1876069) (lf 3285391)) (node (node (lf 116558702747780) (lf 136352327729216) (lf 116558702747780) (lf 116558702747780)) (node (lf 13826064578) (lf 972878684514615316) (lf 13826064578) (lf 13826064578)) (lf 13503516619794991923246) (lf 954868683447631936)) (node (node (lf 6510092321) (lf 1008926169741606998) (lf 6510092321) (lf 6510092321)) (node (lf 1958095) (lf 104458168549408) (lf 1958095) (lf 1958095)) (lf 3326211) (lf 900805693153017884)) (node (node (lf 26941055131661) (lf 7969660047360073564168) (lf 26941055131661) (lf 26941055131661)) (node (lf 136904298930377) (lf 8560145030894435418160) (lf 136904298930377) (lf 136904298930377)) (lf 3473717) (lf 981896874993221672)))) (node (node (node (node (lf 1204363) (lf 1035951066443415592) (lf 1204363) (lf 1204363)) (node (lf 7449485359) (lf 6125057697579801018376) (lf 7449485359) (lf 7449485359)) (node (lf 6241869853) (lf 8560289153779092930622) (lf 6241869853) (lf 6241869853)) (lf 3547567)) (node (node (lf 1695919) (lf 954865382698156090) (lf 1695919) (lf 1695919)) (node (lf 11585104751532957909034) (lf 828753600296828940) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 16577798375) (lf 3416479)) (node (node (lf 85232590831888008332066826) (lf 954875278302806092) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 15638143177) (lf 1071939182068498454) (lf 15638143177) (lf 15638143177)) (lf 2023651) (lf 14630871130)) (node (node (lf 6778363941) (lf 8412724223781565628506) (lf 6778363941) (lf 6778363941)) (node (lf 6107603027) (lf 7674638258362913259556) (lf 6107603027) (lf 6107603027)) (lf 3227927) (lf 1026906483659030556))) (node (node (node (lf 11074084997) (lf 102266124582956) (lf 11074084997) (lf 11074084997)) (node (lf 16040583343) (lf 7674638242969750470664) (lf 16040583343) (lf 16040583343)) (lf 123160269373646) (lf 3539285)) (node (node (lf 11879456905) (lf 136351925076026) (lf 11879456905) (lf 11879456905)) (node (lf 69823350956091) (lf 828747003763834900) (lf 69823350956091) (lf 69823350956091)) (lf 57731139051561) (lf 1008892084880637959)) (node (node (lf 10477894764999764770828) (lf 1008918475173527628) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 927853687049044106) (lf 8560289131788860375062) (lf 927853687049044106) (lf 927853687049044106)) (lf 2039929) (lf 1008892084880736284)) (node (node (lf 15503515811) (lf 136354475212896) (lf 15503515811) (lf 15503515811)) (node (lf 14497259730) (lf 828755801064947750) (lf 14497259730) (lf 14497259730)) (lf 3522845) (lf 9150611967044938924060))) (node (node (node (lf 221195) (lf 1008900880974135340) (lf 221195) (lf 221195)) (node (lf 417827) (lf 8560199052099731406856) (lf 417827) (lf 417827)) (lf 15101264080) (lf 3457381)) (node (node (lf 1220629) (lf 105561572687936) (lf 1220629) (lf 1220629)) (node (lf 1859779) (lf 7969732111551181389844) (lf 1859779) (lf 1859779)) (lf 109412288176133265261609002) (lf 1116987274916986924)) (node (node (lf 10671579287) (lf 1117009263874195540) (lf 10671579287) (lf 10671579287)) (node (lf 7449747535) (lf 972867685371379744) (lf 7449747535) (lf 7449747535)) (lf 1007675) (lf 7822257242551085383708)) (node (node (lf 58827831877675) (lf 16644030584) (lf 58827831877675) (lf 58827831877675)) (node (lf 5973401673) (lf 7969930279830390702118) (lf 5973401673) (lf 5973401673)) (lf 3391789) (lf 12482723880))) (node (node (node (lf 112711552835717) (lf 136350985551916) (lf 112711552835717) (lf 112711552835717)) (node (lf 16577405079) (lf 828743704692031500) (lf 16577405079) (lf 16577405079)) (lf 59930162274341) (lf 3359091)) (node (node (lf 10604437650) (lf 112163608428616) (lf 10604437650) (lf 10604437650)) (node (lf 15436726466) (lf 7674701299961603538964) (lf 15436726466) (lf 15436726466)) (lf 16040902830) (lf 918844280247222279)) (node (node (lf 2885984291) (lf 1117012562409111638) (lf 2885984291) (lf 2885984291)) (node (lf 101553310987325458780586000) (lf 122052099473440) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3383707) (lf 8043699236229295472668)) (node (node (lf 59926672416781) (lf 6493929528659879837704) (lf 59926672416781) (lf 59926672416781)) (node (lf 136354476007624) (lf 8781695110963702595632) (lf 136354476007624) (lf 136354476007624)) (lf 3391803) (lf 1117004865827602472)))) (node (node (node (node (lf 1597587) (lf 15301640232) (lf 1597587) (lf 1597587)) (node (lf 4228243495) (lf 7674584199774221926408) (lf 4228243495) (lf 4228243495)) (node (lf 6241820749) (lf 999913472794427460) (lf 6241820749) (lf 6241820749)) (lf 3162443)) (node (node (lf 2214731789) (lf 1116994970223034426) (lf 2214731789) (lf 2214731789)) (node (lf 12819325099) (lf 8560081960708442816524) (lf 12819325099) (lf 12819325099)) (lf 16577847527) (lf 3539325)) (node (node (lf 120409073868947) (lf 1008918473160179788) (lf 120409073868947) (lf 120409073868947)) (node (lf 119311039013001) (lf 828753600967917590) (lf 119311039013001) (lf 119311039013001)) (lf 1859763) (lf 15435874315)) (node (node (lf 125905692565637) (lf 126458467762266) (lf 125905692565637) (lf 125905692565637)) (node (lf 14295916691) (lf 936849888569327652) (lf 14295916691) (lf 14295916691)) (lf 3490073) (lf 85770363387932))) (node (node (node (lf 73735) (lf 8412580083304722071596) (lf 73735) (lf 73735)) (node (lf 35737416605737) (lf 909828288926007304) (lf 35737416605737) (lf 35737416605737)) (lf 122610177917086) (lf 3440987)) (node (node (lf 1204243) (lf 7822320312737077985344) (lf 1204243) (lf 1204243)) (node (lf 12819325087) (lf 101165002129428) (lf 12819325087) (lf 12819325087)) (lf 136904835916005) (lf 10470121500)) (node (node (lf 86322065875085) (lf 126457528238156) (lf 86322065875085) (lf 86322065875085)) (node (lf 44535388921869) (lf 936833390257373210) (lf 44535388921869) (lf 44535388921869)) (lf 206716307046488) (lf 10469310492)) (node (node (lf 22542605918217) (lf 1035953267077333092) (lf 22542605918217) (lf 22542605918217)) (node (lf 52232775720983) (lf 8560081975002093977638) (lf 52232775720983) (lf 52232775720983)) (lf 3162407) (lf 1116978477548781596))) (node (node (node (lf 1269899) (lf 8412724198492798189612) (lf 1269899) (lf 1269899)) (node (lf 1466515) (lf 8191327221019652587528) (lf 1466515) (lf 1466515)) (lf 6778806339) (lf 3506535)) (node (node (lf 696341) (lf 123158187999296) (lf 696341) (lf 696341)) (node (lf 55530505150531) (lf 7969741118750436147220) (lf 55530505150531) (lf 55530505150531)) (lf 7315742797) (lf 954865384912748602)) (node (node (lf 14966579351) (lf 123159530176596) (lf 14966579351) (lf 14966579351)) (node (lf 14027448523) (lf 936839987327189024) (lf 14027448523) (lf 14027448523)) (lf 208915397443676) (lf 102265050841116)) (node (node (lf 90068884532267569981440010) (lf 5460866824533992112136) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5973385289) (lf 855777392252665898) (lf 5973385289) (lf 5973385289)) (lf 3211569) (lf 1026926274868150312))) (node (node (node (lf 385035) (lf 105565599039546) (lf 385035) (lf 385035)) (node (lf 16577454231) (lf 7674512144379207122956) (lf 16577454231) (lf 16577454231)) (lf 128108474425509) (lf 3252619)) (node (node (lf 5972959255) (lf 1008916274136924232) (lf 5972959255) (lf 5972959255)) (node (lf 44535120437257) (lf 1044916484390289428) (lf 44535120437257) (lf 44535120437257)) (lf 131407076245678) (lf 13691347020)) (node (node (lf 12013838499) (lf 15033172054) (lf 12013838499) (lf 12013838499)) (node (lf 12396644407632368042000) (lf 999917870841004064) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 3178765) (lf 112160655638556)) (node (node (lf 11068532857727317475340) (lf 828747002958528520) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 104576584825608357357961242) (lf 122058139484228) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3522875) (lf 116555346772008))))))
set_option maxRecDepth 524288 in
private def p21283 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6d20d8c043036106ce02181b281e70104079432b80b60caa035c05500d501be02a806e83bf01640ef45638aa2158a14bc557052d0ffe2aa83fe853b155c14e429b8aae0a6a14cc557053115962a885648cdb1a1c33d459d8d0e167232ac6870ca919ae34b867c8baf1a5c2eb45b18d2e16c22b4c67f0ad116f633f85bc8c9f1a3c684461f8d1e19b230bc68f0c3d185630b86148bff185c2ff45f38c2e17ca2dbc6170b6d168630b85a08c9b193c32646418c9e190231ac64f0c6916d632785b48ccb19d4335465d8cea197232bc6750cad15be351856e8c171a8c33244258c161092337c60b0ce5198e30586628c5f182c31746458c8a19c2330c6450cc116ee33785ba8c331a4430c455f8d3e157a34ac69d0abd19f634a855e8cef1a6c2af46438d32157a28ac67d0a2915be33b8514884b190c212400d8ade00322b4c5690019159e2a88566992314c464843c980c20f22103c061040d0cd60318334866f018c19b41e980c207a20f0c06103c1078e03081e283cb01840f241e780c2079a03dc05d00f5048e02f81228243017c090412780be049a62dc2d318b5314e01b8c52993b07fc2edc5ef0cea176a303c21501560b14121442f886210bc30346098c8a18222e1c21f0086053c68085c31939181610f814f0526327415e85c38b8619fc30246238c16188a2d1c68f0b4534be02a80a103e600b40344d2d8166093a695c195189134a6043808b087d31a601b8c689a4f00dc027459186de0262041c5910105349606280f6817702ec68e4d2380260132690c099002e03da651c0331945344e1b78d129a3f02ec2c546218d2218822c5c061044a0262002c03f0106162c3478579009600140d54d1d86c6026219cc0630671346e412882709d620b268cc2270131345e17f83769a2b022c04b824a9a2708d427d4d1186c610fa687c46f03493436013806c9a17022c127458f8106163c2bd804a8b2b1654041432f89a60cba303c0830b2219bc30382bc9a13162c0414d0785260af2682c09509160bda0d5c1ab036119e634b86790a29340e15a828a9a030a4c15c4cff858a091a67ec4a109fd33ee337860699f3031467bc0f702ba0a0a67ac0c519e7057c07b461b8cfe186a659ccb3010533c60be81a08b1b16340414cef99ae0b2a676ccc90a4a33862f98ce10a7932fe01e8cbe99d714dc14741db8526076a674c229058133760498cdc99cf01640ed4ce5847e0b2a671c2b7058d338630b868c99bf1a942fbc6970bed3376043824e99b700d46344cd9812603da2eac62f0c1616222c3c5d50c8a161a66bc6850c2115c62b8862e99ab14ec669c55f0d061a5c34a45cd8cea1732668c0871951333e1cb83e1082632322bac5750c693336292853a8c7b1a5c31e46858d0e1a122c9c593010518c634b86309997095413345678a5a10b42b34cc984aa0992350c6a30d42321a663c31b009d32c60588cb0998b08dc27d4cbf82f60682652c255197d173e0ee8083194a173a633c03718cd330e33f85c28af719fc2bd4cc1806a0c6402845e58082020c2f280f2997f099463882988beb1a8c2fa4cbd84ca32ee642853a8bbf173c2ef82448b031a442c04cb9993609122bbc5770acd15ae041858f0ad6170c0d94cb78b8232d634885ce995b010c6564cb38b161a3c2bf4cb180ba00cc03d4571810615c42ca4caf8b1e020a656c179036132ae03482430b02177e34885de995300d402645978cfe165a2f2c5970cfe163a2b6c56d0bc916a633785a8994306544bd45bf994216fa653c68f0b7d169634885a4994b1a442c6412580be0492651c0b1009916662cc866f0b893286347857898b3018c62c45c78ada171a64fc6a50ccf1a5c33341ab8b8e020c2b685928347068c00981aa993b05e40d74c9b81061774347858a993308cc64bc17b0375325600a8021034115de35085770d271a4c2af412980be04a232cc6810aee19642474c438a4a310a649c095058131c663885f4830b06140c3852299230fb4647c4c30a8d32361d786350a7a15d62ba868a991710740b4844880e301c41a74c89822a04e2643c52518e931b663685f4990b1a0c2f5c6970bd515ce34285730c220b1a641c1610582320604b843c98ff14cc146854a98fb19342ba8613059131ee0bf802298f305bc1644c778c621a5c3244c758aa2159a2f6c5ed059215cc3084c738d4231c635185e898df099c0c0c55f030217b233dc67b0a2918ce34386328b3f15d42cf463b8d4618ea636c6a30d0118e6351863898d716cc325c6870bd911b600e801f08d90f2611781e087231a14343864a87170e2c0458390875b0f241ca83ac840f05f410381e098d302dc0264c6786460142632c06306ce0b4c19c4c6381ce00740d34c61848a16fc34785dc8c031a3c3004c5f8922125c2914c5d8abe19540c0c6870d3105fe0bf81810a45316e1b382ee98b30da419c4c578a8e14c417b454d8a62153262ac321009d314e05b804e89fb08ac27e443b80c60d9c19a44378876025421b4c5186c20c541784c4f86c20c541774c4d882a155419484df07fa312e2af863b0d461a4a624c53b08f6311e34186538d2e194a622c55f0bb619d434d4c438a761594620c681187f1a8c3504c3d8a520f6429e4c3b9876257c1e5897e98770f441ed895498730e741cf8022986f141c1324c3588221554214839907f9) (q (ReplayFast.packedGroup 6 0x341a631c1c518c5378e0168e2e9b9b10646f94daf882636ba0a8c1511bc5334626e8dcc8cff028c6684401873210020edc21b03b50cae055867e813f0d4c195402b8056027a6f5c0cd1bd535fe20c8d7e8ceb02dc663409d813a19d2202c15b0809081e11782069cb3015c02c8d569caf035c1354e5584b60a0a729c0df1b5539461f5854a9c9f0fa46bd4e4d8956064c2728d809c97007400881a69bbb05e46ee4e499c92270427189409c93137c26e893a939f14bc294852d139d1f8e17382e50fc5101606a84049c8f0e6c2054e4582b603ba644c4171911390e235802286570b4419e832a9c83124c6f34e3f80620bf423a82e889ef13dc0c881950e9513de39581970e7113d627a809709ed38f605b8df09c77014c028808b1bab005417745bd8a4e116c6ea853a8337160c2de819a9c73102c19c4e2382ea388a14fc4070245081e14f82069c6f06842434e358c9a184a04fc133013e01aa719c4811c6314741dd4e2f83e601b22b8c46309010dee2b8837a835f05d40d74e2d8be609aa715c5290a7938a629d8c8504cd389e0bc81aa995b08646564e258d423332711c1bd1bdd0e5e209839699c333846654e218a0e099a70fc45d09ba11ea6fdc463090528c66fd8a309c3b132c2648e1b88c6121a70cc5eb04d5385e28985070781385629285629c2701e41a74e11856e321a707c5190a420a2a706c6831c1717ac1324e09832a33226decdbd0a7d17b62f68cca9c0f18c43248e0588321122701c533051a1522700c1bd037e28e26ffcdb504c92c4e28e83b693f303e44fc4aaf962603f40818aae96272afc07d8b128b3306d42cc80f29b0727ec07c89ec8c8f360c3234dfd8c2a1aa26fdc1bd147537e62f582669bef03f40818ab29beb070c0df8b949be7037c6bf4df18646014a6f7c213035537b60f482a903c537ae0ab80f69bd305d411081b09bb70edc0754c43988618a2019c0331bb5379e1b782f09bcb022c04484fe880b10140944de387f6046a6f0c04102aa164a6efc2db0a45377610c81b49bb702c40274dd9807a121a6ebc60b0bd13756341865308f11a7e34f83249ba700d40284dd187da0eda6e7c51104d137361728dcb88ba11e2282c5050a0e369a6e4c5250a7135f620c8d7c9b87118c6e14dc78a6215222dfc5bf0095371621080dd1b55370e2608480953307cc54c4dc180c6017c2064dbf870a115a55bcabf156e04bc53b4dbd8d0617ac6654dbb99c2099a6dcc3e9076d36de23d8db58cae17ba0c0c181199136ce3418db18bd63322547c45d08f52a2e0308a8b151e04bc0988aba951f2a2c02e806114e604b454743fd86520ff26d7c3dd072f0e5c1d74da180c6017c6d04dad81b6037c3594dab872a0f341d74da98836190a6d3c3af1b4b099c6d1c5f30c6d36861cd840e9b3f003c00c81a0967719942fd4ab58cee195c23c4a8b80ba018402f8a8b167604cc55a4d9d8aae19aa6cdc25518dd359e2ba83ae8497023c042824a8ffb359c321422d845a060c0dd47e58ffa1fac17187e49b3317ac33581f904d5062e2fa8296831306240c585229b2f14ac2b24d9586de0bd2687c1eb1a1d0a562ab82950cf11a863508680988f311c29d4d93867e0cf453d45df89a6177a6c8c3fb0655363e01e80ea9b1b018411780989b17183c1644d8988d2361e29a85229aef025c04581bb0026013a128c3671aed092612880890491361632586109b0730fc2b14d8188b611ea6bfc395078e0eba6bec395078e159c1d786330d4d333e2928cce81df031c09040e981de00440744d7b87360eda6bcc3eb1ae535de16982f09aeb10442244d7387360ee26a9c4dd1aa5100621884009ae30e6c1dd4d6f856e0a6a6b6c42d07a211226b5c51d090117e62fc864b199535a6213840a991b0f2c6464d678c660eba6b2c5250a79358e0b7844a9abb35741334d6181ca0eea6afc46708ca008a6aec5070a79356e1cd84088277038409d4d598abe140429e429d8d2609542fa829c9aaf095414e4d5582fa078a6a9c05b00b2353a6a8ccd30a79353e22e84d89a9b016c1ad864e9a9700440d04d49807a069a6a3c029014e073c182804a9a8b0d9427c449f82ae0334090431f863e014a21cc3f90871126e24d849f0a45350e13782771a830b5c16a85228b7f16fc0d84d3f89160bca336c36105e118fe336863f07f934f600880f69a770e5c1fe4d3986aa193a69bc6711a6b00740734d338822190a698c36d05ed345e109848d09dd34361b682f49a1305746924d0186da0bba67fc255052d33461a3806a98ab02e462a4cab86c20bba652c5450995318e109848d18c206c2621c57b00951a8e01b804c8d3f0d8417b4591846e164234ec3151a4d1a6e11b82c08d3318941bb469782a2193a348c35706f1177e10881ed02ee177c0ee44478d2a1934223468f818a334407b4289814200b40f9868e85030a0428d82888d1f015465541ab808606aa2b5c0430ad515de2a885768c0b010c30241db80b2076a343c0a91a2d19fe10a8cfe865f016c197467d8aa2310a33dc03d18c519d602a8d0c8ce7155c6524671807a0682025c03f0095136e2a984da89b3154c26c44d78aa6135a26ac55309a910062aa840087fb15541fe41af808606ba036c05500d9077602c81dc822f015c08b411b80ae046a034c05500d10cb602d832c8233015c08c41b58086) (ReplayFast.packedGroup 6 0x3db612f8022966f299459b80fd1705337e11a81ba98831494620429b856e31d466f829a9ed707240de8a2a97cf29145f381c317993da629082829ecf0adc14b4f6581be2b1a7b1cbb91bea28d27b0c91306ea25227afc0c90196148a7aec0df078d3d6e12f8282918323045dc81c714693d6666482b718e13d566d98ccc9c2b14a4492480d8a5220324c5c3a308152336293898a918307140e78a2a8d4f1a9c70a48bf917e0f7c46048bf919a0f5c45f4f539eaa3d4a460c3cd11813d5e0cb8db69eab0f2c4ba495387c2254a7a9c3d9129923f647e83df079a240a422c3d907ce21124abc3e112ad254e1ec895292af0f644aa48fd92ae0f5c47e4f518a4a14a44c94eed832e3bb226cc32709b13d3e63283489e9b14641db4f4b88ba13527a4c4b3096a1fa24b4c5510aa625a27a3c4b50fc13d1611f8b989e8737f42b24f418c42189a79fc53107de323a775c3ef1b7d390e775847a88d311a47214d0381e2340a79ec26b01ae0ef2350c5250d413cee2ea83769e7302bc1bc4f378c2e15fa794cf290bd124de48f8431126d39d673a89b89d83065c7604eef8852264a1d7c64318de18cc1d74be59dde138426e88688c8f191c22441ff832e2f940ff4f3588322152799c197032a1f3a6ffc197151f37fc54745a18b421942798cd8504cd353e2f5859a909b0e046a7484b90962132797cd4105ed369606f8da49e5b00e407548ff87be0f3447f4c418a7a31042b24f2b8c1e33921f9c3f30d3d3ade0b78eb70abd3ca631d83fe9e33004c78c4f2786ea23ea758c0df1d613c96045843c8ac719ac352856293ab15442a989d49e470da419b45d182ee15a42e88ce69e430f847624f1f82de0b2a6c3c4631b0d268e2a989a29ab335642f982650a1a141c6a84f0b9e1619aa78ec96709c2215203ac01500ea3a3a78dc23f058d3c6600e80ea9e2f10b421589749e2b03dc1404e37804200542328e3692ef0f4c4bb4f1387b20f9c47f426184c2098c0114d598d1a3562747ce8f06993c461a6838f816a0e3a4a2c94509be1384429494590ea139c4a24f0f93a6138443c4f0d81ae398a779cef309be13844274e2f9c5e0ffa785c9a109c221724a1c9d109c221da439c87309be1384428487390e6139c4a14f09878a0ef2744c3930a263a22783c51d08ce119474983ba9e0b06441324f0389c22182780c393076d3bfe252836f05dd3a2674483ba9dfb05fc0d04efb9c161a925f2cbe50bb1268e2a8855513453be63358e078c1e0b2a2dbc16b0b6e04f21e3c3c71c0d3bde2168c8a9deb07cc1354ef39282139c4384ef1883a106c3be4eef938213944384e639cc614042868dba84fb09f41524eed999a312662486830a22382a775c5071bfd3ba601c807a9dcf035c1e28e719ce214fa772c19504d516de2d985b70c96157c28682669dc736d46c04e5d883a39723e5c197032a1f2a6e7c64b1b9d3b8629a846b0a453b7e0cb81950fa1266e218842b13011ea63d4899b082e1ec23d4c411083a1ea276ec04902213b66292852912f11cd6208873484d33b641344e639aa2190c2838e629db7064440a4ed981ae0eea6dbcdb704d53b5e21187369dab3b5449b84230f653b5620d841d0f013b4e1cd8ed1807a0eea64fc4eb1272327c6cb4ecf84b614cc291495992b2104420b878692b3256420e87848ae715cc29d4c4789ba311c6e54ecd89ca19aa3e3c197032a1f1a764c4211d913b2e06f8e96986f17cc61b4ec9882610643d046558caa1842763c4eb0a56158a762c0df1d053b0e7118a709d5f190c3258eae9d8306543e94ebf88c213ac2474ebd9b6a09aa75dc25b1d7314d41434eb78c2a3392759ceb30d293ad66c2826a9d6718d47294eb19b4a394a668c4b319a1377e16c8dde9c5b38b42af4eaf832e09aa425c4dd109524e623084eb09a9219e2f98268909b219c27284e31099219e43384e71271212e27084df10953ab61ed80e11d05231646284230ec53aae1ed8e838a0a3a0a754c5250a521e7a46bc52911ad321664285389d4f06546c04ea59c5e0eca703c42d1c0e35fa751c25b1b113a861698367066d3a7e26e866a9d3b154c22e84dd18bb317423d4e9b86be0edc1ce839b06713a661af838e9d2f39c429e4e9598720eda749c0e300453a46642853e8aef14b421885769d1f0ce41af834e9d1b05a43b24e1d9c3a122271ace3505953a2e00f801501d53a2606b82669a9f0e1c04c4cef99de14f267fc4dd1a9d0b6e16d833898e331c467f4e878aae366a636c2b7199a31b467f4e679996321466646a79cce1a9a639cc730ac93a160c684869d0714f4740c6831cff17ac3188e5a875f144c1d74e0d831a383429f4e618aa23982710c66b0c861a0c3258e210a7539f60b5813c9cf712fc2b84e798a8a28325f2c64b04d52d865f18b6108862f9273bc4eb121939d627589ae9ce713ac4b24e719c321a0a695c4b51a5539a61ca8e689cdf00540d34c8d872a32321c8c3910a7d355e6ab8c7119911a86350853c89b7118427584da9cdb0adc44e43ad85ca0eb2735c4a509860bba734c0e1191b14a4646419f833e121a733c685199939963e180e112d5398e32582669cc319ac3418ccc8ce70adc3394dc98aa219ac3418dc89cbf368c1354e5d82d604e272dc3af1c5f144c133429d8aae0a72669ccd30a7d16f625485bc9be702bc1234d078436))) (q (ReplayFast.packedGroup 6 0x1c2e78d8d851e091c1627284e310a504c60988ab68e031c04580834314fd1c061a3833d14f91bfe0548c4306f11bf600a82f08df70cf41bc84d3065b189c310832c86f30cf41bc46f18442071c00246ef86de0bda373c8c117cd1b961458f8103451b6e06981208dab28c436d89e50daa28c436d89e514351b8e0dd828a8dbf1f1c3ef46db9462072c0e681c114511b560e28a168d7f05bc71a84488d6b0abc07446b3816e014a356c42108462452267c16b1911093606d8e6283f335ac6dc401980321ab426780190d6609340fc44cf80ba017c06b8141099d09366d08717082a3e4437f41f980321acc6d087170aaa07e42f9868d1aca1ca20fcc08f010a005c0078ccb04d6099c375818d0a0e0a9c154824d05561b546a880e703f23f82359c05d002e003c02f80eb0e0a05041f080df1d061afa356c3d90e1d133e06d86be888f0fa41de41a983521bf420886fa8353105420d8712803710a422340198e4a024400d82f70122006c17784a71c06324400c8f3100ba005c007805f01d605040d48091011a018c02f8f8312b106a602e805f001e005c07581411b5a018c35a81a9099e095435986e513c61b9a0d4c00f002e03ac02e805f028236b435681a904aa1b8c75986de8d5b017402f81410aae276c4ec89dd025e1ab235ac6f10dde369436d44cf80ba017c007801701d605046d682670be217ac2da860f0d66133c37287011b4a1c2a359c6b50d66369435644cf80c605ac5458e5d15860b2426782930dcd278e0b58a8b099e2b0a0d4c05d00be003c00b80eb028236b4637401980320aa436a401983d6023c04284a7055609340f58091011a006c00b800f0032315c648831901da03dc6d68dc30352278c7f08aab1fc707c40f78ace9e63024400d872505de3cfc17b4abb84aa3cc2555c061157603f45554b8582ce036c55e49e5838e073c0e68b8493c7017403089e193c63f8c4f081ed13c93f8e0f781f114353f8602e806114e629bc0f68a74946729bc23a8a7a94330214007804c93c7278c50c81f314653f7e127820c9fbb0fb41de4fdb8aa6137c211866a9be7103c6f984089fb315745c7c4b5171d10d6198843508111d6e20d84230eb53f5e233819d090d3d0e15b8f431ef13b6e12c80d904cd382e20e866a9b970b9c6e5485f9c16144423e47cb8f963b6c42f4ca1994220127eac51104c92efe2728bbe9fa7084c0d84fd182c2114a64dc0af19353f3e29a828a8807064c70f42d985b2100c19c4e9181ae3a427e6c283050e05747b880f69d23332c1e28e909c8b103c7228408977f065c6244b8f832a3122518cb8f146228925c7cb8f038606fc5cd4b8f971e07245df4fc984ae099a776c44302e10a261628215051133160bd8d4898c314942728eec87fb0e641fe4a8d86e23312098cfc902622a32050c1f3014231827e5c0c70196102a7e4c13315193da628c8f689f8f08c40f44fc586c20bd2736c4210cd52cf61f58546964f23547368992952300540274a8d952204b4546413182622cf2254c4a9164e20aa254cfc5103e12a44124fc5895e12d44de4b27938a12ac4e54b1d896e27120cdc02d03e6066c6f145e382e216ec2f149f793ee042407e8b2693ef3f144fb49f393e6042458e4fc581fe28e24f9ca2101fe27ca7e1c17f1a913f0606181169f7f06240f04495830612540dd4fbd87f2048a7ddc3eb18fd3ee619384089f17332c41b4df382b60482556caad1f1627a264dc217193637ca18fc0b9063d3ede01b8481034d120e23184bf09053ed601a80ea9f670d9c16982f691c312346f485c90cc612ea3d9c7b311c205a43b547b382de059c3d94fb18456342c27e44f386ba13ca721c0df1bf1312662485031c853126624853a9f5f0384741c4211d0535d62148d7486f30d4c1bc4fad8866020a7d5c4231cc13ea61f785468b1f00fc2c74e3f867a38fa68ec0b902c23472556c10301fa2ab258ec0fd1639368e6658da31afd3e9e2948ce09f4b035c6b84eab88323aaa7d1cdfd1ef10a6612a82989e970f947cb4ef58aae09542b74ec98bd6155c12a8e890add359e6b385389c6338c42434df3842e37ca683c14f1a0d381e26e8f4a92b33b244ac4dcb89ba372a6f1c0a11bc522a62a888a8916b154445a4d999dea07de2ac81f71b32381a77ac66b0c86183c3258ef505953e8620a86429b4b394c12a8da49f3f00d40274f9d81c2332a7cdcc8918d731ac6654f9984aa3e5e06d8dba9e633cc47bc4f9582d610742244f9393a2137c4a34f9180ba018c1a64f8f88ca12027c6c08f00453e2e08180f913ed3e2628f851705093e1e1cd839f0251273e233819d090523364e788cc9f0b10b42234c73856e31cc6644aaf83ae35ba0fec1d703f927e65578a0d13f227aa6ebcdd709ad262e12a898a9eef06447bb48b58aae154c45a48a98aaa155c4544bdb873a0eea451cbdb11461054443488b89ce13844454bdb8822106c4424b91856e3c6a54ccbdb15322e424c5c2b70531047608e898a9f0710f4206467f83ae0a5a017c02f0cfd3e0628f84809eff05640944d4b803a352a67bccf7050d3df628e84869ef70db41784f79856e0b227bbcf1b1b0a3322199c33306913dd6791840e9ec7139c1004df59ec628746fa8b869e270f947894f73832233227b8c2871edf03442914f6d8112021c1604f6b84ba3db27b1cf6b1ec5) (q (ReplayFast.packedGroup 6 0x127425185228357088411581ab150d08ae1b78221041e33f2110c20f14e2088454384fb14e20864539820f003a07a41108a8706d629f41b88a83045629fc10c8a73043e29e405f8291054629ac1fd81510b5a188c138c09f14f508ae1108a8700060d944ec415f86ae0dcc53e870102be134c168832c84470c4c655420386ae088c6574165800603da0afc2e906e629f4380835306ed003e1b780030456278c00780190cea2a1203fc213015605d40d885c10b8e186403f8a8306aa37840a1c05b0e4901fe1b78d0d18b60bbc2498a7d14f60b3c71f8a8480fb02e4029400b9a0200540058a8518aa005433a8a75092a29b405582d314fa016c53d82d5003e29fc1a5870106a601f4540844505f60ddc37b86270c4a188432789db013e051453c83f914d634347518f7e80fb29b405586f10d3a319c537400b9a020b4c53d800b06961c0453f82fd11ed002e68080b91521001e001820f042e278c53a4005838207145378c5314e9000e00189df000a0be416c4003800a000c53f82ff14f500160018a7f000a0d54541815f14d229b400380fd13bd001e0018a7f000a0d4c53e800715020c6462d4007800629fc00283551506057c53480ff14d900160018a7f05d2080c536800513be002c53c815d14d2001c0018a7f05d209c45388143010e03fc54083191a4e1acc5378e2314e9002e00289df012a021c3518164800f000c53f82e904e229c404a805b00ae01fc53e8a6b05a6055c0ac815b14d229e45418007077e0bbc18c8a80800b29b4002805714d6055c3004005800629fc174820304e229c40a1800b150a071c03e800485d302b453642038916000c53f82e913be29b42b5831b06322a1453d8a81088a13b47d9800314fe09c453880430286024c53e870105a20ddc31486250c36193c71f8219042629bc5398a7502fa080c0f1456b812a0bd2174c48b000629fc1388a710086050c04a85790ad60bc412882cf14fa29ec02d8d9300521f34657858f0c36071c1748a77150a11bc652457984e229c403ec21f00f915ae24587cd04e229c40a18317150a29ec0e380290b1e13b602d8a30800709c4538800313be13b4542857914ea1c4c2b58003062a277a2bcc00313be0c541388a7109da2a140e2856b8006277c0438d2709da2a145198489103d13b600189df06420b66043805280fb01f453c400380062a14005c0950af21f32001c003014a29b2001c27114e2071c16c8143001629f402d84ed00062a1c03e8a79043e15ac2458d9480fb057403e460181fa29a2276c3110f990b6616c8a8306b229f4005c00b0f990b660af807d80fa29a215dc0ab14d909c624f88c11a2629a402080930cc606ec4708535093a29d453b8a87042e29b405584ed02860254138826d14f2148c162832b0bba18046a682bb14fa158416c8a829183344c543800313bd1a8e18c8dd5009d13b627686a30e7701f44ef46a38e76021c24c80f1150a238453a81cb0d4629ba39dc0870126348c0dd41ab84462ada0b2ca8114da03fc5348a7711822a043e689df14da03fc534815714d6015c0a08087009a00dc5378143043e05d45618a851466070462181ab02ca1ce46fd873a98871f344ef8087009a00546824ac38212181c4ef400380061f36540810914d9000e04a8003150a15e653b8545062e0bbc5ed83f4800729b40848a77150215e40018a7100fa1f322bcc35706b629fc53e800b8622316a001c1c70442050c53680a50016000a03ec0fd14d9002600c80991b1a083c119822914e629c453a805902f200240d880a71bde172403e866f0616345c53f84d30af229f255bc27f14f1238653480b7142e014a2ccc315152231422c8ca6f14662382005c30514f5002600c848d0b222a1a003c1530082001c65785e51986002c0da4007800e00242cc4aab83da0912545c0cf1edd28c67d98a7c8e5308e41b980bd142e1ca2514ca7f01720c4453689df02122a0250bca6d063203fc54049e5998e2a124f1c0b70131276e0a482150c9d2766109821914ea347c539495985a6313a48aca77118309d453847cd84ea29a2378c147028a29a46f58a6a8d3b343424584991d85125610782110426085c5398a71092a2a1a331c17b14de348c0c3c187030629cc0c6808b016e29d410681ed09de0c6c54284851466072c3e644ef80420bba054c0a9009502be057837c89db29a424fc27514ed10161b482d884ff09c453b424785a229ea117c0591c4d081e055814b03c906ce0d98a73195a172433784ef09a629f42038c64836708bc151840514da051c534849f04fe0ac47df407d80fa12340e28cad0b9219bc0d984d314fa1a7463241b3856a12340e280190426345c276835706ba0d6c53f8a8314fa091c0bc8a73045e347453689df040e06ca123c2d3091a071410981b1048e313c4ef42478b92198c25e8c870d52185466185e1048e0b24103c5c90cc612f408486a083cb12340e2820700b2015c0048a7314d6318c151822f03d60792103c2130356388c0bc8a6f040e29ca001c48d00061bc234eca6d028a052c460457986ce12340e28d8d14e605e46568c63194e07b42bc8a6f14f6351c34e89de91832a0c2038a6a8e5329a42dfc27314ed000e00180090b7d1c9662d8a7c8e2f1c3c5428713838231a4537470f86361aca303c31b00a50a662fc82988bc7181c16281490bc5) (ReplayFast.packedGroup 6 0x1e0038a73000a2a1c0078a7502862a142508a71038a084c2458003017229fc15d8a6d065602ec1228a7914d207ac394800b00fe29ba005c03719e1001e0028a87001e29d40a18a85094229c40e282130916000c15d8a6d195a330c2f080bb14d2051c00b822e80070014543800f14ea0dbc0a18a85003229b40018099041e08d4118823714e229cc53c81c502f2001c24581b119861784195400794da0014543823714f205241188a7300b2003c53a8143150a08d453881c50086083c15d800714fe0cac2ee864f06a629f416986ee800b050c542801900120014245848d14e208b4539800714fe0ba41ab804f14de00dc0bd8c970046022416782d3001629ec53e82f90df5013e0a18a85000a1234538848b009e02240c381ba809f050c54280050916001c53f835705d21234538822d14e6087400c8a6d0006002c17c831914f62a04222837d02be18b41b3856d1a3229d40e58aaa8017013c6bb86fc800f02e42cc400582862a14003836106ce29fc53e800b14ea00141768c5314f60d2c6c98dfb14660bf447a4005800e050c542836114fe002c53a808114da0db45418443135e114418c80051aee29c2040c82506ce29f41b08a7f02862a141768c5314660d2c6c98dfb0fe5002e003836714fa016c536836d1506052c1b08a7f08860ba41a8821700161b0c6c9837a801708e4045809702862a140e281cb14e229bc0aa82ed1a4d001e0a18a8500320024005800714ea07140e58a7114de00dc0bd802305ae3eda003c00b02862a1400c800714da000c05b858b13c63464539822914e201640bc8a79008600140a4831514fe06d41748cc30405002e0a18a850032000c0408a71001629d405b8d18801702045388a6d01aa2a0c13f8a7902920b140058a7f06ae29fc36286c3193503560a18a850032001c5368ab706ba158419584f10c3e1772040c143150a00640038a6d01022a0c0a580d514f2051453a82bb03060caa0a2c0811506035453c856114da052c1ae8143150a00640038003016e162c5398cad045e1724174866f14fe13cc269895914f903561ae8143150a00645368003040e29d411489e28103050c5428019000e29b406a80810292051453c81b314d503560a18a850032001c53680d514ea0aec0c1832b14f207941ab8a7f00170c5400541838086050c5428019001217842ee8cc31a9a06c46f48a7d02e629bc1698037004503560a18a850032001c00180b70b16278c539822914f232b42e28cfb0b8218840048003035603543028183057903561618cad0b8232d40bc82b701a906ae00480030b860ae40c1ca6b052204a41fc840714fa0d6c123832e817729b419580ba8287050c543831b1c82005402841438636050c18d818302ca29fc174835702a229a4020870f14ea125453681470636110c1bd872502ca364c53f41a5863612646bb82f48307002c5414165864201f20aaca7505760dbc1b38a8714fa06ec0bd818314de29cc0e585de82a300240b240d599ce07ac12440bf81a603541104017942e02e40058a7f06aa2a0a004c00914d201040d5801f002e0d441b6836706c22a0c53e8a7f02aa016c17485950c5e02fc17982f906f229ea05fc01706da2a0c0048a6906a205541b08a7f05d202fc0d5836714fa016c2f283bf150201042ca862f0b2619141b78a870116004424582ed009e277c53b8151150a15141fa8193873e0eea0a8c30b06fa10b42784017803e0bbc0048a69142e1cea004c01f00122a1c3778009150e0344067849a8013005c06880cf001229d4112822714e629c40a885c10326122c656871713be071c62f8a848327005c04b801f05ed05460668a6b002e002453a822914f208945398293044e29c40bc8151012e06ac05f801f196a16940ef811b09a608aa004c915002e02240088009038607144f289de80130aec0d5801f00220074004835706b6069453f8a7d091632ac4ac822305f229ec4ef8a851a8e16442be856d0cc2091468784ba8013010c15d8151002e0334535805701a2033c0d5801f0b2615b40048a79065629b2004c2bb012e02240f28a850c0e00244ef4151819a29ac0a28a6c8013000c0048a8518be0bda00bc017017716fc53c4017819a29ac05f801d0326005c2d4815106e20dac05d8a8282a3064c06880cf09360542115c3f9067229f20a8c4ff032502ee53e8151052608aa00bc19304e20334535814f093e29c4021805701a2033c0d58083002e0d4c53e849b1f65005e00f80cf01a2064c0668a6b029e015c0d5849f14e2010c1388083002e000c1a88099065a2a0c2e2801d14fe02ec05c8a7513be070c27c848b195a08aa196c355093628a46f34271802e000c04d82e901320d9453f4193802e000c0c9809b05d202641b08a7e845737b45394193950e064c0668a6b00ae06ac0a7849f14e2010c0d285950c46164c2e3801f04562a0c196848d150a3ecc1118a7d14fe0fec138432d893e29c400e8ded1bba29ca115c01f1a6106961ad8a30832714d42458a87019a29ac0a782b5093e29c4021805701a2033c0d580bf003e004400e852308c637b453982a502f20a4c11581db03be07ac2698a7d065a020c11785a9023606941fc8a6f18b2064c5418561115d0cb600f801700060d441ab833714fe2134655422b80ae06ac05f85d3196a16a42c6811b06b60fe46328a7c8443)))) (q (q (ReplayFast.packedGroup 6 0x6447a2440787d2101c6b9484d99921ff66c28ce28fcb0e74698472985622f922cac9850a5208dc29b86470b2a30f43f2868312c618f41f4845308ae109c1c2893b1c9e26741fe89c08b2b207c61e868d0c2a0f6415588e5138e22b42ca8cec846f26ac40f8729130a0aac11b88ad0d0609542f58f050fcf0ac443447e58d8a1f8e15388ac8f9b10647624771856e3102394c9ab0e521dc41538cea8f0b073408847718e520a9c3da881f11ca05ac1f280db157e16b433d81cb16a11cee2a8855313851ca64d587b5115a09544c285291e950a1e06282868def1cec3948770865b0f8419646c587c21b120f3c6f7121506260c481e68edb035c784476387b2240239dc417084623ca394c4150ed91c960eb8cfe8e2f27cc38b8b5702022c3a38bc9f3140d1c4e1e283b68e1f148411245759b9a15d411b46ff8a52335237ece5f1ca51bee0b382ca8def139442345ed82ce036c2f645d389ba243a2e7cc2518360fec5a4426384c6039a2c3c5d30b9d0a8e2a9890e83b731f4225417781ce03a406583b6824b0a8c0924069805a07c40bb80690b0e076a378ca8b01ed1bbe06b8e288d8b037c67046c396a22e842218b9e83570fbc63f4117835627dc08480ff13e606f44fa40c38186045a19ac3f90669045e1fc81168d4715547d046a1839228ba34ec3d91ac91a5e441837511191a1e5ca8545173119be26283ed0a8d198e2a385170909193e28c8dd08c8f191c7a4890b0972207a323c911163a20aa0f6c1ed1525191643c823f11e1180e11f88768bab0d4c19f83770baa01b21d1cc390775053e0a78d070526180c2d2811887430e8c1d080228c5b069401b804d0112325c0bd849d1f6d188e3de84df0efd187e4728f4711dd083e0ca8867041d11ae20d8ed6828b051445b88ef09fe275a10cc5510aae22ea0eec9b913ae11ac4b6417982f208640ee461b82022e0230cc42101c238b2303ce7513650dae1b583368c0b015c34b460186360bd22f3c15905421b6a2f2cdb30a71177e7f180028bbb361c0dd45d39e260f4c48442e985d2275a2e7cf1312060f8c4c045c98a36147c252407980f23a3a2e3c1951c1212ac77145c5873e039a2e1cf7d076d133e06d8c6b099d16fe0b480db1996353c1f18edc8b5f321466545ad859633bc30785071bf1164e15b85928b33259c26f89188b2b072c67142bb81560aea2c9c2c919ae33322c8c1bb045a089c106458f9166137c44640ed803e0054076458b822a3ca4665404b85f2012a2bcc417027216cc2d7864b0c7638ba2b6c2c90c1e18442f586851ab915ae06d84fe8a27221c20e875482c3036c21081610a2631ba28acacb13ce073c55e45098a3e08ca25dc255032a12ea27fc167157513ee18f834e89f32264279c0e10ebd087e5748b6901f22ca210dc21f04362eda096c12d1ef113c615b86a089db044c6b443c1873210c41e041fd89c207f21fec41507f913661ab8f3889af0fa46df44958a6e1252269c25f1ee112ee26e8a8e894714c473544a189c237fa0ffc4e503fd127e1f28976892b1494466448d859e23f223ec3dd11fd11ee12e8ee088d710847564469807a31ea203cd7b01d10d661ac833d0886027c7a08686877300f474a8d8e846308c46aa439187d6113a1bec5170a3e06d21bdc0e501c611a21bcc38506910dc61f2839119150d9e2618dc686cb0fb46bd435b96fa15145b543519c9a1954672432f8ca6116423c40d181ee031406883b8865b03746b3432b884239a218ac167187a335c7bc42ed897e380a174c9cb09d62742050c1bd014108060338423188a08020f4c46b03d10b3e1f383d907c223e215dc0590b9d0ae675e8d8084670a14143823300090a5e5ae8b1f01fa28aa13fc3eb0a9d091e0ca86770abe195c2f9824684e313940cb86530bd6091e7ea847a821f010401f810e848b144426c423787a238aa11ac2b70acd08be0a082ab1f0d08ae06d80df0ec5083e22d852f0a29049e090812702b61022103c207041e1fca114c06503de2a62112cd4105dd083e3f2820705c21f9a103c7e30fc9080e1ac8d9083cb190c284847883bf135c59d82968247031c09141b59a820bca0d9c195096a36da0d8c42b0c8d05ce0ca817304d506ae0d581b1141606fc5ad41b1839206f450441ab969e281c0e18b4c830f00dc02841859abe12120c1c463098212120b9cdb508f9058621080dd0ff9057e00f801501cd055606f80db0f1d054606f80db0f09005e00b8a9f152a07b454d414581b61f0a0a1c385069d03564cc8f17134d02ee28c8521050902a652f8a630ac2292204cc2af054e0482040c1130526103c1938c9e80ff02ac65c404f82c210f2021c0b500f500a628f85170505005e00b8bdd03e22e6a00bc1f303de2e4a007c0ad1a71002e64a82f6801300a417f80a88007054453480030e75001e01482ff0dfd00160c281ba8007050c5428005150e003c53a8003017229fc0058a6f039629b4004862d0ada0cac53c800706de1ca417a400b800e050c5428005150e003c53a800301120dbc64b8a71038a0024316856d017629a450b82f48013001c0a18a85000a2a1c0078a75000602e453f82bb00161bba003c143150a0014543800f14ea000c05c8a7f05760064004848b094229c410981c5000e17842f38cc30c5e06c40b9817514de00dc011800b85a629ec53e82fd06f1) (q (ReplayFast.packedGroup 6 0xdd43fa402988c600a24f1c9f713c60bf417f8a6093c729641828c2e8b0f278c2c34a07876e3e4461c49f393e6243a4f1cf1313c527de6118c1d0616293a350c6a11c0228840e18b988d432ef43508b8c84473f144fb8222892f125c11249f7892e35024fac36308a5278e1f183d7130103564f180d493e739dc48949e586ea251a06ac97f137210c406a49e39e2e3bbc06a49df8b9a074a4edc5cb03a516862d0811093b3284c73c8a109273256c20b878e909303946b847a19f223c1a3a3c91d082e1dd205ac0b51c610e8e20d841508461e8205acf9117b63a3c01d83a31fae01ec04580b506720d223a1c743084610543a347438e86105c42448899112108c20a87589113221420b8754901f14a476c8417082a1dd23aec88908461d723bcc417082a1de239bc737082e203a3e6c55d12721f34763412d931604b4665450f9f660d220f2c53b0d061a1432981e48767143c1d949c3865217424cbcef319a917466a98e0719fe08742e841a99b4206a23d5c997082e1eaa276cf9509da39722b7c55308ba3c042b749b18aa63a7a4bbc39b1eea391a4b4cf1b10e1257606d826b039204424acc1670ec9254611f8858929f03940718d5e929b38c424380e501c63e446af493189c221023bdcded05491dde3bd87768ecb1da40b787ae8bc71d940b38e8d11b9117e2ca82f2878314b41e040ad815a117a092c1590249028610980a0836310440d84229847208a2007c14b001d11e605585e288bf052c77641818aae060216ec2dd08be11e23b2c76502de1eaa495c5190e1d24a662d83488c8f005432348678fc60cdc04a80ef10cd232e3b5842311950cb6285855312d20cb43e04923916a334a48dc783082e25323d1c411083a1e8a47cc55312d20f2c4c747a591f21e9420a877c91f3105c211892888cf3bc4233842312611fce4bf841b12451dee20887788d5b23e4356877a8f1b1fcc3c6841f0ef91fce2108423122d1ce639c84230fe520a62a88828922b108c3da490987ca26aa481c9030f1e10744af4903883210843d74835906a2464211878e91ff00f41de48f98d5a1e2a462c3e513612196429841b10c91d863b08791083e1e023b0c4210846246a397c8c50842107c3b0446b88d61fc420e872e91ef00f401147ad89c2270a233cef10f590fce233842107e52336466877f082a1e9a466c423082e24aa45dc90f09c2211a41ac421083e1dfa27cc5570aa620d2257c3e10b3112b627c826a88e7064442a43d1894e38cc24480e308e507e62a8855313a5045608a84a707a212bc45d81f909591f362138fb8895f233425788bb12ca27342928115094e0f8406f87cc91eb0f847a88eca919b045425388bb10020f8406f84950f9b3a5c398c18d091112e640083cb1011119e3f584230e610fce20f872e87a322ec23384af135e0fcc1e8898887e7119c45d84af022a0fcc29b84a70912063425c87cd054e0a3a3e6c62d006e27344d78c69009a262405c8283085a2d840e28bca88cf15d43e6853707e6119c14788f90c5a23323e6c3f311f218b423388f50aeb0f941ec880488cf22ec23387cd0ae90fce45d84ad022a0fcc1e284a70ff61a7a470cb13090923364668115094e38ca466c18d1176233415384b8919b00f408a84a71176006446682b50902147c28b88e11abd0fce45d88f907e614dc147818d054e12e447b43f3822a129c45d88fd07e523d645d88ff11ea3da41dd48ff917604542538029090123ce47981ba91fb12040148e3291f3045425384888053145c28f851d0466031407b809302ba00a22bac8190aea200247bc82d19da1f5a2bac57510110fce45d84ad0a6e045425383f3090123d615a88cc91e7025c17b48e1818a0a2a466c82d1a363102414c55310511fee00f80150ff50fce23283f28f9b12bc4b287cd135d230640c8419100112e625788b119da2732256c4ad0fd212bc48644ad897212b441248bb822a129c2b84473894e3e3c00c84810a3a145c23947fb8032129c3fccd5f0901119e23387f907a21fea233c3db079625f425788048053119c0dd80288ff7257425787fa8ff3254425787f8915f061c244446d88da3d7a443c3d907c2253a2bbc2b70aed1dee20f877a817702ec00248679c8e0da43f1c39b1c890a0e0438f2481eb14d41418285037203d4690469d8736148a323c0771d1d056e21e815b081d187e59580fd148116561ce83b6896b107c790447388d20eea203c4211e4109361b08224822b045429b8647049a12d440483d9080e20044048c3d07b23d447278813105a1a0431c83c088e310c47084407872a037c2948e2b0d0618c41d884751d2d093629b84a9022a12d420383151032202420e852901b609342398e96880f045425a88190e7e20242038575100212d441684710b170a9c3eb447187a214a429e86810d0633b42388ec8880f045425a853510320f4429485370032187c61e816f0d1619346ba8813080e20041cd8d7101ae0dec29182531b75101e08a84b50aea20621ffc5211ac23daa18ac3e507b225fa11bc399046d08062738200822b04544e34237882e162a08ac315130a165411b85370c8e0f643da8407133a105c1cc84310d3a1a0c31e83ff022a1f8a203c7b5080e036c7418962862b16544c282370a6e191c3da88e5138e0c54456832b12c60f641f488e5103e0aa443482490346) (ReplayFast.packedGroup 6 0x1cea15dc1150e0a398403f808f130d0876341868d03cb17ac2fb8615025901fe03f81e5043a04545df82a910a508760f2807f022a1e0444882551c2a036c71441e583ca01fc08a84f9011e392410e8bbf055204547308fd90f9108767308ccd0d1a185434185f70bd61a0429282bb082e0874096886711090aee3be87390ea9087643e80db1ccd07960f2876103ca01fc08a8781043a2e3c3ae80e10fd5087626e8917065624820f2c07f022a07942ae86c483cb333434186310bd6398426e89170efa0366070826b08ee3a9203fc07f04b6138c08a80d9084610540f2821d05761e9416fced9188d0aee2de8115057604543e087b9199a14d4341832f0d39087608a84e3189206645df84150846106c14882e305be0d0410e8ed50746119c35b8525199a35c434180d70cce38a412c85d0843b1dcc1f48d7b0f4d07967ec83f281b301fc10e811509c639841488bbf18921d740f2819901ae0b7c6b889a319aa1a4c294860b0f3e1c444c7897901b2270a10ec11509c639845c781e505ce200a03fc4e3022a13e403f86b10e562efc6248423031e1bdc377821d05773aa4623421d822a1f0435c852518da0adc2c987991c4a19f42b9814b0866087415d46f790ce2222358c4f900fe0454358842311961d9c3a985250dde311a358c8b509c6045473088d719a901fe27181150dee2e3c3958bbf0846107c3c687610eae1abc358852518da0adc2c981d91c4a19f42b9814b00fd1bde271872f1cc222043b588d111da372c6da8f9c8ddf108c17186ef1daa0e8c7d28e668ddf09543b686f7101e1bbc223476d873635ec6b88db9078a035c7d3876e8e57138c5c781151cc21d7406b876d1ae222a4395476d89c604540f282e71cc2200a281c75d0eda334a0f2c1e50a06140455a475d9c4214042868e288dfb037c37e474387461dda337c4110ef1193e327866e81eb097c07a463f8aaa18fa0fbc55d03ed062e0eb818a8e731174764472b901a335227cc2ad09f11c160478e488d8b2e3c1f98e6089f3023c27c86c50e0a04545df8b8f0fa51b1627c808f022a0abc630872b0d8a1f22395cc6109c61ce47d5872a8e73138c5c746c590962e3a27cc08f138e023c1578869022a333434185eb0a4a15444258cd50e723dcc153875c865b27dc3f4408f9c360cb4158808f062a13e22eac191172913e6047832d022a14fc341868509f21d0a047c5d5151e023a235ccf308a5023e23585d5065a1b14047884e8d8b0cb42ea8115092a14ec34486850cba1d8c15586c5092a3bcc45a8cd5073635c406b84950a761a0461f86830cce22c43b889931f4e22e23b8c7cd0ee122c64c48fa711611dc673388b28d8b3bcc4a789f50d46267c75f89a08bab255c19682b10baa11ac08a8771092a1b1477989d28bab0aac19640a3814617524fac94912823afc49f494f934e252453e86a291f3223420a88a6912f27d422b47759e1a35c2356c28f181116664668cd4865b0cb42358537090e0a3c0148e30895f155c2a98896865b045424a853b0d061a2432e832d095e166447c878d0d5a3afc3b044af865a125408a853b0d060f2c25788f9083e10843ba432d822a0cb42ae8a8691f319ac73088f89247025c64948c58a3a253c1dd44f98bd60aac53d84f91ee629e4455446b855e11aa3a1cef30556248a284c51d0a1111ae53a874303062a4c08a846b0d0614ec666852711891d0e08a853f0d0611ae1538a851526045443382ad116a2a5476a851308d629fc3a14a85952630ec545432d865a14045424a959de619aa549ca75151e255c53a8a8b151f3df46dc4a8b855a29d40c184951de60454196c835150a37241964a879e421662542c83519a529d670d8a7490cf219c6b84a758a6e0df453a4a839eb633cc1404a81899205545854a7f83223d5253ec4e710f129ee40c841b0fe929e620d888c93a722e452f8e60909f121c4a78e3089f30aac27c8ef310c236a442744df89be274a29cc0e10a0a3a0429c486782be219a3b1c3e70ec529de41a8e608ee31dc44674a75899212123adc3d31ded144e3ad85129117222c41b4a7387b2264a538cf3510c1180e301882a94132824413408f80c20174042808f1fbd0e261c48dd289f7328c27d4a6f812a0cda0bcccb702f129b62ba880b07a6206a301c60311dd26d61948932935b0b7c2e8486381ae02d66b880b487130e2402647ab812a04823d1c7a30f551efe3df841d13691d3e3a7841d10c51ede3db841d135929ae6fb8d8294172ab455e8a0b01f62c42534c9ab09c624ca16dce8f0072010c03d834901160b6a184c4531a520c2422b493d8bbe2b32382c70512791dc64b68a2f0ee2226249cc9390842104c3d34a618b46046a52fc88d083e226252bc8ab083222623d8c16f02ce1ec203fc35d00fd076e0b781da927b24f4273886c94a72bec59880f916e5293e3b08cd2924b249443b43898712115a524c41308421e4a519ce9906990e866e083a1081528c65ef8ba503e22a8a517c96d145339cc4b34a139426271250bcaa718260d1c60645638aa2158a509c4e3128d278e07f8b28924f1074493492589ca27121c6c3d907ca247a1b1c42912490c365f98bd9037a2eba184c3630719019e0338f62860f0fec52b43018612278c1868301060e2932184c9e306120c0c17d8a5c8613294c1848c209413137440f49f79032))) (q (ReplayFast.packedGroup 6 0x244c4808549120e05bc23a84fa8a930c8c27dc2a9110513b61648dfd1b2d11fe6d1890082d3244c0b4884704aa0c8c483853308fe230c1468549094e13b448584a1121d13b6480842d05da24343f48f050bd230fc763890e82d30ac40b4447f82de11d448041698646241c3b9816901b63e6c66589050be216d4326839b0ee60ab427688c288eb3e8c11a4323920211d447d8fbb064511d606f825504ce17c431a85e90bea244c6e287730562211c23a82af118511d612a8f6703ae243a191c8c312261fa415b8f770bda211c158877285e318c42f58e6d01b3108406c427781b605a47cd424389c2075c6eb8cca843f08fc0fe421381b63ad437d41fd832207f42ed8f72840f1dbc47241af90ba08fc40941758f321fa2066c6150be617fc09640ab8a660a3a00ecca3019a087c00e8175048602ac1918df100a2021c00881af01f2081c07b8a88840f033410f801d02ea090c65180ab1be2021c045832300a2004400a8323034a03dc178877710ce122c05041af803a328c066821f02ea090c055832300a200540088df10116021c11c81a505e2122c37180f70eed02ae407888104ea081c10981bd035e170466185810bc202ac55281050005090e0ba801d019a00dc633804d101e021c13b82430a3a1bc2121c175003a319c01b804d019a203c13b826f010e03dc291847f1c9505d600e831b1ba502ae05581f31a5e059c121401d803a05d46e98319101905d600e8475043e03344298a5304ea2f543008174803b11d410f80cd0396071400e84fb0c5a180410344fb971209d4433401d819a007414780351ba6045400e82af01ce03a43e180cb1b7205a44db4475803a13ec23a831f0f0e304a23ac01d109202e40268ca9006e21f44298881022a11d2424c4fb1112304407f868f165913ee00e8787101a328c1b9801d0f0e285c27d87f48f0f04544154175837a05d210fc787043e336c05b8c691092014a444cc11020a2bda424c87d019a203c13a820711020074424831b10a52126253884890fb302c0828af4909304540e0847588ea1224410421f8f0e087c5f681050d1e2b923c3c3190d66374c029805115ca021c00880f901ee2c8a10fcbed01fe2c8a0bac1c5175103360ba8cc1043e0c640298051010e34f200ec01d019a05d60ba8bfb020a1a3c57440cd998200743c38ca3016e0b34043821f01ee0044066805102820fbc3b24787803a014c026803515d2041418c8bfa82eb278c5fd401d803a1e1c0ba480d982a041407f8afb0d1e2cc23c3c187098614c42a386018632061a0bac60102ea129c00e86e58a62151a0bac01d0916328c0ba84c30a8a374c029880f016e09d410386e3020a203455280a1174d1b8e0018ae501422b4a103cbd3020a2b6a0bac01d0916328c5538ba902ea2fbc0508bd5040e180618c8e3a840f305407f8275166105d66518aa7003a336c05b8a5315f6014c026810502663cfc0088c15063e33cc1f68c13182e37ac221814101be1e1a050c175014206f47e9401d8c020c7c2a2887d194600743598dd300a601440c38141069e0224043809b002600440dd82b1055622bc0f081291092379407b8a5310ce1ddc0ba81c1040e222200ec6010a86151443e83ef07da0ac415788b1009a021404486e51d163ed43478f6b003a1b8a372cca3028237ac448862d0dc92246244889091630abc1588ca3006e00d424481411bd622463e388668eef2b6c07c8b208c0321f4651860119521dda300c08b0c011f1e3e5816f0dbf1f1c36f8191107d1dde3bb880e8c0314cc300854691132fac5e88c0f1462318a43ec87d11120fbc3bc4889911214cc2a348898f0221f2440cba7020a2b4a43ec28d0ec9219e56980f91631214e60a810515f5203e40780f901fe2be2407cab1020a2cba3b2c76502d2256446f480d8a8a2fb40828b628fd70dec1dd466d947e290c1fd89fe860319b418047d3892636523e6c0e9157d1f267af8d8e8f83215411f88ce822f045c3504455844a093422a47b990121e964a888d48f333394423478d812e342a3c0c16508ad1df602980b908ad03ee5628a0f01f62c523bcc2f505e6022c548454b8a66152a3bbcdeb02810a1e0af80e71ed60a1a13ec25b1bd609f2358c5190d6119f608a867c8ee312fc2a4476f903e08fc434445586da11523b6c23f04011d9e46284808ec30fb463f419f8a3a067c61c47578a6615223aacd0d1f660bcc16a84088ea73ecc7e283488e8714cc72847419b863ecc1bc473787361cda39cc5290a4e25f239bced31df91cd649888ea8e5f08bc1dd460b8a6a182a27cc81b105e1d043ad880a89db35ec1e284ec89cb139427c472b832a3a72388cd7f18ee1d6a382c8df0832233a37fccf71932325c66c82848def14841db46ef94660e2a362c4e50f9d02ee29980bb0501177e00185df03e62b8235cc15f17b51ade4db841b128d1ac628e85211f99065e27281968d3315447c24197832e3172021c03b008519be62d834c8c2f26dc4f2891087470e8c30b44f98aa2065c27c46178e8619bc493460b99f23ae22e2c0b9069d16f61db85c50779164e1c380708ae70c5c25244f98c86373c62e4477804239ba233c31d076d0fce30b8698865f1cdc20e873485cf0b9c20884170f5d0b9e4cc841d0f4d01fe047807f12760aee03f808f122a0b9c08a87050dfe0aea173c07f011e) (q (ReplayFast.packedGroup 6 0xbc056806b000200b4013800f170e28ac6348bb9047601ba017c02f15b22d740598087025604bc057402f81722f1c0048bcb16ba110c1aa8357013604cc01740b38012001c290840b00e204ac003808701a6096c090407196ba01c454b80b9178e00245e5835506ae026c221802f97860d1c79d802e813f0a5c06780f680e302e45e3800917960d54003809b016202cc5158bb916ba00fc038827917820b1410a80ad08a216e2038c0b1052d0026281807116ba001c04380b1152e0024097813316822b6436d803504c500265e180b9178e02c454b8071000e2d74004802f0afe168c04f82790bce34a458f80c31681027e003851b150501c65e1800716ba00241ab80b9178e026c0958503016e02c45dc8a97068e00bc03885850b1216ec31784d9179e2a345e082cd058a05c445e844506322f22004c149028e2f0413c8b1e800f2d740048a2b000e04245e44009800e2f24004835701722f1c04d808701622a5c5ae844517860d1c05e812b026604bc56c8b41053e048c5e283f906a60fcc04f40bd81622a5c05c8bc717860d1c0038bc916ba11141ab809b005e1624317837e815f048c5a040a396ba1524515400780120d5c05c8bc701162f0c0518bcd015e2a5c05880b314561b9c5dc8d470afa001c3308bc51f66122c08a84bc815f022c5e1835701722f1c04d8347015e2ee405b8a2b017a1a445e784fd178602e45e3834700120d5c04d849b080a2f141a9837708820a0a05ecb5d0c4e16040928418815f02e40328357047205a418c80bc81470c5c24b8d0c8013002405c8bc71796110c5ae402b8172159c5e3400981722f1c5e58355014602bc5e282d300562a5c05880b314562ee410b82110a9a2f3c5db862906d615ec0398231178637d4004402b979602e45e3835500561624317854d177202dc281402b9796028c0578bc505a602140f78a2b016e2ee45ae821704222f3c5db836b067631946f1802b170e2b647e5817d11ed07be5ae812502062b62092c045010e07ba057c0b9178e0d5404380af0c4e18842c08125177202cc05b8a9716ba0cfc015851083df349414b412581722f1c10a821117822edc0f78a971786027c01783f907f604ac0928b4083df02c45158b5d02060a5c6848ad8815f0d5c05c8bc701360ddc19f8a97016602bc5dc40a381722f1c5e5835501462a5c05880b317721534515803f01722f1c1aa809b0c4a18140f782968a9b0d5c05c80af178d028e0518b5c88a318140f7cdeb1681028e02a80b9178e2f2c1aa83570112174c007803f000228ac05b8bb908a22f1405181eb03e607bc5c38d55176d114601f8a2b0172316c7d98319063611445e6854d022a1c6a2e9c35701722f1c04d862506ee159e1a38bc286af02e45e3835717920bec5e1435781722f1c1ab8bcd05fa2f0a1abc2f90fa62f3c05c8bc706ae0be404d808b010e316c5e18bc505de0bfc02d833d003e28ac05b80b101ee2d745dc8a97163e159c10b8041028e32ca2b3cde318ce2e1a14fc12b025e2d04063829e817302e4281ca2b16ba021c2814549852e040c67a8ad88a070a5c08185028a230a5c281cd2515b110660158ad8843f195472641df92060aac52b88c103be1064281821f0e091066157890283bf259c20c89b28103095415b855b0aba14ac27584611b2e077c35285f70cf2262c1c980808a0729c4158890289cf068c1248b9a876718d41d9434389ce190a168cde500a5080e168834304063cdc03544fb9ac23a4a272c5df12790c8e0098d34859f0fe421b42a39dbe20840c8886a82eb1eb4436416982d2244408a89130546230c0ba82af0ee50a8e0ba877305460adc1558882854705a44888ccd0d1a18540ba87730fd23c6c158884682eb04ac0b4891102ea01fc0c682a301b61d8c73841e78abe30dc66a417582d224440ba81e6854705a408a891082eb05a44888115025605d448582cf054605a448886f9117602d47eb80d7033e0edc1e28dbd09f50b3e0ba890b02d2244420b8905073635c47a880d70a7638a4344851104a619746c3890d13e6123a151c16912220a8c28141e7822a05a448888fb0842079a142cc71199509f60c68e1c83cf0b3c29c4175854605a44888913022a333434182f111f62efc42386810a4a243c22e8ec909f505a6191890702d2230c0b7828482d305d40f38773055605a444141e7855a036c1918907083a09f448582a3108e079c757417592260c8c483817511f613943b980dd1afa2402272c8fb0646241c20c827d12160a8c15585d301be366c441428592260c8c4838175050a0b22191c32309ca230a191c3230ee605d413e890b01b6059c3f482c9032a3ad2191c2ab0646220a272c323054e220a1ccc399086218fa0bac4e511060a9c46182a905561dcc06d816702e9139613e890b12260c8c15b89071186380c253816911f6037c20c84e5055a211a23fc5310ee109f6489847f1106178448382a7118609f415a8c79050b183461f8567120109f623f88830a9214cc12d82851caa1dc4116827c8bc311fc44185e111f617d406f8549120214cc3b887e90dfa064442382b109ea27cc0748af28beb108415587728bc315243a1447f8646241c0b488fb01be11fa2edc16f1eb905d63f4884702ea17060c88eb48a930a3446187e912261524423823f0322213444182ab04261dca2a4c28d1186) (ReplayFast.packedGroup 6 0xe342ca83bd00f2035c155885711562efc12a89091c52370c39c42bf999622aa15dc3c50a6e10446bd849e854b1ae416d429f972e2eec0e0830c852f08fc4304293942a186c58b4287999222aa0cbc45b032d09e62988c8e84cb02d42e1803d0b79098e201817084bb34ac0b8421f843e3c6a125c42101c205ce0ca826b02e60ecc2f8423b8ca6065442f41d59bea05c60be81d504761cfc0b8817710320a9c3eb80e904ee1d844098c5b0fc505f611d817c848b0ab40eac1d504770aac11d417182e20aac0b882a703ab07543f0423b90121f5c0bb8819055e1f840b78475105907d60b7847482e31f5c0b881f51056045411d853f0d0617ac664818d1c62207c79982b102f908ee0bb857483eb05c43eb825502ee206440481f5031a09942f48c3f04761f8411a882c84770a3415681a305da081606183ba83eb05c43eb82551c62207c1028e03094e0ab40fa87ce840b05c4718881f0fc2081415881d583aa1cfa102c177103205c43eb86c51e6606042088d711025062e0ef8f2082e305c40bb882d100220643f0818b0e7e05ac07082048317062c3f042318a2e142210dc7fb08ed085e2098d3a8173149c05c4211829a3f020d4c1a903bd05160a287c2841315c447e4203818a11aa0f9c035071105de040873f02ee1f840eac0db03a9020610480810c6e17cc108880101be332a040c203105607cc0bb87e1105a0844400854b07de05a44048395078a037c6d583970762204c172881f1cf60aac41287d70102209a101c1f30422200441680df199e204c101811510020f8429b83f50eaa302457785350996118c3e48e1c840720b40bb87e10422200406f8ccf1026056c34186670c6217dc1f08809096a1fd41c28dab0aba384c41382030f9d08461088169042e20ac41681770fc20f9c6b28681187e086c409880908e2082210dc177042e20ac108816907ce1d5410d82b100d1086e1cd811508c6361c24382531c19084610b882b07d208446bd8812842f07cc3a14211901220b421881770fc220b41ec84f1041107ce0bb87e103e6062e40082b10f9e037c416882705561f5c12a8ccb056e062c2f442038406082615587d6840713c415b81d7155e109c33f8113048a10320f9c2b103e507fe1f583b683e705dc3e7828f03e6207c2998b3d094e0aac3eb825503eb128441341f38a662cf425f84c507d634342294177855e05da0b8c171100105de0bb817c82e30abc39f842102e107be170816882e30a9c0b887d683ab05f439f816703e607d440083eb1af61cfc409841703de1f5c12d882d0aa2202422b84310af2044c0ea82bf1a22114a0eac2a9054a1f3c0ea8d99027a07fc2d9881f0c9609ac0c685c283eb1cfc0b381f503de1f5a0fac73f0406183c21081f50dfa2022101c73f0c62371440441f58e7e059c1658809084205240fa8202840b0f1c40441f38e7e206420e816703e61f5c102826b0be216d473e82a90f9e20a46cc4205883a0814165860f0b6217ac73e82670a1a3664101420583c2080a0f9c73f02ce07be55d882c83c310740f981f50b6d05f639f882b01b60784400811502fa1f840b381ef103210741f2875d1b7a39c42d681f50fae080e15487ce83df20ac0f78683199a20b20f7c82b0bd609ac665818d0fae01fc154806909ae38720f0c73f080e20aa0bec73f105620241ec8f51022a036c2d7858a82ef1cfc7dd82a710021f5c21081719b4a20220aeccc91dea063422c848682b7045466641579af63b9c6b8414f8c8a20b20a5c0330b8a014a0a4ceb10a1a3aca0a3caed0a8a2c0a09fca350a8a28ea099c195047e09c44ed412f93ae0adc47741259cbe0ec2091c6650e49046619d82ba81a712fc37240cf888e0fa401e817681871464290839f0dfd02f601e8d36817314ac2978994816f2fa45d181c9148d02ce41c887b056e210a058cec11046064443640af884214e2056c4811f222312052c115188d028e1cd8435013f1ae4177409b878a35ea042c039018e04fc0734071948e070c5f4406f899a01ae15b867c80d3068c0348869051e01aa034c06f00d23ccc5f28c4880df0454034406b8492081c2ea881e80d3092430181a305460a3c5ca40619e0626ca02ecad115c607244f5403f807e017453381c9176901760e781cb144d00fe5fb8a3d039a2e7200bc01900ba018412580170dad00be0ad8436805b0fe419c402b860605a2013c37502d100060008b5c801f01240b44009861605a2003c59b022100060038a2b00122b640828bc9063200040294009800e28ac0008ca8800f01140818109052e2b645e480c501462f2c00380f71bd6182c04a8b411f660bd45e18bc506220fec1ac8bc6800f01140848bc901462f2c0818ad9052e0294290851b0a3e001c54b802704f2096c12e8bc11786031407b8deb011a2d040978203178a0b4c7d98c5b08d215cc5c38fc700d22eda003c0450146040c56c8297014a00fc04f8157168205745e08093007201745e5814b018a096c12e8f6b01ce04ac1d08007176e086c149800911360fec1698bc480130a4c02b842f0526015c08c814f0b523eb2003cbc103c207ac102820917720b346fa82c508f21f7421487da80030214003851b16ba000454b80b1145601c4095810315b200e4143400180122f2c5ae80b9178e110c1aa83570136015401583770c4e189431585810b76))))) (q (q (q (ReplayFast.packedGroup 6 0x38c2114c8a70356236c3d3816b134e11d44ba41af855206ac46d89990f4e05ac1738229134a03544ba82a502d20f3c22486510c2a06bc16542a58f4e036c0d588db133205ac06a843712ea2b241e980e907da2dfa114c9a703561e9c4cc829b0d16193420e88db02d635b44ba41ab854e0ab40d589a505361a0c152822912720fca152c2ad03560cac4d24229835626944d38525022a08a40c682a500fd09960f88648835706ac20c80e9051a10dc0a8826488331e9c153876102d206ac4cc88a70b7e05c20d5c1ab02d231fc1f58e03051a05c4074804902a20c344f54405839605c217dc2fb02d1100e06f896c88030654122427f938213ac4e340dd81ba1c42109c19504250296052827e815b132405640558cd6156402a43f391523c2a1f2c68305350f86664858e83db0fd435641b3953206cc0f68a9c87b701841ed8f1c854b121c1528e3087b31f2c14343cb82aa3b92057c1150f6a02bc4b143c789c21ef21d9c537076305f4264415b873632546a5815b0f5625da1bac1df1c5905e60bc8ddc84d313147d44055822a01520cec5551a6505f62b8817d054e14dc147849906e905f6231829b0d0617ac0be8e85199105f613482b1106e067429b817c833b067447a8898875320dc27088b287430554665426988c63a140ce829b0d0617ac66484ac844704540f3419d8446118c243819d05361a0c2f5818d19921bac0cf84630a6a09a429142239b860a6c34185eb08c6121c0c683a104d214d439b8463090231941118348874300c414d86830bd6118c243818d199214d444583a111f235621d0c69d04d314841298268872f061c243438d85361a0c08a866b1cc215544d34389834601fa02ac1e70a02143465e400d80aa0032041c05501050dfe02a858c86ef01542b443758a6a118c12d8fcc86d73e340dd43598fc635c21abc5450f010d560d788da827709ac2ae85ef0cae04ea195c11510ba2efc4ce42298a761a0c2f5822904d6218c19542298a761a0c2f58cc90eb208a4449432b822a14ec34185eb19921d644528fdb110908a6070826b1db232ea09fc13f147101d604780750f42121a0f8c0df1cfd06ce54c822903e22e520adcc951a9606ca09dc4ab1d4d016e2a8876c80b30a4c07f810913f9015e1588c9480ab015c02a81150e4201646a940578e42015408a805700b319a4342813a80af01541ac82c300b21c7c29a805700b61c74393846302b61a0c2fb863d06aa096c19583570e290cae02a82ab0d3a1c3435e832b0e05016602d805909b61c9a1acc05505361bd4153835882fb06440be43598dd21a0c2fb8e588537045409dc0310a7d015609d86f500aa0a6c369405580aa07ee0c8817080ab0154040c23f02e10156040805500b207ec2ec864b01b609aa1abc4010e190a6e14d87268103020435e429b85361c821aac05700b21ba46b786f485370a6c1548e590dd10a6e154805b00b217ec3328d5309b61c7c374871d0e46015c02c8483031a355a040c7230276020414d429d81be257a14dc2ab00ae016414e87270dea1ba414d852d0e190a7638c8727085a1c32040c2b105560d5c155829d0102015c02d86cd0d9239641aa85fd01ae19046bc86cf08021b62040c2ab0dd2015c02c8d57032202021abc0df06aa1ba214ec05700b21b2c36e8d5703221b0209dc29d0e4631fc1f5870318fe0f1409d80df06aa0d5a09dc421027616cc325863301c2396a09dc42100ae015409d4357854e0abc35543558bf2396214ec2a7055e015c02c87190d7a1ba4390841d053a138415686d286a704545df40fb94d603ea1a3ced1034d0d060dd86d4867f157c63785f304aa09ac3ec819110710cde7908f1c862b0ac44a1430d863638ea185c04907ae27ba0a5ceeb02950c06180816886070f341e9895e85db03a46c782b11a950b8662d8cab06950b7e0c8819510d10b6e1ef816885a72ae456b80ff15510aee6e983bc84cb035457842639c96363a0d9c3371be502960558b3c80630c5453983c512ae00c42e1818d022a333434185eb0ec6395c223403180620f644c2403180620f644c6403189ba154c018809b822a3d4466a403192ae026c13180a50062105416983c50aba0f64490845d077a035c0d987ec84c70b4c13182ba814b0b4c15d80a504c7135c3b140a58062105416983c5022a02942e183bd031a035c13585f30d1a333470a853a814b00c420a893a80630aec16982650062135c16d81151db214ec341865305be0ac4131884480630b6c08a8ed905a60b7c052853b0d06194c70f8031078a1a042b7845d0cce0f6448e8709177e3b2412c834113590b7e1ec897285b70b4c08a82db07b225c216dced90a761a0c2f583c50b86063479e42d39ea61054209891905a60aec29b88870e821232169c953022a0b4c1d4841305bd0b4e13282b1022a2efc42a426587b20b4c132841712e909961328fd90e65099616983c505b60b8417687930f2e1054132874685db0b842118417123a09944b842e19492246a16dc2d3078a0f2c16d841712b6105c466826513390b6e3c788cd04ca1ed2169c763078a35ec16983cb12da0b4c16d83cb12ce0b844438dc312c90b8608a84eb08c214a432c815a85b715745c784b885a70f146bd879b0842255215dc2bb05ce0f146bd81de8577077c1e28d7b0a6e161c0ef82bb078a04541ec896f082a) (q (ReplayFast.packedGroup 6 0x85c517407182ea01763a0800c800309240c684f50a4a05c429b81a1051e05ec00080711d9628ba014c00d09ea05c429b8249051e00a405b805d01be28ba0bac00d009214dc0abc3b1022a14dc01881ed055e1ad4057c00d022a14dc0be83f51501012600680cd001a023c0c6811502ad003600681af0f6a02bc0f0811502e200340c9816902ea011c024886d0322055a0bac29b0d0a003439d841703c605d432141e3822a2f9473040498092149414d868b0b3e1a0c2f58031001a036c7cc826b022206440b38833054e20fa0c9c0af03c206bc0c940af835e00c400680ae83c30784154800d115a06bc0068115199a1a0c2f587b501b6332a0d7c2b102e2078408a8ccd0d0617ac00682ab035e3dcc43441e1801a271a0d7c00d115901be0378f66831f14dc0c7807e80eb01d46d0884e833333240c682a4831f002c70e40cd801603060be8752815b14dc00580ac801b00342718b8f02e1026e6b8804680831fac291400d801a2524292800d08de39244a0845d04b9003600682a9035d00360f0816905361a0431c86830cce17ac3298115035e07ac04d81f70aba0b74624819903c60ac400680c11ae20d64744803101ae0c9c133850704b2174402083c30dc1030600681e305361a0c32981e102d2334444c400d83c60a6c34181f70aba06bc08a8c490ca60ac40f0816919a2063c0cc82dd1fb2026c1fc85f70bd61a3419d8ccb01ae35c415688cf019a00346658edb0182262c3c840cd819a1c1a006c1df08820034212821d1005078e0fb829b0d063f642ad81af0562078c14d86830bd622cc66580d71ae2026a0fbc20903ee2632104c29b13621a0a0fbc1f705361a0c31881e102d20eb41ea809b0ab21dd425741f785361a0c0fb866b09ba22ca0fbc29b0d0617ac664819508de28246ce409b81360a6c34185eb035e1004664409b83ee06540d782b1115208243ea84dd0135082602384170e5907de08a829b0d06194c70f88b2819b033435741e38ffe0bc439e41e1835e0ac4005815505361a0c70c8195048a06be1a9829b0d06194c08a8f331c3e21c20d5c409008d067e723804683370fe4209838c8327002c1c441778b4a0dfa0acc1591b3216da0acc55d03ee39f42d985b50c96184c13581e10595054608a86a682472ffc5fe83fb168503d6044801303c503ce06f8afe81ab387c6c089c8818728041fd8a4a8163070c0b840ad82fa02b203cc00b015901ce79f8988801701e4079800b00e60d940344073801601e4079806907da09e405880730d720e0417b40b181e602c4327828f018502c603c8073070a03cc1c380691fba0fb421b80e5009a068c02380f501621c5c6f5812301aa288c0848bb082472d6459c83fb16a502c612480b10f961f1c2158b7f16ce0f4c3dc40f580f201cc079806907da3a6a079c07900e60e143b0800b01e60ef46bd82af008e035c0d180f5022a048c05887cb09ee10ac1b84123886e03540188bb081eb05440238555124a0a8c716400b80e6002c2e1831d0911002e03983811b8601e400540c39b8601cc104831d076e030c2e1407980e60c446bd80f50b2a01e207ac6470b7903ce188807380e6143a03bc79d04ee227a039cf4f02460d3c03980771f220d247098d7b1ae20e6c1b2833306620fa423d802305520ab414780f301e9048e7a78da11af635c41cd836509ae0f140ac8dc305d611ec03482a709f622d45f2839b1ae2048c08a829b19a61a0c2f583d9083a13dc0ab41239c8a0c9c5f280d7054622dc135833f0bde1d3c3df81230f6d05667a784d707363ecc6ad815386da00ba0a8c32f0f523f643d14121829a0a2a079c39b190603cc7238fcb02410536692819301ed04f61b0809e827319bc1b0838e81e7013c0ac840a808f011c15780f311b504de1d280df06e9046e1f1816882333ddc0b840f3808e03cc158885c81e7269c0f582c3008e0d540b88191109a03ca087c2ab114503ce15588a680db0b940b44047835e011c0b4806d01e6135c067807e81e71e9c036840712b501b60d588db134a011c0b481af00da14cc7d484c5133901b63d3806d035e06ac0bb83550425020e26285331f5101b63d380db134e06ac46d816715760aa4453404782a226943d380db1db20f9c036813902ce3a5c2b68cef0a7a3e647cb818d042a1a0c340868b04ae096408c85b10bd618e42cf895d021e0444085819b008e054c09b811b0b4e16ac2d485970c12020c07982bd0866385a09cc1ab11b501b61f38ed90f4e036c0d584b3053616bc341868b0ca616c42f582711c32167c76d8fc9031a066408c8229021e04440858047033e0ddc16e855d027a04e4036814d14c215fa0cfc5830b4e027409b814d023505463d3815105ce0ef40a881af05ce0c2c0d580a5094e0be415d819f02ce0b8402489d885c30be40a882e705c20c8c0d785c3061200f450342e186160b9c0af819f02ce054417c88110b7a00e45ba82e305c21fba185c3d712e9067e17381ab0616067c1eb88d2833f0c8c0d586f302a20be415d87dd00920edc2de803d144206540c888d9033e20f2185c2e701b6054417c81ab11a60aec18587dc85cf05c407480db02a206bc17c804905ce0f7c4ad42e78efa27ba0a8c1ab02a21e9c114c16711b505460a8804902e105460d783eb01d205444f382f91c7506be0d7822913310a9608a85c31d22) (ReplayFast.packedGroup 6 0x60e0768c3502f903060ca800080b301641498b3501fa298a052cfbb014902f60c180bd085203020a8c411082a05420b4c30f02d109e617f816884ef12c40b44271896e05a2133c2fd02d10976182816884b30f5c0b44257879e05a2122c3f9087d088e1fc843a82530fe40944047881a011a10ec40f008d047e08f8046842f14b41cc40a38446087400582170286105c0518046845315747ab422382ae108c0a1421d80e210840a14219897604b210bc143083a03b210acca300a6374c043872e821f0064056812d021e0002109c8ab0f9606020bfc17f068d082634f830083ef027c1f8410f8976043a000c001138901de0008076825f000409741ed80021ada00bc001002d02ce00080b283cf00044e541e3800213e20f0c0010c2d077600087b0835f000443941a18002284a0cec0010431066e0008602828b00040a24199800239920c9c00105d1063e00089d4831700044a141838002266a0bec001132105d6000898082bb0004477415b800221420abc001128d05460008934828700043e1412d8002274208ec00110350456000882e821f000436340ed800226da067c00113ad0336000894a818300044ca40bd800226ea05bc001111d02d60008838815f000445b40ad80021bb2047c0010fb101fe00087f680f7000442d40798002202a03ac0010fa101c6000896a80df00047c9406b80020c52033c00110ed0176205804680ab0474023404984fe26f201ec39b008d00c612d8522805324ec20d89aa801b21bc11f88e8800300340be803d0092011c006803d005201d40c68001006214dc03c829b0d0617ac143868507c20672018c2ab005300a4153829b0d0617ac01e8001001a045445a80cd031e01ac0188495031a0a1c2f28e0b0a26015201ec029054e017414d8683007a17ac1d0889880bb00040c540558c4619aa01ec2af00530004006802900ba0ac402a803d05361a0c33582a911690156047818d05361a0c6d880550552144a02ec02905361a0c2f5800d00ce0aa443f819905620174467406780520ac4033406b811e06341f04067801a00a4154829b0d1a185434185f70bd601740ba8067025a06644b64067801a00a4154819a80bb000401482a90a6e0e9402e806f09e63aac455405d83ba1f12014c00102e200a4033873500ba0f6c78e8faf00d60ea415583c70e9901ae14d868d0c2a04545c8806b18da1334438405d80ce01747794067801a045401480011cc2019c14d86810d0617ac292807103be0eec6b88393074605740874071801a04540148e6100ce023c0c6829b0d0617ac72b40678002077c02ec0cd001900a6000829b0d0617ac00681711e1e053c014807f0cd600f606681de80533c3c14d8683011e063402a808f031a21940338948800300a402e8537022a00340be8029099200c400080ad055e07b2000c0710052003429b8001031e002c05a8f9102fa00f46a584c90ff1000600080711e1e05c403d829b0d0617ac335807f8a1a154c782887480f70f942ad8f0f0f8a39b44b640718052000400682b1019a00c44b68faf0f8900a60068029011e0634000829b0d0617ac66482a9117100a6000800d011e06344a4807b0052053c033c29b0d06175c03385eb199201c43e2407b801a00044a4829b0d0617ac047818d10ea3f6c6648751055620ea014c29b0d0617ac006808f031a00040b88cc91e0a1434018802900e30aac45c402980022514014800d011e045452782a702b500a6006808f031a00044a4804709be268c20a8222800304542a8852500e2054400080291de61662014c001008e054400680bd049201c40b8802900fe370c0a183850692002c658803b00f60c9c043808b016e0ce4218801f01da1e9407b8a0a80ff03040064029801a14dc0148e1c800301c4000800d0a6e01fc0c7815680ff0004014c15100e2003403f81431962060c243818f017a00a2000c00d015e0ecc03880cf017a054403881a1001a02bc1d980310982064c0a18cb10001068600680af02a201c429b8ed30076064c0a183b0832704540f040af82a201c400681a11da600f40c98071006202ba0d0c0bd02a201c400681150a6e06bc01881a103d907867798a76834305c4006807102a202f40d781a102f6092408a87370156061c5f341af9c9e064e2928551022a1d0441a8996817b054408a8ccd0d0617ac0b880bd04d606441538f8a817b02f40a88071001a035c0aa80b5054e064a05ec15100e2003408a8e611de60cdc0c780bd0169064e2ae81150aa20034047883502b6064a0a8c2ad02a1064e047818d119a079a0a8c071055205442ae819300de13cc646889c80df045466686830bee17ac7ce82550f7a01bc3b44193801a01c408a8ccd0d1a185434185f70bd605d40c9800d0337066c2c74151801a01c41548115199a1a3430a86830bee17ac292855119aa05440ba8423032622340cdc0cd1131064e0cc812d119d05d63af81990f1d05462928551022a335466686830bee39b43de87690ebe399c4c5806b18da0e9c268829480e30ac40a8807102ea31941bc4175801a0ac40388047015a064c155817483270454006853704fa3d520bac3a9033622620a8c00d022a023c0c68f5502a23bcc08a85250aa2335415588f882a30454006808f031a3d5466686850aa20124155888d14be0d0c41b40b7822a3334341863d02a2))) (q (ReplayFast.packedGroup 6 0x380a03fc00f1c7627aa03ec00106b6187c2a28a5d01fa2cca03dc33504f901be0008c7f00de151403d807d040a000463f806f07da01ec03e8e31098d01ee0008c7f00de0fb403e82af02be0bca03ccf11071501d65d78a1f04ba2eaa004c07500ee002403c825d05c2280a03ccc1907f62d1a004c00904ce030a03bc0770012099c528407794b6097460f4075850e173c13c812680df380c000406b832a1bf2034c7650f99001e06f81f1000d019e4b1898511ca176c4e340659cf60002031c7570001017e00084a70ead010e23f800080830004327838a807f22ac3ca856b1305006e6928e0e802f05c40ca88ac800300041588016800300040a280178036010c00b803f00ce050c0fd8200807f005c03580410002019c06785510136035c0ee80ec802f010401f806b002e00f402f884e807f32540358041013601ac020803d007e017e02f8062807f010c03582ab033a063400080e301ca035c020803d002e11a40d780ab0336092401f80651b721d9c5f080b708ce2f8c1a2818480cb01440078a34807f045403a803f011d010e0358041007a000400b800b0776035c021894d07a2063413585ef0b9a05c40cd800f03a5010e020806b007a0edc00583f70082010c00b806b031604b42a9803d07760edc35c8069069e0d341c1844d064e38e408f80e71da2376470d845903261354332806480d3005c0358041007a0eec19186b900863e440008ee9010a00e4044826101ce1dec0d482b503ce064c0ac404380020aca020c18b00820a8c020817d008610c406740438aaa1a4c31d812d07fa055a020c041055601ac005875300d6005c0058e1b1c6e24a4021834d06be00b2032c2ab014619da020c0cf008202bc2bb817c8083000400b806b01461054020807b02b602d4059852d0862253463a8255031a3bea020c0af082a028c00b806b007e06344a68156802f00040208145002d01061588016807f01ac66485e9187e095415b86730e16044c03c852d18ea109c218819e803700040ae401780d20006153806b003600f40008017055a04b429a847b0312019c0578171031607f40eb8db90472048c007809b00ca19c46e989e080370abc0be8001019e10c41144001854e006c01f806f034201fc05e8151057a00041c98c4d02590006037803f034201fc0a882bd019e078400080170a6a01ac096810f08ba0ca417580770082060a03bc06b04a60ffc10b807702e901fe01f806f034201ac04d80d7015a005c0f082eb013600f429a809901dd006e01f806f00d6006c01e8713007e01bc0d080b9018201e403f8115023a106c34c40b980de00fc0d080af03da060200dc1a1033a054400d80c1046d006e03c811d14da006a037c0171b86387400b8dc308c60e5c0c6803f00d6005c6e181e107160fdc2c383b714b200f4007815100de04ba01fc06b00160b9200cc03d08d2026a00bc2ad00d6066400b84a700320fa42238db9073a07cc104401983ce005c033813900d60664253819309ea006400581af01720334242851d118a11941dd803f054e03ba00bc19309ea005a0c2c1af1c59005e00b806b0332002c0d78313062e06142ca8ea100d6079c05c8d31007e063e01e81aa830b36e43f2844e819b079c0968461031e32540c6806b0332002c0d780b9007e026c06b82a702ae38b4121841b115500fe0968223017a0b3c0a88c2b0ac60ca40664017833204e4035819309ea309c0f3812d08c2002c05c8ea1091e30b432f864d002e325417b836118660cf40ab401780d6064c27a801711c212140c283e90632231468a803f03c5066609c84c903320df42424199992a0bca09cc139014612a400081710e5604b209cc4a900020aac0b88219015d04be0c0808e81df00f4077411981263202038cfd1053501ae035807102320abc0518da502f9046615380ae80d704bc08c80a300d606647438138825f01ac08c8071028604b42a9806703f6186208cc15d055602bc09780af056204640334139855202ba035c12d09c205f4033806b055a050c15480af019e04bc29681390aca1334161413982ba1a940f286a882473dcc0c88c9c81df03bc152401b8882054400d409987fe010203ecfbb098604e426184bf00fa31fc2a2853109220abc04c809f012a1bc44fc409998b60d241da815f054e340407782a504fa048c13c866c80fb31fc2a28fbb00fa328c1568dd300a638f40c38051059a021c045801300220abc153809907760f24098803d03661d2427b84390d85045e08b817085cb316c1a4813982720e2a171c51f0a360dbc25242a5854a08720acc14302ba033c0b384ec81db028c0a1815d02b203b2093cb4b18620fec61440ef818e049c53780ee85c329541fd8a5a85bb2dec5bc83fb167d06a66a58e1a815b06a474380ac84ff185478f40b7816e07b4743420180ce055c21181af031e38b4100827f0335051615481448587066414242bd80fe02dc0608180854b3c8c02e42a3882a055a031c06304390a6e229889704890a5601e83b684fb09f46004293818e3ef20c1c0a30aaa0ca46258182851f0fa447f817b004508de0c080ae830b0bdc00f8015030908a613f82a7028602bc11b817c832f116c114819684ff0abc13f8154849b1484126428794ca0c1c502427f81ae09fc1dd85190a42115213fc0d7088d03e659580f916d509f660383fb1689) (q (ReplayFast.packedGroup 6 0xe478c8e8b06d5009600084c50c9e009401d817b0c5a297410d802a807701bc000803b14ba287c0e58a37044e092469689cf0906164201dcca901123ed478c80cb01921772012c001098a00940668b8b175e287c0e280ce804b0004037864f098a00941248d4b1f6a00ea012c2b1004900ee52e8a2d038a28da012c07d000100860008003004200ec0b8802500e60ac433d807d8c9e03a2039c0cd1716071c5d7402580de0924012803b177600840898bf280770094026803b04ea2c9407e8b64807700040268003008a0084039853304ea0c9424e8f5f0002000c1f68d8f008a01f401d8b1b01fa2d52039c001044e06ec78c83ed064900ee0e681708057370c4794021800200940268545098600ec015827500e601bc3c682270376008417b407397e20404592402b800201342a2802a807700940018171037e0004262803b00de09240d18b968077000402684c50a8a00ec158867a80970ac4425403b975a04245aa40258162000c012803b0002193c66283ed005500ee012817103922e2c000804d07da011413a871680572f5c0848b5e804b009401d8171000201340e781c9175e2e2c2a084c3037609b4015403b9e32000a012c00302e2073c0128bd9197e0ac4074402b812e3cba012c001098a098a001c001005601cc26180031f662c02001c0c315ce047c09189ed000605ec0588adc800700040158073098a047c09189ed01862b9c0538327020e07ac0268147034e009401d8afd00061c0404e85830af6012c0e1810115ba09d4559412380560c6c03940c3823e030c63489ec8187000403980c3028d047e56a811f02e22b9c000806f005601cc26184c51f6206540248b08823f05c4000823915aa041c0158073098607240de89ed15ba08b4651820c820f01bc000802b00e613141248ae7040e068c7998ad481f701bc0ca820680e701bc0398b070492049a050c06f0ec901ce000802b00e63cfc05082b1024501ce0378b0702e2047c5738cdd000201bc039812d00560134083843c80e704b402680731a860bda039cb0500e600ac55983bf16060c6407d412d80de2c1c3c68126824701bc3d98ac481430004037802b009a0284083c0ab1f51028605080b700e6077c0968b05085a048c573810702e201ac4d5412382462c1a096c06f160e0464141824f024f2b9c091c11f02e101ce0378b07005605c408f8ae7020e01cc562816f11a901ce4c284ab00e625fa08fc1c5039e072c56e89ed0c5a2b52039c073000104764c3842b12f504562188429137102860008fdd0057000408a8b07028e2bf401589ed00a2000408e8ae7022a2c1c0a38afd005627b40198003034a2b7400a803715aa34fc050411d800201bc57e8115160e051c01589ed0cea00543c682ee822b04545738afd04ba1acc4f64115880a2b5457e825d030e27b2083c571020d044e0e38170820f01bc3c684810a3e145c79740b7820e02dc4af811309ba259a083c107016e257c089c00100de258c0b88083001e03bc15887c10492215451b8191030e2e5a083c0ef00de000405b895f0a6605c407c88cf020e003c087c13305622152083c0011e7e25942e381058556226207cc001094e3ea413840ef80b61e3a076c05b0f05039e02d8788816f01bc073844103be233c0ed8d63056e194430a8f1f02e201bc05b87c081cf0f4c4aa40e580de2352071c5a1089503360668bd9039a072c51680cf99b60a7a066c1c1037e06f452e8cdb17e5030e08481071589030616d806d02d101760ca8048809f017410e8369009d02f6024806d145d01360268b6a80f70b6c08d895e809b01ec0268a410206187c57680c519e6316c6f58d2504fa02540cf8e8b05dd01ee000806f009a29045b581090206187c6028aed07da03146848d8f1e5a01ec6928bf9173e2a840958cdd17c60724144407b809a29040748b6b02062bb2026cb6b009a301407f810516561a3c576404d800202f406083ed018603e457680351f6a3a2c074804d018e022c2c9828300f60152061c00100de02f41f680c119462dac3478deb15da050414e816f0455030600080b907de02f66e9805100a62bb4008808701ee03e205cc54b000102d60b78a0e815b09dc4e6405f801e017c522408f800200f4047829507da026e62d8153031d023e000803d03fd01fe6e9809a80b705c403780ad119e02d44af80e902aa25b427f81670aa2226402d896300fe0aa442a405b800201bc467896d09fe2264041805b001e023a05ac06f12aa233c220816b016a095c07483f102aa2b1a05ac0b5017219244aa875b12d902e603785eb02aa1f0466580b78552226205ac06f119e05ac165860f0c22167403788cf02d611042f58955016a000407484c502aa2b2c13583030f0902d61e58962815b02b40b8806f01b6233c0b380b50df6183c2f5826b032a258a05ac06f119e02cc154896d15762262059c06f0f8102b6000806f03be03a421188cf010624640aa896d02e2052c27f800f113202b415487c0815b01bc4f482490416000c09a89e6811f052c15487c1049227a202dc06f119e0aa448c88550322016a034c06f02aa01a203fcecd1e5501be000828d055e01bc0aa8171000231fc03f82af00de03a40478779015901fe000817106ce0abc03780e902aa01fa057c06d02e502b600789ea814714ac296898881333c9c48c408f862e) (ReplayFast.packedGroup 6 0xdf2002c0b9000a052c01540058046054c00880050a3a1bc404a805e80231ac4002c005004a00440a980b907e205c40078a0d035606540bf8a1c800b0014231802300ce015a015c02500d1008e0128011000a010401a82811d76073c01580fd004600b44fc4035800a126400880350099010601280b90082019e04a802503ee02e202fc15304f6089202bc1530de1013602f8170806b019c0024025800a019c012402b825e05d40dc85c91d7100960318005004a12643584025804a02e41dd83f0804b001400884990d62040424c81531f860ac40154011800a0044033821500ce00cc02180b9063e374c026834f065a015c5758091006a0094499406781fa018a008c0b9008202e400883f080af0a741c5804d01be0262027c097039e02ea002c00501720c5c0314041829601a2002c00508de131c031400580ce00143a98056800b013c03980b900ce0fc400281530ea601040268027028207d434b807f84b606d2033c067000901ce00280b900ce0fc427a86071366316c6868fc518060d244da818e80cf033c031404f800a25fc4c989890172013c0a580e502de05c4007808700ce13ac4c640678146039405c83c503623d0c01e819f113a05f46f58230809f02e41f881df12aa03940b780cf01720f1406f81f10b36183c08582c901e20ad47c48480806f00dc0b840059356001405c814b00cd0016002898700e626e40b780b907e205c40078087019604540474005800a05140728127001e10b468680c8800b02e41f8815300fe0b3c08c803d000a2a0c0b5804f054237ac119407f81720fc406380cb019a201c08e8277001e01fc2638a44819b0454128818e81972db40b78815001e032671d8a42818f02e44c489a9022626fc2ed816f085a25840a5881d001e2db4043ca0d0506014a023c009008d015e4dc838b1ec20132012c1df01720f141c5804d004e24640b78024806f05bc6e686fd000e18dc0e4827e805b02e40a5815f05dd004605c814b0066374c0298051063e01fc043808b002200540268fbd0262015c016834a80470fc405c400d801a05c2010cd271b3e32546a580370042008a062c19110e102de2698f14816b13ac08f409183de009c4af4075830e0c340d9406f812a3ef202bc7af004e1dfa02ac15b01560572015c0fb03a9009600780068043022c277401f80b61e2a001c0210006009402a801f0056013405583b700de316c065803d1256025402b8fbd01420b7202bc04d0156056c24c83b71256025c04a80d11c1e0aac0974055809a008401280031ba602ac00f80c3076a024428f80551dfe0b8c04f805700ea03340b8409198b6362411285231a02024404a818f06f60a4c0044025804200ac1f8802480ab09b4110402582e2000c0108dd30056009200fc0210006015402680030042030c68682f304a2374c00f801505ae0b5407582f502fa063c04a8129001100ae0108003016a00ec74582f3000602d401d8f1901d200ac70d82b10ce100ae0268021016a030c001803b01d2374c131807502e2064401580b700da1f9a05bca4d039a308205ac021000602d422f8e8b1ef6113a05ac151016a0684037c06f076d02d62278e8b1a0101be1b6870e80ab117c74582f2806b050c03681ef027100ae05b896c804b003c03d8a58804305c40108003004a00ac005805513f600d45074055809a03141378d251bd633cc05580951406067c1708ddf066900d60a580ff14b100ae015804d000602ac012868f02961bdc1458ca9006a0154155818880ab052c2de4025804a000c15580e8804b00ac001802100aa28b401282631d16287c06681bd146e070c07e82f680ab00ac0018ca902a63ed406280c903120a2a015c003004200940268cc5005632a466d8ca30112022c03780e91f6a02ac7458f191ebe06ec15581e9030222d410681df17ca084c34a86350506000c06580c700aa38e416e816f1b5e050a037c04d000600ac654808b02a609b479780030296286401a81b71d2900ae00180210056052c52c804d04ea27ec07f8a0e80570094015806f0302331450f80e905621f2c05a819c80df089c78c81ba80cf01bc033408380de08aa000c08300010036037800c83af09a400040a5814a000209fc13f0001073e037892283970d5c00040d381a600020a7c06f029d02ae03780aa838f01bc10341c580de139a0e1c06f0f19070603787a4837f01bc66e41b38cc6000205dc0bb000106be0378734835701bc2f141a98c9e00020d3c687000106960378ce883430e44000419d80de1b7a0cdc06f1f61066659e8000832701bc593418b9f5200020c4c06f1ed906167758000830701bc45f41819e7e00020bececf000105ee251800082eb01bc34d4173992200020b5c06f190505a61f7800082bb153c000415b8a8e00020acc5430001055e2a0800082a714cc00041518a6200020a5c3ed0001051e037876a828b01bc3ef414380de233a0a0c06f119104e603788c6826b01bc3b4412f80de0b02096c06f11c9049e03788dc824701bc127411f80de23aa089c06f11c5041e03788e8820312fc00040fd8986000207dc06f0491033e26280008187151400040b180de20fa053c06f1081027603788de80fb01bc478407380de239a01dc3eb000100e6037887e80570004012804d198a287c51b81cb14ba150426180fb08da0004261822d041a)))) (q (q (ReplayFast.packedGroup 6 0x4f400a8017007a002c28c8199059e056c0a5839f0a42316c112806f008d005e00b800b0a32056c0a582d8802f002c28c815b029600cc1da822f013e002c28c815b0296022c029400b81020ef404083b7073a002c0b981a906360bdc04a81c3029a005c6a488f3022d005e00a8322801702041de80150006020422f825b18be0e7c0438225012a03dc0e180d30932002c33d8116802b0aac001400b81020aea001c00b02a6000c0a5815b02e606a401d889708a6012423383bd0a420e7c01e839d04060914038808d01260a2c6a2828f02e21c5c02e80588017000c0a583b7002a006c06b8003001605cc0d48393007a012c00b80271155005e2088e870aaa005c71640279996192c12a855514d21a8c3f8891f125e083c496401b8006052c1de40158006052c1de832302be000c0a58173076e0bdc4798095039e006a001c03f0006019c00a80770bd218e40a9815b078a00bc0cc8027137100fe0018067002a01dc2f4863902a6056c1e28199137200bc1e0803e80ef054c0cc82bf07b2035c7194015802a0ac409e40278782009a033c081076e054c1268014805f00bc0a981990085005600a803b008700f404d402f807a02041db4027800622ac01389b8802b000c01d802f002a045401fc03f01c9005601d802f01420b3c5bd801516ee020417d8279008500be01d82cf000626e44558153004e045400a8081076e148422f8225093202540e78120804f039440282b71eee0ac442b4015802a009c6184015802a009e71d8076802b309413c8e3b14c9000e2208015010200bc1678003027a019c050802680cf110408a842b01ca2284267879e804f2dec5c1826716ed000e62d800308820d8403c4003802a0854220802f059e020462d809701ae000c02380271bd602141a5806700ee2cda04bcc5b002a0854220802f059e02045ed82f305de02540e780091bd604a405f825f1f9d00be0178c5b031d00be220803d06da316c017401582360aec0a9815b002a025c0458095039e05c422f80d30246126424886a10de2383c0bf401582a60894177892b04be00546ed8bda8093052c1908f4d02b500ee01d84568063035c1d583bd016500a618d8a1a80330b7c15c81c68003000401484eb0aa2129c0b8811f0916033c02480a310e2065400c8e1904d6183c2f7865701aa392400582b10f7a00c437d4019800200a42758551094e05c408f848b019e0124051887101b60062051c13306a2040c0cb402989d600a40008081094e122c08f817110e2003c11f819103a6172c2f5826b01ae037c1de8a2e8053028c0b8800f0051028e02880531946061c3598013011237b4106402980520004040848b09d2028c68680a8814713ac12c898c805300a4275800102e20ad4245811f1166028c0678049043e0aa443840a3823e0204253800f01460aa44c682bb01f621c412c823f027d028e08f82b512ce037c15488710b8225a2014c4eb02e20ad412a811f0e1617b4438801985621ef2000c02902e2000413b8019016a028c0528155001e037c0878962814b122c0b882770ef2029478c82f5012e070c1a040a5801e27c2051c02900020064131817104ee13ac24580bd01e6259a014c171000209dc00c84eb12ce037c0078489030e0bb44f84001800200642458a28800300a400080b50032077c245860702de0f7404c81f10ac2362a04cc16f07ba09947024029803205c405a84eb091601244b381530316065406f86071c3205bc1ee860f0c9238142b08c788033006405280b509d6122c154898d0c0e07d4459401982e202d4275855101f600a413b8019018a026200cc0b50aa200a4245817108be0f14052815309d6367c64a8d4b003221c44c68607082210c411f86be81332e6c11f8870805302940b881a90016052c425809910d226ac0148eb6813305c416f81a3109612ac12381c517661fcc1e9829681230f3442c406780ce24da002c1cb0009023e0ac8004810f055c002408181860012039c273000901a602d874480cf10ac1b140638286020442a405f8286215404082ca80af003c4f789e905b602ca027c2db04b203b2020c081008221e2021c2bb142101060e080050156020402188610082075c00786d1047a090412c804d10aa00ec069845e809b14b415b85ed04aa369406f8e4308262aec14c859b0d4a058c086856518ea08441ae8176808707d40e040418102071c70485e9187e010443082350381010600281c71c1217a461f82b705be3d640d182910102054c07c84bb0082030c0b48ba9001e06240298a24808300140a9845708a6056c0b284270e2e31d413a82730a5605e45c44035810220da018c05b08420aa401885510aae143475888a0806300b40b3805b084205c417881950c1e1bf40c982c8805b071c4e384ff055222b2015c05b084203a40b389dd05963be430785eb0c6203646d589848047001407480ab03d60554008802301f602040b8802503460b7c567402583d6075c00789e900660144029818701ea1392011c01102aa03a404081eb01f6028455e401182e205540c8826b0be218d40a180e51b8a04d2002c063061a02e4002816900c605c400884c702a6126424884930d6200c4011817b08ee37d40df81a5016d008e0a986b1006202540e780b68023001405c816902a6010c00882f5036a025412d86f1009d004602180b902d2) (q (ReplayFast.packedGroup 5 0xce018800312d900c606f8171006a12ac0ca8e1908b600cc1e689930a5600c201ac195027500ce25581951c32116c282826b0be218d472989930063196c000848e804f003c012c02503361acc531402597ea0b4409f4021898e004200ec0fd002100660678010802b13d453140138026000c0088dd301fa00340678ca901ae05c425380e90b26212c00c40138026000c0b880630022020406f8073002a068c16f82d2802b004404080cf00e9004e00880150636000c031817100220204010805100a6004c16d8089004a007406f8ad6803b06f400e4025802202041628f64803b020406f819d15be04040dd401582e20044040801d16e22b040188b6e8023000c00881550562000c0b8801102aa005406f814300c621540c8884d0209005600184030023000c00a80250286009c0728395079a14b40a9818b02e200cc0538011032209ac09285e900da04b415584810072116477a4033800600940a180e5055200e46d28421056204d2013c003004a050c0138033002a0ac409a80dd01c900ce00180250286009c1ee81df035e002a013c09d004b00940198027002a154401a80250066009c030897f0006077c6d282a9115500d600181df026e05240c68489194100960b88003006600540a9818b05b6003c003803701f600ec155803d106e227401a8191072a049403688ad004a0bb4244403d999601043fe403b8006008c3a640378552054c0c58036800f10840b38006806f003c01982db002a00dc55d82b709fe0ac40b682850d761e6c3de81d9009900de01982db002a154444e88b3006e157426e86fd0e6222b201bc16105621d7a019c003004e00544af81530316056c1e280ef02e2003c158800302e2054c0318855032209ac42685ef0be217ac44c85cd0b3e183c12d81d1021a0b1c0d68d02805f000c0118068804f005401380030882077c0b7801507ba07c400385db0c1e011478f8c790472064c155817101d21452013c00302de2aec44c82ab01dd006e001807b03be003c003811101c603bc2cf83731e4e184c02f8e131231005e13880ae802b000c4b6807d002a264c1ca83cd02a6062c0b8800f002e0aa445c8da508420ac43e2401782e221e40a7819104d604942f7806d0b9a271c0e98065015900564c9800303be0f3401b89b880170ebc285850d1b4d00260778003802e000c00d8173002a057c62d82ef1a02063c04a82928007006c0b98015013e006c005815100060aa40b980150332022c7cf8ee90dde006c0b98015001605440af819918b6340400480428037000c013801b011e01fa013c00b0296015200bc0170775006e1db8017801614640ad814b002a) (ReplayFast.packedGroup 4 0x5600181710022020400c80050286122c04180e9028e003c16d800113de0b445864005800a008c009802f05621ed2004c00312c5001600280130562000c00c804e800b000c0b880110102004c00c800f002a001415880e913de037c00440158006006400982b101d200240aa80148047000c01781710256008c02d80e1005a00aa011c0030256016c00c800785b6001a010c4f5161900560088081014211f4563401382e2000c0098023014e004c3a68003002a004c03480190122001a00ac003002600bc3a580b1038e03ec0748b84800f003c0034013802621e4017801302e2053c0c880030022129c20189c704d600642f7800f13bd004e0b880310002122c012802100220064253808100260b6c01340138022020400c848b047e004c048800f002900860128031005e122c01081c701be004407d81a305be09ac0d385eb0052183c08482ca804b00cc018800101be000c0088081094e03ec00c848b006a063416d800f004a004c02b8a630d423c6466f40358006004404084a701f6006424582db001e0094009805714423c646a58d9f077100ce017812c806305c4018800308e500c60018143000214ac6398104805f05c4018802f05620022017c0030062050c01980010a5606546398551006a0aac0174035800612ac0a180a31061))) (q (q (ReplayFast.packedGroup 3 0x5c400480130022129c036823b0c3a0204010802708ae0dcc00a40218022129c394824680130024008801302e2129c002800f02660ac401040038006257a013c00303bd00960018142803f000c00f402380062592010c00310a9005e00188948027000c00980e7000a05c400387b48027000c0098011010205c422b837301de0044253806d0476187400ac00f0181004e00181df02e2000c077800302aa005a002c12d02e2001400880030286129c07e806d049604d415580390976047a002c1070003004c1588001005e00140964001802a000c002814301c200440408019091603a40118021000201f2011c0030305) (ReplayFast.packedGroup 2 0x9400f800303ea0aac00b400d80022732004c019000f004c00480110202020425381710002003c083802305b6001c3dd87810562003407d813e802700240088101000226bc0048011020205c400081070046037c0b7801a801307e400a8013000a0ac43b7801102e2020400482df034603ec16d8b98802b)) (q (ReplayFast.packedGroup 1 0x44c480070012000c00083cd01be0614724800b083e24fa001c001001a009c4c48003000a00244d48003004e01ac40b4005801210b404c80048007) (ReplayFast.packedGroup 0 0x1c00e80010046))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21283 : (runProg 6 (evenMask 217) (s21283,get4 s21283 0) p21283).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4109 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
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
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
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
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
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
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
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
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 12] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h12 h26 h28 h30 h56 h64 h76 h80 h84 h90 h91 h94 h98 h99 h107 h110 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u35 := (R u99 Z1765 99)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s21283 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z5154 u56 56) u84 84) u120 120),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1102 u30 30),(R Z6771 u98 98),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2321,(R Z7754 u28 28),Z2321,Z2321⟩,Z3606⟩,⟨⟨(R u7 Z315 7),(R Z5520 u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u91 Z1388 91),Z6897,(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R (R (R Z2607 u98 98) u118 118) u122 122),Z3858⟩,⟨⟨(R u12 Z555 12),(R (R (R Z5677 u56 56) u107 107) u120 120),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1832,Z7158,Z1832,Z1832⟩,(R u57 Z2938 57),Z4564⟩,⟨⟨(R u65 Z847 65),(R Z5800 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2057,(R Z7485 u80 80),Z2057,Z2057⟩,Z3373,(R Z5011 u127 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5181 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1148 7),Z6802,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u62 Z2367 62),(R Z7810 u98 98),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3663⟩,⟨⟨(R u7 Z337 7),(R (R Z5558 u107 107) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1485,(R Z6996 u28 28),Z1485,Z1485⟩,(R u99 Z2658 99),Z3880⟩,⟨⟨Z646,(R (R Z5721 u107 107) u117 117),Z646,Z646⟩,⟨Z1863,Z7218,Z1863,Z1863⟩,(R u121 Z2963 121),(R (R (R Z4711 u56 56) u117 117) u120 120)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5832 u56 56) u117 117) u120 120),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u121 Z2126 121),(R Z7528 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3439,Z5029⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5244 u56 56) u120 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1199,(R Z6843 u28 28),Z1199,Z1199⟩,Z2454,Z3739⟩,⟨⟨(R u1 Z392 1),(R Z5589 u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1603 u127 127),(R Z7073 u80 80),(R Z1603 u127 127),(R Z1603 u127 127)⟩,Z2695,(R Z4151 u84 84)⟩,⟨⟨(R (R Z700 u80 80) u110 110),(R (R (R Z5747 u56 56) u117 117) u120 120),(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨Z1929,(R Z7322 u28 28),Z1929,Z1929⟩,Z3106,(R Z4919 u84 84)⟩,⟨⟨Z974,(R (R (R Z5857 u56 56) u117 117) u120 120),Z974,Z974⟩,⟨(R Z2210 u35 35),(R Z7588 u28 28),(R Z2210 u35 35),(R Z2210 u35 35)⟩,Z3500,(R (R Z5053 u117 117) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5295 u56 56) u120 120),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u121 Z1279 121),Z6879,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u57 Z2518 57),Z3799⟩,⟨⟨(R u26 Z459 26),(R Z5637 u127 127),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1723,Z7107,Z1723,Z1723⟩,(R u62 Z2781 62),(R Z4385 u107 107)⟩,⟨⟨(R u71 Z751 71),Z5774,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u99 (R u71 Z2010 71) 99),(R (R Z7434 u28 28) u80 80),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,Z3231,Z4980⟩,⟨⟨Z1070,Z6717,Z1070,Z1070⟩,⟨(R u12 Z2258 12),(R (R Z7689 u28 28) u98 98),(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3547,(R (R (R Z5124 u56 56) u84 84) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1108,(R Z6780 u80 80),Z1108,Z1108⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7764 u28 28),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3611⟩,⟨⟨(R u71 Z321 71),Z5536,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u91 Z1392 91),Z6908,(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R (R (R Z2612 u98 98) u118 118) u122 122),Z3862⟩,⟨⟨(R u12 Z564 12),Z5691,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1836,Z7166,Z1836,Z1836⟩,(R u57 Z2942 57),(R Z4589 u107 107)⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5808 u56 56) u107 107) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2074,Z7492,Z2074,Z2074⟩,Z3380,Z5015⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5189 u84 84) u117 117) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z1163 71),Z6807,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2402,Z7835,Z2402,Z2402⟩,Z3691⟩,⟨⟨(R u7 Z341 7),(R Z5565 u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u126 (R u94 Z1535 94) 126),Z7039,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,Z2668,Z3886⟩,⟨⟨Z651,(R Z5728 u117 117),Z651,Z651⟩,⟨Z1879,(R Z7248 u28 28),Z1879,Z1879⟩,(R u57 Z3021 57),(R (R (R Z4728 u56 56) u120 120) u127 127)⟩,⟨⟨(R Z915 u90 90),Z5838,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2147,Z7537,Z2147,Z2147⟩,Z3446,Z5034⟩⟩,⟨⟨⟨(R u12 Z161 12),Z5260,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R (R Z1230 u84 84) u120 120),Z6852,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,(R Z2477 u64 64),Z3759⟩,⟨⟨(R u65 Z421 65),(R (R Z5605 u56 56) u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z7079 u80 80),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R (R Z2717 u84 84) u120 120),Z4199⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5751 u56 56) u120 120) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R Z1971 u98 98) u110 110) u118 118),(R Z7375 u98 98),(R (R (R Z1971 u98 98) u110 110) u118 118),(R (R (R Z1971 u98 98) u110 110) u118 118)⟩,(R (R Z3119 u122 122) u128 128),Z4930⟩,⟨⟨Z982,(R (R (R Z5863 u56 56) u117 117) u120 120),Z982,Z982⟩,⟨Z2244,(R Z7593 u28 28),Z2244,Z2244⟩,Z3506,(R Z5062 u84 84)⟩⟩,⟨⟨⟨Z268,(R (R Z5300 u56 56) u120 120),Z268,Z268⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z6884,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,(R u121 Z2547 121),Z3805⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z5644 u56 56) u120 120),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1735,(R Z7128 u28 28),Z1735,Z1735⟩,Z2825,(R (R Z4411 u56 56) u120 120)⟩,⟨⟨(R u12 Z771 12),(R (R Z5785 u117 117) u127 127),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R u71 Z2018 71),(R (R Z7444 u28 28) u80 80),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3321,(R (R Z4988 u56 56) u120 120)⟩,⟨⟨(R Z1075 u117 117),Z6737,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z2279,(R Z7696 u28 28),Z2279,Z2279⟩,Z3563,(R (R (R Z5135 u56 56) u84 84) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5166 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1132 7),(R Z6789 u80 80),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u62 Z2351 62),Z7787,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3616⟩,⟨⟨(R u71 Z326 71),(R Z5541 u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1447,(R (R Z6936 u28 28) u80 80),Z1447,Z1447⟩,(R u99 Z2642 99),Z3868⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R (R Z5705 u56 56) u120 120),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨(R u99 Z1849 99),(R Z7191 u80 80),(R u99 Z1849 99),(R u99 Z1849 99)⟩,(R u57 Z2946 57),(R (R Z4617 u107 107) u127 127)⟩,⟨⟨(R u26 Z875 26),(R (R (R Z5814 u56 56) u107 107) u120 120),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R Z2082 u120 120),(R Z7502 u28 28),(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3386,(R Z5020 u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5225,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u71 Z1171 71),Z6816,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2413,Z7846,Z2413,Z2413⟩,Z3708⟩,⟨⟨(R u71 Z361 71),(R (R Z5578 u56 56) u120 120),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u126 (R u94 Z1546 94) 126),Z7044,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,Z2676,Z4083⟩,⟨⟨Z657,(R Z5734 u117 117),Z657,Z657⟩,⟨Z1899,Z7263,Z1899,Z1899⟩,(R u121 Z3046 121),(R Z4911 u84 84)⟩,⟨⟨Z940,(R Z5846 u127 127),Z940,Z940⟩,⟨(R Z2160 u58 58),Z7561,(R Z2160 u58 58),(R Z2160 u58 58)⟩,Z3452,Z5040⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),Z5266,(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z6860 u98 98),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,(R (R Z2502 u80 80) u110 110),Z3764⟩,⟨⟨(R u65 Z428 65),(R Z5616 u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u1 Z1666 1),(R Z7085 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2732,(R (R Z4241 u56 56) u120 120)⟩,⟨⟨(R u7 Z720 7),(R Z5756 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1977,(R (R Z7401 u28 28) u80 80),Z1977,Z1977⟩,(R u62 (R u57 Z3125 57) 62),(R Z4936 u127 127)⟩,⟨⟨(R Z991 u28 28),(R (R (R Z5869 u56 56) u117 117) u120 120),(R Z991 u28 28),(R Z991 u28 28)⟩,⟨Z2248,(R Z7597 u98 98),Z2248,Z2248⟩,Z3521,(R Z5071 u84 84)⟩⟩,⟨⟨⟨Z288,(R (R (R Z5307 u56 56) u117 117) u120 120),Z288,Z288⟩,⟨(R u91 Z1372 91),Z6888,(R u91 Z1372 91),(R u91 Z1372 91)⟩,Z2564,Z3824⟩,⟨⟨Z493,(R (R (R Z5651 u56 56) u120 120) u127 127),Z493,Z493⟩,⟨(R u99 (R Z1814 u67 67) 99),(R Z7134 u28 28),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,(R Z2850 u56 56),(R Z4436 u107 107)⟩,⟨⟨Z782,(R Z5790 u107 107),Z782,Z782⟩,⟨(R u71 Z2023 71),(R Z7457 u80 80),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3328,Z4994⟩,⟨⟨Z1082,Z6746,Z1082,Z1082⟩,⟨(R (R Z2290 u76 76) u107 107),Z7723,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,Z3569,(R Z5141 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z5175 u56 56) u84 84) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z1141 7),Z6794,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u62 Z2360 62),(R Z7803 u98 98),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3633⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R Z5548 u56 56) u120 120),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R Z1470 u30 30),(R Z6972 u28 28),(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R u99 Z2649 99),Z3876⟩,⟨⟨Z623,(R (R Z5714 u56 56) u120 120),Z623,Z623⟩,⟨(R u99 Z1853 99),Z7206,(R u99 Z1853 99),(R u99 Z1853 99)⟩,(R u121 Z2956 121),(R (R Z4663 u56 56) u120 120)⟩,⟨⟨(R u26 Z884 26),(R (R Z5820 u56 56) u120 120),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R u57 Z2095 57),Z7518,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3427,(R (R Z5025 u107 107) u117 117)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5233,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1182,Z6835,Z1182,Z1182⟩,(R Z2449 u107 107),Z3716⟩,⟨⟨(R u71 Z367 71),(R (R (R Z5585 u56 56) u120 120) u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1574 u27 27),(R Z7068 u80 80),(R Z1574 u27 27),(R Z1574 u27 27)⟩,Z2686,(R Z4105 u117 117)⟩,⟨⟨(R Z675 u30 30),(R Z5739 u117 117),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R Z1923 u117 117),(R Z7293 u80 80),(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R (R Z3092 u58 58) u64 64),(R Z4915 u84 84)⟩,⟨⟨(R u91 Z961 91),(R (R (R Z5851 u56 56) u120 120) u127 127),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R (R Z2186 u98 98) u122 122),(R Z7578 u28 28),(R (R Z2186 u98 98) u122 122),(R (R Z2186 u98 98) u122 122)⟩,Z3469,(R Z5047 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z5282 u56 56) u107 107) u120 120),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z6874,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,Z2507,Z3784⟩,⟨⟨(R u26 Z446 26),Z5626,(R u26 Z446 26),(R u26 Z446 26)⟩,⟨(R u65 Z1703 65),(R Z7097 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2744,(R Z4251 u127 127)⟩,⟨⟨(R u71 Z745 71),Z5761,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u7 Z1992 7),(R Z7408 u80 80),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u62 Z3181 62),Z4971⟩,⟨⟨Z1038,Z6031,Z1038,Z1038⟩,⟨(R u12 Z2252 12),Z7625,(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3530,(R Z5113 u84 84)⟩⟩,⟨⟨⟨Z293,(R (R (R Z5311 u56 56) u120 120) u127 127),Z293,Z293⟩,⟨(R u91 Z1379 91),Z6892,(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R Z2581 u58 58),Z3835⟩,⟨⟨(R u12 Z547 12),(R Z5663 u107 107),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1818,Z7141,Z1818,Z1818⟩,(R (R Z2874 u117 117) u120 120),(R (R Z4504 u56 56) u120 120)⟩,⟨⟨(R u1 Z823 1),(R (R Z5795 u107 107) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z2053 u56 56),(R Z7474 u80 80),(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3351,Z5005⟩,⟨⟨Z1095,(R Z6754 u28 28),Z1095,Z1095⟩,⟨Z2295,(R Z7736 u28 28),Z2295,Z2295⟩,Z3593,(R (R Z5148 u84 84) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5156 u84 84) u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1103,Z6774,Z1103,Z1103⟩,⟨Z2332,(R Z7758 u28 28),Z2332,Z2332⟩,Z3608⟩,⟨⟨(R u7 Z317 7),(R (R Z5529 u56 56) u120 120),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u91 Z1389 91),Z6898,(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R (R Z2608 u118 118) u122 122),Z3859⟩,⟨⟨(R u12 Z557 12),(R Z5678 u107 107),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1833,Z7163,Z1833,Z1833⟩,(R u57 Z2939 57),(R (R Z4579 u56 56) u120 120)⟩,⟨⟨(R u65 Z849 65),(R (R Z5801 u107 107) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2058,(R Z7486 u80 80),Z2058,Z2058⟩,Z3375,(R Z5012 u107 107)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R Z5182 u84 84) u127 127),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u7 Z1149 7),Z6803,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u62 Z2368 62),(R Z7813 u98 98),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3670⟩,⟨⟨(R u7 Z338 7),Z5559,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1487,(R Z7001 u98 98),Z1487,Z1487⟩,(R u99 Z2659 99),Z3881⟩,⟨⟨Z647,(R (R (R Z5722 u56 56) u107 107) u120 120),Z647,Z647⟩,⟨Z1864,Z7239,Z1864,Z1864⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z4723 u56 56) u120 120)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5834 u117 117) u127 127),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u121 Z2128 121),(R Z7530 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3441,Z5030⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5245,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1203,(R Z6845 u28 28),Z1203,Z1203⟩,Z2463,Z3749⟩,⟨⟨(R u1 Z398 1),(R (R Z5595 u56 56) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1606,(R Z7076 u80 80),Z1606,Z1606⟩,Z2700,(R (R (R Z4177 u56 56) u84 84) u120 120)⟩,⟨⟨Z705,(R Z5748 u117 117),Z705,Z705⟩,⟨Z1931,(R (R Z7354 u28 28) u98 98),Z1931,Z1931⟩,Z3107,Z4926⟩,⟨⟨Z976,(R (R Z5859 u117 117) u127 127),Z976,Z976⟩,⟨(R Z2213 u35 35),(R (R Z7589 u28 28) u98 98),(R Z2213 u35 35),(R Z2213 u35 35)⟩,Z3501,(R (R Z5054 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5296,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 Z1280 121),Z6880,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u121 Z2535 121),Z3800⟩,⟨⟨Z473,Z5638,Z473,Z473⟩,⟨Z1724,(R Z7118 u28 28),Z1724,Z1724⟩,(R u62 Z2789 62),(R Z4388 u107 107)⟩,⟨⟨(R u12 Z764 12),(R (R Z5776 u56 56) u120 120),(R u12 Z764 12),(R u12 Z764 12)⟩,⟨(R u71 Z2012 71),(R Z7435 u80 80),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R Z3232 u64 64),Z4981⟩,⟨⟨(R Z1072 u117 117),Z6719,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u12 Z2260 12),(R Z7692 u28 28),(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3548,(R Z5127 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5163 u84 84) u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u94 Z1116 94),(R Z6782 u80 80),(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7772 u98 98),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3613⟩,⟨⟨(R u71 Z322 71),(R Z5538 u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u91 Z1393 91),Z6920,(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2613,Z3863⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R (R Z5695 u56 56) u120 120),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨Z1837,Z7168,Z1837,Z1837⟩,(R u57 Z2943 57),(R Z4596 u107 107)⟩,⟨⟨(R u65 Z856 65),(R (R Z5810 u107 107) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z2077 u120 120),Z7496,(R Z2077 u120 120),(R Z2077 u120 120)⟩,Z3382,Z5016⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z5190 u56 56) u84 84) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z1165 71),(R Z6808 u28 28),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2404,Z7841,Z2404,Z2404⟩,Z3692⟩,⟨⟨(R u7 Z342 7),(R (R Z5569 u56 56) u120 120),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u126 (R u94 Z1536 94) 126),Z7041,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,Z2670,Z4067⟩,⟨⟨Z652,(R (R Z5729 u56 56) u120 120),Z652,Z652⟩,⟨Z1893,(R Z7252 u28 28),Z1893,Z1893⟩,(R u57 Z3029 57),(R Z4904 u84 84)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5840 u56 56) u120 120),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2151,(R Z7541 u98 98),Z2151,Z2151⟩,Z3447,Z5036⟩⟩,⟨⟨⟨Z164,Z5262,Z164,Z164⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z6857 u98 98),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,(R Z2480 u64 64),Z3760⟩,⟨⟨(R u65 Z422 65),(R Z5607 u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z7080 u80 80),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R (R Z2718 u84 84) u120 120),Z4215⟩,⟨⟨(R u7 Z714 7),(R Z5752 u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1972 u98 98) u110 110),Z7390,(R (R Z1972 u98 98) u110 110),(R (R Z1972 u98 98) u110 110)⟩,(R (R Z3120 u122 122) u128 128),Z4931⟩,⟨⟨Z983,(R (R Z5866 u56 56) u120 120),Z983,Z983⟩,⟨Z2245,(R Z7594 u28 28),Z2245,Z2245⟩,Z3509,(R Z5066 u84 84)⟩⟩,⟨⟨⟨Z269,Z5301,Z269,Z269⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z6885,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,(R u121 Z2548 121),Z3806⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R (R Z5647 u56 56) u117 117) u120 120),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u99 Z1794 99),(R (R Z7129 u28 28) u98 98),(R u99 Z1794 99),(R u99 Z1794 99)⟩,Z2836,(R (R Z4412 u56 56) u120 120)⟩,⟨⟨Z774,(R (R Z5786 u56 56) u120 120),Z774,Z774⟩,⟨(R u71 Z2019 71),(R (R Z7448 u28 28) u80 80),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3322,(R Z4990 u127 127)⟩,⟨⟨Z1076,(R Z6738 u28 28),Z1076,Z1076⟩,⟨Z2280,(R Z7697 u98 98),Z2280,Z2280⟩,Z3564,(R Z5138 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5169 u56 56) u84 84) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1135 7),(R Z6791 u80 80),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u62 Z2354 62),Z7789,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3618⟩,⟨⟨(R u71 Z330 71),Z5543,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1461,(R Z6949 u28 28),Z1461,Z1461⟩,(R u99 Z2645 99),Z3873⟩,⟨⟨Z599,(R (R (R Z5706 u56 56) u120 120) u127 127),Z599,Z599⟩,⟨(R u99 Z1850 99),(R (R Z7192 u28 28) u80 80),(R u99 Z1850 99),(R u99 Z1850 99)⟩,(R u57 Z2947 57),Z4624⟩,⟨⟨Z877,(R (R (R (R Z5815 u56 56) u107 107) u120 120) u127 127),Z877,Z877⟩,⟨Z2083,Z7510,Z2083,Z2083⟩,Z3388,(R Z5021 u107 107)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5229,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1172 71),Z6818,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2418,Z7848,Z2418,Z2418⟩,Z3710⟩,⟨⟨(R u71 Z363 71),(R (R (R Z5581 u56 56) u117 117) u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u94 (R Z1547 u90 90) 94),Z7048,(R u94 (R Z1547 u90 90) 94),(R u94 (R Z1547 u90 90) 94)⟩,Z2680,Z4084⟩,⟨⟨Z663,(R (R Z5735 u56 56) u120 120),Z663,Z663⟩,⟨Z1902,Z7285,Z1902,Z1902⟩,(R u121 (R u91 Z3048 91) 121),(R (R Z4912 u84 84) u107 107)⟩,⟨⟨(R Z942 u27 27),(R (R (R Z5847 u56 56) u117 117) u120 120),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R Z2161 u58 58),Z7562,(R Z2161 u58 58),(R Z2161 u58 58)⟩,Z3454,(R Z5041 u127 127)⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),(R Z5267 u127 127),(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨Z1235,(R Z6861 u98 98),Z1235,Z1235⟩,(R (R (R Z2503 u80 80) u110 110) u128 128),Z3776⟩,⟨⟨(R u65 Z430 65),(R Z5617 u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u99 (R u65 Z1698 65) 99),Z7086,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,Z2735,(R (R Z4243 u56 56) u120 120)⟩,⟨⟨(R u7 Z722 7),(R (R Z5757 u107 107) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u7 Z1981 7),(R Z7405 u80 80),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u62 (R u57 Z3129 57) 62),Z4966⟩,⟨⟨(R Z996 u28 28),(R (R (R (R Z5870 u56 56) u117 117) u120 120) u127 127),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u12 Z2249 12),Z7601,(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3522,(R (R Z5072 u84 84) u127 127)⟩⟩,⟨⟨⟨Z289,(R Z5308 u117 117),Z289,Z289⟩,⟨(R u91 Z1373 91),Z6889,(R u91 Z1373 91),(R u91 Z1373 91)⟩,Z2573,Z3825⟩,⟨⟨(R Z519 u27 27),Z5655,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R (R u99 (R Z1815 u67 67) 99) u107 107),(R Z7136 u28 28),(R (R u99 (R Z1815 u67 67) 99) u107 107),(R (R u99 (R Z1815 u67 67) 99) u107 107)⟩,Z2851,Z4440⟩,⟨⟨Z811,(R (R Z5792 u107 107) u117 117),Z811,Z811⟩,⟨Z2030,(R Z7459 u80 80),Z2030,Z2030⟩,Z3333,(R (R Z4999 u56 56) u120 120)⟩,⟨⟨Z1088,Z6750,Z1088,Z1088⟩,⟨(R (R Z2291 u76 76) u107 107),Z7725,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,Z3570,(R Z5142 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5176 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u7 Z1143 7),Z6795,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u62 Z2362 62),(R Z7806 u98 98),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3635⟩,⟨⟨Z334,(R Z5551 u107 107),Z334,Z334⟩,⟨(R Z1471 u30 30),Z6980,(R Z1471 u30 30),(R Z1471 u30 30)⟩,(R u99 Z2651 99),Z3877⟩,⟨⟨Z625,(R Z5716 u127 127),Z625,Z625⟩,⟨(R u99 Z1854 99),Z7210,(R u99 Z1854 99),(R u99 Z1854 99)⟩,(R u121 Z2957 121),Z4665⟩,⟨⟨Z887,Z5821,Z887,Z887⟩,⟨(R u121 Z2115 121),Z7520,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3433,(R (R (R Z5026 u56 56) u107 107) u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5234 u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1184,Z6837,Z1184,Z1184⟩,(R (R Z2450 u107 107) u127 127),Z3733⟩,⟨⟨(R u71 Z370 71),(R Z5586 u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1578 u27 27),(R Z7070 u80 80),(R Z1578 u27 27),(R Z1578 u27 27)⟩,(R Z2689 u56 56),(R (R Z4109 u56 56) u120 120)⟩,⟨⟨(R Z677 u30 30),(R (R Z5740 u56 56) u120 120),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1924,(R Z7295 u80 80),Z1924,Z1924⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z4916 u84 84)⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z5852 u127 127),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R (R (R Z2187 u98 98) u110 110) u122 122),Z7583,(R (R (R Z2187 u98 98) u110 110) u122 122),(R (R (R Z2187 u98 98) u110 110) u122 122)⟩,Z3472,(R (R Z5048 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5283 u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z6875,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,(R u57 Z2509 57),Z3786⟩,⟨⟨(R u26 (R u12 Z452 12) 26),(R (R Z5629 u56 56) u120 120),(R u26 (R u12 Z452 12) 26),(R u26 (R u12 Z452 12) 26)⟩,⟨(R u65 Z1704 65),Z7098,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2745,Z4372⟩,⟨⟨(R u71 Z746 71),(R (R Z5765 u56 56) u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u7 Z1993 7),(R Z7412 u80 80),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u62 Z3182 62),Z4972⟩,⟨⟨Z1044,Z6107,Z1044,Z1044⟩,⟨Z2254,(R Z7633 u28 28),Z2254,Z2254⟩,Z3531,(R (R Z5118 u84 84) u107 107)⟩⟩,⟨⟨⟨Z294,(R Z5312 u127 127),Z294,Z294⟩,⟨(R u91 Z1381 91),(R Z6893 u98 98),(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R Z2582 u58 58),Z3837⟩,⟨⟨(R u12 Z548 12),(R (R Z5669 u56 56) u120 120),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1829,Z7143,Z1829,Z1829⟩,(R (R (R Z2875 u117 117) u120 120) u127 127),Z4524⟩,⟨⟨(R u65 Z840 65),(R Z5796 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z2054 u56 56),(R Z7480 u80 80),(R Z2054 u56 56),(R Z2054 u56 56)⟩,Z3353,Z5007⟩,⟨⟨(R Z1097 u30 30),Z6759,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2310,(R Z7737 u28 28),Z2310,Z2310⟩,Z3594,(R Z5150 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5158 u84 84) u107 107),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1105,Z6777,Z1105,Z1105⟩,⟨Z2334,(R Z7759 u28 28),Z2334,Z2334⟩,Z3609⟩,⟨⟨(R u71 Z318 71),Z5534,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u91 Z1390 91),Z6899,(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R (R Z2610 u98 98) u122 122),Z3860⟩,⟨⟨(R u12 Z559 12),(R (R Z5684 u56 56) u120 120),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1834,Z7164,Z1834,Z1834⟩,(R u57 Z2940 57),(R (R Z4580 u56 56) u120 120)⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5804 u56 56) u107 107) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2067,Z7490,Z2067,Z2067⟩,Z3376,Z5013⟩⟩,⟨⟨⟨Z35,(R (R (R Z5184 u56 56) u84 84) u120 120),Z35,Z35⟩,⟨(R u71 Z1158 71),Z6804,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2370,(R Z7815 u98 98),Z2370,Z2370⟩,Z3689⟩,⟨⟨(R u7 Z339 7),(R Z5562 u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1499 u125 125),Z7005,(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2661,Z3882⟩,⟨⟨Z649,(R (R Z5724 u107 107) u127 127),Z649,Z649⟩,⟨(R Z1870 u98 98),Z7243,(R Z1870 u98 98),(R Z1870 u98 98)⟩,(R u57 Z3019 57),(R (R Z4724 u56 56) u120 120)⟩,⟨⟨(R Z913 u84 84),(R (R Z5835 u56 56) u120 120),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z2136,(R Z7531 u98 98),Z2136,Z2136⟩,Z3443,(R Z5032 u117 117)⟩⟩,⟨⟨⟨Z141,(R Z5249 u107 107),Z141,Z141⟩,⟨(R Z1205 u56 56),(R Z6846 u28 28),(R Z1205 u56 56),(R Z1205 u56 56)⟩,Z2472,Z3756⟩,⟨⟨(R u65 Z415 65),Z5598,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1614,(R Z7077 u80 80),Z1614,Z1614⟩,Z2706,(R (R (R Z4179 u56 56) u84 84) u120 120)⟩,⟨⟨(R u7 Z707 7),(R (R Z5749 u117 117) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1935,(R Z7357 u28 28),Z1935,Z1935⟩,Z3117,Z4927⟩,⟨⟨Z977,(R (R Z5860 u56 56) u120 120),Z977,Z977⟩,⟨Z2242,(R Z7591 u28 28),Z2242,Z2242⟩,Z3503,(R (R (R Z5055 u56 56) u120 120) u127 127)⟩⟩,⟨⟨⟨Z247,(R Z5297 u127 127),Z247,Z247⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z6881,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,(R u121 Z2541 121),Z3801⟩,⟨⟨Z484,(R (R Z5640 u56 56) u120 120),Z484,Z484⟩,⟨Z1726,Z7119,Z1726,Z1726⟩,(R u62 Z2790 62),Z4396⟩,⟨⟨(R u12 Z769 12),(R (R Z5780 u56 56) u120 120),(R u12 Z769 12),(R u12 Z769 12)⟩,⟨(R u71 Z2013 71),(R Z7439 u80 80),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R Z3233 u64 64),Z4985⟩,⟨⟨(R Z1073 u117 117),Z6720,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u12 Z2261 12),(R Z7694 u28 28),(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3550,(R Z5128 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5164 u84 84) u107 107) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1125 u118 118),(R (R Z6783 u28 28) u80 80),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7774 u98 98),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3614⟩,⟨⟨(R u71 Z324 71),(R (R Z5539 u56 56) u120 120),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u91 Z1427 91),(R Z6922 u28 28),(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2620,Z3864⟩,⟨⟨(R (R u12 Z570 12) u28 28),(R (R Z5699 u56 56) u120 120),(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨Z1838,Z7169,Z1838,Z1838⟩,(R u57 Z2944 57),(R (R (R Z4611 u56 56) u107 107) u120 120)⟩,⟨⟨Z864,(R (R (R (R Z5811 u56 56) u107 107) u117 117) u120 120),Z864,Z864⟩,⟨(R Z2079 u120 120),Z7497,(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3384,(R Z5017 u117 117)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R (R Z5191 u56 56) u84 84) u120 120) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z1167 71),Z6813,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2407,Z7842,Z2407,Z2407⟩,Z3694⟩,⟨⟨(R u7 Z343 7),(R (R Z5574 u56 56) u120 120),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u126 (R u94 Z1541 94) 126),Z7042,(R u126 (R u94 Z1541 94) 126),(R u126 (R u94 Z1541 94) 126)⟩,Z2674,Z4068⟩,⟨⟨Z653,Z5732,Z653,Z653⟩,⟨Z1894,Z7260,Z1894,Z1894⟩,(R u57 Z3030 57),(R Z4907 u84 84)⟩,⟨⟨Z917,Z5841,Z917,Z917⟩,⟨(R Z2157 u58 58),Z7557,(R Z2157 u58 58),(R Z2157 u58 58)⟩,Z3449,(R Z5038 u117 117)⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R Z5264 u117 117),(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨(R Z1232 u120 120),(R Z6858 u98 98),(R Z1232 u120 120),(R Z1232 u120 120)⟩,Z2485,Z3762⟩,⟨⟨(R u65 Z424 65),(R Z5608 u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1657 u80 80) u128 128),Z7083,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,Z2723,(R Z4219 u107 107)⟩,⟨⟨(R u7 Z716 7),(R Z5753 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1975 u98 98) u110 110) u118 118),(R Z7398 u80 80),(R (R (R Z1975 u98 98) u110 110) u118 118),(R (R (R Z1975 u98 98) u110 110) u118 118)⟩,(R Z3121 u122 122),(R (R Z4934 u56 56) u120 120)⟩,⟨⟨Z986,(R (R (R Z5867 u56 56) u120 120) u127 127),Z986,Z986⟩,⟨(R u12 Z2246 12),(R Z7595 u28 28),(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3512,(R Z5067 u84 84)⟩⟩,⟨⟨⟨Z270,(R Z5302 u127 127),Z270,Z270⟩,⟨(R u91 Z1369 91),(R Z6886 u80 80),(R u91 Z1369 91),(R u91 Z1369 91)⟩,(R Z2556 u117 117),Z3818⟩,⟨⟨(R Z491 u90 90),(R (R Z5649 u117 117) u127 127),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u99 Z1797 99),(R Z7132 u28 28),(R u99 Z1797 99),(R u99 Z1797 99)⟩,(R Z2847 u56 56),Z4416⟩,⟨⟨(R u12 Z775 12),(R (R (R Z5787 u56 56) u120 120) u127 127),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨(R u99 (R u71 Z2021 71) 99),(R (R Z7450 u28 28) u80 80),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,Z3326,Z4991⟩,⟨⟨Z1077,Z6743,Z1077,Z1077⟩,⟨Z2282,Z7701,Z2282,Z2282⟩,Z3566,(R (R Z5139 u84 84) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5172 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1137 7),(R Z6792 u80 80),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u62 Z2356 62),Z7792,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3619⟩,⟨⟨(R u71 Z331 71),Z5546,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1464,Z6957,Z1464,Z1464⟩,Z2646,Z3874⟩,⟨⟨Z609,Z5712,Z609,Z609⟩,⟨(R u99 Z1851 99),(R Z7197 u80 80),(R u99 Z1851 99),(R u99 Z1851 99)⟩,(R (R u57 Z2948 57) u58 58),(R (R Z4639 u56 56) u120 120)⟩,⟨⟨(R u26 Z879 26),(R (R Z5816 u107 107) u127 127),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u57 Z2086 57),(R Z7512 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3390,(R Z5022 u107 107)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5231 u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u71 Z1174 71),(R Z6829 u28 28),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2429,Z3713⟩,⟨⟨(R u71 Z364 71),(R (R Z5583 u117 117) u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1553,Z7056,Z1553,Z1553⟩,Z2681,(R Z4088 u107 107)⟩,⟨⟨Z667,Z5736,Z667,Z667⟩,⟨Z1919,Z7289,Z1919,Z1919⟩,(R u121 (R u91 Z3059 91) 121),(R Z4913 u84 84)⟩,⟨⟨(R Z943 u27 27),(R Z5848 u117 117),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z2166,Z7566,Z2166,Z2166⟩,Z3456,(R (R Z5044 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5274 u56 56) u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z6869,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,(R (R (R Z2504 u80 80) u110 110) u128 128),Z3778⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5622 u56 56) u107 107) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u99 (R u65 Z1700 65) 99),Z7090,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,Z2740,(R (R Z4244 u56 56) u120 120)⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5758 u56 56) u107 107) u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u7 Z1986 7),(R Z7406 u80 80),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u62 (R u57 Z3130 57) 62),Z4968⟩,⟨⟨Z1023,(R (R Z5871 u117 117) u127 127),Z1023,Z1023⟩,⟨Z2250,Z7603,Z2250,Z2250⟩,Z3524,(R (R Z5111 u84 84) u117 117)⟩⟩,⟨⟨⟨Z291,(R (R Z5309 u117 117) u127 127),Z291,Z291⟩,⟨(R u91 Z1375 91),Z6890,(R u91 Z1375 91),(R u91 Z1375 91)⟩,Z2576,Z3830⟩,⟨⟨(R u91 Z531 91),Z5657,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R (R u99 (R Z1816 u67 67) 99) u107 107),(R Z7137 u98 98),(R (R u99 (R Z1816 u67 67) 99) u107 107),(R (R u99 (R Z1816 u67 67) 99) u107 107)⟩,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R Z4459 u56 56) u120 120)⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5793 u56 56) u107 107) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2041,(R (R Z7464 u80 80) u98 98),Z2041,Z2041⟩,Z3337,(R Z5003 u107 107)⟩,⟨⟨Z1089,Z6751,Z1089,Z1089⟩,⟨(R (R Z2292 u76 76) u107 107),Z7729,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,Z3589,(R (R (R Z5145 u56 56) u84 84) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5178 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1145 7),(R Z6796 u28 28),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u62 Z2364 62),(R Z7808 u98 98),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3653⟩,⟨⟨(R u7 Z335 7),(R (R (R Z5556 u56 56) u107 107) u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1472 u30 30),(R Z6982 u28 28),(R Z1472 u30 30),(R Z1472 u30 30)⟩,(R u99 Z2655 99),Z3878⟩,⟨⟨Z632,(R Z5717 u107 107),Z632,Z632⟩,⟨Z1861,Z7211,Z1861,Z1861⟩,(R u121 Z2961 121),(R (R Z4683 u56 56) u120 120)⟩,⟨⟨Z897,(R (R Z5825 u56 56) u120 120),Z897,Z897⟩,⟨(R u121 Z2117 121),Z7521,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3434,(R Z5027 u107 107)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5239,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1187,Z6838,Z1187,Z1187⟩,(R (R Z2452 u107 107) u127 127),Z3735⟩,⟨⟨(R Z386 u80 80),Z5587,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R Z1579 u27 27),(R Z7071 u80 80),(R Z1579 u27 27),(R Z1579 u27 27)⟩,(R Z2691 u56 56),(R (R Z4111 u56 56) u120 120)⟩,⟨⟨(R Z678 u30 30),(R Z5742 u127 127),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1925,(R (R Z7297 u28 28) u80 80),Z1925,Z1925⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z4917 u84 84) u117 117)⟩,⟨⟨Z971,(R (R Z5854 u56 56) u120 120),Z971,Z971⟩,⟨(R (R (R Z2188 u98 98) u110 110) u122 122),Z7584,(R (R (R Z2188 u98 98) u110 110) u122 122),(R (R (R Z2188 u98 98) u110 110) u122 122)⟩,Z3491,(R (R (R Z5051 u56 56) u117 117) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5289 u56 56) u120 120),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z6876,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,(R u57 Z2512 57),Z3789⟩,⟨⟨(R u12 Z453 12),Z5632,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1715,Z7102,Z1715,Z1715⟩,(R u62 Z2777 62),Z4383⟩,⟨⟨(R u71 Z748 71),Z5769,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u7 Z1997 7),(R (R Z7413 u28 28) u80 80),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u62 Z3191 62),Z4973⟩,⟨⟨Z1046,(R Z6111 u80 80),Z1046,Z1046⟩,⟨(R u12 Z2255 12),Z7641,(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3545,(R Z5119 u84 84)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z5510,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u91 Z1384 91),Z6895,(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R Z2584 u58 58),Z3841⟩,⟨⟨(R u12 Z551 12),Z5670,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1830,(R Z7147 u98 98),Z1830,Z1830⟩,(R (R Z2876 u120 120) u127 127),Z4528⟩,⟨⟨(R u65 Z843 65),(R Z5797 u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z2055 u56 56),(R Z7481 u80 80),(R Z2055 u56 56),(R Z2055 u56 56)⟩,Z3357,(R Z5008 u117 117)⟩,⟨⟨(R Z1098 u30 30),Z6763,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2316,(R (R Z7742 u28 28) u98 98),Z2316,Z2316⟩,Z3595,(R Z5151 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5159 u84 84) u107 107),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u94 Z1107 94),(R Z6779 u80 80),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z2336,(R Z7760 u28 28),Z2336,Z2336⟩,Z3610⟩,⟨⟨(R u71 Z320 71),Z5535,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u91 Z1391 91),Z6900,(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R (R (R Z2611 u98 98) u118 118) u122 122),Z3861⟩,⟨⟨(R u12 Z561 12),(R (R Z5690 u56 56) u120 120),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1835,Z7165,Z1835,Z1835⟩,(R u57 Z2941 57),(R Z4585 u127 127)⟩,⟨⟨(R u65 Z853 65),(R (R Z5806 u107 107) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2069,(R Z7491 u28 28),Z2069,Z2069⟩,Z3378,Z5014⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R (R Z5187 u56 56) u84 84) u117 117) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z1161 71),Z6805,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2401,(R Z7817 u98 98),Z2401,Z2401⟩,Z3690⟩,⟨⟨(R u7 Z340 7),(R (R Z5563 u56 56) u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u126 (R u94 Z1530 94) 126),Z7007,(R u126 (R u94 Z1530 94) 126),(R u126 (R u94 Z1530 94) 126)⟩,Z2666,Z3883⟩,⟨⟨Z650,Z5725,Z650,Z650⟩,⟨Z1871,Z7244,Z1871,Z1871⟩,(R u57 Z3020 57),(R (R (R Z4727 u56 56) u120 120) u127 127)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5836 u56 56) u120 120) u127 127),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2143,Z7535,Z2143,Z2143⟩,Z3445,(R (R Z5033 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u12 Z159 12),(R (R Z5255 u56 56) u120 120),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R Z1207 u56 56),(R Z6847 u28 28),(R Z1207 u56 56),(R Z1207 u56 56)⟩,(R Z2475 u64 64),Z3758⟩,⟨⟨(R u65 Z418 65),Z5602,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z7078 u80 80),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R (R Z2715 u84 84) u120 120),(R Z4184 u84 84)⟩,⟨⟨(R u7 Z710 7),(R (R Z5750 u56 56) u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1937,(R Z7372 u98 98),Z1937,Z1937⟩,(R (R Z3118 u122 122) u128 128),Z4929⟩,⟨⟨Z980,(R (R (R Z5861 u56 56) u120 120) u127 127),Z980,Z980⟩,⟨Z2243,(R Z7592 u28 28),Z2243,Z2243⟩,Z3505,(R Z5060 u84 84)⟩⟩,⟨⟨⟨Z267,(R Z5299 u117 117),Z267,Z267⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z6883,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,(R u121 Z2542 121),Z3803⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z5642 u127 127),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1729,Z7123,Z1729,Z1729⟩,(R u62 Z2792 62),(R Z4408 u117 117)⟩,⟨⟨(R u12 Z770 12),(R (R (R Z5783 u56 56) u117 117) u120 120),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u99 (R u71 Z2016 71) 99),(R Z7441 u80 80),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,(R Z3234 u64 64),(R Z4987 u117 117)⟩,⟨⟨(R Z1074 u117 117),(R Z6733 u80 80),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u12 Z2262 12),(R Z7695 u28 28),(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3551,(R Z5132 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5165 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1129,(R Z6788 u80 80),Z1129,Z1129⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7775 u98 98),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3615⟩,⟨⟨(R u71 Z325 71),Z5540,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z6934 u80 80),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,(R Z2634 u35 35),Z3866⟩,⟨⟨(R (R u12 Z571 12) u28 28),(R (R (R Z5702 u56 56) u117 117) u120 120),(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨Z1844,(R Z7188 u80 80),Z1844,Z1844⟩,(R u57 Z2945 57),(R (R (R Z4612 u56 56) u107 107) u120 120)⟩,⟨⟨(R u26 Z873 26),(R (R (R Z5813 u107 107) u117 117) u127 127),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R Z2081 u120 120),Z7499,(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3385,(R (R Z5018 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5192 u84 84) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1169 71),Z6814,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2412,Z7844,Z2412,Z2412⟩,Z3696⟩,⟨⟨(R u7 Z344 7),(R Z5576 u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u126 (R u94 Z1542 94) 126),(R Z7043 u28 28),(R u126 (R u94 Z1542 94) 126),(R u126 (R u94 Z1542 94) 126)⟩,Z2675,Z4081⟩,⟨⟨Z654,Z5733,Z654,Z654⟩,⟨Z1897,Z7261,Z1897,Z1897⟩,(R u57 Z3032 57),(R Z4910 u84 84)⟩,⟨⟨(R Z938 u27 27),(R (R Z5844 u56 56) u120 120),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R Z2159 u58 58),Z7559,(R Z2159 u58 58),(R Z2159 u58 58)⟩,Z3451,(R (R Z5039 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R (R Z5265 u56 56) u120 120),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z6859 u98 98),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,(R (R Z2501 u110 110) u128 128),Z3763⟩,⟨⟨(R u65 Z427 65),(R (R Z5614 u56 56) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1659,Z7084,Z1659,Z1659⟩,Z2729,Z4223⟩,⟨⟨(R u7 Z719 7),(R Z5755 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1976 u98 98) u110 110) u118 118),(R Z7400 u80 80),(R (R (R Z1976 u98 98) u110 110) u118 118),(R (R (R Z1976 u98 98) u110 110) u118 118)⟩,(R (R Z3123 u122 122) u128 128),Z4935⟩,⟨⟨Z989,(R Z5868 u127 127),Z989,Z989⟩,⟨Z2247,(R Z7596 u28 28),Z2247,Z2247⟩,Z3519,(R (R (R Z5070 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨Z271,(R (R Z5304 u56 56) u120 120),Z271,Z271⟩,⟨(R u91 Z1370 91),Z6887,(R u91 Z1370 91),(R u91 Z1370 91)⟩,Z2560,Z3823⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z5650 u56 56) u120 120),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R (R u99 (R Z1813 u67 67) 99) u107 107),(R Z7133 u28 28),(R (R u99 (R Z1813 u67 67) 99) u107 107),(R (R u99 (R Z1813 u67 67) 99) u107 107)⟩,(R Z2848 u56 56),Z4432⟩,⟨⟨(R u12 Z777 12),(R Z5789 u107 107),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R u99 (R u71 Z2022 71) 99),(R (R Z7453 u80 80) u98 98),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,Z3327,(R Z4993 u107 107)⟩,⟨⟨Z1079,Z6744,Z1079,Z1079⟩,⟨Z2285,Z7703,Z2285,Z2285⟩,Z3568,(R Z5140 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5173 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z1139 7),Z6793,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u62 Z2358 62),Z7794,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3620⟩,⟨⟨(R u71 Z332 71),(R Z5547 u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1469 u30 30),(R Z6961 u28 28),(R Z1469 u30 30),(R Z1469 u30 30)⟩,(R u99 Z2647 99),Z3875⟩,⟨⟨Z621,(R Z5713 u117 117),Z621,Z621⟩,⟨(R u99 Z1852 99),(R Z7201 u80 80),(R u99 Z1852 99),(R u99 Z1852 99)⟩,(R u121 Z2955 121),(R (R Z4640 u56 56) u120 120)⟩,⟨⟨(R u26 Z882 26),Z5817,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u57 Z2089 57),Z7517,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3425,(R Z5023 u107 107)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5232 u56 56) u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u71 Z1175 71),Z6834,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R (R Z2448 u107 107) u127 127),Z3715⟩,⟨⟨(R u71 Z366 71),(R (R Z5584 u56 56) u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1557,(R Z7058 u28 28),Z1557,Z1557⟩,Z2682,Z4093⟩,⟨⟨(R Z673 u30 30),(R Z5737 u127 127),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R Z1920 u117 117),Z7290,(R Z1920 u117 117),(R Z1920 u117 117)⟩,Z3071,(R Z4914 u84 84)⟩,⟨⟨(R u91 Z958 91),(R (R Z5850 u56 56) u120 120),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R (R (R Z2183 u98 98) u110 110) u122 122),(R Z7568 u28 28),(R (R (R Z2183 u98 98) u110 110) u122 122),(R (R (R Z2183 u98 98) u110 110) u122 122)⟩,Z3458,Z5045⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5278 u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 (R u26 Z1244 26) 57),Z6872,(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,(R (R (R Z2506 u80 80) u110 110) u128 128),Z3780⟩,⟨⟨Z440,(R (R Z5624 u107 107) u127 127),Z440,Z440⟩,⟨(R u99 (R u65 Z1701 65) 99),Z7091,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,Z2741,Z4248⟩,⟨⟨(R u71 Z742 71),(R Z5759 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u7 Z1987 7),(R Z7407 u80 80),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u62 (R u57 Z3131 57) 62),Z4969⟩,⟨⟨Z1032,(R (R (R Z5872 u56 56) u120 120) u127 127),Z1032,Z1032⟩,⟨(R u12 Z2251 12),Z7623,(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3528,(R (R (R Z5112 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨Z292,(R (R Z5310 u56 56) u120 120),Z292,Z292⟩,⟨(R u91 Z1377 91),(R Z6891 u28 28),(R u91 Z1377 91),(R u91 Z1377 91)⟩,Z2579,Z3833⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),(R (R Z5660 u56 56) u120 120),(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,⟨(R (R u99 (R Z1817 u67 67) 99) u107 107),Z7140,(R (R u99 (R Z1817 u67 67) 99) u107 107),(R (R u99 (R Z1817 u67 67) 99) u107 107)⟩,(R (R (R Z2873 u117 117) u120 120) u127 127),Z4469⟩,⟨⟨(R u1 Z817 1),(R Z5794 u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2052,(R (R Z7465 u80 80) u98 98),Z2052,Z2052⟩,Z3341,Z5004⟩,⟨⟨Z1092,Z6753,Z1092,Z1092⟩,⟨(R (R Z2293 u76 76) u107 107),Z7732,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,Z3591,(R Z5146 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z5180 u56 56) u84 84) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1146 7),Z6801,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u62 Z2365 62),(R Z7809 u98 98),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3661⟩,⟨⟨(R u7 Z336 7),(R Z5557 u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u94 Z1475 94),Z6990,(R u94 Z1475 94),(R u94 Z1475 94)⟩,(R u99 Z2656 99),Z3879⟩,⟨⟨Z644,(R Z5718 u107 107),Z644,Z644⟩,⟨Z1862,(R Z7217 u28 28),Z1862,Z1862⟩,(R u121 Z2962 121),(R (R Z4699 u56 56) u120 120)⟩,⟨⟨Z909,(R (R Z5829 u56 56) u120 120),Z909,Z909⟩,⟨(R u121 Z2119 121),(R Z7526 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3437,(R (R Z5028 u107 107) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5241,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1193,(R Z6842 u28 28),Z1193,Z1193⟩,(R (R Z2453 u107 107) u127 127),Z3737⟩,⟨⟨Z387,Z5588,Z387,Z387⟩,⟨(R u91 Z1591 91),(R (R Z7072 u28 28) u80 80),(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2694,(R (R Z4112 u56 56) u120 120)⟩,⟨⟨Z683,(R (R Z5744 u56 56) u120 120),Z683,Z683⟩,⟨Z1928,(R Z7302 u80 80),Z1928,Z1928⟩,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z4918 u56 56) u84 84) u120 120)⟩,⟨⟨Z973,(R Z5856 u127 127),Z973,Z973⟩,⟨Z2196,Z7586,Z2196,Z2196⟩,Z3498,(R Z5052 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5292,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z6878,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,(R u57 Z2515 57),Z3791⟩,⟨⟨(R u26 (R u12 Z456 12) 26),(R (R Z5635 u56 56) u120 120),(R u26 (R u12 Z456 12) 26),(R u26 (R u12 Z456 12) 26)⟩,⟨Z1718,Z7103,Z1718,Z1718⟩,(R u62 Z2780 62),Z4384⟩,⟨⟨(R u71 Z749 71),(R (R Z5771 u56 56) u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u71 Z2007 71),(R Z7418 u80 80),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R Z4976 u56 56) u120 120)⟩,⟨⟨Z1049,Z6713,Z1049,Z1049⟩,⟨(R u12 Z2257 12),(R Z7652 u98 98),(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3546,(R Z5121 u84 84)⟩⟩,⟨⟨⟨(R u7 Z309 7),(R (R Z5518 u56 56) u120 120),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u91 Z1386 91),Z6896,(R u91 Z1386 91),(R u91 Z1386 91)⟩,Z2590,Z3854⟩,⟨⟨(R u12 Z553 12),(R Z5673 u107 107),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1831,(R Z7150 u98 98),Z1831,Z1831⟩,(R (R Z2877 u117 117) u127 127),(R (R Z4544 u56 56) u120 120)⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5799 u56 56) u107 107) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z2056 u56 56),(R Z7483 u80 80),(R Z2056 u56 56),(R Z2056 u56 56)⟩,Z3372,(R (R Z5009 u56 56) u120 120)⟩,⟨⟨(R Z1101 u30 30),(R Z6769 u28 28),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2318,(R (R Z7745 u28 28) u98 98),Z2318,Z2318⟩,Z3596,(R (R Z5153 u84 84) u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21283 ok21283)
