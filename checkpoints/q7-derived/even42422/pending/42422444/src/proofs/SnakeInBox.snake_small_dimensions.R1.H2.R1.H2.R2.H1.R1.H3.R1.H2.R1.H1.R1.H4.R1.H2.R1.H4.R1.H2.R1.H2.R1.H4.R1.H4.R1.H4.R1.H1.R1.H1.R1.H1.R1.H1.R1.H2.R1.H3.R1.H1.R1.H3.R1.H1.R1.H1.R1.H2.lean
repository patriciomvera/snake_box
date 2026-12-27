import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s29904 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 119852807651339) (lf 90117) (lf 90117)) (node (lf 30239321546787) (lf 1008911876090232872) (lf 30239321546787) (lf 30239321546787)) (node (lf 5302214727) (lf 999906877268279364) (lf 5302214727) (lf 5302214727)) (node (lf 17249018049) (lf 792716002487304214) (lf 17249018049) (lf 17249018049))) (node (node (lf 1155085) (lf 126454307012636) (lf 1155085) (lf 1155085)) (node (lf 35737416622125) (lf 136347495497772) (lf 35737416622125) (lf 35737416622125)) (node (lf 120410684874907) (lf 882802288551657480) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244337) (lf 882806692772347936) (lf 3244337) (lf 3244337))) (node (node (lf 7748434236364146507923) (lf 123158187999296) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11585104749883086422042) (lf 1117012562409111604) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 128108474179749) (lf 7969714092754625363980) (lf 128108474179749) (lf 128108474179749)) (node (lf 3457381) (lf 972878685722574886) (lf 3457381) (lf 3457381))) (node (node (lf 2080595991) (lf 1026906483658752028) (lf 2080595991) (lf 2080595991)) (node (lf 5033730115) (lf 8265123235300205346880) (lf 5033730115) (lf 5033730115)) (node (lf 1007667) (lf 6493992585651732906004) (lf 1007667) (lf 1007667)) (node (lf 704523) (lf 8191237178713918963774) (lf 704523) (lf 704523)))) (node (node (node (lf 1138823) (lf 1026922976333217803) (lf 1138823) (lf 1138823)) (node (lf 26940786663461) (lf 119855223881768) (lf 26940786663461) (lf 26940786663461)) (node (lf 13826097296) (lf 792714901499052040) (lf 13826097296) (lf 13826097296)) (node (lf 3326217) (lf 972859988790263830) (lf 3326217) (lf 3326217))) (node (node (lf 647185) (lf 1032232) (lf 647185) (lf 647185)) (node (lf 3959857203) (lf 1117012562409111596) (lf 3959857203) (lf 3959857203)) (node (lf 69825364418639) (lf 122052099489800) (lf 69825364418639) (lf 69825364418639)) (node (lf 3162431) (lf 6272640672762163413028) (lf 3162431) (lf 3162431))) (node (node (lf 100066162565254) (lf 136353133035596) (lf 100066162565254) (lf 100066162565254)) (node (lf 1564735) (lf 7527136373262611120182) (lf 1564735) (lf 1564735)) (node (lf 135805726941351) (lf 1044928581433901068) (lf 135805726941351) (lf 135805726941351)) (node (lf 3252619) (lf 792726997603581994) (lf 3252619) (lf 3252619))) (node (node (lf 8191210140627843104918) (lf 8412634117704157593628) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 15369609413) (lf 8456421448) (lf 15369609413) (lf 15369609413)) (node (lf 8523817079) (lf 855765297758978068) (lf 8523817079) (lf 8523817079)) (node (lf 1026906483658555403) (lf 1044953874362466378) (lf 1026906483658555403) (lf 1026906483658555403)))) (node (node (node (lf 1409392645) (lf 1035940073810214988) (lf 1409392645) (lf 1409392645)) (node (lf 26941055131661) (lf 8456142892) (lf 26941055131661) (lf 26941055131661)) (node (lf 14497235092) (lf 972859988789870600) (lf 14497235092) (lf 14497235092)) (node (lf 3227927) (lf 6493992588950267789338) (lf 3227927) (lf 3227927))) (node (node (lf 1695879) (lf 12885426228) (lf 1695879) (lf 1695879)) (node (lf 65424633159703) (lf 100064014286900) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101321433) (lf 7231790286609372577804) (lf 15101321433) (lf 15101321433)) (node (lf 3293511) (lf 7969786163542802956324) (lf 3293511) (lf 3293511))) (node (node (lf 8043618172539944263818) (lf 126459138850916) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 864796144299327662) (lf 100064014549046) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 15235375275) (lf 1044946173620207628) (lf 15235375275) (lf 15235375275)) (node (lf 3539325) (lf 8191210149419573297200) (lf 3539325) (lf 3539325))) (node (node (lf 8265006124671624773776) (lf 112155286667304) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 48933166948361) (lf 1117012562409111638) (lf 48933166948361) (lf 48933166948361)) (node (lf 1693419988264583256) (lf 828747003898052630) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 119852807553035))) (node (node (node (lf 1237127) (lf 1026943867054456843) (lf 1237127) (lf 1237127)) (node (lf 4228243499) (lf 1035930175722176556) (lf 4228243499) (lf 4228243499)) (node (lf 66526963769417) (lf 792723697592205320) (lf 66526963769417) (lf 66526963769417)) (node (lf 3227943) (lf 882806692369694746) (lf 3227943) (lf 3227943))) (node (node (lf 1319057) (lf 125356540198966) (lf 1319057) (lf 1319057)) (node (lf 9076653869361651925142) (lf 125351037042740) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1892579) (lf 8191029985643268849676) (lf 1892579) (lf 1892579)) (node (lf 3342681) (lf 1071946878650204196) (lf 3342681) (lf 3342681))) (node (node (lf 86322065875085) (lf 837755296490553372) (lf 86322065875085) (lf 86322065875085)) (node (lf 141300197744817) (lf 1026922976333447226) (lf 141300197744817) (lf 141300197744817)) (node (lf 1957999) (lf 6051225691885624573972) (lf 1957999) (lf 1957999)) (node (lf 360459) (lf 909834889216999492) (lf 360459) (lf 360459))) (node (node (lf 12013887651) (lf 136347495333928) (lf 12013887651) (lf 12013887651)) (node (lf 42336231399437) (lf 1117012562812010586) (lf 42336231399437) (lf 42336231399437)) (node (lf 1007707) (lf 6125057705276382412822) (lf 1007707) (lf 1007707)) (lf 9060401196)))) (node (node (node (node (lf 155659) (lf 8456142859) (lf 155659) (lf 155659)) (node (lf 88858040197222780681601030) (lf 105561572507688) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7449731143) (lf 693631310173929480) (lf 7449731143) (lf 7449731143)) (node (lf 3187075) (lf 101165136658454) (lf 3187075) (lf 3187075))) (node (node (lf 81000833945388945089052676) (lf 426024) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 4362477613) (lf 1008918473160097836) (lf 4362477613) (lf 4362477613)) (node (lf 120410617757850) (lf 104465953177608) (lf 120410617757850) (lf 120410617757850)) (node (lf 3424565) (lf 999900283084193824) (lf 3424565) (lf 3424565))) (node (node (lf 10537312389) (lf 12885934144) (lf 10537312389) (lf 10537312389)) (node (lf 103916399583387) (lf 123153758814260) (lf 103916399583387) (lf 103916399583387)) (node (lf 1062977070777794724) (lf 738667309400621068) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3424615) (lf 7969849215037097885734) (lf 3424615) (lf 3424615))) (node (node (lf 6375596055) (lf 8043600157037493141532) (lf 6375596055) (lf 6375596055)) (node (lf 13624713411) (lf 1035933475868033088) (lf 13624713411) (lf 13624713411)) (node (lf 111830139851395718072385586) (lf 747678906701889556) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 14630871130) (lf 8191327250706466537534) (lf 14630871130) (lf 14630871130)))) (node (node (node (lf 1204363) (lf 105558888153099) (lf 1204363) (lf 1204363)) (node (lf 1333091880732508196) (lf 1035953265466703912) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1728595) (lf 972858889278226440) (lf 1728595) (lf 1728595)) (node (lf 3293453) (lf 1044953870872805398) (lf 3293453) (lf 3293453))) (node (node (lf 647215) (lf 12885426220) (lf 647215) (lf 647215)) (node (lf 12282388643) (lf 1117015860944044076) (lf 12282388643) (lf 12282388643)) (node (lf 123710025195679) (lf 127557845057544) (lf 123710025195679) (lf 123710025195679)) (node (lf 3408193) (lf 7969741127546529169444) (lf 3408193) (lf 3408193))) (node (node (lf 85231410240267290920763402) (lf 15435874390) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 69823350956079) (lf 918834384642572342) (lf 69823350956079) (lf 69823350956079)) (node (lf 1108013067185963174) (lf 7969786150348663422988) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3449251) (lf 882798990151155754) (lf 3449251) (lf 3449251))) (node (node (lf 10625612834976808796176) (lf 8265123215508996046876) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1026932878448541828) (lf 125352782102600) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 8523800679) (lf 972858889278636052) (lf 8523800679) (lf 8523800679)) (lf 3489988619))) (node (node (node (lf 10000375941) (lf 125353386082390) (lf 10000375941) (lf 10000375941)) (node (lf 11068262641749675245580) (lf 981884780365135916) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 52232775721031) (lf 747682203089190920) (lf 52232775721031) (lf 52232775721031)) (node (lf 3162395) (lf 1044925283838492698) (lf 3162395) (lf 3162395))) (node (node (lf 7600842271574581133446) (lf 14630469684) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 105015777091751) (lf 1035930175722176564) (lf 105015777091751) (lf 105015777091751)) (node (lf 141302345490593) (lf 8191020978444014092300) (lf 141302345490593) (lf 141302345490593)) (node (lf 3162443) (lf 972878685588357156) (lf 3162443) (lf 3162443))) (node (node (lf 18143888236565) (lf 16644030584) (lf 18143888236565) (lf 18143888236565)) (node (lf 860289795624386718) (lf 9150566945342316298294) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 129757540335786) (lf 1071984264059142156) (lf 129757540335786) (lf 129757540335786)) (node (lf 3441023) (lf 8191237171017337569328) (lf 3441023) (lf 3441023))) (node (node (lf 2617548835) (lf 125351036813352) (lf 2617548835) (lf 2617548835)) (node (lf 1663051) (lf 1117015860944044118) (lf 1663051) (lf 1663051)) (node (lf 136905775456441) (lf 8191048005539336503318) (lf 136905775456441) (lf 136905775456441)) (lf 136347495235595))) (node (node (node (lf 9740205138888510980100) (lf 125352782102539) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7449600047) (lf 105558888153132) (lf 7449600047) (lf 7449600047)) (node (lf 16711950553) (lf 90164651393032) (lf 16711950553) (lf 16711950553)) (node (lf 3424553) (lf 1044953871141240858) (lf 3424553) (lf 3424553))) (node (node (lf 1812111379) (lf 12482838586) (lf 1812111379) (lf 1812111379)) (node (lf 136902151184567) (lf 981896874993221684) (lf 136902151184567) (lf 136902151184567)) (node (lf 1859747) (lf 828747003226963980) (lf 1859747) (lf 1859747)) (node (lf 3490139) (lf 8781623046772594769956) (lf 3490139) (lf 3490139))) (node (node (lf 103914654638229) (lf 981870486713892892) (lf 103914654638229) (lf 103914654638229)) (node (lf 106115288670369) (lf 981886981804605498) (lf 106115288670369) (lf 106115288670369)) (node (lf 13503584176538181550126) (lf 693635711173345300) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 12214951990) (lf 118759604551750) (lf 12214951990) (lf 12214951990))) (node (node (lf 29140078370853) (lf 918834384642424872) (lf 29140078370853) (lf 29140078370853)) (node (lf 12249124504285601103884) (lf 1117015861346893920) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 893021) (lf 738672806958759958) (lf 893021) (lf 893021)) (lf 125351036813323)))) (node (node (node (node (lf 548883) (lf 981884783653765174) (lf 548883) (lf 548883)) (node (lf 100617059360931) (lf 1008918473160097832) (lf 100617059360931) (lf 100617059360931)) (node (lf 1958095) (lf 101164465094664) (lf 1958095) (lf 1958095)) (node (lf 3449251) (lf 855766397270605846) (lf 3449251) (lf 3449251))) (node (node (lf 112710479093893) (lf 589864) (lf 112710479093893) (lf 112710479093893)) (node (lf 105564995960976) (lf 112158642372652) (lf 105564995960976) (lf 105564995960976)) (node (lf 6510321741) (lf 118759604551688) (lf 6510321741) (lf 6510321741)) (node (lf 3424567) (lf 8191237162221244547104) (lf 3424567) (lf 3424567))) (node (node (lf 10256632915856606773254) (lf 15033172040) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 855787295844221082) (lf 1117019159478976564) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 13208400242012121219110) (lf 747674508655378444) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3309935) (lf 972868784883286054) (lf 3309935) (lf 3309935))) (node (node (lf 12819112095) (lf 8412553052910864777244) (lf 12819112095) (lf 12819112095)) (node (lf 15235375299) (lf 1026932871938015304) (lf 15235375299) (lf 15235375299)) (node (lf 1859795) (lf 7453250299084138692628) (lf 1859795) (lf 1859795)) (node (lf 15435874315) (lf 8191327254005001420868) (lf 15435874315) (lf 15435874315)))) (node (node (node (lf 1597587) (lf 105561572507659) (lf 1597587) (lf 1597587)) (node (lf 90067113590792198824411146) (lf 105557411659820) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1728659) (lf 720658405899026440) (lf 1728659) (lf 1728659)) (node (lf 3244303) (lf 6272613645666841002010) (lf 3244303) (lf 3244303))) (node (node (lf 1302673) (lf 14630469676) (lf 1302673) (lf 1302673)) (node (lf 29140480991253) (lf 125352782102572) (lf 29140480991253) (lf 29140480991253)) (node (lf 1008928926708908190) (lf 5682263784414951669772) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3522881) (lf 765702101304426532) (lf 3522881) (lf 3522881))) (node (node (lf 120407194837147) (lf 125358956118106) (lf 120407194837147) (lf 120407194837147)) (node (lf 96114251522628260181950494) (lf 918834385313693750) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 136355080093924) (lf 999900281742016524) (lf 136355080093924) (lf 136355080093924)) (node (lf 3187075) (lf 909828291610361904) (lf 3187075) (lf 3187075))) (node (node (lf 123705863954589) (lf 9150593952646429409308) (lf 123705863954589) (lf 123705863954589)) (node (lf 56630687899719) (lf 8486484170782192386124) (lf 56630687899719) (lf 56630687899719)) (node (lf 7986798647) (lf 1044946174157078548) (lf 7986798647) (lf 7986798647)) (lf 102263909990440))) (node (node (node (lf 13221666949) (lf 8456421387) (lf 13221666949) (lf 13221666949)) (node (lf 11068532857727317475340) (lf 100064014286892) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 52232641372183) (lf 909811792090447880) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293467) (lf 8191102050933888303130) (lf 3293467) (lf 3293467))) (node (node (lf 3288473613) (lf 16643981364) (lf 3288473613) (lf 3288473613)) (node (lf 135802102669463) (lf 105558888153140) (lf 135802102669463) (lf 135802102669463)) (node (lf 17248821409) (lf 6124994649384040972300) (lf 17248821409) (lf 17248821409)) (node (lf 3391821) (lf 7969849213937586257956) (lf 3391821) (lf 3391821))) (node (node (lf 51129237069845) (lf 864776894657396764) (lf 51129237069845) (lf 51129237069845)) (node (lf 175926223028256) (lf 8486529194683838267446) (lf 175926223028256) (lf 175926223028256)) (node (lf 893005) (lf 6124994653782087483412) (lf 893005) (lf 893005)) (node (lf 1105931) (lf 8191327243009885143088) (lf 1105931) (lf 1105931))) (node (node (lf 6644097059) (lf 100059182432296) (lf 6644097059) (lf 6644097059)) (node (lf 12175256455500754599946) (lf 136347898544214) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 141303956054201) (lf 6493974572352735019030) (lf 141303956054201) (lf 141303956054201)) (lf 9328558124))) (node (node (node (lf 106507) (lf 10469408796) (lf 106507) (lf 106507)) (node (lf 16040468655) (lf 1035933474257109036) (lf 16040468655) (lf 16040468655)) (node (lf 104576584825608357357961290) (lf 101166210138120) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3309867) (lf 828753601639006240) (lf 3309867) (lf 3309867))) (node (node (lf 10403094675) (lf 123157785346106) (lf 10403094675) (lf 10403094675)) (node (lf 16644513974) (lf 112158642372660) (lf 16644513974) (lf 16644513974)) (node (lf 13134604253569890156580) (lf 7969687071156861091852) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3318163) (lf 828759099599880230) (lf 3318163) (lf 3318163))) (node (node (lf 846764701413228684) (lf 85770363043868) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 7121298999747529801888) (lf 918839882200711232) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 24696963180) (lf 6051252713483388846100) (lf 24696963180) (lf 24696963180)) (node (lf 12886007872) (lf 972888582535184458) (lf 12886007872) (lf 12886007872))) (node (node (lf 11074289796) (lf 918836583665713192) (lf 11074289796) (lf 11074289796)) (node (lf 130305886871749) (lf 118755510910984) (lf 130305886871749) (lf 130305886871749)) (node (lf 1941693) (lf 6494001593950499291158) (lf 1941693) (lf 1941693)) (lf 100064886702132)))) (node (node (node (node (lf 1138821) (lf 1116992771199516683) (lf 1138821) (lf 1138821)) (node (lf 1035923583015338118) (lf 126450683002920) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15101190349) (lf 693635708220506120) (lf 15101190349) (lf 15101190349)) (node (lf 3211529) (lf 7969876227838769135638) (lf 3211529) (lf 3211529))) (node (node (lf 918820095354028164) (lf 15033172008) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 105564995960976) (lf 126450683002924) (lf 105564995960976) (lf 105564995960976)) (node (lf 53332690034775) (lf 972881979022753800) (lf 53332690034775) (lf 53332690034775)) (node (lf 3440955) (lf 1044946174962384928) (lf 3440955) (lf 3440955))) (node (node (lf 100615985488019) (lf 1032264) (lf 100615985488019) (lf 100615985488019)) (node (lf 12953559227) (lf 837769592020877366) (lf 12953559227) (lf 12953559227)) (node (lf 135805726957799) (lf 828755799320117260) (lf 135805726957799) (lf 135805726957799)) (node (lf 3457393) (lf 1044953871946547238) (lf 3457393) (lf 3457393))) (node (node (lf 14966579355) (lf 918820090991411228) (lf 14966579355) (lf 14966579355)) (node (lf 11953832472922519257092) (lf 123151745466440) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 991349) (lf 1044931880505704468) (lf 991349) (lf 991349)) (node (lf 1106046) (lf 999917870841004102) (lf 1106046) (lf 1106046)))) (node (node (node (lf 872488965) (lf 981896878281670732) (lf 872488965) (lf 872488965)) (node (lf 12550791339) (lf 119852807651372) (lf 12550791339) (lf 12550791339)) (node (lf 14564352149) (lf 101165136265224) (lf 14564352149) (lf 14564352149)) (node (lf 3195157) (lf 720660607472500762) (lf 3195157) (lf 3195157))) (node (node (lf 1433739) (lf 16643981356) (lf 1433739) (lf 1433739)) (node (lf 1387172460461588500) (lf 100061329932340) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 53332690018337) (lf 6272559594774731063308) (lf 53332690018337) (lf 53332690018337)) (node (lf 3162439) (lf 828759099465662500) (lf 3162439) (lf 3162439))) (node (node (lf 120409073901723) (lf 125359358771296) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115691372703) (lf 8486421108292781178934) (lf 106115691372703) (lf 106115691372703)) (node (lf 16644907236) (lf 909804095509413900) (lf 16644907236) (lf 16644907236)) (node (lf 3416479) (lf 1071957878195994672) (lf 3416479) (lf 3416479))) (node (node (lf 123708011454621) (lf 100059182366760) (lf 123708011454621) (lf 123708011454621)) (node (lf 98531217821735768159698950) (lf 8486529206778466173004) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136356019617974) (lf 5903651740395191353366) (lf 136356019617974) (lf 136356019617974)) (lf 9328721960))) (node (node (node (lf 73735) (lf 1117012562409111559) (lf 73735) (lf 73735)) (node (lf 3288719399) (lf 102260353220652) (lf 3288719399) (lf 3288719399)) (node (lf 1777753) (lf 87965628104712) (lf 1777753) (lf 1777753)) (node (lf 3244321) (lf 828759098794573850) (lf 3244321) (lf 3244321))) (node (node (lf 10805715085) (lf 12214403126) (lf 10805715085) (lf 10805715085)) (node (lf 135802505322663) (lf 105561572507700) (lf 135802505322663) (lf 135802505322663)) (node (lf 15504023779) (lf 7231799293808627335180) (lf 15504023779) (lf 15504023779)) (node (lf 3359063) (lf 909817289648947236) (lf 3359063) (lf 3359063))) (node (node (lf 51129237020685) (lf 1026906483658653724) (lf 51129237020685) (lf 51129237020685)) (node (lf 106115691389105) (lf 102260353335354) (lf 106115691389105) (lf 106115691389105)) (node (lf 7315497005) (lf 675621312663830548) (lf 7315497005) (lf 7315497005)) (node (lf 1105960) (lf 909831590682116158) (lf 1105960) (lf 1105960))) (node (node (lf 15235063971) (lf 112155286732840) (lf 15235063971) (lf 15235063971)) (node (lf 14698537163) (lf 8486529214475047567450) (lf 14698537163) (lf 14698537163)) (node (lf 1153058410315055288) (lf 720658408449245206) (lf 1153058410315055288) (lf 1153058410315055288)) (lf 105557411594251))) (node (node (node (lf 1155211) (lf 10469572636) (lf 1155211) (lf 1155211)) (node (lf 12819226791) (lf 5771952172) (lf 12819226791) (lf 12819226791)) (node (lf 104576584825607806998102042) (lf 127554489204744) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3457325) (lf 765699902281170976) (lf 3457325) (lf 3457325))) (node (node (lf 12013723795) (lf 12483280954) (lf 12013723795) (lf 12013723795)) (node (lf 34638576050203) (lf 8456421428) (lf 34638576050203) (lf 34638576050203)) (node (lf 128108474425509) (lf 6272613637970259607564) (lf 128108474425509) (lf 128108474425509)) (node (lf 3514795) (lf 855785095410728998) (lf 3514795) (lf 3514795))) (node (node (lf 2214846491) (lf 85766739230748) (lf 2214846491) (lf 2214846491)) (node (lf 9445602264933327044768) (lf 1116998268757803072) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1007735) (lf 720657308937617428) (lf 1007735) (lf 1007735)) (node (lf 1138760) (lf 1071975470918910040) (lf 1138760) (lf 1138760))) (node (node (lf 125355399856260) (lf 102263037575208) (lf 125355399856260) (lf 125355399856260)) (node (lf 15906480269) (lf 666609718919331852) (lf 15906480269) (lf 15906480269)) (node (lf 14093884496544902529086) (lf 7969741119849947774998) (lf 14093884496544902529086) (lf 14093884496544902529086)) (lf 4832264203))))) (node (node (node (node (node (lf 155653) (lf 125351036878859) (lf 155653) (lf 155653)) (node (lf 30239724216359) (lf 1026926274868150312) (lf 30239724216359) (lf 30239724216359)) (node (lf 6375989323) (lf 999906877670932548) (lf 6375989323) (lf 6375989323)) (node (lf 17248821441) (lf 7969786155846221561878) (lf 17248821441) (lf 17248821441))) (node (node (lf 42334217707533) (lf 136349911810076) (lf 42334217707533) (lf 42334217707533)) (node (lf 35737416622121) (lf 8456306732) (lf 35737416622121) (lf 35737416622121)) (node (lf 122060489244874) (lf 96761721257992) (lf 122060489244874) (lf 122060489244874)) (node (lf 3309873) (lf 101165807747104) (lf 3309873) (lf 3309873))) (node (node (lf 1220629) (lf 125357211287616) (lf 1220629) (lf 1220629)) (node (lf 105016045559979) (lf 119855223881780) (lf 105016045559979) (lf 105016045559979)) (node (lf 1062977070778040516) (lf 6272631652368769122316) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3506533) (lf 999900283486847014) (lf 3506533) (lf 3506533))) (node (node (lf 4228112411) (lf 1035913683047710748) (lf 4228112411) (lf 4228112411)) (node (lf 5033746499) (lf 8486484164185122619456) (lf 5033746499) (lf 5033746499)) (node (lf 811091) (lf 1044925283435839508) (lf 811091) (lf 811091)) (node (lf 1138774) (lf 972881979022819390) (lf 1138774) (lf 1138774)))) (node (node (node (lf 1204359) (lf 1116994970222805003) (lf 1204359) (lf 1204359)) (node (lf 22542605918217) (lf 1026943867054456872) (lf 22542605918217) (lf 22542605918217)) (node (lf 123159128408208) (lf 101165002031112) (lf 123159128408208) (lf 123159128408208)) (node (lf 3178765) (lf 999881586957139990) (lf 3178765) (lf 3178765))) (node (node (lf 253963) (lf 426028) (lf 253963) (lf 253963)) (node (lf 3557187603) (lf 119855223881772) (lf 3557187603) (lf 3557187603)) (node (lf 105784551419033653416149022) (lf 15569829896) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3244351) (lf 828753601907441700) (lf 3244351) (lf 3244351))) (node (node (lf 819742003734659206) (lf 14630469718) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 35738356244535) (lf 864791189785149494) (lf 35738356244535) (lf 35738356244535)) (node (lf 1108016365787996386) (lf 828759097855049740) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3375481) (lf 7969786166841337839658) (lf 3375481) (lf 3375481))) (node (node (lf 1318945) (lf 8486421093999130017820) (lf 1318945) (lf 1318945)) (node (lf 13758931077) (lf 1026940568519524424) (lf 13758931077) (lf 13758931077)) (node (lf 8121147495) (lf 882786895523250196) (lf 8121147495) (lf 8121147495)) (node (lf 1116978477548142603) (lf 1044957173836922968) (lf 1116978477548142603) (lf 1116978477548142603)))) (node (node (node (lf 2483134469) (lf 1117004865827602443) (lf 2483134469) (lf 2483134469)) (node (lf 24741897609229) (lf 837769590141796396) (lf 24741897609229) (lf 24741897609229)) (node (lf 118761350267028) (lf 999881586956746760) (lf 118761350267028) (lf 118761350267028)) (node (lf 3277079) (lf 738675005982015514) (lf 3277079) (lf 3277079))) (node (node (lf 1433759) (lf 589876) (lf 1433759) (lf 1433759)) (node (lf 11437512784544503578662) (lf 864793387331960884) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 123710025179297) (lf 666609715362562060) (lf 123710025179297) (lf 123710025179297)) (node (lf 3342663) (lf 8191147092427720228900) (lf 3342663) (lf 3342663))) (node (node (lf 8043618171440365453450) (lf 136354743648356) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 864796144299327646) (lf 8265123229802647207990) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 130857723248842) (lf 8191327223218675843084) (lf 130857723248842) (lf 130857723248842)) (node (lf 3359103) (lf 1044939578966261808) (lf 3359103) (lf 3359103))) (node (node (lf 1008911880453079184) (lf 5771722792) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1477229061188665412) (lf 119855223881814) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 206716307144792) (lf 7010456384819777716246) (lf 206716307144792) (lf 206716307144792)) (lf 123151745089547))) (node (node (node (lf 1368199) (lf 1117015860944044043) (lf 1368199) (lf 1368199)) (node (lf 7449468971) (lf 102263037575212) (lf 7449468971) (lf 7449468971)) (node (lf 1549291054346977352) (lf 101166075904008) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 3260711) (lf 909828290133966874) (lf 3260711) (lf 3260711))) (node (node (lf 1450129) (lf 136351656640566) (lf 1450129) (lf 1450129)) (node (lf 9076626847213796245654) (lf 126450682888244) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15504007363) (lf 6051225687487578062860) (lf 15504007363) (lf 15504007363)) (node (lf 3359067) (lf 7969903257133114802212) (lf 3359067) (lf 3359067))) (node (node (lf 103914386186389) (lf 864776894657429532) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115557171377) (lf 102263037804602) (lf 106115557171377) (lf 106115557171377)) (node (lf 8523735143) (lf 6125012668180596998164) (lf 8523735143) (lf 8523735143)) (node (lf 1105972) (lf 972885284000301124) (lf 1105972) (lf 1105972))) (node (node (lf 15235113123) (lf 8456142888) (lf 15235113123) (lf 15235113123)) (node (lf 12249124504285601153092) (lf 9150612004428334268512) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1007675) (lf 6272631657866327261206) (lf 1007675) (lf 1007675)) (lf 5771722763)))) (node (node (node (node (lf 286731) (lf 837769595577647158) (lf 286731) (lf 286731)) (node (lf 88859811084653856798556166) (lf 5771952168) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7449862223) (lf 720652908340805640) (lf 7449862223) (lf 7449862223)) (node (lf 3195139) (lf 972878684648833046) (lf 3195139) (lf 3195139))) (node (node (lf 81000834017446539126980612) (lf 12214255656) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4362477609) (lf 1026932871938015276) (lf 4362477609) (lf 4362477609)) (node (lf 6510321755) (lf 107764488110088) (lf 6510321755) (lf 6510321755)) (node (lf 3473717) (lf 127555698163744) (lf 3473717) (lf 3473717))) (node (node (lf 85771907383428) (lf 13690830920) (lf 85771907383428) (lf 85771907383428)) (node (lf 105015911276715) (lf 1035953265466703924) (lf 105015911276715) (lf 105015911276715)) (node (lf 1892455) (lf 7969732107153134878732) (lf 1892455) (lf 1892455)) (node (lf 3457383) (lf 882796791127900198) (lf 3457383) (lf 3457383))) (node (node (lf 6375858207) (lf 8264961085922410414108) (lf 6375858207) (lf 6375858207)) (node (lf 14161584323) (lf 112155958018120) (lf 14161584323) (lf 14161584323)) (node (lf 2023651) (lf 7969741118750436147220) (lf 2023651) (lf 2023651)) (node (lf 15033491552) (lf 1044953873557159998) (lf 15033491552) (lf 15033491552)))) (node (node (node (lf 1335435) (lf 981890277923356683) (lf 1335435) (lf 1335435)) (node (lf 1333088032240467976) (lf 1117018059967332392) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 6107619411) (lf 999880487445102600) (lf 6107619411) (lf 6107619411)) (node (lf 3326221) (lf 1044957169407737878) (lf 3326221) (lf 3326221))) (node (node (lf 81605370723245044590002182) (lf 589868) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12282388627) (lf 123153758814252) (lf 12282388627) (lf 12282388627)) (node (lf 123160269373646) (lf 127558247759880) (lf 123160269373646) (lf 123160269373646)) (node (lf 3440961) (lf 1044926384021225508) (lf 3440961) (lf 3440961))) (node (node (lf 85232590831888008332066826) (lf 16643981398) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 69823216705591) (lf 100061330079798) (lf 69823216705591) (lf 69823216705591)) (node (lf 1108016365787996326) (lf 1044931879968833548) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3473785) (lf 855785096081817648) (lf 3473785) (lf 3473785))) (node (node (lf 10625756950164884652048) (lf 8412697168098940895260) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 47833655337027) (lf 1008918473160179788) (lf 47833655337027) (lf 47833655337027)) (node (lf 8523800663) (lf 999880487445512212) (lf 8523800663) (lf 8523800663)) (lf 9328558120))) (node (node (node (lf 11074117765) (lf 136348502523990) (lf 11074117765) (lf 11074117765)) (node (lf 11068532859376786292772) (lf 1008906378532012076) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 52232775720983) (lf 765696601867108360) (lf 52232775720983) (lf 52232775720983)) (node (lf 3195163) (lf 6272640667264605274138) (lf 3195163) (lf 3195163))) (node (node (lf 1187857) (lf 15033172020) (lf 1187857) (lf 1187857)) (node (lf 105015777091735) (lf 102263037575220) (lf 105015777091735) (lf 105015777091735)) (node (lf 17248821465) (lf 1044916486805815308) (lf 17248821465) (lf 17248821465)) (node (lf 3195211) (lf 999900283352629284) (lf 3195211) (lf 3195211))) (node (node (lf 18143888236557) (lf 85764860084252) (lf 18143888236557) (lf 18143888236557)) (node (lf 1581121) (lf 8412724203990356328502) (lf 1581121) (lf 1581121)) (node (lf 130857051963562) (lf 5682272796012252938260) (lf 130857051963562) (lf 130857051963562)) (node (lf 3473791) (lf 972874282441424944) (lf 3473791) (lf 3473791))) (node (node (lf 2885984291) (lf 126450682658856) (lf 2885984291) (lf 2885984291)) (node (lf 99739700883462732043010058) (lf 1117018059967332438) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136905775325369) (lf 1044919786011836438) (lf 136905775325369) (lf 136905775325369)) (lf 9060728872))) (node (node (node (lf 79791760605864921497911300) (lf 136347898544139) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11879702699) (lf 981890277923356716) (lf 11879702699) (lf 11879702699)) (node (lf 16644833497) (lf 972867685371379720) (lf 16644833497) (lf 16644833497)) (node (lf 3457321) (lf 738678304516898848) (lf 3457321) (lf 3457321))) (node (node (lf 3422724115) (lf 112162668904506) (lf 3422724115) (lf 3422724115)) (node (lf 12886417590) (lf 1008918473160097844) (lf 12886417590) (lf 12886417590)) (node (lf 1876069) (lf 7231817308207136849932) (lf 1876069) (lf 1876069)) (node (lf 3539291) (lf 1044957170347261988) (lf 3539291) (lf 3539291))) (node (node (lf 103914386137229) (lf 1008892084880769052) (lf 103914386137229) (lf 103914386137229)) (node (lf 141300197695665) (lf 8412724206189379584058) (lf 141300197695665) (lf 141300197695665)) (node (lf 16040911055) (lf 7453178241490100633620) (lf 16040911055) (lf 16040911055)) (node (lf 12483354682) (lf 122058139484230) (lf 12483354682) (lf 12483354682))) (node (node (lf 55528357437477) (lf 981884780365135912) (lf 55528357437477) (lf 55528357437477)) (node (lf 13758980293) (lf 9150621013826612281444) (lf 13758980293) (lf 13758980293)) (node (lf 1711434936395595868) (lf 7969732112650693017622) (lf 1711434936395595868) (lf 1711434936395595868)) (lf 136347495268363)))) (node (node (node (node (lf 548899) (lf 1008906378532012043) (lf 548899) (lf 548899)) (node (lf 127005338427555) (lf 1026932871938015272) (lf 127005338427555) (lf 127005338427555)) (node (lf 14966972619) (lf 76970511663112) (lf 14966972619) (lf 14966972619)) (node (lf 3482023) (lf 7969849206241004863510) (lf 3482023) (lf 3482023))) (node (node (lf 702640716170477700) (lf 13690830888) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12886352046) (lf 119852807929900) (lf 12886352046) (lf 12886352046)) (node (lf 6510321693) (lf 122058139484168) (lf 6510321693) (lf 6510321693)) (node (lf 3522871) (lf 1044942876427452448) (lf 3522871) (lf 3522871))) (node (node (lf 10256777031044682629126) (lf 15301640264) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 855787295844155546) (lf 136347898544180) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 13208400242012120989734) (lf 7969741114352389636108) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3375473) (lf 999890383050162214) (lf 3375473) (lf 3375473))) (node (node (lf 14966595743) (lf 8043645193033766928412) (lf 14966595743) (lf 14966595743)) (node (lf 1017928978064244931) (lf 1035940071326974024) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 1859763) (lf 792714902975676436) (lf 1859763) (lf 1859763)) (node (lf 15436177510) (lf 1044953873959813188) (lf 15436177510) (lf 15436177510)))) (node (node (node (lf 1597603) (lf 119852807815179) (lf 1597603) (lf 1597603)) (node (lf 10994466657705893576714) (lf 4832264236) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14698569923) (lf 738672804676943880) (lf 14698569923) (lf 14698569923)) (node (lf 3260687) (lf 828750302701420570) (lf 3260687) (lf 3260687))) (node (node (lf 1433745) (lf 15033172012) (lf 1433745) (lf 1433745)) (node (lf 1387172460461703204) (lf 126452293746732) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 123160269275294) (lf 5903624713299868942348) (lf 123160269275294) (lf 123160269275294)) (node (lf 3547567) (lf 7453250307880231714852) (lf 3547567) (lf 3547567))) (node (node (lf 102814874558611) (lf 126458467762266) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115691405495) (lf 8043699250522946633782) (lf 106115691405495) (lf 106115691405495)) (node (lf 15638249700) (lf 127555697999884) (lf 15638249700) (lf 15638249700)) (node (lf 3219847) (lf 972878686393663536) (lf 3219847) (lf 3219847))) (node (node (lf 123708011454623) (lf 8486529180390187106332) (lf 123708011454623) (lf 123708011454623)) (node (lf 98530627489893313900199942) (lf 9150566957436944203852) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16712130791) (lf 8191327227616722354196) (lf 16712130791) (lf 16712130791)) (lf 105562176487464))) (node (node (node (lf 13221798021) (lf 1008926169741606923) (lf 13221798021) (lf 13221798021)) (node (lf 11068532859376786243596) (lf 864793387331960876) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 65426780905495) (lf 127553683800072) (lf 65426780905495) (lf 65426780905495)) (node (lf 3522845) (lf 6494019610548032061466) (lf 3522845) (lf 3522845))) (node (node (lf 2214731785) (lf 1032244) (lf 2214731785) (lf 2214731785)) (node (lf 105015642841255) (lf 981890277923356724) (lf 105015642841255) (lf 105015642841255)) (node (lf 1153045214564909216) (lf 6272568601973985820684) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3457357) (lf 882795691616272420) (lf 3457357) (lf 3457357))) (node (node (lf 18143888187405) (lf 918820090991149084) (lf 18143888187405) (lf 18143888187405)) (node (lf 175926222913568) (lf 1026920779055136822) (lf 175926222913568) (lf 175926222913568)) (node (lf 892973) (lf 6493929535256949604372) (lf 892973) (lf 892973)) (node (lf 9060401163) (lf 1044953872617635888) (lf 9060401163) (lf 9060401163))) (node (node (lf 11208532131) (lf 102258474123304) (lf 11208532131) (lf 11208532131)) (node (lf 13893214411) (lf 8412724223781565628506) (lf 13893214411) (lf 13893214411)) (node (lf 136904835801273) (lf 828750302432985110) (lf 136904835801273) (lf 136904835801273)) (lf 100059182366731))) (node (node (node (lf 221195) (lf 100066027552796) (lf 221195) (lf 221195)) (node (lf 11745452199) (lf 1116998268757737516) (lf 11745452199) (lf 11745452199)) (node (lf 104576584825608357357961242) (lf 882796790993436680) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3375405) (lf 7231871362397781671968) (lf 3375405) (lf 3375405))) (node (node (lf 12013707411) (lf 125356808634426) (lf 12013707411) (lf 12013707411)) (node (lf 136352328261814) (lf 119852807929908) (lf 136352328261814) (lf 136352328261814)) (node (lf 107598678076771388835266596) (lf 8781343810401557757964) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3408225) (lf 792724798580326438) (lf 3408225) (lf 3408225))) (node (node (lf 846763051944411276) (lf 819740897712701468) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 9445602264933595545776) (lf 105558888218688) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 202317522370608) (lf 6125039689778361270292) (lf 202317522370608) (lf 202317522370608)) (node (lf 12885426187) (lf 127556906319946) (lf 12885426187) (lf 12885426187))) (node (node (lf 15302172834) (lf 102260353220648) (lf 15302172834) (lf 15302172834)) (node (lf 112713566560397) (lf 15570214920) (lf 112713566560397) (lf 112713566560397)) (node (lf 17181802684) (lf 828753600967917590) (lf 17181802684) (lf 17181802684)) (lf 102258474123275)))) (node (node (node (node (lf 1204357) (lf 100064014286859) (lf 1204357) (lf 1204357)) (node (lf 1035927981061849222) (lf 1008926169741606952) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15101173905) (lf 720657306387382280) (lf 15101173905) (lf 15101173905)) (node (lf 3227913) (lf 8191237156723686408214) (lf 3227913) (lf 3227913))) (node (node (lf 139275) (lf 15301640232) (lf 139275) (lf 139275)) (node (lf 12886352016) (lf 8456421420) (lf 12886352016) (lf 12886352016)) (node (lf 69825498701915) (lf 107756837699592) (lf 69825498701915) (lf 69825498701915)) (node (lf 3473723) (lf 8191327234213792120864) (lf 3473723) (lf 3473723))) (node (node (lf 819742003734659206) (lf 13690912844) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12685107357) (lf 8043618185729653817398) (lf 12685107357) (lf 12685107357)) (node (lf 131407277777063) (lf 7453250294686092181516) (lf 131407277777063) (lf 131407277777063)) (node (lf 3482023) (lf 1044957170481479718) (lf 3482023) (lf 3482023))) (node (node (lf 12819095703) (lf 85767678918684) (lf 12819095703) (lf 12819095703)) (node (lf 13758931139) (lf 125351037157448) (lf 13758931139) (lf 13758931139)) (node (lf 958565) (lf 882806691967041556) (lf 958565) (lf 958565)) (node (lf 85764859985931) (lf 127557845057606) (lf 85764859985931) (lf 85764859985931)))) (node (node (node (lf 1409359877) (lf 1008918473160097803) (lf 1409359877) (lf 1409359877)) (node (lf 12550758563) (lf 123151745187884) (lf 12550758563) (lf 12550758563)) (node (lf 14161584277) (lf 882787994900283400) (lf 14161584277) (lf 14161584277)) (node (lf 3227925) (lf 7969714100451206758426) (lf 3227925) (lf 3227925))) (node (node (lf 1695883) (lf 1032236) (lf 1695883) (lf 1695883)) (node (lf 1499191) (lf 981884780365135924) (lf 1499191) (lf 1499191)) (node (lf 53332555800609) (lf 6493920523659648335884) (lf 53332555800609) (lf 53332555800609)) (node (lf 3211591) (lf 7010555471708161441828) (lf 3211591) (lf 3211591))) (node (node (lf 120409073868947) (lf 126458870415456) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015911309487) (lf 918834387998048310) (lf 105015911309487) (lf 105015911309487)) (node (lf 16040960171) (lf 972854491232124940) (lf 16040960171) (lf 16040960171)) (node (lf 3441021) (lf 855780690921766960) (lf 3441021) (lf 3441021))) (node (node (lf 864779649745649808) (lf 102258474057768) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 48933166964805) (lf 1026932873683042380) (lf 48933166964805) (lf 48933166964805)) (node (lf 2039929) (lf 6051225692985136201750) (lf 2039929) (lf 2039929)) (lf 112155286634507))) (node (node (node (lf 188423) (lf 1117012562409111563) (lf 188423) (lf 188423)) (node (lf 4228259887) (lf 981886979388424236) (lf 4228259887) (lf 4228259887)) (node (lf 53332287348809) (lf 972865486348091400) (lf 53332287348809) (lf 53332287348809)) (node (lf 3277089) (lf 7010555466210603302938) (lf 3277089) (lf 3277089))) (node (node (lf 11879456909) (lf 12214517814) (lf 11879456909) (lf 11879456909)) (node (lf 135801968320663) (lf 112155286896692) (lf 135801968320663) (lf 135801968320663)) (node (lf 1876195) (lf 675616914617319436) (lf 1876195) (lf 1876195)) (node (lf 3178841) (lf 972867685371658276) (lf 3178841) (lf 3178841))) (node (node (lf 10478164980977407000588) (lf 1035913683047612444) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115691389089) (lf 102263037689914) (lf 106115691389089) (lf 106115691389089)) (node (lf 1941733) (lf 7969669061156398088212) (lf 1941733) (lf 1941733)) (node (lf 327691) (lf 972881985465417790) (lf 327691) (lf 327691))) (node (node (lf 11476983971) (lf 5771788328) (lf 11476983971) (lf 11476983971)) (node (lf 14698504387) (lf 9150612001129799385178) (lf 14698504387) (lf 14698504387)) (node (lf 1121531562716496056) (lf 7969714098252183502870) (lf 1121531562716496056) (lf 1121531562716496056)) (lf 4832198667))) (node (node (node (lf 1269899) (lf 10469687324) (lf 1269899) (lf 1269899)) (node (lf 16040452263) (lf 119852807815212) (lf 16040452263) (lf 16040452263)) (node (lf 122610245066955) (lf 101166478606344) (lf 122610245066955) (lf 122610245066955)) (node (lf 3522861) (lf 7231916398394055458848) (lf 3522861) (lf 3522861))) (node (node (lf 14161207443) (lf 12885491776) (lf 14161207443) (lf 14161207443)) (node (lf 11585104751532957909034) (lf 1008926169741606964) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 125909316706469) (lf 828750301761896460) (lf 125909316706469) (lf 125909316706469)) (node (lf 3375461) (lf 882806693175001126) (lf 3375461) (lf 3375461))) (node (node (lf 2214846487) (lf 918820090991247388) (lf 2214846487) (lf 2214846487)) (node (lf 9445602263833815416992) (lf 105561572573248) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 974947) (lf 7969714097152671875092) (lf 974947) (lf 974947)) (node (lf 13691314252) (lf 130857454469230) (lf 13691314252) (lf 13691314252))) (node (node (lf 15302172804) (lf 918839882200645672) (lf 15302172804) (lf 15302172804)) (node (lf 130305886822541) (lf 127554355683364) (lf 130305886822541) (lf 130305886822541)) (node (lf 14093884496544902398014) (lf 8191102048734865047574) (lf 14093884496544902398014) (lf 14093884496544902398014)) (lf 112155286732811))))) (node (node (node (node (node (lf 286725) (lf 125353654517812) (lf 286725) (lf 286725)) (node (lf 56628540153895) (lf 1035933474257109032) (lf 56628540153895) (lf 56628540153895)) (node (lf 7449731147) (lf 666609712007053320) (lf 7449731147) (lf 7449731147)) (node (lf 141303889002688) (lf 8191147084731138834454) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 42334217805837) (lf 10470015004) (lf 42334217805837) (lf 42334217805837)) (node (lf 35737416605737) (lf 112155958018092) (lf 35737416605737) (lf 35737416605737)) (node (lf 122060489244826) (lf 972874282441244680) (lf 122060489244826) (lf 122060489244826)) (node (lf 3375413) (lf 909828290536620064) (lf 3375413) (lf 3375413))) (node (node (lf 1243008891726479364) (lf 126456722931776) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 105016045559963) (lf 1026943867054456884) (lf 105016045559963) (lf 105016045559963)) (node (lf 1062977070778040484) (lf 6493992581253686394892) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3539301) (lf 127555698212902) (lf 3539301) (lf 3539301))) (node (node (lf 6375596059) (lf 85770363109404) (lf 6375596059) (lf 6375596059)) (node (lf 5570617411) (lf 9150566950839874437184) (lf 5570617411) (lf 5570617411)) (node (lf 811059) (lf 6494001592850987663380) (lf 811059) (lf 811059)) (node (lf 14630838362) (lf 999903577189695550) (lf 14630838362) (lf 14630838362)))) (node (node (node (lf 1335431) (lf 918839882200645643) (lf 1335431) (lf 1335431)) (node (lf 26940786663433) (lf 1035951066443415592) (lf 26940786663433) (lf 26940786663433)) (node (lf 15034073232) (lf 882786895388639240) (lf 15034073232) (lf 15034073232)) (node (lf 3195149) (lf 127553415725078) (lf 3195149) (lf 3195149))) (node (node (lf 385055) (lf 12214255660) (lf 385055) (lf 385055)) (node (lf 3959873587) (lf 1026943867054456876) (lf 3959873587) (lf 3959873587)) (node (lf 105785658228184424664121374) (lf 127556905418760) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3309887) (lf 7010510435711887654948) (lf 3309887) (lf 3309887))) (node (node (lf 1269787) (lf 15033172054) (lf 1269787) (lf 1269787)) (node (lf 69823350956091) (lf 8043645207327418089526) (lf 69823350956091) (lf 69823350956091)) (node (lf 9076870068535266394278) (lf 7231916387398939181068) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3408249) (lf 1044931881982099498) (lf 3408249) (lf 3408249))) (node (node (lf 53328528777233) (lf 9150503880653881835548) (lf 53328528777233) (lf 53328528777233)) (node (lf 125907840311429) (lf 1117012562409111624) (lf 125907840311429) (lf 125907840311429)) (node (lf 8121147479) (lf 8191237155624174780436) (lf 8121147479) (lf 8121147479)) (node (lf 9060057128) (lf 1071984269159415896) (lf 9060057128) (lf 9060057128)))) (node (node (node (lf 4630618117) (lf 112158642372619) (lf 4630618117) (lf 4630618117)) (node (lf 59926403964965) (lf 864791188308672556) (lf 59926403964965) (lf 59926403964965)) (node (lf 14094467220) (lf 127553415331848) (lf 14094467220) (lf 14094467220)) (node (lf 3293463) (lf 7453223280784909303834) (lf 3293463) (lf 3293463))) (node (node (lf 1695903) (lf 13690830900) (lf 1695903) (lf 1695903)) (node (lf 11437512784544503578646) (lf 102260353220660) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 17248821471) (lf 7453151215494289850380) (lf 17248821471) (lf 17248821471)) (node (lf 3457353) (lf 1044931881579446308) (lf 3457353) (lf 3457353))) (node (node (lf 8043618172539877081226) (lf 15301853284) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 864796144299262110) (lf 8412697182392592056374) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 130857723248810) (lf 1044953870201716748) (lf 130857723248810) (lf 130857723248810)) (node (lf 3383707) (lf 882802288686039088) (lf 3383707) (lf 3383707))) (node (node (lf 1008911880453062800) (lf 119852807585832) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1477229061188665352) (lf 1026943867054456918) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 141303956299961) (lf 7231817313704694988822) (lf 141303956299961) (lf 141303956299961)) (lf 125351036780555))) (node (node (node (lf 40134926016521) (lf 123153758814219) (lf 40134926016521) (lf 40134926016521)) (node (lf 4228243495) (lf 105557948629036) (lf 4228243495) (lf 4228243495)) (node (lf 1549304248956297302) (lf 855774093314916360) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 3309863) (lf 8191210137324945391642) (lf 3309863) (lf 3309863))) (node (node (lf 1204243) (lf 12214845494) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651826838) (lf 136347495497780) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15504007331) (lf 6125012663782550487052) (lf 15504007331) (lf 15504007331)) (node (lf 3391835) (lf 8191327236412815376420) (lf 3391835) (lf 3391835))) (node (node (lf 103914386186381) (lf 85766739165212) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115557171361) (lf 8412697184591615311930) (lf 106115557171361) (lf 106115557171361)) (node (lf 7449927727) (lf 828747003763834900) (lf 7449927727) (lf 7449927727)) (node (lf 1138740) (lf 999906881764573252) (lf 1138740) (lf 1138740))) (node (node (lf 8338730055520019054755) (lf 837769590141796392) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12249124504285601153036) (lf 1026943868799320160) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1007725) (lf 6493992586751244533782) (lf 1007725) (lf 1007725)) (lf 119852807585803)))) (node (node (node (node (lf 548875) (lf 918834384642424843) (lf 548875) (lf 548875)) (node (lf 88859811120685952419553286) (lf 125351037042728) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1695947) (lf 738667307118723080) (lf 1695947) (lf 1695947)) (node (lf 3227907) (lf 999900282413105174) (lf 3227907) (lf 3227907))) (node (node (lf 86321394720901) (lf 12482723880) (lf 86321394720901) (lf 86321394720901)) (node (lf 4362477585) (lf 1035940071326973996) (lf 4362477585) (lf 4362477585)) (node (lf 6241869901) (lf 12348604424) (lf 6241869901) (lf 6241869901)) (node (lf 3522869) (lf 882793492593016864) (lf 3522869) (lf 3522869))) (node (node (lf 1237015) (lf 704584) (lf 1237015) (lf 1237015)) (node (lf 105015911211163) (lf 1117018059967332404) (lf 105015911211163) (lf 105015911211163)) (node (lf 61029808136231) (lf 1044925282898968588) (lf 61029808136231) (lf 61029808136231)) (node (lf 3260783) (lf 7969876236634862157862) (lf 3260783) (lf 3260783))) (node (node (lf 10805829787) (lf 8412535038512355262492) (lf 10805829787) (lf 10805829787)) (node (lf 15235326147) (lf 981896874993221704) (lf 15235326147) (lf 15235326147)) (node (lf 2023635) (lf 8191102047635353419796) (lf 2023635) (lf 2023635)) (node (lf 15033171979) (lf 999906875724578884) (lf 15033171979) (lf 15033171979)))) (node (node (node (lf 1597579) (lf 1008911876090232843) (lf 1597579) (lf 1597579)) (node (lf 1333091880732491784) (lf 125352782102568) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 1794259) (lf 127553281097736) (lf 1794259) (lf 1794259)) (node (lf 3162383) (lf 6051252716781923729434) (lf 3162383) (lf 3162383))) (node (node (lf 1187979) (lf 13690830892) (lf 1187979) (lf 1187979)) (node (lf 12550824099) (lf 1035953265466703916) (lf 12550824099) (lf 12550824099)) (node (lf 1008928926708908190) (lf 130857453862920) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3473729) (lf 828755800930730020) (lf 3473729) (lf 3473729))) (node (node (lf 85232590957989897410068490) (lf 1032278) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 96111964126363120197550110) (lf 1026920777310076982) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1108016365720846502) (lf 882806691430170636) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3506553) (lf 882806693846089776) (lf 3506553) (lf 3506553))) (node (node (lf 10625756967207516225552) (lf 9150566931048665137180) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 47834058006599) (lf 8265123241897275113548) (lf 47834058006599) (lf 47834058006599)) (node (lf 8523800631) (lf 127553281507348) (lf 8523800631) (lf 8523800631)) (lf 100059182333963))) (node (node (node (lf 13221601413) (lf 136347495612427) (lf 13221601413) (lf 13221601413)) (node (lf 90673421184014633310388236) (lf 1026920777309929516) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 48934106488855) (lf 101165404733448) (lf 48934106488855) (lf 48934106488855)) (node (lf 3244315) (lf 828753601236353050) (lf 3244315) (lf 3244315))) (node (node (lf 1140957193) (lf 15301640244) (lf 1140957193) (lf 1140957193)) (node (lf 101717107859607) (lf 105557948629044) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101272225) (lf 8781316788803793485836) (lf 15101272225) (lf 15101272225)) (node (lf 3260747) (lf 127555698196516) (lf 3260747) (lf 3260747))) (node (node (lf 51129505521691) (lf 85765396955164) (lf 51129505521691) (lf 51129505521691)) (node (lf 35738356162593) (lf 8486511180285328752694) (lf 35738356162593) (lf 35738356162593)) (node (lf 1941613) (lf 5903633724897170210836) (lf 1941613) (lf 1941613)) (node (lf 3506559) (lf 999895880608301104) (lf 3506559) (lf 3506559))) (node (node (lf 2886000675) (lf 136347495268392) (lf 2886000675) (lf 2886000675)) (node (lf 12175202411205714526218) (lf 125352782102614) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 141303956185305) (lf 6051252714582900473878) (lf 141303956185305) (lf 141303956185305)) (lf 8456044555))) (node (node (node (lf 9740205152083120300038) (lf 10469310492) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 11879702695) (lf 1008911876090232876) (lf 11879702695) (lf 11879702695)) (node (lf 1794139) (lf 127554354970632) (lf 1794139) (lf 1794139)) (node (lf 3162411) (lf 7969732118148251156512) (lf 3162411) (lf 3162411))) (node (node (lf 1812127763) (lf 12482953274) (lf 1812127763) (lf 1812127763)) (node (lf 136352328261814) (lf 1026932871938015284) (lf 136352328261814) (lf 136352328261814)) (node (lf 13134604257418382426180) (lf 693631313126834188) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3211615) (lf 1071984265669754916) (lf 3211615) (lf 3211615))) (node (node (lf 720662262378037388) (lf 1026906483658686492) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 141300197695649) (lf 8486529196882861523002) (lf 141300197695649) (lf 141300197695649)) (node (lf 16040911023) (lf 7969687075554907602964) (lf 16040911023) (lf 16040911023)) (node (lf 12482723851) (lf 15570763846) (lf 12482723851) (lf 12482723851))) (node (node (lf 55528894308389) (lf 100064014286888) (lf 55528894308389) (lf 55528894308389)) (node (lf 15906480331) (lf 1117018060370149476) (lf 15906480331) (lf 15906480331)) (node (lf 2105581) (lf 8191093041535610290198) (lf 2105581) (lf 2105581)) (lf 8456077323)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008906381418037302) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005875298467) (lf 112158642372648) (lf 127005875298467) (lf 127005875298467)) (node (lf 16040714443) (lf 127552744161288) (lf 16040714443) (lf 16040714443)) (node (lf 3547567) (lf 8191210135125922136086) (lf 3547567) (lf 3547567))) (node (node (lf 7526974222789667537028) (lf 704552) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11879694480) (lf 123151745466412) (lf 11879694480) (lf 11879694480)) (node (lf 6241755165) (lf 15570763784) (lf 6241755165) (lf 6241755165)) (node (lf 3359035) (lf 972865486348402720) (lf 3359035) (lf 3359035))) (node (node (lf 10256777044239291965446) (lf 15435874376) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 846779546229620890) (lf 837769591081353270) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 131407277777123) (lf 1044926382410612748) (lf 131407277777123) (lf 131407277777123)) (node (lf 3408241) (lf 127554489466918) (lf 3408241) (lf 3408241))) (node (node (lf 10671579287) (lf 8265006121918684200988) (lf 10671579287) (lf 10671579287)) (node (lf 1613893) (lf 1117004865827602504) (lf 1613893) (lf 1613893)) (node (lf 1728691) (lf 7453277320681902964756) (lf 1728691) (lf 1728691)) (node (lf 16644104312) (lf 1044957172494745668) (lf 16644104312) (lf 16644104312)))) (node (node (node (lf 7158066364012550996100) (lf 112155958018059) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10994520702000933650442) (lf 112155286732844) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14698569875) (lf 747680004065902600) (lf 14698569875) (lf 14698569875)) (node (lf 3293455) (lf 7010483408616565243930) (lf 3293455) (lf 3293455))) (node (node (lf 1695889) (lf 15301640236) (lf 1695889) (lf 1695889)) (node (lf 1387172460461703188) (lf 136347898544172) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 122610177917086) (lf 6051198665889813790732) (lf 122610177917086) (lf 122610177917086)) (node (lf 3195205) (lf 7969759141945038684196) (lf 3195205) (lf 3195205))) (node (node (lf 120407060603027) (lf 136354072559706) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115691405487) (lf 8265060179407863906358) (lf 106115691405487) (lf 106115691405487)) (node (lf 136355080093924) (lf 855760899712466956) (lf 136355080093924) (lf 136355080093924)) (node (lf 3375485) (lf 999900284157935664) (lf 3375485) (lf 3375485))) (node (node (lf 106113677893777) (lf 1026906485403975708) (lf 106113677893777) (lf 106113677893777)) (node (lf 98531217785703672605851654) (lf 8412724216084984234060) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16712130743) (lf 1044953870738587668) (lf 16712130743) (lf 16712130743)) (lf 105557411561483))) (node (node (node (lf 882795696851353733) (lf 1008926172627337306) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 1433647) (lf 102259413696556) (lf 1433647) (lf 1433647)) (node (lf 103367511432038939215151174) (lf 792721498568917000) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3178785) (lf 828755800259641370) (lf 3178785) (lf 3178785))) (node (node (lf 3288473609) (lf 102266795671606) (lf 3288473609) (lf 3288473609)) (node (lf 100617327796375) (lf 1026926274868150324) (lf 100617327796375) (lf 100617327796375)) (node (lf 1859683) (lf 6493929530858903093260) (lf 1859683) (lf 1859683)) (node (lf 3490125) (lf 7969876235535350530084) (lf 3490125) (lf 3490125))) (node (node (lf 51129505521685) (lf 981870486713860124) (lf 51129505521685) (lf 51129505521685)) (node (lf 106115691421881) (lf 864793387868880954) (lf 106115691421881) (lf 106115691421881)) (node (lf 7315693645) (lf 828744804740546580) (lf 7315693645) (lf 7315693645)) (node (lf 10470088732) (lf 1044957171152568368) (lf 10470088732) (lf 10470088732))) (node (node (lf 11476967587) (lf 105557411659816) (lf 11476967587) (lf 11476967587)) (node (lf 13758980291) (lf 8486511200076538052698) (lf 13758980291) (lf 13758980291)) (node (lf 1153058410315186392) (lf 7010483406417541988374) (lf 1153058410315186392) (lf 1153058410315186392)) (lf 102258474057739))) (node (node (node (lf 352267) (lf 102265050841116) (lf 352267) (lf 352267)) (node (lf 12819226795) (lf 105561572507692) (lf 12819226795) (lf 12819226795)) (node (lf 104576584825608357357895706) (lf 91264163037192) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3391789) (lf 747685503771656224) (lf 3391789) (lf 3391789))) (node (node (lf 14161191059) (lf 126456320278586) (lf 14161191059) (lf 14161191059)) (node (lf 16644571321) (lf 123151745466420) (lf 16644571321) (lf 16644571321)) (node (lf 13134604257418382180388) (lf 6051252709085342334988) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3440993) (lf 7969786164642314584102) (lf 3440993) (lf 3440993))) (node (node (lf 846764701413179532) (lf 837755296490618908) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 9445602264933595545760) (lf 981890277923422272) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 24696963120) (lf 828750302298767380) (lf 24696963120) (lf 24696963120)) (node (lf 1105992) (lf 999917876880851032) (lf 1105992) (lf 1105992))) (node (node (lf 125355399856260) (lf 981886979388424232) (lf 125355399856260) (lf 125355399856260)) (node (lf 15906480325) (lf 15570264072) (lf 15906480325) (lf 15906480325)) (node (lf 69826438225983) (lf 7231871356900223533078) (lf 69826438225983) (lf 69826438225983)) (lf 102263909990452)))) (node (node (node (node (lf 1335429) (lf 864793387331960843) (lf 1335429) (lf 1335429)) (node (lf 1035927981531652230) (lf 1026940568519524392) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 15034073292) (lf 738671705165299720) (lf 15034073292) (lf 15034073292)) (node (lf 3260681) (lf 1044942875756363798) (lf 3260681) (lf 3260681))) (node (node (lf 253969) (lf 15435874344) (lf 253969) (lf 253969)) (node (lf 1466419) (lf 1008926169741606956) (lf 1466419) (lf 1466419)) (node (lf 69825498701911) (lf 127556502716424) (lf 69825498701911) (lf 69825498701911)) (node (lf 3506491) (lf 1044953871543894048) (lf 3506491) (lf 3506491))) (node (node (lf 86871553228934) (lf 119860458373196) (lf 86871553228934) (lf 86871553228934)) (node (lf 12953559197) (lf 8264979114614571089974) (lf 12953559197) (lf 12953559197)) (node (lf 135805324288167) (lf 7969759128750899150860) (lf 135805324288167) (lf 135805324288167)) (node (lf 3539313) (lf 1071984265803972646) (lf 3539313) (lf 3539313))) (node (node (lf 14966579351) (lf 8043699236229295472668) (lf 14966579351) (lf 14966579351)) (node (lf 125907840311491) (lf 126450683002952) (lf 125907840311491) (lf 125907840311491)) (node (lf 958517) (lf 101165002440724) (lf 958517) (lf 958517)) (node (lf 85765396856843) (lf 127558247759942) (lf 85765396856843) (lf 85765396856843)))) (node (node (node (lf 2483101701) (lf 1008918476045942860) (lf 2483101701) (lf 2483101701)) (node (lf 837765199679471754) (lf 125351036878892) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14564237461) (lf 82468069883912) (lf 14564237461) (lf 14564237461)) (node (lf 3162391) (lf 1044923084815204378) (lf 3162391) (lf 3162391))) (node (node (lf 1302663) (lf 12214255668) (lf 1302663) (lf 1302663)) (node (lf 30239992635415) (lf 1008906378532012084) (lf 30239992635415) (lf 30239992635415)) (node (lf 1585320401457348696) (lf 828743704692031500) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3227975) (lf 792723699068698660) (lf 3227975) (lf 3227975))) (node (node (lf 6862900449933387776138) (lf 136354475212896) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 105015911309471) (lf 981884780365398070) (lf 105015911309471) (lf 105015911309471)) (node (lf 15906463915) (lf 999876089399001100) (lf 15906463915) (lf 15906463915)) (node (lf 3473789) (lf 7453340386469849055280) (lf 3473789) (lf 3473789))) (node (node (lf 1008894837821505680) (lf 105557411594280) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 40136939708425) (lf 1026940568519524438) (lf 40136939708425) (lf 40136939708425)) (node (lf 1693419988264583256) (lf 6125012669280108625942) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 9060401192))) (node (node (node (lf 319495) (lf 1117012563684425818) (lf 319495) (lf 319495)) (node (lf 7449485359) (lf 1008908577555300396) (lf 7449485359) (lf 7449485359)) (node (lf 66526963769431) (lf 127554086502408) (lf 66526963769431) (lf 66526963769431)) (node (lf 3162407) (lf 792718201510559770) (lf 3162407) (lf 3162407))) (node (node (lf 1187981) (lf 119858981978166) (lf 1187981) (lf 1187981)) (node (lf 7010591510958326464662) (lf 5771952180) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15369789635) (lf 7453160222693544607756) (lf 15369789635) (lf 15369789635)) (node (lf 3227993) (lf 999889283538534436) (lf 3227993) (lf 3227993))) (node (node (lf 88521223397525) (lf 85765396987932) (lf 88521223397525) (lf 88521223397525)) (node (lf 141300197744825) (lf 8043699252721969889338) (lf 141300197744825) (lf 141300197744825)) (node (lf 1941709) (lf 8191029990041315360788) (lf 1941709) (lf 1941709)) (node (lf 1138728) (lf 127556101013566) (lf 1138728) (lf 1138728))) (node (node (lf 12013854883) (lf 119852807651368) (lf 12013854883) (lf 12013854883)) (node (lf 8043708269824413548682) (lf 1026940570264436826) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1153058409375531192) (lf 8191075027137100775446) (lf 1153058409375531192) (lf 1153058409375531192)) (lf 9328721964))) (node (node (node (lf 1400971) (lf 119857237147676) (lf 1400971) (lf 1400971)) (node (lf 16040583343) (lf 125351037042732) (lf 16040583343) (lf 16040583343)) (node (lf 122610245066907) (lf 93463186325512) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178801) (lf 792721500045443104) (lf 3178801) (lf 3178801))) (node (node (lf 12013756563) (lf 12885606464) (lf 12013756563) (lf 12013756563)) (node (lf 11585104751532957909018) (lf 1026940568519524404) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 130307766132933) (lf 7231844329804901122060) (lf 130307766132933) (lf 130307766132933)) (node (lf 3391845) (lf 101166210400294) (lf 3391845) (lf 3391845))) (node (node (lf 4228128799) (lf 981870486713958428) (lf 4228128799) (lf 4228128799)) (node (lf 1597507) (lf 8412634137495366893632) (lf 1597507) (lf 1597507)) (node (lf 974899) (lf 8191075026037589147668) (lf 974899) (lf 974899)) (node (lf 13690830859) (lf 882809985267433534) (lf 13690830859) (lf 13690830859))) (node (node (lf 1368103) (lf 105558888153128) (lf 1368103) (lf 1368103)) (node (lf 1062962225558880396) (lf 101166210785318) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 14093884496544365527102) (lf 828759098526138390) (lf 14093884496544365527102) (lf 14093884496544365527102)) (lf 9060401204))))) (node (node (node (node (node (lf 548869) (lf 136347495333899) (lf 548869) (lf 548869)) (node (lf 30239724199971) (lf 1116998268757737512) (lf 30239724199971) (lf 30239724199971)) (node (lf 6375989319) (lf 675616911396012040) (lf 6375989319) (lf 6375989319)) (node (lf 3162371) (lf 882806692101259286) (lf 3162371) (lf 3162371))) (node (node (lf 80999653353768227677749252) (lf 360488) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3288703017) (lf 981896874993221676) (lf 3288703017) (lf 3288703017)) (node (lf 122060489179290) (lf 127555160375304) (lf 122060489179290) (lf 122060489179290)) (node (lf 3391797) (lf 972878685319921696) (lf 3391797) (lf 3391797))) (node (node (lf 10537312403) (lf 136352327729216) (lf 10537312403) (lf 10537312403)) (node (lf 103916399648939) (lf 1117015860944044084) (lf 103916399648939) (lf 103916399648939)) (node (lf 1062975421309026468) (lf 828752500785184780) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3359079) (lf 1071957877524906022) (lf 3359079) (lf 3359079))) (node (node (lf 4228112407) (lf 7527091322972686172188) (lf 4228112407) (lf 4228112407)) (node (lf 6644359235) (lf 1026926276613275712) (lf 6644359235) (lf 6644359235)) (node (lf 679987) (lf 828753600833699860) (lf 679987) (lf 679987)) (node (lf 14630469643) (lf 127556100079678) (lf 14630469643) (lf 14630469643)))) (node (node (node (lf 1597575) (lf 105562176667712) (lf 1597575) (lf 1597575)) (node (lf 26940786647049) (lf 123153758814248) (lf 26940786647049) (lf 26940786647049)) (node (lf 15034056848) (lf 81368558239752) (lf 15034056848) (lf 15034056848)) (node (lf 3244301) (lf 8191327228716233981974) (lf 3244301) (lf 3244301))) (node (node (lf 647199) (lf 12482723884) (lf 647199) (lf 647199)) (node (lf 12550856883) (lf 1035951066443415596) (lf 12550856883) (lf 12550856883)) (node (lf 123710025195727) (lf 999917870841004040) (lf 123710025195727) (lf 123710025195727)) (node (lf 3350935) (lf 747687702794911780) (lf 3350935) (lf 3350935))) (node (node (lf 50031738724379) (lf 15301640278) (lf 50031738724379) (lf 50031738724379)) (node (lf 69823350956087) (lf 864791192469504054) (lf 69823350956087) (lf 69823350956087)) (node (lf 1071984270166999206) (lf 792710504929165324) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3424633) (lf 909828291207708714) (lf 3424633) (lf 3424633))) (node (node (lf 53330676293661) (lf 1026906483659030556) (lf 53330676293661) (lf 53330676293661)) (node (lf 15369543813) (lf 1035951066443415624) (lf 15369543813) (lf 15369543813)) (node (lf 8121147447) (lf 909808493555925012) (lf 8121147447) (lf 8121147447)) (lf 2953117707))) (node (node (node (lf 4630683653) (lf 123151745466379) (lf 4630683653) (lf 4630683653)) (node (lf 26941055082509) (lf 918834384642424876) (lf 26941055082509) (lf 26941055082509)) (node (lf 14497120404) (lf 720660604922314760) (lf 14497120404) (lf 14497120404)) (node (lf 3326231) (lf 7969732114849716273178) (lf 3326231) (lf 3326231))) (node (node (lf 1695919) (lf 704564) (lf 1695919) (lf 1695919)) (node (lf 101717107957927) (lf 981886979388424244) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101321377) (lf 7969660049559096819724) (lf 15101321377) (lf 15101321377)) (node (lf 3490121) (lf 101166076182564) (lf 3490121) (lf 3490121))) (node (node (lf 1286173) (lf 136354877866086) (lf 1286173) (lf 1286173)) (node (lf 864796144030826654) (lf 8486484158687564480566) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 130857723052202) (lf 1044957168736649228) (lf 130857723052202) (lf 130857723052202)) (node (lf 3408255) (lf 7969876242132420296752) (lf 3408255) (lf 3408255))) (node (node (lf 1335331) (lf 123151745122344) (lf 1335331) (lf 1335331)) (node (lf 1477229061188648968) (lf 1035951066443415638) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 136905775456473) (lf 693636810684973078) (lf 136905775456473) (lf 136905775456473)) (lf 136348502523944))) (node (node (node (lf 9740061023700435124228) (lf 1117018059967332363) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 7449468967) (lf 918839882200645676) (lf 7449468967) (lf 7449468967)) (node (lf 1549304248486510664) (lf 882795691481792520) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3326247) (lf 127553684160538) (lf 3326247) (lf 3326247))) (node (node (lf 1543675923) (lf 105565599039546) (lf 1543675923) (lf 1543675923)) (node (lf 9076653868811560468630) (lf 8456306740) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1859779) (lf 6272586616372495335436) (lf 1859779) (lf 1859779)) (node (lf 3440987) (lf 1044953871812329508) (lf 3440987) (lf 3440987))) (node (node (lf 88521223348365) (lf 918820090991181852) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115557105825) (lf 9150566947541339553850) (lf 106115557105825) (lf 106115557105825)) (node (lf 8523735119) (lf 7231817312605183361044) (lf 8523735119) (lf 8523735119)) (node (lf 12214919222) (lf 127556503666756) (lf 12214919222) (lf 12214919222))) (node (node (lf 1351717) (lf 864791188308672552) (lf 1351717) (lf 1351717)) (node (lf 100344827939107644646129676) (lf 1035951068054077536) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 958557) (lf 7231862349700968775702) (lf 958557) (lf 958557)) (lf 123151745122315)))) (node (node (node (node (lf 286739) (lf 981884780365135883) (lf 286739) (lf 286739)) (node (lf 88859811120685952352403462) (lf 981896874993221672) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1827023) (lf 765688905285599240) (lf 1827023) (lf 1827023)) (node (lf 3318163) (lf 127555698081814) (lf 3318163) (lf 3318163))) (node (node (lf 112710479126669) (lf 12885426216) (lf 112710479126669) (lf 112710479126669)) (node (lf 91880723694654925561987088) (lf 1117004865827602476) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 6241869853) (lf 111063023042568) (lf 6241869853) (lf 6241869853)) (node (lf 3359031) (lf 7969876233336327274528) (lf 3359031) (lf 3359031))) (node (node (lf 47832447049751) (lf 14630469704) (lf 47832447049751) (lf 47832447049751)) (node (lf 855787295844221098) (lf 125352782102580) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 13208400242012121219142) (lf 828753600296828940) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3285391) (lf 8191237165519779430438) (lf 3285391) (lf 3285391))) (node (node (lf 10805829783) (lf 8043618171436002656284) (lf 10805829783) (lf 10805829783)) (node (lf 14161633475) (lf 1008918473160097864) (lf 14161633475) (lf 14161633475)) (node (lf 2023603) (lf 1044926382947483668) (lf 2023603) (lf 2023603)) (node (lf 15436144742) (lf 127556502732868) (lf 15436144742) (lf 15436144742)))) (node (node (node (lf 1335443) (lf 1116998268757737483) (lf 1335443) (lf 1335443)) (node (lf 1400875) (lf 126452293746728) (lf 1400875) (lf 1400875)) (node (lf 1728707) (lf 693636807732150280) (lf 1728707) (lf 1728707)) (node (lf 3211535) (lf 6125039693076896153626) (lf 3211535) (lf 3211535))) (node (node (lf 1187975) (lf 704556) (lf 1187975) (lf 1187975)) (node (lf 12550824083) (lf 1117018059967332396) (lf 12550824083) (lf 12550824083)) (node (lf 123160269373598) (lf 5534689831825006821388) (lf 123160269373598) (lf 123160269373598)) (node (lf 3506497) (lf 7010528450110397169700) (lf 3506497) (lf 3506497))) (node (node (lf 102815008792731) (lf 123159932829786) (lf 102815008792731) (lf 102815008792731)) (node (lf 96114251527134608588390430) (lf 100064014434358) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 136904835916005) (lf 101164465569804) (lf 136904835916005) (lf 136904835916005)) (node (lf 3539321) (lf 101166881488944) (lf 3539321) (lf 3539321))) (node (node (lf 106113677910173) (lf 8412724189696705167388) (lf 106113677910173) (lf 106113677910173)) (node (lf 56630151028807) (lf 8412697194487219961932) (lf 56630151028807) (lf 56630151028807)) (node (lf 7986798679) (lf 8191264177221939052564) (lf 7986798679) (lf 7986798679)) (lf 102258474024971))) (node (node (node (lf 11074183301) (lf 9060728918) (lf 11074183301) (lf 11074183301)) (node (lf 11068532859376786292748) (lf 1035927976698888236) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 47834326425623) (lf 855768595756695560) (lf 47834326425623) (lf 47834326425623)) (node (lf 3277083) (lf 7969741122048971030554) (lf 3277083) (lf 3277083))) (node (node (lf 2214731789) (lf 15435874356) (lf 2214731789) (lf 2214731789)) (node (lf 135802102669479) (lf 918839882200645684) (lf 135802102669479) (lf 135802102669479)) (node (lf 141302345441441) (lf 5903633720499123699724) (lf 141302345441441) (lf 141302345441441)) (node (lf 3342667) (lf 855774093852000292) (lf 3342667) (lf 3342667))) (node (node (lf 15944730714125) (lf 819740897712603164) (lf 15944730714125) (lf 15944730714125)) (node (lf 175926223028272) (lf 1008906380545622070) (lf 175926223028272) (lf 175926223028272)) (node (lf 893029) (lf 6051207677487115059220) (lf 893029) (lf 893029)) (node (lf 3539327) (lf 127555160555568) (lf 3539327) (lf 3539327))) (node (node (lf 3422871587) (lf 8456077352) (lf 3422871587) (lf 3422871587)) (node (lf 12175256455500821782538) (lf 126452293746774) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 141303956185273) (lf 6125039690877872898070) (lf 141303956185273) (lf 141303956185273)) (lf 3490021387))) (node (node (node (lf 1138699) (lf 10469343260) (lf 1138699) (lf 1138699)) (node (lf 12819243183) (lf 1026926274868150316) (lf 12819243183) (lf 12819243183)) (node (lf 52232909840411) (lf 792724797103849480) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195179) (lf 1044925284241145888) (lf 3195179) (lf 3195179))) (node (node (lf 10134659219) (lf 119859250413626) (lf 10134659219) (lf 10134659219)) (node (lf 136352328261814) (lf 1035940071326974004) (lf 136352328261814) (lf 136352328261814)) (node (lf 13134604257418382426148) (lf 7453178237092054122508) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3277151) (lf 828755801064947750) (lf 3277151) (lf 3277151))) (node (node (lf 846764701413228692) (lf 1035913683047645212) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 141300197630113) (lf 1026922978078392378) (lf 141300197630113) (lf 141300197630113)) (node (lf 131407076245678) (lf 8191048004439824875540) (lf 131407076245678) (lf 131407076245678)) (node (lf 12483387450) (lf 130854232637510) (lf 12483387450) (lf 12483387450))) (node (node (lf 55528894341157) (lf 864793387331960872) (lf 55528894341157) (lf 55528894341157)) (node (lf 13758980237) (lf 118755108257800) (lf 13758980237) (lf 13758980237)) (node (lf 2105533) (lf 1044925283570057238) (lf 2105533) (lf 2105533)) (lf 100059182432267)))) (node (node (node (node (lf 1106053) (lf 1026920777309929483) (lf 1106053) (lf 1106053)) (node (lf 819750800901554310) (lf 123151745466408) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 16040845519) (lf 675621309442588680) (lf 16040845519) (lf 16040845519)) (node (lf 3178761) (lf 882787995034877974) (lf 3178761) (lf 3178761))) (node (node (lf 918813498284261508) (lf 14630469672) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 105564995960976) (lf 125351037157420) (lf 105564995960976) (lf 105564995960976)) (node (lf 1826911) (lf 130854232637448) (lf 1826911) (lf 1826911)) (node (lf 3391803) (lf 127554086813728) (lf 3391803) (lf 3391803))) (node (node (lf 84023517546408279781031942) (lf 16643981384) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 855786745484361882) (lf 7527109351664846848054) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 128108608643239) (lf 6494019602851450667020) (lf 128108608643239) (lf 128108608643239)) (node (lf 3441009) (lf 8191327237512327004198) (lf 3441009) (lf 3441009))) (node (node (lf 12819095707) (lf 8412580074508629049372) (lf 12819095707) (lf 12819095707)) (node (lf 55530505183301) (lf 119852807929928) (lf 55530505183301) (lf 55530505183301)) (node (lf 135255098540210) (lf 7969786154746709934100) (lf 135255098540210) (lf 135255098540210)) (node (lf 16644137080) (lf 127556905418822) (lf 16644137080) (lf 16644137080)))) (node (node (node (lf 1089541) (lf 981896874993221643) (lf 1089541) (lf 1089541)) (node (lf 11745452195) (lf 5771788332) (lf 11745452195) (lf 11745452195)) (node (lf 14564352197) (lf 792716001010696200) (lf 14564352197) (lf 14564352197)) (node (lf 3326223) (lf 7231844337501482516506) (lf 3326223) (lf 3326223))) (node (node (lf 1302667) (lf 15435874348) (lf 1302667) (lf 1302667)) (node (lf 11363716796102272647188) (lf 918834384642424884) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1843297) (lf 6124985642184786214924) (lf 1843297) (lf 1843297)) (node (lf 3342661) (lf 1044928583044513828) (lf 3342661) (lf 3342661))) (node (node (lf 120409073885339) (lf 14630764634) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115691405471) (lf 8412634131997808754742) (lf 106115691405471) (lf 106115691405471)) (node (lf 16644907238) (lf 882782497476739084) (lf 16644907238) (lf 16644907238)) (node (lf 3391869) (lf 127555698294832) (lf 3391869) (lf 3391869))) (node (node (lf 123705863938193) (lf 3490021416) (lf 123705863938193) (lf 123705863938193)) (node (lf 98531217821735768226848774) (lf 9150593979034708475980) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16577781943) (lf 1044957169273520148) (lf 16577781943) (lf 16577781943)) (lf 9060286504))) (node (node (node (lf 1105927) (lf 1026940568519524363) (lf 1105927) (lf 1105927)) (node (lf 3288719403) (lf 918836583665713196) (lf 3288719403) (lf 3288719403)) (node (lf 103367511432038939215151126) (lf 101165807435784) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3211553) (lf 7453250302382673575962) (lf 3211553) (lf 3211553))) (node (node (lf 3288604689) (lf 105565330604086) (lf 3288604689) (lf 3288604689)) (node (lf 105015642742935) (lf 1035933474257109044) (lf 105015642742935) (lf 105015642742935)) (node (lf 6913040483) (lf 828744804203675660) (lf 6913040483) (lf 6913040483)) (node (lf 3539277) (lf 1044942876695887908) (lf 3539277) (lf 3539277))) (node (node (lf 51129505521677) (lf 1008892084880736284) (lf 51129505521677) (lf 51129505521677)) (node (lf 106115691421873) (lf 864793388808405050) (lf 106115691421873) (lf 106115691421873)) (node (lf 7315693613) (lf 7231799298206673846292) (lf 7315693613) (lf 7315693613)) (node (lf 10470121500) (lf 104465953243198) (lf 10470121500) (lf 10470121500))) (node (node (lf 12013838499) (lf 4832264232) (lf 12013838499) (lf 12013838499)) (node (lf 14698520779) (lf 9150593986731289870426) (lf 14698520779) (lf 14698520779)) (node (lf 1153058410315186360) (lf 7231844335302459260950) (lf 1153058410315186360) (lf 1153058410315186360)) (lf 105562176487468))) (node (node (node (lf 614411) (lf 105563585773596) (lf 614411) (lf 614411)) (node (lf 16040452267) (lf 112155286896684) (lf 16040452267) (lf 16040452267)) (node (lf 104576584816600607743361050) (lf 972868784883023880) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3440941) (lf 7969741125347505913888) (lf 3440941) (lf 3440941))) (node (node (lf 10403111059) (lf 136351925076026) (lf 10403111059) (lf 10403111059)) (node (lf 1531963) (lf 125351037157428) (lf 1531963) (lf 1531963)) (node (lf 128108474425541) (lf 6125039685380314759180) (lf 128108474425541) (lf 128108474425541)) (node (lf 3490145) (lf 1044931881713664038) (lf 3490145) (lf 3490145))) (node (node (lf 1302559) (lf 864776894657495068) (lf 1302559) (lf 1302559)) (node (lf 9445602264933595480224) (lf 1026926274868215872) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 24696946736) (lf 7231844334202947633172) (lf 24696946736) (lf 24696946736)) (node (lf 589835) (lf 127557845844056) (lf 589835) (lf 589835))) (node (node (lf 125355399856260) (lf 1008908577555300392) (lf 125355399856260) (lf 125355399856260)) (node (lf 13758931085) (lf 666609718516678668) (lf 13758931085) (lf 13758931085)) (node (lf 14093884496544902529118) (lf 747680006213517334) (lf 14093884496544902529118) (lf 14093884496544902529118)) (lf 105557411659787)))) (node (node (node (node (lf 1597573) (lf 981886982677020730) (lf 1597573) (lf 1597573)) (node (lf 8486322024707295297670) (lf 1117012562409111592) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 123159128408208) (lf 747678904554258440) (lf 123159128408208) (lf 123159128408208)) (node (lf 3293449) (lf 909809593067552790) (lf 3293449) (lf 3293449))) (node (node (lf 385041) (lf 16643981352) (lf 385041) (lf 385041)) (node (lf 3691421747) (lf 1026940568519524396) (lf 3691421747) (lf 3691421747)) (node (lf 69825364451415) (lf 118753161953288) (lf 69825364451415) (lf 69825364451415)) (node (lf 3522875) (lf 1044957170078826528) (lf 3522875) (lf 3522875))) (node (node (lf 100065692762246) (lf 125358016593996) (lf 100065692762246) (lf 100065692762246)) (node (lf 105565801365660) (lf 864791188845625398) (lf 105565801365660) (lf 105565801365660)) (node (lf 131407143526567) (lf 8191120057635816423436) (lf 131407143526567) (lf 131407143526567)) (node (lf 3359091) (lf 828759099868315690) (lf 3359091) (lf 3359091))) (node (node (lf 14966841503) (lf 8265060165114212745244) (lf 14966841503) (lf 14966841503)) (node (lf 15369543875) (lf 136347495612488) (lf 15369543875) (lf 15369543875)) (node (lf 2023543) (lf 127555698065428) (lf 2023543) (lf 2023543)) (node (lf 864776894657298443) (lf 8191327257303536304202) (lf 864776894657298443) (lf 864776894657298443)))) (node (node (node (lf 4630585349) (lf 1026932871938015243) (lf 4630585349) (lf 4630585349)) (node (lf 26941055131685) (lf 136347495333932) (lf 26941055131685) (lf 26941055131685)) (node (lf 14497235140) (lf 909809593067159560) (lf 14497235140) (lf 14497235140)) (node (lf 3211543) (lf 6272631660065350516762) (lf 3211543) (lf 3211543))) (node (node (lf 1433735) (lf 12482723892) (lf 1433735) (lf 1433735)) (node (lf 34638307581975) (lf 1035927976698888244) (lf 34638307581975) (lf 34638307581975)) (node (lf 1585320401457348640) (lf 7010429357724455305228) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3260743) (lf 7453277329477995986980) (lf 3260743) (lf 3260743))) (node (node (lf 8043492070650799079562) (lf 15033417824) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 7084410014100092207262) (lf 1035927976699150390) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 16040681643) (lf 127552744636428) (lf 16040681643) (lf 16040681643)) (node (lf 3506557) (lf 7969849220534656024624) (lf 3506557) (lf 3506557))) (node (node (lf 1008911880453079196) (lf 4832198696) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 48933166964745) (lf 1035947767908483158) (lf 48933166964745) (lf 48933166964745)) (node (lf 206716307161204) (lf 6272586621870053474326) (lf 206716307161204) (lf 206716307161204)) (lf 5771689995))) (node (node (node (lf 581639) (lf 119855223881739) (lf 581639) (lf 581639)) (node (lf 3154468903) (lf 1026922976333217836) (lf 3154468903) (lf 3154468903)) (node (lf 66526426882121) (lf 765702099425329160) (lf 66526426882121) (lf 66526426882121)) (node (lf 3211559) (lf 7969786158045244817434) (lf 3211559) (lf 3211559))) (node (node (lf 11879587985) (lf 123157516910646) (lf 11879587985) (lf 11879587985)) (node (lf 9076653869361651925158) (lf 119852807815220) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15369789603) (lf 7969669056758351577100) (lf 15369789603) (lf 15369789603)) (node (lf 3277145) (lf 127554355249188) (lf 3277145) (lf 3277145))) (node (node (lf 88521223397517) (lf 819740897712635932) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115691323553) (lf 8412634134196832010298) (lf 106115691323553) (lf 106115691323553)) (node (lf 15906676941) (lf 1044917586854330388) (lf 15906676941) (lf 15906676941)) (node (lf 1105964) (lf 107764488126532) (lf 1105964) (lf 1105964))) (node (node (lf 15235080355) (lf 123151745187880) (lf 15235080355) (lf 15235080355)) (node (lf 1679437) (lf 1035947769519194202) (lf 1679437) (lf 1679437)) (node (lf 1040507) (lf 1044923084546768918) (lf 1040507) (lf 1040507)) (lf 112155286667275))) (node (node (node (lf 1663115) (lf 125354795368476) (lf 1663115) (lf 1663115)) (node (lf 1450033) (lf 126450682888236) (lf 1450033) (lf 1450033)) (node (lf 122610245001371) (lf 101166881308680) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211569) (lf 7969786161343779700768) (lf 3211569) (lf 3211569))) (node (node (lf 14161240211) (lf 119859653066816) (lf 14161240211) (lf 14161240211)) (node (lf 11585104751532957843482) (lf 1035947767908483124) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 130307766132901) (lf 720652910891106316) (lf 130307766132901) (lf 130307766132901)) (node (lf 3424613) (lf 909828290939273254) (lf 3424613) (lf 3424613))) (node (node (lf 6375612447) (lf 1008892084880834588) (lf 6375612447) (lf 6375612447)) (node (lf 4765294659) (lf 105561572687936) (lf 4765294659) (lf 4765294659)) (node (lf 1007715) (lf 6125057704176870785044) (lf 1007715) (lf 1007715)) (node (lf 1106006) (lf 7969876249829001691198) (lf 1106006) (lf 1106006))) (node (node (lf 25841275035683) (lf 981890277923356712) (lf 25841275035683) (lf 25841275035683)) (node (lf 1695823) (lf 101166210834470) (lf 1695823) (lf 1695823)) (node (lf 17249018081) (lf 7231916392896497319958) (lf 17249018081) (lf 17249018081)) (lf 5771788299))))))
set_option maxRecDepth 524288 in
private def p29904 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x448e0c78120823701840c7811aa243096c06b834d051d447e26181bea23b174c235511b8986064c25946a581c210821bcc6f10d490dc61bc85ef06e140fe24e8a928d9f1a9c36746498e621922314c25901a240fc1208628a233039c088511780f60664887511583da3f22889c18f019144460e981f68c6702c405a84b4815718cc055510f81c6437620780c88c1f183c045464184e20a62318c0590156016431887210c824374088510d869a06a2885c9bd13760c944e7510980ea41fa883c6b90c2d441638e86b30d620d4a881c64b0d7544061ef8420a1ff42a40d650fd87060f4282fd05f015543ee12f903ea1f3038c35e50618d761b2e39986ca8d7b01f413580c88c5b02ac8308112800f02ac31686310e621c8430b86bd00d2001c1d950f780c609b406450eb830601cc87550f5816a43ce0638294a1e3103c25a50ef857e4122876c417096943ae07690e9857e41fa873c0390115439605a8298a1c702ac318861b00d518de31b80aaa1c3016408950df8162030c14a50dd8576085a86dc39d0a0d436631680aa8ccb07ec1054629810e18a433250d7864a279286ac4cd0849434e027810aa1a30164111803d00cd1a0630d8680a19f034c112825920910cbe0bb80b1018617d4197834b0531412602c906b0de21994104800f000a4122835c0590c3e1914835505fa0be0832338c6f10ce1433607790c8823f018408f50cb818e1092864c061033a0472862c06101de4312863c061218b063c08e46c38d4e1b0a307c60f0155430e02590c183aa07c2317c62f015542fe84081a8a17b074c82950bb8c36189a118c2f9046142e6245842b093211ca85bc49917c942d603a8230a167425c858c2290cd61caa84bc599212d42be1428352a15b0c941a746978e721a5a855c05901a605ec0d481112153418c32c50a78ba60bd2314c6f10c51429639386aaa14709b410b50a18b7e427e2f587250e721cda84ec3a10a0d426e345866b8e3619aa84cc06101de047a84bc5a10b7d42563a386e58e721b92849c52f0a0942462b08524a11f0a2c1a747278e521c9a31ac635015519f62ce82a1056919b6336867d051d17ee2d5849d0bf5423615082b2a117065c1a45089854a0cac17e505981b241623a1c7450e864092843c411019140ee05880b7207541f62ce82a120f94216398866ca1070734286820e8cc31c8433050818cb2186e390861a82430184090507780ba089483b507f80b602ac8308116a0fb0acc80982fc8d2b1d1434a507b818a0d2283cc59d0566408c2df50778076019a312c7330c4941d67dc86faa0df197c337c7330cdd417e82f8660a0b706e41bd465d80ba41ba307c62d0e62188a304c65d0cca182430786170d82416a839c6310155416e82d806aa0e31c8435e506f839a082a836c38308a20ee2835c0670006044233fc087051e1894399867ea0d301fc833c40d0191419683080aaa0bb417405550638e421902830c64120bf1c84318505d8c663fd408846838c1e1a0a82dc0070769416603c8167207518f6398863ca0af016c01e80d320ab019c81ec0ab207a185a829c27900c60b2410b464f8e1e193a822d0450cb941460c08110a09f1cc432e464b8e66192a35cc7310d711b36327870f0d99413632a81aa828301ec0a0504b81de046a321c6430e1e198a824c11100ce411e31e90458e62185a821c7330c714106307866483f71994055860f0c6907ce0f9801d03f5051603d8144a07f0734104414581ee051281ec7310c5940ee0248092a07302c481bc0b3069140d6031827903a6085a819c06304f2074c10c47198ae6184e3098718a063169454d502f8b4217e4816cfbb0b7940ae00f803303e11cd639a85ea9f7b01ec0a243438b423ef21a0c34301860d02349c461200d185630a8692a027404c34a502983ba077c2cb500f863a403a813c5a30b7940962d09016a0471c94343c7390d0d184639386110d560d3a810c42d0881407e2da860105d2176280ecfed0069406e2d685fa8d1f1d143475019818e12ca80bc5df0bf540563a190138e8a1a127f7c2b50d1317ac7f786888dc71d1437146d98e8a1b62808c7290d11403e0da808f02e1403613a823ca01711a42ff85d4a013177c2fb85710e861d1438950078b7a109e25e87270e521bd220ec41d016a109a802c5ad064e0b0a801c1d703aa0c52800c1d504793ffe18c8a569ffb17fc2ee4ffb821600bc0fb467d8e6219f2350c7310d413fe605a80c503793fde35f8ff58e1e190a7f9c59b09ea3fc62f586ff1fdf1ca439d4fed83ae07642cb4feb882e03227f4c193095907162d985da837f071405881be9fcf131c7f2c40f08493f8e29c85330b66165a7f0c0df052d3f7e1b482989fbb09c42b74fdb89a217ca7ecc4c50be53f4e30185f2895f01fc1c48fd2895712bc06284aa9faf064c2638fd5881e12c27e9c3eb081a0f727e8c5eb069e1cdc39c86a89f9f0c742f94fcd88e217ac37187450e693f2e0ed823c9f9316642df84ef1f8f1c9437ec7390df93f162f0848d0ab23f0e1258fc18bd619e438d873c9f7f03d407f816e9f7b16fc2fc8fbb8e463ee63a287429f6f03fc09f4fb58b3211842e145c18b32169c2e04fb3885e10c401a4fb18aa63ebe14485769f5b076c139821e9f57122c2f08499085611c27d4c55109220f8a7d3c2890aa6092a2dec5990b79) (ReplayFast.packedGroup 6 0x1a64808867ca3ff16842cc85df214147f639385bea3f7136c2a151f983720dd28fbc321062147d61eb8482a3e71bcc25e51f1826e12128f7c49b08e947b62d085bc87cb15441f251eb821211128f4c4df09ba00d28f3c42d0905479609b91e3885a1212852d0a506a106de0db81b101914786144824ea3bf17ac2bc85bca3bb0c642f9430185420c028edc07700e20f928ecd09f0b79475e85c86e70e4e16f28eac275061a422a360c05d0d8241c482091d3a0e6002c10551d180ee101436451cf80f2036406451cd803607c28acc1a922b2021a198c2f90661472e02781f69ccb39940c091ca9ccb47346e181891cc947360c38183031637220e0c0e10381472e0c281831c2947261da910700d5471e0c980e121b9471602d84510e7a3fdc08b51c382a6021a8e0c25b069a0cb28dfc4e10a8546f612d834d0c6a0de419651bb807e0ef41da91b9a20e01a28dbd1b51e960f047a251b5877a0efc7a351b3832a03dc09e51b188fa3eda8d7c26f052946b60439159035546ae0c382bf022146a6078818d02ba04f28a8c55b22a1050609e814101fe120a8d3c295018e10828d2c0b10529468e0cd811ca343038c14a512b89d244aa8cfc46d09594676260919b881e12ca8ccc46d0969465e2168488a32b133420e51939fb606fa8c8c26f06b2462a8c7c29b06df0dbc1b385f2a31b12dc2125045839243448228208a317038c14c5189829606a28c3c711230b00bc085518386c617ca8c0c2bb024145fe85d8088a2fb0674091517b8aba15228bcc55d1f9d45de26d8502a2cb0d141a3831b22c945d61388294a22701848895173818606ea8b8c3df011145be0718420a2db0d7c1378fe0a2d7098c8395169818e107a0e0c4c70381459e17c8183025145961538314a2c709bc0cf910e9fd7067c7f551618ade457e2708548a2bb0dfc1d9515b835602248acc6250cad455e01c814b217d455620b913ca2a711b47eb4feb84fa3faa8a8c4db0a91453e2708528a29b066c172514ba10206aa8a4c2a105f5451e15986870d520d3a8a2c4890969450e05980b106890d761ae85f285db0aec176514180660ea2854c4b9089606ac8548112a27f114408b504d8d92413289ec27d0add438687081aaa27700940f85139839a413c8428209046a0aec89bc2f7067d44d6058834883f33fb40fc513387f2025a88cc6b10bd543f60c881baa1d7153c37c50e78aba17ca870c38d0cb118e631c8068a1b3066c09050cf8a0207ca844c0dd07ee025a336c075047e072c33650838c4e0e3631d810487170e341c58596a0fb019c8239050a0db09f41a3505f85861a3c342467f8e761bdc25e404381a2010c123867ea0af1b5439d42e581de047216ec2dd0b1e0b92318c0630c6119b612b866c8cff01c433f462980e218a2307c0710c1d199602e8664a05f017482f460980be182280dc17b20ad08c603a82308e8b01dc87e474184ca43aa39fc05f21051cf6201906c8687177c1a14739809e3fea39bc17b22311cce0bd90e08e6305ec867472980e2439a390c5e320f91c6e2f190888e23013c0f8470f8bbe40ba385c5df203501ae02c806a80cf0164033406980b201a2036c05900d911e62f0847888eb178423a44718bc211c2278c59b09e113ce2cd84f2825301cc094420980ba0822045c071011508ce03a8232825701cc095412d80e604b21dac05f0769021e0388086879b01dc1e643b380be0eca1dcc05f07710ede02f83b6841f0174107420b80ba082a106c05d0419045e02d81168227016c089411580b60452088c05b02210f2e03b83ca879f01dc1e7408980e2022215bc59d056d0ad62ce82b48573167415c42b38b3a0aca11ac07504690f4603b83d08b7f16642df45f78bbe17da17dc5e305f511de2f0847688e7178423943018bc60c0217fc5e305fd0bf62f182fc8b8716642e145f98bbe17e22fec5df0bf913d62cd84f489db166c27644ef8b3613ba384c7290e111a4639486908cd31ca433446ff8e521bfa37cc7390e6d1b4639c86d08ceb1ce433a40158e42005236ec7210db918ee390863a8d931cc486c46078e62181a359c7310d911ac635986b08d3f1acc34f468d8d661a3233dc6b30cf5194e35986528def1be437b46e98df21ba236ac6f90da91b1e37c86c68e0f1c6c38546d38e361b4a362c71b0d891c0638d87008b131d142c446e18e8a1c1a353c6a70dc11ade35386b68de31bc438846ef8e1e1bba36fc70f0dbd196e387865a8c171ccc30546b58e661ad22f5c7410bd51cee39f85ea8e6f1cdc2f5471f8e7a17aa306c73b0bd5162638f8588802b183400a460b8c160052303c607002942fe0698059217d44c617c818304c20cb287dc05d21f54146076805b20a144b60bc912ca147018c851508d8b3a423285cc5e1217117ee2ef85faa01b01f4806500180fa40027f3c0e11fcd0f7603f83dc813301e404c409780f2025a10bc063042d087e031821e8437018c10d421980c6086210ec063043908f603e823c9f9701f47e5412380c2048a04ac0790129024e03c8092823b018408e4fb780f63eda09fc07b027d04f603d813c828701ec0a14fad80c63eb2336c66d046518e630c87330c720412897c55f0be542fe85f8066a0970184825512d80e603a40a48128a257139c01a512987ee1082893c68b0cf31c6c33c507781aa41da892c55f03e9)) (q (ReplayFast.packedGroup 6 0xbd2983c6cb0cbd4c1626b84eca607099487751cb8a02472a295c6870571149e295858b0a4d4c067bb83bf1ed94b1e96292c682d705ac04952b98a024ae2311c0710072022431386230c36418c364806704060442841c153210538e69808e39029e33fa980c153029233b222ac7950efe16942e187250e461a1c36c8763056a161c22a52ff89fa17ca97ec5a10bed4bee1eb8542a5f30e0c1e552f7817a008c09f92a31f794bd605f80bd06aa0d1a979c31d05dd4bc63928c478d0e0aca60ccc0b183630140a58c1898174bc4605814f188d4bc60a9814918114bbe0f7855709e9420e8418088a5db004c00291c8989f155c6274dbd8b6a0ba46de5147853e451a975c28b06a537862268de0a3770dfc8dd52e980c631d4973cea7044e3bca972c22104463212971c80b05654b861bf8398a5bf0c8417352dda3163d4296dd18b1e994b660308ca71886113465052d7841e190c08b52d583860c740de52d38ac617da968c34f259f1ac43a752cd8442321a892c017004a449237ad0110de94b2e05f80af05314b263c7877507621dfa963c06318e23bc41138ea2a58b08941118eb88eb308943ac52c389b214a2960cc8d257f088c76352bd991a4aee1128f2ea573005c01281f6a56f03040578424a56b14fc2a08522a38305f48e052b384b21992304c60904154ac60ca811ca55f0dfc1dd83b2a55b099c1054443803e009c01680331f66110a955c0c5016a070a954c56b09c2148a953c3f307120f72068c25d01a241ca23ec47d1f794a968148216a5470c6c2f952a188de04b294fc18101da045a94ec0d902be024a1c8c3910b2d4a6e05780ad0712014401a529984be083a94bc3a7009e141a94ac163244948be18c922ea527018c10c802b01914a4639286fd09d94a362da85330ba94a262c282b6a50715f42df52178322491a8b0c3d707f9457e36a8702a2af156404290a18e3e1b4c1f45057820e05d275dc48b093611c2757c49120ae3ea2752c55703d60a141294ea1864e0d42728c07f00fa457a71fc4eb0a651e4e2ce87929bfb31c477d83bd1df9378e37f87169b9716cc6dec6010bad36ee08182b69aeb40441594d659bfa3bc415f8f2a9a9711a42ec4c65848e3462627c1eb09e9312603f807b090d21560bc9156907b3ee42fc4839817602b4212481f8ade152a40acd751aca052c65e48118d1a1cbc2de480b8e021a2a402c29f05691fd603c807b02e51d9618e807900f61d923f8cd71029632d23e8c59906560d0a3d5d2170bd51e4e344908c8f1345842a347838e4a1a1c84647218e420bc23b4c59921411d960dc81708e434a2405c807f003201f40158601042e1c8418e8e4106d20d6c0dc87650ed21fd43d581f10fa21e0c0f5915110091e0e03e87888ed30c7472081b90c0201e403d928f0be605cc081854d053e167415a868d20221da42f087830bd51e2671f878905f23a9463282251d751e267578de3057e3a823c1c48d0916157441e47698a9a167440f88550bc61834248855d10711d9640587f1102a16741508765056a1a342f1928f0be620442a6928c8ecb01e403d810302e51c8605c802b042e4a246a587570ed24a3c0148019021602b405b87650ede1d743c481270f061e4c6248c4f0e4211a40de92828f271d7400c802b00f636f4617820504461e4c6dd8dcb0a5e07da627c0bb016e01ec62487211c9e112c25a8e508e430afc1118720989301e403d8c4918120afc0a98c4f06b6311a6a5c757251e00a400c810b017200ac10b92890ed21dbc152807b0eca1e2415a81270d0a352c6b18695057e0bf2947c07f00f6465a946c48b0bd5390603c807b02e138fe03c807d00f6338c71f82411c814a2e00c802b03e14a2605b802902454a1e01c8066a50b14542cb528380f201ec7178d6302a63392940c71f0c2615c293fc71f0e0213b293ec7190e3d49ee2f186f8a4f31a3493852779c76054c6785275807201a485d8728a4e7184c38f52718e5e16fa937c14f1a0149b613981db043149ae823811083c307840f18596a4d301d412b8634a4cf074c10c5265896602c4211526388020e0c1dc906107a1181e02e81c90c0d498620283830a1a0ee292fc07708061b2292ec197061a04f292dc5a90bf1496606f81910191495e1b48292a4ab09ac14a525384d64002928c54f24511d0e3a187229f8f13d47e385bea49f0a247e8524d8ae6492e309872aa37346e41d95249a12a11ca8b8c54b0aba0f720e0c0cd00720704263841f028e45c2082c0470209491e03e8275019149162ae8544a48709e410b4639878218e2920c0e701da32c2316c05b0c5948fe029923d8a0207da85ac0530069072e0e58243216948ee2db8596a473095c0e5823f046548de0ca80f7024541960bd9065022948d60cb830d04ea0cfa919c30d201948c6190822f061d0a6e06d809685270a6c05982928d574044355522f86660a9c1874fbb865617047dd9016a45b09bc1a4522ba2c60dea914c4d709dd1d3637b874ca44f18042f9522581e204f2911c54f0e6948862c88502a43f09d41a3521d885a10fa90dc4692041486606e8422a42f194c0ad521587d61072909c71f2423184c2bb520f81ba025a906c49f08f1482e216844485ff0c9417f52098aa21832902c5a109b60f5c24192050a85481e1d08444a40b158424b85f6a4070a7c19382c4a403) (ReplayFast.packedGroup 6 0x321464f8c41080e06242288c9d084215743a98bef00c631dc5f880611882327c02b85f30f8e3f6c2e7882718b6212c427828d069a0af43874c9d9952300e0e5849718420b0464e8c871802115465184490f8e300a64ec497184a030405780610842397c6418c3d0896327272fc0af0182108424b8c2508920eec6148c81193b439c3018c02985311543f085f30b9e180c4258827109e3ec49259096984b17bc64e84d298430b040e5849700c230846138c23182e30a422883bb184a115460180c1015e10943e3c6030be60d9426942c18396018416087c71b67323461c931b19211f1e03087c71ed238246d7c44b0efd1f1e03083bf1c16183e228877e8583072c160836b259513467c783c11f350d8e1de83bf1f250b0624b81cf09a64ada0e7c0bf015e3f7a0e5d30d05824adc0e7860f06c613441df83bd00c6018464e81cb1d1e3d8c70c8f0d236a034c0bd8731044a096487782bb25ea3dfa3d9c1cd0cc9072e16092b7039e183c1b183bf09a23274031806103964c0474e8f191c523d4c069817b0e62089412c90ef05764bd47c541cb85824adc0e7860f06c60efc268806300c200940e58e031bf2472c1128deb02d6337c3d2c2470f49072e16081cf0c1e0d8c1df8c9d262e018c01287b31dea39fc8e580d302f63b0486886170c3a421432d81ab035a0d2c0a380631dea05ac18f8d2905ee052c72f83091e46097c0e547b38582073c3078363077e327498b8063004a03543d98e77239605ec754803d044e019c30e865b035606b41a5834d1e121f1c182816b1c9e052c68947c7817e02f40319295067e393c15d907c8f67183c11282c10f661f1a3ebc55703de0ae43e5c80b09e91ece6d787b28f8f08943d244d189a21e3e06080af0be61d9e2ae84208cbb097c32e43638c1e073c1b192b705821f1c2638e9501a6018c7889317004a1d9c86887111db51d9e0308e21098e3a540bd80d300c63c4405f80bd0c3a196c0d6834b23163d2c398834d05760d1c7c14363a56e0b040e7860f09a2030405f83630efe117c3ca85d90b6615bc3c787990ac63dba1b1c60f07824adc16081cf0f8e131c26887cb1d2e3e3c1b184550be6018471280631e2a1d9c97a82bf1f0d115606080af08a90d8e0308e2500c63c5406080bf015e0aec3988f4f08420fd42f9836305211f2e30783c1256e0b040e787c7098e134498b80bf015e1f2c74687d7052a46da3ebc0611c2e05ec06980631e1602bc06084210e62089415d82bf1efa1f5c1a58355035a17cc32c83f90c364a1c69b47d7815e030421080bf017a0cfc873830302d61f5c79482411a6d1f2e05780c108420f7c95b82c1039e183c3e384c709a200948e583f507ee17cc3e58daf102236ca713c2890ebd36ce3d287b385121eca6d2c023002e042a394c81101aa018c7538d11007a091c39490bb00cd204613f822525d11f2e2f98023002e4c4c03192cb1de639f46938ebd01a600e486886190c4a1ca40448243028e052c790831f061239723e3c4d1018202bc7cc83c11f1a134c64e881089a302fc30184d10f8e131496d47c78c0602fc1df84c525b9134606080af00c6018402b802501aa1f1c1de83bf0f9608942628f911c4e3e8c8e584d108423b9474d83df07ee00f40bd83af1a851f2e2628f168f8f018c3e384c51e251f1e12c82251b4a03543e3818721dd1f1e2ff87cb0e861f1a6d2c061098a388a6c6c2470ebd1d0e3a19096993b008c00b81690215183e06080af0c1e1082600cca307763272307c1cf180236346d243af84b2072412383ae82d702bc00b816a875f183c04583af0c4e19841054daf8046005c9894dab86c6462a6d4c2212565369606080bd1b4710fc21684b49b1b0b0495b81cf18020fd47ec8023002e368c16092b7039e30041f583f51b19317e0bd81ac981b02fc012823d18be303411f8c0e9b470c6c08547d78fae0a2c3d24d8d9b1a3f6262fc241048e317a601cc03104d363605e9295018210ec8a24c0385121f82600d2d90efd20462f9845587ea10820e7d2b70582073c26084cb192632ac06080af0046005c85384210aba4c52227c137054e0c420e7d2b7039e0ef4234845908a9073e95b9317058213040e741d1902219f20e7c1cf087a133474841cf839e10f47c641cf81a61164031806100ae11a421e877f0ea21e5470d8c0118063d9478783b1075a169422785bd0e46073c0e8826504b235f67c091911e9135be210855f0a7135762608f648c4715f415a43858e4a1a1c40242c18582309c6d580c1015e4adc26084c71b520f046d1877f08be1e5490d8d5d225235a46bc816d070a330a160d2b705820ef41df8623018202f426090210969357606080bd015e008c7de813f063644a40ba462380c6018402b8db31b1a35746d284cd099635f461583f507d6188c6b792f7086e120a615c0c1015e1082311c0ed02f6034c1ef83eb07ee36bc6648401070f052c311438582961d52160cc2b256e018460b931b098230a20e8c17b015618d432d904102f6083c15d82f3069606b20e7c1d1039e162215ec50d04ce41cc83883b900220e1c1c2907f05820af42de85890e454c6e226877ea6331afc8388ff520e600240895317896e4ada98ac5f326270c74085530ba61617ca988c4d90a094b369668c78a61f14e429b84d90a0d4c3605f80af05294c2e0859309863a))) (q (q (ReplayFast.packedGroup 6 0xf0469d8d3f0ba630b23afc06119b63f642f98d3d099636bc69d42bd857a1dfa3a9c153019e0222388d0210ee11b1605780170c57051c049462982a6456a15ec2bd19450b062c68440857b05ac0308c3d256e0af462c80e702060304057842107be0b0422383f718260f1602080cf21050b0664684590ba61b141e242bd80c230f426384cd1942112c64f428d8a06072e2c8844482d7030405784250ea60a340e582bd058205ac2668c5882d7133462e85d302d631549658c2d06d505ae03084cd1862114460d8c5d0ba6132c61685f30e2205ac3b187e085830af43a9828d099a315a15ec75f0ea60b0414681cb02fe0af46118c8d1916101c1bf86290c562fcc608462b8c5603040578057004601c406780450c6e099412f8421191231ec1ef8089028e052c92e8c4c8c5332340308c3908a2101c06080bf0d860ee4285850d0ade325a15ec75f0ea60b0414680bf00ae009415e8c9b184e328c2e98bf3182601143c787111b4a4c34634814706364bcc641823d057608843148c7c8f1f132c3c74bf382d61ff62658c030be50af614687530582072c5f98c030ffa05fc0308bf5188a305406782bc9807030405783f908412fd61468469185a2fce0e5828d05821d4c3fe884b899617ca15ec071051a1d4c0e5845108d2101c3af845900ae2fcc5fa84cb0be6153442582bd0b86492c2b8476780c2311426585d30ecd1ff603087fd182e31146d285d326111ff63fe8849802e44ea3fec4510be232742f88c6d0a121f843fe81ef10911d8e606831b1b4a30741238c048ebf1d4c14681cb00c60184011801718ea31c461a8c1f08a231e426585d30ece1c44085816b261a0c6c3f08c0d18dd1d4e14680630ea61d8c77e8d891e2a174c88e84cb0ebe1d9e61685f28ebf018c388816b261a1d7c7538d11048e3bca3b1c763007e1d4c14681cb0ece4adc25b84cd099633fc0bf8c031b3a36940698017004a051c6a681f12581300e2658023002e300c6d685f3021611a49844c0381a6132c25b80bf00c235446ac85f31aa6462c6c982251a9a051c6014d5386d60d546c98d4f1b41300e05780170126330c0308d591806034c05f918b063e364c1128d4d21de052c6d083051ad135462e98023002e4c2a67fc0bf00ae008c00b80251af23a0c74b85d30e2217cc7358223021605ac986814706364bcc67f8e7d047a0aec3148e789a9f0afc3984d4da296019a64ec5d3261d1c4601287108ecf03040578766985b03040578d6e9853091c0454c25899a4ada3dec4d90a051d8e1608753051a3d7c22c8f8f0786174c362c6c50f2a1cac2e1475383960a3416083bd1856183c22c80c1015e018c0308023002e381c6ab8df51c3a174c3ca84250b8612dc26684cb0e4a375c34380d302fe042c3b181470cfa06ac3b586590636186c2f990d1224a379a160cc2b051a10f416043af80c205fc0c48c308583072c16084070ea60a3405f80af00c6015c95b83af031211443de8c2d1b1e11541f58db100ee2fbc6cc836b052d308636583cc8f7b072c160828d0ea64adc1d78451072a11642e987bd078e1b1439585c310951ef6146875303960b0495b83af08a20624203930d0f7a0fdc0318057196e32ec1f58cc500ee2fba3dec3af0ba64c341f580cd00e211440c484070a7214dc280850b1842018c02b8bef1afe089c3de4c2180c6015c6c28d951b021cf488390d0875f0f7c05f806108aa0fdc26684cb195e35342f9817f075e36ac6a943af80c2305c06680391abe018c6a88057002e009411283af247a353a1b5c36b2305300e0318d8904b209946c98da1104f0d64965450f8ac6143a3bdc563064e496a160c753051a072c95b843d08aa132c2f984cd002e35e4160920f198611a43bd93090eaa02143af4771817a008c7de831b027d0b0661380611ab2034c0c480631b1212dc24b80bd00ae0f7c1f583f71b4e330c03b840300720b046b487710282051c8ad4771984e034c0308d5900c6362405f80af00ae0bdc18c8305052e36846c982bf23790b0606982c08ea70a340e58061087a36743078d54870f0e1c64683c11ebd0e1e1df83bb19150b060768386851b0b040e58497018202bc0308057004a0a343a992b70ee20ef41df8c03104e356c7018e191c52309406a822508aa472c7ed8deb0842376c01e83df07ee05fc1d78cde904f072c160828d0ea64adc3b883bd077e300c413884f1ea5209e0e5877108a20b041468753256e0ef41df8c031842209c6cb4c2188a2125c6128c29104e46d2601c49700c601846c58df91e1a3c64612845118511dc60e5828d0ea64adc24b806300c21dc47888d891bee0f042258c251e1630a478a477183960b0414692b7092e0304057806100ae00943b88e211ab238041e08c2501aa089412c8e171c4a11548e58fdb084237a46ec83eb007a05fc70f806724be185a3b8c1cb05820a343a992b7092e1dc46c991b71e9630942258c291e9d1dc612c828d044a03540e581890ea64adc24b904921de0aec387877097e316fc81182b48ee33e0c5f884d306b6389c3b84bf1817e02f4301834697df035411282590d9218b430b800300cd1d4e14682c10396018c03087531ed2382c7808f33109f1144413c2250f791d4e0e5806300c20efc7048efd257a1c3e22587bc851b01846d992b718420b040e58497018202bc0308c251806) (ReplayFast.packedGroup 6 0x30aa00bc4c1099a01840878015004e05ac6188c43075e07044258017075a080c6034017880e018400b82ed241e059461d83df07de30bc1bf8c3f01d2052423783cb0d9a04aa101c061021e009c26684c118860ebc2038c3102d60104067815300c2018c61a8057261a30dc12c862f0c4a2fd44248c32838317c43b3410f821e309495b816b08a61d4401383bd0e22043c0738015017e018c02b84b709821ca4069860f1e1e070410382028c1f183c013472980c6015c7488e730312101c228930d17de39ea229d2b7021e005401384530f2a174c3bf84c108a232aa229c711021e1164013816b0206018c3bf92c908a2114c22285bd0b1a1644391852d1f7215842fb87988e23043c00a87110ba614e41d08c2a8e234c5c3c5810f08b2009c03184690efe4b243ca845108a6149c2b087990e1f40b42fb46c5808218a2315c1c91b51189e30885c28c1713048cf460788fe04fa262c17b01ae18b21d6c07300e201d405f8025075a3024607830904790eb60398077002e059490783ef18a10eae15d92348523033c8ac420382f6039c10190630cb206ac0d681530696462c6924207896e05ec06980af002e0bb410190630cb218ac0d54203857a46ac6be41c182f6034c0739077044a096430b861b0c7a413c39983b1075a474a087c77f02d6070401382070ea20ef41df806300ae0eb40878f0d261a3a3c8da80d302f61d7a087c027075a0ec495b816b01ce0704103860f040613143a883bf017e018c02b82ed08aa3f6414883ab1a0239dc066918b1cfe41dc11282590c2e413c364810f04190eae0818711020605b43aa835f82a605246784291820602f401191dd063a04f43b5875520421e1409392768407009c1df83bd002a05ac0818f9110220bb422a87c70405081e95b8027038205ac07380150206131c103881105da11543e3877f08a2080a103d2b7098e070401383bd077e018c7868f91261a213c8da4203804e05ac01d83bf017e018c7d18f171a863e7c96e8071070641dc30b860725723b920e0c1c12636009a0e0c02703820eb43bf41c182d6080c3a88c5b00c631dc00a820705760afc64c817b00c631dc06080af00ae4644642825901ae02ac32d8425017e02f425b81c0840f1d440bd80e7017e02bc02b820720ba035c14a8c84840f018c63b825904ca32144138c988407009c06080af084a131c3078ca68403040c22341ff8b1a165417341c1835a0d2c1a34015818202bc2128061002a30e4013931b0efe324422884c11925005600a80d5019a009c1de930d1e5a0bb4691401582d6070401383bd017e02bc03180151df641dc14a8f2c802b05ac01d81c100ce005498692b9258d005606080af002a3dcc0e7c3eb0841005601381c102d6018c78290771e6e018470780e7260200ec033805700ee10041c181cf0c7e3094745873702f600541019072839f018470780631e0a02fc05780570c1608040ff905d02f6061c1488e8b06be3d720e0c1c1039e009c1df80c1015e018410390d51c15081e01383bf018202bc86a8027256e131c3078f74839f185c31e861902d600ec01383bf0206018c03080570ea2081c7438e0b1e02204439b817b01ce3dc42008383039e182a103c455256e187432d816b00c212dc26584c10be6081c6e98e0d02fe06ac0a9814919ae05946e0420782d61d4430b863d004e039c1038e89057b06242288112840f05ac07386170c7a186401d802700c6015c399873702f60eac22883ad0c163c0c0e7c2070d91070630b863d004e0ef41df816b00c23d8c70380e7256e13346ae8e8108a21cca013cbf300c2009c70486c51ed24adc2638daf1ed5009e36282bd02d603040578061004e005c0e7875917e607047a58e011e9e189c20f83a9098e14047a687710e1d189e1768d27019a018c77983df0c4e186486892b91d79189e06680611c02018c779803b00461894044808b2572051c0a787711d7a3974121878f1e42411492e82bf1e7507065f987590d8a05ac15e82ed0c4e039c06a8103018202f4057806300ae1ca469f88111e2a3e5c12c90770c2e186431e862523563e1c1ad81c1181a3e72408d021095d1ca631381cf018202bc210872925721dc2394c3eb07be035401d80670c2e186431e862525721ca412c88111fce304a408c0250112022c0a78c290482204472192331d61304e02b8d3d1a7230360c4925e8c4f035401d806300c2005c0128df7044a019c71286190c4a0bb466d8c2b07be022c123923d1bd10bb600b90888087072412c804317ea0d2c313866105da0822601c2f704792fd6123808697e73094362481180c237a476780e723551d66362875902d51f8614483528eb3040c61284468d8b1b143ac930d1cf91d6615e86c500c61d6473a478f80460964132825f1e764974790475fa0ee096481e4165815e005c0b280928d8b02fc05e80610d8a05ec0bc817d1c12371c708875f06aa0c141a2475f8d8a05ec030817f1c4605ac08192b71fb21d7c60181750ea91b1606080af0d8a109200ad06301ce1cdc10080148ee32044974876384463af2362c2bd02d6034c01d86c50cb2186c03380bf015e005c012829503e2204497490d11d791b1625b82bd02d6034c05f80bd015e008c0d581ad028e054c1a586c51c7204f43af83051a6a0d341488d268ebf05ac15e86c502a634bc3af84551a6e)) (q (ReplayFast.packedGroup 6 0x7a46ae4e1983de3fca70bc3b10a1d38360f785a1212e381e7e487250b0a311a6ffc57d25c531e6081845918f2170a6fdc42b08e12ef624d8bbc9bf312442458bae9beb07bc0f689c6976f37d4246848b176d37d65eb8491176537b680892889bcf2d245c2832717c1377e1f984469bbb16dc27285969bb707bc0f689cc9793127c24d8bc89363376c5eb848f1361376e2458493135937462c8858d1ba125fe6ed897f091e2bea6edc48b092625f25dacbb5091a2f4a5e1c5a1178537660f789c4978716945e14dd7891625526e9c5a30b4a2f3a4cac993091626526e8c2150a59373e2cc91d89b9b10b421f90211b930e246e3c051075137160f48a229b830a9c19d830e9b6736cc4d28491136136ce24a8493176d36be6d788049b63035c3154daf820640826d6c49512ad2bae6d68aeb092a25fa6d6c491092625ea4c0caed092a26026d5c42d1b53014c02784449b4f409409291f69b4b0a147e84da1854e16d42cb46118c2216fa213c42723d9366615383169b2f0c9c8a34d958aae1be24dec1ef03da26f26c7c68d1b1d364e14e9230978b127c5e24d8f8afa0aca6c6ccc308a233226c2c1ed139d360624e85f69aff1b843914d3b853e16c42c444818902165a2e0cd3b0b8135f60f482b89adf168c2df4099809602626afc1ef1abb0a7c1594391871e0e426adc319244d0f9e04283e69ab30c6415383330621355e7e082509aab0c841a74d5383ce0aca6a8c435027612126a6c5550085350e153833d061d34f67f884ee9a770a7c9784d3988be16f269bc40d084934d62d9852c9a4f069c49c4d2580fe3ecc21f84410712041c01a4d118e9a12f2680c93908c2244a5dec49d177933fe1d191ea99e303c40854ce18b32166c5864cdf8dca47ca66ec02f1f79336e08182b499b317fc2f94cd78b5a0c9c2fc4cd5a0264522668c67d2046425a667c1e303aa1412651cc9918ab31543a44ca1a02a17e264fc19501ee04fa64ec0e1084931162ef8c448c471be430687252022188c2df4c7b8a5e136463d47bd8a5e1ef264dc5d318ad32662d492d298fb49442b982210a2131ee2d9852298f314ac3924bc7893e2f1a0fbc01f03ed31be0c6837698b30c04809908c817f02fc01a4385870a170262ac727212d31462b1925a988b1be439290969887016c8324c418ac61f4261fc5df0b42476261ed09f0b8530ee2d085a7158130c60698d4c985f12548ab4c2d8b5a3eea615c0cf235930a62ae9204984f05fc85446c5819e1b12287c5a90a1d034603880d0983b034c0d54c1b881e49923acc18923890cc6130833089a3153c3ac436386c6134260bc185254130561379258982701048e14c0d88564832604c48b23dd301e2a891da846309841184bf5880a0f423a2c4010e891cfe131873e8e7b017c39e43438b320d0a394c1dd0e510c160298304821f066408746078332181a5f9c0db00ad1d4e020875290d303dc958484f864e1c2a424c19f20d9209e06e91328ffb156c8fd43af83320eba3fdc19923611fe61398fca8f4b122c24888368f33143423e4795826e121a3c7c07300ea0c023c5c41704ee03223c2c5df0e3d1b5e36b87508ec7177c2f0885e8daf15343b191db0da61b5c33d859d0a9a1c7c2ef855b00e201d43f688690eff07bc128477182060ae23b5c1d3042d1d8e2ad87628ecf3f0412747638ec6157441f47638ec6153403a807103de094433b90110cf6167415985810bd51d8e2ae87de8ebf0a9c16f475983da13ba3aac43f0b1a17623a8c7510f9e0a1c3d447518a9a1ea42ad855d0ea21f3c40187fb0cee07ac37f84f5072e1fe23a8c54d00e201d42ad87cf100607ac126473783d6155c914473384da0872003c007000200348dc4729858e086a388c1d304351c3e2a784ec8d9b136c2ad85048d2345c42a246298aee492c2e1460f81aa11f2304c23f224111f6976860888ab073494c435f86be49bc71d44538b6e136429143cb9bc615ca1d7c0ff08f90eb60e4826504110c1628081d503e90bb60cc92248587165c1c5820789ca00d2101c5a10e1d07061a4834706320c520b5c05303e9059697382250ec5043e209847f096103062ae84e707aa150a057c0af018225740f6896c818307a40f58980815f252c4ac81ef129902962b185f90e921a4438482c30b0a1442030c26d0431015e02680928087168c26b92910b7d009e2aa8fc8802f14349564015802a043c0138017077e01841de8e1900c637e4714930d1c0608941768cdf25721e946f5401780c231041dd8c3b188a0bb49868c07186e018495c8d8d1865005695b810f002a009c0b58017077a010c01d84c10996133425b8061018202bc2f987fd08aa375c70d8cd901a605fc880862880870ef401d84c1099a02fc05e806300c2015c052809d008605e40be817f1c56386c6e48e151bf64c3495c830506aa0cfc7028ded057608948224043813a018405e80630046375c6e78ddf1bba0bb42e9930d257206140c58ccf1ba237346dc8dd5044a0c1409e81470085015e1de803b09821334030806300ae05946eb8dcf1bba0bb49868407199e374403880cd044a096482a4165877a1304031806100ae034c0e08c2b0406386c6fa8cd9080e4c340b28dff1b8a096483b80732079080e030806300ae0bb41f58cd119c23374986840700ee1d7c66a41c181a600ec25b862907be) (ReplayFast.packedGroup 6 0x5e409541e3847a078c2a15323897205fc60e532181ee181a31cc03b0c7144fe0c4913e812b037420683ef012a007c1ee531f89b61512967c10324153abe2a88eaea4ef4b3c93b531d89221be298dc13726330c6c18853178792150a98ac46b08814c4e09390b8a6170a8417e45898bc60a842c453098d0e178c1508cdb0b114c06638850d19194bde2c982e698fb135c2a787470e921d2c37e87090c2631f297ac1cb0a0d4bce14385531c490cc60c18330a13b157c84e51618aba4582609c0cf1825301e2488c0696d3177c5b44ce18b3a3382197c269065d417602d905ca37b05f48de518f81ba463a89cc25f22714bc602d9318a5db05ec94846638cc618740338005041536562cd8d94a5d312f43a69016a5cf123430650579f7a023c82b52e381c2421a852d0a50b7d4b7e24d870aa5bb15143fc852ca5b701e403f83fc99530d8c65451658b1a163c0804021863601ec03e80b70172459401044dd89ba0e7c28140bf817202fa96cc64b0c3114862908596a5a70c740dc8174a5970c9446a52c98b6e14a2925c2af249548f62db8fb324794b1e21684311f79492e9258034a58b06347de52c1806a04cc75352bd893a19fa650c32519424232937c1e924dd397e2458e5e96d317842f18b68a5730e7c2178444a29308fc8a452b780f601f418a52b3864a49ba78fc5ef02e93ab61928f3a98cb3c7c6328eac99bb337411e52b19f7a05c294ac07f25294ab6258810f1e47067c1884d299d6a3c8c69482431d813ad675a823f048e347275acd0b04823ad2952c327064a290a8c1c13523054a8613582710a893eee0588fbaa3b7136c28291db2533014c2814fdb8b26075c7ed51cd805e473294ac38900694a460738112871f0e3c1ee51a385c6468c16f4bc997922f0424e8bd6a4fb324479982251e01480e13c82188b5b16b49015277864a0d42937cf3b0d564232932c3db0ff9496e17c888ca4b304c4242524b820e04cc73e52498b6e48f68d58596a4770c9458a523593da27e41918a08a1af07a462c4fa5a3e6435c4f34e9b9f4a318c9628ea29d233a6c7485225850a092290fc1e9045148360f4908ca40b0b8c8fdc0fb0b2d476e26d8549218214128d5c2a923f5422602690889f4b476c8d54f8b9f4a3e2c2fa8fa2a3f70aac01a51f7881e107a8f9c327065627ba3dbc0150f6d47be13d821897df01745f751eb885a12240b09020a3bf04d424451db844e088463851d9992a3cdc8ebc2251e09474e7458c951c1e3d7479b8d4f1e09472e7d98035020e11028e2c49718a92c6619283271631470e464849f118d46e619282faa36b0c8c47c5043a08624bc24f8924a36324dc8d6c499125946ae77892c518fd001e02f800681e703cc07a8596a32f1e0c84b5015a02a335a8c1c435090945c629587149ba716fc84b8dd298ab315497e515b864e0d0a8acc8af08be22aa8abc3ed0be5452e3e582b2a28f14e47bb513b826e1222899c42f22530e6c21f5125926a12344905121816602c41a3410d8b56043288ec327069d3e6609287359f321cd2882c5ab093e10ac92485f6a2030e5c6274dff8836106406446d9810205d222bcdff09dd081e2718206821b1b647dc842b093e115c80b810d25bd11ce24f84729b4f0e6c22244738e4a1c8c3728fb91b4e11ca279c6ff20220ae415981030b0a13cc22250ef872a111a7e5c45d1f95434622e8922a1770d1c13e82790a4d42a633a86a8a14f126c49a483d907a1c4a84fca11091a286a841c09102e936160f78d849bb307b46ec5077824a05ba6c2cd851481419637c90458d521f82279c39509e540fe24d903ea02b40546ae504389361274491476785121d9a816c1eb1111409e8828576a04b0a247d890139fa20d3a7f8cde30aed3fbe09b9196941b35740f48a0c9fbf09ec9524fdb8a06014c0f84fd18c261ab27e5c5a523ad3eee062841e9f570a2c5324f538aa6158c7a94c3f8b3230fa66fc289050e27fa238c48b19be11c27cfc2870ae51aee82186ba9f370a2493e4f998dc611ca7c9c28b13893e4606c8f8f809a05ca7c6c2c9061d3e1e78984889f030c5490f83109eff16a45ce4a6d851215ca500ca0114da0a2c4e34a0185120a1c5004f7d8df21d1c2fb45fd8df21d1c2fe4f739c46492c8134f7184f6085a06cc16f02e6036404b4f6f89b248ea73dce7b0d1a0acc2c0857d23b1184614486109b9f154c6e74f53850e38927a4c287049502962d680a49e770a141a74775802a1dd2010c07b00423a9a794c2af061d3a1e7058f0119223ccc7438d4f1eb53c8608e82dc9e2f041c2224f1588d610fa789c41309653c3e461845b118d2bce5798b0309322be2579c49d09362bca784c8cb08ba231a73ec31b1cfa0c44779c19102dd30f62cc8c3c9d4f0c44189807d055d3a7603d807d06253a6e22e84611219390605680b703863902748c91108be2492157c2ad055e00d2747ce6d069a3b02746c49109793a26145889e9cff16747f74e7d82de05cc06c81c29cf71cbc8ef4e798922122c5994e7587fa03742124e73892219fa72fc49919be3eaa2edc52f0bb539760da83769c87158c8044cdb8852161c66d4e3b8b1a10dc2ea4e2ba5a217e2714c1e90565389e24f92fc9c4b493484b4e238ac615c2101c49d08ba080a66dccdb088938865a1848d1669387e7f681f09c3b157c1d087bc9c37)))) (q (q (q (ReplayFast.packedGroup 6 0x1144664819919624904039905ca5e34bc46218075001a32e41dc850b24d950566658c0501a6030c0e992671986142c28d8ccd081246ec91f8cc0a8274d0c03a8cb881db03b40398177018618c2a08c2bb042d503e6618451089a332466393d9833e4f62a06c0e319754f769ee8cb8a4d3085c017811e8ad3142c1398cb900ea09b465d827b199a016c12a92690d921bc432a940b0ad14f569ea8420a817031c06185f5199212cc25b84c7196650261a681ac801f061c02d82bf25ae41cc83f8661001e083a96bc00900164b5aa03c25504da09bc65b8cbf039a0afc94fc20f0c864a7aa02c23f044e26faa01c34d0d92195431a837905760b348e09131195e0bdc658905d279e03949f9540182f605f416bccaf05ae32fa8fdc0f923f54ffe8aa8ccca7fb114409153fba7b63eb49fcc51b199545160cf853f22894fde1df84c1198d4fd617b93f3828e04f29f8c17d04b61b229f7c07504c241ca87cc25904be32ec87c8cb8a7b310449ec53ed844632f41668cb6a16b0e2c85a53eb80c64d6c0338cb5006e074c01f8035071633029f4c18727cf32f41668caea7cb432465753e3816602d42b753e1847e32e2091c123195d4f7e1668cbca7bb4d0c9edc2c919791ece03a87b2a33b05dc0bf919d19914f6626084b2a7af089460253d587d633029e9c31b02e94f460bb8120a59714341bf840907714a96900930aa50b146494251b59e761aac7144a538aae1554548481599f62052522d1b5148a294c1958a74a36b4a94528832314c5242647291b51211239696588e4a79f034c0d44e2d80ea38b293ac0cd24e94f3631692f1279700441d952cba596235a9e4c899111e069c43653c7898203841b2819303854f1607e813ca47708641734b7f864e48ea5b1cb6316820c8c5bf53c393aa26f450153c18ab209427bfc5ab1efd4b6e35890aca49f01fc03e807b062e16542444d6d8abe493a1afc35f1ad94ade03c807b26d9493e1d092da9c5b098482e4d7186324ada291c58f0b26148a6b0c553249d1fc63f88d6099eb33d4716814f1ae138e615392b699ef053c67b4d699c7235a240fc0bb017201fc03e881ea77f052c0d551038e7a440c60b539789b24e5a0e5c3a1039642729dec489269a120a9ddc5e9271d26564ca8493091e2e029dcc03502763a9a9dbc07d00fe45429dac4930df14ece24b91f4a7631bf4623858509e13fa623f8fe8a2bf169c93c8d5c9beb277c58281eb147537166fa8dc515493f1e2a78fc687d315541f4915f09e94ebe2c282b2a75b1ae436d53ab826e35629d4c54f08ad4e9e8839326a727155c9c953a58372134a362c17f0d89108e25b8422a14b169c85253a391a207bc4a153a181b605d28d8d043236224fa9cfc5b705cd4e76270854483eb08ec0fa539b83da465a9ccd09b243d4e5e9a1852ca40b0b7c171819b240a04729cac48905da120a9c9c1ef08ad4e462cb852d05a740a41695141803a4502169c27905a6085a9c7c1ed08ad4e3626c85038abe0e84281509183fa4242966c3a1087d3fc67f884f48f2b0f5c3ca4f23882e104c8df4ef783323c8a755ceab259a31b2755ceab044a088c7624eab9d56089c77b538b8be205c2012c0330056009400e831b1e511a069ad82270d014e26216933aa5fb126c97e50e18b4a1264803408782a6010406780870ab21d4a7aac0e702f64382719c5311ea90bee028843e854b0cac15282fa8903120418a4d798b4e16fa67dcd791c6633ea9c3c55f0a114b8e1f78049241d38de07880f5090935ee03e827725c535e60a98cfa9aef054c0a48ce48f3310243cc4d739d9a3cdc1108f0499fb03842694ceb99d6053c0a48cfc99d733ac0a98e369ad335a46614d639ac632da6b6ccc71ada052c6bd4d679ace052c6bb4d699af2052c6b44d639ac6052c6b94cfb99f605246744e33829e38ca4f0ca2b13c207bc4e64b0d83d207ac58653858aa6484a9adc03d26b54e0e01e8068a7030894331537f843a08641679028a6fb1f2c15b537b8072021a9bccc6d077e3b7a9bbc0ed02254dd6079810aa6e703b409553718ada08dc2a2536f8c6603229b6c31d02e14dae0f0823ca6d3065c1868140a047117c2d285bd204638a29b3c38308de0f426dac3bf1b694d96236813ea01b078480646818d020a3a9b1c5bb0a714d8616382cf26bf145c2cb4dc382fa370a9aec3a90062042a9adc22700cd4d66269840f22dd4d5e2268462a6ab0e0c20083b4a6a700e4034535181620314210490d889a24329a7c08511714d1e00d934685fb0a9417e534d833204f29a5c19d02414d2616b82cd06e1339e03a807319cd05ae27d816a8cdb32ec65a866d19714d1e01883a8a1ff05ec87f8110a68b232c463849d11a5424e26c9092a687076c1398216a68300340098664a5a3314414592d0a67f23f40d3887a910b242449f81a711093f7613890e51fb94c7e2ad931ea67b102c2b4533b87ae122299cc27b0439381e253840d0905115e703857b08ad381e70385be8ddb104c1ee44a3894604ac32586ec9c1b154c70653378aba489a3a5c33906e11c1e383874aa66b0f6c2415333891e1be2622c599092a311290cc3ef24314cc62868f6c8c1f0964307532f8aba4a8a833c18d00f60384833532d82c204fa871c05921c54cae814821aa55f101c957532980fa09cc064532788020e0c1d9532581d2) (ReplayFast.packedGroup 6 0x48f4851412980ba32bc65f8ccb0a36333428b864300b6330c204818104ce01cc31a83790d921954198802f0ca232e46018cc300ba32bc039818101ca099c83f844d198e1144664805b0c6a0de4317864b237a0cb40948cb30696051c88f465199860174657807303020394133907f089a331c2288cc900b618d41bc862f0c96459c17c9131028e46f41a5911f19650cc60c0827304da32e465d940b0661190e6618ccd08120174657818100e6016c13380e5006200bc15d82311976045410b93430c5e031c65c864b05f204b42368690894b0d641a343cf84de09d465d8cb9022a08943d943b780ba32bc0118029017a458c0718cbf21ee0afc65b42358c861152118c26d005e50420d2c2bb043503e632883790ce2193433081cd057e08c410482852261017607c805d199a09ec65b81a504ee32e41388cbb27ae43ec15d9268834b03e402e8ccd04f632dc07b8cb104fa32fc13b8cb905f2073413384a480bb069407c80f7196201cc13383cf197609b411a8c05198632dc02e84090c5e034c1db423581ee32c407c83cf197609bc65f826b19720be41368cb7039a099c11a43cf879e32dc65e82cd24d1147628e935e879f4f5c9788115034a03dc658807304ce02f4661850d230240ba0d2c0f9018e02cc07b8cb104ce008c014809d030a05e40c18cc9196632fc7f58c1504f233346028cbb196e0894661879927ee109207cccc301f233343378029004602f41e780c90196069465f8c17196e03dc65882670a1a10240708cb302f201cc81782bb21b119be0148023017a0f3c06481a5197e305c65b93d7197632f41658359224103e61e78ccb01f603e4942856e879f0f3c60280d501a632ec1dbc3b719650f3e0d28cbf079e32f416593d0879f103407b8cb100e6099c1ff8c17196e017431b86cf041e33141ff807304ce017431b86cf0ffa0f3c237840f19910f3e1ff803100360f441e7838107be0ea4660420f87fe105c20a8cc319924d9c66241a5982e32dc02e80f7196201cc1338183034a07d410783ff082e105431b8cc3199233143679366841f069407d80f9041e4a1466544a58cbe08d63378234841f15bc0d241f5804600a405e80cb210d069607b8cb10306305c65b826701ca008c01480bd199a07d406580c9081e330c664850d0bea0694386933c834b103c664840d198a11bc050864f0dde04ac2528147096e06947fc8cb283eb333407b8cb100e6099c0c18c17196e017497886350de207d4664820f05a31434661420f8bea099c99e41f5a5e2330c65e934b182e32dc286805d01ee32c40398267030618d482080fb01f2006c15d82d108aa083c8178597197207249eb8cb51976136c0fa9252a70713842cb4c17a7be305a934c0bd0241099e9348ccd04ce4fe41338255253f00bc10c526984ce0954017821704d232fc9ed8266982f00bc10b4521982e331228fc51f0a41451625a8cc8a1f3451421a84b484cf008c65b8267199a02f420890f8a4b704746574ddd855237446ee50bf84ce1144286929ea0fb05ec072800324824fcc85f501b817a04727ddc271210d18260698068876f495c65e432f84da0a520efd26d196d07768208454817b301466181df197e065c6588073033e33240cd8caf017a32dc0bb80c3080e11445f781dc83bf02f465b8177018a02c4061826503be32bc0ca819d031e32c46648cb300e6034c1db8cbb1f760cbc32a8608865f02f465b805d02ee0cba7ddc34b23150ede0ef8caf031e32cc0698177018a02c41a683b70c1346340d643b783be32bc0c78cb301a606546588073033a332405e8cb704ca01740bb8655065f1b2416ac4071985077e05e8cb70186077c11281dc83bf02f465b817701864c0c06a81dda34232ea0e3c53f198904661f58fba822b035460240ed81aa4d6a05ec0bd018649a465e40bd995e301408a8cb3032232fc0c98cc9031a32c406180bd042e4fbc15d8ccd20a2102c134864501da0de406a832e817b32cc0c88cbf031a32c405e81dd03b6496c65c4115980a02f40698115199a4fbc0e981db196a32e401e80670c2e187c31e8683023232fc3049382823305dc0cb940f2482044a08acc0525e2045401e94151969045605e901b01a605dc08a8067001249aa08ac059017a05dc069901b20fa41546588269032e32fa05ec0c3180a02f4933821d196a089c9f68cbb195e0edc8c540bd9996301402c81770162030c285851b0a3a33346618409022a32bc0cd8195031e32fc6588cb304d201cc06991bb0c5e330433780bd042e4d0c0e38cb904620a1c14a8cba817b02f405b821527da0b5408c90b519690456665851b199a330c2048c0527ba0454664819f0326077a9eecc050162030c10b81d3196a089c65d8299076f301465e822719760da41ac81df83be32ca08accc308a2333428581770576045432386c3076e0ee4032800d00224174134826327ba32fa9f7c0c327f2086292dc31724b54e0ea0b8cbaa4d30b34934432f865e32ea1dbc451076d406e15d93431972098c03a80c3042e074c65a8c0520364bc62048cc283bf332c60280d3197e05dc061805925e20aec3b582172686087465a81df03ba32e4285851d0a36165c6618ccd08124fbc8dd861b19824e0c1df8437198d4bc660280d3197e505465a82271976505c66692f11985505e0589174a5e305dc134840925e2)) (q (ReplayFast.packedGroup 6 0x4422094c05b000e32dc0068cc9002632c402e8caf04ce039423f8cc500ee04a40968ccd04fa32fc0c390e8825b004c658800d199211fc662846d00b6001c65b8cc30a1a498a094c0c700b60034664805d195e039404e811519760edc08b863f0d9604a202dc007196e00346648cc300ba32bc05e844d198e016c08a80611976031c26083b704e209ac2568ccd1972143422a93070251016e661805d195e1134663800d1992008c014805b02f632cc8e380c72235016e0038cb7197a016c65f8cc3001a332409681f527ae464465d41f5800e32dc0098cb104ce00bc3d99233197104b6285850d27fd016e02e8caf000e32dc13380e5057e016c66680f920b9016e02d8007196e003466480131962330c13380230a1a04b481793d70383445c65d412d801a33240098cb1004600a405e8077198a104c23f936e80b700346648013196202f4063805b00ee331423f84b480b704b465d8007196e0174657805b04ce41cc33081c1199a09dc65c93d721f5070666182670a1a4f5c106412d800e32dc661805d195e016c133827104d6333465c850d00ea07ec22a4007801a33240038273197201d4133826d1976045402e8caf00b609e465f81870c6e1b3c09480c7017a12d2094c0131962330c236847f0e8a331207ec4131fd1001e0068cc900c2004c6588cc300ba32bc13380e5004600a401780bd238e103c659817b180a001c2268cc7098212b423f8cc500ee18c2003c00d1992004c6588cc300ba32bc13380e50c5a001c03b83bd198a330423f84ae80c3008c01480bd01964372006c02f00c232dc09682792822018465b812d04f201746578189198611440098cb101fe03f413380e5005e44fc32386c3025241fc03a8077001a32e466283b90a16087c2a082d90b2d04a60178128825b018465b802f197e04b40e08115197609b4094c1290a1608620e0ccbf1986039402e8caf025a0624228826720fe03e466685f510a104b60308cb7046232ec08a82bb00ba32bc0c4802f043615a410b406180ba32bc03082bf03ea32fa030c12d1976330c0308ccd0a1a070402e8caf0312114413380e502524b5c83f41f5825a32ec6618061199a14340e080bd0576129465e41c19986017465780e504d609bc65c8cbf057e08d489f406181f204b465d827103ea0182096c12d1809069628693d7002d04b608a805d195e0624661845104ce089400b850d199a018407cc07500ee071c65c406180ba32bc133818919861144072862c802f1b049a083b88027330c02e8caf00b6099c039818100c232dc1ac8cbb0382045428580171992114420386370d860ee400993d70cc9005e0d28cbf00520d6465d80f9004602f410780c9002e33340308cb700ba04946618caf0062006c0968401198a03846028cb30e620aec198412d834a32fc0148359197603e401180bd022a083c064805d195e0604039805b04ce0394317864b079e0aec1a482f7065a04b21e7c07300c232dc02e8caf03020d6465d81150382142c13393d7205d06961ac8cbb00c232dc02e8caf057e06921acc017199a008c01480bd04e2083c07180c8841f005c2088ccc8383005c6668411197601746578061196e083c15f8cbf057603e409280310036008c01480bd0382017465780bd024a005c6668cbb01f2083c15d8061196e0afc65f8cbd079e332408a818104ce01cc02d83590c5e192c07280bd069214fc17b8520879f00a40118031003621241a48355055e43e418a435980ba32bc0308cb7041e0afc65f82bb197603e400b8ccd024a330c018801b004600a405e8401198a0cc629f81c186920abc0e0420f997603e40308cb700ba32bc0118029017a083c1ff80c901c230143988cb2841f32ec0d28cbf022a005c666805d195e06040398cc304ce039483f845122aa33220d2c0f9022a005c6668061196e0174657818100e6330c02d8267004600a405e81a50c5e1d0432886cb08a232e4664820f019214fc662838307a20cb62368632834b01746578023005202f41ff80c901c230146a78cb281f3045400b8ccd00c232dc02e8caf0302330c13380e5017a031c13e8277197e32e415f82f901f21944096840708da451200bc061196e017465781811986099c2868409002e069465d8115065a301415f83cf197d069600b80c71986018465b850d00ba32bc0c080e5017a09ac1378cb9197e0734a0382f9057e42fc226873f1992331c32f864b0c1604b200bccc300c232dc286805d195e03940118029017a069400b80cb022a04a40648cbb057e103c2068cbf197a33246628359226e440a00bccc30812018465b805d195e0604039805b04ce18d4820833119764f5c00b8c05000a4152198c05d195e018465b832d197a0afc65f81a5017a1292196ccc308120174657818104ce01cc072905c834b330c2048061196e143402e8caf030201cc13380e505764174094ccc300ba32bc0728023005202f406580c9081e10346648759198901860178129034a04540308cba834b0494094832d005e0cc4139827904da32e465f8cbb034a1942198c129253d0cb6661805d004600a401780bd07fe10242038ccd199209ec10f80c90556040421a8632825300bc094827927b6085a094c05d024a45940178129022a32ec851826d23160aac1708c0506d2034c65941299996145c018801b004600a401781291976) (ReplayFast.packedGroup 6 0x964035811508fa0efc6638007017a4674659811d195e06247f38cc880d7001c05e8023823a008a00ac50d0029008e0118015802a3332011cc050252004c65b8caf04b2089408a8799081206941df8451198e332400bc4c11fc9004e6658cc3004609cc13d8ccd002609e465f80c70252045413f8c0501f2005c65a866d00d60d340e08cb281f330141138cb5002f074c91f4013980a33041de80f9004609cc65c812900261c44a028cb48027301466083bd007e03e4011827b199a10241398cb900ea09e465f82550252004c6598123044e32d465e80170ba613342354123822a30149f490e281f3008c13d8ccd081209cc65c807504f232fc12a80c702520454602850b0a2e084c0918cc5039e330401f837f077a03e48e441238792152a07cc50b081204546028059000e02f41138cb5247e33041de83b520e204748398187195d008e0318129022a301402c80bd20d2331403b8cc3004610041c182271996005465a8cbd199a499c85e876b059a0b1c167825d0a16145c65f8caf0b2e061c8399071076a0efc1de8cc7086e3302011c063017a008c664840f0192103c602842527ee1ee2011c129000e02f400a8ccd004609741c1840100ee04546028059000e02f4839907102461cf407c83b88247097408a8c0500b2474430b850b24ce4d6c65a4023804606240914129997604a466190f3002a33341498421038e0f7c2048c05025a0fb41fa8cc519820ef41e690610769071e1c1837f27aa33120e0cc05077e10942668cc6825b0dac65e4129865e32dc8ba82d11999045e814821881f34f9c9fe40a984ba41ca050c1170279008e0c4818b05ad004e65e8013197609b413080752802034c15d8063059a32bc0118c431c5a490488b8d8c8047038c05e83ff004643da009c261045e01d4a0080d30576018c02c8007017a09fc0508227197a32d4a0181d3015204a403480f91982014c009412980c6001c01b803f1982004e94a801281530d3430b80a90d42045e17b91c081f30ef466140a9800e02f430b861d0d42196c89893cf27e632c2050d401057632ec08a8007017a4f6c65f834d0152028465e82cd059e0b1c65793eb20fa49aa054ccbf197201ec6588d9905f21ec2050d4010576045400382f7054e470435183790c3641ac9f582db195d005e2048cc704ba04541df8017197201d40508cb727ae1e62050ccc7077e42f43888cbf059a32bc22681872799005e12e8115002e49b408b409d89b6141a035c03d04ba04543cc806b196e185c0319085017a097491c879919724ca465b4017877e1e640ef4015802e301404e8cbb1996104465e8015014232dc1128259022a02a42858cc301f2331c2e98539025211f41de8cc10a0232d40e4820b209e185c9ad4129800e0b54664800d27c903e66658cc30a16005c602809d1976104465e8015014232dc1128259196604542b08bf717f203e403686630c1e185c30f865b014e0b548278683025a3324106834b069a0aec4248cbe81534f8c00b40a18166146c2b740178822332c05e80a9013a32ec12c8ccb014232f400a8cb3022a104400380bd0252331c2e984250a6e13042858cc919860b540bf801708a2496a094cccb197a027465d80a1180a0054659811501f201b430e865b025104b61478553035a12ec9404129822a104405e84250f721edc25b80c904fa32fc0be94088143104405e80a1022f4f5c65b4015882202f40708c05002a0894054ccb7014309ec28d9292802b046c66380e1022a104400a81171972185c84280a9196e09ec050411b81c2104486a4117980a01b407cc3bf198502a600380bd209e43ec15d811b195e0afc65f827d06b644e200acc0501c2104405e807d04ee35ec8898015195e330c6128cc7089a01b48839327038d028605e80630a364ca49338cb9247232d204ec27123410186266841e80bb001c80d405b82fe497a007c0e31f7500366598c05001a003c9868cba801b008c05e800d04e2443a011c07f002733142008cc2801f028405380bd00c632dc3988d4f044a005415d8cbf00da212430e834b0cb606b425b800e801b32cc6028cbb001a028405383ff002632dc0118cbf069a016c15d805d096e130487f81ad0ade000c32c851b0c36330c6da860880bb0ffc05e84b280b732fc1a68c05001a0284054876b199632d428d86811f5a4f82011ccb3180a004c65b83ff017a12cc60284c1198e455428d8cc31b6a2432009c0a1014e02a405e87311a9e0aec65f88490696003c25b81ad22aa196c2859380801f0ffc259400d84f609f465b8d4f197d001e05e8029004600c402e8caf1986004c658800707fe10242038401199a3324662847f07ba3f5c0878cb31bfe09ec138827d196e32ec65f8d4f1809001e0098cb100ba32bc13380e5004600a405e800d1992016c0078007199a03e420b80c901c2445c65984c51975001e0068cc9001e004c65880230382330c0038cb70a1a0034664800f00c2016c02e8caf04ce008c01493d7002e05ec8e38cb2801f016c0038cb7198601746578267025202740968ccd0a1a003c65f826f04ea32ec65c93d70cba199c3619261259633142578cc0813b031c02d8007196e00346648cc300ba32bc072809d022a32ec1db827104d6045c6668cb90c8a14340ee412d80b6001c65b805d195e099c072827d04ee32fc65c8187057e))) (q (q (ReplayFast.packedGroup 6 0x2d6e5bf8b5a998710541ee40298052042a660c54f0bf532fe269818f196d32f62b691be997707b42544b11a4522c4265cc0cd250d32de67e81bb09a532d62c986309897153c50947319ca638c47258dbf0e62312a132d3470889098613282611ddd32ce195870a9963169c2d08b40995f2f245f047b382f21eca656c55314d90de601f837898fb16ac6c04c43863a3972618c40125f1309630193a48c83038c32041d989ca4dc20b5c1d902d5305e0669352980b103490c4c0388924aba016c14926490086016802085b7057416d4bf98ab645da5fbc07119cd05160ca814497df037402b438d81ce0e325f4c41325592efe18d92c09647167473d49098aa63e6a3bfc5570efd239686889348043006401043e589220f92424c3191d4d1ee62cc859d16011ede027901c8f67033c9df47b18216014490e47ad83024dda3d5c24126f51e66026838907e60ea23acc30d016202cc66e4361832e491a1abc35706c217ca103c109020e081a13cc27904391d1624e92e885fb0bf409291e28e83158c94041c38ac6070a39fc5b318f61cd6961931104f61daa386cfe50e0f103c05884b28de315442b846ef842a0792367c56318fa3262360c551204d1a8e23484408d4311a408e80ef01f61102105c603063a48ac1054689891e049c39a4683a49a16fa340c10320ed19c626c909c8cdf158c1a146678b4216fc333872e8cdb154c8ff46678d624472332c5530c19198e2348dcc8cc314bc6de465f8aa63d2232eccfd0841194602183951ade1c949848722810b021424a8fc104a50a3e143828e8c8b0c6c09b80d88a1f135c64c87070a1d190e2a4854304ee15ba0e1c83d0ae101ae2b1806a81bf037c0e146398476079231bc469243918c617082e304f2045a17cceef05f23be230fc4fd0a65183e2348ffc8c17169c3b4409d8ab602722fdc1ed0a2517d62bb86130d15144e2ce871f0bd61c0434685128ad3155c0f782748a43155c0f786fd0d0e144e9d784ee898b1e0c8f644c3864a17ea25dc17502da0c6c96344ad82f606aa254c2a12295129621683d7272a111223ec55f013a4584239c04b01f90ffe28d933887db04f40a1819909050f46040824118c90f3e0599172879b05ec61843cb8c0647721dbc407097211241d993ad08c50ed6191832b16f50eae20683dc86f30f0499190810c110d660748638866305c4024816e865f18342bf84ec865b03c409f42db81e2063409f42d996322c8a16bcbb30ab22a8216acbc917d10b462549258858b157497d42bf806608f413b80c0851f154c2b183cb0e6d09d637e8687251213ba139cf1d1dda088c656426d87461112135c57f1f91099e24a920884b70a1c90f42598a9e4e3a124d0130ae508d6018801f021500360068d2b1a1a08fc69042318bda17c41b9421f977e12745ea42138b1a1654170420fa3de1512106c3b10a25082e301831d23f108262da81fb90d20b82035c54f09ae15c46f184ec80c7018c03541f58ab2021424a8d5683bf092489382b283bb158498f41cf885611ca0e4c6891c3504b618d812c838f154c2f541c1858a112c38541a58aba163499d91f502620692096d1f1025a44ea0d2cf23096504b677b8f12825315841e487fc8247067c2594115a2c20e6c01a84e9047604461eb917a81fb037404940f981220e8c1fe40a98b26162c16f406d81e24cb202ec0d70151008e4728909064e0cac4734013863a0dda006c00d1e4a090c762400d848e090475b400b8ade10542a4400781b64952002c3d3000715748df40018002008c65d825b197e095c65c825d199a09649fd8cb680030004661805d195e004c204840701c233340068cc88003001c0008cb700064f6c0098c05206a32d4113940c800704440038001196e001402e8caf0026032c602805920aa000c01e905d196a0aec07c400580ea01cc65c8cb103b648ca000c00b000e017465780130196301402c8bf717f2008c65d806d0696000430b861d0c3e03f432d868319660a3c0bd93cf035a154c364849300e61eaa000c00b0026032c60280670222000400240fd86b632f2036c00b000e0174657801301fa01b4002411180260174657806d82f603846594005804632ec005805d195e004c0658c0500b21b24839905517de185c330800500da082c1d88cc281fb017465780130196301403a8073014632e465883ab2091008e07180128017004c0118c04800f004ca068007180a002c1138225022232d40e98cb68017004c0658c0500ba32bc65f818700164c0c65b400b800e3014005803d196a03e60e980130166085a005c05d195e32fc0c38c0500b2004c0659055000e32fc02e8caf002602cc03a8001001632e407c8cb503aa044407e8617209e04543b58cb6822b0afc1044111802602cc6028225042e32da07ec0130196019c60240f9800e01746578cbf180a089c07c8cb7057e1eb207cd413000f001c65f40bd898603f2050c111208e4d6a003c013281a03e40398cb100120aec02e8caf030e004c6028007017a0384659834d022242ac322814706f2028207cc2bb00ba32bc0c380130196301402c86c920e61954831805d195e061c00980cb180a016400380bd01c2038c6598cbb20a20d348de8cb127ea4f3a035c1d32169008e112940c8027330c00380bd0026029c0114015881a073a009c013196e00546028129044a) (ReplayFast.packedGroup 6 0x45ce21d8596a2d3024402a51678916124c4d5516392be124c5255137851242b2898c1b925a603c49b6506d86562b12801c491164526d65dd849513693e0609b8f809c5f047c84c843108811a26215849f0d112ebe89b8495175d35de2af913092a735dc71789529e2f122c4cf4e2f891a25526bbc495091e283a4acc959092a284a4c6cb37092a26323d8c0f10f61358e43f8495123d2f16801819720d92ef65de8bc4827304e46b184870b2a3bda6b1c139091133de6b18d7719ee38ba5e3c5911e2e428a10fc21f09362f1a508ca110b822baa8a5ca9109222aaa508d14b0926125459a4233846628442498952a297261c248898aa29307a45055121a24240828a2c495091e2cca89bc9ab091a26825d7c48f175d2dae5b5849116bd13ee27d9136a27f03ec17051398096013c0ba4a8d873e44e2318c5530aa22a320cdc6031f9d02a62c585930b2218c4077811d0186066c054435d816645a21aac35506b944e626c83a72221137e1d0841c841f49b410740a989be0864054493b9102069c49d5137886e165a7edc5931fb544c61d0922125993f6e7ed8504898b47b439786b10e4a1a5c19284c5229242b20fbc03303ed006e00d8096a257483450e51298426045a5e2cbc517a5449e198809726d906be0d7837483c7078c2a35121885a4e5288fcdd913b9446e0268174a22f10b42cb511385f600d2888cfb3217d3cfe134825d1e7d443e19d833d0191442622f8894a20f12cc0cc8488a2071644103844085f70bec22050078b42122c24d9006a1ff24b422e893ea1f703c40a140858ab202125d4c4e101e51aae84686ab21592dfe2a88e5296b721a41734b55842a4b22596c4e1217d0f365aa83cd1156383446143138626479253bc15704a525964b2849514ed28361788f76879b2cb41e687250d0e2b845068a7c96ab2d545d4470b87b6150a17ec32b1f721a54385849705f92d56573939315052c7e30181b900251d962a791fe841706e43b2820b18490f362df90970b4e2cba1dac56b0ada0322191c323076a2c7a01ec03d07990ed619183b516a90c8e5ad832316fe2cba132cfb7027e0cb4132465189ae168c2cc8650a1f308bc08850f79f661102879c4d50e1d145628d8515240943a605a80c503753fa68d7837493af3fa40b949bf937e275a871c46b088d3fbe7de936c9b9b37347f750e187ae3fba4dfc1ef137d437624590e0a1ab01341d450d1a58e05ba779c1971de53ade9dd85fa8eeb1dd475b4e7b8eea39ea3c5c7750f15281e3ba8a068f6f1dd43db48498eea21226c6c7751b19081e3ba820686c31dd41b0420b8eea082a834c77520d142d63ba90b4801f1dd400750bf8eea492285ec7752771428e3ba91e89e531dd479450678eea419a5dfc775177d426e3ba924aa10f1dd494a50858eea472a6ffc7751bfd42063ba91aa855f1dd41574ea78eea3a9a692c7751a490b0e3ba82c2a0ff1dd490b46bd8eea1af283ec775248d30563ba8c14a0ef1dd48e741b78eea06da7f5c7751fd541ae3ba916281931dd406440358eea00d27d9c7751f65418627092dca0bb0c7499b505b8cf21c042a78fa709de08bc26a8544a0a3153c3b4504f81ba1082824c3a108f913261d39297088904563ba811507464582189c42d063604dc7f784c90a7a0c4a264c775063604dc89d92a307b613241988ea6a08f105c25950358bbe2462183c7750ab64a8c9db84db21ce0c1c23e4e4b87ae04449b48486860f04441d2823b060e392a817c775140e4cd401a502789ee165a80ec59720371dd48955013851226fa7e8c7e11fa232b27fbc55d23b9077611781dc9fd34b140ba4fcd8bc23f327efc18d02ba06ea7e4c77500f200d47d99128814303540504fc1a3f604727ddc4e10a961fe469a4f9b82062fc27c7cf691e0214347bc4f898aaa394a7c2c603063a416a7c1c20501493dee8ff89449be3088c6f84f4da01611a4160444f8636113a0b6c09702d93d2637e8687275e1342729c5e125cd38567298e14998b0a7c6624f2589323a32701c4511c053c8e2d985d89e270b142c891f49ddb089c63b4e139ca6384a75bc595140e37d611d83149b8b01447c74cf5885a3eda291c5930b1e16542948fdf0a45338e2a1854904ee4daa146c55f07420a3257dc4df03a6141257acdc51be91fc63f88cf502a605246714af395e62bd457d4d079a66054c7454cef847e341a23dc07100ee33ba148c47b08260e3a0a5c14b052132c62d28cb09a3701d403880771a3539ee7d984449cbb11342258f4c9ca7394c228844b1f05394e7c2844d1f11392e2cb8a07886a10cc01a49cd939a0a245034e35a316031c6a74dd589b636b665e864284bf3edc2cb4233892236b20e6c1cd04be08ca6e1c02d25b2019a6dccdb9030205ec0c38e349b7336e40bc81831ba936e66e18db88f1701f43c54e3188961eb2716c0b1018a10925f2c4d703da13c257acb09093e2bd25e2cbc517c91e0e3c185bc9c230c641874de3a1920b9a6dfcd8513c636f60f581ed148136d67bd93311e0936061ec8d809b1b0d041578f809b03129c2434d7b9fee1eb2033c03b01a6019a6abc0532221353e07184249a573a4448b4ce798624184993422da13608b2176c3af05da110266ec44908963842666c3d70005332e9668591213933262b08c7c998f14dc3664cc58b4e2fc2311c5990c45)) (q (ReplayFast.packedGroup 6 0x44dc4f1416d85de156c935819b013a169c2de87250d2e1c9c94f8599074e3e348c0816d1d4e36349314f8d813a0e9c1cf93b7063635948d5843d2109359626d8f8c85df169c2de855b24d6066c9db809d05a21b34391929f0b760d041d382ef02da3a9c17e829320f6273c6b28a089d4f16ec17783410d9a4a7c149907b13de35944dd4d8d8fa2077415242d183360c6c09b84331b8a3a9c3ba82d11b194a262ad819b25114a7e94f85bb25131b3483d829325114a7e93592958ab6066c20e4fa98e56184c39286d11f514a4e2a98551148d4a261788e9aa50f15442a98a349d17133474552859d9232441138f32a4d7469c2dd82f10d9a41ec74d91811142224c622886c93f347fc61e85e313f149a60cc80c89f1b0ab47c65263942a394c510526183d2457a8e5c3d7058a104432151c9a3961b327d4cfa902521bc21f3c49507cd040611d8309020200d27c6c6cd20f618e26cad26d1f19254624a895094e715542ab8a46931b425c39185a10bbe26345e78768931b2ebc4c882fd13190c8e2d085df212e1da439283231b2a15544e043239392156450942d985b2117c19149cd94e62732837c4fb241507962cb81e51f65073683781cca2cf459c44f4c7582ca31d41108c82a15313842964a73851629ca84fc3d301913c9612590a91e750936143824c8d07154c341439d873a472214dc04b0535283e507909e9897297452b8f2514b11b6636c825294e70a1c53949ad8aa2312a4d2d261135a12344d25261892a123c5d9524fa49e23c292fc55b20c1493e22e88ec98e70bcc63952338ab6086c83d8afaa2cf226422e8894941f122c2488a0e8d070a1c3414a8f8aa6154454749afa2ce26ba8c0c5530aa22702639c46b18e53d9e7b691811ecd359e919803499d733ac6b38000a21344241885233940e48ca529ca53249d1c2e776807d20361c2c01a524da51e493292dc57b195d496626a922c882f105c32152558a9e154c52f52539162123c437524f977615645584be18bbe17845f0524da036445a925c883092624f2924c0b327c6078a923c4e1248a1fe4292434781c63df20cbc30f068e0c3c0cb8314828710c40a15241898213340d08dfea47b154c2a78aaea473012407e50b7a3ce46c27bed2a1052d34de2a9854f1169315e91b934b23c52c662708cbd2002152240fc81f0889275e69b83fc81b3036458c89d696c7315c85b8e8096af251c2b189489633025c0588fbc886704dc21983db09110afe27382bf17cd0b665b182d906562c645ab4bc98bbe3df210fc21f179148ce1ed8392a45b15748bd823d0a8535961448d64903f164440f8fb29bef37dc1df8c34a45717fc2ec50b7877a3a0a5d6c493175934f62d9846a995f166c69e493b806232ba482c93b12093e1e28d854497bb42dc5ee4caf87b64ef20e1c5a903852f9e1ea917a97bf059c1fe4bd19f0e12125e7c5530aa2153c545421f843e2f7c24c8bce9793087c5f342d597920b54657849917a1488680d800aa433157400552179072406a904d0f51a9d47ee1fb8e2d256147e6207842099530efc6b4422384463062652c46f19490d8e1b18ca8a3e30f0460c4881840a2202054c4d901511fc6047842484471fc41118cf6a33b12546ca510990d20b727bbc55d07f931ce6398f76a0f74d0c1ff931e9a5724ac49a849f129131ce6398d2a9e4710fc6b68fb29e1b442444f4ef58c023c8a639ce9123390e1e1c3907a84ef31d41dd8c728017002c2a2423d84ee08f2776c5450a8e01fc80d4ea99d524b9463582251d813aa677a8eed1d5131de7868c76a06f3cbc79683bd18fd3c4681b83709e1b3c341de8f10980302cc6005037869238b481b84249803030c0de41ad81a606b21b1c363180146de22c83c1077e46dc1138ed2a3d3103c26951a781c6469a8cec93d08b624aa83dd19d1ec50d26063907a8247067c09180c70691469610a9204a33b32441de8f6899373fe464e437586f60dd4916826f2349316e62e8c9b18b52f1e6b683a1178d35fe6bf85be96bf2d7c5c7c491091a12544d44b5f8bd22e3c4ce919d091e2eb2574c45f124d25ee4bd849515d1259e4b38495091a25a24b3c967091e2a1a4c8cb5f092a264253bc985091e2c0a50dc5e9215e0a140f48a76933f123c246899e92af255c2478a1aa28b11ac8104e7983ce09424c3d145130e12344c4498b9316123c5a14e219cf238828edc32b18a10cbe2df87250e4e1bf419751cf89221da28d5cbbf235600d25d5c5f125e926be5e9848f135d2e3e5c7846108be2eaa5c7cb8b08ba2e3a8e5c5bb0a6d25ee4bd848d12f934ee2158d3aa393157c9879386a38f230c22f88c6a38307b46ae4a69850e29a28dec5311eed46be0848107214546ae0998ef31b193cae1128f2aa33b124c61e49bd937a4f0c8c8c1eb146146061de8c949e2f1244305416d824248dc84c80b1031e05b24cecf171339349e1d88f6c920721fc69389028b1316742c446cf8b521b3a3d5c0cd0f5509ae2bc826aa1bb117486e51778a9e4c1223dc07308f5369e2178da6838316ac0e0420985d20822197c59b065d415602c905489470614251438d80760e3239fc52f0e7d45d62af917684d7179413543d184fe0f4285ec0d727e1045694781149e53493c85e4d3b8b3a34ea3c9c5e30f253a762ad91da9bf33a747944ae9891e2ba25dacdf91769) (ReplayFast.packedGroup 6 0x2e3c4ce473787423c8a135c55b04d50d5e27283568afb122c4cf451389ce2f9a1f2c5511ce50dde0248fc884eb3124817426b818e3752119c5ab0e89073e0f5816c81d70a1c0424027816644d41bb401381b203ac009802714a64e4c9c789ce82db09ac92d8768804f234c009c0eb02da03640138e0d039e08cc00989c115124e6c52b8d5927560494289401381b2073c7068013166a271a009c0d904662f3c0e78e0d212e1cb437b87250dfa16849dd939b03da445413a84f509aa160c08183952416111c22c80131896296a009c4450b1a0c743fa920b212e1c9437286d1066648bc6ac812f142a049411d81fd24da39ec859827f00aa02040af808d00260ed42f68543079211dc1f28a9c8467073c1198bcf15d5144e5438fcb1509073e70690970e4a144c5e781cf13824e6c0f68a5704ea0ccc9178103163e001c96941cf863a38344438e0d212e1c9437e93bb273607b413a84f502060e541cb920b088a29ec53c8a550b2a073a289ce0d0a2627045e78b2e8a2738342aa8513188a252a289c5551c1a2cba013c0eb01b205b446288891146425c39286fd0b4207ac39b9101004e13542dd8ae30a7216dc14392f3212242ca075c0d901d62512177c57d0e2a1a1c71440eb82da03642ef85a1212e1c9433a868705de22d44c08bcf119a1da40758a1303d2483428940eba12e1c9434380d90b76226c15d853901d5260645a85b7212e1c9434385a10bbe2f3c3b4895913022ebc714829d0647138488b42ef82da0364191898d01b22f3c84b87250d0e19d42d085df0576264450982ef03d248343b485138a262daa177caed05de2c124c8c5bb01b214d45e790970e56184c3928687132228a4075c1b9063a051c1a581e91c520ae473780eb020605bc4348c6d215637ba4c8d0970e56184c58582d915d9263606c816d0646425c39286870cea16842ef8bcf0ed225644c081e9241a2644289d22f045e197a191d0970e56184c5568a8b05b3158c378416d931a03642cc8aa502da26b419185df212e1c9416c85df138e270478b89b882db03644c68aa502da294c6de8513166e1cac3098a728a2709ac8a58513148105b606c898d154a28ec70688c50b422a9484b87250d0e05b470685df239e232a51dc0d9131a2a9484b87250d0e05b42ef8a3b1d6e28d251dc0d9131a2a9484b87250d0e05b42d085df239e2bd422b8a3a954b2a945098322954b2d3c84b87250d0e2a945988a8a954b425c39286870b42177c5528559239e2bd45828d5d16952a96552849113bd29ce1438576931b263406c83230b760bc459d8a72931b263406c85bb16a636f417885391d992d4e4c680d9169f2c3c5a9926115612cde2df9393187526362dd8b4f166e03642dd898d03d60bc49b18ecc966f16ec59b8b4f85e22cee8d38f84966f425c392868701b222d40b68b2e94470a1c12949df979e47fa16cce0d05b2277a191c9cf145a4e4c4f1423384660c8a509ca2314262cd6248832295d747fc9c78aea96632bb470d8b3694e726b484b87250bbe29cc443852113b246744a64b2fa71e2ca68ff8b1d92ba125451a498d931a29cc2a683ca94e7358c8ff4a299c4628a20b6c55714e615548e08a3481b3472406c816d0b760bd42db84d9276e027454682a923492c5e947842d217d2c562b09060957b15445484a27a18a43242694a15854e2d6c18844a7894e0f661ec91e687c71bc41f189f98ac24c5a4fbc92d08be24624f9c5e1154527c66ca82e693cf3f0417049d382ca31d463449d1842a0b9a3bad0d108891bbe2c891af088914562c88cb4898b110417d8cf08037006c16f437583720c74893435785521bba16fc1b922623fba06cc3751d2202741cf93b702da0e9c84084db0ab613148e485b7222245cc01786ef042a08ec06c851506ae0dac16f40d9863a036228ad1c906ea05b404e84db073e4edc1d3908122221314377823b16d242fc21b821516be3aa48c089f8898b02741cf93b702da0e9c840842d1ede4722108c21100150dd604e86cd02da136c1d393b7073e156c2dd8375074e4edc1cf90810ab60f2c29b85b70a2a497a1bac53706aa42042db9111217e00bc10a84371bc61f1a16cd31d13b107060dc8603063a0dd20b6d26b02da02740e082d9072a166426289d10eea1c944e985e319a2040c4f389f11c421be24f8c5bb2289279e2d085e90aa22cd45948693093a2cc24f2c49124251dd658e8b150eea3ed24e9cb4f1f522cea4e8d0970b86235e5a78461165d131661d84c50b7d1dd658b8fa91639131655b8fa915790bbe24891fe85b302749db831b1aca274a0e0d26b0ab6066c7c6816d038232c446b82d90c2245620e0c16d24d6156c0cd8f8d0b764a244f689e513ce274426289b882db070404e83950ab605b494f926b0b76181495182ee838307042d3816d0b7e02741ca929f2302283c8ff877493a70e9c1cf9085006a10f40998f90838349ac0b6809d072a4a7c0e082ef8b4e16fc392869705de36343baca271f522852177c9f71f5227c20e0c31d013a4edc09b84331b8a0abc3ba812c82db49ac2ad819b13a605b494f8daf05de0a7c2d385bf0e461a3c7dc87250d2e1c9c2cc918124c647cc6c681c113e536be935855b03363e324e9d26b0ab6066c9db809d05a205b422c929f0b4e16fc39286871b5e0bbe2d385bf0e5e1ac44ea89b713a6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c9428986910ac20d0c46985211175048e1858321196202bc95b860b063a16ec1a4903902460cd408182070262235c39286870d2e0d543a18af30a4215ec81f8a5c86ab2da42b3837520a233142458b02866b05bc77992c726290c2e05792b70c160c742dd85b906aa157419a830b210605bc8ea813324410c2e08381092036486411d830b0cdf3ecc80e43558b7616e419080af0c160c7427583490246157415f8355227a235c789895712b24754806816f087246f433790fe92b315742a386910b2213a467f846b1a49255e39288cf0d2e1a1c290857b14c1235e84b85c30b7e169c46b49518182491411d80348d030ed4340470f87ae44ea347c5df207e135a340c55d248a150c11c909e8c470f5c16287950272411a308d25514c63dcc53041318aba0f5c1628131076a190a098c3d70262121a11bc55d180a45ec9168543046e10441da856e8c1713ac252457b8cfa1a049854375933a2c22197c32f177d006e1ba801b1f79159e4a88ac0894b07cc009416d87ae448208ac42d063215748fa933b1fa604ec7f280dd0229054668a850d1a7d02be057816d02a2159c9c988bb02da02bc0a885670bbe169c05785bf27261cbc3588cc5094a153c30581551d4222a2252d3930b4e16fc39786b10e461a3c7dc84a512c5159e2d385bf0e5e1ac42b3857b15b229042f2c5bf0e56184c7d8457b8b4e16fc39786b10e463ee42a791ff091e15ec427911d19ae125c14485611e2628e22bdcad307ae10b48f385ad092e138464c8ad68acf25dc4c2911d051225720a8c567272629442b393930af605b43b2848f1492188c1eb842d0906138424b81508af74e4c4af456782da166c61d8ac112e616fc2ef854f0e461c9c3068fb9091e1844270857a894b25c43cd877b0acd0cbe11d8df884b317942f49050815f129419780af27262aac4b8854f09260962197c4a5015e05b42cd8b09130a290459b855309261c949da832f0bc20e5458191612472482a252c95702da02bc2ae83cb02da30ec56585e30b7e41443928a770dfa10b41eb84a5277a0e5401792590e1d135e5538a4b152a135c54e4957815e25446c2915e92a34e4c52846518ac2000a31cd2fd13f23aea0e7c98b09261942057c0af212e1c9434381cf0c721d944bf91c1129b255c2498dd68fa31f44245848f12d51f4654e849312d118e60e780af0c71194624589888c731d948b18e0d12fd073e0b681cf09c20bf20e7c16d07ae157484b87231f721c9437e85a12396164426a84e709d247d424b901706421d942f484ed072a12947bb8445063201247944151a12e1c8c7dc857b2726326452740af8bbe425c392859b0a9e1be40b680af09c20c8c0e7848f0c46054431c9393114d18e617e8ac68c4705b4308939305fa2922308cabb05fb10b42d641cf82da073c0a882fc8b5b0b148fa856123890bf64b08e0d12e9054684b87250d2e1f441528561045e4912057c5df212e1c942cd854f0df205b434b8687064602bc24785ad05fa20149c981510e36229a17ed0970e46271c57f82fd159116b684b87231f7205b42bd9393149e1944521457b95762afc64c842d27650c8e2ae83ca815f073c2758323272602ba191c983188225d20e7c95f1c1a25ca057c95f12ba02bc8af416d89d605b402181e7275105b62a781cf156e169c02181e71f8e0e5402181e702da25ec6d58ffb2415073e02181e70aaa115c2aa804303ce05b424a89850086079c2aa90970e4a1bf427a839708ae25e2021c04301b20c8c4da832301b2010c00981cf16fa2bb44d090970e5e1ac439286751516286c4ac4323839e03640218bbb01b2277a0e7c1cf01b2010c1918495134e16942df872b0c263ec44b6432381b2010c2a88f7a84030ab431c41cf8026036402189970aa231145c34043808623149c988ac8087073c10082a70aaa15ec24a848d0b5a4e4c3088043054e25a44b785b7064518469c9839712c916b624a8555130a25ec84b87250dfa16b402184ed131a13542db91168b5b0e5c4bc457b8af6155412cc32f072a188c081920b272647fc4f98950840308043088555271e09642d689851b7a12540b646118c2215549c9894d0bc6254424a894a92a34e4c8ff90310ed125364b08c4514c51846100855504b2278c2d6c5550b4247fc1928611163909664ba8c451595080600982010aaa4e3c4bb8ac3092a178c3b485a515a1080600989ef0bc625442aa832f187a0e5422c89d50402188a0e7c5ad039e4eec4f6894d156e169c2df872f0d622bc41938f3b1469073e4a685ad04b2169c2df87250d0e470451a8981039d096612c8ab693db25342d680131642169c5679279238125364f684950aaa16b44a6938f12e6261484b83270e5e1ac479d895c93db15542d6816d23fe36f24a6c5ad002625349dd849512ed25362aa85ad271e16b42aa8013232205b22d6c5ad13b24e4c4e045ad8aaa03642d68457129a1254057494d8aaa47fc197839713da40d430545ad8af612544a6457b8aaa0cbc1cb91ff15cd159e8af829f22b616b488e8327109e40142b381891b624292197c599065e15ec2bc927e938f425c39586131c45135e26b8d3a935b0a9c88b499f8bbe18324ced3931555264626b8e16931b2bbc24a89829303155c2aa8a348c47188c2bc858117e124ee22082fb26ba10fa31cc4e90c711fd6216893a8e8b) (ReplayFast.packedGroup 6 0x25420c8cacf085a16341ba81bf079e43a42ff84690bb2111c3528fd71bfe0e8c65f81911f660bac2ca858d13a10dd61ba844708d2293a1bac2930a522b3c217837507520fac1fa8a4f036232f46ff43758a5210dc02983a3072a10b42ca84290346260c27683751582188a1bacbcf06ea1b06501828714dd0dd62cd837509ea1bfc360828719be2dfc4fd46c194ce394c535462398c23af41df8ec089db2f3c27687e106a20d4c9758623138627144e78321221627244e0849f2632166c2468f9889db2f3c35486fd0d82166c27684f50afe260437c848d13b225bc4e049d983de313c4ec46c193921b0448f4983979e40d44c18a7d16ee2e445d18ae10fc212342ce91189307166c4c184f50e0a1bfc3588ad116e22dfc5ba4ad1a5d6404c1a94529959e14bc294843717f114a62c685910a5e14a421885950baa111c2f6806321252b3e05d807f00fa16448bd86a495970bac2da82f49593227c446878311112b1e5258f4a858f09ec9bf851f0a360b1c2914ac380be01dc200907295830dd49e18ad503d229ba4dfc2070889260e4c189be957f33fc5964a85991e324c2378c4c8f2b2a145de8bcc83830f5c2ae84db074211f428381c10f2a2aaa3a1c74319312ade2ae91ca956b3bdc25a4aad85161aaa3cac31b0aba3f643ca4aaba2a209ac8004aa5a5b61c72108c603225d083e9368211041d070623e825903812a2e0f38a89a13a0362543c63d0d72114420393cb05792a165de8bdc94f7292c7a84a77850e0a2c4544a4b9cba38142248e0082cb292c0b28a77044231d42268c3494ef31a42268c3282cb059411382251bc1292e525844d1bca37c461b4a6999ba3852530d33f124929767d2923492c70a2c4b149fd94ba270c14489fc94bb0a2c5344a55850a3c92440c0c721c921ce440887294a70e441ee4a4fa5563272525cc751d79290e2da922a947734bc60883bd1a5928d66ce8c23077a366a321c1090c8528a6208856e80ab015473d4a1ba74622e241ec58d1079284e77e84071e0527e62d28d3893930a2c14489c893ef221c144888e8b5f2f8c5f58bed179648f42d749f3a4da480c187445d874a0272221c2350885109e22e842693db44fc2cb49e787ae3a724f1c5b51309277e2af84db2395275e2ad819a938f079c04e49bd89b6002a4dac42d1b56387a4d3d08109f5268626d82c4932f154c2b18996933b154c4cbd2731f3d263624e874d897a1d3464c47f5885a156c26d91170fea132484041fb854e07ec188498b89c21fe47c349858bfe352a4c1c1ed03d628ca4c0d11f1bb207ac51c4977a34640cc93382e1018604724bac9d7083925ce2da912905b925be0f68a348c17182c44381ed114525b699d91f5236606649e282e092cb0f5c8fa84870b1a16442ca88691c960b82104c2a7066608246ac495f846a369a4aec5ed0be20dea4acc33523cd255e083901c867304246e28444835f0c7419c81ae91af16d441ec5910b2a481240fd20b0212041c80d8d668fe3166c2a785ae8eeb44cc84283a30212111a3a5c83d19591d062ef92bc8e1f177c3a041c1a2c207043f8450f893a143a2d7c5af0ac61c3a3a2c3c91cbd1d0e83a91768e1f12745e44691a3ea0b14088933b0e0e06643c544d7971e135a347c5df17f62c4c0f78ab48c870e8c8b446398aba47d41eb83348c47177c4f9461190da123c44b460b83de40b22bec5df117e231c4388689119115ee1538333245e356409781331e4249b42db84e113cd078e0f781e28acf0f5c91644d78e8a15f45d641e38b36078a23cc5571c310f362b0905a86eb13ac4de4297852e3f849d0435583661d2a185c3330ebd00f6275803d079a117c4fb91591c1a231a01ec30b024602bc2dd84eb05e60d542dd81f305e60a4c25b81470a723b3479b8c95044e4f0c7458227007a0d3470790d91eb90d562dd84eb228d0afe21982be866f164480d813526750cd620b85428617048c2dd84eb0a7231ca12cc31b0e1e16443114237a30609d20f1c60d1bda32ba0e0c55d018e0f4c20881e2824702bc09181b90c160c7427590e706da16ec2358e91228d04c61fa819a824716ec0918603015e182c99782f10381048e057831d0c16069495b85bb024604c4197842f07363c520d2c109210504c665880af0c160c7427588d70e56184c0988175034a08dc3cc80030ac209642b84237826216ec87141a5815e0c74305813102de05d446b87250dfa15742dd84eb0b7206941ca879921e6338c32180c5258d0696057831d0c1604c40b781252106235c3918fb90e4a1b9434b855d103e1dd42228447241613a406180c5085211645b4800b0c8608bc1e481a5046e148426b83010c72296a11bcaf3194611e457f41a58d2e13ac469852106021842098c60b0aba02bc95b81070212406c098823708760c2c1eb81a519c50c2e18e91fa846f182c05792b70212041c80d830b1c5a0c7495b8236861716ec78a41318c160afc05792b70212041c01a901b0206048c65885bb09d604c4216843909560d5419b830b018603142b78334866f493c6688f08866b14c47c5430b8c1602bc18e8103020e042495b901b057e00d40988237a58e05c48078236826316ec2dc88d70e461c942ae8cb119c607841eb8eed06aa158462a8af30a421a3a091c0af256e182c190830b0246045419b84e10d02235c05a900f0eb2)) (q (ReplayFast.packedGroup 6 0x38c77883a900b2034430d8dfd182e31c2045c6190c4a185c1d48efb01c63bc412e8c7100b20374687803900e2038473880cb135a42f43648ef902f637cc07b808b07c23bfc23f9321028a051c3d589b1861a3bba045c08b011209040a3925d1ddd26b62048efc8753038c778825d18e2016406e8d0f007201c40708e7101963bf420483a91e020efc30486170d9225fe0bc817b1c9a21a46f943a99dfa10240718ef104ba31c402c80dd1a1e00e403880e11ce2032c4bf862f0c4a26b482a81f780a6475c28081f7075126b60388c7100723a6c82a497f81c239c40bf8f0309821c1a1d4c3a9087a0f7c3a98d8691cb2bec7b847698b36488a376c56118f51a0634086cc8d1f07a4959457b850a07a42f487250af61cba340c3d7155519b650391df006918e62e98f4a826b04d421a933a8bf706748cd42759aa211f426d811104760e9413a45f98512365a2d7c3c5215d167e0f482850bd21c5438e857b8cea1a1c35882531c520ae485782a3078914f62d985d48a770f4c20887fc8a63154c70d81e90d1619e451144718b3a18321c7c1e90cbd0db62ce927a86670fac2578015083a45049a3929b24350c2e069904c804f009c21042dd8a3609ec933416582ca3aa216aca691c2509ce24e8d1118f9088623f86ec843f00748c241bf80ea45aa09fc46d095503fe2df87270b321da43328abc811b0cd4241400f811a003c1048cc7245e08ec007808d09b6156c07f858d037d03fe18c82a713e60ccc2fc830a811b023418c800f0666082429881f30026157407f8ecd07961d3c2c6858b0b3e18e42df84ab0e4a3bac37e821f24a21e5207fc08d03e6004c2ae8209001e14c418c922f04760a9c4f9833301fe0b741b58eab0c16226a07fc8691ab1023618c922f04760a9c00789f30666082404685f90b1a162c07f85f307960dac1b6813f275612ac16a8221198e44e40f8425b88ba2702110c53103e638cc78d8eeb0442278209fc25b0a6207cc09f91cb09560b5450d8eea84b7331c0dfc4c903e104fe6d98a8f0a6207cc67085af0d1e183437f889f13a217ec58840ff801e0c64917823b054e27cc104855b0a7607cc2988272811b0ccc18c82a72211003e2db84e1001e06fc4d6922f04760a9c6b88d5906660c642cb80ff011a07cc009855d21ce0f2c0fd836d04b638b409f425b8aba3ecc841809108760ff2046c5b706660c643fe8e9d0a362852007c9ad037e13842db922f04760a9c6b88d59001e17b43018597011a096c12fc1091f65096e21d80ff027e40ec1fe841c811b356415385b7001e06fc2f691bf0c0608244d68be1245e08bc199808d193e26c4173851b1d3a338491e85eb0cf6227c4e8865f117102366ac82a709c216dc2cb81bf0bda46fc917823b1ae20c6409783b5036a05d40468fb2801f0c641998d5913b226b427085b7054e097c199922f0472003c8d08b1e801f0c641998d5913b206fc27082a71ae210740018681001e310a0dfd22f063214f42f9922f0a7e0f244d684e10b6e356409282a71ae20ccc10486030b2e10a407f857b193e04fc0ff80c503fa0e3c0df84710e4a1cac372866b04b611dc4728a030cda2a7212dc97f129a096c3e848e588ee280c4728c3f0aa622c2501caa31442096c5814471a12e43fc2e141bf85aa26c40df8b0715522f5c2ce85531f9906fe49a84751406040c0df845908e1280e3739011117223446be889e8af7356415384e10b6e165c07f922f047635c41c880350c0608242bd810906da3c7c02690e293a327445868ddb147d26b627085b7135927ee853894884e72d5c139889e93b3437c63749d194562c34557439d8b760e7406c49c9a72e4c7a4c1c599130506fe0df84408bb716cc2ed49c38aa63e7a4e0c55f2146436c5df499ba6864c7a4c1c5eb1b1e1da238cccd50cf91a0e14281e91b2d130e93b84c2847f08fc56e45f986321d3a276c287040a4e6470d423f847e2dcc38c8b9b0bf213b4300855b1f9d13b65d08b9f14f213b45ce90970e56184c2a98e228bf3266c2768b9d1742158c7bf87191736167481a8a0b14f21a0c0f4899d01d62e7c249848f17162e645cb83a10c6d08fe5d084ed173a158c2768b9d047e0c849688a0a847f17e480a8b2b047e2d64153859d206a29e41448553195a3f4448487150cea3e9c129822f02ae0c3c18d899a8e9f0a9c6ca8a148bf3452453c423f89da3dfc1508325130632842fc87470e9e1a5c35891b9215a08fc53c498389da158c5ce4719974213b45ce8a0b051e29e2360c1ed155913b65058a7915ba1b045cd855709da158429087151f3d1b06276856115ba1b042978a0b173e29e4177c5530d060bbc7cf46c194f22e8450586c10aa62b742ce85b709da158481a828703d24bcc5cf866116e61aac5ac82a7271a2e2c075899b06361c644b7cd6124623f0a38cc49120162e62360c4ed0ac22cac53c855314160a1c56e8e1b0e321a2a276c4ed173e2b7453c86c127262e6a360cadd14f24c7c11786c10b6e42a450581fd03d20a1c32f921f0cd219da360cadd14f22cac36087250d0e386c50546c189da2e7c6bc8b2a8cc72a3404e44ed94f2282c56e8c7b173614a411784ec8a5307b432f867720221bfc714858509a113b65058add18f62e6c2709035248a152c5c58cc1091a12445cb866317310dd64e486c0837f10c42c884470746) (ReplayFast.packedGroup 6 0x17431d805e80bb196402e40899e0201fc01c8d8718e2033477e83bf182e06ac726814f06b2022407a8efa83570f2417c8f0308fe3f5a0c2c0391b0e3c04067817f02a612e40d588110cb23bec838818485f331c406682719dfe31c402d80151e0200e46c3803b1df60f0403486170d7206166018efc830700e46c3803b081a3bfc77e83bf08924e9c034412b87d6021a044c0391b0e053c07486170c32192431280890255059e01c8d871c9a053c63880cd00b63bec1ac8f01081a0182044c0391b0e053c02d818503063c0c77c841320fe30540444105a7a60512043c40d0765017e01c8d87029203a4082808680bb016c834840d0072361c326912d00ba3bc435e826f05f101760bc805b20d2059c7838efd02f201cc02f840900b9059e138827d1de2034477c411f82f200e46c380e91be631c4069838d06b2193477d812b01eb11b425740d181ae4432043c8111df5011601c8d8701d2101c22484a308da12bc77d8c030d76041201cc0391df900fe01f86088073021c77d80451e0200e408f84b7077610fc07a80d11be611349ab86db0d7218f454393270f5a3c0c33f8efe81a3021c022843f01ea3bec1bf8f010776431473883b721923c0a043c0451e0200e477e8bef1a1e021c77f8c71075212c2043cefd008a3c0463883bf18e200e45f78d0f1dfa305c30e865b0dbe01147808039023e12dc9ab84631be6112407790c51e06181c72687b31ce10116043811f099a39c42608f0302fe31c40698a131dfa017c25b83bd007e01a430b861d0c362a1c32d8df3035a45343bb8ef920e60ca448c4039808a3bec01c8d0f02ce39c40b08e4d02f2047c0a384b718e200fc06981ab0cb2022e30d8dfd00d1011601c90891a1d00e601c8e4d011639c463880451df6047c068843d1e01034603d80cd028e12dc02d8efd077e305c30c861d0c4a196c0d5932302fa3c0c77c840f06c241ac044ceef0f563bc201cc08b1ce231c401c80cd008a3bec040811f028e12dc02d81250f6605c432b85ef0c4a02241ef843d23f2134a045c0451df6051c08f815d1c9a022c0c084c7099a3c0c7808e310c7e192c9b9846d08de12bc77f4045808a029e0668c70808b047c0228f01014e37cc1ca8147096e31c42668e71095a196430d8dfd182d029e0228f01023e051c25b80ef21923c0c63884cd1ce205fc0d586590c361b2460b4045814e37cc0228c711c9a047c25b83c1182e187432d87b3218a39c2022c0a71be603bc0a3805b032a05740b18e711dfa0eec02283e11dfe41a463883791e0611fc7de82391b82412a022c04508ce31c2053c0a7089a3bf2053c11f08b2082c0a380d10d7e029c77e43b380b61082068c147023e12dc7fa865b0f5a12b4726815d1ce1029e1bf83bb008a12dc60183b3264e3c0c05384091dfe131c7838e71185619040688ef088cf305c066917e8227095406440118d7218f41d9801102250ea6224844d1e0643346f9430589560ea20c9d3ad08cd047e20e8efd0aca3c0408f8efb243a0c1208fc11f1ce2159478083eb1dfe0e0c0c98c71077e0edc2fd8f0289630efc35b419387d63bfc08f8e710aca3c041ef8df303260efc6384193889a0e0c1db932719ce3c0c35f846d081e12c47fa81990f5a393208fc565023e18841fa81930be51d4e1df844d0d6f4e9c60b41939e02016c63883bf25aa06340c9891923c6410c78146219e023bec90e8fd705b643147818e4d1be6112c6bd8c028acb0f7c21e8c711df600fc2b28efd1bfa4b8435b8621182e416468745659df631c42b28e70860b3bf41dd823f089a11246f98f03033a3f5208fc3df060a39c43a98f01023e0fac6388eff1dfa016c1df8383076e3f94781411f887e03d441e811f1be63c0477e838712191d4e21e8c711df615966fe80d3007e01a430c86b525c23bf21d4d1b11e050c16182843d07d63c0477f8fe70876120c78182db1c9a11bc497890f08b6248a182c5ed193a10345ef8ff8837b38b40de4257821603d421f41f78aca3c1a076c4511df9032e2808532811743146f94087887a3bea02dc0cb01c603740708ef11a1e39c46388071007201640458f0700b603b40348cb91d460ea414091d724fa3bf46fe81f70a020c1431285391dde0ccc12b8eff080218ba02dc08b1e0e31c40708e7101ba343c0718ef10196021c1d482811e02016c6c386c9887a37f21d4c3a91e020a061df8efc810f0384738897f01c63bc406e8d0f18e2022c78380870502187432d80e11ce22ff45ff83df083a154425b8c1d02ae4a0233fc6071c990a0693a80d1848214fc77740879dfe3bf40438f010c2e1ae40458f0718e2016406e8d0f00e2038473880e31de210049939355217a11242858ef922aa3c0a043c0cb01c63bc406e8d0f01c239c4638808b1e0e11641d4805b01a2361a02dc61d0cb61864312861700b22ff45ff815318261d4c04381ab03521eac24882811dde14fc33f805b1dfd0ea60bf817d1e064f6477c40d19dfa187432d808b1e0e31c402c80e11ce2037468780e31de2032c05880d10802284c77f84c127b2043c77c8e4d069a4622068c61700e242f477c93d91e062a1c1728df2811731c406e8d0f0072032c1d48dfd00d23bf420480d11e06038c778825d18e2016406e8d0f00e2038473880cb0c2e022c36481791c9903460708e7102fe03746878c710816))) (q (q (ReplayFast.packedGroup 6 0x3c3c0bcc98d0bd2390a089c113111104ae09588c482e316cc297900b1c3a23144658f0f0922231c46981678dda09ca0afc5ff08d2057c46781618a5e14f20afc8c70b56057c966842d2386228c2a98e4282bf231c2d588c50aa2390c24b91c3094e1972033c8c102c2019c0af41618bbe234a0afc54f0b36484a0a4d161085a482c043933a828b058c99d412b918622244668041072e15547f882871145047e00781228227228c14385530c51043e2c68595086225da082c04f230d03ee94c850481db12542ac860c81ab24849a7888281a73cac64440d1a21e3662067cdbf145a2ac40f48b0e8083182c02040cda266444a05ec503074235b437740a7845e4c7a04fc1710662209a045c42d026a0bf467f901a810f012407881610215020624792a310e101a62ae83210102021c45e8327118201a418c85911fa60b144638cc91195021e46385ab010e2344216808a810f231c2d582a707ae15742da809f0b2213848fa933b092e21a4043409f8b560f5c2ae8111058a158463e85f71196125c66c8309090d020619088bf064a0cac46088bd013e234482e85b505d202044b28213086a432204fc8c70b560f5c2ae808b0b220444162856118fa315446584970336121c3fc91b303fd022e1eb855d23ea4cec2d6849710d2164c2c584e1010f17dc173856124da151a040d05d05d225b2034c55d001e356c468812318522332033c28b111101862d18d7f0a21017664b82251e71016e9808c96808f16740e4403f8aa616740f4899d03ba3f0a00fc29303e600e401f804700b64e4c00f8289050e275202dc039007e153c023805b03e60a4c17a8eb90516115c518405b88ae26da023c60b007d01164ed81eb146d010645a88cd03d2226a01fc37505260bd429c8f3680771c542bb4039852607cc4e68a1b003f0bd475c40178be217b47f4895c8023221c6b0888e800f001c7388011031e007c863804501f6133400b401f800e39c4008818f0072048441e8440802f2f4418240118072361c0088df301ce007c77f8efd0706100400b8f03057a308431f4017800e3f9c73840118072361c6f980e7003e3bfc77e8401000e39c402d83df00223bec6fe805d005a3c0a008cdf307be3bf400880171a1d00b626391f6802f31c400f8eff002e1d4c7804017800e465473840119be60f7c00f8eff1dfa10040038e710072361c5f7815f1c9a060400b8ef118e200ec06a8011232a3c02008c3bf089a01a40088616802f0134413918e800f018401680391b0e001c77d8047003e3bfc00b840302fe01dc6388059011641ca016cc71000e3bec00b8efd013e095400f8eff080646ec2858a2903ed001e00b817f0072361c01f80071be603b497690631fea196430e802d04aa027c0d4834b18e20104033402d802e001c6f980ed0072361c073801f1dfe100c0bf807700c218b2003c03f003e3bfc00b840302fe01dc638805901a600b4726807b032a3c140408f01000e3bf42368383193e0514043830b158612dc24c90710772142c29b85cd01134cbc20e408780f6016c12a80c908223c1c134826313623be2040c0d300b2007c77f8017080605fc03b805b0972060c089830a800f3bf40168e4d0346001c00f8eff18e2034c02c803f002e100c0bf8077061618bc25b86cb18620f7c20e400781ee065403d803900b6095406484111e0e097413482631de23be4777918b24ba0c740038174805b31c406980391b0e016401f801f1dfe005c201817f00ee11bc6e1802d0c9e1924055865504aa06a41a580418506462c778403f8072361c0a3815317de343a00bc01f1dfe005c2008efc802f005c78080a700823c1c01f8ef902fa005c7808f03003e3bfc03b80391b0e016c638803b01a61824044861d04c2196c3c580810332343c726814906b2021a040c17d0072361c0a980d103523bc41a58640808300fc77c817d003e3bfc03b80391b0e09a40408d0f0082033c05e8c710113016404440bd802e3c04053c28118e1022681e860881030204043d0891df5020600b803921dd00fe00b8f011e06007c77f80391b0e016c0cf840f20fa3bbc0408efb008e0e0463880590782034c01f86170c32186c35986b507320f8468780791fd63c1c0df8bf502f205ec2368e4d1be6051407b910f22f9020663880171e020a0401c8d8700763c0c0cf805b081e41f477786090c3218948448d0f02a61eac778826f2341005e00b8f0280c3034c638401780b6005a02fd1070955007e02f8d0f003e39c401c8d8702a604ac77d8047010e0f7c6388dfd08cd017e1f78086803f007c02d805f1a1e10341f7806080bf04ac6fe80390256361c02f8e4d029e31c477d804708ce0f7c0b3405f80e2007c01c8d87008a37cc07380bd1e06062483382551dfa284c22880a70c59017615e84510c8e1b0c8ae404581ee431a00fc05f1e06007c726805d1a1e3c041e4805b18e209c406a8ef1081a0fbc14d8efd077e02040a38423008902062248bef00863bec0c98c0280bf00e402e8d0f1bbe0a4401c8440803f007c01c9020803f016c02e8d0f003e3c0c1f7840d1e02025495383dd02be3bec77e837d1ce20eec1db401f87de088400f809680bb00e46c380810082022473880cf02a60614781805d1c9a017c6f98f55096e043a02fc47f020a4c8202ec0891ce2061478180391b0e054c780811f033a) (ReplayFast.packedGroup 6 0x1ff41e48dfb091e21d40cd81e1114e239c2bd8066840723dc476845f071a1cb437b88f9093a080c746856111d643744d088ee871b23e484b88f687030e0403343838b4e47f212bc257088d0de62a783971fe10ade1bc88b70b660784305830709d634dc2ff838d09a213d42bf8585072a0e5c4568469088e040c15b852b20221c542ae85710ac20e0c830438d86f222dc0f0860b060e13ac69b85ff0e0a1bf437f868d0e2a423445388bb0bbe15c42b08383115a15dc0ce8209030222921c1c59d199a4cbc929860c86f3182c18384eb1a6e48a437d86e1115e264445d430780ce0de40758917060e244c1c0d38f03c10dfe26d8a88860f136c0758917151603ac48b915f11b224642d0919711d2003c47d8213115509a6808872725060aca075d03501d6019c2ce830711b2082447482a106f222ac13484db0ab6078491381e91c520a1c18e87930d1621e433c8085091e197c48590f9121d09a645580671226148438a826903c10de62a988aa860f019c0f088ab1c361a2c3098269850e154c2bb40eb91f6019c075829f12320c9c0f091b5115503ae1bc85ef11f622ac14488d90b6a019c2ce903504d223a418d81e110f207a41be80eb1226242c183890f091e00fa1bcc8fb11560a242a988d90b6a019c81a891904d223a415381e106fa244c2ad8379122a158c01f89c30b3e3364248891086f3156c26d80670b3a1de481a852f21261ef407d8e9d2056473403190c10902149c6fc890f0ac23364190837912210df614485530a4200ea134c26912310de6245849b0bf90dd666580d886c33a6c0f042bf999614ca138c051046a042c6e384f701e50786450818583a200443ae81850bda17fc44c84930922122c4368893112e10b40a4813507ae33fc1cd921712b245ec33685b303c106160e88011029a09c44498491091a226444b921b0082040c0c2427186ea0d840e880110aba0afc44c837904e218421bcc067029a066c9978041111e0674355888c857f0744008875d0926122c436889720ba0afc2168abf05d50dd644e837911320dd444a437983a2053444d889d08d222442998363072a01aa1b0c1d1029a22541b0889d06ea2264299860e86eb053444d850f076222421b0c1d1002216cc27085d908d22264248848b1126225c141c42d0d21074644f80110bd2019c0a6889b0082115a0c2c0670572202c0a6889b0aaa13d41cb8890802306144478067029a226c45085df002221b40ab88868023053444d854f1142177c0c2814d1136166c306871f202219e40e8888d0636223c033814d1136166c443804100223e9c6c982b283a3019c0208792830b22842ef81d1113e019c0a6889b0b36221c02085570bd61a340c28d5f111506160338209030907460a6889b0eca22820c2c793111905360a681130c06061444f88911e1a22542d2855b23ba07420a6c8a1030a224444a82f5029a227429b8d26829b22540c2889f112227e439786b10506222c2db814c8507223c0ce911c829b061417a888f0bbe227c4488f0d05060534190819d0c4d0a0e0c2889f11223c3444a85a503a10536447889513f21cbc35881fb054e0c6c1708887033a0a4c43688690fc20a0c0a68e58830b228408988950b560614449855f08d20e8490e87bd112e22741b0849f1c85061644a81130aa20f7c2d585ff08d20614721889d0b6614bc80541858226125c24f865d07b2225a089c8951132228424e85df030a044c033859d02f2227426c852f0a060dd20bcc5ab093a05e21bac3e511250d862a98886830b224444c845b1129044e8b3889f00ce22640c281e706c2044c4494361913e019c2e187250d0e0d820e8c067113e223456481d103ce040c0e580d886c31dc41d090e286b3136c28143378dea4232185c3ff11c90c162c5851485fb15641f3402d81c200b217cc4e516a900162b5800482030abc08040ef81de289a162c5e10d110af62a88a728537154c8f042978b6e07ea141c55318790a062ad92a284e310b40be933a84df4c7c1178fa684d322ac47d868f1121098e0d384c284c30c749134255834a0cba129c3370d2108b62348c2503720c741e5809f026e04bc87842218b62158c11042258ab61cfa110c3270e95084e2df87250e5619d430981f79f4e077465641c98bde0a5a0acc59d0aa61cea0abc1c90aae07bc14482530b3a055c15c815302b241920abc68d0d0e17ac35481570fc107260f785570b3a19dc33d867920221ab415c82b30fc216040aa85ea837f487463c920a83570a1c1448a0883531334527419d94ee27da0cac88122dd064e14381e9045a38a20c4c54f03da4df20c2c0d908d6332a0c1cc7f0ba6321a0c0c3970aaa07b43e591c0804f10b421f86031f9e06e418e8e0707ea4d64013417da43611a43d8415182a235220bdce971d260ef462e41718b3a019a0afcc2d11e504ae8af88da822715448014081a11a019a034c447252e095a033c00311a2471c089400391a6231c2d58003119a057c0b888cb268a05ec46740039112234c00188cf0d9e01ac8e19345072a18da001c12b0a9e234c46385ab00ce232c9a28f0f2012158466680030e8a2322033c12b02fa22242a788d30bfe06044608067051615dc389871d1f721ac4856908f117e01a404088c8830311a42a7859b11a641741e5816d0af904ae275812a82fb13ac2ae812a82f7)) (q (ReplayFast.packedGroup 6 0xd9c105849f0c02177477a853300d60d9c0c282c1100a1a2c34286131f7231448ed83210ac615c42ba85530aa209fc1b983191ffe277c52d420b8c0201ac0c283670ac6082c34586850c263ee42b8857518a2476c2a9827f06420dcc18c8a58857f06141b38c990e8e1a1c105c06b05822012035c367057e0e540c2806b203e238480f86010bb20afc77a83b904160d9c2ef83950b3a17742c684fd0a020e9c35192cd021600bc10d83b306de3a6c4a789e9185e26e21dcc367030a407c1dc88d902f2237a1dcd01f11b50d9e1b3893f060e061449683b108b63da21dbc3f508390d9e15f86010bb2162c2c7858d0bba0d9c2808fe286cf0afc30085d90b16163c2c685dd1fc6082c30085d90b1a3bd42ee901f09fa0e9c96686a3244e042c017821b07660d9c1b043b3a6b20d821d4d17113850afe300875484ef31dc13b83c1077e3c2a0c2c6010bb216340c2843e8327154c0234185830a019c30085dd1dea407c2998501057e2d345128ba703262a9a1c6c3bf1d8d0afe30085dd1dea14cc30f86011dea019c2ce82c10bb2163480f838d206a29fc46c88910aa60a7c1438e7f13ca0afa1c6c6010bba1404033859d0bb2163477a901f0752116c1c68a2f156607a476443a9967e286454c8193853e07a40c98ec7077e3b221c6c5df08b612741f282bf0e824b3431842bf89263f3c96689a2830b18042ec858d087e1774351820b00a2042c017923f1dea407c10d81851d360afc8d34185830a28ba160c6010bb2040c16043819596402a180c1e9152d0bde33e88f0858b132c8734283844e3b1a119c891050e3eaa112c86f1152069c45940eba11a23c204ac09507be12dc20e4095846603ac2ae849305ee12742d58283044a13842d980950b36153c1628bc8812b08cc14182250b6603ac270855d012a124c17b891308b609cc162c561248a150c69a898b2569089611280951282166c2a782c512650a0e07584b704c62adc2c8870d23e9098e2708282846703ac1128095024e12dc4a384e10506049c249849d04661bcc4a1859b0a9e0b141c68ba48467049c24985df0dca05b49898bda844b025424987f102f2244a04ac0eb044a0c94195855f024e124c0a3849d096e0c1c0bc845b04e612f42b086f30d0e1a5c37293130466098c26d89a10a8a1ff463d84ab045e2d1c57f830105d219f40a780951a61098e4a3855f05ee26845a485b720c108ce2b0823313422e12119c561134231ec5c142258926078c11940eb844a098c07542258926177c1128adb112233044894225892612742ef845b097a1bcc0b68aed179e0db20b3c45b0e8103ae1c08493028e03ac1128b7108b6059a112c0eb0cc208921c0c921024f124c24e842681d712740938b93194603ac5ca41278752124c09382f7093a16ac2ef869302f2116c1198841128e12f419586f3167205b42da87f51771049e1d484b709ae049c1c043a9934605e44cc4127893a049c98991050dca158c379838d17250e662d989c8871b116c25e438197622e340bcc45b02f10ade67a844084a70a7c82f8804828b019c0f082a311e623e42ef8cc1028a23c43b7848b0922124c47788eb10ea10b467f82528547051447882b711d612442a880670b3a0a8c22c88f90e8223b215bc2b71c3a080a15bc8f5028a23c447c838d11f20a8c22c814511e216a472185e90e990a8e10180670546239c300901f11aa0e0447982b70baa078429788f509da229a15bc14511e2080c1838399056e23e42d988f511da116c3a64399828a23c447c838d893a23b21c0c2b700ce23e42ef8cc103c10ade10182a311ce05144788491092623ac82e8874854723b41a5814511e223e424e81e105160c1c22d82930e1a3d420f1c45b060d05b62cd90ea828b0e0410188f90aba0514479816d0bd223b42d588a702e2078c4778395093e1ef472188f483c723b4101830702e223bc247887513ae02f41d088e70a5e0a2447a829307623d120b8c4db0d0214bc55b416d828a23cc1c083a1028a23cc1c082030aba05c447c85df0f7a23d42b181e1133a229a0a2c06711f2177c10182a303de05142ab81e31fe6040c1ca8469088d05160338381054607bc2ae820311f205b41ca8469028a111c47788ed0206123c2d5849f0ad221d43a3905d057217dc47383cd0d150a8e15b820282db019c97787050d1a19ec35881ef07020f7c101814511de123c43a905d11ce1f5c15981e1054616bc752414588d217fc873921b085a05140b6438180ce0c1c10188eb070223cc1cb838d091a23bc90d88a702061f5a1c6c8eb060e0e04479839700ce23e42ef8479114d0e06475817111f2177c10184db0ab615441c0871f0e1e1b4c30988f507c60e543de438191d6154410185ff11f212344778469094e197447684970b564024721856118f623d2101c8f7040623cc11bc54f0701080e1c6872b0c261c9437288ed11f2080c47586f10ac21ff41e4823711de127c2468dfa846f23dc06c838d0e56184c47586f10ac24c7c0ea822f0ffa1c9447c82d911ea079c2ad84db0da2177c2cc876f24ca36ac888870b18ae4e5c11b847f22ca041c43a81f5114d08de47586f10ac21c2c2a882371c6e21d49058495072a0f8a101c30711ee0e343918fb911f2080c477842d1851080e1ef855b040623c447b88ed071a1c8c7dc87250dca23e424f8e270ac2) (ReplayFast.packedGroup 6 0x1a7408186e924361f9460687ec833301cc03880750f1e316434d81e90cf20a6c3da417d80e201d43b987610eda1e3c34d815b8cf20a6a0a7c14f02b605e6234802682b7201c0ad87a30fd601c403a819902f20c64411878f0d3619e4369877f10ce05f404e85531cf1066636b855d092a210a0bccfd3029d056e3e487eb029e275c43380750a52201a0a7c14f02b605e4435814f02b605e4403885b00e601dc60486e70dd6404434f878f1046003c40c87eb0303386c3e4417980e61e1c24586d702f21e0485c86eb0d3e1e3c6ad876c82f3009c22c80771cbe1ffa0b8d2010f1d056e0a7886310a6211c039807700ce056c10488f10f1e1a743748c0d10c9056e40987c300ce01c429887e6829f056c3c6814f063218042f986d7092215743be414f8eda01cc03a817100ce31640a787e682e318040b888090ea21ffc7e780950f3905c603980750f1e0a8462c86990d36404437f86d30cfa301c081920b072a06043d388910f761efc977905d02e2098c3e68179012a26ca0c0ce2903da1f7c0b887e882a31e440c0807100ea348429f8150830301dc0388d4082b7056c3d188070fd61f24039807100ea07a4298881927563164411415b900e218c249886b0bbe01cc038859d0fd606042f5873b0ca619ec36a815b02fa4b3a0c0c5530fd505f61ca807700e201d43bf886705fa0e8442141538a3647ba0a7c1e90f85052e2dd801e825b0c6c2168433026e04b419c82ae826313ac00f410ba726019a014c0190051032e17b8066817301f403f80b901761e2201bc54519861522013c027006e1072052c3c1060d027e1ca84a880d71fec2624027804e032c0be806b013e1fec196844080d7009c03580cb02fa00dc0f080a50c02407c67e84d30f8e0da40d9810b04c9032e013806b014a407c01b81e10c02032c8f18cfd09a61f1c1ad836906ca042c49d858d0b2a10bc2ea8311075614cc21084111f75042e71781610842031c10e8130819701ac0658365244e156c085413182ca473486981771e99042e80f803700d6032c1b4809f004e029471781e112761644216829103e643b40b293430a95032e30091e9006e108405980a5203e38bc013935903c2042c0b0821d02ca47348698f4d0196111a085c60123d200dc2108027127610b4319409f806e4d42013c0370c0206e48f48027209e4db2013cc250332407c116802721e100de03380370832054c01b814b203e180403580a50302078404f84d30f8e0da41fa816503fa111c081804105721a2c335822b060e46dc085409f806e027c0a5901f0c0202940c081e102624874223821f096a030c86f814e8263029480f860100d600dc0c0809f029607841fa83eb1ab60dac8908165268612d40618788813f180401b81b9184a0c7409891e9013e066a0c0d1232696134a0a9c0371996052e0f991cd0abe066c03590d3203e35dc280855f1ab618040b0871103c208443e38365269a11cc183815304ed042e6358edb07ea0ef476a4037a0ba042c10f80370e6e013c6654037a0ba042c39c8041203e426410f8181029600da0c0c1e1014a01ac80f83691802053e10b8164829710b40de403780d60c1c10f80a5203e42640f0834b029e1c8487d81bd086210ec7d98377030200dc90481650c4646dc9a192431cda391c6858eb51b72052a0dec06b014a407c84c81e1087e0fd41b581650313085c0c2c0b32195053e3008ff68217111c08583b71ab5042e22383a1072a0294810905d028a0104846868b0d0a1c04371810b10fe24e49898930821734dc27a4069a59a0e842af859100d102960f0901f00ce029408581ed11b60a7c2a782b30d161c0487784f48217053c30085b30baa14bc49340a5829e06140528051021616cc5d44185814a053c30085b30baa14bc39c810300ce08fc80f81850302236c493829f03120ef41e08eda830b053c30085b30baa019c2978184830331ac63383bb18d105de27f853282a70c1c4398ceb23e20d7a0a7d01f00d6236c49485b100ce08140a7825302ee08fc0a9827682ef0c8446d8fad0e5224b470882be82a7019c052901f11b6053c402868b0e0224a42d8820504a60e545f28927246601ac80f88db047e054c0bb8c1f077e36220bbc321046a0144085892d01e20cac424814482a7362c78c85c9074209c20a7c929203e236c10280a510f6040c0bb844717de06046898153029e39dc727818d056d06067d687110e6634a4457417780d6029411f887b02064084494901f11b608142dd818102ee09841ad91231fae39941608df72522191c3538465096e06f2160c06b203e087460084471e9a187c3e342bf86560512130c23f10f6040c0bb826117de111a0bbc23f0206407c2dd9237056e030c0628177043a37dc94886470d4e46342324261820632a46054181a04202cc058821d04ee2fbc0708cf71f6e1102052c0a50c0206042ea85b31251060682e8180808b06140228af6830b07b4180409f813e06646d14181847e029480f89290a5e019c46d891b0302249a052c0a5203e0612105c5df132d061646d84ed115d02960528af90c0217542c7901f1572081428585631f060c841958ac51c224c6498d8fad025e3c748768c2515e63c6a052c06b203e2ae4102850b030a3eb4394827915f2384483680a4830b407c55c82050a1614cc11f826109fa09da035c067057e)))) (q (q (q (ReplayFast.packedGroup 6 0xf43bf87e500621e6a01ec07300ee215c3d08031891e11da000c001085e0f54273839b072500060378687009a053c33a86fd00e201d402b8585007a08ec03081cb1cf60e540188001056213c4051403180de00f411d8e7b1f6601cc03b803107e635ac1588e4480c301bc0a7803d047600d408380fd00de08ec01a80f1009a0d2c00485bb00e601c423d8ce90a7e15041798cf3222203cc3c882cf02f900f614f8585001201bc07b815b01262fdc078901b006a2a24030803c82b701bc039807700ea395c8bd80f12035024e03783d307e6027401e8061006a041c078809320760c5c0598216807b00f400440f7853e1614004806f039603dc0ad83f31cf6018401ec03d102d056e03b80751d660ac46c840f780e201d468182b100010186004806f005e0804274835712a207f43c8856100c1015e02680090d0e0d2c2dd82b50206072c00f403180de08ec01a83f3006208e42ae8309061a04cc07b805702b62cb40b8858b13e105c605a856f0a8500c6026807300ee398c94e830d02662fcc018415b809a0d2c00485bb05e5053e2ca829d056a040c6d3826d055d051e0398077107e026c42b41398bd211da096c07104c6013206fc675009a01c403a80a385361fa2050c07100ea4f0204dc48d08ed0136004804d012316fc00485a10b4a2142036c07700e201d46a0853f1a410136036804d0012048c04887e90fa6136c54487250d0e079c6ae87ce812302442a9800902461c9434b867500e201d43c7824f04a20a1c0f3809b0142028c2ae83d70f8a1ebc8e4831921c204e400283cb096609d2051c6750aa601d4038825103ce1a5c3c7800902461b44343804301b20c7440b8821107e201409b8c07020605bc0dc8860814300241bf88568137002439287270b3217845bf86f90916026c06c883e8137028426d809a81432084191886081372a2400440918012048c39288030f52136c2a9867500122a2c048404d80da1c9433a807100ea026c3d4804d0f9d026e392800f0d2e1e3c33a87af0faa154c0f4809180e201d4126406d8fee1f642a9807100ea01b4392867504a60942036c0090b7e16944144009829e00243b9404d8aa60a1c12740098ec200243ad806d009a019a036c1e900cd01362ce828900e201d414d86790d5a0d4c33b901103be0ae42c0815500d90026004814f0f3e1e6c0388075053619ec38e8fb08013002403b8073013619cc371804d0122216a026c09b0cf21ab43398695029e002441787eb009a01cc03a886b05fe208c1448d550625026e00487eb029e06f44174091909a3034435404d80121fac00488070012218c026885b091617840a7882f0b3a01b6038807501350136004807300ea201c026882318b207a43e4404d8012201c2ce814f105e013440c886304b2113c421886b0642156424885df1b4a1f22026c009100e00243f58009029e20bc03880750302056c3454009829e05c40048199009a21943f3881300ce0c9c14f91b50f8501360cc812d001201343b1806c809b1f944078801009a0a7c8da87c080db01c403a848b012201b43f688090b3a026e2a987668123122c039807710361f4c13087ee80db0c9c03980771812425496f404d901e0c9c42f40319eb23a141a68f30801308fc004823b054e16d4037804d213600c4337404d80da00242da823f063601340b9809b061a36840fd84e10e9d013611f806d00120a9c2da812d03320c6c03a8091009a012c223809d1cfa21a418682e10ba217cc36b85e7141e1e943f3885315ea20ec1458fc4813708fc03680090b6a0c6c0ba817303220c340fd808f8b6a1d3a036c23f001208ec15385b500de097c0848956801308fc15385b5025a0c6c0a3809b001201c403a83151a860c3c11582c90596023c03682db1a36334c67c8be91a3e309c68e85d10ba64cbc52992a902a1023e11f831b054e0c3c0968dc100de01c403a80a1205607cc2ad84db263e454401b8415265e443c0e4808f045a345a050c23f06360a9c187812d04560b2418a81330b6a01bc050901b03c9028611f831b054e0c3c096822b0596350c2da82bb0012028c038807504ca334c681827701be345c0508c0e84ef346c8418a53082a4c7c020426581221072115c2a70b6a01dc03880751e4e34641c8822b01220eaa115c07500ee3c9c038822b1a3104b611f806f0259066611f87d9105a099441590e1104a156424887f70b3a20c40cc8c0684cb20b43ec87f7091617840398077106209860ac86e9181108fe130807300ea051411f82ff064a1a5c354834f0eb60a143b0423f80e601d411f87ec84c31f6440e807300ea0982131c0750cea0a6a130c7f718b2094e0f487b4847f202486b87cc845b1d84144877284570fbc907421780de032415d807300ea2fdc72a907701b60b2c164873083331b4c3c24171829e05c20becce50a1a33b20b8c07300e201d40b887f70ea21f3c66c831b0fe60a6c339869505fe20220b8c46902fa336436b817119b217fc0cc855b042e08ac1ef848d1b9a215a115c5ff21ce20fa10bc5ff00e601dc038807509d61dfc99786731b9a1b8c10b8835106e3034422421780e201d43bf86770dfe123441991010f8106662ad932f0fbe373424687e482e305f40b88cd90a9a066440e81bd0cf61c747d741bd80e201d414d417d863605f20b8c07300ee1f8c3ea878f02e2) (ReplayFast.packedGroup 6 0x47340319036813b027404dcae51502154c2db800f11220a4c11981e91d72026c2978b790142158405381e90aa63e9c52a8677064219a43af81fd243d02861248f3906420b743af409d801e0a9c05089131ede02745738a330146154c4bc91ff092a123c56d904915bd02760508913001e224404d8233013a2a0c5bd81e904d21c5c7d8409d801e425c392872b0e5e19d433586b1013a0c84847834314ca1584039c073263d027626c82a70b6e1d7c4f681fd0a3608a490f81e70fba036404e83a512a1028e18d8e3915ce2b3451990970b420a242a9872f1c4a1ac42b08353069e4c7c10981a3064208ec0f38fbf04b60362050c5bb001e04c204fd31f0a71026e14982331e6d02661d18fb2812f02fc10c4015a7c628a420880151b590186248855312121c7c03085610cf2079c1374093a73a251a048c59d010b0a1c9c2407791fe069c49740758c723d3a039c22f071d01c666f8f9314d501be0c18c8480db0c6c66c405781b211745e38a88809b154c0d38056808f09041238eb0807f31941e882431d7100e62079268802301b40f38067007e05141508d75008e250c2ad8011124201342a88067007e05142f18470802300440238943074211f449a80390d1a0044441803f028a123c03385e30b3a071c45c403980da079c033803f007101b60088883008e250c26d806f092a01b2037c06f008e250c04e83950022019c01f81450bc616741d0892101aa4282037c553117101b684e89208023019c01f81450bc6004449088b9129201bc2a9815906da1ba43a3806c8023004448380471286275c49e8067007e051415085e30ab616742a8804d0c1a40446a980618aa202741ca8eaf02524a0201fc949008e250c2ad803f124201342a880670022241c00788e30b3a267c80881d11c3622e201fc011120e0c640238943042200fc037924a807f0044483800f11c625242ef88b90aa600fc03340479292177c2a780670b3a01cc940804700e2220c03089210a9e00444838067091e492c49a86031fee052404f814480e701c44418061124215742a784eb00ce16742b08b57199a46fc49a83c9091e267c37f8a1b110624d4247854f00ce167427785831a563f32038c0611242177c2a7806f02da1da43a386e300db01bc2ae8011120e019c2ce819b127a01b449a89fb1932251c03884291f9a24ac1e4865118f901c600889070aba066c49e879700da27ec64c894709c224d40378cff00e215840608543157e0f24471847519664b7c092820306422122038cc7d125501b62ae806c80df15740088907033624f4245893500db0f5c09a842d01f2485c348406189d622e450d81d1050e0de448b404d8022241c24a84911106066c49e40479bb6019a01cd08d0289004601c801100ce167489289350bc224842a886f90e2a07441458576807f011c44f40118022051402689488023004418d8039126a1784033859d0f2e00fc4a184db213a22e40f3855305120184117823b1f861dd424582c51279018614485530636144c98f85611fa209240d1832104a900fe008855d25460d2c30288b909d6286c008831b0aba019c3cb89490bf2238c01f823b10961dd201fc01106361e5c6a18dc11bfd004601c89351106123c2f08067069601844a188b90022273401f4061807224d4441848f0bc2019c660889e80732524030834b007101860268203069601840368605050101b67448061009a080c03387970ab601b447182d1138e365a036c061009a080c49585ab086604dc6c084db06361e5c2278321067638ac0db8b5706622c5a030c8830bbe019c2ce88b905120704490808503d2227a02bd3b52089013644f832500ce01344908aad25a21b040f389470ce2250a026c551064a0a2c84792110d5900f60f58557050a1ac433d8ead069e092c9188144801311a421c83a122ea013c29b902b230e013c6b6810721821edc28c931e800300240008725012100060008091001100060008675009a01c403a829b0f9d000634b8675009a01c403a878f00020a6c3ea40018dca1a1c33a807300ee01c403a8001007a015c0f382b90566040c2c3920b00c202841288139106d018603980770fbe026c3f24057807a000400487270dca1a1c33a859900e201d406c804319b6015c0a3877f0fbe3e243f24057863601bc90581370866042408382af1bea00d201ec001009a0024393867506961664037807100ea0e5401e80d900860c6c06f877f0fbe15546a68e530f221f942708137086647946e282af162e3bdc7c0403d872a0024343867500de079c0b5805305720acc6ae8103053a4ec401e855b073e015c09687db0fc6117c030809701320c6c3228f91065e1d6401b40618a0201c40368d451a66114c0a882cf09f5015e40680a10fa500f63f480a1107d0006000803d074207ca01ec687009a00040f382b902060acc2c3867500e201d4905803d00ae1f9491287c080af1b9433a807300ee01c403a84770bd2123c128879a807b11142188591088e369c2ae804d069601bc18d92a3009639ec4a8832f007a2f12025c04b034a03844258974807b00c418d804d069600242dd806f065e443c20d8604806315741e984110a85000634380010746027466d803d07ae190c372867500e601dc0388075006100f634383a319b61574372867500e601dc038807501f23ddc024920b0063)) (q (ReplayFast.packedGroup 6 0x1a657e8a1d006224dc54f81e9232d018612282a480632a840348b4900622c040308bdb1766357c3458701060e0e5c977406980d2003c030801e80d32d9c5808031176601845ed8555060e0e5c65d8a1e80c32a8401d806913ae2e14144893700c22d9c5528fb080d324dc550803105ae2ecc5db87b90f0a184c15e8a1e80c324dc01d831b154200c416b8bb310b2156c18387b9160201844a385630b520b64721870f03861c5438b818b176e0c8433a870903362e146f3822106520a9c1878bc1045e12841068fa7071e0a6c1d680830141018655087b90062156c5f0803b063601841908a1f010a2edc0cd82f5052e379a030caa10ab61ee40188be10076287c8128085170a066c5db403180d22f6c26d803b1542157c49b885d00ee141c01881e701222d9c0308093170a181420d80af169217e458040af86360a9c887830f263208e409780c8812702445b38aa10aa6003c5a48b01143e0a1c2fa8e1a812301a45ed80770abe136c28381e715422c042a98a1f050e17d4846407780d20e845ed406980d21c542a789370122157403b4091954208bc5808529143d01de2b885610ac6024a034cb01036e287a030d32f007722c403480610076004403b893100ce16742ff855308d20584499870f126d01a603b893100760184008887d092a11a4034891c80ef02bc47f89370bbe13ac43e806703c206940ab925280c32f0c05788ff0bca22c2026d0c9197d00ee0c089370bbe01344d4896912aa25f42ce80af132607a401d89ab00c201c6048859f1f61013605780ed009a29ac076804d153a03b40268937034e124c03883530d5e1bdc81f84be80e302bc038404d926e019c2a985df015e16740268077132a2e3c26b849302ae2f4c2af83a10f7a2f540be859f129901de2ef8076809b2e140268bd680ef154c2ce86f90d5202bc03b87e111fd03b602987270e4a02bc2cc89370bbe03b409381b5026a26543e88157135d04d60b68665153d049e4be89ab272625a2076c93701da2a744b48127152503b649b80530e56184c05780ed1f62264a076c0ed0bbe014c39285990aa64ed2076c4eb00a61cac3098b810aa605f40de40af80ce064c0c189370bbe02bc02987270f7204d402181e7232e003c5ae898f01da296a0d0d39b14b504d60c98183015e068426d81350a050686057800f00ce02bc0c9818300a61c9434381a1153e44ac5b241a180ce064c0c189812751050e00785b70aba3944923914f0ac215b462a8343092e0c8420d83b5052a06cc1aa93490342050c16341bd97aa018c5e941b783da3d220daca3902162bf20d5c063198d0696660893083333d9464983bd1ed5064e0578179041224dc49781451246025443e4183926e2a845808183134a287c0f48193128e14dc147856317b60ea4081828c8327060c4d28aa1143e0a1c2a98b01015e16dc0078b67241a1a2c2ae8613162a15ca0c1ca1f1542154c3dc899f20222c04057920d001e2d9a057c183002202bc49b8193060e16842ef806701b2073c5a18a4908c2373a0c9c0af060e064c4be80d91311064e057893703061ee40cc8abb1492064c2af83cb167a2c6c150902313d5064e2a985df0086261c0c98b32833302bc06c80668327079c0fa81dd250102be05789308307009c2348181926e019c49785df10fa237424981e1032622c20bfd343273900ee2a7828b1e9200ea050d041014105f62b18a6c82e7270c0ee865e80e707a4039409b8ab6136c2dd91c90a6e026a0b8c07d00fe45ea0b5c2ad1be9056e2e09293164500fe632803f19de348a0accfa11f4611bc73441518bc24cca0a7c97b0b82261a0a4c2352571051e18e81b520ae403a075caf501d504e620886a4826b018c29b41318aa202aa096c5bb141904a69db89a681d703ac033410d8702183a06bc1cd08a9000666b884f08160c9c14f86b10d1a18541a783511aba401406b817f0001036614f85a722be079c06c8f9b039503f639a84d91336149207bc2231ad230641af83bf1121026e07d90c080c7026c2db80f7001e136454485bb054e165c21791170ab600dc860806301f5026e07b84d90a06003c2dd806385ea16ec031809a81f3212c1c340f780ce014c392868709b22a240f3908d0b6e156c58c90610a7e0ae408192b9136a00dc1d08503088e03dc4c5845901f2296c03989f481f3014c392868703ce423402580530e4629640868a6281ef165414e8dbb088903ce2a98abc817f127c4fe4053a12e16fc2d28af91536425c2df85a50b8611649c98bcd06ea012e0f382690cee1c5c0fb81e704d21c5c2a980f30aa6079c039804b0ab602ac2dd90c12186013c02980bf037e136c2ad80fb276e254c264844707fa14dc2c6853f109641842968303061208e403182cd248102fe0cd80bf063617cc0ba84cf088d012e2ad81e7015603dc860804f00a636ac223894d141e012c18e831b017d03de0f382690e2e03ce98f85610ae1037e2dd80d589b6030629b8502817f28248cb89ee80e70bbc13485610cee01ca055c9830af2160483c4001800218aa053c0010155028e00090728143000431a409b8b6e136404d409d835629d414589ce81370a9c90240638b6e003c15385390526027404d80a100c5026e29c809b0a2e2a22050c00f0339018e9458062813714e404d800f139a0a4c29c85b7054e08549db866300c7) (ReplayFast.packedGroup 6 0x14e412e85bb26a2107419986a1096e3b646f48405030e028c05386dd0cb611942258edd1fce39ac1a68c5e80e707b40398ec9071a318a039c4eb0a16009c2ff928d05d501a60348c6680e33d947b0846f1cc101b63fc88d7201901a676983bf1da9015e1c58dc6809700a46ff8270807710bc2719390806f11146e88e7a8027190c103911080130b9408e84310889001600982f48007005c034803b0006156c1e5805703ce32c42dd80670f06080a001c017000a0524034800900ae079c2dd80031b56053c02540038b760bcc00b855b09b64edc004800500d201b40388501006e0c7c2f98aab01ea000a01bc01700d200249db84db0ab600ec03680710a0216ec17982af00e600dc98f842d2042315c83785b926a213341a390bb0a3e474a039d3b70ab607547d990f726a20484080884a80e339ec90581d5006d01b6002810500d1015e034830708be015c0334061892a02aa02bc1e7025500ee004800500d2079c02b8a110075015e00b830708c2019c06c88de807701a40f3803a8013001403480170b760e8417883df060e01841c384b70012130423984cd146a066451d86c516c5001600b8057252a015c20e801700ae01a4002839f074e07c400b80690a0216ec179855b09b64edc0ea81d305264c7c01b91d91e6e15841688a5d06860272002c0170ab6136c02b80690b762fe4002801d005e00cc0ea81d70a6e027c01b85192499001600b85bb05e6156c26d93b700ae0c1c40f80050b1a10bc01b809b272e03e418d823c800b001403440578b760bc42dd801700da0e8402b830680db35b41d086ef0abe0c1c4eb841b05ea3df40ce903680d30dfc00b4061860e0bc402bc46b070d00d605f809c803736a40fc40178296048c1838ae90246251400b801b0002048c03391ed0e4a1a1c34b80351aba015c2a683cb00c2127c0af4061952e01845b040578036048c8f68725000216640a8887f00ce006c00b812323da1c943938035070a040c00085991ca6247c34b85bb063a06e40b781250e36080c1c2810325a60fe41e540358246238200dc5bb0246006c101803511c20cac4a24035894a006c02b872500ce16ec01a81252711015e091830715d232c42de40358d2e4c2c101401b822a129200bc1230b76340429c846b025900562da85d680070004001855b002e333c98f84db002a2fe200bc55b085a005c26d80fb17f2421c04640178036156c21680168037136c2ad80fb0d9a4edc1eb89a102220754503841723e9000e0018000802f17bc20e801b099638dc22040038bde1b3426d855b01f64edc4f384dd162e4734001803521823f6c0ec806d032d000e2ad84db13ce137407d8b17002e149c2b680032586015c91b908b00d201c4265860480e3180c69e4069a04246a4034806d8c061072034c30705263a1c8ec8f0c80af17bc00d91e28097004401dc15b00cd006e7ec8c1a802f156c185817e800717bc2ad8cd917f2000c26d855b01f62fe436685b3038a005c1ed812901f9005e2d9842d2552017c24140038ab6136c20e80151341000600188ff0076006c000802708b2005c46e8067125e0a7c0f0804b126207b48d88c470de63a32025c001004e005c00d803b125e124422c804b126d00ee0bc800080372474000905d0075005e000803b00ae0c74300820905d206bc00b912f083a0c74300912f0035005e49881f3002e015c00082e9007618040d78209083a006e7c282df01b6006a00bc9810002015c1748209126e00ec30081af063a051c9138017037212ac8218eca80af000c47f404b800224bc491898d04e624cc2b08398807b0e7c1d39080800b36a40f84003800a000c0004005926e22c401e800512622374341814c807b22c4025891d007607bc0f082850d56365c0a288dd06360a9c01e870522020c1a025c8b1000200ec2ae804b00da015a025c8b10096001449888dd053e0c9c8da811280af0514192926f03c1012e1be88b08063059c1834005916224dc025805717a600145ec8a1d0ac6167410589c30922167a002c04b00ae154c14489370bbe0d2c01d8293143a07cc0f48aad16ca0c6c1538031176a001455a87951d85015e02b83212049015e02b89370512177c00085b5069600ec1498f43064a01a418d8e39054e4c641878bf90d9a04cc11d90b480af24dc2ef90250642015c19280698aa60a242ce88f113ea27940384057800214bc2da803b054e156c26d820f16b64c62025c001126e24c4025852f0aa60a2401d814d126607a42b1817d155a3f441d487150546068c081867506361b62025c00106960432018c1e9050a16744b74001809600c402b806913d627fc2d389dd07061d2449b877b000249c2034c03100ae012c0348b251af21c94343804b15a6386c5354069926e00c40348057212e1c9439586750c2601cc52481f703d22aea039c28b0cce00c2034c04b003d015e45880310096015c025801f00622b4c03989fe80af007c029872b0c261c9433a81f703ce06aa025c031009624dc02b89c51c1a277202bc031009613ac49b811f021606840da404b810600ec034803100ce012c52d800f149201dc8af404b80d200ec0188067126e425c392872b0cea184c02b80d903ce012c0b989ea8107019c01d8069006224dc8cb807783ce015a034c06916ca003c5a28a9f143a00c449b85a10b7e1c943438e1b15f9))) (q (q (ReplayFast.packedGroup 6 0x4c02381790c020214082c533083a2eac89740858006018c009802702ee174c07d81790c0207cc239841d225e482418c8371207225d2023c00301f605e464d8003004e018c00985d302f2011c299841d0abe356c9048f10808f000c013843900c6004c07d81790a6610740428046813741a40344063800605e407d841d00c6026a042c04f0109026e0f980410135040673a841c81ff000c0bc841c8137026c63640fda6563aaa07dc00302f218048bc841c819310dc06440f98636089203fc07f235a24fa03fc49f00fd035e6448f5b01523d5a030c29305aa27f4030409b9dbe02ac76b40919c6a476203fc49b124900d61498ec5006a3baa022c00303e6009c14989d31d5205944fe80451d7e34142588c6080e3000c2ff935101bd01b619b84bc80b301ec03f405599223d8c0558f68807f0094048805f012201a201dc0c3203100de048855d0136024c2c88334802705e4716919b02f2009c20e92090c02174c2d9852f03e6004c1bd831d06320dc47168037087a10dc19983f701f240340a08e9b007e20544a54037804e05e490486010ba616cc29781f300260dec18e831906e200dc81c80270ba605e490485b30c0214bc0f9801306f60c6418e803701ba0dc419088390a160aec036803f06ae0154081843901f2001c74d80d713761c644db40379c5a07cc212840d02820194542804100e202ac7634013a41210747168c9b0236327407092d51f9e190c99780bb06e60fd402c803b006e377400940f985a6147206ac0d51b3503ce6e3843e81db06349b240e98716110a073c39b21020b0a03fc07f0125037e26991e92331022e18d8e4101020094049816b0672022c84d40db81e24d9206ccc391c1602a470440d5984602ac6ce40cd9956329462940c98a464e0a060c1e304e502fe0128440817305e408640af881e467a034c02500d1026e048809a81570ef418340a9877e0c1a053c3bb060d028e1d88306813f11b47de4001890a000204dc4870001024e244800081230f5c000408b87b60002041c13b0001020609b8000807301ec01c40638abe1424082828c80c33cf472d846f1e81014e74185d31d29010e0bd83068023019c95288f08007000c0084025885a000200fc2a70b2d003e1458b268007000c2dd8025003e014c3928687001e010c252855d012602e40cd8307011603ac2308060804b014c3928687001e136c54481e70101005e9a1821b04f20092007c063002e003c0a5406380860c6c03185bb0ab6136c048809b0a6e26f498f80fb04fa37e2030d0070001010e03181e1046e01840418043147a3d4c585408380c2020c021804103c2018c11b919722be027c7a98a4d001e297a04fcb51001e2db2021c04300c6037a021c04303ce027c03081e100c6374c39586130e4a19d4051928702e62ca2051c04303ce01840f09197013e156c2ef808300c6374c39586130e4a19d4393859902e6457c051813104ce12444b583cb12c1028e52b800f148d018604181e100c6374c39586130e4a1a1c33a80930086027c07981e702e625c452080611521024e03181e1046e16ec0018537001e0d640518b0f05422dba041c1e100c6374c39786b10e56184c39286870cea16ec00f91c903ce05cc053809d12e229d45208ab306a6024c15982b90b4629442c08155010603fa053c1e100c6374c39286750b76007c39586132392079c0b980a70aa222b403185bb01aa007a053c1e100c6374c39286750b76007c39586132392079c0b984db23fe03044b3842d1b52430498f85610ae6258c145849514cd0286143828b14e1024e10290b11add018e0498063002d024e031809f0b76018c29c80a109c2024c154855d054e0a7402987250d0e0784916801f01460f5c0cd814281430284270817101260aac15485950b7611ac06640a3846e2ac47148b0e8143018c04f409380c6024c04fc5bb094a007a049c4e10b6e018c11b85bb013e340488b80930a7212ac2358fa2813f138403185bb003e14e404f800f05f2159a04fc55d00a61cac30985b700c6078411b85bb003e14e4007819b248e050c2b089c31561024e03182370f29018e0318002812340ac1ce40818b760204101408d86c60c1a042d1870889020e2dd83a1060e018c29b82f51ecd01de905800080e726fc2cb406989060002032d1e30001016687a83490461011e84e81cb259a174c054400583da3b3402c8ee7000a39bc266846b0ba201941fa83eb0be64f1c85b8eea800b07b402c8ee7008e01a47668065000901a61fb8d0d087a360c1e280e701d237bc4348e48800b00140084059860e07b49bc4047860e07b42aa839709ea1c0c3638047078e1164382868d0dfe166c15c81032042394c000404780b207b42aa8307072e13d4380872b008e0efc2e183df00220196234841c80b30c1c02383bf00ca07b41ef839709d601a477380831d523b248a0815320a63ba479f8ed11c7e14e42858307077e01649a8841d06661a8425b8ee31bd6061c8e88ac30caa41c439e8ee51fce39b474781ac808f0c1c0f683df072e155427a87030d8e13ac7698edf0786450422c80831d7a274c04280770a6a0864936835d008e01cc45b40858aaa0c1c1cb84f50e061b1c1e1845909d63b4c68483e917de1e6424691eb0001020e0ca80270a7101de8a08ec7060e019402c827f13a6146c8298ee11d9e) (ReplayFast.packedGroup 6 0x4ac1fa83a3000e06b42f990c526c205a40d492f726e900be0008009021e3f9c09d841d0d4a04e49a880bb01fa05ec6ee910302a24d8412f8190803f2b1c53d8a4b1c05003e02281e08013068c001812d028204dc0cc4007832205ca001c0fd0003003c0ca802f0002001c275800f025a068c20e81851452002421e83f7086e14cc904801b022e000c6cf8d071ae636d478f895a8013003c0c28e2d000e13ac09680090a66060c1828003025217b4153820f05c5001e003800f025a4edc2ad84db041e20f4902801f007a38b40c280090252060a003c941124e251449c80a3093a07847b5800f025a04fc01d8025022e006c64692bf000d005e7cb8f9d08de399a007c017001e07849048185006e045401c4037992a476479b82270ed63b3200bc00f083a078401b800f0002011c9978017020a0242023c00f008e061410e4047800e049c00084590226034c8ec8e9b02da14cc280828700de3cbc0558f2c806f011c000800f193600dc059821d00aa10f402d80532412059c74d91d9009e13e4098937480ab011c01b80b3043a001c058800f1936078420e8873012214cc0e583a1240e03542398cf519f500de023800f006e107402a87330e22072c01c4055883a078404885330a76109201bc001193610f402a805324121094208803702cd016e0008c9b087a1ce402992091d36059a02ac21f0311011e007802f883a00bc904803983e601040ce8eb8805f136408a8502801f0214000c113005e015402d811300024d2c0f080d90072011c007844d034d011e089819d1e5d000608980550002003c0d380a3002b00544e582890221003e0238f328003044c00081a71e5d00067b58f69026e04342c6805b001e112c24f8e09246e000202dc187022600ba01bc037035501560898054801f044c00780558256043409b802e801f0784007810b05163ccc7978047815231fa007c00f029200ba007c00f008e09ec936931f0a65011e007821d030e00ba007c1e1000e081401781871682003c0518f2e806f001c02e805b0a1a4aea017c047006e107401783a10a663db40548c94808f064c01b81f31c5a466c0f08047191a0a0c79740478152324c63f8449034d00de01b8193022601540f0927d1aae4a1201cd27d0e224a1201bc0471eea1c1c01d813f183600e401b4047a412011c0f080151e65011e02381651e6602740d3849d0141011e7bc8f8f0ac649b498f80ce806704dc269402f805e32340528f5e805f029c0548c8a80470c9404a80f2801703840588033005e008c00585ed0be2156c2ae816b018e4d9403880888017008c11d801d005600bc80d8047001501d60da81b700ea01ba046c13719f9008e0238097011a056c058802f023a008c8a0819b07ea4922011c023006600ac00e812d2102050417385ed15f5025e00e80330056035c840812d008e0384058802f024204dc0bb815b01be0b9c01280968243107402385330abe332c0ea801d005600bc851800b8166002a03ac0ab00e9038e038841c81af02cc0588121004703f401180d6808f011c10a801d006600ac84080b1005e038c08e939e81c7011c10a8147022a056c0f98200808f06cc09580b50162009407e8047233201fc071819d1e6906de05380a5190506d66408f4501523d1a0d9c147025640a47f681b301fa04320d9c13b02260d820a3c14705f203f20d7c499093e24fa0d6c43b032103e62af85328027004c07c400f8026003a030c01300c1024600980908143004c5004035802600d200ac0130141000e00a8002809b004c02640b98172000a0d5c013120901be0378002811f023c00141a9802643f20d3c01313f90696009919280eb01d400141a3802606a204ec01301390676009819c8343004c112419b8666000a0c8c003002606420ccc013149d065e0098a76832b278c00141938bb6000a0c5c01314c1061e5218002830725cc00141818026240a0bfc01321d105f60098fde82f7004c65b4179802632fa0bbc6a1000505ce351800282e3004c1e740238026008a0b6c0131489059e00993c882cb004c7ee4161a016000a0afc01311090086009802082b7004c8a14157802639020aace3b0005054e6d0800282a334d4001414f8f7a000a0a6ccd90005052e946800282933ff40014147838a000a0a1c013063d05062ea80028277173c00141378bfe000a09ac5c9000504c62e38002825f1714001412d8b6a000a095c5b3000504a60098344824f004c1a0412380260a62090c013067d047e00981ba8237004c48041158a5e000a089c013052504460098a04821f174c001410d8bb2000a085c013171104162e6800281ff17440014097a052025a07ec01305d503ce00988fc818f009407980be812b004c43b80951201026e06280b5018e103c04d40538006116402185d300a6316c0558e8081f73b9c63680a91dbd022e009808a819f004c0f980cf013a0a4c76040c9800617fc0b087fd04d628a2042c4690005018e49681e3127d011e4c28002804f0abc9c140138006018c02380270026174c2e582e90191018e07f800300260ba401380470ba6172c21b83a103e60fd41b580fd03c1004e03180030026372a031c003008e05e426f853303e601047664047800605e407d8c9b0006009c03185d3008e004c0428105021e1112082c00300c605e402380130c020412042c00300c6)) (q (ReplayFast.packedGroup 6 0x2400080b8801310741ef8e2d000a00b40448009001e002c0008015002210f400e4011801e38b40578005005a022400580070002007c222819b072a00440c581ab0302057c0d78742802b02bc002802d0112002c003800101b64d9422280e517de01fc6a38e9f078a36da004c00f000e001401682fb088204fc004808919e1004674f8e9908de38f2004c00f000e000421f92150011003e0088069000a0194041800f00160004016809b002a485402190d3010e003620e915703420c246a7800c802b001c0008445003e066a008c09b0e0e00fc20f400f81160012005c005005a002c00780850111003e003800e8017001c005800f887e005c220400b810a326a003c001000a00b42c68161000e022464d4007805a00042c68161004a055400e80010b1a058401680890009000600080e1005e0004003801100164824010400b80060004003802f0016006400282a7007210ec028838b210a00aa003c02f0002002c0588019005a02fc223844101be026420e4001800600bc002802d001e4a8c0008007020e042400a843f0112009401a8032802b00640028003054e00e421d84fd058603e402b4007800a0c6c01692a300060a9c0178039088e05d41c584fd07f64352000c005005a003c951802f000e000430f84468003001418d8003000e011c8b68321005a4a8c2a6802f002e000404e81c30029003e0028003054e00e4007821f0046001c0d4811f02e2063c91d4023801e00bc016802301de38b41724023804600a4007821f003200ac21d8fb3009210742ae8974805700bc17d8003087e00140a984f700720a9c0748019005a2cb40a54029800600bc016817b01be01ac01280590125008e007821f000a000c1538039005e030c19e82e70432013c091843b00430674000400f8042008c0078e2c804700bc2238021088210c40168023009a38b2011c0050032000c06280d1067a0a9c01c82e703b602649a84021805e111c05f802d023e037c03f813f2412433c0ce84df00823b0a00cc005000600bc03d802b00fa006403c80ad016e00846cc81f10052047c02280f70ead00460178039000a00b405980b1016a02348cc8025087e005c02580dd254602049c5400f805e110421880bf005a01ac07684d2800b000c096801102c2003c64d8004801f000c0188011025a003c0b0813f00a606bc01181f315ea3baa011c0bd0839001600180310022008c342812d02c224fc03388f1001e249421585ab0b12135400285030839008e0968161019603ac081801f851a1072002c12d02c2019c0f98af51cde00740c0800502cd007609f8043031606bc7ce8f95015632aa008c02f002210fc220800f000600b400e8107005e10fc220801701c600bc21f82fb025a00b4966814b01ce02dc06f8838803b04b4138814307ea17ca008c02f001e000c0168011000e454c0708199003e06a40b8817903fe086400e814304ae187c0d2401f802206640d88177001e454c01781130046067400f4023805e0044003802d0006052c0898199001e069c00080f50191004601b802f001e00b4008813f00e2050c8734011805e00b42698e2d030a04a42c88003025a3f04018841d127e23c401b8011001e050c8ab802300c100de001812d0b2200bc0078031005a00d42698053241238b40d78fc1014229ea01ac431005a04fc2079199033e432403880b703fe1dd410a81d31996052a008c02f001e00b40088037075e4b1c2698e2c802300bc016843f088203d401e80f1013e17cc1fa9350801f000c0128011005e015405f843f219a00d402c809305da058c043814d0076187c027800e80b3009401782fb087e0164096838907d6420481380c68023000c018812d02c224fc02d811b00ca0494096816111e20c94008810300bd016e001812d02c21c3202ac025005e0bec21f80bf005a01940348cf102c60e2401d85f307e2031a029c03111e2019c49f80f3142e0c949378a94806312dc02a805b005e017409f806300a601b40188e9e80db12dc03f4031891612dc0c5806702be167406080310ac2158c2a691bf0355014e07a83c908b212dc0298e5f0315018e02e805b005e12dc20e80bd03e6010409f807f1dd5017625b870d00ca12dc02f80f100ba38b409e405f80d2485403b405d80d2019425b802d02c6455c20e405b896e00b4904805b00ba009405f843f05f600d41db80650be6058c678405d896e04fc245814500ce078403f8ca71ea2089c036405b896e078c7878063028a078407982a1064a46d44574055896e066201ec0f102c60fb201bc18d258d00d6207919b0232017a016c1370332015401e802d1aee04dc01b843f004a04fc0f98041006900de01b803d005a01546bb805b0876006c02080fa80b704dc02a802d007a35dc05f8447088204fc2188e2d03360fdc25d9365001100d601e803480ab04dc20e400180ea0002027d3610001011e0478000808b0b24000403d8276000201cc135000100de0978000805f043c000402d81fe000200bc051005e005c1d0803702d200e401d802d01ea002201dc00102764bfa01ccfe700c900de0bf86a4805f05746784017805e10ec00380e107d63f9c0be8017012500be21d80071b9224ec0ae8093005a005e299800982b203340548016800f000407e80010012043c0039257033a01d2003c0010012066401780e10276) (q (ReplayFast.packedGroup 3 0x4ac0b08003000e001420e895f04da20e4013400b800600b40008009025605040b0800b000e001421e801119e2021c6d48043001e004c06d919b001a01a2009c001001204ac0b08e2c802300b4000800902560504001800f087a00442f8814f000a001c00d81610016010c0c080130aae019c0f784f30e2e04046a792e31d8a31b47248fb11a1a065c42a4011805a0004004812b0be605842ae841c801f000c0168001001204ac0a0843d02c2002c00e809a8007002c002831b001e05bc08380030009003e00281330007003c1538002801f00b4004800102560504002831b02c2055c005800700e610f488d82c28013) (ReplayFast.packedGroup 0 0x800b0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29904 : (runProg 6 (evenMask 217) (s29904,get4 s29904 0) p29904).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 43] [57] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6617 := (m.poolC false [33, 46] [57] 0 0 (by decide))
  have Z6619 := (m.poolC false [33, 46] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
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
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h52 h56 h64 h68 h76 h84 h86 h90 h99 h100 h104 h106 h107 h110 h117 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s29904 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4283 u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z919,(R Z5120 u84 84),Z919,Z919⟩,⟨(R u7 Z1990 7),Z6617,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3303 126),(R Z7241 u99 99),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z247,(R (R Z4746 u12 12) u76 76),Z247,Z247⟩,⟨Z1184,(R (R Z5256 u86 86) u100 100),Z1184,Z1184⟩,⟨Z2339,(R Z6831 u68 68),Z2339,Z2339⟩,⟨Z3547,(R Z7445 u28 28),Z3547,Z3547⟩⟩,⟨⟨Z436,(R (R Z4831 u12 12) u76 76),Z436,Z436⟩,⟨(R Z1472 u30 30),(R Z5395 u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2602,Z6942,Z2602,Z2602⟩,⟨Z3780,(R Z7593 u28 28),Z3780,Z3780⟩⟩,⟨⟨(R u7 Z716 7),(R Z4946 u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1666 1),Z5625,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2944 57),Z7084,(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨(R (R (R Z4015 u12 12) u76 76) u107 107),Z7773,(R (R (R Z4015 u12 12) u76 76) u107 107),(R (R (R Z4015 u12 12) u76 76) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4399,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z971,(R (R Z5171 u84 84) u127 127),Z971,Z971⟩,⟨(R (R u104 (R Z2079 u100 100) 104) u120 120),(R Z6737 u68 68),(R (R u104 (R Z2079 u100 100) 104) u120 120),(R (R u104 (R Z2079 u100 100) 104) u120 120)⟩,⟨Z3359,(R Z7274 u99 99),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R (R Z4767 u12 12) u76 76) u84 84) u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u57 Z1242 57),(R Z5290 u86 86),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2418,(R (R Z6866 u68 68) u99 99),Z2418,Z2418⟩,⟨Z3606,Z7489,Z3606,Z3606⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z4857 u12 12) u76 76),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1553,Z5432,Z1553,Z1553⟩,⟨Z2657,(R Z6980 u52 52),Z2657,Z2657⟩,⟨Z3854,(R Z7636 u99 99),Z3854,Z3854⟩⟩,⟨⟨Z754,Z5006,Z754,Z754⟩,⟨(R u106 Z1755 106),(R (R (R Z5679 u100 100) u107 107) u127 127),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u57 Z3019 57),(R Z7138 u99 99),(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨Z4099,(R Z7838 u52 52),Z4099,Z4099⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4536,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1079,(R (R (R Z5207 u86 86) u90 90) u127 127),Z1079,Z1079⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),(R Z6760 u68 68),(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨Z3425,Z7309,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4786 u12 12) u76 76) u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1361,(R (R Z5326 u90 90) u127 127),Z1361,Z1361⟩,⟨(R u104 Z2485 104),Z6893,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3649,Z7518,Z3649,Z3649⟩⟩,⟨⟨Z649,(R (R Z4889 u12 12) u76 76),Z649,Z649⟩,⟨(R Z1601 u127 127),(R (R Z5480 u107 107) u127 127),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u117 Z2764 117),(R Z7025 u52 52),(R u117 Z2764 117),(R u117 Z2764 117)⟩,⟨Z3879,Z7702,Z3879,Z3879⟩⟩,⟨⟨Z808,(R (R Z5062 u84 84) u86 86),Z808,Z808⟩,⟨Z1833,(R Z5794 u107 107),Z1833,Z1833⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7178 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,(R Z4159 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4651,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1143 7),(R Z5230 u86 86),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2259,(R Z6795 u68 68),Z2259,Z2259⟩,⟨Z3501,(R Z7354 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R (R Z4807 u12 12) u76 76),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1390,(R (R Z5357 u90 90) u100 100),Z1390,Z1390⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6914,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3732,(R Z7551 u99 99),Z3732,Z3732⟩⟩,⟨⟨Z683,(R Z4923 u86 86),Z683,Z683⟩,⟨Z1641,(R Z5553 u107 107),Z1641,Z1641⟩,⟨Z2825,Z7054,Z2825,Z2825⟩,⟨(R (R (R Z3983 u12 12) u76 76) u86 86),(R Z7742 u28 28),(R (R (R Z3983 u12 12) u76 76) u86 86),(R (R (R Z3983 u12 12) u76 76) u86 86)⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5086 u84 84) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1931,(R Z5837 u127 127),Z1931,Z1931⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7202,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,(R (R Z4218 u86 86) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4311 u90 90) u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z938,(R (R Z5126 u84 84) u127 127),Z938,Z938⟩,⟨(R u7 Z1996 7),(R Z6715 u68 68),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3318,(R (R Z7250 u28 28) u99 99),Z3318,Z3318⟩⟩,⟨⟨Z269,(R (R (R (R Z4752 u12 12) u76 76) u84 84) u90 90),Z269,Z269⟩,⟨(R u56 Z1197 56),(R Z5261 u86 86),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R Z6839 u28 28) u68 68),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3566,(R Z7450 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R u106 Z484 106),(R (R (R Z4837 u12 12) u76 76) u127 127),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1481,(R (R Z5402 u90 90) u127 127),Z1481,Z1481⟩,⟨(R Z2612 u122 122),(R Z6952 u99 99),(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3787,Z7601,Z3787,Z3787⟩⟩,⟨⟨(R u7 Z723 7),Z4958,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1692 65),(R Z5646 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2948 57),(R Z7100 u99 99),(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨(R (R Z4020 u12 12) u76 76),Z7791,(R (R Z4020 u12 12) u76 76),(R (R Z4020 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4435 u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5178 u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z2083,(R Z6744 u68 68),Z2083,Z2083⟩,⟨Z3378,(R Z7288 u52 52),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4771 u12 12) u76 76) u86 86),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 Z1276 121),(R Z5296 u86 86),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2431,(R (R Z6879 u52 52) u68 68),Z2431,Z2431⟩,⟨Z3615,Z7497,Z3615,Z3615⟩⟩,⟨⟨Z620,(R (R (R Z4871 u12 12) u76 76) u107 107),Z620,Z620⟩,⟨Z1562,(R Z5443 u100 100),Z1562,Z1562⟩,⟨(R Z2663 u99 99),Z6988,(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3861,(R Z7660 u99 99),Z3861,Z3861⟩⟩,⟨⟨(R Z779 u12 12),Z5029,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1761 u100 100),(R (R Z5697 u100 100) u127 127),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u57 Z3029 57),(R Z7154 u99 99),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R Z4127 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4598 u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1097 u30 30),(R Z5214 u86 86),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2194,(R Z6766 u68 68),Z2194,Z2194⟩,⟨Z3441,(R Z7318 u52 52),Z3441,Z3441⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4791 u12 12) u76 76) u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1372,(R Z5335 u90 90),Z1372,Z1372⟩,⟨Z2490,Z6898,Z2490,Z2490⟩,⟨Z3661,(R Z7527 u28 28),Z3661,Z3661⟩⟩,⟨⟨Z653,(R (R (R Z4903 u12 12) u76 76) u127 127),Z653,Z653⟩,⟨(R Z1605 u127 127),Z5486,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z7036 u52 52),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩,⟨Z3883,Z7709,Z3883,Z3883⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5067 u84 84) u86 86),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1871,(R Z5800 u107 107),Z1871,Z1871⟩,⟨Z3106,Z7185,Z3106,Z3106⟩,(R Z4183 u84 84)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4691 u127 127),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u7 Z1149 7),(R (R Z5238 u86 86) u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u106 Z2280 106),(R (R Z6799 u68 68) u99 99),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3510,(R Z7393 u52 52),Z3510,Z3510⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4814 u12 12) u76 76) u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1427,(R Z5365 u90 90),Z1427,Z1427⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6922 u28 28),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3739,Z7563,Z3739,Z3739⟩⟩,⟨⟨Z690,(R Z4929 u86 86),Z690,Z690⟩,⟨Z1649,(R Z5565 u127 127),Z1649,Z1649⟩,⟨(R Z2851 u53 53),(R Z7061 u99 99),(R Z2851 u53 53),(R Z2851 u53 53)⟩,⟨(R (R Z3992 u12 12) u76 76),(R (R Z7750 u28 28) u99 99),(R (R Z3992 u12 12) u76 76),(R (R Z3992 u12 12) u76 76)⟩⟩,⟨⟨Z875,(R Z5091 u84 84),Z875,Z875⟩,⟨(R Z1950 u40 40),(R Z5852 u127 127),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u62 Z3191 62),(R Z7208 u99 99),(R u62 Z3191 62),(R u62 Z3191 62)⟩,(R Z4231 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4340,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z954,(R Z5141 u84 84),Z954,Z954⟩,⟨(R u104 (R u71 Z2013 71) 104),(R (R Z6721 u28 28) u68 68),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨Z3333,(R Z7258 u99 99),Z3333,Z3333⟩⟩,⟨⟨Z291,(R (R (R (R Z4756 u12 12) u76 76) u84 84) u100 100),Z291,Z291⟩,⟨(R (R Z1229 u84 84) u86 86),(R (R Z5267 u86 86) u127 127),(R (R Z1229 u84 84) u86 86),(R (R Z1229 u84 84) u86 86)⟩,⟨(R u62 Z2362 62),(R (R Z6844 u28 28) u68 68),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3575,Z7465,Z3575,Z3575⟩⟩,⟨⟨(R Z514 u12 12),(R (R (R Z4842 u12 12) u76 76) u100 100),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1496 u125 125),(R Z5410 u90 90),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2635 u52 52),(R Z6964 u99 99),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3824,(R Z7614 u99 99),Z3824,Z3824⟩⟩,⟨⟨(R u71 Z739 71),Z4973,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1704 65),(R Z5657 u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2961 121),Z7112,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R (R Z4031 u12 12) u76 76),Z7812,(R (R Z4031 u12 12) u76 76),(R (R Z4031 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4467 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1044,(R (R Z5195 u86 86) u90 90),Z1044,Z1044⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6749 u68 68),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3385,Z7295,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4776 u12 12) u76 76) u86 86),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1296,(R (R Z5302 u86 86) u127 127),Z1296,Z1296⟩,⟨(R Z2451 u127 127),Z6885,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3619,(R Z7505 u99 99),Z3619,Z3619⟩⟩,⟨⟨Z629,(R (R Z4877 u12 12) u76 76),Z629,Z629⟩,⟨Z1579,(R Z5455 u107 107),Z1579,Z1579⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6998 u28 28),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3866,(R Z7691 u28 28),Z3866,Z3866⟩⟩,⟨⟨Z788,Z5040,Z788,Z788⟩,⟨Z1773,Z5727,Z1773,Z1773⟩,⟨(R u57 Z3033 57),(R Z7161 u52 52),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4136 u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4619 u107 107) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1101 u30 30),(R (R Z5221 u86 86) u127 127),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2207,(R Z6773 u68 68),Z2207,Z2207⟩,⟨Z3447,Z7329,Z3447,Z3447⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4797 u12 12) u76 76) u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1377,(R (R Z5343 u90 90) u107 107),Z1377,Z1377⟩,⟨(R u104 Z2500 104),Z6904,(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨Z3672,Z7535,Z3672,Z3672⟩⟩,⟨⟨Z659,(R Z4908 u84 84),Z659,Z659⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5494,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u62 (R u56 Z2786 56) 62),Z7040,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨(R (R Z3895 u12 12) u76 76),Z7727,(R (R Z3895 u12 12) u76 76),(R (R Z3895 u12 12) u76 76)⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z5073 u84 84) u90 90),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1897 u53 53),(R (R Z5816 u107 107) u127 127),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z3116,Z7191,Z3116,Z3116⟩,(R (R Z4192 u86 86) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4735 u12 12) u76 76) u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1165 71),(R Z5242 u86 86),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2316,(R (R Z6808 u28 28) u68 68),Z2316,Z2316⟩,⟨Z3524,(R Z7413 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4819 u12 12) u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5372 u90 90) u127 127),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R Z2584 u52 52),Z6928,(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3756,(R Z7578 u28 28),Z3756,Z3756⟩⟩,⟨⟨(R Z702 u110 110),(R (R Z4936 u86 86) u127 127),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1653,(R Z5587 u100 100),Z1653,Z1653⟩,⟨(R (R u56 (R (R Z2899 u40 40) u52 52) 56) u64 64),Z7068,(R (R u56 (R (R Z2899 u40 40) u52 52) 56) u64 64),(R (R u56 (R (R Z2899 u40 40) u52 52) 56) u64 64)⟩,⟨(R (R Z3998 u12 12) u76 76),(R Z7755 u28 28),(R (R Z3998 u12 12) u76 76),(R (R Z3998 u12 12) u76 76)⟩⟩,⟨⟨(R (R (R Z911 u84 84) u86 86) u90 90),(R Z5104 u84 84),(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨Z1956,(R Z6015 u68 68),Z1956,Z1956⟩,⟨(R u126 Z3208 126),Z7216,(R u126 Z3208 126),(R u126 Z3208 126)⟩,(R Z4256 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4363,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z966 u84 84),(R (R Z5160 u84 84) u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u104 Z2058 104),(R Z6732 u68 68),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨Z3352,Z7268,Z3352,Z3352⟩⟩,⟨⟨(R Z298 u86 86),(R (R (R Z4761 u12 12) u76 76) u84 84),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5280 u86 86) u107 107),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2402,(R Z6852 u68 68),Z2402,Z2402⟩,⟨Z3593,(R Z7477 u52 52),Z3593,Z3593⟩⟩,⟨⟨Z531,(R (R (R (R Z4848 u12 12) u76 76) u100 100) u127 127),Z531,Z531⟩,⟨(R u126 Z1530 126),(R Z5422 u107 107),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2644,(R Z6972 u28 28),Z2644,Z2644⟩,⟨Z3829,(R Z7628 u52 52),Z3829,Z3829⟩⟩,⟨⟨(R u71 Z746 71),(R Z4991 u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1734 u42 42),(R (R Z5673 u100 100) u107 107),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7126 u52 52),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨(R (R (R Z4046 u12 12) u76 76) u127 127),(R Z7827 u99 99),(R (R (R Z4046 u12 12) u76 76) u127 127),(R (R (R Z4046 u12 12) u76 76) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4524,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u117 Z1064 117),(R (R Z5200 u86 86) u90 90),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u106 Z2166 106),(R (R Z6754 u28 28) u68 68),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3413,(R Z7300 u99 99),Z3413,Z3413⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4782 u12 12) u76 76) u86 86),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5318 u90 90) u107 107),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2461,Z6889,Z2461,Z2461⟩,⟨Z3642,(R Z7512 u28 28),Z3642,Z3642⟩⟩,⟨⟨Z641,(R (R Z4883 u12 12) u76 76),Z641,Z641⟩,⟨Z1585,Z5459,Z1585,Z1585⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),(R Z7016 u99 99),(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩,⟨Z3875,(R Z7696 u28 28),Z3875,Z3875⟩⟩,⟨⟨Z800,(R (R Z5058 u84 84) u86 86),Z800,Z800⟩,⟨Z1791,Z5738,Z1791,Z1791⟩,⟨(R (R Z3069 u107 107) u127 127),Z7173,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩,(R (R Z4144 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4641,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1135 7),(R (R Z5226 u86 86) u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2242,(R (R Z6786 u68 68) u99 99),Z2242,Z2242⟩,⟨Z3471,(R Z7343 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4801 u12 12) u76 76) u100 100),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1385,(R (R Z5351 u90 90) u127 127),Z1385,Z1385⟩,⟨(R u121 Z2535 121),Z6909,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3716,(R Z7546 u99 99),Z3716,Z3716⟩⟩,⟨⟨Z670,(R Z4915 u84 84),Z670,Z670⟩,⟨Z1637,(R (R Z5523 u100 100) u107 107),Z1637,Z1637⟩,⟨(R u62 Z2792 62),(R Z7046 u99 99),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨(R (R (R Z3978 u12 12) u76 76) u84 84),(R Z7735 u28 28),(R (R (R Z3978 u12 12) u76 76) u84 84),(R (R (R Z3978 u12 12) u76 76) u84 84)⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5077 u84 84) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u117 Z1911 117),Z5823,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R Z3120 u122 122),(R Z7195 u99 99),(R Z3120 u122 122),(R Z3120 u122 122)⟩,(R Z4203 u86 86)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4739 u12 12) u76 76) u100 100),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1172 71),(R (R (R Z5249 u86 86) u100 100) u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2321,(R (R Z6816 u52 52) u68 68),Z2321,Z2321⟩,⟨Z3531,(R Z7427 u99 99),Z3531,Z3531⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4825 u12 12) u76 76) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1461,(R (R (R Z5389 u90 90) u107 107) u127 127),Z1461,Z1461⟩,⟨Z2590,Z6934,Z2590,Z2590⟩,⟨Z3763,(R Z7588 u28 28),Z3763,Z3763⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4940 u90 90) u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1657,(R Z5596 u100 100),Z1657,Z1657⟩,⟨(R u57 Z2938 57),(R Z7075 u99 99),(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨(R (R (R Z4004 u12 12) u76 76) u100 100),(R Z7765 u28 28),(R (R (R Z4004 u12 12) u76 76) u100 100),(R (R (R Z4004 u12 12) u76 76) u100 100)⟩⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R (R Z5114 u84 84) u127 127),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R u104 Z1966 104),Z6031,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R Z3233 u64 64),Z7223,(R Z3233 u64 64),(R Z3233 u64 64)⟩,(R (R Z4267 u90 90) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4291 u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z922,(R Z5121 u84 84),Z922,Z922⟩,⟨(R u7 Z1992 7),Z6619,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3306 126),Z7244,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z263,(R (R Z4749 u12 12) u76 76),Z263,Z263⟩,⟨Z1187,(R (R (R Z5257 u86 86) u100 100) u127 127),Z1187,Z1187⟩,⟨(R (R Z2342 u110 110) u125 125),(R (R Z6832 u68 68) u99 99),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3550,(R (R Z7446 u28 28) u99 99),Z3550,Z3550⟩⟩,⟨⟨Z440,(R (R Z4832 u12 12) u76 76),Z440,Z440⟩,⟨Z1475,(R (R Z5396 u90 90) u127 127),Z1475,Z1475⟩,⟨(R Z2607 u122 122),Z6947,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3782,(R Z7594 u28 28),Z3782,Z3782⟩⟩,⟨⟨(R u7 Z719 7),(R Z4947 u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1672 1),Z5627,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2945 57),(R Z7093 u52 52),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R (R (R Z4016 u12 12) u76 76) u107 107),(R Z7778 u99 99),(R (R (R Z4016 u12 12) u76 76) u107 107),(R (R (R Z4016 u12 12) u76 76) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4415,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z973,(R Z5172 u84 84),Z973,Z973⟩,⟨(R (R u104 Z2080 104) u120 120),(R (R Z6738 u28 28) u68 68),(R (R u104 Z2080 104) u120 120),(R (R u104 Z2080 104) u120 120)⟩,⟨Z3372,(R Z7275 u99 99),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z308 7),(R (R (R (R Z4768 u12 12) u76 76) u86 86) u90 90),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u57 Z1245 57),(R (R Z5291 u86 86) u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2423,(R (R (R Z6867 u52 52) u68 68) u99 99),Z2423,Z2423⟩,⟨Z3609,(R Z7491 u28 28),Z3609,Z3609⟩⟩,⟨⟨(R Z545 u107 107),(R (R (R Z4868 u12 12) u76 76) u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1554,(R Z5434 u107 107),Z1554,Z1554⟩,⟨(R Z2660 u99 99),(R Z6982 u28 28),(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3858,Z7639,Z3858,Z3858⟩⟩,⟨⟨Z758,Z5007,Z758,Z758⟩,⟨(R u106 Z1756 106),(R Z5681 u100 100),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u57 Z3020 57),(R Z7145 u99 99),(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨Z4115,(R Z7849 u52 52),Z4115,Z4115⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4547,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1082,(R Z5208 u86 86),Z1082,Z1082⟩,⟨(R (R u106 Z2186 106) u122 122),(R Z6761 u68 68),(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨Z3427,(R Z7313 u99 99),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R (R Z4787 u12 12) u76 76) u90 90) u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1363 u28 28),(R Z5327 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2487,(R Z6894 u99 99),Z2487,Z2487⟩,⟨Z3651,Z7519,Z3651,Z3651⟩⟩,⟨⟨Z650,(R (R Z4892 u12 12) u76 76),Z650,Z650⟩,⟨(R Z1602 u127 127),Z5481,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R (R u117 Z2766 117) u125 125),Z7031,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩,⟨Z3880,(R Z7703 u52 52),Z3880,Z3880⟩⟩,⟨⟨(R Z809 u76 76),(R (R (R Z5064 u84 84) u86 86) u107 107),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R (R Z1839 u40 40) u52 52),(R (R Z5795 u107 107) u127 127),(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z7179,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩,(R Z4163 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4667,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1145 7),(R (R Z5234 u86 86) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2264 u12 12) u42 42),(R (R Z6796 u28 28) u68 68),(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨Z3503,(R Z7356 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R Z4811 u12 12) u76 76),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1391,(R (R Z5358 u90 90) u100 100),Z1391,Z1391⟩,⟨(R u121 Z2547 121),Z6918,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3733,Z7553,Z3733,Z3733⟩⟩,⟨⟨Z684,(R Z4924 u86 86),Z684,Z684⟩,⟨Z1643,(R (R Z5558 u107 107) u127 127),Z1643,Z1643⟩,⟨(R u56 Z2830 56),Z7055,(R u56 Z2830 56),(R u56 Z2830 56)⟩,⟨(R (R (R Z3986 u12 12) u76 76) u90 90),(R Z7744 u28 28),(R (R (R Z3986 u12 12) u76 76) u90 90),(R (R (R Z3986 u12 12) u76 76) u90 90)⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5087 u84 84) u90 90) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1945 u40 40),Z5841,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7203,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,(R (R Z4219 u86 86) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4316,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z940,(R (R (R Z5129 u84 84) u100 100) u107 107),Z940,Z940⟩,⟨(R u7 Z1997 7),(R Z6716 u68 68),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3319,(R Z7253 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z270,(R (R (R Z4753 u12 12) u76 76) u84 84),Z270,Z270⟩,⟨(R u56 Z1200 56),(R Z5262 u86 86),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u62 Z2351 62),(R (R Z6840 u28 28) u68 68),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3568,(R (R Z7451 u28 28) u52 52),Z3568,Z3568⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R (R Z4838 u12 12) u76 76) u100 100),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1484,(R Z5403 u90 90),Z1484,Z1484⟩,⟨Z2613,Z6955,Z2613,Z2613⟩,⟨Z3789,(R Z7605 u99 99),Z3789,Z3789⟩⟩,⟨⟨(R u7 Z725 7),Z4959,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1694 65),(R (R Z5654 u100 100) u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2955 121),Z7103,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R (R Z4022 u12 12) u76 76),(R Z7792 u52 52),(R (R Z4022 u12 12) u76 76),(R (R Z4022 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4439,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5181 u84 84),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u57 Z2095 57),(R Z6745 u68 68),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3380,(R Z7290 u52 52),Z3380,Z3380⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R (R Z4772 u12 12) u76 76) u86 86) u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1277 121),(R (R Z5297 u86 86) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2448 u107 107) u127 127),(R (R Z6881 u52 52) u68 68),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3616,(R Z7499 u52 52),Z3616,Z3616⟩⟩,⟨⟨Z621,(R (R (R Z4874 u12 12) u76 76) u107 107),Z621,Z621⟩,⟨Z1566,(R (R Z5445 u100 100) u107 107),Z1566,Z1566⟩,⟨(R Z2664 u99 99),(R Z6990 u52 52),(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3862,(R Z7688 u28 28),Z3862,Z3862⟩⟩,⟨⟨(R Z780 u12 12),Z5030,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1767,(R Z5718 u107 107),Z1767,Z1767⟩,⟨(R u57 Z3030 57),(R Z7155 u99 99),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R (R Z4128 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4614 u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1098 u30 30),(R Z5215 u86 86),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2196,(R Z6767 u68 68),Z2196,Z2196⟩,⟨Z3443,Z7320,Z3443,Z3443⟩⟩,⟨⟨Z334,(R (R (R Z4792 u12 12) u76 76) u90 90),Z334,Z334⟩,⟨Z1373,(R (R Z5339 u90 90) u127 127),Z1373,Z1373⟩,⟨(R u104 Z2497 104),(R Z6899 u52 52),(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3663,(R Z7528 u28 28),Z3663,Z3663⟩⟩,⟨⟨Z654,(R (R Z4904 u84 84) u86 86),Z654,Z654⟩,⟨Z1606,Z5488,Z1606,Z1606⟩,⟨(R (R u117 Z2771 117) u125 125),Z7037,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,⟨Z3884,(R Z7714 u99 99),Z3884,Z3884⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5068 u84 84) u86 86),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1893,(R Z5805 u107 107),Z1893,Z1893⟩,⟨Z3107,(R Z7186 u52 52),Z3107,Z3107⟩,(R (R Z4186 u84 84) u127 127)⟩⟩,⟨⟨⟨Z164,(R Z4731 u127 127),Z164,Z164⟩,⟨(R u71 Z1158 71),(R Z5239 u86 86),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),(R Z6802 u68 68),(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,⟨Z3512,(R Z7404 u99 99),Z3512,Z3512⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4815 u12 12) u76 76),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5366 u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2560,Z6924,Z2560,Z2560⟩,⟨Z3741,(R Z7564 u52 52),Z3741,Z3741⟩⟩,⟨⟨Z695,(R Z4930 u86 86),Z695,Z695⟩,⟨Z1650,Z5566,Z1650,Z1650⟩,⟨(R u117 Z2863 117),Z7062,(R u117 Z2863 117),(R u117 Z2863 117)⟩,⟨(R (R Z3994 u12 12) u76 76),(R (R Z7751 u28 28) u99 99),(R (R Z3994 u12 12) u76 76),(R (R Z3994 u12 12) u76 76)⟩⟩,⟨⟨Z877,(R Z5094 u84 84),Z877,Z877⟩,⟨(R u104 Z1951 104),Z5855,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z7211,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,(R Z4247 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4343,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z956,(R Z5142 u84 84),Z956,Z956⟩,⟨(R u71 Z2018 71),(R (R Z6724 u68 68) u99 99),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3335,Z7261,Z3335,Z3335⟩⟩,⟨⟨(R Z294 u86 86),(R (R (R Z4757 u12 12) u76 76) u84 84),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R (R (R Z1230 u84 84) u86 86) u120 120),(R (R Z5277 u86 86) u107 107),(R (R (R Z1230 u84 84) u86 86) u120 120),(R (R (R Z1230 u84 84) u86 86) u120 120)⟩,⟨(R u62 Z2364 62),(R (R Z6845 u28 28) u68 68),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3579,(R Z7466 u52 52),Z3579,Z3579⟩⟩,⟨⟨(R Z515 u12 12),(R (R (R Z4843 u12 12) u76 76) u100 100),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1497 u125 125),(R (R Z5417 u90 90) u127 127),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2638 u52 52),Z6967,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3826,(R Z7615 u99 99),Z3826,Z3826⟩⟩,⟨⟨(R u71 Z740 71),Z4983,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1706 u99 99),(R Z5658 u100 100),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u121 Z2962 121),(R Z7121 u99 99),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R (R Z4032 u12 12) u76 76),(R Z7813 u52 52),(R (R Z4032 u12 12) u76 76),(R (R Z4032 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4483 u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1046 u53 53),(R (R (R Z5196 u86 86) u90 90) u100 100),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u121 Z2126 121),(R Z6750 u68 68),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3386,(R Z7297 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4777 u12 12) u76 76) u86 86),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5306 u86 86) u127 127),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R Z2452 u107 107) u127 127),Z6886,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3620,Z7506,Z3620,Z3620⟩⟩,⟨⟨Z631,(R (R Z4878 u12 12) u76 76),Z631,Z631⟩,⟨Z1580,Z5456,Z1580,Z1580⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R Z6999 u28 28) u52 52),(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩,⟨Z3868,(R Z7693 u28 28),Z3868,Z3868⟩⟩,⟨⟨Z794,Z5042,Z794,Z794⟩,⟨Z1787,Z5730,Z1787,Z1787⟩,⟨(R u121 Z3046 121),Z7167,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4138 u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4623,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1102 u30 30),(R Z5222 u86 86),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2209,(R (R Z6777 u52 52) u68 68),Z2209,Z2209⟩,⟨Z3458,Z7332,Z3458,Z3458⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R (R Z4798 u12 12) u76 76) u90 90) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1378,(R Z5344 u90 90),Z1378,Z1378⟩,⟨(R Z2503 u110 110),Z6905,(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3675,(R Z7539 u99 99),Z3675,Z3675⟩⟩,⟨⟨Z663,(R Z4910 u84 84),Z663,Z663⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5498 u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u62 (R u56 Z2787 56) 62),Z7042,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨(R Z3939 u107 107),(R Z7728 u52 52),(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5074 u84 84) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u117 Z1900 117),Z5817,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z3117,(R Z7192 u28 28),Z3117,Z3117⟩,(R Z4195 u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4736 u12 12) u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1167 71),(R Z5245 u86 86),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2318,(R Z6810 u68 68),Z2318,Z2318⟩,⟨Z3527,Z7415,Z3527,Z3527⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4820 u12 12) u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5382 u90 90) u107 107),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2585,Z6931,Z2585,Z2585⟩,⟨Z3759,(R Z7581 u99 99),Z3759,Z3759⟩⟩,⟨⟨(R Z703 u110 110),(R Z4937 u90 90),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1654,(R (R Z5589 u100 100) u107 107),Z1654,Z1654⟩,⟨(R (R u56 (R Z2900 u52 52) 56) u64 64),Z7069,(R (R u56 (R Z2900 u52 52) 56) u64 64),(R (R u56 (R Z2900 u52 52) 56) u64 64)⟩,⟨(R (R Z3999 u12 12) u76 76),(R (R Z7757 u28 28) u52 52),(R (R Z3999 u12 12) u76 76),(R (R Z3999 u12 12) u76 76)⟩⟩,⟨⟨(R (R (R Z912 u84 84) u86 86) u90 90),(R (R Z5106 u84 84) u107 107),(R (R (R Z912 u84 84) u86 86) u90 90),(R (R (R Z912 u84 84) u86 86) u90 90)⟩,⟨Z1957,(R (R Z6021 u52 52) u68 68),Z1957,Z1957⟩,⟨(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R Z7217 u28 28),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩,(R Z4259 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4367 u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z967 u84 84),(R Z5165 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u104 Z2071 104),(R Z6733 u68 68),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z3353,Z7269,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z302 7),(R (R (R Z4762 u12 12) u76 76) u84 84),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R (R Z1234 u84 84) u86 86) u120 120),(R (R (R Z5284 u86 86) u107 107) u127 127),(R (R (R Z1234 u84 84) u86 86) u120 120),(R (R (R Z1234 u84 84) u86 86) u120 120)⟩,⟨Z2404,(R (R Z6856 u68 68) u99 99),Z2404,Z2404⟩,⟨Z3594,Z7483,Z3594,Z3594⟩⟩,⟨⟨(R Z540 u76 76),(R (R (R Z4850 u12 12) u76 76) u107 107),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u126 Z1536 126),Z5423,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2646,Z6976,Z2646,Z2646⟩,⟨Z3830,(R Z7630 u52 52),Z3830,Z3830⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4993 u100 100) u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u106 Z1743 106),(R (R Z5674 u100 100) u107 107),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7129 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,⟨(R Z4055 u86 86),(R (R Z7828 u52 52) u99 99),(R Z4055 u86 86),(R Z4055 u86 86)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4527,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u117 Z1067 117),(R (R Z5201 u86 86) u90 90),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u106 Z2171 106),(R Z6756 u68 68),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3415,Z7303,Z3415,Z3415⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R (R Z4783 u12 12) u76 76) u86 86) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1341,(R Z5319 u90 90),Z1341,Z1341⟩,⟨Z2467,Z6890,Z2467,Z2467⟩,⟨Z3644,Z7513,Z3644,Z3644⟩⟩,⟨⟨Z644,(R (R Z4884 u12 12) u76 76),Z644,Z644⟩,⟨Z1590,(R Z5463 u127 127),Z1590,Z1590⟩,⟨(R u117 Z2749 117),(R Z7018 u99 99),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3876,(R Z7698 u99 99),Z3876,Z3876⟩⟩,⟨⟨(R Z805 u76 76),(R (R Z5059 u84 84) u86 86),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1820,(R Z5742 u127 127),Z1820,Z1820⟩,⟨Z3071,Z7174,Z3071,Z3071⟩,(R Z4147 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4643,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1137 7),(R Z5227 u86 86),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2247,(R Z6789 u68 68),Z2247,Z2247⟩,⟨Z3472,Z7344,Z3472,Z3472⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4804 u12 12) u76 76) u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1387,(R (R Z5352 u90 90) u100 100),Z1387,Z1387⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6910 u99 99),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3725,(R Z7548 u99 99),Z3725,Z3725⟩⟩,⟨⟨(R Z677 u30 30),(R Z4916 u84 84),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1638,(R (R Z5531 u100 100) u127 127),Z1638,Z1638⟩,⟨(R u126 (R u117 Z2803 117) 126),Z7049,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩,⟨(R (R (R Z3979 u12 12) u76 76) u84 84),(R Z7737 u28 28),(R (R (R Z3979 u12 12) u76 76) u84 84),(R (R (R Z3979 u12 12) u76 76) u84 84)⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u117 Z1914 117),Z5826,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R Z3121 u122 122),Z7198,(R Z3121 u122 122),(R Z3121 u122 122)⟩,(R (R Z4207 u86 86) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4742 u12 12) u76 76) u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1174 71),(R (R Z5250 u86 86) u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2332,(R (R Z6819 u28 28) u68 68),Z2332,Z2332⟩,⟨Z3534,Z7436,Z3534,Z3534⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4826 u12 12) u76 76) u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1469 u30 30),(R Z5390 u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2596,(R Z6936 u28 28),Z2596,Z2596⟩,⟨Z3775,(R Z7589 u28 28),Z3775,Z3775⟩⟩,⟨⟨(R u7 Z710 7),(R Z4941 u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1658,(R (R Z5597 u100 100) u127 127),Z1658,Z1658⟩,⟨(R u57 Z2939 57),Z7078,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R (R Z4006 u12 12) u76 76),(R (R Z7768 u28 28) u52 52),(R (R Z4006 u12 12) u76 76),(R (R Z4006 u12 12) u76 76)⟩⟩,⟨⟨(R (R (R Z916 u84 84) u86 86) u90 90),(R Z5116 u84 84),(R (R (R Z916 u84 84) u86 86) u90 90),(R (R (R Z916 u84 84) u86 86) u90 90)⟩,⟨Z1969,(R Z6395 u52 52),Z1969,Z1969⟩,⟨(R Z3234 u64 64),Z7224,(R Z3234 u64 64),(R Z3234 u64 64)⟩,(R Z4271 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4292 u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z926,(R Z5122 u84 84),Z926,Z926⟩,⟨(R u7 Z1993 7),(R Z6713 u68 68),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z3315 u120 120) u127 127),Z7245,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z267,(R (R (R Z4750 u12 12) u76 76) u127 127),Z267,Z267⟩,⟨Z1193,(R (R Z5259 u86 86) u107 107),Z1193,Z1193⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6835 u68 68),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3563,(R Z7447 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R (R Z462 u12 12) u42 42),(R (R Z4833 u12 12) u76 76),(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨Z1476,(R Z5397 u90 90),Z1476,Z1476⟩,⟨(R Z2608 u122 122),Z6948,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3783,(R (R Z7595 u28 28) u52 52),Z3783,Z3783⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4951 u90 90) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1674 1),Z5630,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u57 Z2946 57),Z7096,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R (R Z4018 u12 12) u76 76),(R Z7779 u99 99),(R (R Z4018 u12 12) u76 76),(R (R Z4018 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4427,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z976,(R Z5173 u84 84),Z976,Z976⟩,⟨(R (R u104 (R Z2081 u100 100) 104) u120 120),(R Z6740 u68 68),(R (R u104 (R Z2081 u100 100) 104) u120 120),(R (R u104 (R Z2081 u100 100) 104) u120 120)⟩,⟨Z3373,(R (R Z7276 u52 52) u99 99),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4769 u12 12) u76 76) u86 86),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u57 Z1248 57),(R Z5292 u86 86),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2425,(R (R Z6872 u52 52) u68 68),Z2425,Z2425⟩,⟨Z3611,Z7492,Z3611,Z3611⟩⟩,⟨⟨Z599,(R (R (R Z4869 u12 12) u76 76) u107 107),Z599,Z599⟩,⟨Z1557,Z5435,Z1557,Z1557⟩,⟨Z2661,Z6984,Z2661,Z2661⟩,⟨Z3859,(R Z7641 u52 52),Z3859,Z3859⟩⟩,⟨⟨Z773,Z5010,Z773,Z773⟩,⟨Z1757,(R Z5685 u100 100),Z1757,Z1757⟩,⟨(R u57 Z3021 57),Z7149,(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R (R Z4122 u84 84) u86 86),(R Z7851 u52 52),(R (R Z4122 u84 84) u86 86),(R (R Z4122 u84 84) u86 86)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4551 u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1083,(R Z5209 u86 86),Z1083,Z1083⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R Z6762 u52 52) u68 68),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3428,Z7314,Z3428,Z3428⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4788 u12 12) u76 76) u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1364 u28 28),(R (R Z5331 u90 90) u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u104 Z2488 104),Z6895,(R u104 Z2488 104),(R u104 Z2488 104)⟩,⟨Z3656,(R Z7520 u52 52),Z3656,Z3656⟩⟩,⟨⟨Z651,(R (R (R Z4893 u12 12) u76 76) u127 127),Z651,Z651⟩,⟨(R Z1603 u127 127),Z5482,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z7032 u52 52),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩,⟨Z3881,(R Z7705 u99 99),Z3881,Z3881⟩⟩,⟨⟨(R Z810 u76 76),(R (R Z5065 u84 84) u86 86),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R (R Z1843 u40 40) u52 52),(R Z5796 u107 107),(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,⟨Z3104,Z7180,Z3104,Z3104⟩,(R Z4167 u84 84)⟩⟩,⟨⟨⟨Z160,(R Z4671 u127 127),Z160,Z160⟩,⟨(R u7 Z1146 7),(R (R Z5235 u86 86) u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2265 u12 12) u42 42),(R Z6797 u68 68),(R (R Z2265 u12 12) u42 42),(R (R Z2265 u12 12) u42 42)⟩,⟨Z3505,Z7367,Z3505,Z3505⟩⟩,⟨⟨Z387,(R (R (R Z4812 u12 12) u76 76) u127 127),Z387,Z387⟩,⟨Z1392,(R (R Z5361 u90 90) u100 100),Z1392,Z1392⟩,⟨(R u121 Z2548 121),Z6919,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3735,Z7561,Z3735,Z3735⟩⟩,⟨⟨Z686,(R (R Z4925 u86 86) u100 100),Z686,Z686⟩,⟨Z1644,Z5560,Z1644,Z1644⟩,⟨(R u56 Z2832 56),(R Z7058 u28 28),(R u56 Z2832 56),(R u56 Z2832 56)⟩,⟨(R (R (R Z3988 u12 12) u76 76) u90 90),(R Z7745 u28 28),(R (R (R Z3988 u12 12) u76 76) u90 90),(R (R (R Z3988 u12 12) u76 76) u90 90)⟩⟩,⟨⟨Z859,(R Z5088 u84 84),Z859,Z859⟩,⟨(R Z1948 u40 40),(R Z5842 u127 127),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u62 Z3181 62),Z7204,(R u62 Z3181 62),(R u62 Z3181 62)⟩,(R Z4223 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4327,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z942,(R (R Z5132 u84 84) u100 100),Z942,Z942⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z6717 u68 68),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z3321,(R Z7254 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z284,(R (R (R Z4754 u12 12) u76 76) u84 84),Z284,Z284⟩,⟨(R u56 Z1202 56),(R Z5263 u86 86),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u62 Z2356 62),(R (R (R Z6841 u28 28) u68 68) u99 99),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3570,(R Z7461 u99 99),Z3570,Z3570⟩⟩,⟨⟨Z493,(R (R (R (R Z4840 u12 12) u76 76) u100 100) u107 107),Z493,Z493⟩,⟨Z1487,(R Z5406 u90 90),Z1487,Z1487⟩,⟨Z2632,(R Z6957 u52 52),Z2632,Z2632⟩,⟨Z3822,Z7608,Z3822,Z3822⟩⟩,⟨⟨(R u71 Z733 71),Z4960,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1695 65),(R Z5655 u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2956 121),Z7104,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R (R Z4023 u12 12) u76 76),(R Z7800 u99 99),(R (R Z4023 u12 12) u76 76),(R (R Z4023 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4443,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z5182 u84 84) u127 127),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R (R Z6746 u52 52) u68 68),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3382,Z7293,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4773 u12 12) u76 76) u86 86),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1279 121),(R Z5298 u86 86),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2449 u107 107),(R (R Z6883 u52 52) u68 68),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3617,(R Z7502 u28 28),Z3617,Z3617⟩⟩,⟨⟨Z625,(R (R (R (R Z4875 u12 12) u76 76) u107 107) u127 127),Z625,Z625⟩,⟨Z1574,(R Z5448 u100 100),Z1574,Z1574⟩,⟨(R Z2665 u99 99),(R Z6993 u28 28),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3863,(R Z7689 u28 28),Z3863,Z3863⟩⟩,⟨⟨(R Z783 u12 12),Z5034,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1770,Z5725,Z1770,Z1770⟩,⟨(R u57 Z3031 57),(R (R Z7156 u52 52) u99 99),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4131 u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4615 u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1099,(R Z5216 u86 86),Z1099,Z1099⟩,⟨Z2198,(R (R Z6769 u28 28) u68 68),Z2198,Z2198⟩,⟨Z3445,(R Z7322 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4793 u12 12) u76 76) u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1375,(R (R Z5340 u90 90) u100 100),Z1375,Z1375⟩,⟨(R u104 Z2498 104),Z6900,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3666,(R (R Z7529 u28 28) u52 52),Z3666,Z3666⟩⟩,⟨⟨Z656,(R (R Z4905 u84 84) u90 90),Z656,Z656⟩,⟨Z1614,Z5489,Z1614,Z1614⟩,⟨Z2772,Z7038,Z2772,Z2772⟩,⟨Z3885,(R Z7715 u99 99),Z3885,Z3885⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5071 u84 84) u86 86),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1894 u53 53),(R (R Z5806 u107 107) u127 127),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z3114,Z7188,Z3114,Z3114⟩,(R (R Z4187 u84 84) u127 127)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R (R Z4733 u12 12) u76 76) u84 84),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u71 Z1161 71),(R Z5240 u86 86),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2295,(R (R Z6804 u52 52) u68 68),Z2295,Z2295⟩,⟨Z3517,Z7407,Z3517,Z3517⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4817 u12 12) u76 76) u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5367 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2581 u52 52),(R Z6925 u99 99),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3752,(R Z7566 u52 52),Z3752,Z3752⟩⟩,⟨⟨(R Z700 u110 110),(R Z4931 u86 86),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1651,Z5572,Z1651,Z1651⟩,⟨(R u117 Z2864 117),Z7064,(R u117 Z2864 117),(R u117 Z2864 117)⟩,⟨(R (R Z3995 u12 12) u76 76),(R (R (R Z7752 u28 28) u52 52) u99 99),(R (R Z3995 u12 12) u76 76),(R (R Z3995 u12 12) u76 76)⟩⟩,⟨⟨Z879,(R (R Z5101 u84 84) u127 127),Z879,Z879⟩,⟨(R u104 Z1953 104),(R Z5862 u127 127),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u126 Z3201 126),Z7212,(R u126 Z3201 126),(R u126 Z3201 126)⟩,(R (R Z4251 u86 86) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4344,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z958,(R (R Z5147 u84 84) u127 127),Z958,Z958⟩,⟨(R u71 Z2019 71),(R (R Z6729 u52 52) u68 68),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3339,Z7262,Z3339,Z3339⟩⟩,⟨⟨Z295,(R (R (R (R Z4759 u12 12) u76 76) u84 84) u107 107),Z295,Z295⟩,⟨(R (R (R Z1231 u84 84) u86 86) u120 120),(R (R Z5278 u86 86) u107 107),(R (R (R Z1231 u84 84) u86 86) u120 120),(R (R (R Z1231 u84 84) u86 86) u120 120)⟩,⟨(R u62 Z2368 62),(R (R (R Z6846 u28 28) u52 52) u68 68),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3589,(R Z7470 u99 99),Z3589,Z3589⟩⟩,⟨⟨(R Z518 u12 12),(R (R (R Z4844 u12 12) u76 76) u100 100),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R Z1498 u125 125),(R Z5419 u100 100),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2640,(R Z6969 u52 52),Z2640,Z2640⟩,⟨Z3827,(R (R Z7616 u52 52) u99 99),Z3827,Z3827⟩⟩,⟨⟨(R u71 Z742 71),Z4984,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1712,(R Z5661 u100 100),Z1712,Z1712⟩,⟨(R u121 Z2963 121),Z7122,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R (R Z4042 u12 12) u76 76),(R Z7815 u52 52),(R (R Z4042 u12 12) u76 76),(R (R Z4042 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4519 u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1049 u53 53),(R (R Z5197 u86 86) u90 90),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u121 Z2128 121),(R Z6751 u68 68),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3388,Z7298,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4778 u12 12) u76 76) u86 86),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5312 u86 86) u127 127),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R Z2453 u107 107) u127 127),Z6887,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3633,Z7508,Z3633,Z3633⟩⟩,⟨⟨Z632,(R (R Z4881 u12 12) u76 76),Z632,Z632⟩,⟨Z1581,Z5457,Z1581,Z1581⟩,⟨(R (R Z2716 u84 84) u100 100),(R Z7002 u99 99),(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,⟨Z3873,(R Z7694 u28 28),Z3873,Z3873⟩⟩,⟨⟨Z798,(R Z5046 u127 127),Z798,Z798⟩,⟨Z1788,Z5732,Z1788,Z1788⟩,⟨(R u121 Z3048 121),(R Z7168 u52 52),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4139 u84 84)⟩⟩,⟨⟨⟨(R Z87 u68 68),Z4624,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1129,(R (R Z5223 u86 86) u100 100),Z1129,Z1129⟩,⟨Z2210,(R Z6782 u68 68),Z2210,Z2210⟩,⟨Z3469,(R Z7333 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4799 u12 12) u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1381,(R Z5346 u90 90),Z1381,Z1381⟩,⟨Z2507,Z6906,Z2507,Z2507⟩,⟨Z3677,Z7542,Z3677,Z3677⟩⟩,⟨⟨Z665,(R Z4913 u84 84),Z665,Z665⟩,⟨Z1633,(R Z5509 u100 100),Z1633,Z1633⟩,⟨(R u62 Z2789 62),(R Z7043 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨(R (R Z3974 u12 12) u76 76),(R Z7730 u52 52),(R (R Z3974 u12 12) u76 76),(R (R Z3974 u12 12) u76 76)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5075 u84 84) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u117 Z1903 117),Z5818,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z3118 u122 122),Z7193,(R Z3118 u122 122),(R Z3118 u122 122)⟩,(R Z4199 u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4737 u12 12) u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1169 71),(R (R Z5246 u86 86) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2319,(R (R Z6811 u68 68) u99 99),Z2319,Z2319⟩,⟨Z3528,(R Z7416 u99 99),Z3528,Z3528⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4821 u12 12) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5383 u90 90) u107 107),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R Z2586 u52 52),Z6932,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3760,Z7584,Z3760,Z3760⟩⟩,⟨⟨(R Z704 u110 110),(R Z4938 u90 90),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1655,(R Z5590 u100 100),Z1655,Z1655⟩,⟨(R (R u56 (R (R Z2903 u40 40) u52 52) 56) u64 64),(R Z7072 u28 28),(R (R u56 (R (R Z2903 u40 40) u52 52) 56) u64 64),(R (R u56 (R (R Z2903 u40 40) u52 52) 56) u64 64)⟩,⟨(R (R (R Z4002 u12 12) u76 76) u100 100),(R Z7763 u28 28),(R (R (R Z4002 u12 12) u76 76) u100 100),(R (R (R Z4002 u12 12) u76 76) u100 100)⟩⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R Z5107 u84 84),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R u104 Z1962 104),(R (R Z6023 u52 52) u68 68),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z3231,Z7219,Z3231,Z3231⟩,(R Z4260 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4371,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z968 u84 84),(R Z5166 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R u104 (R Z2077 u100 100) 104) u120 120),(R Z6734 u68 68),(R (R u104 (R Z2077 u100 100) 104) u120 120),(R (R u104 (R Z2077 u100 100) 104) u120 120)⟩,⟨Z3355,(R Z7270 u52 52),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4763 u12 12) u76 76) u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1235,(R Z5285 u86 86),Z1235,Z1235⟩,⟨Z2407,(R (R Z6861 u52 52) u68 68),Z2407,Z2407⟩,⟨Z3595,(R Z7484 u52 52),Z3595,Z3595⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4851 u12 12) u76 76),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u126 Z1542 126),Z5424,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2648,Z6978,Z2648,Z2648⟩,⟨Z3832,(R Z7632 u52 52),Z3832,Z3832⟩⟩,⟨⟨(R u71 Z749 71),Z5004,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1744,(R (R Z5675 u100 100) u107 107),Z1744,Z1744⟩,⟨(R u62 (R u57 Z2972 57) 62),(R (R Z7130 u28 28) u99 99),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,⟨(R Z4059 u90 90),(R (R Z7830 u52 52) u99 99),(R Z4059 u90 90),(R Z4059 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4528,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1070 u86 86),(R (R Z5202 u86 86) u90 90),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u106 Z2177 106),(R (R Z6757 u68 68) u99 99),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3422,(R Z7305 u52 52),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4784 u12 12) u76 76) u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1355,(R Z5320 u90 90),Z1355,Z1355⟩,⟨(R (R Z2475 u40 40) u64 64),(R Z6891 u28 28),(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3645,(R Z7515 u99 99),Z3645,Z3645⟩⟩,⟨⟨Z646,(R (R Z4887 u12 12) u76 76),Z646,Z646⟩,⟨Z1591,(R Z5473 u107 107),Z1591,Z1591⟩,⟨(R u117 Z2755 117),(R Z7019 u99 99),(R u117 Z2755 117),(R u117 Z2755 117)⟩,⟨Z3877,Z7699,Z3877,Z3877⟩⟩,⟨⟨(R Z806 u76 76),(R (R Z5060 u84 84) u86 86),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1822,(R Z5790 u107 107),Z1822,Z1822⟩,⟨(R (R Z3092 u52 52) u64 64),Z7175,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩,(R (R Z4154 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4644,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1139 7),(R Z5228 u86 86),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2248,(R (R Z6791 u52 52) u68 68),Z2248,Z2248⟩,⟨Z3498,(R Z7346 u99 99),Z3498,Z3498⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z4805 u12 12) u76 76),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1388,(R (R (R Z5354 u90 90) u100 100) u107 107),Z1388,Z1388⟩,⟨(R u121 Z2541 121),Z6911,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3727,(R Z7549 u99 99),Z3727,Z3727⟩⟩,⟨⟨Z679,(R (R Z4921 u86 86) u90 90),Z679,Z679⟩,⟨Z1639,Z5534,Z1639,Z1639⟩,⟨(R u126 (R u117 Z2806 117) 126),Z7050,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩,⟨(R (R (R Z3980 u12 12) u76 76) u84 84),(R (R Z7739 u28 28) u52 52),(R (R (R Z3980 u12 12) u76 76) u84 84),(R (R (R Z3980 u12 12) u76 76) u84 84)⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5080 u84 84) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1919,(R Z5827 u127 127),Z1919,Z1919⟩,⟨(R Z3123 u122 122),Z7199,(R Z3123 u122 122),(R Z3123 u122 122)⟩,(R (R Z4208 u86 86) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4743 u12 12) u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1175 71),(R (R Z5252 u86 86) u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2334,(R (R Z6822 u68 68) u99 99),Z2334,Z2334⟩,⟨Z3545,(R Z7437 u99 99),Z3545,Z3545⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4829 u12 12) u76 76) u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1470 u30 30),(R Z5391 u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2598,Z6938,Z2598,Z2598⟩,⟨Z3776,(R (R Z7590 u28 28) u99 99),Z3776,Z3776⟩⟩,⟨⟨(R u7 Z713 7),(R Z4944 u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1659,Z5602,Z1659,Z1659⟩,⟨(R u57 Z2941 57),Z7079,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R (R Z4007 u12 12) u76 76),(R Z7769 u99 99),(R (R Z4007 u12 12) u76 76),(R (R Z4007 u12 12) u76 76)⟩⟩,⟨⟨Z917,(R (R Z5118 u84 84) u107 107),Z917,Z917⟩,⟨(R Z1975 u110 110),(R Z6409 u28 28),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R Z3235 u64 64),(R Z7238 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩,(R (R Z4278 u90 90) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4307 u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z928,(R Z5125 u84 84),Z928,Z928⟩,⟨(R u7 Z1995 7),(R Z6714 u68 68),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3317,(R Z7249 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z268,(R (R (R (R Z4751 u12 12) u76 76) u84 84) u86 86),Z268,Z268⟩,⟨(R u56 Z1195 56),(R Z5260 u86 86),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R (R Z2345 u110 110) u125 125),(R (R Z6837 u52 52) u68 68),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3564,(R Z7449 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u106 Z473 106),(R (R Z4836 u12 12) u76 76),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1478,(R Z5401 u90 90),Z1478,Z1478⟩,⟨(R Z2611 u122 122),(R Z6949 u28 28),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3784,(R Z7596 u28 28),Z3784,Z3784⟩⟩,⟨⟨(R u7 Z722 7),Z4955,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1675 1),(R Z5642 u127 127),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u57 Z2947 57),(R Z7097 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R (R Z4019 u12 12) u76 76),(R (R Z7780 u52 52) u99 99),(R (R Z4019 u12 12) u76 76),(R (R Z4019 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4434 u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z982,(R (R Z5177 u84 84) u127 127),Z982,Z982⟩,⟨(R (R u104 (R Z2082 u100 100) 104) u120 120),(R (R Z6741 u68 68) u99 99),(R (R u104 (R Z2082 u100 100) 104) u120 120),(R (R u104 (R Z2082 u100 100) 104) u120 120)⟩,⟨Z3375,Z7287,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4770 u12 12) u76 76) u86 86),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 Z1274 121),(R Z5293 u86 86),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2429,(R Z6878 u68 68),Z2429,Z2429⟩,⟨Z3613,(R Z7494 u99 99),Z3613,Z3613⟩⟩,⟨⟨Z609,(R (R (R Z4870 u12 12) u76 76) u107 107),Z609,Z609⟩,⟨Z1560,(R Z5442 u127 127),Z1560,Z1560⟩,⟨(R Z2662 u99 99),(R Z6985 u99 99),(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3860,(R Z7646 u28 28),Z3860,Z3860⟩⟩,⟨⟨Z774,(R Z5023 u107 107),Z774,Z774⟩,⟨(R u106 Z1758 106),(R Z5688 u100 100),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u57 Z3022 57),(R Z7152 u99 99),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4123 u84 84) u86 86)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4595 u107 107),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1088,(R Z5211 u86 86),Z1088,Z1088⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),(R Z6764 u68 68),(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,⟨Z3430,Z7316,Z3430,Z3430⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R (R Z4790 u12 12) u76 76) u90 90) u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1369,(R Z5332 u90 90),Z1369,Z1369⟩,⟨(R u104 Z2489 104),Z6897,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3658,(R (R Z7524 u28 28) u99 99),Z3658,Z3658⟩⟩,⟨⟨Z652,(R (R Z4896 u12 12) u76 76),Z652,Z652⟩,⟨(R Z1604 u127 127),Z5483,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z7034 u52 52),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩,⟨Z3882,Z7708,Z3882,Z3882⟩⟩,⟨⟨Z811,(R (R Z5066 u84 84) u86 86),Z811,Z811⟩,⟨(R (R Z1844 u40 40) u52 52),(R Z5797 u107 107),(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨Z3105,(R Z7181 u99 99),Z3105,Z3105⟩,(R Z4182 u84 84)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4687,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u7 Z1148 7),(R Z5236 u86 86),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2266 u12 12) u42 42),(R Z6798 u68 68),(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨Z3506,(R (R Z7381 u52 52) u99 99),Z3506,Z3506⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4813 u12 12) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1393,(R (R (R Z5362 u90 90) u100 100) u127 127),Z1393,Z1393⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6920,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3737,(R Z7562 u52 52),Z3737,Z3737⟩⟩,⟨⟨Z689,(R Z4926 u86 86),Z689,Z689⟩,⟨Z1646,Z5564,Z1646,Z1646⟩,⟨(R u56 Z2833 56),Z7060,(R u56 Z2833 56),(R u56 Z2833 56)⟩,⟨(R (R Z3990 u12 12) u76 76),(R (R Z7746 u28 28) u52 52),(R (R Z3990 u12 12) u76 76),(R (R Z3990 u12 12) u76 76)⟩⟩,⟨⟨Z864,(R Z5089 u84 84),Z864,Z864⟩,⟨Z1949,(R Z5846 u127 127),Z1949,Z1949⟩,⟨(R u62 Z3189 62),Z7207,(R u62 Z3189 62),(R u62 Z3189 62)⟩,(R Z4227 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4339,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z943,(R Z5140 u84 84),Z943,Z943⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z6719 u68 68),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨Z3326,(R (R Z7255 u28 28) u52 52),Z3326,Z3326⟩⟩,⟨⟨Z288,(R (R (R Z4755 u12 12) u76 76) u84 84),Z288,Z288⟩,⟨Z1203,(R Z5266 u86 86),Z1203,Z1203⟩,⟨(R u62 Z2358 62),(R (R Z6842 u28 28) u68 68),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3572,Z7464,Z3572,Z3572⟩⟩,⟨⟨Z512,(R (R (R Z4841 u12 12) u76 76) u100 100),Z512,Z512⟩,⟨(R Z1495 u125 125),(R (R Z5407 u90 90) u127 127),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2634 u52 52),(R Z6961 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3823,Z7609,Z3823,Z3823⟩⟩,⟨⟨(R u71 Z736 71),Z4971,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1703 65),(R Z5656 u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2957 121),(R Z7105 u52 52),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R (R Z4030 u12 12) u76 76),(R (R Z7801 u52 52) u99 99),(R (R Z4030 u12 12) u76 76),(R (R Z4030 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4463,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1023,(R (R Z5186 u84 84) u127 127),Z1023,Z1023⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6748 u68 68),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3384,Z7294,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R (R Z4775 u12 12) u76 76) u86 86) u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1280 121),(R Z5301 u86 86),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2450 u107 107) u127 127),Z6884,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3618,Z7503,Z3618,Z3618⟩⟩,⟨⟨Z628,(R (R Z4876 u12 12) u76 76),Z628,Z628⟩,⟨Z1578,(R (R Z5453 u100 100) u127 127),Z1578,Z1578⟩,⟨Z2694,(R (R Z6994 u28 28) u99 99),Z2694,Z2694⟩,⟨Z3864,(R (R Z7690 u28 28) u99 99),Z3864,Z3864⟩⟩,⟨⟨Z787,Z5036,Z787,Z787⟩,⟨Z1771,Z5726,Z1771,Z1771⟩,⟨(R u57 Z3032 57),Z7160,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4135 u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4618 u107 107) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1100 u30 30),(R Z5217 u86 86),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2204,(R Z6770 u68 68),Z2204,Z2204⟩,⟨Z3446,Z7328,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4794 u12 12) u76 76) u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1376,(R Z5341 u90 90),Z1376,Z1376⟩,⟨Z2499,Z6902,Z2499,Z2499⟩,⟨Z3670,(R Z7532 u99 99),Z3670,Z3670⟩⟩,⟨⟨Z657,(R Z4906 u84 84),Z657,Z657⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5493 u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u62 (R u56 Z2783 56) 62),Z7039,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,⟨Z3886,(R (R Z7716 u52 52) u99 99),Z3886,Z3886⟩⟩,⟨⟨(R u1 Z825 1),(R (R (R Z5072 u84 84) u86 86) u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1895 u53 53),(R (R Z5810 u107 107) u127 127),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨Z3115,Z7189,Z3115,Z3115⟩,(R (R Z4191 u86 86) u90 90)⟩⟩,⟨⟨⟨Z194,(R (R (R Z4734 u12 12) u76 76) u86 86),Z194,Z194⟩,⟨(R u71 Z1163 71),(R Z5241 u86 86),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2310,(R Z6807 u68 68),Z2310,Z2310⟩,⟨Z3519,(R Z7409 u52 52),Z3519,Z3519⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4818 u12 12) u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5368 u90 90),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R Z2582 u52 52),Z6926,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3754,(R Z7568 u28 28),Z3754,Z3754⟩⟩,⟨⟨(R Z701 u110 110),(R Z4932 u86 86),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1652,(R Z5576 u127 127),Z1652,Z1652⟩,⟨(R (R Z2876 u120 120) u127 127),Z7065,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,⟨(R (R Z3996 u12 12) u76 76),(R (R Z7753 u28 28) u99 99),(R (R Z3996 u12 12) u76 76),(R (R Z3996 u12 12) u76 76)⟩⟩,⟨⟨Z882,(R Z5102 u84 84),Z882,Z882⟩,⟨(R u104 Z1954 104),(R Z6013 u68 68),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u126 Z3203 126),(R Z7213 u52 52),(R u126 Z3203 126),(R u126 Z3203 126)⟩,(R Z4255 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4347,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z964 u84 84),(R (R Z5158 u84 84) u107 107),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u71 Z2023 71),(R Z6731 u68 68),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3351,(R Z7265 u99 99),Z3351,Z3351⟩⟩,⟨⟨(R Z296 u86 86),(R (R (R Z4760 u12 12) u76 76) u84 84),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R (R Z1232 u86 86) u120 120),(R (R Z5279 u86 86) u107 107),(R (R Z1232 u86 86) u120 120),(R (R Z1232 u86 86) u120 120)⟩,⟨Z2401,(R (R Z6847 u28 28) u68 68),Z2401,Z2401⟩,⟨Z3591,(R (R Z7472 u52 52) u99 99),Z3591,Z3591⟩⟩,⟨⟨Z519,(R (R (R Z4847 u12 12) u76 76) u100 100),Z519,Z519⟩,⟨(R Z1499 u125 125),Z5420,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2643,Z6971,Z2643,Z2643⟩,⟨Z3828,Z7627,Z3828,Z3828⟩⟩,⟨⟨(R u71 Z745 71),Z4985,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1724,(R (R Z5672 u100 100) u107 107),Z1724,Z1724⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7124,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨(R (R Z4044 u12 12) u76 76),(R (R Z7821 u52 52) u99 99),(R (R Z4044 u12 12) u76 76),(R (R Z4044 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨Z35,Z4523,Z35,Z35⟩,⟨(R u117 Z1062 117),(R (R (R Z5199 u86 86) u90 90) u107 107),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u106 Z2164 106),(R Z6753 u68 68),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3390,Z7299,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4779 u12 12) u76 76) u86 86),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1312 u28 28),(R Z5316 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2454,Z6888,Z2454,Z2454⟩,⟨Z3641,(R Z7510 u52 52),Z3641,Z3641⟩⟩,⟨⟨Z635,(R (R (R Z4882 u12 12) u76 76) u127 127),Z635,Z635⟩,⟨Z1582,Z5458,Z1582,Z1582⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),(R Z7009 u99 99),(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩,⟨Z3874,(R (R Z7695 u28 28) u52 52),Z3874,Z3874⟩⟩,⟨⟨Z799,(R (R (R Z5057 u84 84) u86 86) u90 90),Z799,Z799⟩,⟨Z1790,Z5736,Z1790,Z1790⟩,⟨(R u121 Z3059 121),(R Z7170 u52 52),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R (R Z4142 u84 84) u100 100)⟩⟩,⟨⟨⟨Z88,Z4627,Z88,Z88⟩,⟨(R u7 Z1132 7),(R Z5224 u86 86),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2212,(R (R Z6783 u28 28) u68 68),Z2212,Z2212⟩,⟨Z3470,Z7337,Z3470,Z3470⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4800 u12 12) u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1384,(R Z5347 u90 90),Z1384,Z1384⟩,⟨(R u57 Z2509 57),(R Z6907 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3679,(R Z7544 u52 52),Z3679,Z3679⟩⟩,⟨⟨Z667,(R Z4914 u84 84),Z667,Z667⟩,⟨Z1634,(R Z5512 u107 107),Z1634,Z1634⟩,⟨(R u62 Z2790 62),Z7045,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨(R (R Z3976 u12 12) u76 76),(R (R Z7734 u28 28) u99 99),(R (R Z3976 u12 12) u76 76),(R (R Z3976 u12 12) u76 76)⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5076 u84 84) u90 90) u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u117 Z1905 117),Z5821,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R Z3119 u122 122),Z7194,(R Z3119 u122 122),(R Z3119 u122 122)⟩,(R Z4202 u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4738 u12 12) u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1171 71),(R (R Z5247 u86 86) u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2320,(R Z6814 u68 68),Z2320,Z2320⟩,⟨Z3530,Z7419,Z3530,Z3530⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4824 u12 12) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1447,(R (R Z5384 u90 90) u107 107),Z1447,Z1447⟩,⟨Z2589,Z6933,Z2589,Z2589⟩,⟨Z3762,(R Z7586 u52 52),Z3762,Z3762⟩⟩,⟨⟨Z705,(R Z4939 u90 90),Z705,Z705⟩,⟨Z1656,(R Z5592 u100 100),Z1656,Z1656⟩,⟨(R (R u56 (R (R Z2904 u40 40) u52 52) 56) u64 64),Z7074,(R (R u56 (R (R Z2904 u40 40) u52 52) 56) u64 64),(R (R u56 (R (R Z2904 u40 40) u52 52) 56) u64 64)⟩,⟨(R (R (R Z4003 u12 12) u76 76) u100 100),(R (R Z7764 u28 28) u52 52),(R (R (R Z4003 u12 12) u76 76) u100 100),(R (R (R Z4003 u12 12) u76 76) u100 100)⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5108 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u104 Z1963 104),Z6029,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R Z3232 u64 64),(R Z7220 u99 99),(R Z3232 u64 64),(R Z3232 u64 64)⟩,(R Z4263 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4392,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z969,(R Z5170 u84 84),Z969,Z969⟩,⟨(R u104 (R Z2078 u100 100) 104),(R Z6735 u68 68),(R u104 (R Z2078 u100 100) 104),(R u104 (R Z2078 u100 100) 104)⟩,⟨Z3357,(R Z7272 u99 99),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R Z4766 u12 12) u76 76) u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u57 Z1239 57),(R Z5286 u86 86),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2413,(R (R Z6865 u68 68) u99 99),Z2413,Z2413⟩,⟨Z3596,(R Z7486 u52 52),Z3596,Z3596⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z4853 u12 12) u76 76),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z5431 u100 100),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨Z2652,Z6979,Z2652,Z2652⟩,⟨Z3833,(R Z7633 u28 28),Z3833,Z3833⟩⟩,⟨⟨(R u71 Z751 71),Z5005,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u106 Z1746 106),(R (R Z5678 u100 100) u107 107),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z3018,(R (R Z7135 u28 28) u52 52),Z3018,Z3018⟩,⟨Z4071,Z7837,Z4071,Z4071⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4531,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1077,(R (R Z5206 u86 86) u90 90),Z1077,Z1077⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),(R Z6758 u68 68),(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,⟨Z3424,Z7308,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4785 u12 12) u76 76) u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1358,(R Z5322 u90 90),Z1358,Z1358⟩,⟨(R (R Z2478 u40 40) u64 64),Z6892,(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,⟨Z3647,Z7516,Z3647,Z3647⟩⟩,⟨⟨Z647,(R (R (R Z4888 u12 12) u76 76) u127 127),Z647,Z647⟩,⟨Z1600,(R Z5476 u107 107),Z1600,Z1600⟩,⟨(R u117 Z2761 117),(R (R Z7020 u52 52) u99 99),(R u117 Z2761 117),(R u117 Z2761 117)⟩,⟨Z3878,Z7701,Z3878,Z3878⟩⟩,⟨⟨(R Z807 u76 76),(R (R (R Z5061 u84 84) u86 86) u100 100),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1827,(R Z5791 u107 107),Z1827,Z1827⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z7176,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,(R (R Z4155 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4647 u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1141 7),(R Z5229 u86 86),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2250,(R Z6794 u68 68),Z2250,Z2250⟩,⟨Z3500,Z7349,Z3500,Z3500⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4806 u12 12) u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1389,(R (R Z5355 u90 90) u100 100),Z1389,Z1389⟩,⟨(R u121 Z2542 121),Z6913,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3729,(R (R Z7550 u52 52) u99 99),Z3729,Z3729⟩⟩,⟨⟨Z680,(R Z4922 u86 86),Z680,Z680⟩,⟨Z1640,Z5536,Z1640,Z1640⟩,⟨(R u126 Z2815 126),(R Z7051 u52 52),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨(R (R (R Z3982 u12 12) u76 76) u86 86),(R (R Z7741 u28 28) u99 99),(R (R (R Z3982 u12 12) u76 76) u86 86),(R (R (R Z3982 u12 12) u76 76) u86 86)⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5081 u84 84) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1924,(R Z5831 u127 127),Z1924,Z1924⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7200 u52 52),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,(R Z4211 u86 86)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4745 u12 12) u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1182,(R (R Z5253 u86 86) u100 100),Z1182,Z1182⟩,⟨Z2336,(R (R Z6829 u28 28) u68 68),Z2336,Z2336⟩,⟨Z3546,Z7440,Z3546,Z3546⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4830 u12 12) u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1471 u30 30),(R Z5392 u90 90),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2599,(R Z6939 u99 99),Z2599,Z2599⟩,⟨Z3778,(R Z7591 u28 28),Z3778,Z3778⟩⟩,⟨⟨(R u7 Z714 7),(R Z4945 u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1663 1),(R (R Z5624 u107 107) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2942 57),Z7082,(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨(R (R (R Z4014 u12 12) u76 76) u107 107),Z7772,(R (R (R Z4014 u12 12) u76 76) u107 107),(R (R (R Z4014 u12 12) u76 76) u107 107)⟩⟩,⟨⟨Z918,(R Z5119 u84 84),Z918,Z918⟩,⟨Z1977,(R Z6411 u28 28),Z1977,Z1977⟩,⟨(R u126 Z3302 126),Z7240,(R u126 Z3302 126),(R u126 Z3302 126)⟩,(R (R Z4279 u90 90) u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29904 ok29904)
