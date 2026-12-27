import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s12176 : Store4 := (node (node (node (node (node (lf 188423) (lf 2039929) (lf 17046683720) (lf 188423)) (node (lf 11437512784544503578646) (lf 3473755) (lf 1035951066443415624) (lf 11437512784544503578646)) (node (lf 1098999269854716114) (lf 116553870278680) (lf 111063023042572) (lf 1098999269854716114)) (node (lf 15101305049) (lf 11543429164) (lf 101166210383910) (lf 15101305049))) (node (node (lf 1278107) (lf 1711434936395595868) (lf 125358956118106) (lf 1278107)) (node (lf 35738356244535) (lf 3457383) (lf 1117019159478976598) (lf 35738356244535)) (node (lf 53332287332425) (lf 10469457948) (lf 91264834125844) (lf 53332287332425)) (node (lf 1892519) (lf 8412670155297269645356) (lf 118753162035268) (lf 1892519))) (node (node (lf 53328528777241) (lf 3522841) (lf 139653412798566) (lf 53328528777241)) (node (lf 5704851525) (lf 3391869) (lf 2416082956) (lf 5704851525)) (node (lf 1794139) (lf 8043735265026314502172) (lf 4563795990) (lf 1794139)) (node (lf 2089191) (lf 125356540198966) (lf 2089191) (lf 2089191))) (node (node (lf 15704883371) (lf 3506497) (lf 8634103152771341254720) (lf 15704883371)) (node (lf 15705260235) (lf 11543085080) (lf 84667764260876) (lf 15705260235)) (node (lf 761885) (lf 14227767336) (lf 12348604448) (lf 761885)) (node (lf 2040053) (lf 116561118134336) (lf 2040053) (lf 2040053)))) (node (node (node (lf 9961593105864873558022) (lf 206716307144792) (lf 125358553464916) (lf 9961593105864873558022)) (node (lf 1107989974220161190) (lf 3440993) (lf 1117018059967332424) (lf 1107989974220161190)) (node (lf 12618104419557713788950) (lf 136347495497752) (lf 84666958954516) (lf 12618104419557713788950)) (node (lf 7181492323) (lf 126455380754476) (lf 972868784883367974) (lf 7181492323))) (node (node (lf 1286173) (lf 137455329837244) (lf 139652607492186) (lf 1286173)) (node (lf 140200686117047) (lf 3457387) (lf 9150639022727563657306) (lf 140200686117047)) (node (lf 48933972287513) (lf 10469687324) (lf 12348604436) (lf 48933972287513)) (node (lf 16644882660) (lf 8634103141776224976940) (lf 16644882660) (lf 16644882660))) (node (node (lf 56628540153895) (lf 3457321) (lf 1026920777310076982) (lf 56628540153895)) (node (lf 56630687899719) (lf 3506557) (lf 12348194828) (lf 56630687899719)) (node (lf 14698569883) (lf 9371900838335818137628) (lf 118759604551702) (lf 14698569883)) (node (lf 974931) (lf 12885426234) (lf 974931) (lf 974931))) (node (node (lf 26941055131661) (lf 3457353) (lf 1026937269984591944) (lf 26941055131661)) (node (lf 5033730061) (lf 12885426200) (lf 4563664908) (lf 5033730061)) (node (lf 15101305045) (lf 15301640232) (lf 101166478606372) (lf 15101305045)) (node (lf 8121147495) (lf 125357211287616) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 48929945346069) (lf 1007723) (lf 139652204838996) (lf 48929945346069)) (node (lf 136352328261814) (lf 3391845) (lf 1008922871206690900) (lf 136352328261814)) (node (lf 66526426882133) (lf 136347495612440) (lf 12348293140) (lf 66526426882133)) (node (lf 13134604257418382426148) (lf 94562832302124) (lf 118753161953328) (lf 13134604257418382426148))) (node (node (lf 18143888187405) (lf 1720444884832141374) (lf 136354475212896) (lf 18143888187405)) (node (lf 175926223028256) (lf 3408249) (lf 7851999244) (lf 175926223028256)) (node (lf 66526963769369) (lf 126454307012636) (lf 111056043720724) (lf 66526963769369)) (node (lf 7315742821) (lf 9371999926323713490988) (lf 7315742821) (lf 7315742821))) (node (node (lf 15436529831) (lf 3178801) (lf 8486511180285328752694) (lf 15436529831)) (node (lf 48933703852103) (lf 3441023) (lf 5368872972) (lf 48933703852103)) (node (lf 6241869909) (lf 8634085118581622439964) (lf 84666959003674) (lf 6241869909)) (node (lf 2023603) (lf 14630469690) (lf 2023603) (lf 2023603))) (node (node (lf 11068532859376786292748) (lf 3473749) (lf 123151745466440) (lf 11068532859376786292748)) (node (lf 5839167571) (lf 14630469656) (lf 12348325900) (lf 5839167571)) (node (lf 1835226) (lf 116553870278696) (lf 12348588068) (lf 1835226)) (node (lf 8523800663) (lf 14227767368) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1261056276323049494) (lf 2056427) (lf 15435874390) (lf 1261056276323049494)) (node (lf 12953559213) (lf 3539301) (lf 9150593983432754987092) (lf 12953559213)) (node (lf 53332287348761) (lf 954848888546983964) (lf 118753161642004) (lf 53332287348761)) (node (lf 1892455) (lf 8412580083304722071596) (lf 12348686404) (lf 1892455))) (node (node (lf 120958896808090) (lf 3383707) (lf 136354743648356) (lf 120958896808090)) (node (lf 12953567420) (lf 3506553) (lf 138003205521430) (lf 12953567420)) (node (lf 15034163412) (lf 954848888547131420) (lf 93461307228182) (lf 15034163412)) (node (lf 7315693613) (lf 116560447045686) (lf 7315693613) (lf 7315693613))) (node (node (lf 162730942472228) (lf 3522871) (lf 1053967664244621370) (lf 162730942472228)) (node (lf 1477229061658452038) (lf 4832165899) (lf 118753161560076) (lf 1477229061658452038)) (node (lf 794717) (lf 12214255656) (lf 7969903251635556663322) (lf 794717)) (node (lf 1859763) (lf 15704342586) (lf 1859763) (lf 1859763))) (node (node (lf 35737416605737) (lf 3424599) (lf 136347495612488) (lf 35737416605737)) (node (lf 1744981) (lf 15704342552) (lf 972870983906312204) (lf 1744981)) (node (lf 1843297) (lf 11543199788) (lf 5369282596) (lf 1843297)) (node (lf 7986667575) (lf 15301640264) (lf 7986667575) (lf 7986667575))))) (node (node (node (node (lf 581639) (lf 1693419988264583256) (lf 14227783764) (lf 581639)) (node (lf 11437512780695877238806) (lf 3490139) (lf 1053965465221333064) (lf 11437512780695877238806)) (node (lf 134155184283858) (lf 5771952152) (lf 12348686348) (lf 134155184283858)) (node (lf 15101296856) (lf 119858310889516) (lf 101166210482214) (lf 15101296856))) (node (node (lf 14631010459) (lf 2007261) (lf 126458467762266) (lf 14631010459)) (node (lf 69823350956091) (lf 3359083) (lf 1144040757645852758) (lf 69823350956091)) (node (lf 66526963769429) (lf 105563585773596) (lf 972868784883023892) (lf 66526963769429)) (node (lf 1892581) (lf 9150539918246993887276) (lf 118753162035270) (lf 1892581))) (node (node (lf 53330676293661) (lf 3522845) (lf 136355146301546) (lf 53330676293661)) (node (lf 6778593349) (lf 3416479) (lf 91262015406092) (lf 6778593349)) (node (lf 12765696388745191374922) (lf 8265096193911231774748) (lf 5369102358) (lf 12765696388745191374922)) (node (lf 17047568614) (lf 126456051843126) (lf 17047568614) (lf 17047568614))) (node (node (lf 1917099) (lf 3522881) (lf 116554004594760) (lf 1917099)) (node (lf 5436432453) (lf 1035922479140667416) (lf 972862187813158924) (lf 5436432453)) (node (lf 15101305051) (lf 704552) (lf 12348686368) (lf 15101305051)) (node (lf 2007269) (lf 12885606464) (lf 2007269) (lf 2007269)))) (node (node (node (lf 46731190542357) (lf 16711884985) (lf 126458065109076) (lf 46731190542357)) (node (lf 136902151184567) (lf 3490145) (lf 1053968763756265544) (lf 136902151184567)) (node (lf 1777753) (lf 116554004594712) (lf 84667093172244) (lf 1777753)) (node (lf 15772459235) (lf 128654404042796) (lf 101166478655530) (lf 15772459235))) (node (node (lf 18143888236565) (lf 2089087) (lf 125359358771296) (lf 18143888236565)) (node (lf 17047224511) (lf 3482023) (lf 9371981940512506298464) (lf 17047224511)) (node (lf 66526426865689) (lf 119857237147676) (lf 12348686356) (lf 66526426865689)) (node (lf 13355992207901063921738) (lf 9150611975841031946284) (lf 13355992207901063921738) (lf 13355992207901063921738))) (node (node (lf 1884327) (lf 3522857) (lf 8265096208204882935862) (lf 1884327)) (node (lf 98531217785703672605851654) (lf 3359103) (lf 4563566604) (lf 98531217785703672605851654)) (node (lf 14698504347) (lf 1116978477548617756) (lf 118753161936918) (lf 14698504347)) (node (lf 1007715) (lf 589882) (lf 1007715) (lf 1007715))) (node (node (lf 24741897609229) (lf 3490121) (lf 1053958868151468104) (lf 24741897609229)) (node (lf 5436383245) (lf 589848) (lf 4697882636) (lf 5436383245)) (node (lf 15101304989) (lf 15435874344) (lf 972870983906312228) (lf 15101304989)) (node (lf 8121147479) (lf 126456722931776) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 48930482233367) (lf 1007707) (lf 14630469718) (lf 48930482233367)) (node (lf 16644571321) (lf 3424613) (lf 1053958868151484500) (lf 16644571321)) (node (lf 48934106603545) (lf 1053965465221333016) (lf 4563664916) (lf 48934106603545)) (node (lf 107598678076771388835266596) (lf 94563771826220) (lf 118753162035248) (lf 107598678076771388835266596))) (node (node (lf 10478164982626875818004) (lf 2089151) (lf 139653010145376) (lf 10478164982626875818004)) (node (lf 175926222913568) (lf 3424633) (lf 16441966612) (lf 175926222913568)) (node (lf 66526426767385) (lf 128653330300956) (lf 909811792090447894) (lf 66526426767385)) (node (lf 893035) (lf 12214288438) (lf 893035) (lf 893035))) (node (node (lf 26940786663461) (lf 3359031) (lf 125351037042746) (lf 26940786663461)) (node (lf 48933703852101) (lf 3473791) (lf 118753161543692) (lf 48933703852101)) (node (lf 761947) (lf 9150593952646429409308) (lf 84667093221402) (lf 761947)) (node (lf 2056419) (lf 15033172026) (lf 2056419) (lf 2056419))) (node (node (lf 1417386) (lf 3490133) (lf 125351037157448) (lf 1417386)) (node (lf 6107603027) (lf 15033171992) (lf 118753161674764) (lf 6107603027)) (node (lf 17047486682) (lf 125351037042728) (lf 4698177572) (lf 17047486682)) (node (lf 8523800631) (lf 704584) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1261056276323049492) (lf 2056411) (lf 15704342614) (lf 1261056276323049492)) (node (lf 12953559197) (lf 3359079) (lf 9150611997831264501844) (lf 12953559197)) (node (lf 66526426882121) (lf 1008892084880736284) (lf 4563697684) (lf 66526426882121)) (node (lf 1612353544697692230) (lf 8633941012189639344172) (lf 118759604551748) (lf 1612353544697692230))) (node (node (lf 14765490333) (lf 3162383) (lf 139653278580836) (lf 14765490333)) (node (lf 12953567416) (lf 3539321) (lf 12349038624) (lf 12953567416)) (node (lf 136354476007636) (lf 7822284264148849655836) (lf 111055640756246) (lf 136354476007636)) (node (lf 892973) (lf 12214517814) (lf 892973) (lf 892973))) (node (node (lf 58827831877675) (lf 3391803) (lf 1144040757645852730) (lf 58827831877675)) (node (lf 7181393995) (lf 10469212184) (lf 101165404733452) (lf 7181393995)) (node (lf 6510321693) (lf 475176) (lf 4563796000) (lf 6510321693)) (node (lf 991349) (lf 16643981370) (lf 991349) (lf 991349))) (node (node (lf 1369121227842879528) (lf 3490135) (lf 1026940568519524424) (lf 1369121227842879528)) (node (lf 102762974726248130400632900) (lf 16643981336) (lf 12348424204) (lf 102762974726248130400632900)) (node (lf 1585320401323098192) (lf 105564659515436) (lf 118753161953316) (lf 1585320401323098192)) (node (lf 17114800375) (lf 15435874376) (lf 17114800375) (lf 17114800375))))) (node (node (node (node (lf 352267) (lf 206716307161204) (lf 119860995244116) (lf 352267)) (node (lf 855785096552530086) (lf 3539291) (lf 1117015860944044104) (lf 855785096552530086)) (node (lf 134155184308437) (lf 123151745351704) (lf 118753161560084) (lf 134155184308437)) (node (lf 6913040483) (lf 123156845821996) (lf 972868784883269670) (lf 6913040483))) (node (node (lf 14631010459) (lf 2007229) (lf 128657491050586) (lf 14631010459)) (node (lf 69823350956087) (lf 3391851) (lf 1144050653250650198) (lf 69823350956087)) (node (lf 53332287332377) (lf 10469572636) (lf 118753161773076) (lf 53332287332377)) (node (lf 2040039) (lf 1035922479141011500) (lf 2040039) (lf 2040039))) (node (node (lf 53330676293657) (lf 3408169) (lf 139653681234026) (lf 53330676293657)) (node (lf 55531042054213) (lf 3441021) (lf 93461307097100) (lf 55531042054213)) (node (lf 12765696388745191374874) (lf 8634031075386093895708) (lf 118753161773078) (lf 12765696388745191374874)) (node (lf 1007735) (lf 136351656640566) (lf 1007735) (lf 1007735))) (node (node (lf 1417261) (lf 3547567) (lf 981901273039798344) (lf 1417261)) (node (lf 5436432397) (lf 12214255640) (lf 3221487628) (lf 5436432397)) (node (lf 14832853205) (lf 14630469672) (lf 118753161953312) (lf 14832853205)) (node (lf 2007253) (lf 119859653066816) (lf 2007253) (lf 2007253)))) (node (node (node (lf 47832447000599) (lf 1121531563521802424) (lf 128657088397396) (lf 47832447000599)) (node (lf 12886417590) (lf 3514795) (lf 1144040757645852744) (lf 12886417590)) (node (lf 53332287348821) (lf 1117009263874179096) (lf 84667764260884) (lf 53332287348821)) (node (lf 1876069) (lf 136350985551916) (lf 972870983906361386) (lf 1876069))) (node (node (lf 18143888236557) (lf 210015244730486) (lf 126458870415456) (lf 18143888236557)) (node (lf 1581121) (lf 3252619) (lf 9372063008604333998182) (lf 1581121)) (node (lf 66526963769417) (lf 123155772080156) (lf 111055641018388) (lf 66526963769417)) (node (lf 13355992207901063921706) (lf 9371972904725949218860) (lf 13355992207901063921706) (lf 13355992207901063921706))) (node (node (lf 15436529831) (lf 3391789) (lf 8486457137089800208438) (lf 15436529831)) (node (lf 44535120453701) (lf 3383707) (lf 4697784332) (lf 44535120453701)) (node (lf 9224362949183415074970) (lf 8265123215508996046876) (lf 118753161953302) (lf 9224362949183415074970)) (node (lf 1007699) (lf 14227767354) (lf 1007699) (lf 1007699))) (node (node (lf 26941055082509) (lf 3391829) (lf 1117009263874179144) (lf 26941055082509)) (node (lf 5436465223) (lf 14227767320) (lf 5368971276) (lf 5436465223)) (node (lf 14832803997) (lf 16643981352) (lf 12348424228) (lf 14832803997)) (node (lf 8121147447) (lf 136352327729216) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 48930482233365) (lf 1007675) (lf 15033172054) (lf 48930482233365)) (node (lf 11585104751532957909034) (lf 3457381) (lf 1117009263874195540) (lf 11585104751532957909034)) (node (lf 53332287348809) (lf 774704900767809564) (lf 4697882644) (lf 53332287348809)) (node (lf 13134604257418382180388) (lf 1035922479140782124) (lf 12348604484) (lf 13134604257418382180388))) (node (node (lf 12617752730) (lf 3449251) (lf 126459138850916) (lf 12617752730)) (node (lf 106115624304824) (lf 3449251) (lf 118755510910996) (lf 106115624304824)) (node (lf 136904298930389) (lf 136349911810076) (lf 91262015504406) (lf 136904298930389)) (node (lf 7315742765) (lf 105565330604086) (lf 7315742765) (lf 7315742765))) (node (node (lf 162730472685604) (lf 3408183) (lf 1026937269984591930) (lf 162730472685604)) (node (lf 12101460473106039095364) (lf 3506559) (lf 91262015422476) (lf 12101460473106039095364)) (node (lf 6241869853) (lf 11543085096) (lf 84667764310042) (lf 6241869853)) (node (lf 2056403) (lf 15301640250) (lf 2056403) (lf 2056403))) (node (node (lf 1540269) (lf 3539285) (lf 126450683002952) (lf 1540269)) (node (lf 6107619411) (lf 15301640216) (lf 101166210138124) (lf 6107619411)) (node (lf 2080992) (lf 1026937269984591912) (lf 5369266212) (lf 2080992)) (node (lf 7986798679) (lf 14630469704) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1269787) (lf 1007725) (lf 16643981398) (lf 1269787)) (node (lf 12684992669) (lf 3408231) (lf 9150639019429028773972) (lf 12684992669)) (node (lf 48934106505241) (lf 94568469331996) (lf 118753161674772) (lf 48934106505241)) (node (lf 1612353544697692198) (lf 94563771940908) (lf 118759604551750) (lf 1612353544697692198))) (node (node (lf 2214846487) (lf 3244303) (lf 128658296356966) (lf 2214846487)) (node (lf 12953551032) (lf 3187075) (lf 1476558860) (lf 12953551032)) (node (lf 16644776148) (lf 8633941003393546321948) (lf 91264028819478) (lf 16644776148)) (node (lf 1925351) (lf 119858981978166) (lf 1925351) (lf 1925351))) (node (node (lf 1409195) (lf 3408193) (lf 1144050653250650170) (lf 1409195)) (node (lf 1786059) (lf 1053928081825431576) (lf 84666958954508) (lf 1786059)) (node (lf 761941) (lf 12885426216) (lf 5369102368) (lf 761941)) (node (lf 958565) (lf 17046683706) (lf 958565) (lf 958565))) (node (node (lf 3959873587) (lf 3359067) (lf 1053962166686400584) (lf 3959873587)) (node (lf 102762974726248130400632852) (lf 17046683672) (lf 118753161773068) (lf 102762974726248130400632852)) (node (lf 1585320401323098144) (lf 11543314476) (lf 118753162035236) (lf 1585320401323098144)) (node (lf 16712130743) (lf 15704342600) (lf 16712130743) (lf 16712130743))))) (node (node (node (node (lf 3020136461) (lf 1693419988264583256) (lf 123159530176596) (lf 3020136461)) (node (lf 1107989974287311014) (lf 3408225) (lf 1053967664244621384) (lf 1107989974287311014)) (node (lf 12618104419557713788998) (lf 125351037042712) (lf 101165404733460) (lf 12618104419557713788998)) (node (lf 7181475939) (lf 125355869110316) (lf 972868784883286054) (lf 7181475939))) (node (node (lf 1786011) (lf 1810621) (lf 136354072559706) (lf 1786011)) (node (lf 69823216705591) (lf 3441003) (lf 8634103167064992415834) (lf 69823216705591)) (node (lf 66526426865737) (lf 116558702215196) (lf 12348588052) (lf 66526426865737)) (node (lf 2040037) (lf 9150593961442522431532) (lf 2040037) (lf 2040037))) (node (node (lf 55528357437477) (lf 3424553) (lf 139654620758136) (lf 55528357437477)) (node (lf 6778691653) (lf 3473789) (lf 3221389324) (lf 6778691653)) (node (lf 14832853147) (lf 9150539909450900865052) (lf 12348686358) (lf 14832853147)) (node (lf 974947) (lf 139650191573046) (lf 974947) (lf 974947))) (node (node (lf 26941055131685) (lf 3227975) (lf 1008922871206674504) (lf 26941055131685)) (node (lf 7315480645) (lf 475160) (lf 12348293132) (lf 7315480645)) (node (lf 14832853149) (lf 15033172008) (lf 118753162035232) (lf 14832853149)) (node (lf 8523817079) (lf 123158187999296) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 18143619768341) (lf 1040507) (lf 136353669906516) (lf 18143619768341)) (node (lf 16644513974) (lf 3375461) (lf 1117021358502264904) (lf 16644513974)) (node (lf 48934106603593) (lf 123151745466392) (lf 972862187813158932) (lf 48934106603593)) (node (lf 13134604257418382426180) (lf 139649520484396) (lf 118753161936944) (lf 13134604257418382426180))) (node (node (lf 15944730714125) (lf 1720444884832141374) (lf 128657893703776) (lf 15944730714125)) (node (lf 175926223028272) (lf 3375481) (lf 9372063010803357253738) (lf 175926223028272)) (node (lf 53332287234073) (lf 125354795368476) (lf 5369266196) (lf 53332287234073)) (node (lf 15772246187) (lf 9150638997438796218412) (lf 15772246187) (lf 15772246187))) (node (node (lf 15436529831) (lf 3522861) (lf 1008906378532274230) (lf 15436529831)) (node (lf 48933166964805) (lf 3408255) (lf 111055640625164) (lf 48933166964805)) (node (lf 1810525) (lf 8412724189696705167388) (lf 101165404782618) (lf 1810525)) (node (lf 811091) (lf 704570) (lf 811091) (lf 811091))) (node (node (lf 11068532859376786292772) (lf 3424597) (lf 119852807929928) (lf 11068532859376786292772)) (node (lf 6510223433) (lf 704536) (lf 118753161641996) (lf 6510223433)) (node (lf 17114603739) (lf 17046683688) (lf 118753161773092) (lf 17114603739)) (node (lf 8523800679) (lf 139650862661696) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1261056275853262868) (lf 2089211) (lf 15301640278) (lf 1261056275853262868)) (node (lf 11585104751532957843482) (lf 3506533) (lf 8412697198885266473044) (lf 11585104751532957843482)) (node (lf 66526963769431) (lf 10469310492) (lf 5368971284) (lf 66526963769431)) (node (lf 16376439010) (lf 1053936877918699564) (lf 111063023042628) (lf 16376439010))) (node (node (lf 14765236378) (lf 3547567) (lf 128658162139236) (lf 14765236378)) (node (lf 106115624304824) (lf 3473785) (lf 16845832214) (lf 106115624304824)) (node (lf 136354476007636) (lf 139648446742556) (lf 118753161642006) (lf 136354476007636)) (node (lf 893029) (lf 12214403126) (lf 893029) (lf 893029))) (node (node (lf 162730942472230) (lf 3424567) (lf 1035944469373550650) (lf 162730942472230)) (node (lf 1477229061188665412) (lf 3539327) (lf 3221405708) (lf 1477229061188665412)) (node (lf 6510321749) (lf 1026915279751708712) (lf 972862187813208090) (lf 6510321749)) (node (lf 1859795) (lf 15435874362) (lf 1859795) (lf 1859795))) (node (node (lf 3288719399) (lf 3359063) (lf 128649974693960) (lf 3288719399)) (node (lf 14698586323) (lf 15435874328) (lf 101166478606348) (lf 14698586323)) (node (lf 2080986) (lf 100067101294636) (lf 118753161936932) (lf 2080986)) (node (lf 7986798647) (lf 15033172040) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 50031738724379) (lf 893021) (lf 17046683734) (lf 50031738724379)) (node (lf 1564735) (lf 3424615) (lf 1117015860944044118) (lf 1564735)) (node (lf 66526426882073) (lf 100066027552796) (lf 91264028819476) (lf 66526426882073)) (node (lf 13208400238163494748198) (lf 1053936877918814252) (lf 111063023091786) (lf 13208400238163494748198))) (node (node (lf 35736342732825) (lf 3424537) (lf 136354877866086) (lf 35736342732825)) (node (lf 4765294659) (lf 3375485) (lf 2147647500) (lf 4765294659)) (node (lf 16644833497) (lf 1008892084880998428) (lf 91264834125846) (lf 16644833497)) (node (lf 2089195) (lf 123157516910646) (lf 2089195) (lf 2089195))) (node (node (lf 15704883371) (lf 3440961) (lf 8634085138372831739968) (lf 15704883371)) (node (lf 1917131) (lf 327704) (lf 84667093172236) (lf 1917131)) (node (lf 6241820701) (lf 589864) (lf 118753161773088) (lf 6241820701)) (node (lf 958549) (lf 12885491776) (lf 958549) (lf 958549))) (node (node (lf 11437512784544503578662) (lf 3391835) (lf 1117012562409111624) (lf 11437512784544503578662)) (node (lf 102762974726248130400518164) (lf 1053947873035026456) (lf 12348588044) (lf 102762974726248130400518164)) (node (lf 12986944727638820388896) (lf 116559775957036) (lf 7969759143044550311974) (lf 12986944727638820388896)) (node (lf 17114783927) (lf 16643981384) (lf 17114783927) (lf 17114783927))))))
set_option maxRecDepth 524288 in
private def p12176 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x18ba098c131022e04b41814305860a047c0998470860b0c1408d830e876306cc0dd83b08bd304bc2f443af836606ec1d742d785ae1722336c2130cd9180e0dc860282f703bc0bd467b83d207ac25142c183b60b021ccc1b107310d4e0b0815906a50d3e0ac834e8637058418d434f82c20d3a33cc15902c20cb2330c161065d16de03c85b6854b198415285ec8bd706c42f586008cef06e413245d58baa0a5a33ac1b70ce7031c2f046718242031407d425f851a097a337c1ef045919b607985e08cd7031c2ee4669808e16c21ccc1b50731199e0c281e90b6119060c486408bd301142f445e183be1782332c043007e0bca331c1e90409197e0d8865e8cc306240d5465f818e19760c3821104ad196e063861e875306dc0dd83a8868705740b08159068519660b083468677058419d46578222105232ac61f0b5e0b1a329c1b70c050dae1b585ed06dd06462dc81908ca307c414f42dd80860b72327c2cd02f9193604c80ca8c97076c0ee84388c4f07ac313464984e60a5a31cc63905a118d610786348c8f044420d464585620822321c5ab041908ee11d82028c8303240cd463f840618f60f5841e8c77079c0f8841c8c7309ec123463783b6077c207463584ca0ac41234633808a0b6a318c20f03ce0b02317c2bd041118b621c81b108850f6610a821107b118ae107862984221112313c11705810496091812505f507ce02185e8832706c40c940a5814a07ca312c20f0589155e13d820489df011c0dc85e689c7011c0dc80550bce091614882448327031c0c944ad89c613bc2ab415583ea07ac0f884ac8067055401945ad83ce16b2311c317063a011c19745b582d616d2310c1130232047c24c461f836e063a301c1e9030a180c102461d82a203cc07d45ad8b5a08b22f4c5e902fd138e018802b09c5009e0b780268c37059c01346198146184a30bc1d70205025602d80948c2b07ac10146138476091a083c1070335154e0c381b1032113ae0c2818e89bf137c2a9802f09d5137e018802b09bd18460f182288c1f079c116460d8146173a2fdc1b90bf5182e07885cc8c13026405e460781e203ea16bc0af04c60b5a161c167045105260a4802685530b0c104428185520a02302c2f5065e002c204460385620a440c745ff836e17fa300c187031d17fe061818e8bfb057c00585f289ef01b427b45fb808e06522fcc5e902f917de15882028bab09cc07d451182ba0b02283c16d01361752264c5110a0e00b426445f5830e06422e3c1f90b8d17ce078811301f917c60ac823084af0b1414a818e846f095c1684081810208dc15d44e1806200ac27042c9859208c22f0c5e101f517be11380bc89df00bc277437186ea030c1b84107838e073c0834239841e06d411c45ed83de172211dc23b055d17ae2d782048327061c0c945a781ca038c265408d83b60af42d34037811a00da2f4c28b0441179e0c281908bcb05a411442a7851a0a9a2f1c1e10b69178613982208bbf059407b81008bbb08f4148818f039e03ea2edc0f702050b362e08202859309bc07e42c783ce080a161c5d701610b0615e8202856b05ac01d42ab828205c213ec16d0451032e0f08228817f02fc06541d184fa050a043c221051605ea042c08503a2021a14fc20f045d07ce10781f2835b08440d641ab842206aa0a1c2130285064e0ee81928197000c06540ff83be03fa07ec1df01f908160ed8204845b083c11641458426051204bc215012d08260ed820881f7077c07d419583ba06520c7c1dd031d06460ee819085270ad414f4279856a09e211fc2b5047d0a3615a829284cb0b0c160424d85860932131c26504c5093e132824e84970994125424384ca090a120c26504810a2e146828a85070a341414273851a09ca135c28d04d50aa615582a885430aac1504269855609a214ac2ab05290a8e16682a285370b3414d422185920882160c2c104410b16163822084630b14110420d841e08c20a6c21b0299065e0f18196820b0794082410183ca0402081c1e5020500de0f0820c806b00dc1138034816b089c05a42ad8342012a123c1db055902ce03c80b2846b08d412345d9859e096e161825a8baf09ec12f42cb840a0af611082b105860b02124c2ab04910ace2e0817c855b079c102427f858609fa13dc2b5056509b613d828d05a908f6161826c846307c4118423b859a0b2c2e7407b847601ea004c23d0011099e1568266854b0b3c128c2c3054908ee0048251057a08ea2d6c5ad040508e60f7822f845e0b2c11c82bf857e088212cc21b004d08de11b82588bab079411445d382b601040be45d183d2080a019c01f0065173e0f385c88b9b07d4064810683fb07f40f0808b041907ce0f9823084a70b3412945cb82f609b416182868b93083c1184235846a097a2e3c00d010109be15a826e84fb0b3413e4257846a095c0404277859a09da2e2c09b0451170e101817b0b830acc15a82888b7f077c08780f101f516f604c82288b7707740ca85b984420a4c15a82c48b6f088405782c1058609722dac09d045116ce0a9821301b606cc0a1822104fa0b3415f45b183b608140c885af85620a4616182908b5b0abc2d5c2cd0595081e0ed81eb023e081a2d4c1db025a08222d3c1db03da081a04ac21500fa028404a45a5842603d40a140d5822a03bc06a420383b6080a06ac0c901a9) (ReplayFast.packedGroup 6 0x10ba250c4ef04be02ca222c07d0b8d10960ae866a881b076c31a4333823e152213fc1dd030a06dc2dc85fe830306142ff411183ca179207ec4c3088603f40c1810b088a03f40c1810b0986110c0b781c1084a106c21e80f5098903f62618443029e05a40b5816303021034199842501e6106c08884bf056208f413f860701fa16942508144888b16b422242f98986110c08f82f8898b12fc2e683fc89870ff426181a7086d130e20d81a5087a03240c280c30bfe0a5c13582f90983047406b44bf8c2a106a1cdc1b103720e6a185c1dd03be11a2181c1bb0c710c06180811b06150c06180811f0256118a180c30102220c0a041c049001a020a25ec1850cb50b260ef82c88597076c1654371838e172216cc1170c290a6e0868004841b028c106417b82b205ea083c1f504ee0a6c083406980d213ca156c3f90553031c1f8426786e2099c060837284cf031c1b842298662102c00582f681cf038c0738086835f08c40e5818e81db10841b2838309de108a05fc219045102060e585b080f700fc1544077880a002c195403d814e01f4006811f01010026088800581e2031c0ae80fa8007026c05c4001899a131c03b84d1097e12f401e800101da132c26080cd00f600241338003000901ee16c80530559001607680cd017d000e263819900061304029804b0985000e25f84db098201dc2d384cf01da000c00284c5035e018a002c00500ce01ea26dc03d097901de03b82ad855a130a264c4db09911976170831d00160dfa297c5a70a5d14c632e853101d2134232ec0eb01c6133a0a3c1470045134e0ac83f681fb03c408880fc895b12b426944e782d61972140c0db03660a040a1422f814608ba26fc4df09cd07ce0ad81f28cdb08440d9816104c9197610b82288c73056c1324631818e15a22fbc1e905ed16361b3842b008e0e12201c1e505de163409584028bbb061412b458d83c210722a8c1b10cb9153e0f2809d04f9145602385528a2717742fb407f809201fa285c16302d600920e8c15101e6061c063861f01b6074226dc50b0a9e136a287c16d0205142e01884da89d307dc024858c89bb1374017802b09d1137626e80310aa1139e27384cc89a7134c287802d0a311426284802d0a25139e28a802d0a15136e273802b09b5153e017854e8c5f011c21c46298782011c1bb45f982b617e207fc15f001603fa065c21b0195185e120827485a70a84169461183b6058431a4601813202e2065c167019508de0f88237041917660ac82648b970854136407f80fa01fa2c6c07d014201fa2c5c617032d06ae0d881aa8adf06c4340456b842e18422b4c1b10c01159e0ee86768a23054c11844a18056038c2b3449582a60b020bec04302b605f2248c1570b950ec6051829e875f0544336436b81460f2a15ac09b05690c260ae8490847308e4152c09d00e905560aa8638847308e408582a506d60c2411c436b8472125432342a58bbe05da12cc05b00dd08e60d18239088e0e3c2b7823903160ec4314844704b219ec2ed425983b61a3c317423984b2062c06f82390cf616b41d7838d054a03dc0a684a1003a0fb41ed86890bb10a961f683db0146109c21f844301b60a9211cc25903160dac1c6863707da0f6c051840f087e110c0ae823886d7062c12c81e704060aec13182af0b56076c107838b0c6215ac288836b0ad114461bf8511070115be31b83dd042a06ec317815d082108ee051823a8ad705741e645698ad205741f04569837618c227ec15d06fd13e60ac843286d7028c1b5418b8316065a27bc0a3015d13ce2c584f70ad101b6036858d09fa01ac2b7406d89e6019c03684f889e713cc034856a8caf01e402c42598cae05ac12c46578cae05b412cc1e30136096232bc09b03c6195c12cc22904b200e232bc12502ce053c32b469b8d120e3233ec16d0cf91a660ea822889430554250436b815e0daa161c21b05850b1e06f814c8103079c04082c68bd305642f4468987b6016c22145cd8d12173234bc04502ff0564077817e8cf7059c33d45d9814617242ec80968d2b03d42e6467b82d605ca32bc6950cf612541ff840f0cae109a33dc4010cf610a234ac4310b5a10ca2d0c0ef0b4119ee32b84108c7307a4251460f840a091c33d451183b6044428845a1818204842d044958c72183a184c495061204a408984788d270ff408d841a8c8f100408d841e8617049c099830a8927191c235811b0925125624a830d023a11b2184c309021e0c4223ec15308f91a460c385fe8d1f054c21444a183de12820d5c187035515260068548821307c4084822c8d1b054c0ae84048c4f030c2fd426d83b6189a084c26d021117d60d880470be919a60c381b10cd108ee0f3823a8d1717fc1fa425d849a09722d7c5af041117d610185af8b5e17d2344c277055d07460e8828e8263031c08681308d0f0694211468584d60a5a341c28d05111a060c381ac894f084c10884a685030a040d543a983660ea233fc00f02f9172e09085cb0b7d195e06080ef0242195a2f4c0ef0bd112be1078211095d195e2e5861c871706cc0dd838a8c4307242f0449182b2119a057c079015d04c607885e0824b12440928131061a188424a44918922195c33f44918922126408d84668cff1214087849e8cfb04fc080447188e20bac08c83f288e304bc08a82ee860b04c4182430f83b6)) (q (ReplayFast.packedGroup 6 0x752046c1ed04060ac412d808d05c211240f682030562096c100839f027e0242170c21103660c2418742df813a0ab60b68340811b080401e81d5029e08440d9808c83ab02741a040a582d2075201ec0a5007a07b410182af04a6112c20b40a5814a041a091c2df008e0b82083c1ed04060ac4157825303b619b409140a583da029410182b1052215a434882ac812308040488332814b07b410182b1007a0abc129825b014a041c1cf844901420de42fa835a820f05b404e81d4814b00f40f6820305620a442a982bb04c60abc129825b014a0e7c2c68449014201141bc80b306b502960d88211061e07b4101820101220b6c052810702b20bca052c2af0b56029420f4107801a12dc2a7403d87d207b410183e3056e0a841ef835d05d20f24083803d07d607041f7445184220c3a226c35d008e0dea0eac11103aa040a142c28508650f3e33283ce88970bd405083d485b7085c2a7412386520c8c16d80a10641041609181048103071404041af83ba06ba040c21d01011126170809505cd0f3e319832c86a305841a843af82ba102a0a3c161028d0d160b0815d0689051e0ae8146873f03f41f183cf070202541dd439d88a2048c226439b83c617121ccc15902ba101a1cbc15902ba112a1a4c16102ba0d2219dc15d06750dce1cd839908c10d460ac8350864f05740b08326858f057416343418ad608e219fc1bb03660e7a18cc15307e90c2e0e680fa861305641f34307842a08441cb41ff83d607a420c408983fe0222163c16106310a161e980a307cd09be0d980fc848706ec1be41d1836e176206dc21501b5051e0a98340828b06cc0db848682630ea413240e5842a159a06dc21108b102d60db840c80c3100400fc2170262081c00f814500c206fc04580a90a0e02d40b880f701c90186098806101b6059407b81bf01cb008416340db81ca06fc07080db07f105160b481350305039617c801e80c304c40f2816d003e026c05f8217040e153c1be806101ca0d7c02383b709860f2c1f9814505d5039610b813103ca153c0b6801f013602fc030837d08a60dcc2248307090e11cc0728145801a016c29c40db86fa0d7c1db83f307ea0bac07e8047001a036c29d403383ba095a00fc3f9003e0f2c1ef8207037e0d7c1be804700f20744261401f842e04c4103854f07f2007c19283df07ee010c0ee82b308e206dc2fc401f82de0fd410b854f064a0f2c00f816f02c2085c09a854f07be0fcc17580f5007e051c0df814501c203f414280db048615642998011006502e604d80a90171081e175826f02c20ffc1fc81b703ba0acc13282b1040e198c0e0847484df09bc2698308851b016c2b7426f86120c9413781bf07fe04c40f282170b6a0df41e5816f08fa016c14682b1040e054c237428d84a215ba137c28d043e05bc1374309861206dc1fc43098c960acc13282b107fe081c1f940e982c2056419f40e5808e0fe2071c0e90612039407184fe8613165c075850081d3140c2cf80e90b310a761ff829b85d6047c1f9428d89120c1c08f847284df0acc244847308f607ac24a426d8b5e03f2127c66707f507260b581828287094414e413187e20c2c0a1813107f206fc0b78465075e072432f8476839306dc0e4413182620fc20e4c10d01e20acc33941318616050c0e4816f02ce0fe41fb8157042e178c15981a5036e04c4118828d04de0a6c277826709d504c60db8157056604c41ce41c98286072423481b702de0c24233846d056609b423141c9861611ac1fc815d024a0ab40db82b30462178413781c90582093a14dc481053611d2235c16f028511960af8157067d0ebe06385510905093e242829b08f104160ae80c7020a071c0e485d50c3d04ae09584c483a3154c127829882870fc40a1830b07f206fc1fa80c7036e05740e884bf034a122a141c1c103510a060c4822182a60a020a1c30b0566050c23d846508fe06dc0ae823104de0024237414386160acc0a984c7036e06fc1d7846b08da036c11082830286072416543af818e06dc0e8848f09260eba016c0db0059131e185846901e606fc2d98486898b106c32244bf85661772164c46d018e1222002c65b0c920012159c21507950a9e07882c884b306dc0d541f982ca176a0d5c2130a21045e08b82b2820b06dc0fc402f82da0412016c569054e06aa015c02b005e00b428b402b800200ac276424f849e0962033c06709e1117e00780110ac90c6e0ac831a88bb083c10a845c888b011c1c7444382ba19620a4c0350c3600ea0a3c149028e04021d5c1b703760eaa21ec1dd0aa105f6145817c8163028c05885d7048d10de03b82f0885f0bec19a800b081d10962d585ec862710ac197804307d10b7616e845f06a200fc189441b836e10921fec1570ce108b60f8822c84b306d412c433d813601d20aac20102a90bfe0b385da82ab079c0aa42f9813201d216ec2dd0082011419e42dd85ba0bfa0fcc159018e048c28940e784420ebc14180e7028507de14881db02b217fc0db81cb04c9035634280d481430284222410783f203240c28049033d01fe0fb807e81fb03f421b81a3087a106c17c83fd0192130c22185d1020e0aba07ec41b085e110c1ec81b701f910be0d2843d07b212fc13f83fc81fb03f421784bf04d908de006823685670acc30a40578092015a11bc0a700fa08da25fc0fd02b2) (q (ReplayFast.packedGroup 6 0x844040815303f20712040c081061d00be0de818d075200bc085826c821304340ab80f1045a042416782d5047a0a2c33f85f28407069c00f40138026150c26b80eb0a81004e009855d09ca03ac2ad406f80f201ba0ebc0a9010900ae2958527019a14a2000c00109be033401585550056138428641d1800212b406784de8287050c0d641cf83e219bc1698640839b07ac20b41c987d2011417a40b783ba0742019c5e1039e00ca04cc099016d07161b280470705065e186849900820d1a0cac13503f9035606180d50301021e1078086828f063c0e68147052d052e0778490828f09cc1fe412d8522154c07e411783720a6a058c32102be0f32048c5e7084a0a3a03ec67905950076048803d0006007403e834f08560c4c08b4091807a007420b407d803a00f4330803d003a01f4206841703d60b2c109843b02de108203ec26f00fa000c01e801d07d101f601e801d065e0f5417a81bf007e02c421d401d825a007403e812d003a06dc01e82010122030c103401d836e051c0a58215081a00720a5c1610c320cda0a3c3210c220f72096c003036e0c8c1e48161042a0b2c0f583e280fb01f433c409183b602440e381c504ad049e109827e817b06f407e409f842a064204bc029086d02360e0808c80fb05bc03e409381ea0882001c201007a0a0c0014081821600ba004c1e50011007631e82ca80070be40014009843204b2001c03d00060074126836f088a00242198159010209a41654009803a000c004809305fa025c14a82b7080204cc31f4097813605a41b7844503ca154c05e4093807a000c00e836f088a02041c7824d03b60cdc0b085b90c4e1002004c36f08220e3c06385fb052e09cc004841e803b00740018093012e06e412382b1041e076c093809f02da026c0a3409f848e0ac410781d6812f000c00e809f013605a40f2824705620a440a5809706bd052e04d81690126051e0f2824705620a4428a80bc813f000c00e8093048e0ac4148820f02960c5c31383248127091c13d820f03b606dc04985f10709024e0f2824705620a440b4809301360df404bc69101790076001803d028e007401cc24705620e641078566803b051c0e48247056206e40238194800700f421d803d070e080c0cb816d03ca091c158825b07aa026c05f800301fa027c02d8097003a00e2101c38703ce083c0dd86610595076607283dc83af19e42b341058822041421941c9848e0ac4148823d0392026c0b581d706c2106c004863101fa100c05f41d786ea057412e41c9858e09720cac29103920652049c1b70125072631382a8832f06ec206815d0811051e0db84fd081904f60dd840c824f17641b340bd817e03f2049c40d02c20c72046c201007a06a2041c15d024e03040ff403d834600f4152803d0106075c0cb40838106062c100812507320e2c05e4083807a0804041808d05bd020e01e8201027a072201ec03d04060c1201ec1d90316051c01e8201040602240ed8209010608041a882dd061e024c25d4203828e074e0cb808d03a604420ffc1db03fe0ac410181c50c4107fe11e82c8828f05540ff8147068507fe0c581d907b207fa0a3c16f028d07660c5826e82ab0c040aa8203056200f40c581db055a076419d8345069208ec336833883b305540c581d8855b05540ae81d984de07620ffc1ff0595076631582c083af075c28741c382d2060a01ec1a30079022609f85de807b00f40c5819703b2070c054804b011102de05480b683db0564206408f840208e201ec08f031600f404d8201055a062c01e82f90316068c100808f007a026c16f8399071603f410881ec85bf078c2738238811f0b7c047830085bf062c047832701fa06cc05ec45101f9023e16f8201011e023405e408384f606ac15882110cda020c1324227844e01d216fc18b00790256021809485930c2c132425d83ce083c16581b704b90a8608c85d284bb06ec1ab406f80de0974057425584ca095427441ed861e07b4165429b808e06420d7c1af0591000626e8509000109360db824c84d3071c0c8419d830a06720f6c1e903da0e72126c1bb075909260ee85dc83ab057433a419f836e067a0d7c0c30182126a0cfc1bb074106460ee819082ef14c4297852c829705842b3412d82d216f208dc5870b0a03342c44107874616841d340d9819a10f206bc311093e01041a540a583be0b1414a80c5031e073c2f040a182a60bc203ec16100f90256096817f0b8216a2048c205056209ec14881ae811b089c2c5408382b20d3203ec1530655015e0a58176807b015c01e82eb00e3046c1774057807a04cc14d403d81fa00f41728057007a06cc03e83b504120adc13482b1049a0d641bb83b300f2016c03881a307760f0c1db80c901ae03ac06c407d84120ac414883590c52154c1e04057807a015c10482b103b619b418f40578366080401e805701220b7c1cb845080af00f402b83c104120ac420d83b880af00f402b809d014a0b6c1df83c7008a079c0ac864e80af0ed401ec107040200f40468091034607b410182af04a60adc15082490562096c03e8083014201e404a805707ad02860cf82e3072a02841d2419f83120124274819f072203241c94083811a00f41008091034601f40f682030562096c1aa809506b501f60f68203055e094c158825b06ba0ba41e4839f07d601f4041409182d6) (ReplayFast.packedGroup 6 0x6fc02f808f05020494036803d020e0ffa05dc08f050204ea052c0a5040a07ac123841e814b082403dc1bf023d007e09080c501490026070807b031a007c1af804701760864004811081c3063400f80e10802079c12f801d005e01f2070c18d003e081c15785ab080219bc1fd407b81760794126818d003e100412382b1025a02fc004829b01c10026100840106fa0274004832507be0a740b6807a81c306e412740bb82560fc203ec0c30551016605d807d031a06941f28383038a03b41b2829900f2092c02c40bb8466000410580ba80fb01f407080eb8416089c0c1407d81d60fd40d2841300fa035421140e1837e038407140eb8c12082c0004037800200da054c08b0152066a062c0c5039608740a3406b826a0002034c4f300d201ac2b6404980920f12072c08f0c59001e19a8007071900e60b7807080170124005802c805304140758029066e04140758117023200e40ac811b0562039422d411b85b2128a01cc02f0071046608b8039020a03ac01784aa822f041407581170cc607641584117820a03ac27c4105837207b4038403981d600e408240eb80e20c1410482b1031a07dc00f40298052007206ec1430d06060205ec071005a0f3c02083228063061408b40158246181432e8047001500060d281a702320be4000803101ba00b407581fd002a02f41144119800200c401680eb03fa04640d3820305f2032400a845f0a990466018817481d7046402d40dd81ba00c40b2817081bb00c4080804f81ee05c2018c1c3056a06940c18163005a00c400081fd009e03740bb801104520124006853d09aa03ac29f4031800200b408e81fd06b2000408d802d001a141429b803109b1046e18b802d0002046c08ec11d06bd046e0d3811b0972026c0f0854b04fa099a08dc1fd000200b40068358802b141428e800d04d900061b181a50001004e2bd8577019a15f2008c2e504d20c7a000c02d07e610640fe800107760124027811b002a004429a4001883207f400083f3009e004c0d9804900a6113c097851c8367148429180d30a3d00061f981b3065200042858182836706cc0d28418836707f41dd80490136069c20b84e300ea0e020d6c08f035106660ee8368823f0c140cc8693011e06cc108811f039a0b2a0ccc0fd03620844180811f059607ac0f4829b0831047e180810b0bbe054c209811f005906260ac80708027004c2af8545001e1492043c115010d02be11d80ae80df06d4037400b86c2002c18b414b811e0da20a4c2190a9d0306060814a828704bc34b40bd8136052204cc0a306e101c602d807100f9016e0d2805b0859020e045809880fb015421681bd01fa0fdc03e8431036602f40418406817b015421680bd00fa10c402a829b085901f602a81a5085901560cc805b00aa10c430782af0b5610cc14285ce80ab015402dc1a707ee10ac20a81850bfe0a5c13580c30192130401640558862076c0f480550732081415881bf01fa084415b40558862015416d801c80ab016c21881a7085601f4216838506ce13bc14c824b0b1a06b40a1805500920efc045805d031106b602d8431034e10ac03e842d070a0d9c27782990496163432b83e6831301a4278414380b610c40d3842b00fa10b41c2836709de0a64125858d00b102f60d1842a80fb016c0d2843080b70e140dd807d037e02f421681e9070a03f40c4820507a60ac402d8251035901f6219820f017a10b40f48385028607d421581b900f9050e1c28201037602f42168239028610aa05ec1c103460d9c1c2842b0866079c33480bc83eb0e1421981e7041e08040ed8239065a155c11841438b1a199a038c003086100b603882f50142050c17d802d05e6069417b822f05d501c604781a305e60bdc0ac81a705f60bac0f4807101de170a0e9c649030102860e982f3011e0bd40a180a105f5074e17e847105d6074c17a81f5034e0bea0fac2eb03ce0b340bd41d382b2063410781d305ea050c0d282fa8143069417b82f5005a0bf4177820f036e077417580c303ea0bb409a85dd0bbe02820fac0c3005a0bf410781b701e2043c0ae85e0828707d40a182fd02de0bcc12d82ef036e172c17341f585e2084c0a182fd014206dc0e085f70595050e0018142816b057405a402d805a07d2117c0d505dd07d60df80fc805b0bac061816f005a0bc20e9c27f05ed050e174825d0c2503d614680fc811f03d40b781a7011e068c21f828102860ab41ff4143834e068c047843f03a6110c0c581430c6e07d407e81b3095e111c1f6822f07b5050e0d381a3011e10fc0c580f503c6058c10d85bd03ea03f434d8142850307e407a41d3850205560d38238811f03d40b7808f01ea05bc0d181d302a90ade0d98264850305bc07a419b8096021207ac1a7007a109c0c581a3087e107407a828101f901be02d806e828706240d98143033507d60f781f5094908c60b081bb04610ab6064841c853700bc00e426d8c520d62091c12305e909a600583b884bf17ac07e417d841205f415c425d81460b9a12dc0a102b205bc179425781521802126c16b003908f627a858101d6160a11dc25f09dd01be051806e845b0cfc15e4141828205ca053c36d0c5e0e3203fc0a700fd08860ee83f8840f081412381e9091905b61b583de821b11341f4402f805e0274040c16d03ca1a64081402f837a06341d4802f01fa)))) (q (q (ReplayFast.packedGroup 6 0x15fa031c1c10132000c32581b7013e025c17c8075003a018c0338069042a095204fc003036e070404c8185004601c40338159013d01d601182170732153c03a40a78036000a011c023011e0a0a052c0ef0011021e0438008814300f432580fd000606c419e807300d2016c038806703e205641d84003800610e2024c0030091026e00180e4800f000c0034099800610fa04bc003014d0256001869a8123000c0cb408d800606ba045c00301ad0226001845c80f7000c1d54077800610ba03ac00306a501ce001841c80d3000c1f6406780060f6a031c00307890176001840e80b7000c223403980060e32017c00306690076001836c802f03dc0064003803a08040468239040206a40de8003002e00f41c540178072005c00180c5014a0ac40ed862b04c9005e0478003803a000c137800d014a09ec02e400380b6086c02080a50576098c01c802f002e000c03380630875019e00b83d480c7005c03184f7070d018e00b83e880bb076c0d5405b80e20294158801703b609bc02d4039807201c40608089003a0b6c052827b03b605bc00683a9035500e606080890072047c001801705b602ea01cc039014a0ac400b81db0752016e0ac807a80730a04044402f8072016c036836f007200f4017405b807a00e2017c0390456080411c805b005e05e418d813d0629016e12382b1005e083c0ed830306a900e600b8368805f01c400b814a805307e40064017802e029413d81db04b2003200bc017003a027401840178006007400b805b014a09ec017818d03b60ea40148215016e06ac01c800c8053016c052827b005e06341d481db005206ac0234029831a00a405b83d280b706fc00b402f8562029200bc017005e00b4031805b06f601741f54063871e110402ec01b0c05016e0048133018602943298655055e0f5c2d58098802f06dc00b805b016a0f8202dc0a5081a0abc0ae85ab0c1a0f32015c10f0011009e079815701cd009604d80248047008c02c820b004e017403340278046082c0118009026a0164015865d004e00d2011c18302d605bc031802300b5018e02c8063034e188a031c0130011016e0e880088027004c02d8575019e15e202dc0d101a615ca02cc073037e018a023c16f001900c601882c2808300c42da4025806202fa00bc64704120ac420d8410801b00340238016801b00340168429077a104c11b83d0801b005c0d38025001210840618181052e09cc006868d080a16fc209400d801210840128017001a065403880d5082500361f2800d0082005a01fc0710732048407d400d802e0164214800d06ca0f4401f82a5070500fe01d823509ed00963438017801a109c00b842900d20a0421083f5084e00940f4820505620a440c04025801a005c214842700d2009400680170852109c0348281084100960178422802f005c1f28427014a0abc2d5860d07a1006e0618008801b00b4004800d003a109a006c025001a0cac1f2803f0826016c09a801a80b7104c00683e5065600fc02d801b880a006c30b85fc80b7070c012401b880a025c094801a804b016c0d3842100b20284004805b065601c40978025095a082c264405b801a0f94038832b084e02541fa400d801a005a00cc08b03ae0684054400d803200340d280a902e500660068009000204d404581a50152028403b802a801b003400bc003084d0036000810b003204d419583bd005a101420980970bfa003413a8241002d006600c8412808f0164020c1a708410066000810b00b60cac1de802d00820a840068289047e006201dc0470cad00c6048822303c608940f081e5007601d421780308123088c112803b003901fe068800880c3034c0044031814e12ca004c009034a0fec030807f00620be41ef407f8012069c11083f9015a07bc03f816d036e0a7a018c009034e01fc15983f906be00c41be40818136020203fc06100fe053c004837d0122193410d831881230d7c00483df034e0fe40b681ef00a7087c2f6809105ae0b440298293033901fe03f835f0012069c1fc80e1015a05b405740e18012069c1fc835f09de0a3c15183b70012069c1fc814f03c20f2c1ef828d01fa02fc04d832501d2057c0ca83f080ff0d7c004807f034e0fe203fc4ef051e094c03f83ca81b7082c2b840618012069c030400987fe036c004808f01b7134c1ff80db01c2076c159822d01490386070803d07f103861ff80db014a0ac40c681db05660514269826481b70ffc06d83f90012029415882b3016e01c2004c3f9001200b206dc0db007a0df206dc3ff037e08e403281bf011e100407482430819030601e806c81770cbc0be83e881130074034c1bf00d101ee06d826480d30a940ed806907320294158806d026200a6183802901b501a600e80a505620a94034808f02de01ec0df83a90d1a076c13281ff018e129a034c08f02de076c148819f0d1a099410981cb0d16125a002c1850009019e279806900ce13ea02ac155011100f60d181a7007a10fc17c808f00aa069c01e83ff034e00f420e80ef0346069c01e843f011e032408a813f0b4502260d3803d088e023c17c81a7007a068c21f8055034e00f405d808907fd02ee01e81a70839022604781a7034600f421f81150182073c0bd8287051209e434a818b01760224254404980920db2062c281073102ee24e86370cda0d1a036c1a70176) (ReplayFast.packedGroup 5 0x4c02380890c6e00f402e8071024a009c00e804700be0e6431b801300b600f4312829500ba0be4020800d004a0e6c07e8003012e064a02fc04700ee0e6401e813b024a146425a8091054e022a023c08f003a0be404b8015011a146a017c01300b6019c023808f058a0a5401783b0803b01a402e8013011218dc01e806700b600c4051803902ba16dc00e404f8002082c03585ef009e040a02cc0190026000c0448043812e16ea017c003007a071c0c7401585f20ad4017808f00ee000400a860500ee01f406d402f80d606b40de806b00e6023c00180fd030e05a404980170205003e2a3800f0ac5001e0178007008612c2024c0170092040202ac08f014d011e1078213008e016a004c0cd001101360948008801b059c006404982ca0032020c21b001900fe0098031806201c40ac805b00aa192c17c806900ce00fc051803d053d00c6039806700aa192c02d820f05f200f40188219008200640348265059e0832018c067006200f402d82f900aa192c03480a30ca201ca018c0310436054c006403f8c76016a018c0650062006201ec03f036e00f4001404585f200fe0dd8038806f019400e809700dd00c601c801300820282010c0130471007e05180668033058401740138042016400981a7037e0ea2009c02300e2007c01081a70032004c0e0803105b61024004802d01ba102a018c019006208540108009034e00fc0cc8036807f00840d3803f003200240568387005a072409780b304c20a2c0bf403f83ba00640188215001200de2f4802c8063006400f8021034e0704018802d07aa01141bc83d709420d6a018c0210012069c00981c1042e02742f182db0196053c22a8457024e003200fc0210012008c0d380f9073201c4090801f03be07041ea8435042a0afc13b860b082d0086026806d00f6008410a80668043013403681c10132008c0018185012e06240c84019803201a400980b9006d006600c8021010600da010c01300320b6c004802101860274018800d07c203cc0e0802307d6074c01f4021834e0fa200cc0370032069c1f480370032069c0df8373004204342f3828f05460f2407a837a804307041f54013806e012400981c100da06a410582330335004e024806d0012004c311802103a101260df8049006d013601e8282809300f414180fd005a070401182570012084401e8071025e02f4024805f01920f8c20b804d0651017e10883eb086a0cc4026c1dd0362056c06c81f2809315841058564806f00dc0118170806f01240fd8037037e037c02680f702ca053417f8020809b008c09c40498382026403181bf007a0a04026805f0046012404a8125026e)) (q (ReplayFast.packedGroup 4 0xcdc002c041001900060038001002e0082000c00b005a000402680050029002e0098011001601c2008c17902e9002e0b4801903050016002801e8007000c005400f803a002e00980170016012c0128084801b0034017400b8016003c1558028801f002c09c800e8017005c00780190046006c008822900a2002c11e4023804600d402b80e2801f00c4007807f00c21652018c00f0b3a00242cd400381d6000a017c5e30005000600083e0804b0004055402180020faa00fc00107d100761058002803304d4001401580020f8a007c02d001e14aa000c0030002082c0018019000204e400a801b8a4e14a4004852a8033013c0014017834a000a003c1a7000700fc01280690006023c009805b002e006401e807300e2001c02240178042000e01f807b002e054c109801b0005005e01f801d002e007c33e807b0026022400180190037006c0214027836e009a00fc013003e011c009806700b600c401c8037037a00bc039801300aa016c0248003013213ac321828e8093007404d814900f500be00c80470006077401e8055005d011e0128068808b02940434037806e03f200fc02500b6007c0344025804a020400e4025804a000c17c804500360162012c1a30049009e00d8248804b00740d4808f004a04fc0244025802606a40478140803b) (q (ReplayFast.packedGroup 3 0x752000c00f0002002403c801100e200140038003070d002600685930b1e00242c84011801600140038409002610ec20b8109005900360058005000e10240168113082d00160058013002e00142088441018e0044016804d001a09c414a84bc801b002c00984110c3a03fc00640118016004c0028411018e000400a838e800b002c00b8001000a00641bf840b002213ba00cc005002e00040638015071206140f7861f00020a3c2d585c901460de200ac5fb0023091401d40058016005c00283af001600b420580c7009a083c0db8032800b00141078026800b07bc00080050146014a002c00b079a02c40a88004801b) (ReplayFast.packedGroup 0 0x58013000e00041b0836906de083c1b1802b01e2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12176 : (runProg 5 (evenMask 217) (s12176,get4 s12176 0) p12176).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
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
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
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
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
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
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  intro h26 h28 h30 h38 h64 h68 h76 h79 h84 h90 h93 h100 h102 h107 h111 h116 h118 h120 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u47 := (R u111 Z2401 111)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u66 := (R (R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84) u100 100)
  have u72 := (R (R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84) u100 100)
  have u69 := (R u72 (R u71 Z318 71) 72)
  have u87 := (R u72 (R u71 Z321 71) 72)
  have u103 := (R u72 (R u71 Z322 71) 72)
  have u8 := (R u72 Z334 72)
  have u70 := (R u72 (R u71 (R u68 Z361 68) 71) 72)
  have u80 := (R u72 (R u71 (R u68 Z365 68) 71) 72)
  have u88 := (R u72 (R u71 (R u68 Z366 68) 71) 72)
  have u104 := (R u72 (R u71 (R u68 Z367 68) 71) 72)
  have u119 := (R (R u120 (R (R (R Z2928 u88 88) u104 104) u118 118) 120) u128 128)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u74 := (R u68 (R u66 (R u65 Z63 65) 66) 68)
  have u82 := (R u68 (R u66 (R u65 Z64 65) 66) 68)
  have u98 := (R u68 (R u66 (R u65 Z65 65) 66) 68)
  have u75 := (R (R (R (R (R Z541 u67 67) u73 73) u76 76) u79 79) u107 107)
  have u99 := (R (R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103) u107 107)
  have u55 := (R u119 Z2825 119)
  have good : Claims4 f s12176 := ⟨⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3071,(R (R (R Z5362 u26 26) u90 90) u100 100),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1364 u28 28),Z3738,(R Z5688 u100 100),(R Z1364 u28 28)⟩,⟨(R Z2183 u98 98),(R (R Z4839 u76 76) u100 100),(R (R Z6995 u28 28) u70 70),(R Z2183 u98 98)⟩,⟨(R u111 Z2481 111),(R (R (R Z5199 u26 26) u90 90) u107 107),(R (R Z7589 u28 28) u98 98),(R u111 Z2481 111)⟩⟩,⟨⟨(R (R (R (R Z646 u69 69) u73 73) u79 79) u93 93),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R Z5391 u26 26) u90 90),(R (R (R (R Z646 u69 69) u73 73) u79 79) u93 93)⟩,⟨Z1554,Z3789,(R Z5809 u107 107),Z1554⟩,⟨Z2253,(R (R (R Z4938 u26 26) u90 90) u93 93),(R (R Z7102 u74 74) u104 104),Z2253⟩,⟨(R u119 (R u116 Z2646 116) 119),Z5271,(R (R Z7808 u98 98) u104 104),(R u119 (R u116 Z2646 116) 119)⟩⟩,⟨⟨Z771,Z3439,(R (R Z5411 u26 26) u90 90),Z771⟩,⟨(R u38 Z1723 38),Z3874,(R (R (R Z6887 u70 70) u74 74) u82 82),(R u38 Z1723 38)⟩,⟨Z2295,Z5013,(R (R (R Z7240 u75 75) u88 88) u98 98),Z2295⟩,⟨(R u120 (R u119 Z2856 119) 120),(R (R Z5321 u26 26) u90 90),(R u120 (R u119 Z2856 119) 120),(R u120 (R u119 Z2856 119) 120)⟩⟩,⟨⟨(R (R (R Z1074 u69 69) u81 81) u93 93),Z3618,Z5639,(R (R (R Z1074 u69 69) u81 81) u93 93)⟩,⟨(R (R (R Z1921 u69 69) u102 102) u103 103),(R (R (R Z4768 u26 26) u76 76) u90 90),(R (R Z6927 u70 70) u104 104),(R (R (R Z1921 u69 69) u102 102) u103 103)⟩,⟨(R u62 (R u38 Z2368 38) 62),(R (R (R Z5078 u26 26) u84 84) u90 90),(R (R (R Z7446 u28 28) u80 80) u99 99),(R u62 (R u38 Z2368 38) 62)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z5342 u26 26) u90 90),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u8 8),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R Z5376 u26 26) u90 90),(R (R u7 Z317 7) u8 8)⟩,⟨(R Z1393 u75 75),Z3760,(R Z5696 u100 100),(R Z1393 u75 75)⟩,⟨(R Z2212 u47 47),(R (R Z4847 u76 76) u100 100),(R (R Z7060 u74 74) u98 98),(R Z2212 u47 47)⟩,⟨(R u57 Z2518 57),(R (R Z5203 u26 26) u90 90),(R Z7623 u104 104),(R u57 Z2518 57)⟩⟩,⟨⟨Z652,(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R Z5396 u26 26) u90 90),Z652⟩,⟨Z1586,Z3806,Z5833,Z1586⟩,⟨Z2257,(R (R (R Z4943 u26 26) u90 90) u107 107),(R (R (R Z7130 u28 28) u74 74) u99 99),Z2257⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),Z5299,(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩⟩,⟨⟨Z926,Z3512,(R Z5448 u100 100),Z926⟩,⟨Z1773,Z3878,(R (R (R Z6891 u28 28) u70 70) u74 74),Z1773⟩,⟨(R u111 Z2334 111),Z5020,(R (R Z7253 u28 28) u75 75),(R u111 Z2334 111)⟩,⟨(R u57 Z2940 57),(R (R (R Z5327 u26 26) u90 90) u93 93),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z1079,Z3656,(R Z5666 u100 100),Z1079⟩,⟨(R u38 Z1931 38),(R (R (R Z4786 u26 26) u76 76) u90 90),(R (R (R Z6938 u70 70) u80 80) u98 98),(R u38 Z1931 38)⟩,⟨(R u126 Z2386 126),(R (R (R Z5082 u26 26) u84 84) u90 90),(R (R Z7502 u28 28) u82 82),(R u126 Z2386 126)⟩,⟨(R u57 Z3020 57),(R (R Z5346 u26 26) u90 90),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩⟩,⟨⟨⟨Z550,(R u62 (R u57 Z3129 57) 62),(R (R Z5381 u26 26) u90 90),Z550⟩,⟨(R (R Z1445 u76 76) u84 84),Z3776,(R Z5754 u107 107),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2245,(R (R Z4874 u76 76) u107 107),(R (R (R Z7072 u28 28) u74 74) u80 80),Z2245⟩,⟨(R Z2582 u52 52),(R (R Z5223 u93 93) u100 100),(R (R Z7714 u88 88) u99 99),(R Z2582 u52 52)⟩⟩,⟨⟨Z663,(R (R Z3234 u47 47) u64 64),(R (R Z5401 u26 26) u90 90),Z663⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z3859,(R (R Z6041 u70 70) u80 80),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2261,(R (R Z4947 u26 26) u90 90),(R (R Z7158 u74 74) u104 104),Z2261⟩,⟨(R u62 Z2777 62),Z5309,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R (R (R Z969 u67 67) u81 81) u87 87),Z3545,Z5489,(R (R (R Z969 u67 67) u81 81) u87 87)⟩,⟨Z1823,Z3883,(R (R (R Z6896 u70 70) u74 74) u104 104),Z1823⟩,⟨(R u62 Z2354 62),Z5038,(R (R Z7299 u80 80) u98 98),(R u62 Z2354 62)⟩,⟨(R u121 Z2957 121),(R (R (R Z5332 u26 26) u90 90) u93 93),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z1100 u30 30),Z3712,(R (R Z5673 u100 100) u107 107),(R Z1100 u30 30)⟩,⟨(R u57 Z2086 57),(R (R (R Z4791 u26 26) u76 76) u90 90),(R (R (R Z6949 u28 28) u70 70) u82 82),(R u57 Z2086 57)⟩,⟨(R u111 (R (R (R Z2449 u79 79) u103 103) u107 107) 111),(R (R Z5128 u84 84) u100 100),(R (R (R Z7523 u28 28) u82 82) u98 98),(R u111 (R (R (R Z2449 u79 79) u103 103) u107 107) 111)⟩,⟨(R u57 Z3030 57),(R (R (R Z5353 u26 26) u90 90) u100 100),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩⟩,⟨⟨⟨(R (R Z571 u4 4) u28 28),(R u126 (R u121 Z3155 121) 126),(R (R (R Z5385 u26 26) u90 90) u107 107),(R (R Z571 u4 4) u28 28)⟩,⟨(R u126 Z1541 126),Z3783,Z5772,(R u126 Z1541 126)⟩,⟨Z2249,(R Z4911 u84 84),(R (R Z7078 u74 74) u80 80),Z2249⟩,⟨Z2613,Z5241,(R (R (R Z7743 u28 28) u98 98) u104 104),Z2613⟩⟩,⟨⟨(R (R Z702 u70 70) u80 80),Z3341,(R (R Z5406 u26 26) u90 90),(R (R Z702 u70 70) u80 80)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),Z3863,(R Z6220 u75 75),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),(R Z4969 u93 93),(R (R Z7203 u75 75) u82 82),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,⟨(R u62 Z2790 62),(R (R Z5317 u26 26) u90 90),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R (R (R Z996 u4 4) u28 28) u52 52),Z3579,(R Z5573 u93 93),(R (R (R Z996 u4 4) u28 28) u52 52)⟩,⟨(R (R Z1843 u4 4) u52 52),(R (R Z4143 u84 84) u100 100),(R (R Z6913 u70 70) u75 75),(R (R Z1843 u4 4) u52 52)⟩,⟨(R u62 (R u38 Z2362 38) 62),(R (R (R Z5073 u26 26) u84 84) u90 90),Z7384,(R u62 (R u38 Z2362 38) 62)⟩,⟨(R u121 Z2962 121),(R (R (R Z5336 u26 26) u90 90) u93 93),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z1193,Z3719,(R (R Z5678 u100 100) u107 107),Z1193⟩,⟨Z2136,(R (R (R Z4795 u26 26) u76 76) u90 90),(R Z6978 u70 70),Z2136⟩,⟨Z2454,(R (R (R Z5194 u26 26) u90 90) u93 93),(R (R (R Z7547 u82 82) u99 99) u104 104),Z2454⟩,⟨(R u57 Z3034 57),(R (R (R Z5357 u26 26) u90 90) u100 100),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z3092 u52 52) u64 64),(R (R (R Z5373 u26 26) u90 90) u107 107),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1365 u28 28),Z3739,(R Z5689 u100 100),(R Z1365 u28 28)⟩,⟨(R (R Z2187 u74 74) u98 98),(R (R (R Z4840 u76 76) u100 100) u107 107),(R (R (R Z6996 u28 28) u70 70) u104 104),(R (R Z2187 u74 74) u98 98)⟩,⟨(R (R (R Z2506 u80 80) u104 104) u128 128),(R (R Z5200 u26 26) u90 90),(R (R Z7592 u28 28) u104 104),(R (R (R Z2506 u80 80) u104 104) u128 128)⟩⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u93 93),(R u126 Z3205 126),(R (R Z5392 u26 26) u90 90),(R (R (R Z649 u69 69) u79 79) u93 93)⟩,⟨Z1557,Z3801,(R Z5810 u107 107),Z1557⟩,⟨Z2254,(R (R Z4939 u26 26) u90 90),(R Z7103 u74 74),Z2254⟩,⟨(R u120 (R u116 Z2693 116) 120),Z5275,(R (R Z7823 u99 99) u104 104),(R u120 (R u116 Z2693 116) 120)⟩⟩,⟨⟨Z774,Z3458,(R (R Z5413 u26 26) u90 90),Z774⟩,⟨(R u38 Z1724 38),Z3875,(R (R Z6888 u70 70) u74 74),(R u38 Z1724 38)⟩,⟨(R Z2316 u47 47),Z5014,(R (R (R Z7243 u75 75) u88 88) u104 104),(R Z2316 u47 47)⟩,⟨(R u119 (R (R Z2877 u87 87) u103 103) 119),(R (R Z5322 u26 26) u90 90),(R u119 (R (R Z2877 u87 87) u103 103) 119),(R u119 (R (R Z2877 u87 87) u103 103) 119)⟩⟩,⟨⟨(R (R (R (R Z1075 u69 69) u81 81) u87 87) u93 93),Z3619,(R (R Z5663 u100 100) u107 107),(R (R (R (R Z1075 u69 69) u81 81) u87 87) u93 93)⟩,⟨(R u38 Z1925 38),(R Z4779 u76 76),(R Z6928 u70 70),(R u38 Z1925 38)⟩,⟨(R u126 Z2377 126),(R (R (R (R Z5079 u26 26) u84 84) u90 90) u107 107),(R (R (R Z7448 u28 28) u80 80) u104 104),(R u126 Z2377 126)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R (R Z5343 u26 26) u90 90) u107 107),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩⟩,⟨⟨⟨Z453,(R u116 Z3117 116),(R (R Z5377 u26 26) u90 90),Z453⟩,⟨Z1427,Z3762,(R Z5698 u100 100),Z1427⟩,⟨Z2242,(R (R Z4859 u76 76) u107 107),(R (R Z7061 u74 74) u99 99),Z2242⟩,⟨(R u121 Z2538 121),(R (R Z5204 u26 26) u90 90),(R (R Z7633 u28 28) u88 88),(R u121 Z2538 121)⟩⟩,⟨⟨Z653,Z3211,(R (R Z5397 u26 26) u90 90),Z653⟩,⟨(R (R (R Z1603 u79 79) u87 87) u93 93),Z3830,Z5846,(R (R (R Z1603 u79 79) u87 87) u93 93)⟩,⟨Z2258,(R (R Z4944 u26 26) u90 90),(R (R (R Z7132 u28 28) u74 74) u104 104),Z2258⟩,⟨(R Z2740 u55 55),Z5301,(R Z2740 u55 55),(R Z2740 u55 55)⟩⟩,⟨⟨(R (R (R (R Z966 u67 67) u81 81) u84 84) u87 87),Z3515,Z5466,(R (R (R (R Z966 u67 67) u81 81) u84 84) u87 87)⟩,⟨Z1788,Z3880,(R (R (R Z6893 u70 70) u74 74) u98 98),Z1788⟩,⟨(R u111 Z2336 111),(R Z5027 u107 107),(R (R Z7268 u75 75) u98 98),(R u111 Z2336 111)⟩,⟨(R u57 Z2942 57),(R (R (R (R Z5328 u26 26) u90 90) u93 93) u100 100),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z1082,Z3658,(R Z5668 u100 100),Z1082⟩,⟨(R u38 Z1937 38),(R (R (R (R Z4787 u26 26) u76 76) u90 90) u100 100),(R (R (R Z6939 u70 70) u80 80) u99 99),(R u38 Z1937 38)⟩,⟨(R u126 Z2390 126),(R (R (R Z5083 u26 26) u84 84) u90 90),(R Z7508 u82 82),(R u126 Z2390 126)⟩,⟨(R u57 Z3021 57),(R (R Z5347 u26 26) u90 90),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩⟩,⟨⟨⟨Z553,(R u62 (R u57 Z3130 57) 62),(R (R (R Z5382 u26 26) u90 90) u107 107),Z553⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z3778,(R Z5757 u107 107),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2246,(R Z4885 u76 76),(R (R (R Z7074 u74 74) u80 80) u98 98),Z2246⟩,⟨Z2585,(R (R Z5226 u93 93) u107 107),(R (R Z7723 u88 88) u104 104),Z2585⟩⟩,⟨⟨(R Z675 u30 30),(R u119 (R u111 Z3257 111) 119),(R (R Z5402 u26 26) u90 90),(R Z675 u30 30)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z3860,(R (R Z6114 u74 74) u82 82),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2262,(R (R Z4948 u26 26) u90 90),(R Z7182 u75 75),Z2262⟩,⟨(R u62 (R u38 Z2780 38) 62),(R (R (R Z5313 u26 26) u90 90) u93 93),(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩⟩,⟨⟨Z971,Z3572,(R (R Z5526 u93 93) u100 100),Z971⟩,⟨Z1829,Z3884,(R (R Z6897 u70 70) u74 74),Z1829⟩,⟨(R u62 (R u38 Z2356 38) 62),Z5040,(R (R Z7300 u80 80) u99 99),(R u62 (R u38 Z2356 38) 62)⟩,⟨(R u121 Z2958 121),(R (R (R Z5333 u26 26) u90 90) u93 93),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R (R (R (R Z1125 u70 70) u82 82) u88 88) u118 118),Z3713,(R (R Z5674 u100 100) u107 107),(R (R (R (R Z1125 u70 70) u82 82) u88 88) u118 118)⟩,⟨(R u57 Z2089 57),(R (R (R Z4792 u26 26) u76 76) u90 90),(R (R Z6955 u70 70) u82 82),(R u57 Z2089 57)⟩,⟨(R u111 (R (R Z2450 u79 79) u107 107) 111),(R (R Z5132 u84 84) u100 100),(R (R (R Z7539 u82 82) u98 98) u99 99),(R u111 (R (R Z2450 u79 79) u107 107) 111)⟩,⟨(R u57 Z3031 57),(R (R (R (R Z5354 u26 26) u90 90) u100 100) u107 107),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩⟩,⟨⟨⟨(R (R Z572 u4 4) u28 28),(R u126 (R u121 Z3156 121) 126),(R (R (R Z5386 u26 26) u90 90) u107 107),(R (R Z572 u4 4) u28 28)⟩,⟨(R u126 Z1542 126),Z3784,Z5777,(R u126 Z1542 126)⟩,⟨Z2250,(R Z4914 u84 84),(R (R (R Z7087 u74 74) u82 82) u98 98),Z2250⟩,⟨(R (R Z2634 u52 52) u55 55),Z5243,(R (R Z7744 u28 28) u98 98),(R (R Z2634 u52 52) u55 55)⟩⟩,⟨⟨(R (R (R Z704 u70 70) u74 74) u80 80),Z3382,(R (R Z5407 u26 26) u90 90),(R (R (R Z704 u70 70) u74 74) u80 80)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),Z3864,(R (R Z6311 u28 28) u80 80),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R (R Z2291 u76 76) u107 107),Z4981,(R (R Z7209 u75 75) u82 82),(R (R Z2291 u76 76) u107 107)⟩,⟨(R u62 (R u38 Z2792 38) 62),(R (R (R Z5318 u26 26) u90 90) u107 107),(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩⟩,⟨⟨Z1032,Z3591,(R Z5580 u93 93),Z1032⟩,⟨(R u38 Z1879 38),(R (R (R Z4735 u26 26) u76 76) u90 90),(R (R Z6922 u28 28) u70 70),(R u38 Z1879 38)⟩,⟨(R u62 Z2364 62),(R (R (R (R Z5074 u26 26) u84 84) u90 90) u93 93),(R (R (R Z7436 u80 80) u88 88) u98 98),(R u62 Z2364 62)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R (R Z5338 u26 26) u90 90) u93 93),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R (R Z1205 u8 8) u56 56),Z3722,(R Z5681 u100 100),(R (R Z1205 u8 8) u56 56)⟩,⟨Z2157,(R (R (R Z4797 u26 26) u76 76) u90 90),(R (R (R Z6982 u28 28) u70 70) u88 88),Z2157⟩,⟨(R (R Z2475 u47 47) u64 64),(R (R Z5195 u26 26) u90 90),(R (R Z7548 u82 82) u99 99),(R (R Z2475 u47 47) u64 64)⟩,⟨(R u121 Z3045 121),(R (R (R Z5358 u26 26) u90 90) u100 100),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R Z5374 u26 26) u90 90),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1388 u75 75),Z3741,(R Z5691 u100 100),(R Z1388 u75 75)⟩,⟨(R (R Z2188 u74 74) u98 98),(R (R Z4842 u76 76) u100 100),(R (R Z7049 u74 74) u75 75),(R (R Z2188 u74 74) u98 98)⟩,⟨(R u57 Z2509 57),(R (R Z5201 u26 26) u90 90),(R Z7608 u98 98),(R u57 Z2509 57)⟩⟩,⟨⟨(R (R (R Z650 u69 69) u73 73) u93 93),(R u126 Z3206 126),(R (R Z5393 u26 26) u90 90),(R (R (R Z650 u69 69) u73 73) u93 93)⟩,⟨Z1560,Z3803,(R Z5816 u107 107),Z1560⟩,⟨Z2255,(R (R (R Z4940 u26 26) u90 90) u100 100),(R (R Z7124 u74 74) u88 88),Z2255⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z5280 u107 107),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩⟩,⟨⟨Z777,Z3509,(R (R Z5414 u26 26) u90 90),Z777⟩,⟨Z1726,Z3876,(R (R Z6889 u70 70) u74 74),Z1726⟩,⟨(R Z2318 u47 47),Z5017,(R (R Z7244 u75 75) u88 88),(R Z2318 u47 47)⟩,⟨(R u57 Z2938 57),(R (R Z5325 u26 26) u90 90),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z1076,Z3620,(R Z5664 u100 100),Z1076⟩,⟨(R u38 Z1928 38),(R (R (R Z4784 u26 26) u76 76) u90 90),(R (R (R Z6935 u70 70) u80 80) u88 88),(R u38 Z1928 38)⟩,⟨(R u126 Z2380 126),(R (R (R Z5080 u26 26) u84 84) u90 90),(R (R Z7470 u80 80) u99 99),(R u126 Z2380 126)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z5344 u26 26) u90 90),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩⟩,⟨⟨⟨Z503,(R Z3120 u128 128),(R (R Z5378 u26 26) u90 90),Z503⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z3763,(R Z5701 u100 100),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2243,(R Z4866 u76 76),(R (R Z7063 u74 74) u104 104),Z2243⟩,⟨Z2560,(R (R Z5206 u26 26) u90 90),(R Z7639 u88 88),Z2560⟩⟩,⟨⟨Z654,(R (R (R Z3232 u47 47) u55 55) u64 64),(R (R Z5398 u26 26) u90 90),Z654⟩,⟨Z1606,Z3854,Z5868,Z1606⟩,⟨Z2259,(R (R Z4945 u26 26) u90 90),(R (R Z7146 u74 74) u98 98),Z2259⟩,⟨(R Z2741 u55 55),Z5302,(R Z2741 u55 55),(R Z2741 u55 55)⟩⟩,⟨⟨(R (R (R Z967 u67 67) u81 81) u84 84),Z3528,Z5468,(R (R (R Z967 u67 67) u81 81) u84 84)⟩,⟨Z1819,Z3881,(R (R (R Z6894 u70 70) u74 74) u99 99),Z1819⟩,⟨Z2346,Z5029,(R (R Z7274 u75 75) u99 99),Z2346⟩,⟨(R u57 Z2943 57),(R (R (R Z5330 u26 26) u90 90) u93 93),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z1088,Z3708,(R Z5670 u100 100),Z1088⟩,⟨(R u7 Z1984 7),(R (R (R Z4789 u26 26) u76 76) u90 90),(R (R (R Z6941 u70 70) u80 80) u104 104),(R u7 Z1984 7)⟩,⟨(R u126 Z2393 126),(R (R (R Z5086 u26 26) u84 84) u90 90),(R (R (R Z7512 u28 28) u82 82) u88 88),(R u126 Z2393 126)⟩,⟨(R u57 Z3022 57),(R (R Z5350 u26 26) u90 90),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩⟩,⟨⟨⟨Z559,(R u62 (R u57 Z3131 57) 62),(R (R (R Z5383 u26 26) u90 90) u107 107),Z559⟩,⟨(R Z1469 u30 30),Z3780,(R Z5759 u107 107),(R Z1469 u30 30)⟩,⟨Z2247,(R Z4904 u84 84),(R (R (R Z7075 u74 74) u80 80) u99 99),Z2247⟩,⟨(R Z2586 u52 52),(R Z5230 u93 93),(R (R (R Z7741 u28 28) u98 98) u99 99),(R Z2586 u52 52)⟩⟩,⟨⟨(R (R (R Z699 u70 70) u74 74) u80 80),Z3333,(R (R Z5403 u26 26) u90 90),(R (R (R Z699 u70 70) u74 74) u80 80)⟩,⟨(R (R Z1654 u88 88) u128 128),Z3861,(R Z6155 u74 74),(R (R Z1654 u88 88) u128 128)⟩,⟨Z2280,(R (R Z4950 u26 26) u90 90),(R (R Z7189 u75 75) u80 80),Z2280⟩,⟨(R u62 Z2781 62),(R (R Z5314 u26 26) u90 90),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R (R (R Z994 u4 4) u28 28) u52 52),Z3574,(R Z5545 u93 93),(R (R (R Z994 u4 4) u28 28) u52 52)⟩,⟨(R Z1839 u52 52),Z3885,(R (R Z6904 u70 70) u75 75),(R Z1839 u52 52)⟩,⟨(R u62 Z2358 62),(R (R (R Z5057 u26 26) u84 84) u90 90),(R (R Z7302 u80 80) u104 104),(R u62 Z2358 62)⟩,⟨(R u121 Z2959 121),(R (R (R Z5334 u26 26) u90 90) u93 93),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R (R (R (R Z1128 u70 70) u82 82) u88 88) u118 118),Z3715,(R (R Z5675 u100 100) u107 107),(R (R (R (R Z1128 u70 70) u82 82) u88 88) u118 118)⟩,⟨(R u57 Z2095 57),(R (R (R Z4793 u26 26) u76 76) u90 90),(R (R Z6961 u28 28) u70 70),(R u57 Z2095 57)⟩,⟨(R u111 (R (R (R Z2452 u79 79) u103 103) u107 107) 111),(R Z5151 u84 84),(R (R (R Z7541 u82 82) u98 98) u104 104),(R u111 (R (R (R Z2452 u79 79) u103 103) u107 107) 111)⟩,⟨(R u57 Z3032 57),(R (R (R Z5355 u26 26) u90 90) u100 100),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩⟩,⟨⟨⟨Z599,(R u62 Z3181 62),(R (R (R Z5388 u26 26) u90 90) u107 107),Z599⟩,⟨(R u126 Z1546 126),Z3786,Z5784,(R u126 Z1546 126)⟩,⟨Z2251,(R (R Z4921 u26 26) u90 90),(R (R Z7091 u74 74) u82 82),Z2251⟩,⟨(R (R Z2635 u52 52) u55 55),(R (R Z5249 u100 100) u107 107),(R (R Z7750 u28 28) u99 99),(R (R Z2635 u52 52) u55 55)⟩⟩,⟨⟨(R u7 Z710 7),Z3385,(R (R Z5408 u26 26) u90 90),(R u7 Z710 7)⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),Z3866,(R (R (R Z6884 u70 70) u74 74) u75 75),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),Z4987,(R (R Z7219 u75 75) u98 98),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨(R u120 (R u119 Z2852 119) 120),(R (R Z5319 u26 26) u90 90),(R u120 (R u119 Z2852 119) 120),(R u120 (R u119 Z2852 119) 120)⟩⟩,⟨⟨(R (R (R (R Z1070 u69 69) u81 81) u87 87) u93 93),Z3615,(R Z5586 u93 93),(R (R (R (R Z1070 u69 69) u81 81) u87 87) u93 93)⟩,⟨(R (R (R (R Z1919 u69 69) u97 97) u102 102) u103 103),(R Z4747 u76 76),(R (R Z6924 u70 70) u98 98),(R (R (R (R Z1919 u69 69) u97 97) u102 102) u103 103)⟩,⟨(R u62 (R u38 Z2365 38) 62),(R (R (R Z5075 u26 26) u84 84) u90 90),(R (R (R Z7439 u80 80) u88 88) u104 104),(R u62 (R u38 Z2365 38) 62)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R (R Z5339 u26 26) u90 90) u93 93),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u57 Z1248 57),Z3733,(R Z5683 u100 100),(R u57 Z1248 57)⟩,⟨Z2159,(R (R (R Z4798 u26 26) u76 76) u90 90),(R (R Z6988 u70 70) u88 88),Z2159⟩,⟨(R (R Z2477 u47 47) u64 64),(R (R (R Z5196 u26 26) u90 90) u100 100),(R (R Z7557 u82 82) u104 104),(R (R Z2477 u47 47) u64 64)⟩,⟨(R u121 Z3048 121),(R (R (R Z5359 u26 26) u90 90) u100 100),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u38 Z267 38),(R (R Z3094 u28 28) u64 64),(R (R Z5375 u26 26) u90 90),(R u38 Z267 38)⟩,⟨(R Z1392 u75 75),Z3759,(R Z5694 u100 100),(R Z1392 u75 75)⟩,⟨(R Z2210 u47 47),(R (R Z4843 u76 76) u100 100),(R (R Z7058 u28 28) u74 74),(R Z2210 u47 47)⟩,⟨(R u57 Z2512 57),(R (R Z5202 u26 26) u90 90),(R Z7614 u99 99),(R u57 Z2512 57)⟩⟩,⟨⟨(R (R (R (R Z651 u69 69) u73 73) u79 79) u93 93),(R u126 Z3209 126),(R (R Z5395 u26 26) u90 90),(R (R (R (R Z651 u69 69) u73 73) u79 79) u93 93)⟩,⟨Z1566,Z3805,Z5824,Z1566⟩,⟨Z2256,(R (R Z4942 u26 26) u90 90),(R (R (R Z7129 u28 28) u74 74) u98 98),Z2256⟩,⟨(R u120 (R u116 Z2703 116) 120),Z5296,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩⟩,⟨⟨Z877,Z3510,(R (R Z5417 u26 26) u90 90),Z877⟩,⟨(R u38 Z1729 38),Z3877,(R (R (R Z6890 u70 70) u74 74) u88 88),(R u38 Z1729 38)⟩,⟨(R u111 Z2325 111),Z5019,(R (R (R Z7252 u28 28) u75 75) u104 104),(R u111 Z2325 111)⟩,⟨(R u57 Z2939 57),(R (R Z5326 u26 26) u90 90),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z1077,Z3645,(R Z5665 u100 100),Z1077⟩,⟨(R u38 Z1930 38),(R (R (R (R Z4785 u26 26) u76 76) u90 90) u93 93),(R (R (R Z6936 u28 28) u70 70) u80 80),(R u38 Z1930 38)⟩,⟨(R u126 Z2384 126),(R (R (R Z5081 u26 26) u84 84) u90 90),(R (R Z7479 u80 80) u104 104),(R u126 Z2384 126)⟩,⟨(R u57 Z3019 57),(R (R Z5345 u26 26) u90 90),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩⟩,⟨⟨⟨Z547,(R u62 (R u57 Z3125 57) 62),(R (R Z5380 u26 26) u90 90),Z547⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z3775,(R Z5703 u100 100),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2244,(R (R Z4869 u76 76) u107 107),(R Z7064 u74 74),Z2244⟩,⟨(R Z2581 u52 52),(R (R Z5207 u26 26) u90 90),(R (R Z7708 u88 88) u98 98),(R Z2581 u52 52)⟩⟩,⟨⟨Z657,(R (R Z3233 u55 55) u64 64),(R (R Z5399 u26 26) u90 90),Z657⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z3858,Z5871,(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2260,(R (R Z4946 u26 26) u90 90),(R (R (R Z7147 u74 74) u98 98) u104 104),Z2260⟩,⟨(R u119 Z2761 119),Z5308,(R u119 Z2761 119),(R u119 Z2761 119)⟩⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),Z3534,(R Z5474 u107 107),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨Z1820,Z3882,(R (R Z6895 u70 70) u74 74),Z1820⟩,⟨Z2348,Z5036,(R (R Z7297 u28 28) u80 80),Z2348⟩,⟨(R u57 Z2945 57),(R (R (R (R Z5331 u26 26) u90 90) u93 93) u107 107),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z1098 u30 30),Z3710,(R (R Z5672 u100 100) u107 107),(R Z1098 u30 30)⟩,⟨(R u38 Z2041 38),(R (R (R (R Z4790 u26 26) u76 76) u90 90) u107 107),(R (R Z6942 u70 70) u80 80),(R u38 Z2041 38)⟩,⟨(R u111 Z2430 111),(R (R (R Z5087 u26 26) u84 84) u90 90),(R (R Z7518 u82 82) u88 88),(R u111 Z2430 111)⟩,⟨(R u57 Z3029 57),(R (R Z5351 u26 26) u90 90),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩⟩,⟨⟨⟨(R (R Z570 u4 4) u28 28),(R u126 (R u121 Z3151 121) 126),(R (R (R Z5384 u26 26) u90 90) u107 107),(R (R Z570 u4 4) u28 28)⟩,⟨(R Z1471 u30 30),Z3782,Z5762,(R Z1471 u30 30)⟩,⟨Z2248,(R (R (R Z4905 u26 26) u84 84) u90 90),(R (R (R Z7077 u74 74) u80 80) u104 104),Z2248⟩,⟨(R (R (R Z2611 u82 82) u98 98) u118 118),(R Z5231 u93 93),(R (R Z7742 u28 28) u98 98),(R (R (R Z2611 u82 82) u98 98) u118 118)⟩⟩,⟨⟨(R (R (R Z700 u70 70) u74 74) u80 80),Z3339,(R (R Z5404 u26 26) u90 90),(R (R (R Z700 u70 70) u74 74) u80 80)⟩,⟨(R (R Z1655 u80 80) u128 128),Z3862,(R (R Z6196 u28 28) u75 75),(R (R Z1655 u80 80) u128 128)⟩,⟨(R (R Z2289 u100 100) u107 107),(R (R Z4951 u26 26) u90 90),(R (R Z7198 u75 75) u80 80),(R (R Z2289 u100 100) u107 107)⟩,⟨(R u62 (R u38 Z2789 38) 62),(R (R (R Z5315 u26 26) u90 90) u100 100),(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩⟩,⟨⟨(R (R (R Z995 u4 4) u28 28) u52 52),Z3575,(R Z5546 u93 93),(R (R (R Z995 u4 4) u28 28) u52 52)⟩,⟨(R (R Z1842 u4 4) u52 52),Z3886,(R (R (R Z6906 u70 70) u75 75) u88 88),(R (R Z1842 u4 4) u52 52)⟩,⟨(R u62 Z2360 62),(R Z5067 u84 84),(R Z7303 u80 80),(R u62 Z2360 62)⟩,⟨(R u121 Z2961 121),(R (R (R Z5335 u26 26) u90 90) u93 93),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z1135 7),Z3716,(R (R Z5676 u100 100) u107 107),(R u7 Z1135 7)⟩,⟨(R u121 Z2115 121),(R (R (R Z4794 u26 26) u76 76) u90 90),(R (R Z6972 u28 28) u70 70),(R u121 Z2115 121)⟩,⟨(R u111 (R (R (R Z2453 u79 79) u103 103) u107 107) 111),(R (R Z5193 u26 26) u90 90),(R (R Z7542 u82 82) u98 98),(R u111 (R (R (R Z2453 u79 79) u103 103) u107 107) 111)⟩,⟨(R u57 Z3033 57),(R (R (R Z5356 u26 26) u90 90) u100 100),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩⟩,⟨⟨⟨Z609,(R u62 Z3191 62),(R (R (R Z5389 u26 26) u90 90) u107 107),Z609⟩,⟨Z1553,Z3787,(R Z5800 u107 107),Z1553⟩,⟨Z2252,(R (R Z4937 u26 26) u90 90),(R (R Z7099 u74 74) u98 98),Z2252⟩,⟨(R Z2637 u52 52),(R Z5254 u100 100),(R (R Z7754 u28 28) u104 104),(R Z2637 u52 52)⟩⟩,⟨⟨Z770,Z3434,(R (R Z5410 u26 26) u90 90),Z770⟩,⟨(R u1 Z1663 1),Z3873,(R (R (R Z6886 u70 70) u74 74) u80 80),(R u1 Z1663 1)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),(R Z4995 u100 100),(R (R Z7222 u75 75) u104 104),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,⟨(R u120 (R u119 Z2853 119) 120),(R (R Z5320 u26 26) u90 90),(R u120 (R u119 Z2853 119) 120),(R u120 (R u119 Z2853 119) 120)⟩⟩,⟨⟨(R (R (R Z1073 u69 69) u87 87) u93 93),Z3616,Z5634,(R (R (R Z1073 u69 69) u87 87) u93 93)⟩,⟨(R (R (R (R Z1920 u69 69) u97 97) u102 102) u103 103),(R (R (R (R Z4752 u26 26) u76 76) u84 84) u90 90),(R (R Z6925 u70 70) u99 99),(R (R (R (R Z1920 u69 69) u97 97) u102 102) u103 103)⟩,⟨(R u62 Z2367 62),(R (R (R (R Z5076 u26 26) u84 84) u90 90) u100 100),(R (R Z7440 u80 80) u88 88),(R u62 Z2367 62)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R (R Z5340 u26 26) u90 90) u100 100),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z1363 u28 28),Z3735,(R Z5685 u100 100),(R Z1363 u28 28)⟩,⟨Z2162,(R Z4834 u76 76),(R (R (R Z6993 u28 28) u70 70) u98 98),Z2162⟩,⟨(R Z2480 u64 64),(R (R Z5198 u26 26) u90 90),Z7574,(R Z2480 u64 64)⟩,⟨(R u121 Z3057 121),(R (R (R Z5361 u26 26) u90 90) u100 100),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p12176 ok12176)
