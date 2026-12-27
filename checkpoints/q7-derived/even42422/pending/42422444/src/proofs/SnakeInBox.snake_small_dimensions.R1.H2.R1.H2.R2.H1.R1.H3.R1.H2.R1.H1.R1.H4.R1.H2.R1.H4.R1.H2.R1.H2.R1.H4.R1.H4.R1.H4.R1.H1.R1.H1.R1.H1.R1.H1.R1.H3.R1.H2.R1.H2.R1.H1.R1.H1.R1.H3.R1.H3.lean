import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s38509 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 900805696441352220) (lf 7305658333195195957270) (lf 90117)) (node (lf 56628540137507) (lf 9372062967922403770396) (lf 56628540137507) (lf 56628540137507)) (node (lf 1513262256791027728) (lf 139654620758136) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 8121147447) (lf 138000118693930) (lf 8121147447) (lf 8121147447))) (node (node (lf 9887652990688889487364) (lf 105557411708939) (lf 891820483057057824) (lf 9887652990688889487364)) (node (lf 417827) (lf 12214288438) (lf 417827) (lf 417827)) (node (lf 123709622493385) (lf 137999715434504) (lf 123709622493385) (lf 123709622493385)) (node (lf 3383707) (lf 101165002031112) (lf 3383707) (lf 3383707))) (node (node (lf 14295408773) (lf 15436144742) (lf 855785095679164458) (lf 14295408773)) (node (lf 69823350956087) (lf 1117002666804314170) (lf 69823350956087) (lf 69823350956087)) (node (lf 1144037465621479582) (lf 1130511268542185492) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3522869) (lf 122052099571720) (lf 3522869) (lf 3522869))) (node (node (lf 4228128799) (lf 774704904928591900) (lf 4228128799) (lf 4228128799)) (node (lf 1026937276696404100) (lf 1035933474525855808) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 2040039) (lf 134703328296992) (lf 2040039) (lf 2040039)) (node (lf 3391845) (lf 7453340366678639755276) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1597575) (lf 1144000075715018763) (lf 738675003700281370) (lf 1597575)) (node (lf 90067113590792198824411146) (lf 94565114003500) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 46734814781461) (lf 9371981933915436531796) (lf 46734814781461) (lf 46734814781461)) (node (lf 25233924214) (lf 1130512370872401982) (lf 25233924214) (lf 25233924214))) (node (node (lf 1302673) (lf 9329000506) (lf 7969759141945038684196) (lf 1302673)) (node (lf 34638307581975) (lf 9150485880549023481910) (lf 34638307581975) (lf 34638307581975)) (node (lf 104576584825608357357961290) (lf 16844980232) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3326223) (lf 765696601867108360) (lf 3326223) (lf 3326223))) (node (node (lf 12349259924) (lf 1144030862645379156) (lf 104465953570878) (lf 12349259924)) (node (lf 864796144030826654) (lf 1008926169741606970) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123709958095064) (lf 1130494776001740822) (lf 123709958095064) (lf 123709958095064)) (node (lf 3408193) (lf 666609716033650700) (lf 3408193) (lf 3408193))) (node (node (lf 53330676293663) (lf 85769020981276) (lf 53330676293663) (lf 53330676293663)) (node (lf 48933166964805) (lf 9150539933640156676168) (lf 48933166964805) (lf 48933166964805)) (node (lf 109412288176133265261609002) (lf 138001058660388) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3285391) (lf 6272586620770541846548) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483200005) (lf 1035922481624170540) (lf 7453250302382673575962) (lf 2483200005)) (node (lf 1351139264859242508) (lf 8486403088396713525292) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 121510330671253) (lf 9372063002007264231514) (lf 121510330671253) (lf 121510330671253)) (node (lf 893021) (lf 138001997496390) (lf 893021) (lf 893021))) (node (node (lf 5435957261) (lf 1026926277217255488) (lf 891802893555384356) (lf 5435957261)) (node (lf 105015642841239) (lf 8412697182392592056374) (lf 105015642841239) (lf 105015642841239)) (node (lf 1810525) (lf 1130493675819008012) (lf 1810525) (lf 1810525)) (node (lf 3391773) (lf 882796790993436680) (lf 3391773) (lf 3391773))) (node (node (lf 87421711769747) (lf 123154362876000) (lf 999917876880851032) (lf 87421711769747)) (node (lf 4765294659) (lf 136347495776314) (lf 4765294659) (lf 4765294659)) (node (lf 1876069) (lf 134700241633302) (lf 1876069) (lf 1876069)) (node (lf 3195211) (lf 693631313797922828) (lf 3195211) (lf 3195211))) (node (node (lf 12013838499) (lf 8486403079600620503068) (lf 12013838499) (lf 12013838499)) (node (lf 1663051) (lf 9150620998433449492552) (lf 1663051) (lf 1663051)) (node (lf 974931) (lf 1103475378334548006) (lf 974931) (lf 974931)) (node (lf 3539321) (lf 999880487445200916) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1368199) (lf 981884780365135883) (lf 90165322481696) (lf 1368199)) (node (lf 7449600047) (lf 954857686116761644) (lf 7449600047) (lf 7449600047)) (node (lf 7986733079) (lf 9372063008604333998182) (lf 7986733079) (lf 7986733079)) (node (lf 140204511772862) (lf 1130525566756962392) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 12013723795) (lf 109960223342664) (lf 972878685722574886) (lf 12013723795)) (node (lf 34638576050203) (lf 900825483422728250) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825498701915) (lf 134699570544652) (lf 69825498701915) (lf 69825498701915)) (node (lf 3522857) (lf 882809985133166600) (lf 3522857) (lf 3522857))) (node (node (lf 10478164980977407000588) (lf 1144040758250029158) (lf 972885277557784644) (lf 10478164980977407000588)) (node (lf 8338874188302428700867) (lf 12885770304) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 56631493189671) (lf 1130514567479771162) (lf 56631493189671) (lf 56631493189671)) (node (lf 3490135) (lf 6272640659568023879692) (lf 3490135) (lf 3490135))) (node (node (lf 827429) (lf 8265123215508996046876) (lf 827429) (lf 827429)) (node (lf 5302214727) (lf 136354072559706) (lf 5302214727) (lf 5302214727)) (node (lf 2023635) (lf 1130525563401519142) (lf 2023635) (lf 2023635)) (node (lf 3539327) (lf 7969885233938512265236) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 155659) (lf 954848891969896476) (lf 855785094336987158) (lf 155659)) (node (lf 819750800901554310) (lf 8264961094718503436332) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 745555) (lf 9150566961834990714964) (lf 745555) (lf 745555)) (node (lf 974951) (lf 134703463465030) (lf 974951) (lf 974951))) (node (node (lf 6346382602072256233604) (lf 475147) (lf 972886377069330464) (lf 6346382602072256233604)) (node (lf 12282388643) (lf 1116992771199549494) (lf 12282388643) (lf 12282388643)) (node (lf 14564368585) (lf 138000118136840) (lf 14564368585) (lf 14564368585)) (node (lf 3260681) (lf 81369229328392) (lf 3260681) (lf 3260681))) (node (node (lf 2080563219) (lf 16643981323) (lf 972878685991010346) (lf 2080563219)) (node (lf 69823216705583) (lf 15033172026) (lf 69823216705583) (lf 69823216705583)) (node (lf 1843297) (lf 134700107169812) (lf 1843297) (lf 1843297)) (node (lf 3473719) (lf 122053173428232) (lf 3473719) (lf 3473719))) (node (node (lf 6375596059) (lf 7379517370382741323804) (lf 6375596059) (lf 6375596059)) (node (lf 56630151028807) (lf 116561655005256) (lf 56630151028807) (lf 56630151028807)) (node (lf 2040009) (lf 16442327072) (lf 2040009) (lf 2040009)) (node (lf 3539301) (lf 891789697402585100) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1335443) (lf 864785690750451723) (lf 855768595756744730) (lf 1335443)) (node (lf 783720904639398026) (lf 7822284272944942678060) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 12544200349672429731908) (lf 8412724223781565628506) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 16712130745) (lf 1103500668712976446) (lf 16712130745) (lf 16712130745))) (node (node (lf 1433739) (lf 139647037456442) (lf 909828290805055524) (lf 1433739)) (node (lf 11437512784544503578646) (lf 125356540198966) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 104576584825607806998102042) (lf 134705073340424) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3277077) (lf 93461307195400) (lf 3277077) (lf 3277077))) (node (node (lf 14497022102) (lf 1026940570868416602) (lf 107764488454212) (lf 14497022102)) (node (lf 9371810785588483047582) (lf 1117012562409111610) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1859683) (lf 138001058545686) (lf 1859683) (lf 1859683)) (node (lf 3547567) (lf 5682272791614206427148) (lf 3547567) (lf 3547567))) (node (node (lf 10625756950164884652048) (lf 105563585773596) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 48933166964745) (lf 8486484168583169130568) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315742765) (lf 1103490771363348516) (lf 7315742765) (lf 7315742765)) (node (lf 3359091) (lf 7305604288900155785236) (lf 3359091) (lf 3359091)))) (node (node (node (lf 11074117765) (lf 1144008872681259052) (lf 909828290133966874) (lf 11074117765)) (node (lf 103915460059277) (lf 116559775957036) (lf 103915460059277) (lf 103915460059277)) (node (lf 9003002017000365523092) (lf 9371972933313251541088) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007261) (lf 138001997742150) (lf 2007261) (lf 2007261))) (node (node (lf 1187981) (lf 1116998270033264704) (lf 972867686848200740) (lf 1187981)) (node (lf 7010591510958326464662) (lf 8412724203990356328502) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510321749) (lf 134702523580428) (lf 6510321749) (lf 6510321749)) (node (lf 3490079) (lf 999890383049900040) (lf 3490079) (lf 3490079))) (node (node (lf 981871590655615114) (lf 1117015860944044043) (lf 891817185193279550) (lf 981871590655615114)) (node (lf 6644359235) (lf 7822320312737077985344) (lf 6644359235) (lf 6644359235)) (node (lf 59930162274341) (lf 1103472078994309146) (lf 59930162274341) (lf 59930162274341)) (node (lf 3211601) (lf 738667307118886924) (lf 3211601) (lf 3211601))) (node (node (lf 15235080355) (lf 123155772080156) (lf 15235080355) (lf 15235080355)) (node (lf 12175328513094792527882) (lf 9372062992111659581512) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1007667) (lf 138001058676774) (lf 1007667) (lf 1007667)) (node (lf 3391869) (lf 828753600833699860) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1138699) (lf 1008906381418037302) (lf 91264834125856) (lf 1138699)) (node (lf 11745452199) (lf 8486511174787770613804) (lf 11745452199) (lf 11745452199)) (node (lf 12618104419557378146326) (lf 134699569741832) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 3187075) (lf 693631310173929480) (lf 3187075) (lf 3187075))) (node (node (lf 7748434236364146507923) (lf 1144024264971190283) (lf 7969849215037097885734) (lf 7748434236364146507923)) (node (lf 11585104751532957843482) (lf 1008911876090232890) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 8523604059) (lf 134700106776596) (lf 8523604059) (lf 8523604059)) (node (lf 3260715) (lf 891820483057057800) (lf 3260715) (lf 3260715))) (node (node (lf 121506572230797) (lf 136347495776267) (lf 8191264204709729747014) (lf 121506572230797)) (node (lf 55531042054213) (lf 8412670166292385923136) (lf 55531042054213) (lf 55531042054213)) (node (lf 13208400242012121219110) (lf 1130525562596212762) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3490139) (lf 747674509326467084) (lf 3490139) (lf 3490139))) (node (node (lf 94569074278532) (lf 9150566931048665137180) (lf 94569074278532) (lf 94569074278532)) (node (lf 7449731143) (lf 15033253984) (lf 7449731143) (lf 7449731143)) (node (lf 2056371) (lf 138001058709546) (lf 2056371) (lf 2056371)) (node (lf 109960223064075) (lf 693636808134836246) (lf 109960223064075) (lf 109960223064075))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008892087498440732) (lf 7305766419586253045782) (lf 77978150488493595035746308)) (node (lf 8486322024707295297670) (lf 9150404810258172526636) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14295916739) (lf 9150593983432754987092) (lf 14295916739) (lf 14295916739)) (node (lf 16712130791) (lf 16443179088) (lf 16712130791) (lf 16712130791))) (node (node (lf 774704907278172292) (lf 119855827861562) (lf 118754638495776) (lf 774704907278172292)) (node (lf 20669939748) (lf 864791191127326774) (lf 20669939748) (lf 20669939748)) (node (lf 16711950553) (lf 138001460477960) (lf 16711950553) (lf 16711950553)) (node (lf 3244301) (lf 82465519747080) (lf 3244301) (lf 3244301))) (node (node (lf 10671546515) (lf 981901273039798283) (lf 891806192090267690) (lf 10671546515)) (node (lf 96114251527134608588390430) (lf 16643981370) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 53332690018385) (lf 137998642298900) (lf 53332690018385) (lf 53332690018385)) (node (lf 3440955) (lf 6051198665889813790732) (lf 3440955) (lf 3440955))) (node (node (lf 86441664369572614550798358) (lf 819740901202378780) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 98531217785703672605851654) (lf 126457259802696) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61030211084331) (lf 16442572832) (lf 61030211084331) (lf 61030211084331)) (node (lf 3539303) (lf 8191264172823892541452) (lf 3539303) (lf 3539303)))) (node (node (node (lf 1089541) (lf 954857684640038923) (lf 972862187813208090) (lf 1089541)) (node (lf 95668988559498) (lf 8486367059599694495788) (lf 95668988559498) (lf 95668988559498)) (node (lf 12544200349672429617172) (lf 9371954915616207143002) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 1040507) (lf 1103492972534120516) (lf 1040507) (lf 1040507))) (node (node (lf 1695879) (lf 12886007872) (lf 101166076510244) (lf 1695879)) (node (lf 101717107957911) (lf 139650191573046) (lf 101717107957911) (lf 101717107957911)) (node (lf 122610245066907) (lf 1103463281961631756) (lf 122610245066907) (lf 122610245066907)) (node (lf 3277079) (lf 5368971272) (lf 3277079) (lf 3277079))) (node (node (lf 50029725442067) (lf 1117012563684425818) (lf 999907981276201030) (lf 50029725442067)) (node (lf 175926223028256) (lf 1117015860944044090) (lf 175926223028256) (lf 175926223028256)) (node (lf 6913024067) (lf 1130511268676403222) (lf 6913024067) (lf 6913024067)) (node (lf 3211591) (lf 6051225687487578062860) (lf 3211591) (lf 3211591))) (node (node (lf 1335331) (lf 864776897476165660) (lf 1335331) (lf 1335331)) (node (lf 48933703852041) (lf 8486511190180933402696) (lf 48933703852041) (lf 48933703852041)) (node (lf 61030076833839) (lf 134701180911652) (lf 61030076833839) (lf 61030076833839)) (node (lf 3539315) (lf 747678904554356756) (lf 3539315) (lf 3539315)))) (node (node (node (lf 13221798021) (lf 864791188308672523) (lf 7969849208440028119066) (lf 13221798021)) (node (lf 103915460010125) (lf 126455380754476) (lf 103915460010125) (lf 103915460010125)) (node (lf 7986733145) (lf 1117015860944126048) (lf 7986733145) (lf 7986733145)) (node (lf 2089087) (lf 138002266177610) (lf 2089087) (lf 2089087))) (node (node (lf 3422724115) (lf 13422911560) (lf 7453250308979743342630) (lf 3422724115)) (node (lf 9076653869361651826838) (lf 9371954895824997842998) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101305051) (lf 1130511268005314572) (lf 15101305051) (lf 15101305051)) (node (lf 3277089) (lf 93463857414152) (lf 3277089) (lf 3277089))) (node (node (lf 18143888236565) (lf 1035953267681312868) (lf 999903577189777470) (lf 18143888236565)) (node (lf 13624713411) (lf 8486403099391829803072) (lf 13624713411) (lf 13624713411)) (node (lf 13134568224772871192612) (lf 1103475377529241626) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3375445) (lf 855760899175350284) (lf 3375445) (lf 3375445))) (node (node (lf 1351717) (lf 136349911810076) (lf 1351717) (lf 1351717)) (node (lf 119860593516682) (lf 126458065109076) (lf 119860593516682) (lf 119860593516682)) (node (lf 13651140118577370775602) (lf 1130512369261789222) (lf 13651140118577370775602) (lf 13651140118577370775602)) (node (lf 3506557) (lf 8191120062033862934548) (lf 3506557) (lf 3506557)))) (node (node (node (lf 614411) (lf 100062672109575) (lf 891806189405683744) (lf 614411)) (node (lf 1581231) (lf 9150611975841031946284) (lf 1581231) (lf 1581231)) (node (lf 8120901717) (lf 134700240912392) (lf 8120901717) (lf 8120901717)) (node (lf 3252619) (lf 882782497342062600) (lf 3252619) (lf 3252619))) (node (node (lf 1946329093) (lf 14630838362) (lf 7453376409769309945894) (lf 1946329093)) (node (lf 12684992669) (lf 1116998268757737530) (lf 12684992669) (lf 12684992669)) (node (lf 140202833862875) (lf 1103473178103300116) (lf 140202833862875) (lf 140202833862875)) (node (lf 3457325) (lf 107759522054152) (lf 3457325) (lf 3457325))) (node (node (lf 990878240020267148) (lf 139647305891946) (lf 108859033780294) (lf 990878240020267148)) (node (lf 125908377182403) (lf 8412697187890150195264) (lf 125908377182403) (lf 125908377182403)) (node (lf 15504007335) (lf 134701314785312) (lf 15504007335) (lf 15504007335)) (node (lf 3318163) (lf 7305676342096147333132) (lf 3318163) (lf 3318163))) (node (node (lf 125355869642884) (lf 9150593952646429409308) (lf 125355869642884) (lf 125355869642884)) (node (lf 14966972615) (lf 15301689444) (lf 14966972615) (lf 14966972615)) (node (lf 9224480056518695862450) (lf 1103490771766001706) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 136348502523915) (lf 972859988789952534) (lf 136348502523915) (lf 136348502523915))))) (node (node (node (node (lf 1335429) (lf 85769020735499) (lf 882787995705966614) (lf 1335429)) (node (lf 19864518664) (lf 954857684640153644) (lf 19864518664) (lf 19864518664)) (node (lf 981901281160872082) (lf 9150611997831264501844) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 16577781943) (lf 138003608961118) (lf 16577781943) (lf 16577781943))) (node (node (lf 647215) (lf 126452897726522) (lf 7969741127546529169444) (lf 647215)) (node (lf 1499191) (lf 8043681236124437119030) (lf 1499191) (lf 1499191)) (node (lf 52233044189259) (lf 138001997414408) (lf 52233044189259) (lf 52233044189259)) (node (lf 3211535) (lf 82468740972552) (lf 3211535) (lf 3211535))) (node (node (lf 12416376981) (lf 1026937272333533268) (lf 891817192172601406) (lf 12416376981)) (node (lf 140200686117039) (lf 1035944469373550650) (lf 140200686117039) (lf 140200686117039)) (node (lf 53332287299617) (lf 1103472078725873686) (lf 53332287299617) (lf 53332287299617)) (node (lf 3244351) (lf 7010429357724455305228) (lf 3244351) (lf 3244351))) (node (node (lf 12819095703) (lf 900805692213379100) (lf 12819095703) (lf 12819095703)) (node (lf 1035941177416278150) (lf 8265096218100487585864) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 61030076801067) (lf 1103475378200330276) (lf 61030076801067) (lf 61030076801067)) (node (lf 3457387) (lf 999876090472939532) (lf 3457387) (lf 3457387)))) (node (node (node (lf 4630585349) (lf 1026915279751708679) (lf 828753601236353050) (lf 4630585349)) (node (lf 59926403915789) (lf 7822320301741961707564) (lf 59926403915789) (lf 59926403915789)) (node (lf 117112149942421) (lf 1035947768177016922) (lf 117112149942421) (lf 117112149942421)) (node (lf 2089211) (lf 134703328641092) (lf 2089211) (lf 2089211))) (node (node (lf 7600842271574581133446) (lf 954868679756480523) (lf 7453376408669798318116) (lf 7600842271574581133446)) (node (lf 101717107859607) (lf 8486457137089800208438) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956933029675162) (lf 1130488178260787212) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3195163) (lf 90165322481672) (lf 3195163) (lf 3195163))) (node (node (lf 85231410240267290920763402) (lf 1026943869403299936) (lf 111063023337546) (lf 85231410240267290920763402)) (node (lf 12953575609) (lf 1144039658134208570) (lf 12953575609) (lf 12953575609)) (node (lf 15369789603) (lf 134700241387542) (lf 15369789603) (lf 15369789603)) (node (lf 3408201) (lf 7010456379322219577356) (lf 3408201) (lf 3408201))) (node (node (lf 3422871587) (lf 7822320292945868685340) (lf 3422871587) (lf 3422871587)) (node (lf 13490512069) (lf 8486529204579442917448) (lf 13490512069) (lf 13490512069)) (node (lf 13503584176538449985582) (lf 1103503965503078436) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3424633) (lf 882786895388737556) (lf 3424633) (lf 3424633)))) (node (node (node (lf 188423) (lf 954863185621057590) (lf 8191264180520473935898) (lf 188423)) (node (lf 4228243499) (lf 8043735273822407524396) (lf 4228243499) (lf 4228243499)) (node (lf 6376022039) (lf 1117018059967381604) (lf 6376022039) (lf 6376022039)) (node (lf 14093884496544902398014) (lf 134705073340496) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 5570224147) (lf 1008916276754251848) (lf 882806693175001126) (lf 5570224147)) (node (lf 16711622839) (lf 9150620988537844842550) (lf 16711622839) (lf 16711622839)) (node (lf 15101304989) (lf 134699570298892) (lf 15101304989) (lf 15101304989)) (node (lf 3260711) (lf 12348686344) (lf 3260711) (lf 3260711))) (node (node (lf 18143888187405) (lf 1144039658738401380) (lf 891820483728162884) (lf 18143888187405)) (node (lf 14161600707) (lf 119859653066816) (lf 14161600707) (lf 14161600707)) (node (lf 15369543845) (lf 1103486372645683226) (lf 15369543845) (lf 15369543845)) (node (lf 3539285) (lf 972854491231813644) (lf 3539285) (lf 3539285))) (node (node (lf 368677) (lf 8486457122796149047324) (lf 368677) (lf 368677)) (node (lf 5436465227) (lf 123159932829786) (lf 5436465227) (lf 5436465227)) (node (lf 2007251) (lf 137999850012710) (lf 2007251) (lf 2007251)) (node (lf 3408255) (lf 7305793440084505690132) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1663115) (lf 1116992772206690358) (lf 891817184522125344) (lf 1663115)) (node (lf 105564794618000) (lf 1116987273641803820) (lf 105564794618000) (lf 105564794618000)) (node (lf 53332287332425) (lf 137999044263944) (lf 53332287332425) (lf 53332287332425)) (node (lf 3326211) (lf 693635708220506120) (lf 3326211) (lf 3326211))) (node (node (lf 10537312403) (lf 15033171979) (lf 891803993067012134) (lf 10537312403)) (node (lf 35738356244527) (lf 1008916274136809530) (lf 35738356244527) (lf 35738356244527)) (node (lf 140202699612367) (lf 138001058529300) (lf 140202699612367) (lf 140202699612367)) (node (lf 3391797) (lf 999907975236206600) (lf 3391797) (lf 3391797))) (node (node (lf 990895282651824268) (lf 94568469331996) (lf 8191327257303536304202) (lf 990895282651824268)) (node (lf 954873085387358340) (lf 9371927879724791709760) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1108012517094375590) (lf 16443179040) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3490145) (lf 765688909849247756) (lf 3490145) (lf 3490145))) (node (node (lf 3691372583) (lf 1035913683316555804) (lf 3691372583) (lf 3691372583)) (node (lf 12396644407632502259728) (lf 136354877866086) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2023543) (lf 138000118448170) (lf 2023543) (lf 2023543)) (node (lf 819740897712504843) (lf 7305649325995941199894) (lf 819740897712504843) (lf 819740897712504843)))))) (node (node (node (node (node (lf 155653) (lf 10470088732) (lf 747680006884605974) (lf 155653)) (node (lf 56628540203047) (lf 7379517379178834346028) (lf 56628540203047) (lf 56628540203047)) (node (lf 1728595) (lf 8412697198885266473044) (lf 1728595) (lf 1728595)) (node (lf 8523800679) (lf 134702926594110) (lf 8523800679) (lf 8523800679))) (node (node (lf 86321394720901) (lf 109960223064122) (lf 107757508788256) (lf 86321394720901)) (node (lf 417811) (lf 981884780365168694) (lf 417811) (lf 417811)) (node (lf 136904298930389) (lf 134701314785288) (lf 136904298930389) (lf 136904298930389)) (node (lf 3178761) (lf 855765297221763080) (lf 3178761) (lf 3178761))) (node (node (lf 117108525670533) (lf 15435874315) (lf 891813892698193962) (lf 117108525670533)) (node (lf 69823350956079) (lf 1144024264971190330) (lf 69823350956079) (lf 69823350956079)) (node (lf 9371954918371161129118) (lf 1130512368053829652) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3359031) (lf 7382630408) (lf 3359031) (lf 3359031))) (node (node (lf 6375612447) (lf 9150359765465805717532) (lf 6375612447) (lf 6375612447)) (node (lf 1630279) (lf 9150620994035402981440) (lf 1630279) (lf 1630279)) (node (lf 1892553) (lf 138001863180320) (lf 1892553) (lf 1892553)) (node (lf 3424613) (lf 7305793435686459179020) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1204363) (lf 1144000076588236828) (lf 747682203089240090) (lf 1204363)) (node (lf 90068884478223274941366282) (lf 1116987273641410604) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 51133264076869) (lf 1117009263874359380) (lf 51133264076869) (lf 51133264076869)) (node (lf 206716307161176) (lf 1130514569895690302) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1433745) (lf 136348502523962) (lf 855785095276511268) (lf 1433745)) (node (lf 65425170161703) (lf 116560447045686) (lf 65425170161703) (lf 65425170161703)) (node (lf 104576584825608357357961242) (lf 134704670638088) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3178773) (lf 101165404733448) (lf 3178773) (lf 3178773))) (node (node (lf 14496743572) (lf 1144030862041055243) (lf 891820490707484740) (lf 14496743572)) (node (lf 1144019871287656622) (lf 1026940568519524410) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 15101313244) (lf 1103475377260806166) (lf 15101313244) (lf 15101313244)) (node (lf 3440961) (lf 7969660049559096819724) (lf 3440961) (lf 3440961))) (node (node (lf 53330676293661) (lf 1116978477548388380) (lf 53330676293661) (lf 53330676293661)) (node (lf 40136939708425) (lf 9371900862525073948744) (lf 40136939708425) (lf 40136939708425)) (node (lf 109412288167125515646877738) (lf 1103486373316771876) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3309935) (lf 828747003763834900) (lf 3309935) (lf 3309935)))) (node (node (node (lf 4630683653) (lf 94567328989228) (lf 765696604417376282) (lf 4630683653)) (node (lf 11611234469) (lf 900814490588217388) (lf 11611234469) (lf 11611234469)) (node (lf 9003002018649834406084) (lf 8486529217773582450784) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 208915397443676) (lf 972886379418288198) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 2214731785) (lf 1026926274868150283) (lf 7969903257133114802212) (lf 2214731785)) (node (lf 100617327796375) (lf 981884781439172662) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510321755) (lf 1103473177566429196) (lf 6510321755) (lf 6510321755)) (node (lf 3440925) (lf 891803990382395400) (lf 3440925) (lf 3440925))) (node (node (lf 120407060603027) (lf 123152416636939) (lf 118759604731992) (lf 120407060603027)) (node (lf 5033730115) (lf 139646433312826) (lf 5033730115) (lf 5033730115)) (node (lf 59930162520133) (lf 137998776516630) (lf 59930162520133) (lf 59930162520133)) (node (lf 3244363) (lf 7969687071156861091852) (lf 3244363) (lf 3244363))) (node (node (lf 15235063971) (lf 9150485866255372320796) (lf 15235063971) (lf 15235063971)) (node (lf 58829979639883) (lf 9371981927318366765128) (lf 58829979639883) (lf 58829979639883)) (node (lf 974899) (lf 1130496976098770982) (lf 974899) (lf 974899)) (node (lf 3187075) (lf 7305649324896429572116) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1630343) (lf 981884783653765174) (lf 765703198936973344) (lf 1630343)) (node (lf 1433771) (lf 9150539918246993887276) (lf 1433771) (lf 1433771)) (node (lf 7986536471) (lf 1144050653250650218) (lf 7986536471) (lf 7986536471)) (node (lf 1148555360443547838) (lf 138003608354910) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 14161207443) (lf 1117002667811340360) (lf 999900283486847014) (lf 14161207443)) (node (lf 32439015923739) (lf 12885426234) (lf 32439015923739) (lf 32439015923739)) (node (lf 6510338127) (lf 137998105427980) (lf 6510338127) (lf 6510338127)) (node (lf 3162411) (lf 891817184522125320) (lf 3162411) (lf 3162411))) (node (node (lf 86322065875085) (lf 1144040757645852683) (lf 999906875724660804) (lf 86322065875085)) (node (lf 1613893) (lf 136352327729216) (lf 1613893) (lf 1613893)) (node (lf 65428391780423) (lf 137999044706330) (lf 65428391780423) (lf 65428391780423)) (node (lf 3359067) (lf 828753600296828940) (lf 3359067) (lf 3359067))) (node (node (lf 6778363941) (lf 8412697168098940895260) (lf 6778363941) (lf 6778363941)) (node (lf 6375989323) (lf 139652607492186) (lf 6375989323) (lf 6375989323)) (node (lf 2023603) (lf 134701315375142) (lf 2023603) (lf 2023603)) (node (lf 85770966892555) (lf 8191246162823429537812) (lf 85770966892555) (lf 85770966892555))))) (node (node (node (node (lf 286739) (lf 954848888546885643) (lf 891813891356016662) (lf 286739)) (node (lf 1035923583015338118) (lf 8412535047308448284716) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 680003) (lf 9371927890719907987540) (lf 680003) (lf 680003)) (node (lf 7986798647) (lf 138001998348358) (lf 7986798647) (lf 7986798647))) (node (node (lf 702640716170477700) (lf 1138746) (lf 999907975236206624) (lf 702640716170477700)) (node (lf 12282388627) (lf 1144014369366425654) (lf 12282388627) (lf 12282388627)) (node (lf 16711885013) (lf 16443179016) (lf 16711885013) (lf 16711885013)) (node (lf 3326217) (lf 972858889278226440) (lf 3326217) (lf 3326217))) (node (node (lf 3691175955) (lf 16644137080) (lf 855777395071238186) (lf 3691175955)) (node (lf 69823216705567) (lf 15301640250) (lf 69823216705567) (lf 69823216705567)) (node (lf 53332690051161) (lf 137998642053140) (lf 53332690051161) (lf 53332690051161)) (node (lf 3522871) (lf 5534689831825006821388) (lf 3522871) (lf 3522871))) (node (node (lf 4228112407) (lf 100066027552796) (lf 4228112407) (lf 4228112407)) (node (lf 6912811079) (lf 119860189937736) (lf 6912811079) (lf 6912811079)) (node (lf 136354878750920) (lf 16844980256) (lf 136354878750920) (lf 136354878750920)) (node (lf 3359079) (lf 7969885229540465754124) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1597587) (lf 900814492534374444) (lf 882790193923620890) (lf 1597587)) (node (lf 783720904639398026) (lf 8043645201829859950636) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 12544200349672429731860) (lf 8486511200076538052698) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 16711884985) (lf 1130525565012131902) (lf 16711884985) (lf 16711884985))) (node (node (lf 1695883) (lf 139646432919563) (lf 101166076264484) (lf 1695883)) (node (lf 11437512780695877238806) (lf 126456051843126) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122610379350219) (lf 138003608223752) (lf 122610379350219) (lf 122610379350219)) (node (lf 3162391) (lf 12348293128) (lf 3162391) (lf 3162391))) (node (node (lf 14497022100) (lf 1035947770123173978) (lf 909835988728627270) (lf 14497022100)) (node (lf 1144019320927797406) (lf 1144034160575987770) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 6913040483) (lf 1103486372377247766) (lf 6913040483) (lf 6913040483)) (node (lf 3195205) (lf 828744804203675660) (lf 3195205) (lf 3195205))) (node (node (lf 10625756967207516225564) (lf 7822284264148849655836) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 48933703852101) (lf 981894677043822664) (lf 48933703852101) (lf 48933703852101)) (node (lf 7315693613) (lf 1130512369127571492) (lf 7315693613) (lf 7315693613)) (node (lf 3391859) (lf 693635711844433940) (lf 3391859) (lf 3391859)))) (node (node (node (lf 13221601413) (lf 100064618299446) (lf 972878684917268506) (lf 13221601413)) (node (lf 12684992677) (lf 119858310889516) (lf 12684992677) (lf 12684992677)) (node (lf 9003002018649834291348) (lf 1035951066711900256) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2007229) (lf 134703731048522) (lf 2007229) (lf 2007229))) (node (node (lf 1204243) (lf 1144019867529101376) (lf 828755801064947750) (lf 1204243)) (node (lf 9076653869361651925158) (lf 8486511180285328752694) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510321693) (lf 138001058463756) (lf 6510321693) (lf 6510321693)) (node (lf 3178785) (lf 855777391849848840) (lf 3178785) (lf 3178785))) (node (node (lf 981870491076804746) (lf 1144037459715145824) (lf 7969885257028256448574) (lf 981870491076804746)) (node (lf 5570650179) (lf 8043681241621995257920) (lf 5570650179) (lf 5570650179)) (node (lf 1603340847750594628) (lf 1130493676758532122) (lf 1603340847750594628) (lf 1603340847750594628)) (node (lf 3244369) (lf 747674506507845644) (lf 3244369) (lf 3244369))) (node (node (lf 12013887651) (lf 125354795368476) (lf 12013887651) (lf 12013887651)) (node (lf 12175328519692063694858) (lf 119860995244116) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 811091) (lf 1130507971215212582) (lf 811091) (lf 811091)) (node (lf 3416479) (lf 7305658332095684329492) (lf 3416479) (lf 3416479)))) (node (node (node (lf 106507) (lf 1026920779659116598) (lf 972868784883023904) (lf 106507)) (node (lf 12819226795) (lf 9150593961442522431532) (lf 12819226795) (lf 12819226795)) (node (lf 1777753) (lf 137998104625160) (lf 1777753) (lf 1777753)) (node (lf 3195139) (lf 76967961526280) (lf 3195139) (lf 3195139))) (node (node (lf 1220629) (lf 14228185172) (lf 8191210143922015158310) (lf 1220629)) (node (lf 11585104749883086422042) (lf 1026926274868150330) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 69825364451407) (lf 137998641659924) (lf 69825364451407) (lf 69825364451407)) (node (lf 3309867) (lf 107757508788232) (lf 3309867) (lf 3309867))) (node (node (lf 103914386137229) (lf 136348770959466) (lf 909835983762571334) (lf 103914386137229)) (node (lf 11953868501719538221060) (lf 8486457142587358347328) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 13208400238163494748198) (lf 137999044952090) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3539291) (lf 8191102043237306908684) (lf 3539291) (lf 3539291))) (node (node (lf 125355869642914) (lf 9371927859933582409756) (lf 125355869642914) (lf 125355869642914)) (node (lf 7449862223) (lf 136354475212896) (lf 7449862223) (lf 7449862223)) (node (lf 1859795) (lf 1130507971483648042) (lf 1859795) (lf 1859795)) (node (lf 1105931) (lf 828747003898052630) (lf 1105931) (lf 1105931))))) (node (node (node (node (lf 1106053) (lf 1008892084880637963) (lf 7969849206241004863510) (lf 1106053)) (node (lf 2617548809) (lf 9371765739143089799212) (lf 2617548809) (lf 2617548809)) (node (lf 14295916691) (lf 9371954912317672259668) (lf 14295916691) (lf 14295916691)) (node (lf 16712130743) (lf 16845832272) (lf 16712130743) (lf 16712130743))) (node (node (lf 253969) (lf 119852807700491) (lf 6272640672762163413028) (lf 253969)) (node (lf 20669939732) (lf 9371810780636921724982) (lf 20669939732) (lf 20669939732)) (node (lf 16711885001) (lf 134703328296968) (lf 16711885001) (lf 16711885001)) (node (lf 3260685) (lf 765694402843820040) (lf 3260685) (lf 3260685))) (node (node (lf 12282159251) (lf 981901276328181844) (lf 8191327239711350259754) (lf 12282159251)) (node (lf 96114251522628260181950494) (lf 17046683706) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 53332690018337) (lf 1130488178931875862) (lf 53332690018337) (lf 53332690018337)) (node (lf 3473723) (lf 6124985642184786214924) (lf 3473723) (lf 3473723))) (node (node (lf 10671579287) (lf 9150404801462079504412) (lf 10671579287) (lf 10671579287)) (node (lf 927851487757353094) (lf 13422641224) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 59930565173291) (lf 16845226016) (lf 59930565173291) (lf 59930565173291)) (node (lf 3359083) (lf 909804097925365772) (lf 3359083) (lf 3359083)))) (node (node (node (lf 872488965) (lf 981879286095626284) (lf 6272631660065350516762) (lf 872488965)) (node (lf 1417261) (lf 864785693569187884) (lf 1417261) (lf 1417261)) (node (lf 119311307530437) (lf 1026940568922259546) (lf 119311307530437) (lf 119311307530437)) (node (lf 1007723) (lf 134703328395332) (lf 1007723) (lf 1007723))) (node (node (lf 1433759) (lf 12885426187) (lf 7305766427282834440228) (lf 1433759)) (node (lf 105015777091751) (lf 8043735279319965663286) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610245001371) (lf 1130484879725854732) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293463) (lf 122052099178504) (lf 3293463) (lf 3293463))) (node (node (lf 50031738724379) (lf 1144034161180262490) (lf 108864000081990) (lf 50031738724379)) (node (lf 21475368992) (lf 1144037459110920250) (lf 21475368992) (lf 21475368992)) (node (lf 6913024035) (lf 1103490770423824406) (lf 6913024035) (lf 6913024035)) (node (lf 3227975) (lf 6125012663782550487052) (lf 3227975) (lf 3227975))) (node (node (lf 2617548835) (lf 9150449837458353291292) (lf 2617548835) (lf 2617548835)) (node (lf 12101460473106039095364) (lf 1008916274808094792) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 69826438324303) (lf 137999715794980) (lf 69826438324303) (lf 69826438324303)) (node (lf 3252619) (lf 765693303332274196) (lf 3252619) (lf 3252619)))) (node (node (node (lf 882795696851353733) (lf 900819990092513334) (lf 8191210137324945391642) (lf 882795696851353733)) (node (lf 846771849111306380) (lf 11543593004) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 6376071191) (lf 1144037459111002208) (lf 6376071191) (lf 6376071191)) (node (lf 69826438225983) (lf 134704670638160) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 5570207763) (lf 954873081225707592) (lf 765703201487142950) (lf 5570207763)) (node (lf 9076653868811560468630) (lf 8486529194683838267446) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832853205) (lf 1103490769752735756) (lf 14832853205) (lf 14832853205)) (node (lf 3326241) (lf 104465953177608) (lf 3326241) (lf 3326241))) (node (node (lf 18143888236557) (lf 125353386131556) (lf 8191327250706466537534) (lf 18143888236557)) (node (lf 14161584323) (lf 900825485704495168) (lf 14161584323) (lf 14161584323)) (node (lf 1603340847750348836) (lf 1130496975293464602) (lf 1603340847750348836) (lf 1603340847750348836)) (node (lf 3391829) (lf 882782497342226444) (lf 3391829) (lf 3391829))) (node (node (lf 303139) (lf 139648446742556) (lf 303139) (lf 303139)) (node (lf 119860392116362) (lf 14227947604) (lf 119860392116362) (lf 119860392116362)) (node (lf 2023669) (lf 1103492970520854566) (lf 2023669) (lf 2023669)) (node (lf 3539325) (lf 891813891221798932) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1155211) (lf 100064618692662) (lf 104465953177632) (lf 1155211)) (node (lf 1581229) (lf 9371972904725949218860) (lf 1581229) (lf 1581229)) (node (lf 6510288969) (lf 82471626653704) (lf 6510288969) (lf 6510288969)) (node (lf 3260675) (lf 891789696731021320) (lf 3260675) (lf 3260675))) (node (node (lf 5704491029) (lf 14630469643) (lf 891803991053746214) (lf 5704491029)) (node (lf 105565801250972) (lf 13422362682) (lf 105565801250972) (lf 105565801250972)) (node (lf 123710025195679) (lf 1130494775867523092) (lf 123710025195679) (lf 123710025195679)) (node (lf 3506477) (lf 909835981346619400) (lf 3506477) (lf 3506477))) (node (node (lf 990895282651873428) (lf 1144050653854679160) (lf 8191327255104513048646) (lf 990895282651873428)) (node (lf 125908377215173) (lf 8486484164185122619456) (lf 125908377215173) (lf 125908377215173)) (node (lf 16577781959) (lf 137999849668640) (lf 16577781959) (lf 16577781959)) (node (lf 3375457) (lf 7453250294686092181516) (lf 3375457) (lf 3375457))) (node (node (lf 1368103) (lf 8486529180390187106332) (lf 1368103) (lf 1368103)) (node (lf 122059683872966) (lf 136354743648356) (lf 122059683872966) (lf 122059683872966)) (node (lf 2040053) (lf 1130512369530224682) (lf 2040053) (lf 2040053)) (node (lf 774704900767711243) (lf 999881586956828694) (lf 774704900767711243) (lf 774704900767711243))))) (node (node (node (node (lf 1597573) (lf 85771235967004) (lf 891795194960723990) (lf 1597573)) (node (lf 58827026571307) (lf 981879282807029804) (lf 58827026571307) (lf 58827026571307)) (node (lf 1744981) (lf 9371972926716181774420) (lf 1744981) (lf 1744981)) (node (lf 1144050661371723958) (lf 16443179118) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 81605370723245044590002182) (lf 126453166161978) (lf 8191102056431446442020) (lf 81605370723245044590002182)) (node (lf 34638307680295) (lf 8265042165009354391606) (lf 34638307680295) (lf 34638307680295)) (node (lf 52233044189211) (lf 134703730999304) (lf 52233044189211) (lf 52233044189211)) (node (lf 3244303) (lf 972859988789870600) (lf 3244303) (lf 3244303))) (node (node (lf 14563860629) (lf 1026937269984591883) (lf 909831590682116158) (lf 14563860629)) (node (lf 140200686117023) (lf 116555346772026) (lf 140200686117023) (lf 140200686117023)) (node (lf 12986944728738600517712) (lf 1130493676490096662) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3277119) (lf 7231790286609372577804) (lf 3277119) (lf 3277119))) (node (node (lf 14966579351) (lf 10469457948) (lf 14966579351) (lf 14966579351)) (node (lf 1035941177349128326) (lf 8412670170690432434248) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 61030076604459) (lf 1130496975964553252) (lf 61030076604459) (lf 61030076604459)) (node (lf 3539307) (lf 5682272796012252938260) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1409392645) (lf 1026915282100977708) (lf 8191102050933888303130) (lf 1409392645)) (node (lf 1351104630041640972) (lf 8043681230626878980140) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 121510599237829) (lf 9371981937213971415130) (lf 121510599237829) (lf 121510599237829)) (node (lf 2056411) (lf 138001863524420) (lf 2056411) (lf 2056411))) (node (node (lf 1187857) (lf 981890280943468608) (lf 891802891542118436) (lf 1187857)) (node (lf 135802102669479) (lf 954863183674900534) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956933029609626) (lf 134699569905676) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3244315) (lf 972867685371379720) (lf 3244315) (lf 3244315))) (node (node (lf 85232590831888008332066826) (lf 1026943867054456843) (lf 118759604551760) (lf 85232590831888008332066826)) (node (lf 12953559225) (lf 126450951569466) (lf 12953559225) (lf 12953559225)) (node (lf 15504007363) (lf 137998776270870) (lf 15504007363) (lf 15504007363)) (node (lf 3457353) (lf 7231817308207136849932) (lf 3457353) (lf 3457353))) (node (node (lf 6644097059) (lf 8043681221830785957916) (lf 6644097059) (lf 6644097059)) (node (lf 14564270279) (lf 1026930673317609544) (lf 14564270279) (lf 14564270279)) (node (lf 13503584176538181550126) (lf 1130525563267301412) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3449251) (lf 891794094777696276) (lf 3449251) (lf 3449251)))) (node (node (node (lf 319495) (lf 954863182198259723) (lf 8191327230915257237530) (lf 319495)) (node (lf 7449468971) (lf 8265096202707324796972) (lf 7449468971) (lf 7449468971)) (node (lf 5570617367) (lf 1144039658134257764) (lf 5570617367) (lf 5570617367)) (node (lf 14093884496544365527102) (lf 138003608223824) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10134659219) (lf 1008916277022687304) (lf 891813892429758502) (lf 10134659219)) (node (lf 16711688377) (lf 9371981917422762115126) (lf 16711688377) (lf 16711688377)) (node (lf 14832803997) (lf 137998105182220) (lf 14832803997) (lf 14832803997)) (node (lf 3309863) (lf 118759604551688) (lf 3309863) (lf 3309863))) (node (node (lf 51129505521685) (lf 1144039658134208523) (lf 7969885260326791331908) (lf 51129505521685)) (node (lf 15235342531) (lf 123158187999296) (lf 15235342531) (lf 15235342531)) (node (lf 1099004218327990436) (lf 1130507970409906202) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3359063) (lf 6272631652368769122316) (lf 3359063) (lf 3359063))) (node (node (lf 3020201989) (lf 954848890023739420) (lf 3020201989) (lf 3020201989)) (node (lf 5436465223) (lf 125358956118106) (lf 5436465223) (lf 5436465223)) (node (lf 2007219) (lf 1103500667102363686) (lf 2007219) (lf 2007219)) (node (lf 3441023) (lf 882786896194338836) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1155085) (lf 1144014369970962486) (lf 104458973855776) (lf 1155085)) (node (lf 1466419) (lf 1144008871808679980) (lf 1466419) (lf 1466419)) (node (lf 66526963769429) (lf 16441933832) (lf 66526963769429) (lf 66526963769429)) (node (lf 3350935) (lf 81366008102920) (lf 3350935) (lf 3350935))) (node (node (lf 14295408787) (lf 15033524320) (lf 972868784883367974) (lf 14295408787)) (node (lf 69823350956091) (lf 1026930672914726970) (lf 69823350956091) (lf 69823350956091)) (node (lf 140202699612319) (lf 1103486372243030036) (lf 140202699612319) (lf 140202699612319)) (node (lf 3424565) (lf 108859033698312) (lf 3424565) (lf 3424565))) (node (node (lf 1302559) (lf 7822194192156302082076) (lf 999917870841004112) (lf 1302559)) (node (lf 1026930679425286276) (lf 8412724209487914467392) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1892581) (lf 16845832224) (lf 1892581) (lf 1892581)) (node (lf 3514795) (lf 855785093665898508) (lf 3514795) (lf 3514795))) (node (node (lf 6912598055) (lf 9371981903129110954012) (lf 6912598055) (lf 6912598055)) (node (lf 1513254010252492816) (lf 139653412798566) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 8523817079) (lf 1103500667370799146) (lf 8523817079) (lf 8523817079)) (node (lf 819740903416971292) (lf 738672807629848598) (lf 819740903416971292) (lf 819740903416971292)))))) (node (node (node (node (node (lf 286725) (lf 10469212171) (lf 7969741119849947774998) (lf 286725)) (node (lf 88859811120685952352403462) (lf 100067101294636) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 696403) (lf 8486484175180238897236) (lf 696403) (lf 696403)) (node (lf 1040503) (lf 138001461477438) (lf 1040503) (lf 1040503))) (node (node (lf 95118293082253) (lf 109955995090955) (lf 909835981346619424) (lf 95118293082253)) (node (lf 3959873587) (lf 1008906378532044854) (lf 3959873587) (lf 3959873587)) (node (lf 15101272277) (lf 137999849668616) (lf 15101272277) (lf 15101272277)) (node (lf 3211529) (lf 882786895388639240) (lf 3211529) (lf 3211529))) (node (node (lf 954848892909928580) (lf 1138794) (lf 909828291207708714) (lf 954848892909928580)) (node (lf 69823350956063) (lf 14227767354) (lf 69823350956063) (lf 69823350956063)) (node (lf 1144037465621381278) (lf 1103492969312894996) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3408183) (lf 999917870841004040) (lf 3408183) (lf 3408183))) (node (node (lf 2080595991) (lf 819740897981153308) (lf 2080595991) (lf 2080595991)) (node (lf 4899528771) (lf 1116998268758081600) (lf 4899528771) (lf 4899528771)) (node (lf 2040037) (lf 138001997414432) (lf 2040037) (lf 2040037)) (node (lf 3457381) (lf 882782498147827724) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1335435) (lf 819749693805658123) (lf 765696601867157530) (lf 1335435)) (node (lf 90068884532267570048622602) (lf 1144008871808286764) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 48933972254741) (lf 1144030862041235540) (lf 48933972254741) (lf 48933972254741)) (node (lf 25233924184) (lf 134702925742142) (lf 25233924184) (lf 25233924184))) (node (node (lf 1695889) (lf 136347495383051) (lf 882806693040783396) (lf 1695889)) (node (lf 65425170161687) (lf 119858981978166) (lf 65425170161687) (lf 65425170161687)) (node (lf 104576584825608357357895706) (lf 118755510910984) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3195157) (lf 84667764260872) (lf 3195157) (lf 3195157))) (node (node (lf 118759605059732) (lf 1008926169741606923) (lf 107764488208452) (lf 118759605059732)) (node (lf 1144019871287656606) (lf 1035947767908483130) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 15101313240) (lf 1130496975025029142) (lf 15101313240) (lf 15101313240)) (node (lf 3506497) (lf 8191020978444014092300) (lf 3506497) (lf 3506497))) (node (node (lf 53330676293649) (lf 1144000075715264540) (lf 53330676293649) (lf 53330676293649)) (node (lf 48933703852103) (lf 8265123239698251857992) (lf 48933703852103) (lf 48933703852103)) (node (lf 109412288176132714901618730) (lf 1130507971080994852) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3342703) (lf 7010456383720266088468) (lf 3342703) (lf 3342703)))) (node (node (node (lf 4630814725) (lf 1144008872412823596) (lf 8191120065332397817882) (lf 4630814725)) (node (lf 12684992683) (lf 9150485875051465343020) (lf 12684992683) (lf 12684992683)) (node (lf 9003002018649834406036) (lf 1026943867457142880) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2056413) (lf 1130525565549002822) (lf 2056413) (lf 2056413))) (node (node (lf 5435957257) (lf 105560230330379) (lf 972867685371740196) (lf 5435957257)) (node (lf 105015642742935) (lf 9150566945342316298294) (lf 105015642742935) (lf 105015642742935)) (node (lf 6241869909) (lf 1130494775330652172) (lf 6241869909) (lf 6241869909)) (node (lf 3490077) (lf 91264834125832) (lf 3490077) (lf 3490077))) (node (node (lf 711654513434574986) (lf 123154631311456) (lf 7305793463174249873470) (lf 711654513434574986)) (node (lf 5570601027) (lf 1144050653250650170) (lf 5570601027) (lf 5570601027)) (node (lf 59930162520101) (lf 134700509429786) (lf 59930162520101) (lf 59930162520101)) (node (lf 3293515) (lf 8191048000041778364428) (lf 3293515) (lf 3293515))) (node (node (lf 11476983971) (lf 116558702215196) (lf 11476983971) (lf 11476983971)) (node (lf 58829979607107) (lf 1117002666804592712) (lf 58829979607107) (lf 58829979607107)) (node (lf 1007715) (lf 134702523793446) (lf 1007715) (lf 1007715)) (node (lf 3219847) (lf 738671708118220820) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4899086345) (lf 1008906381149601846) (lf 101166210138144) (lf 4899086345)) (node (lf 1433767) (lf 9371900847131911159852) (lf 1433767) (lf 1433767)) (node (lf 12618104422856315781190) (lf 134701181263908) (lf 12618104422856315781190) (lf 12618104422856315781190)) (node (lf 140204511576254) (lf 666609712007053320) (lf 140204511576254) (lf 140204511576254))) (node (node (lf 12013756563) (lf 1117002668079775816) (lf 101166210727974) (lf 12013756563)) (node (lf 11585104751532957909034) (lf 954868679756480570) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 8523620447) (lf 1130485979774369812) (lf 8523620447) (lf 8523620447)) (node (lf 3195179) (lf 104458973855752) (lf 3195179) (lf 3195179))) (node (node (lf 103914386186389) (lf 136347495776263) (lf 8191327254005001420868) (lf 103914386186389)) (node (lf 46734143692867) (lf 139650862661696) (lf 46734143692867) (lf 46734143692867)) (node (lf 61029808136231) (lf 1103500666297057306) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391835) (lf 7010510422517748121612) (lf 3391835) (lf 3391835))) (node (node (lf 125905692565667) (lf 8486484144393913319452) (lf 125905692565667) (lf 125905692565667)) (node (lf 7449731147) (lf 125359358771296) (lf 7449731147) (lf 7449731147)) (node (lf 2056419) (lf 137999850258470) (lf 2056419) (lf 2056419)) (node (lf 100064618266635) (lf 8191264177221939052564) (lf 100064618266635) (lf 100064618266635))))) (node (node (node (node (lf 548883) (lf 954848892238331932) (lf 972878684648833046) (lf 548883)) (node (lf 1035927981061849222) (lf 8486322023603420708908) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 679955) (lf 8412724220483030745172) (lf 679955) (lf 679955)) (node (lf 974903) (lf 134703731900490) (lf 974903) (lf 974903))) (node (node (lf 774698310208405636) (lf 116557292929082) (lf 108859033698336) (lf 774698310208405636)) (node (lf 100067571941522) (lf 105565330604086) (lf 100067571941522) (lf 100067571941522)) (node (lf 136904298930377) (lf 16845832200) (lf 136904298930377) (lf 136904298930377)) (node (lf 3178765) (lf 999880487445102600) (lf 3178765) (lf 3178765))) (node (node (lf 3691241495) (lf 17046757502) (lf 891806190077001770) (lf 3691241495)) (node (lf 96111964126363120197550110) (lf 15435874362) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 53332690051153) (lf 1130525562193559572) (lf 53332690051153) (lf 53332690051153)) (node (lf 3359035) (lf 5682263784414951669772) (lf 3359035) (lf 3359035))) (node (node (lf 6375596055) (lf 8043600157037493141532) (lf 6375596055) (lf 6375596055)) (node (lf 6912794691) (lf 123158724870216) (lf 6912794691) (lf 6912794691)) (node (lf 61030211084387) (lf 118755510911008) (lf 61030211084387) (lf 61030211084387)) (node (lf 3408231) (lf 8191246158425383026700) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1597603) (lf 11543830572) (lf 891797393312579610) (lf 1597603)) (node (lf 95669055742090) (lf 8265006130714777223212) (lf 95669055742090) (lf 95669055742090)) (node (lf 12544182333624451366932) (lf 1008926170412744794) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1121531563521802424) (lf 138001460871230) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1302663) (lf 900825487650652224) (lf 972878685588357156) (lf 1302663)) (node (lf 105015777091763) (lf 12214681654) (lf 105015777091763) (lf 105015777091763)) (node (lf 122610379350171) (lf 16442572808) (lf 122610379350171) (lf 122610379350171)) (node (lf 3211543) (lf 107756703186952) (lf 3211543) (lf 3211543))) (node (node (lf 1269787) (lf 119856096428122) (lf 108863999836230) (lf 1269787)) (node (lf 1581121) (lf 1035951066443415610) (lf 1581121) (lf 1581121)) (node (lf 7181475939) (lf 1130507970141470742) (lf 7181475939) (lf 7181475939)) (node (lf 3342661) (lf 7305586270103599759372) (lf 3342661) (lf 3342661))) (node (node (lf 87046201075363972919820304) (lf 8412580074508629049372) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 44535120437257) (lf 9371927884122838220872) (lf 44535120437257) (lf 44535120437257)) (node (lf 69826438324327) (lf 1103492970386636836) (lf 69826438324327) (lf 69826438324327)) (node (lf 3424627) (lf 7969687075554907602964) (lf 3424627) (lf 3424627)))) (node (node (node (lf 11074183301) (lf 100059450884107) (lf 999900282681540634) (lf 11074183301)) (node (lf 11611185293) (lf 123156845821996) (lf 11611185293) (lf 11611185293)) (node (lf 5973368903) (lf 9150621011627589025888) (lf 5973368903) (lf 5973368903)) (node (lf 1810621) (lf 138002265931850) (lf 1810621) (lf 1810621))) (node (node (lf 1543675923) (lf 1144019866924613643) (lf 7010528451209908797478) (lf 1543675923)) (node (lf 9076653869361651925142) (lf 1008906379203444790) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6241820701) (lf 1130507969470382092) (lf 6241820701) (lf 6241820701)) (node (lf 3211553) (lf 882798990016725000) (lf 3211553) (lf 3211553))) (node (node (lf 981871590588432522) (lf 1144037459110920203) (lf 8191246185913173721150) (lf 981871590588432522)) (node (lf 6644392003) (lf 8265042170506912530496) (lf 6644392003) (lf 6644392003)) (node (lf 1603340847750594596) (lf 1103473178505953306) (lf 1603340847750594596) (lf 1603340847750594596)) (node (lf 3293521) (lf 765688905285763084) (lf 3293521) (lf 3293521))) (node (node (lf 15235113123) (lf 126454307012636) (lf 15235113123) (lf 15235113123)) (node (lf 99740291233317385788735498) (lf 123159530176596) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 811059) (lf 1103489671985922086) (lf 811059) (lf 811059)) (node (lf 3441021) (lf 747678907372978196) (lf 3441021) (lf 3441021)))) (node (node (node (lf 221195) (lf 1026920777309929483) (lf 999890383049900064) (lf 221195)) (node (lf 12819226791) (lf 9371954890327439704108) (lf 12819226791) (lf 12819226791)) (node (lf 6510288981) (lf 134700106678280) (lf 6510288981) (lf 6510288981)) (node (lf 3219847) (lf 765688905285599240) (lf 3219847) (lf 3219847))) (node (node (lf 1946329107) (lf 14227767307) (lf 7305793449980110340134) (lf 1946329107)) (node (lf 12953559213) (lf 1035933474257109050) (lf 12953559213) (lf 12953559213)) (node (lf 105785658228184424664121374) (lf 1103472078591655956) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3326251) (lf 972885277557686280) (lf 3326251) (lf 3326251))) (node (node (lf 121506572181645) (lf 139647037456490) (lf 972886377069412422) (lf 121506572181645)) (node (lf 11953940559313576148996) (lf 9150539929242110165056) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13208400242012120989734) (lf 134701180551200) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3178845) (lf 828755799320117260) (lf 3178845) (lf 3178845))) (node (node (lf 1026915284114751620) (lf 8412724189696705167388) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13893198023) (lf 139653010145376) (lf 13893198023) (lf 13893198023)) (node (lf 1859763) (lf 1103489672254357546) (lf 1859763) (lf 1859763)) (node (lf 123154362793995) (lf 747680004065984534) (lf 123154362793995) (lf 123154362793995))))) (node (node (node (node (lf 1138821) (lf 1026906483658555403) (lf 8191210135125922136086) (lf 1138821)) (node (lf 19864535076) (lf 900814488306401324) (lf 19864535076) (lf 19864535076)) (node (lf 14698569923) (lf 8486529211176512684116) (lf 14698569923) (lf 14698569923)) (node (lf 17114783975) (lf 134704671424600) (lf 17114783975) (lf 17114783975))) (node (node (lf 385055) (lf 125353386082362) (lf 828753601907441700) (lf 385055)) (node (lf 169328146415636) (lf 109963377180726) (lf 169328146415636) (lf 169328146415636)) (node (lf 1117015867454554312) (lf 134703462531080) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3326221) (lf 882787994900283400) (lf 3326221) (lf 3326221))) (node (node (lf 12282224791) (lf 1008922873824018516) (lf 972870985383084074) (lf 12282224791)) (node (lf 106115691372703) (lf 981901273039798330) (lf 106115691372703) (lf 106115691372703)) (node (lf 53332689952801) (lf 134700240994326) (lf 53332689952801) (lf 53332689952801)) (node (lf 3506491) (lf 6272559594774731063308) (lf 3506491) (lf 3506491))) (node (node (lf 12819095707) (lf 9371765730346996776988) (lf 12819095707) (lf 12819095707)) (node (lf 8486430125394151096454) (lf 136352864600136) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 59930564976683) (lf 1103473179177041956) (lf 59930564976683) (lf 59930564976683)) (node (lf 3391851) (lf 8191327223218675843084) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1409359877) (lf 1008900880973791243) (lf 7969732114849716273178) (lf 1409359877)) (node (lf 24741897609229) (lf 9150449846254446313516) (lf 24741897609229) (lf 24741897609229)) (node (lf 119311307530389) (lf 9150612001129799385178) (lf 119311307530389) (lf 119311307530389)) (node (lf 1007707) (lf 1103500669115629636) (lf 1007707) (lf 1007707))) (node (node (lf 1695903) (lf 12886040640) (lf 7969849213937586257956) (lf 1695903)) (node (lf 105015777091735) (lf 8265096208204882935862) (lf 105015777091735) (lf 105015777091735)) (node (lf 120410684874907) (lf 1103464381473275916) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326231) (lf 101166075904008) (lf 3326231) (lf 3326231))) (node (node (lf 50031738740763) (lf 1144034160575987723) (lf 111063023091786) (lf 50031738740763)) (node (lf 106115691421881) (lf 1035953265466703930) (lf 106115691421881) (lf 106115691421881)) (node (lf 15504023779) (lf 1130512368188047382) (lf 15504023779) (lf 15504023779)) (node (lf 3260743) (lf 6272586616372495335436) (lf 3260743) (lf 3260743))) (node (node (lf 2885984291) (lf 9371810766343270563868) (lf 2885984291) (lf 2885984291)) (node (lf 12101460469257547055112) (lf 9150593976835685220424) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 69826438291535) (lf 1103500666968145956) (lf 69826438291535) (lf 69826438291535)) (node (lf 3375481) (lf 101165002129428) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1105927) (lf 12214919222) (lf 7305793443383040573466) (lf 1105927)) (node (lf 1433647) (lf 136350985551916) (lf 1433647) (lf 1433647)) (node (lf 5973270551) (lf 9372063005305799114848) (lf 5973270551) (lf 5973270551)) (node (lf 14093884496544902529118) (lf 118755510911056) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1812127763) (lf 954873077803057163) (lf 765703203500408870) (lf 1812127763)) (node (lf 12953526455) (lf 1026920777712959542) (lf 12953526455) (lf 12953526455)) (node (lf 14832853149) (lf 1130512367516958732) (lf 14832853149) (lf 14832853149)) (node (lf 3162407) (lf 107764488110088) (lf 3162407) (lf 3162407))) (node (node (lf 51129505521691) (lf 1117018060974129252) (lf 972881980499361854) (lf 51129505521691)) (node (lf 15235326147) (lf 9150485886046581620800) (lf 15235326147) (lf 15235326147)) (node (lf 15369789637) (lf 134702523695130) (lf 15369789637) (lf 15369789637)) (node (lf 3424597) (lf 891789696731185164) (lf 3424597) (lf 3424597))) (node (node (lf 3020202019) (lf 8043735265026314502172) (lf 3020202019) (lf 3020202019)) (node (lf 981897982089117834) (lf 136353669906516) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2056437) (lf 1130514568285077542) (lf 2056437) (lf 2056437)) (node (lf 3359103) (lf 101165002522644) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1269899) (lf 100062672109579) (lf 107764488110112) (lf 1269899)) (node (lf 1417361) (lf 9150620983040286703660) (lf 1417361) (lf 1417361)) (node (lf 8120967257) (lf 137998775795720) (lf 8120967257) (lf 8120967257)) (node (lf 3285391) (lf 76971182751752) (lf 3285391) (lf 3285391))) (node (node (lf 5704425477) (lf 14630871130) (lf 7969885243834116915238) (lf 5704425477)) (node (lf 1564735) (lf 954873077803057210) (lf 1564735) (lf 1564735)) (node (lf 140202833862863) (lf 1103475377126588436) (lf 140202833862863) (lf 140202833862863)) (node (lf 3522861) (lf 108857020432392) (lf 3522861) (lf 3522861))) (node (node (lf 990895282651873420) (lf 1144050654123114616) (lf 972886378545872966) (lf 990895282651873420)) (node (lf 125908377182341) (lf 981890278997311552) (lf 125908377182341) (lf 125908377182341)) (node (lf 16577781927) (lf 134701583253536) (lf 16577781927) (lf 16577781927)) (node (lf 3408225) (lf 7969759128750899150860) (lf 3408225) (lf 3408225))) (node (node (lf 3691307043) (lf 1026906484061798428) (lf 3691307043) (lf 3691307043)) (node (lf 53331750412361) (lf 139653278580836) (lf 53331750412361) (lf 53331750412361)) (node (lf 2007269) (lf 1130514568553513002) (lf 2007269) (lf 2007269)) (node (lf 774704907143184412) (lf 6125057705276382412822) (lf 774704907143184412) (lf 774704907143184412))))) (node (node (node (node (lf 1204359) (lf 1116978478555529244) (lf 8191246163922941165590) (lf 1204359)) (node (lf 58827831877675) (lf 1026915279751823404) (lf 58827831877675) (lf 58827831877675)) (node (lf 51132995625029) (lf 1035944469642133588) (lf 51132995625029) (lf 51132995625029)) (node (lf 2039929) (lf 16845832302) (lf 2039929) (lf 2039929))) (node (node (lf 1187979) (lf 7114014727) (lf 7010528450110397169700) (lf 1187979)) (node (lf 34638307680279) (lf 8412616117599299239990) (lf 34638307680279) (lf 34638307680279)) (node (lf 52232909905947) (lf 138002265882632) (lf 52232909905947) (lf 52232909905947)) (node (lf 3260687) (lf 999881586956746760) (lf 3260687) (lf 3260687))) (node (node (lf 14564139159) (lf 1035944471588290644) (lf 972881985465417790) (lf 14564139159)) (node (lf 140200551833775) (lf 1117009263874179130) (lf 140200551833775) (lf 140200551833775)) (node (lf 12986944728738600517664) (lf 1103473178237517846) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3350935) (lf 7305577262904345001996) (lf 3350935) (lf 3350935))) (node (node (lf 14966841503) (lf 981870486714007580) (lf 14966841503) (lf 14966841503)) (node (lf 1646665) (lf 8486457146985404858440) (lf 1646665) (lf 1646665)) (node (lf 58830516477995) (lf 134702523777060) (lf 58830516477995) (lf 58830516477995)) (node (lf 3162479) (lf 6051225691885624573972) (lf 3162479) (lf 3162479)))) (node (node (node (lf 2483134469) (lf 1026915279751708683) (lf 828755800259641370) (lf 2483134469)) (node (lf 1351139264859291684) (lf 8265042159511796252716) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 121510599237781) (lf 1117012562409242714) (lf 121510599237781) (lf 121510599237781)) (node (lf 1007725) (lf 1130514570432561222) (lf 1007725) (lf 1007725))) (node (node (lf 1140957193) (lf 981890277923356683) (lf 7969885242734605287460) (lf 1140957193)) (node (lf 135802102669463) (lf 9150539923744552026166) (lf 135802102669463) (lf 135802102669463)) (node (lf 9224362949183415074970) (lf 137998104789004) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3277083) (lf 999889283538255880) (lf 3277083) (lf 3277083))) (node (node (lf 85232590957989897477251082) (lf 1035951068658057312) (lf 122058139484240) (lf 85232590957989897477251082)) (node (lf 106115624304824) (lf 1117019159478976570) (lf 106115624304824) (lf 106115624304824)) (node (lf 15504007331) (lf 1103500666028621846) (lf 15504007331) (lf 15504007331)) (node (lf 3490121) (lf 7305604284502109274124) (lf 3490121) (lf 3490121))) (node (node (lf 11208532131) (lf 8265042150715703230492) (lf 11208532131) (lf 11208532131)) (node (lf 14564270277) (lf 9150611991234194735176) (lf 14564270277) (lf 14564270277)) (node (lf 1007735) (lf 134701181157412) (lf 1007735) (lf 1007735)) (node (lf 3473785) (lf 81369229426708) (lf 3473785) (lf 3473785)))) (node (node (node (lf 581639) (lf 954863185889493046) (lf 765702099425329184) (lf 581639)) (node (lf 4228243495) (lf 8412670155297269645356) (lf 4228243495) (lf 4228243495)) (node (lf 7986733127) (lf 1117019159479009382) (lf 7986733127) (lf 7986733127)) (node (lf 140204310257855) (lf 16442572880) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 10403094675) (lf 1026930675263766600) (lf 909828290939273254) (lf 10403094675)) (node (lf 136352328261814) (lf 1116992771199942710) (lf 136352328261814) (lf 136352328261814)) (node (lf 1826911) (lf 1103500665357533196) (lf 1826911) (lf 1826911)) (node (lf 3408169) (lf 122058139484168) (lf 3408169) (lf 3408169))) (node (node (lf 51129505521677) (lf 1117019160485757030) (lf 8191246189211708604484) (lf 51129505521677)) (node (lf 14161633475) (lf 125357211287616) (lf 14161633475) (lf 14161633475)) (node (lf 1892455) (lf 1130511268944838682) (lf 1892455) (lf 1892455)) (node (lf 3408215) (lf 828752500785184780) (lf 3408215) (lf 3408215))) (node (node (lf 6778363941) (lf 9150539909450900865052) (lf 6778363941) (lf 6778363941)) (node (lf 6376005711) (lf 126458467762266) (lf 6376005711) (lf 6376005711)) (node (lf 2056439) (lf 1130522264866586662) (lf 2056439) (lf 2056439)) (node (lf 3473791) (lf 8191237155624174780436) (lf 3473791) (lf 3473791)))) (node (node (node (lf 80999653353768227677749252) (lf 1144014369366392843) (lf 972881979022753824) (lf 80999653353768227677749252)) (node (lf 450611) (lf 9372062976718496792620) (lf 450611) (lf 450611)) (node (lf 66526426865737) (lf 16844587016) (lf 66526426865737) (lf 66526426865737)) (node (lf 3449251) (lf 738671705165299720) (lf 3449251) (lf 3449251))) (node (node (lf 117108525670547) (lf 15301927012) (lf 8191327237512327004198) (lf 117108525670547)) (node (lf 35738356211759) (lf 1035937872303685690) (lf 35738356211759) (lf 35738356211759)) (node (lf 1144037465621479630) (lf 1130507970007253012) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3473717) (lf 111056043720712) (lf 3473717) (lf 3473717))) (node (node (lf 2214846491) (lf 8412490002516081475612) (lf 118754638495824) (lf 2214846491)) (node (lf 8412670170696942895236) (lf 9150593972437638709312) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16711999717) (lf 134702925594656) (lf 16711999717) (lf 16711999717)) (node (lf 3539297) (lf 972878683977744396) (lf 3539297) (lf 3539297))) (node (node (lf 6912663591) (lf 1116978477548781596) (lf 6912663591) (lf 6912663591)) (node (lf 1513262256791076880) (lf 16643981418) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 8121147495) (lf 1130525563669954602) (lf 8121147495) (lf 8121147495)) (node (lf 85765799510027) (lf 6272640665065582018582) (lf 85765799510027) (lf 85765799510027)))))) (node (node (node (node (node (lf 548869) (lf 10470121500) (lf 8191102048734865047574) (lf 548869)) (node (lf 127005875298467) (lf 7822239236948668891180) (lf 127005875298467) (lf 127005875298467)) (node (lf 6107603027) (lf 981901274113589332) (lf 6107603027) (lf 6107603027)) (node (lf 8523800631) (lf 134703329247300) (lf 8523800631) (lf 8523800631))) (node (node (lf 95118293049477) (lf 1105978) (lf 108857020432416) (lf 95118293049477)) (node (lf 3691405347) (lf 100062672142390) (lf 3691405347) (lf 3691405347)) (node (lf 136903762026697) (lf 134701583253512) (lf 136903762026697) (lf 136903762026697)) (node (lf 3227913) (lf 891794094777597960) (lf 3227913) (lf 3227913))) (node (node (lf 1237015) (lf 16644104312) (lf 101166478917674) (lf 1237015)) (node (lf 69823216705591) (lf 14630469690) (lf 69823216705591) (lf 69823216705591)) (node (lf 1144036915530023070) (lf 1130514567077117972) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3424567) (lf 118754638495752) (lf 3424567) (lf 3424567))) (node (node (lf 4228112411) (lf 7084369465202851627036) (lf 4228112411) (lf 4228112411)) (node (lf 5302198343) (lf 1144019866924957760) (lf 5302198343) (lf 5302198343)) (node (lf 1876169) (lf 138002265882656) (lf 1876169) (lf 1876169)) (node (lf 3506533) (lf 7453376395475658784780) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1597579) (lf 94561892663307) (lf 101165404782618) (lf 1597579)) (node (lf 90068884532267569981440010) (lf 105564659515436) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 51132995510293) (lf 9372062998708729348180) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712130777) (lf 138001460625470) (lf 16712130777) (lf 16712130777))) (node (node (lf 1302667) (lf 136348770959418) (lf 891813892295540772) (lf 1302667)) (node (lf 11437512784544503578662) (lf 123157516910646) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 104576584816600607743361050) (lf 138003205521416) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3227925) (lf 972862187813158920) (lf 3227925) (lf 3227925))) (node (node (lf 118759605059732) (lf 1008926172627337306) (lf 972885284000301124) (lf 118759605059732)) (node (lf 1144019871287591070) (lf 119853881704506) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 15101296856) (lf 134702523662358) (lf 15101296856) (lf 15101296856)) (node (lf 3522881) (lf 666609718046916620) (lf 3522881) (lf 3522881))) (node (node (lf 10625612834976808796176) (lf 7379562406379015110684) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 44535120453641) (lf 8412697192288196706376) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315742821) (lf 1103489671851704356) (lf 7315742821) (lf 7315742821)) (node (lf 3482023) (lf 7231817312605183361044) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10000375941) (lf 1144008871808172043) (lf 855785094605422618) (lf 10000375941)) (node (lf 11611234445) (lf 9371846803936382615596) (lf 11611234445) (lf 11611234445)) (node (lf 9002984002601856041108) (lf 9150612004428334268512) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2056381) (lf 134703462858822) (lf 2056381) (lf 2056381))) (node (node (lf 5436088337) (lf 1116998269764829248) (lf 8191327236412815376420) (lf 5436088337)) (node (lf 135802505322647) (lf 9371927874227233570870) (lf 135802505322647) (lf 135802505322647)) (node (lf 6241869853) (lf 1130496974353940492) (lf 6241869853) (lf 6241869853)) (node (lf 3522845) (lf 972868784883023880) (lf 3522845) (lf 3522845))) (node (node (lf 8043492070650799079562) (lf 1117015861950873696) (lf 882809985938522174) (lf 8043492070650799079562)) (node (lf 5033746499) (lf 109964048269376) (lf 5033746499) (lf 5033746499)) (node (lf 55531981545509) (lf 137999044313114) (lf 55531981545509) (lf 55531981545509)) (node (lf 3178833) (lf 693631315811188748) (lf 3178833) (lf 3178833))) (node (node (lf 12013854883) (lf 119857237147676) (lf 12013854883) (lf 12013854883)) (node (lf 12175256455500754599946) (lf 1144024264971468872) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1007699) (lf 101166210834470) (lf 1007699) (lf 1007699)) (node (lf 3375485) (lf 7969732111551181389844) (lf 3375485) (lf 3375485)))) (node (node (node (lf 9740205138888510980100) (lf 1008906378532012043) (lf 891803990382395424) (lf 9740205138888510980100)) (node (lf 1564847) (lf 8412724198492798189612) (lf 1564847) (lf 1564847)) (node (lf 12618104422856315781142) (lf 134704670924888) (lf 12618104422856315781142) (lf 12618104422856315781142)) (node (lf 3162371) (lf 675616911396012040) (lf 3162371) (lf 3162371))) (node (node (lf 14161240211) (lf 1144024265575612488) (lf 7305766428382346068006) (lf 14161240211)) (node (lf 11585104751532957909018) (lf 981890277923356730) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6510338079) (lf 1130488178797658132) (lf 6510338079) (lf 6510338079)) (node (lf 3244331) (lf 972881979022753800) (lf 3244331) (lf 3244331))) (node (node (lf 103914386186381) (lf 136348502524010) (lf 909835981749305414) (lf 103914386186381)) (node (lf 55530236715075) (lf 8265096213702441074752) (lf 55530236715075) (lf 55530236715075)) (node (lf 13208400242012121219142) (lf 1130522264061280282) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3440987) (lf 7453232280287582666764) (lf 3440987) (lf 3440987))) (node (node (lf 125905692565637) (lf 981870487788011548) (lf 125905692565637) (lf 125905692565637)) (node (lf 6375989319) (lf 126458870415456) (lf 6375989319) (lf 6375989319)) (node (lf 2056403) (lf 134702523826218) (lf 2056403) (lf 2056403)) (node (lf 9060171787) (lf 972858889278717972) (lf 9060171787) (lf 9060171787))))) (node (node (node (node (lf 548899) (lf 981870486713761803) (lf 999900282413105174) (lf 548899)) (node (lf 1035927981531652230) (lf 819749697295401004) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14698586323) (lf 1008922871877861460) (lf 14698586323) (lf 14698586323)) (node (lf 17114800375) (lf 138002266783818) (lf 17114800375) (lf 17114800375))) (node (node (lf 774704907479523466) (lf 116553870163979) (lf 999917870841004064) (lf 774704907479523466)) (node (lf 3422855189) (lf 8043645207327418089526) (lf 3422855189) (lf 3422855189)) (node (lf 15101272265) (lf 134702925594632) (lf 15101272265) (lf 15101272265)) (node (lf 3195149) (lf 81371242594312) (lf 3195149) (lf 3195149))) (node (node (lf 10256632915856606773254) (lf 981901276059746388) (lf 7969885246033140170794) (lf 10256632915856606773254)) (node (lf 96114251527134608856825886) (lf 868410) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 53332690051105) (lf 134700107415572) (lf 53332690051105) (lf 53332690051105)) (node (lf 3391803) (lf 666609712812425228) (lf 3391803) (lf 3391803))) (node (node (lf 6375858207) (lf 8412535038512355262492) (lf 6375858207) (lf 6375858207)) (node (lf 6912860231) (lf 125357748158536) (lf 6912860231) (lf 6912860231)) (node (lf 61030211084363) (lf 138003608223776) (lf 61030211084363) (lf 61030211084363)) (node (lf 3457383) (lf 891789699415851020) (lf 3457383) (lf 3457383)))) (node (node (node (lf 7158066364012550996100) (lf 11543863340) (lf 84667764310042) (lf 7158066364012550996100)) (node (lf 94569476931722) (lf 8412580083304722071596) (lf 94569476931722) (lf 94569476931722)) (node (lf 12544200348022960848916) (lf 9150593986731289870426) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 2056315) (lf 1103490773510832196) (lf 2056315) (lf 2056315))) (node (node (lf 1433735) (lf 12885426183) (lf 999900283352629284) (lf 1433735)) (node (lf 101717107957927) (lf 136351656640566) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610245066955) (lf 16845225992) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227927) (lf 108856349032456) (lf 3227927) (lf 3227927))) (node (node (lf 32437539397651) (lf 1117012563415990362) (lf 972886383511928902) (lf 32437539397651)) (node (lf 21475369022) (lf 123152416636986) (lf 21475369022) (lf 21475369022)) (node (lf 7181492323) (lf 1103489670912180246) (lf 7181492323) (lf 7181492323)) (node (lf 3162439) (lf 675616917301673996) (lf 3162439) (lf 3162439))) (node (node (lf 10625756967207516225552) (lf 8486367050803601473564) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 48933166948361) (lf 8412724213885960978504) (lf 48933166948361) (lf 48933166948361)) (node (lf 61030076833871) (lf 1130514568150859812) (lf 61030076833871) (lf 61030076833871)) (node (lf 3506547) (lf 738671705165398036) (lf 3506547) (lf 3506547)))) (node (node (node (lf 13221666949) (lf 864791193073483830) (lf 7453340374375221149722) (lf 13221666949)) (node (lf 12684992653) (lf 125355869110316) (lf 12684992653) (lf 12684992653)) (node (lf 6376071239) (lf 9371981940512506298464) (lf 6376071239) (lf 6376071239)) (node (lf 137455329837244) (lf 1130525565817438282) (lf 137455329837244) (lf 137455329837244))) (node (node (lf 1812111379) (lf 13422878792) (lf 7305676356389798494246) (lf 1812111379)) (node (lf 9076626847213796245654) (lf 9150593966940080570422) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12839366271999406669852) (lf 1103489670241091596) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 3244321) (lf 891806189405683720) (lf 3244321) (lf 3244321))) (node (node (lf 1286173) (lf 1144037459983581280) (lf 972881979022901310) (lf 1286173)) (node (lf 13356277955) (lf 8412616123096857378880) (lf 13356277955) (lf 13356277955)) (node (lf 1603336999258325028) (lf 1130494776270176282) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3342673) (lf 101164465258508) (lf 3342673) (lf 3342673))) (node (node (lf 8338730055520019054755) (lf 10469851164) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 113263322349706) (lf 125358553464916) (lf 113263322349706) (lf 113263322349706)) (node (lf 679987) (lf 1103490771497566246) (lf 679987) (lf 679987)) (node (lf 3473789) (lf 8191102047635353419796) (lf 3473789) (lf 3473789)))) (node (node (node (lf 352267) (lf 1035927978913873974) (lf 101166478606368) (lf 352267)) (node (lf 1433773) (lf 8486529189186280128556) (lf 1433773) (lf 1433773)) (node (lf 5973385289) (lf 137998641561608) (lf 5973385289) (lf 5973385289)) (node (lf 3227907) (lf 101164465094664) (lf 3227907) (lf 3227907))) (node (node (lf 5704425491) (lf 14228217940) (lf 882796791798988838) (lf 5704425491)) (node (lf 12953559197) (lf 105560230330426) (lf 12953559197) (lf 12953559197)) (node (lf 123710025195727) (lf 1130493676355878932) (lf 123710025195727) (lf 123710025195727)) (node (lf 3391789) (lf 999906875724562440) (lf 3391789) (lf 3391789))) (node (node (lf 846763051944411276) (lf 139646433312779) (lf 999907975236288582) (lf 846763051944411276)) (node (lf 117111478853827) (lf 9371900858127027437632) (lf 117111478853827) (lf 117111478853827)) (node (lf 15504007367) (lf 137999715434528) (lf 15504007367) (lf 15504007367)) (node (lf 3277151) (lf 7010528436916257636364) (lf 3277151) (lf 3277151))) (node (node (lf 125355399856260) (lf 1008892085552283676) (lf 125355399856260) (lf 125355399856260)) (node (lf 14966972619) (lf 126459138850916) (lf 14966972619) (lf 14966972619)) (node (lf 1728691) (lf 1130511270018580522) (lf 1728691) (lf 1728691)) (node (lf 126452897726475) (lf 891795194289324054) (lf 126452897726475) (lf 126452897726475))))) (node (node (node (node (lf 1204357) (lf 1035913685262712860) (lf 7305793441184017317910) (lf 1204357)) (node (lf 162730271342600) (lf 11543199788) (lf 162730271342600) (lf 162730271342600)) (node (lf 14698569875) (lf 1026937270387376212) (lf 14698569875) (lf 14698569875)) (node (lf 17114783927) (lf 134705074077790) (lf 17114783927) (lf 17114783927))) (node (node (lf 647199) (lf 125351036928011) (lf 7305658340891777351716) (lf 647199)) (node (lf 20669825044) (lf 7822320307239519846454) (lf 20669825044) (lf 20669825044)) (node (lf 1794139) (lf 108859906113544) (lf 1794139) (lf 1794139)) (node (lf 3162383) (lf 891795194289242120) (lf 3162383) (lf 3162383))) (node (node (lf 819742003734659206) (lf 1008922874092453972) (lf 999892583147356202) (lf 819742003734659206)) (node (lf 140200686117047) (lf 1026937269984591930) (lf 140200686117047) (lf 140200686117047)) (node (lf 53332555735073) (lf 137998775877654) (lf 53332555735073) (lf 53332555735073)) (node (lf 3522875) (lf 828743704692031500) (lf 3522875) (lf 3522875))) (node (node (lf 14966579355) (lf 864776894657544220) (lf 14966579355) (lf 14966579355)) (node (lf 1035937878814244998) (lf 139651399532616) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 61030076801099) (lf 1130494776941264932) (lf 61030076801099) (lf 61030076801099)) (node (lf 3441003) (lf 972854492708667404) (lf 3441003) (lf 3441003)))) (node (node (node (lf 2483101701) (lf 1008900883859898412) (lf 6272640667264605274138) (lf 2483101701)) (node (lf 59926403964965) (lf 109962706092076) (lf 59926403964965) (lf 59926403964965)) (node (lf 121510330785989) (lf 9371972930014716657754) (lf 121510330785989) (lf 121510330785989)) (node (lf 1007675) (lf 1130525565414785092) (lf 1007675) (lf 1007675))) (node (node (lf 1695919) (lf 954868683179196480) (lf 882795692287361060) (lf 1695919)) (node (lf 135802505339063) (lf 8412670160794827784246) (lf 135802505339063) (lf 135802505339063)) (node (lf 9224371956933029675210) (lf 1130485979237498892) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3162395) (lf 891802890870751240) (lf 3162395) (lf 3162395))) (node (node (lf 50031738707987) (lf 1144034161448697946) (lf 972888582535184458) (lf 50031738707987)) (node (lf 12953575613) (lf 125351439925306) (lf 12953575613) (lf 12953575613)) (node (lf 15369789635) (lf 1130514567211335702) (lf 15369789635) (lf 15369789635)) (node (lf 3342663) (lf 828747003226963980) (lf 3342663) (lf 3342663))) (node (node (lf 2886000675) (lf 109961632350236) (lf 2886000675) (lf 2886000675)) (node (lf 119310502125765) (lf 9371954905720602493000) (lf 119310502125765) (lf 119310502125765)) (node (lf 13503516619794991923246) (lf 972867687720615972) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3408249) (lf 855765297221861396) (lf 3408249) (lf 3408249)))) (node (node (node (lf 73735) (lf 12214951990) (lf 891797393983979546) (lf 73735)) (node (lf 3154468903) (lf 139649520484396) (lf 3154468903) (lf 3154468903)) (node (lf 6376022087) (lf 9371981942711529554020) (lf 6376022087) (lf 6376022087)) (node (lf 14093884496544902529086) (lf 138003205521488) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 3422740499) (lf 981894678989979720) (lf 855785095410728998) (lf 3422740499)) (node (lf 136902151184567) (lf 9371972910223507357750) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101305045) (lf 1130514566540247052) (lf 15101305045) (lf 15101305045)) (node (lf 3227943) (lf 108863999754248) (lf 3227943) (lf 3227943))) (node (node (lf 15944730714125) (lf 1117018059967332363) (lf 7453376426261984362564) (lf 15944730714125)) (node (lf 13624729795) (lf 116561118134336) (lf 13624729795) (lf 13624729795)) (node (lf 15369789605) (lf 138001058578458) (lf 15369789605) (lf 15369789605)) (node (lf 3490133) (lf 76971182915596) (lf 3490133) (lf 3490133))) (node (node (lf 6778298403) (lf 8412670146501176623132) (lf 6778298403) (lf 6778298403)) (node (lf 1695823) (lf 139652204838996) (lf 1695823) (lf 1695823)) (node (lf 2007267) (lf 134701315129382) (lf 2007267) (lf 2007267)) (node (lf 3383707) (lf 972878684514615316) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1400971) (lf 100064887128118) (lf 108863999754272) (lf 1400971)) (node (lf 1581201) (lf 9371981911925203976236) (lf 1581201) (lf 1581201)) (node (lf 8120901705) (lf 134700509380616) (lf 8120901705) (lf 8120901705)) (node (lf 3318163) (lf 675621309442588680) (lf 3318163) (lf 3318163))) (node (node (lf 10182981046450943836164) (lf 15033491552) (lf 8191246172719034187814) (lf 10182981046450943836164)) (node (lf 35738356244535) (lf 981894675969933370) (lf 35738356244535) (lf 35738356244535)) (node (lf 140202833862815) (lf 1130496974890811412) (lf 140202833862815) (lf 140202833862815)) (node (lf 3375413) (lf 972886377069330440) (lf 3375413) (lf 3375413))) (node (node (lf 8117414155484147122316) (lf 774704901707366428) (lf 999910174259544138) (lf 8117414155484147122316)) (node (lf 1026937276696404162) (lf 9150566950839874437184) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15503777959) (lf 138000118136864) (lf 15503777959) (lf 15503777959)) (node (lf 3440993) (lf 8191120057635816423436) (lf 3440993) (lf 3440993))) (node (node (lf 6912532515) (lf 9371972895929856196636) (lf 6912532515) (lf 6912532515)) (node (lf 53331750363153) (lf 15435907174) (lf 53331750363153) (lf 53331750363153)) (node (lf 2007253) (lf 134701583564842) (lf 2007253) (lf 2007253)) (node (lf 819740903148535836) (lf 6272631657866327261206) (lf 819740903148535836) (lf 819740903148535836))))) (node (node (node (node (lf 1335431) (lf 1144000076319801372) (lf 8191327228716233981974) (lf 1335431)) (node (lf 58827831894059) (lf 1035922479140782124) (lf 58827831894059) (lf 58827831894059)) (node (lf 51132995624981) (lf 9150621005030519259220) (lf 51132995624981) (lf 51132995624981)) (node (lf 206716307161176) (lf 1130511271360757822) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1187975) (lf 7114014731) (lf 7231889378995314442276) (lf 1187975)) (node (lf 30239992635415) (lf 8486403093894271664182) (lf 30239992635415) (lf 30239992635415)) (node (lf 52232909840411) (lf 16442327048) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293455) (lf 84664543035400) (lf 3293455) (lf 3293455))) (node (node (lf 14564139157) (lf 1117009264881107028) (lf 999903583229689918) (lf 14564139157)) (node (lf 140200551833759) (lf 1144030862041055290) (lf 140200551833759) (lf 140200551833759)) (node (lf 123710025212121) (lf 747680009770287126) (lf 123710025212121) (lf 123710025212121)) (node (lf 3375425) (lf 7453151215494289850380) (lf 3375425) (lf 3375425))) (node (node (lf 999903581552459926) (lf 1026906483658801180) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 44535120453701) (lf 954873079279550536) (lf 44535120453701) (lf 44535120453701)) (node (lf 109412288176133265261609034) (lf 101166076616740) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3244399) (lf 6125012668180596998164) (lf 3244399) (lf 3244399)))) (node (node (node (lf 4630618117) (lf 1035922481355735084) (lf 7010528444612839030810) (lf 4630618117)) (node (lf 11068532857727317475340) (lf 8412616112101741101100) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 119311307415701) (lf 1144034160576118874) (lf 119311307415701) (lf 119311307415701)) (node (lf 1007709) (lf 134703462613062) (lf 1007709) (lf 1007709))) (node (node (lf 2214731789) (lf 1008911876090232843) (lf 8191246171619522560036) (lf 2214731789)) (node (lf 105015642841255) (lf 8265123229802647207990) (lf 105015642841255) (lf 105015642841255)) (node (lf 9224371956382669815962) (lf 1103472078054785036) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3375389) (lf 101166210138120) (lf 3375389) (lf 3375389))) (node (node (lf 85232590957989897410068490) (lf 1035951068926492768) (lf 12348932176) (lf 85232590957989897410068490)) (node (lf 1597507) (lf 1144040757645852730) (lf 1597507) (lf 1597507)) (node (lf 1035953273856082082) (lf 1130525562327777302) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3162443) (lf 7453178237092054122508) (lf 3162443) (lf 3162443))) (node (node (lf 11476967587) (lf 8412616103305648078876) (lf 11476967587) (lf 11476967587)) (node (lf 118760746303684) (lf 1035937872572366920) (lf 118760746303684) (lf 118760746303684)) (node (lf 974947) (lf 137999716040740) (lf 974947) (lf 974947)) (node (lf 3506553) (lf 972858889278324756) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1237127) (lf 981884783385329718) (lf 891802890870751264) (lf 1237127)) (node (lf 7449468967) (lf 8486457131592242069548) (lf 7449468967) (lf 7449468967)) (node (lf 6375923735) (lf 1144040757645885542) (lf 6375923735) (lf 6375923735)) (node (lf 140204511772894) (lf 16845226064) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 10403111059) (lf 1035937874518523976) (lf 101166210482214) (lf 10403111059)) (node (lf 34638576115755) (lf 1144014369366818870) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510338139) (lf 1130525561656688652) (lf 6510338139) (lf 6510338139)) (node (lf 3457321) (lf 12348932104) (lf 3457321) (lf 3457321))) (node (node (lf 10478164982626875817996) (lf 1117019160754192486) (lf 891820485741428804) (lf 10478164982626875817996)) (node (lf 15235375299) (lf 126456722931776) (lf 15235375299) (lf 15235375299)) (node (lf 61029808365639) (lf 1130512368456482842) (lf 61029808365639) (lf 61029808365639)) (node (lf 3424599) (lf 738667310071709708) (lf 3424599) (lf 3424599))) (node (node (lf 303109) (lf 9371900838335818137628) (lf 303109) (lf 303109)) (node (lf 7449747535) (lf 14630600794) (lf 7449747535) (lf 7449747535)) (node (lf 2023651) (lf 1103503965637296166) (lf 2023651) (lf 2023651)) (node (lf 3506559) (lf 891794095449096212) (lf 3506559) (lf 3506559)))) (node (node (node (lf 9887580933094851559428) (lf 105562176487482) (lf 999903577189629984) (lf 9887580933094851559428)) (node (lf 483379) (lf 900819985864540214) (lf 483379) (lf 483379)) (node (lf 66526963769417) (lf 134701180551176) (lf 66526963769417) (lf 66526963769417)) (node (lf 3547567) (lf 747678904554258440) (lf 3547567) (lf 3547567))) (node (node (lf 14295474325) (lf 15301959780) (lf 972868786359828518) (lf 14295474325)) (node (lf 35738356211743) (lf 109958276907066) (lf 35738356211743) (lf 35738356211743)) (node (lf 1008928926708908190) (lf 1103489670777962516) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3506485) (lf 118753162035208) (lf 3506485) (lf 3506485))) (node (node (lf 2214846487) (lf 8486276978811053899804) (lf 2214846487) (lf 2214846487)) (node (lf 1026937276495052932) (lf 1026926275271098432) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15504023753) (lf 138001460477984) (lf 15504023753) (lf 15504023753)) (node (lf 3375461) (lf 7305766414088694906892) (lf 3375461) (lf 3375461))) (node (node (lf 30239724199971) (lf 1144000075715657756) (lf 30239724199971) (lf 30239724199971)) (node (lf 12396644407632502259728) (lf 17046683754) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 991351) (lf 134701583810602) (lf 991351) (lf 991351)) (node (lf 864776894657298443) (lf 828753600967917590) (lf 864776894657298443) (lf 864776894657298443)))))))
set_option maxRecDepth 524288 in
private def p38509 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48aa921c19324854b9e03a863b25cd4ba603a863b006600d46668cfd25cf03740b1814aa5cb0a1418382e6a5c71f5c3ea921aa5c3354c2cd8d608a03140463c52df9bfa4b7622f8df2a57b0f9c1f192bca5b713a469f52d98c72066415a832aa5af037492752d58142029c91e52d3a5a64b54659815119714b560ac815319cd4b4e6758d4702ae32f2968c63906560b5419352bb84fe4aea955d2ab1a2605f468b46758cea4b32967c10f01aa033467352cd80b61a7436c809b0b6a0812965c2230136499437246e38f861b8a964c63b1bea471c6f952c78f661b5a962c10f1a494b0e36792c18f661a1a338c67125014afe31d83e507d24af66ea91c71ba14aee14891f305cd4ae63eb870ca56f02d419552b58c764ace03c83d0a5630a44957d2190c414ab6039808ca55705fc0c28d46a5531be414852a79baa159471e52a58f8a1a3a951c63b1a9e35842b291c71abd467e2e88643233e1ea2950c6970dc6026c09a82268d031a0432c529f8d02486a94ece41252e396a925c5d124961dfa94dc04901114a663e286e4a52f0fc4944529582fa054c04d807f25271a5c3e1868ca5230f941f48e3c8cf71cdc04d867b0d414a3e34d809aa51b1ecc399528b8c760f42944c63b0c72141a943c02904614a162cd8347093e0f32921c07524854a0e8e38e44a5031abc087527f81aa49da93ed279013549de93b809aa4f71ecc35752798d5e1ecc34d52778cea1a7293ac59b1a6d49ce036806f1aa549c63e186aaa4a701649295241a4821a0a936c26d00c20acc10452678f421af270ec1c50461087e10f91ad1c39495e19681a6a48b49a436551ad8c720ce41598322843f087c6df8de5042632ba33ac6750d62043a10fc21f049a495a671c32d05320c8a36ac073011519b60c2810e8cd31f0c36a421f843e029c8d6421f99c6364c05f826700d6191c322926d1c02499c8d680ad033a06640ca8e631a8635ac0ba815301aa016491d92450c72494404d82571bca082414c810f0d561ab4334866d0d961ae40d4813b0272138410f89fea35b099c31c91aca4cf099c31c9267235b46b4193526799c6495c6c98029249e35ac0a9926d1c02191c12981bd1bca095c02d802d017e4914035863b016a06740cc83d51cc6350c728923b01aa127c933526f8f8a1ae2936cce324ae364c05f924504ce01ac119863b0c72090c1188dbf005200b401e924f1ad6054c03e868d0cd21adc8d68327016a06740cc83d51cc6350c72880d5093e04ea935c3ef0a0d49a63e1872ea4cf04ec04d86b924cb1f1434c5257a4ae3872931c6cb0351494606a9250a4c318e419380b9065a0f5c0d3809b24821b2a92fc63b24bb01d40a4523fa47e054c0398ce2a4b718e492cc267065548de2f485dd00be01841679236a4af18e41338339064e49560508278a4a7035404d92518d2e1a64334866d0d961ae40d484df0275493e0ca922aa49b1aac3e186828d4b1b343e286a4a4971f5c3d451ad867238720f8c07703e11b6e03c91ac8cef19dc36d5249893e49223cac7cb0f2949261e88e50a48f1b6c04d86770d3d490e31d924283e309ac11641eb83d600640f8524582f618ec0be817f1ad6350c03a924381be0532920c7c30d2d48fe0a7815102a63444671923d808e022291dc63b07ce0f8c91cce49238e394291bc639015a02bc1955235837a0822919c5fb0cae46568ca861ea463018c1a78396a45f006c01681e8a45b180c32b86818faa1a043e3c7c70c8548ae31d922980ea05328cbc3f10a0d0c962fd919686470c9405983228e1702d4193467f8cfe1c2a913c2e70e1a1a043da8620a3e747cc3865225838e07242f8500583fa4012911c60f2443122c90fc5f305b618b290ec0eb0245486e2fd91f8a3cb479438652198f6e485e3e586f88cfb1ee433e92158e460cba909c6690e8e0fea908c60907161192907c6130be60b64316520d8c2617cc16b862ca417070c01752098d021c7a903c6070cb14816340871f0661480e19882a924031c7c8ffc7d70e0547f60d18330a3f703fc0b951f98c6219628fbc6fb066219f439151f58faa47ce3eb86f6a3e30a4c8d8c64323621bea8f7c6c30eab1eec3aa47638ec61f5c35f51ed8c72183c33051eb8ed21dec38a51e98fae1d8a8f3c76323cb1f5c3da51e38cfa1c1c15451e189461eb62e887670f761eb28efc4650ea21d6e3eb875aa3b347642f851dd8f761bea8edc27704e202e28ecc029005614fa8ebc2ef0c9d475630f851b23a71ee43dd8776a3a3181c18082a6a39f11bc8e6c4050851472e00b802b06f147261768a16a38f01e41f6835707a9471605080a509fd470e1f8819b09fd470631c91bf85da193a8dec063072546ee3d086b0a3730e548dbc56f0ae617c28dac0ab016200ba8d9c6430f0646c63dd87cc838707040e185f0a35f018c1f68392a35b0fbc1ea51ab8c1e13f28d4c3d907f9469e2f9860f0c59469631c8b42a3471f0c3a34501993a127c65544fd8a0202d427e51a18c860cbc3e487cb0e41467e3eb87c684530714114519d8c4215348cdc7b70f031f2c3c051998986128a8cbc6210cae46563da91938fae1f528c8c47f0c49463e3008622a31b1044209802ea31718dc14282f705c94626261863509be1024250518788ea11dc5a6518588ea11dc54d518396fa11cc5aa518183fa08528bfc38b0765) (ReplayFast.packedGroup 6 0x9e2439c0c51ac521c66ab81411a8e21c40c092ab056a356a438c6470c8a03ac0b98d5702820b5443892d30cb2352c0648073053226446ad89b1057209946898e1d04f201649678d5324e608cc3588259036a1e8443949b19a9e084c63c49918c8e191407581731aae050416a887125a619646a580c905320acc15a82671a9e344c13c805b03664b3c11982470d62354c93987a104ae21ce374822290e318bc31c89b113fe2684381c27f05f64be232cc0730192093494d4309a62a1c8a0d5c1c504d208c20a0c6470c8a46940a081730c721c0c32c81ab060e27fc31d8c3f19ce17542f380f3184a11142428c5309fa137c6b441ab8c8e19148d2814102e6339c32c92f326060bd419e85d50bce26440798abb088a04741848d128283283c0cb922b019601d431d8149029e196438191a5261a21cc0a0887125e6060431c810f0d561f0c36581ab15bf142427e4a0f8cb21c0c8d2930d10e605049218a0f06123432507c63b158618e42748ade90e718e40a08adf248621cc8cc932290e7490c97993031a3607641398a0e8283490c979930310e618e418392fd0282348491a931b1a35050692192fd266e028418380750c8e191431d8141029605e499a807500920236126808c828302849218ce500ea18e400b8141266a27fc0ac8cb7049a022299bd24325fa21cc91580292666348499193359a36084c63a533384ca0822998c6212657190c3db87cb0f914bf6150828526564bf40ec932f85224cb637e86df8f4e1b7c10a532ba5e609cc98153298f4e1b7a986c6590e0621cc97993030c724c341838d472486345c1508d73246a35bc98dc1d904e629ea920c09b2482019a986d1a51a8e33ac92183091a2d21d60bc814a86130334323865925e64c0c17a833d0e0618e456f830b061221d443891a50c5e043c16d81230d622b7423587a104fe17ec31186e90f6e1f2c37c870f05220bac0e981d90445469632c87030c76469403a80dd029648ac0cb864725e64c0c17a833d0c8a18ec31c80ff05b6047c290930d060e30fc6128c6318a611c426f8e60a61b18ec31c8adf15862aec56e84e908e239828d2c65905ea4bcc98192a91a2603ac6ab82db234921ce31c896d060e21ca8d2c7030c72469456f8add25b709fc98d8292a34b1c0c32c8639050a0c1c1528c630ecb4abc14947038cb24bcc98182f50eca1c0c68991a52553191c08c833ca34b1c0c31d863919ce46946b484fd0c8a17542f392a91636121422252a98c8e19140b980f31341469631d8b2709d24692381d2430eca469432c870301ba48ac8ccc1971a7e194c6a147038eca490c54391a50c0e19142ea85e70e061114954919916814aa631d8b27234a18e424184fd25b51c0e9218765150e4694303865925e64c0c381829b261a0b6c5a092a9264311ac09152a98c461edc63a87cb04264aa2381cb1b0eca2a1c8d286070cb24bcc981827d05564c3438182db0fae2d043da84710c451d9654391a50c0e18ec593865925e64c0c17a862f26424ca416d8b4123322c6c20384c508e2188c3db87cb0eca13a42515199a34a18ec59386450baa18bc2f3844508d612143118b2f081213a43db922723314ca6323833ca6431964979930305ea191c9908b41264f0b6c19e53218cb22a1c14e91a524b64c6e38087290f824c9292dc0eb052548d613292349523474c28e46598cb2496c9888d5b020e4c6c091863b1c0a2c9c8d2863915222cbc27084fd1c552a462488a9105b94c6e31d8b27234a0374915819709d238aa92dd25b0c7219641918a918c762c9c8d282db15222d0256ac6470c8a02cc050932104f12b3631c833906452a4699287b50fae1f5498d4659a64e2b5432c8acd06722a42566c6590c5e09fc173870d0e2e1f5c39487b50fc24ca45668adca65318e49928ade959b18e456f85d50bba18bc316849125e22b32993ce0515aa1964548863915be18bc13f82e70e1a1f5c3da932505b62b72992c5fb0c41496e92d81951aad4c8e03a863b029a052432386450052005c06e81e9264309340bc531f8aee083a97bc7d9244f1f2c3b24659a44e181c142862f25ee0b9c38687110e2e1f5c3dd87290dee1c1c3f08291054e07840fe9321263e1962990c62f240e4c842be863b09d230e2990c63b09d230ca97bc6070c5e18843db87cb0e1e4b92913c2850c5e18e497b8c630c02489a97bcad50c722e1c16d8e051aae49660ca925895ab18bc31c8ad5050a0b9c38687170fae1ca437b87b50fc24c7499092f7052207842c28c5aa5ef18bc97b53218c5e18e46319207263f18e4631863b09d230f298ec6010c412b5631c8adf0c762b0c56a8add065e1c9c39487e1263713a490d53198446043c93d86e695ab18bc13f82e70e1a1f5c37b829103c2161456a5205a40a1c3298bc2d505994c563dd87b8a6271a7c04d53119ab6490c696530f85aa0cf2986cd292617490c6ab53098ec21dec3ef47538f961d4a983c27f05254c161ea8e22a5f708c46f552f3865a4bec97991a4a6074bec57752fd8c724bf451053019a9e356c2f485dd1a260b4c15092fb150d4bfe19c8d56a5fb29ec1838a0ea5f718e497d82f7060e2e1a97dc63915be0bec54852f9a5ea0b9a97bd2e525eb0cbc904d2090e194bce1808a86a5e318142728658a5df09fc14852ed9c460f9471652eb80ea08bc11680290166)) (q (ReplayFast.packedGroup 6 0x4cec56a809b196e1a5c01987c30d1a084c68d8b871a4a4cf40a5814f00fa350c10e865315154c661f5923a952704b40ef819504264d14549821326964d0492181950bd217740f982d3025a077c0cb817b00ae4c6499a87a126a64d440cb8d93268e398a9a9c63b0c722b1c17d8a82a6a3015c109934b025a077c05a817b032e4d0492181950bd217740f982d326324cd43d081b700de029c31d859b26a20f44727535184ba4d0492181950bd217740f982d302f6015c31d863907d6194c04d8ac70d361ecc36b82050aca4d1c9a4cd87238e36129a3c6d10d6205ec05380570c76043c06584df0296053c0d453198c8a18e49a693530c8a18e46dd8dbf26a236ca549d35704264d2c9a09243032a17a42ee81f305a6065c31c8a93268e4d249a69355263236ea9abc21326964d0492181950bd217740f982d3065a4d1c9a4934d26aa366c13992eaa6ab065c322863926a72e1c6fe8e011bf24d4629186530a2a2b429a7c7a10e354d366bb8b871add4d2e06180c51b154d2612e9341025a077c0cb817b00ae4cd43d086b10da21c6c18892571b1e194c6c9525782f6029c02b863b24ad4d1e9a0812d03be065c0ca817b014e015c31d8d7f1b4a030c5c38deb266a1e8435886d124af043c0d380cb24ad4d0609681df032a4d041508213268b36949a1cb871bd602d4053863b1c5a166c1e88e22a683490c56a8cb70066065c69f9339032a34b412e8d17018605ec02b80b32676026c34b87c30d961a3405080a70c764cf40a5814f034e01f499fc32d046609e299ed2431a2e0374672815900fd2b5692181971a7e4ce40ca8d2d04ba345c061817b00ae02cc99d809b0d2e1f0c36592e70426346c56a8658a67701bc0358d25261a32da99cc63b07c60f9c69b91c71a69495e0a7814a95ab053c921817b1a36345c92b8ad4a66f05ec05080b30c8e094c6b7925704f14cd612b81b700de1a7436c809b040a16bc91d8e62a4b318e492c532f81aa061403782e1054204e4386927b0d754996008809b24ca19aa990c7710dd54c6e15a8acc970f06fc5c353198ca636fa39bc71d0e6d4c5e12a930d1b86096c6f2530d80e6091c11652bfa57e3792981d29301354bfe34c809aa347026c1ff91a30d2d4be60618d72a4db033c0668d4f2486348291ac077035533be064827898bf053c0a9865919952e1e03b8243045d25b696181a6918b06f4936487585c204e23c5c057017a1e2a3dcc033006a33bc32c8cb28f1701f4033870fa5821a42386c0d5021d1c0e17082208df7130c20484df09451b7e31c85d48c47018491a45d5832a0e261338326851f01bc11041df90e2077c2da81410baa07bc92185e90bba0a3c05680b3032a0b4c2bd820a851f21c499181df851e21c492186fb03be01d40a086470bd217741c493010bf64c0c16981f30356094c973812308d6188c36f87bc8df721c40a0930105aa4c0c92185e90bba0b4c0a4c0750c8e191431d826504f2028406481490df348ac06e81788bab490c2f485dd005206f492782d28b6b01d432386450c76005c026804910e90a3e147838889d70bec197438983be0504438930105b20b543178b850e062d02147c1e103b2074c0e8814110e24c0416a81df00ae490c03a86470bd217742fd932507121ed43dc827f051e1f5c3dd8aef14422cdc3ea872306660cbc06182f503020c0c16981ab0b6a094c9738cf687130504438930103be4c943dc87bb0eee1c8c3da87d70faa1ef43d3873b0f6e1f2c38786f90bf607840ec81d303a20b5402b924300ea0a642ea863b0bd217942ee862f052603ac091846b0712030c37d832f05ea060418182fb05a62c9c44f8b370ab60d8c1de8aff0b6a13ac04d869b0f661abc0d58d25019a4b12275c4eb0caa0f7c1f483b28b6b227c31d8b270c5e088c37287c50d3215ec04d8b3b09d616d432a46fb88d6175431d85e50c5e23145ba8aef16fe0bac173855b04b2088c0c083bd0dca2d4c3e286990d9a026c0d381af09d6131c1fa851a871321c49218141053218bc68b8333019a231457782eb05ce4bfc12c931883bf0504438930105b20b54921863916862e1c631827f03be0e2414980eb02460ccc23587270c4a1ca43e0438983be050443893010c720b545c386fb0f761c8c19941df828221c498086391686490c2f485dd26060b4c0f9827f265e18bc0a08871260218e45a182d5170e0b6463192f90302030c17c92430bd2177498182d303e609fc4b6896f00ae01d431d81df03a607640f08c5b261a1f5c386878b05d6088c37386e504ca1ecc3e286870d3215ec2c380670136082c62f83d7005a0e242fe839507aa4a442b6530d8dee1ed4149862501d64c8297cc27f25f14c0e0ca826725a14c0692185e90bba048496b82cca5ff06340c5921b05ce4bf63ec92cf8f961c3a94dc057018605fc0d3810f234b49ec36751998f421ba2439c19504da0c9a438cc7910e64bfc4384d678e660e42438c873028217a42ee8871262d339e13981e890e321cc43892a919cd283e3a7871d0d2921ce439887119ce047c6ab48739ace283c43983b11ac538761a78392941f359c31c8267064e06640ce8d1308a635a2439cd6710e2339c0a085e90bba21cc1658119260121ce02b8265141e21cc03386870f661d2c6b18d6b07be0ffc28c8d46941f00cc01b8cb91363352c4c8c0c9049a) (q (ReplayFast.packedGroup 6 0x1abc66287b30e324c346e1825905c20c32046c10701ae067c2da80c302f602cc02b808d1a9e372c0368dc919d63314940814f02a233cc96a8233261a370c12c82e10cb2365c08f8037036a377411086e70dca1ecc3e286870d9a019c23981aea50333ac66280d71a9e030c0bd80b315aa0b849868dc299d7035c6a7806d0b6a030c0bd80b3014e054c0d38ad50da20b843d08dc30d2608b4119803300f92b5606a806d24da04e2046c0d7018605ec05a80b3015a015c32386450542356c95e806d01aa2b540a7817302ea069c02386cf0da24c343d987a11bd619bc343869d04ae026c046806700220e741c3833f07263882046c0a1014e00dc0468da495ab0a8494045b58c720cb42da829906462b541508ceb2503387406b8107033e18ec31c92bf09fa142494052bf8142029c018803301163332940c0d71ab6030c0bd805700ce1a1c3d986cf250206a295ec0b3014e06c40db92faa5030284053927d82a2054c67e86d9199933ae31c829906460a84061817b029e49f40d486cf0f661a1c6758e1d9c4e0e7405a80ad074e0eb47108e1d1c3d49f606b863905320c8c083819f0c762b7a675c6470c8a035c0ba814f0c720a6419182a11ab6041c0cf84dd0186015c033803719d549b631d86390d721f14366925795be06a256ac32d0c7216d414c83230186035c0bd86470c8a353c6e5806d01aa0bdc1808dc915aa053c0b9813901fe047c35c8b1f1bba1f14366846d03512b5606b8d4f0142029c31c89a502a2054c6798cc50db3011c04545b5865a030c06b817b014202cc02b85b50b5e353c036870d0d561ac43e187a10d1a1a7495f809b15aa365c01b8279262e08cc36c8cc495ab035c6a7806d065a030c05080b30cb209e46628233136300cc36c45af81ae02d4053863b0b5e077c1098d4b170e35ac1e892e08b5f015c0bd870d0d621e8435587c30d1a26c456a80c3014202cc02b821304f208cc92b85af04be464292bc06d0166029c0d880050462331c36cc15300f916be34e806d02f6026c36c863b0c7208148c885af259a30fc5a1813313fd46467008b871b7d2b5602b817b0e1a1ac43d086e90db21a7403680c3014202cc0db82570136081413c82330446088499a85af05c2067471649b1818605ec05080b300ae26c4036870d0d621e8434e86d90dd2084c9868279132208cc6cd81b704ae088c04d82050b5e36fa2dac32d01ae191c32281750b6a26c403686470c8a035c0ba805702f626c438682130d5e1ecc35d80d5029e2b5409d849f19d702cc98689911b76366c0ce932f1b4926c606b80b3042626c256ac6470c8a035c0ba80b304262a4c4c88dae952702d4053928a8b6b035c0a780c3020e05ec05a80a700ae18ec6a7806d01aa1c3435886af0f421ecc34e86bb027204ec2da83d11ba916d6036817b0bd2177424f8de1033a0b4c6e592f305f20f0c04d40d782f602d405980a70c7617a42ee9243032a065c5498ad5257a035c16992f91b9637846b9935b26b2370c9758231046600a4016814b07aa053c6ea80710b6a4d4c9a3930d0f423314349807c8b6b4d6c97c81a725361b4493687a119e61a4c973807d1989035e56a923526c2086c98c80d6843701bc038845f2591035e91a92bd15aa06540bd8057043637ac6bb80c30b6a026c34d80d70f66000c94045b5a46a4d5206bcad5246a35dc0619361257a05ec05080b3014e015c31d86970d361f0c3d9868d0d961abc087925701960cb40a5814f04f2035c119807c84374d2c95e8ad5032a05ec02b821b00064ba4087825924f9086e9a592bd15aa06540bd80a700ae18ec10d814b0196043c35887a10d3a4d9210dc14f26c206540bd805704364d2c9b280d7a57a2b540ca924302f6015c31d85e90bba18e434b869b0d3a1f0c3d987a10d061b2c3578067021e033406b85b5268e06a42728ac7059a0b646208293243246422daccbd25ce33aa10dc14f246a04b40ef817b00ae01ec05e93670466086c11a809b0d2e1f0c3659337037a16d40f45367817a06540bd805700fa1a3c3e2869926cb026c9b1c25926ad4d8691a92bd15aa065c0ca817b014202cc05380570c7638ac6c78dfd018601bc12c936101361a5c34d87c30f661a3436586af24ae043c19680cb000603340a58d0d04f2053c973823300fa337a9b0c1970c764d7c72791c71c8a0f6c72d535f87ca398a95ed2bd032e0a645498de1246a37f409681df016a02cc05680a70c76082401683d51cc64b762cd8e4ea57b2a4c0ca817b016a02cc05380570c764b7497c8dcb1ae64af49ad93591b864bac1188233005200b40a583d5029e3754038935f0f8a1a3c03e930d19894d7e34c86cd01360bf40d35359952604b40ef935926bb37542cd8de4a6b700cc01a8cc525ce33ca9acca9315aa18ec8e3845f1ba14af631d92bca6af096c716535584c238029a8d34b01354d1631d8daf238e117c6d552dda5ba0a6456a80b5016602b4053863b0412083c01683d50aee117c71e52dda46a0a6456a812d03be02cc05693450b36083c2bb92dca68b0a6456a80b3015a083c22f85771c914d061d18390a67b1574105533b8a2a0ffa56ad2431526348491a8d25025a077c05a80a70c76350c2cd83d11a6d2a4e09681df032e0654921817b0166029c02b863b0bd2177431c81f305a64d045498d171a5a34fc061825d2672) (ReplayFast.packedGroup 6 0xf440458cd7093e337a668c08d246a4c1497380d724e605ec05080b3015a013c0238cc7267e33426c1c08d246a4c1417a92e701ae49cc0bd80b5014202cc05680a70c76364c6bb8d8f267e2a4c6c1835107a94d360a7808d01ae02cc05681bd0cb2082c969804d0af607ba9a4c0d7011a48d493992e702f6015c982809b0d3a1e8438d869b0f661ccc05080b3015a0e449a3c55d061b083c13c8299065a0c3299fc05701361a743d0871b0d361ecc39986990f8a1b941d1834107221574105820f03620a64110933f06194d0e1968278a683023491a80d72673077c99bd2e11ad54cd62cd83cca62f035c04692351aa605ec02b819b1a4a1c3456a82f7034d27ae31d86390ca6127c4f5530584b24d5297dc69b0f661ccc19f802d00ae0e8c99e8390a5f30a6410452e787d20f6c72f51a38a2a468a56fcadf07fd4b368d68d28a5974b043a552bf8b360f221e2c25905c20034007813f078a089a152d2b51c790a76152829d233d4af68e38e4ea523023491a8deb01ae49cc05a80a700ae18ec01b81b50022088c19f859b260949469488e4907c23942924ce2b033634b291dc697013538de2bd81ea95d3145457443eb85c22c82046c08d03320fac679ccf304be09846e54cf39bca097471643eba69602340cc8cf30166029c1f58de51b2638b47318e371c0208c40df82131b7d38de06b8d6b00da05ec02b923b01361a643e286e50d7202d405080a70c760b840db8221046648fc924813c87d74d2c046819919e6035c31d83eb1bc238ac6b492511bfa0b8471b83e507d24a0e9418e4e9c6f49446fe81b701ae35a4036817b016a029c02b863b01361a6434d87c50f661b9439982270b36393c8e383d51c8a0cfc1a88565268238da928c0b3014e08c44d8c1bf042636ea1f5c3eb2696035c0bd80b5014e015c31d89b103be353c92892731aa64b8404d859b238e0f5434d92a31abe0cfc1a887b31aba1ccc9a0525181ae37be5c382131a9526c692889b11ae6084c9a649b187d64d2c0bd805700da026c34d87b30e6649446f7869d0f421dbc34b87c30d1a02340cc80d70166029c95e92cb0ca64afc24f8df5045a4c3411989b119ad4b2e03680b3014e37ac116930d046626c466652bf82f613b428a8df901ae02cc32386450c7618e49868b8702ea27ac0a9821319814af632386450c7618e46e58dd51b86194c24f930d02ea33140a989ea9bdf02d405980a700ae18ec1e083d5005a0cfc1a882311bde370c95e92c8a4a30fac9a5817b00ae01b404d869d0f421c6c34c87c50e8202340cc80b5014e18ec1e89250a57b15949a0525180da0fac0bd82a31c46127c6eec59b07950a8e31d862f0c72194c1708b2b06262d0c24f849d093616642c88dd505370a8c14d919e952718ec5498d7e9acf166c5934a939b0e0b842cd849f164d023604680b3014e34845498d25046206fc1098d1a952702346a1808d1a42095c6798d3f2672035c689806d02f6015c5498d37093e166c68b80c301361a643e28741079533ce04680d70bd2177431c819d03360b4c6968d131a42084c68d8b871a4a0b846a18cf303fa2a2c2d68a8699e702340cd8d2101ae344c0ce8d2d0426346c5c38d2505c216bc036825d1a2e030c0bd80570c7237746798d67167d37766a1863b0bca17741138b3b0dca15e43e291c70d3234dc1f2809a9acf066c0468d211a86035c689819d1a5a084c68d8b871a4a01b412e8d17018605ec05a80a700ae18ec2cd85b31a6e026c8e383d50d3634ec69a833f0f660e9c6b34cf38c7617942ee8d430af2166c8e38d368b5f02cc05381b1036e08c4692408d8bd21774083808d0b5e33cc6ee82f505a64942945c63b07ca0fa49a4525181ae351c10982a104ba05ec31c806d26964d340db82e115160c3438d87a1259a364a6eec08d1afe02349408d8f0b5e035c6a3806d02f6015c1098d7b269a49445664cf3811a035c67992811bba351a940c19d1afd37760368cf3065a16bc046817b00ae18e46c782131bba0c8c9a6925185324d2c12b8d9307d649fa6eec17b014202cc02b92bd1b4a09e45c38991268608cc6f58ccd1c5a095c05e83eb2595365e3e587ab0ba133ce19685af011a035c6a3806d054209740bd80a10166015c38686b10f421ba4109934d04f206dc17086ab846608822dac50907fd16be6b9808d8b6a02342d786ab05322b346e446ab8b6a02342d7819d1bc2035c6a780c302f6015c38686ab0f861b2c0d785151bb133ae1a7843f06f1332e11992d48b5f16bc14c819d159a386466582131b41332e06b8d5700da030c0bd80b5014e015c5c38c5f1bd2494412b809b07c64a2c70745af833a030c06b817b00ae332c0ef82131a962e1c6a993350f421b446ab81a70672053c2d74ccb81aa4a6c0a781530b5e084c19c8ccb0cb23682046c5b50186035c0bd8057011a33ac6ad80d50e1a4a6c355814f02a61f0c70e8ccd0d06019c32c80371b4933ae0bd808d19d616d406180b3014e015c12e821319e608b46cb80d50e1a4a6c357814f02a61ecc38c830d05c2331c32c8d9a9b2f035c05980a7045a49cc0bd805703be354c0db8d631ad60f7c2cd809b25461a6c963820499e733ac04682130b6a035c32386451b2e352c126817519e5365e06a929b029e33ce13985ae99d7023408380d7033e16d40bd80b300ae353c6e5870d19d6)))) (q (q (ReplayFast.packedGroup 6 0x8940ce808d246a0014355d3051a610016112819b0266022c06b808d246a49cc0bd80570c76026c34b86990d361f0c3e287b30d061b2c35c86e50e821abc11a82a5238e00146c992811b0e0a761e292be800b131c099814f0336067404580d7011a48d4939817b00ae18ec317863902a2054c355870d08120a6427e8509035e1ee400285910b32166c14e8e22800b035c046923524e6015c11392f3000a387403347b9853218bc7168cbd25e616742ca829c8d57339465b86591a350a960a78d8502a2054c6818cd50cb24b543558daa846b035c046923524e605ec02b809b0d361ecc357808b016602b46f98d250e1a0a6498f42258116035c046923524e605ec02b8639025e332c11a819f043e096c04d86970d361f0c3d986cb0d5e08941528d3f19c6363a152c225011a48d4045812f01ae08d40cf821f04b6332c939817b0c76127c15291c71b0e494c69b42a58116035c046923524e605ec6c292531a69089606b808d246a49cc0458ccb02f6015c0978235033e087c12d809b0d321f14372863b029e04cc15282251c890a96099814f01ae023491a92730116332c0bd8057025e08d40cf821f04b6026c34c87c50dca18ec24f82a5238e361c69b815102a6341c66b865925aa08cc3dc42a5893e02d41524235811a022c6659235025e035c939817b00ae18ec0cc823505c2096404d8a930d321f1435c86e50272002c1108227046633dc7228e63238e4b7267bc0d7011a48d4939817b00ae026c34e87a10e36022c05080b3093e32f43299343061d332e31d93191c8a4d7c95e4a93829e023491a808b025e066411a825905c2035c939817b00ae18ec04d86990d3a1f143d086e50e362a4c7228e63044b363c8e3815102a6393c6868cdf0b364b541198224952708d412c82e10c76127c65e8653061e332c6c291c71525332e322863902a2068c5998521023a046c67c4cbd8c7648e211ac63b1c4238ac8e3849f1c4504be964849f1bf9022e06b808d246a49cc0bd805725ce022c6b58d53046a096c04d408b8116023491a863b025e34045938cbd033a37ac7168cf70b36388a65ec63b025e34045938639165633f497380d7011a48d4939817b00ae067c65e821f013616b46c18b251996160c06a8af7074e34ea680c12f19fa022c0bd8d0b1a0206749408ad51a59340667e92e701ae023491a927302f6015c6808d11013534066808d0b8262332a097c12f19fa022c97380d7011a48d4939817b00ae342c6c1809b1ade32f26c1ccfd0116035c046923524e605ec34c87c50d7204ec06a92cd1a59342e0978cfd01164b9c06b808d246a49cc0bd80571a16026c6888d6f833a34c69ab8dea9a23023491a80d7197b067c65e821e9a17022c0bd863b0c721a5c3e186cb1a02495c9404d018d361ecc35786970f861b2c67e808d01ae05ec02b8639033e46b46bd8d0119c7069c671870c9a0333f4973808d016a02cc05680a70c7634fc24f8d3707aa4bec1a88d3099fb022c97380d7011a48d4939817b00ae041c0cc92491bd638b412d809b0d321f143a08cf7250a388a67bc0d7011a48d493992e702f6015c0458e2d1bd6096c04d80b5016602b4053863b19a30f5497d83511c3d04be0978ccb999606746684cbd84b632f2668cccb033202348d68d2908be3862665c14f01164b9c06b808d246a49cc0bd80571bd638b46bf825b02a2054c04d8cfd199a1a6432c92d50f8a3694119866b0dca4a42045d2e701ae023491a927302f6015c982809b011608d265ecd2508be37f23dcc0d7011a48d49398221044a06d46df8dbb0b364d1211ad2e7011a035c05a80b3015a029c31d934107aa4bec1a88d5c8117035c046923524e64b9c0bd8057260a026c34e87a10ede1a6c3d986af0d2e1f0c365808b0f7238046fc8d77046a4c5c6fe86530a2a13b23dcc08b01ae023491a927325ce05ec02b930501361a643e286e50d720b8409c800d00160354110823326920ea41d38e571a76046c0678d0a846b022c06b808d246a49cc973817b00ae4c1404d869b0f661abc34b87c30d9602d4053863b1aee4c5c6fe849f07a237d2045c0d7011a48d493992e702f6015c982809b0d321f1437286b9014202cc05680a7029e022c11a92d30db20b8499f813f0016033c1108d010466012c04446d99aee054467b42358116053c06b808d246a49cc973817b00ae4c1404d86990f8a1b9435c80a1014e1b64170934d027e08d4006800b19a20884119808926920e9c66d46d9829e023491a80a1014e35dc0a986d9198d022e0a780d7011a48d493992e702f6015c982809b0d321f143728133269a08d40458005006e1ee46cd8cc119960882045c0d7011a48d493992e702f6015c982809b0d2e1f0c34186451a221424291819b011632f46c583a700cd32f6263815119ca10246b7408b8c8a3444291819b0a12023491a80d724e64c14973817b00ae026c34c87c50dca04cc9a68235098e053c05080a719a2346c22d8d6f011632f26b7c0d7011a48d493992e702f6015c982809b0d361ecc35786970f861b2c341862f0e1a019c0d78299074e4bcc72f8df90b22166414e4d118c7618e427e8d109a37349465b8d1b25aa1aae0da86aa846b054c6bb8d6f036a08d41104d118266053c6c1815102a6344466893529a2318e46858d111a1a14543298b32a6a702d405080a70c76) (q (ReplayFast.packedGroup 6 0x1ee431d91c70c8a18e427486d91a01344603c863b1a6106b6036818904b604cc0d687b99c4e46b470941ad84ca015c04d86970f861b2c31d91c7000a1ee40d64d0b831201b417082651a16031472f86531a2218e459f80650b062c0a685c2591a1534c656a8cf89a174c6402b809b0d3e1dc43d1869d0f421c6c0308d310ca60c4c14c8d0b0b7534c698c863b238e39243dc8e5e9a17157410747b980ae026c34b87c30e8e1ee21e8c29b07a24d2c98c806d031204bc6988d0304b6015c04d869b0f661b5c34b87c30e8e177431d829b238e17942bc86450c72360c2748d0b167e38b4680cd850a463402716c3a70aca387699d8d729a1701b40c4825b00ae026c0998d0b1b7d382e71083270672382a6c1cd831c81342e34b87c30d96001468581ad835a14546c24dbf800a18e46b7cdcb1ade0c9a685c69f0ee21e8c12d8d0a9b770a641954d8384b6001402b86391bb2389c0db856506560a6410241ad8c723884193832d035a3612698c5dd0c760a6c8e385e50af204bc0c4806d0c720b8412c8d830ca62cfc6dd80c51a6136ee329931900ae026c34b869d0f861e843a3871b0626194c31c85dd0c76471c2f28579167e4c646dd85650db237626ddc1fd1ba1360e6c18d9b818a397a6c1cde504b2177431d91c70bca15e498c805701361a743d0871b1b05362e1a883d29b0713a431c8b3f03fa0c4a56ac33f07a504be0978263025e2b5414d4d6f8672372256ac63b00f22b52698cdd90aca3902681c21f1c5904be097863b0536471c6f58d0305360f4603c863b07a1340e96f8d2525b237a2097c29b00f218ec09783d1816e0f42097c29b1a06346c097449d8c722c0c2c1849c9a3748d498c806d0312015c982809b0d3e1dc43d18e010ca616ec688c55d093b018403c863b093a082a681c0bd018a37e49868cda825f18ec14d80791a062b540974d0d80660202097c653263201b40c482f519e6015c04d869f0ee21e8c0978dc31a1715942dd4d0380f218ec7008ad58462127601683d28937026c34f82a58ee21e8c2dd42a39ca217942ee863905490a6e24f9319031201b402b8e4d018a0a6c12a809b0d3a1e8438d82631bea0a8c1338e228547099424f82a31ca10a962bc92a7167d0a6e24f8e4d018a394424d849d26320624036800500ae18e41528df504b6026c34c869b0d3a1f143d987a10dca1abc38d829b1a06388c195829915a9340e72882e10ca6393432286390a46361c680c51516650a6e0028639053633f67118cfd064d0a6e6ea81b704b60624036862f05c2194c1108227062616a42cc829a99fb0ce470742a38312096c1514cf787b2015c1a38cf699f3015c67bc3a70721332e19c8e1895ab0b1438682249363026c9098696846b06ac11a4875a3b60ce491b413d827a37d23dcc3dd018a1b661d384df07fd1a8600180668b67015c0d8800f036e0e4499e8dd48787053c05280ab02a2054c683923d19ad0a9603b813d835604f211ac2311362378209ec2311baa06fc06bc2131b5d022e731845f1a8500169a580d70c76022c0028d5f238e4d02046cddd1c45001600280d7011a48d4939817b00ae18ec31c86a1033a066c67182350786471c152813d0d721f1434c809b19ee4bb41708b2b164e2b542d98d92827b04ec09e80d505c234b2152c08d0116067467180d7246a49cc0bd80570f7221d404d42358d42067400280b50c7608d415286d9238e4bb41708b068db34ad492842a5846a023404586a1033a338c0cd800501ae48d4939817b0142015c31d809b0d2e1a643e187c50d061ae437287410db20a948e38ccb01aa04fc1708e231c3a4cd4672c00700cd332e6968d37078a4cd2152ce2105c20a9211ac08d01161a840ce8ce3033648d43dc82348d43023491a86a119c6087c12d8b79a35a37a2350c08d0116332c00280d7246a49cc0bd805701361a848d6821f19ca2de431d91c701ae023491a927302f6015c04d86990f8a1d0434b87c30d06001467c93351c1d33e605a80ad00ae0cfc0038393073a019a672c08b1c152de60468a93a46a37a2350c69d0f421dbc34c87c50e821b9435c927302f618ec0cf86a1027a04ec0068a9305c2388471691c7266a388a549c69d0f421dbc6f58d771bfa380432984ed0a2a37e2350c17b0142029c0a786a10db22a4c93e8d7e952718ec31c82e1054a2cac59391c70ca64b7236ccd931c5a48fc1708233027e002c11046a18c7618e46f58d770db237f4700865309da068c9548b788d0f1a8404d42259a7e127c69b4005811602340bd863b044a06740cd800519c62a4c67283c3238e4bb41708cf715aa1a1a67bcd4307ca34da1e1c19b033a022c06b808d246a49cc0bd8d8524da0f0a672d2350f71338e9b19235260a37aa549c005044a066c0ce808b01ae023491a927302f6015c31d809b0d321f1435c86e50786471c43a8a930272002c06a822724ea350a549c225000a21d434b87c30d9606740bd863b0c720b8492b8d7e90eb1a6c3d986af0d2e1f0c365819d011a48d46f593171aed0f0e69a8df31c42035443a4005800a0f0c343d28b1b250f0e046923501161ee404c81310266053c06b9273016a02b402b815102a60f0c1f292b51a0e335c71e865925aa36bc1198037036a088437387b30cde1a1c0088067067e0e741c943c3826632f41e18b0e8f734b241f28e00800b) (ReplayFast.packedGroup 6 0xe4c6b782e1165635cc1f54d6f8d321f143a0812f00da35bc0d54393873a018c19f83929a631a643e286b90d2e1f0c3418187025e01b402b8d311b061a8617086a1027d35ce99a8d729b07018c34c87c50e8204bc03680051a160f1c9644d7f8c7618e47228e490ca62cac49982e11be6342e1318077045a333613a80b88d3f332c097806d00ae18ec05580b707ae1a7c7158e210312471c7118cf31a06026c34b86990f861f143468741078e001c6668ddd1bd533361e8822d1a16333266dc63b238e388c19f83431c3e084c6d283b90ab201441bd469f87ae332c097806d00ae18ec0c38cf301361a643e2874119b6471c1e2869f1add35ce3298e4e9adf18ec31c8d6f0ca62f8a6b7c3c71c9d1a7e6658057025e0f5c036818719e6026c1e28cdb0d321f1435c869d0f421dbc6b98d7f073a1a7c3b887a30d361ecc36b80b1067e0034007813f072e157410283070b750f1634c87c50dca1ae40c3806d197a06ac1e28d6e9ae7061c1eb8de11bca194c27685151ae535fe34b87c30e8e0f5c1fd4d6f8d321f143a083d7025e01b41e38cbc9a631a5c3e186830785336e097863b0c7239146e88e490ca62cac1708cda99ab37cc1e8822d19aa342e119808099fb061c03683c519b737cc1098b871b55332e097806d00ae18ec2f285dd0c720e0c1ed83a719e615e466d8e2b1b96340c0c48cca99b733cc1ed806d00ae061c04d869b0f661ccc34b87c30e8e1a0c1f583a707b60f0c67c85651c3a37821f5c6450a4604bc31d8e631b2606ac28a83ea9997159404d8c3b0d2e1f0c3a384e507fd04c639887c50e820f1a097d34b025e18ec31c80050262141a5bcc12d0c7205f49558d7f0fab0b1419545638c7606b603c83d48263001431c80b7035a04bc1f88e0b000a18e405b81ad0262389c19383391c2504c60d6812f07de2de40988e23235a383a098cccb16f206b40978d030262096c1d383d7016e02c426e806d00ae18e42cd8b4315fe336c59d85630b12082c5a081b124364a843ea87c30fae1d1c3da83ff19cb11d430f4cdb874e160c57f4ccb87ae01b40d6812f1a0604c412d8057026a026c34b87c30e8e2b525bcc1ad025e04c41f780b7000a18e45bc8cfd025e17741f885e50af206b468180b7000a18e42cd8b3b0aca35ba5bcc1ad025e340c098825b07de0f5c05b806d000a015c31c813501361a6c3d987330dae36fc0db856519ee08146dd8e22826306b4098923516f237aa098c1ad025e340c1f885e50bba15e40988639198b2c3c589868f8b5a2c32098c1ad025e0f5c05b806d000a18e409a81330d1e04c41e88deb064e0ce46f44131835a04bc68183ef07ae331c662825f02611a3e019807f0d1e1f143a48ad4950f0a842cd8a8699830fc47204adf80c2099405c489b99b60f446fc41ada69606b214ec6b90dca1d0414e41ad8c7604bc31c800524d606b2151c3ad07f106b609780050c7618e40d683d70a0d06b60d68259030e04bc036800500ae18ec31c809b0d321f1435c86e50e820a8c44d829d1981226e151812f000a18ec31c85070b670fc472442a3825e001431d86390a0e06b412c806d030e015c04d86990f8a1ae4372874115be0a7415180610d361ecc39982e1016e39341d385b3044208cc1d380a5016e0184036818700ae026c34e87a10e361a6c3d987330d2e1f0c34183c3268e33e21e1c05719c90a8e56f8383035a0964036818700ae026c34d87b30dae1ccc34c87c50e821b9435c82e1000a17942ee8579053a375415192a7036e081444c889b04420c041198aed23b639346c38cf90786003409c429d830e01b414e4adf835a0964036818700ae026c34b87c30e8e04bc72f8ad58c7618e456f41ad825e06b431d8639000a49aa0d6c12f000a06b40d58261030e04bc036800500ae18ec31c809b0d2e1f0c3a38ccb246a2b5466fd2350c7618e466f4d01800a4a2266fcdf915bf0e9c56f4ccb835609840c3812f026208d2660d1971c7904c603b806d00ae026c097800504c62e1c1e8822d046208cc0d88131252e1a5c3e1868d00da343466a413180da015c04d86990f8a19ac34b87c30d1a330401b82131baa33141a3813099831a643e2866b0d2e1f0c346806d00ae36bc6608347006604c6098807c846b0984036818700ae026c34d87b30e66001431d86391bea370c11a8ad5a32e37ca11ac56519ee37e20d6d29724a106ae7008077035637941099190825f04bc0d6823506260a6c7154313999601b40c382e10c76471c66f8e631c8a0fa412d805701361a5c3e186830d361ecc3998d0100c21a743d0871b0d321f1437282651cb62b5467c855d0416083c0d88299044e16b41894ad580f218ec56a4d019cc639141f480571bc215946728390846b04bc0d682351bf9337e31d91c71c8a0e9c72d423580f2098c11a41ad825e06b4665c0c51cb51ee62b28b3a87a3098c98641ad825e393c0d68e2b025e0a6e002863904ce332c19341ad825e398c1f2806d00ae061c130809b0d321f1435c86e50e8206b491a829d1bf906b60978e6307ca01b40c3805704c2026c34c87c50dca37840d68dfd0b360b840db8226835b04bc73183e500da061c02b8261013601dc34b87c30d1a04bc0368263261a08b466f82331a1904c60988010825f4d2c98c806d031204bc14d83d11a16340c12d805701361a5c3e18747035a))) (q (ReplayFast.packedGroup 6 0x4f469b81b700de1172286c383015618ec002814d00560f4c1f9449d801a04bc1c185dd0bca15e498280570c72398c6fe8de11a7e01bc2b281b708bb0a8433a8ada87d738042b28dc2879718e47008dc31a4a194c1508ada85bf0e9c06283d7016e00340ef80570c5e35ac13083cb246a49cc6a992e10b3216441f7812f1ad2026c32986970d3a1f0c3d087470ede1b6424e84ed05be143422e8457233d0f2e0068d6b03be353c1f592e107de0f2a1f5c00d1bdd0f2e0068d6b1a9e15941c185dd0bca15e413080c507ae015c31c812f07e635a4329896301361a6c3d987331a210f1603a925f029a007406e80b9019205e2189d2690d0508d600680050c76356c6f5813180ea04c2110c00d000a18ec6af8df302634a1c0a6412f8316063c69f92431ad1023602b80710cf633da006c08d001a030c11a408d825e003405e80c50c76389c72f889b05c20a6c5938e5b0b3639341f7808c81af18ec941400d81ae48d400683d707964b9c0988d0307ca0232098d319025e0014110929713d5023695a8e4c801b035c1328005011a003406b8265246a01b400280570c7204c41958299058a087c6fc825b01361a6c3d986af00ae1c3469d41318262003406b9235025e0c4c7138a931bf20a6c72f4313998237e472f8e2704420a6e31d863905c2194c5954131800a18ec31c813106260f1422f850705350c4e09880d7001a48d4097806d00ae087c1e2845f05360fbc6fc8e4d04b60c4a1e2c13101ae001431c826506560b140068d3a8627026c34f86a10d3104c600680d7246a01b402b83130d56026c71381310d710c4e00680d7246a01b402b83c50d56026c71386990f8a1d0400680d7246a04bc0368c3906260fbc72f869f1c990f160068e2702630034097863b0c7204c41708b2b0ca6397a098c00d01ae48d46fc400d81ae0994002800d011b061c5bc400d811a035c0068131235a340470c4131811a0f1406b80050c720994193800d025e191431d84dd0a4604c443a8273125a0874419408d801a035c00283eb011a2a4c71592971c412a4e91a812f000a18ec31c8507044318ec7228dfd1cc6471c1708d671c9d0236036805701ae0fac671809b0d321f143a09235025e18ec110808c87d7003406b9235025e01b402b83eb0d56026c34c87c50e821ae46f58d030d3e4ad471146b98d321f143a080d7246a001431d86390a0e0c4e097806d1cc637f4189869f1c9d0fae00680d704ca48d4030812f00da015c31d86ab01361a643e28741044237ac681869f1c4601e466842218d3a1e843b784dd01ae48d4097863b0c7208841f5400d81ae099491a80050c72003417a832b235a2de414c82c5043e01b402b8de904b6026c34d87b30d5e1c34694469f868e4cd21e2c0d7235a2a4a186cc3f09ca30b2098c63b0c722cac2728b20801b0034186818702620fc4710430d801a035c91a86ab025e01b402b863b01361a643e28741061a02366f58e211a06471c046430d81ae48d4355806d00ae026c34e87a10ede0034097863b0c720f14186869f05c22c9c595859b0b5a2c942bb8e4507de38f234fcdfd07e237ca186d2350c7618e4110c653165613b417085151aed003606b8005001a061c0c2869f1a59003606b92350d5604bc036805701362b5434c87c50e82003471583ef1c460d1c1e3400d81ae48d4355806d00ae026c34e87a10e361a6c3d987330d321f1437286b915aa02941328061025e30e4170813f001a002c67c82210aba08cc1864c39a46a37f434b87c30e8e337a56ac0d7000a2b5461c869f8d3e381261cc45f1a592b56036838309ba0fcc05280ab01ae0994030812f0c7618e456a82e116564cfc3298d8b1c752b5606b82651a351a7e03082b9266600a408b4131830e062471540d7800a035c098869f043e4c641f4929c8d3f0f5c1ed92890d3d08d6002863904ce0c9c19c8d7a8263035c002863904ce0c9c19c813102fa35ea098c0d7043e099c0028639064e0ce46e480050c72035c133832706720cb4036805704be026c34b82130f8635ec6d086cb18be069a06bc0d71c4e04bc002863b0c7204c41eb8507046927ae31d83d72566494211ac3d70c764c6473183e907ca4af46bf41318262035c680812f0c7617942ee8639015602dc1f883ef1cbe33046ec8e4d0af2159461c8b251876166c17d823516e609cc116439382a627aa098c0d7025e18ec31c8e5b1bb2397c3298b2b05c237e45c382131b65035e1c980d707ae340206bc0d71b960e4c002863b0c72141c097806d07e20fbc7108d031c4615941a3813119ed1a863e2874081af035c1e5c3db07be0f6465e40d78726001431d863901ae141a0d5c07704c602e206bc187072601b402b83f119e6026c34b87c30e8e035c56a8dd081af01b40c3805701361a643e287410d2e1f0c34683ef07e202dc055812f01ae0e9c2d98e3d07960f1c2cd800719a9035e036818700ae026c34c87c50e821b9435c83f107de04bc06b8e3d19fa0f1a06bc06d030e015c04d86990f8a1ae434b87c30d0604bc350806d030e015c04d869b0f661ccc0d582350aca2e1c67b80d6872704bc03680570c76332c34f83931c56372c7108189238e388c679809b0d321f143a08cdb078d1a7e31d83dd07b24a0a1c9c69f199604bc0028cf31afe18ec8e3806d030e015c04d86990f8a1d0409786391a62) (q (ReplayFast.packedGroup 6 0x32242cd83e504b2490c63a805918fa0604038808b01361a643e286e50e8205340a482330446003c1e4414d8d3a1e8438d86990f8a19ac12c8005248631d402c8c7d030201c414c80750c760cb418886531956065c94b814d2646326406580dd19020d1c63781b50082004233ac00519190a6e14d83c48ce314641fc429b801a490c2f485dd05a60a6a2d9c1e1233916662c482dc8a1b016402d8d20853704b40a08005190a327463e805b04ba01c40c08caf07ca166c64492eb170e0f441198c8118d602fc01e8234801b003414d449d837a07ba22ec11301d10a7605080a50a0d00361e2813d001a48d49398187246a1aac0028caf19120f942cd82e1113a0a741f5c7c50d32022c04d43d5a4261cba14dc00518f104f60028c9c825f1a7404d400d801a029c059817b025e356c6b08d4f00e2016c12e813d1ad62e1c1e8822d07ca352c65c8233007a08d405f8d46825f00146488005193a33cc0978b8707a201b40028c85195e31f46408c6b00b60f9401e80bf252904be2f485dd05360b4c097439380b64cba14dc00d033600143238645195e14046558c7d053632241e88175072631aa1e5c48f0a4d0f160028c90825f001464482e1025d0b7e0609294801b001463c8005192201b4006807704c608b411983d1170e061c0028c9d000a32bc1f28c8500b600146428ca1190231ac12e803d018208d69818080844326141808996825f00146428c75150e32ba006c00d025e04f699b8870825f001431d85e50bba32146488c9d195e0b842cd8b270a024a5c2bc87b91931022e0028c7d018e3282006cc89000b18e4002808b001a04f4136832706560cb414c82c504424aac09783ef0789087e3d086a8825f18ec03a8005029a032c92f814f24860034097929b031a363a097cd17030634fa006c08b04424d2c09e80050c7209b419582c505320c9c196923500f218ec006925f029a04bc0a780cb0b66096c10f4221811604f4002863904da0cac159923504420014045863926020caa097c63b00ea00140a680cb0052497c0a7808b0c7209b419582c505320c9c196923500c2015c1e285b3014a0f5c0379261013604bc68b400d811604f4002863904da0cac159800d1aad077e92186df24b20ce4167413d8116003400285e90bba18e4133832706560ce498582ce825f015c34d87b30d5e4be408740d78cea350a045c00d03be001402b863b0116356c9888d0300ea0534974802b01ae01bc12d859b1c46471c1ea8e2107ae0fbc9a58e271c560e9c0c6924081af022c11a82631bd5022e002863b027a022c91a8265078a4acc110408b827a0034002863b0116035c03c91c707aa357c015814c81af022c679813d000a18ec2f485dd0c720b7c92183c505a6141c1319243001a077c31c812f07960fac96480d71baa34dc32982a1151608741378a1287d718ec03a8005029a032c921800d03be015c03883e50b36370c69282a1021e1ac43d0869d0136030c6bb43cb801a04bc31d8075000a0534065924300ae3804731850d00de4c6435887a10d3a366c04d42df801a00146af822100c6342a045c13d000a18ec31c85070bba17941c1857919e604f4006800500ae18ec31c812f01160f0403c83d500560cfc1a8922b1aba35ac6b492a307460fa4329839112c61ccc3d9869b26a1022e2ee813d001a077c00285e907960fac92183c505a6098c16f808b0b36393c22f8d368117490c04543cb87064944006812f19e604f40ef800500ae18ec2f485dd018a0f2c03a9243029a0f1416980cb04c60b7c24e806f01361a6c3d986af0a1a117c93a43cb818a0e0c928800d1ad6353c6b0856501190f1632386450c760f12110c00d267104f600681df0c76088409e92350796397c6fc859b0b3239321e5c3eb248611741e58e5a8b67349494d8d7687d700346b1413d801a088422e812f016e02ac002863b19e60fac6b19243029a00a40658231027a16668e38e40827b4d2c09e445d816e02ac00681df000a18ec72f83ef1ac639340a6859b005208c46fc43eb844200346b18e5b24860f2e22f8d3a85bf17742f283830af237f41f583ca84430f5c05b80b10156003400280570c76031416f8221025e166491a930508ba490c0a680290196082c2d983c1238e4b2469a806f01364ccc34d82990ce116ce2bb83f28b33003416f8221025e33cc2cc4221816e02ac00681df000a16cc94b83ef0442166c71e4599818a0f5c05b80ab000a015c31d845d2486053401480cb046204f41e091c72592374469a806f054249da09ec3d7001a077c02b813d00de026c34d87b30d5e14342cd8dd50b3234da286c0571a8616646f2413d87ae02dc0558057027a370c69280710542026c93c92c488bb03141eb80b7015600340ef80570c76357c6b591c725c235845c383d1045a01c46a58cb90466026c01b929301010b7e05b80b1015600340ef80050c760b7c921814d00520374118930508ba082c2ae850d07de19ec1d380c507ae02dc0558057011a04f4683806f006a4902286c50d05bd117605b80ab0c7600140a680290462032c921800d03be17a42ee82d30a1a0fbc22e867b8316350c69b86758b36349222ed305018a0f5c00681df00ae11741f5806f01361a6c3d986af26ba015c2b28d430b330a84087445d870617742f28579018a0f5c05b80ab00ae18e40468e511baa) (ReplayFast.packedGroup 6 0x4cac30f4d0780da01ac0d1815e9a0719ec3b38d01a62a187a67ec52d0b4533e620384a699e7005c0f44ceb869e0edc8de4ce380961b5266fc04d03dd336e0c28189030e405266ac03b00b202fc668800f24e21a32668c15900f9332e2fa81ee998313640bc431380720e8c1c8831300cd32f67c985651f0d32e60c980df028932de24785248d9b01f436681a8995f062c150810e995715641bd837f077a134c2224ca7818200fc0404ca180964ab264ec5611b2d326664c83dd07ce459a64cd17707b645a2648c24f0c9d323626d864e9913185c32f435b86b60d642f84c8586a60de2640c3df227131f619d864e98bf00cc1d68c5e98f30ec40338c758d161b441ff4c6fa4e2498a635c19904ce0ce415a832098bf226c0334c3984b64a3a5bcc0130da92c960ce832095ab011c36a4a93819201245494acd85e2094a549c24d25592a2e06d8116950f06a403f86cda54a1b324f5c3f103bd265e1f88398930b1a9c3484963869e22761f891bc91371a14952807e90eb09fc1724871a5de47cc17247d7809e33aa3e9c291242e1c8419747d18a3206a23e7c3b923791f368dd867284a3094432747cba5721f1a3e4c34f23791f1614c82dc8f870d3c1bc47bb805a0dea3dcc5f30c9d1ece3979262884b109407b47b181ee1ebe10f86728f570d3c0ef47a9803e07a23d3c55d03bd1e9602486d48f4719e437b47a1869e0ee41be479da36615423ccc55906f91e4e38d869c8d2703540be86910d2649ec35b810f034e0a6419683208f1f0d3c1be43558c861c9c198435386aa0d4c2f8478ba49a19b23c2c3df07f51e0e0a786d48ef747fc37b42d18d5e1cac28d42c98592178c168423580d608d2340c6310d011de603191b8811b0f8404640d784b2035a381c06f0e050a8e06282a28ee30f7499d476f8c624a7a3b6c06b0f150c9631883248ed3461c8c1400f82fe003a3b0c3db19f11d7e0358d0c8eaf18dc95d474f8c6e4b923a0c04d03d11cfe31892328e7b18c4903406780ae019a2d2c6330b49168e31985a28b4318cc2d0459f8c66167a254c6350951129631a84a4894318d4250413980da04e2040c06b0101088e0378222827701b409d413f80da04fa1c8c05d072101f6035807c879301c41e4420580b60812087c059021d0f1e03883c680ff01ac03f422780de089a32ac6310ca90b9631b82e4894f18d425344a38c6a128a175c63705d50ba631b82e885cf18dc17346578c62195a32dc6310cb51cee3dd875e8e0f1eec38347338f761e0a355c7cb0d551bbe3e586ee8d831f2c360466f8f6619ba353c7b30d4d1cbe3e1923a8ccf1f0c333472d8f861e72394c7c30e7d1c9e39487268e2f1ca438b47018e521c0237ac7290de91b8639486e08d8f1ca436341918ef60642395c77b0ef11c763bd87688e371dec3b047198ef61d5a386c77b0e791b163bd86c48df71e9c3cc46f18f4e1e3a375c7a70e751b963d387848cf31f5c33c46d98fae1e4a36bc71d0f491b4638e874e8d931c7439646bd8ee21e8a35cc7a10edd1ade3d086d08cd71f1433546b18f8a1caa321c7d30c851abe3e886428d571f2432146a98f9e190a34fc7cd0c8517463d885d08d3b1ebc2e846798f521742267c76d099d06463648190802319e400846738ce60042337c66f002119ae33580108ccf199c008469b84d608c2336c0d500b219b234cc4db23f50e6e0be839a8d2f0184999467b8c6a1bea332c63125e1024603980908413018410443cf80f20f3a1e9c07907a508460308210841b0184106420b80c2082a107c061041d08c603b8230845701dc115422d80ee08b2114c077045108be03b822e8cc718e433246618c72198232fc6390cbd18be31c8662888b17dc22244b98c7612e225dc63b097512f631d84bc896f18ec25b439580c60e5208bc05f022d02260398088811f01cc047455b8bea156a225c5f70895111e2fb8446888717dc22144498bee1122316c5f30c59051e03a8146828b01d40a2414b80ea052a25fc63b097d0e5e03183968733018c1cc409b8782026a2d7c357235d14360028caa8a03001465343eb800a32621e8c00518e90f360028c6e878b08cc0f4439b80da033c0a88138869708fc171c6fd02e31e9c378416f82e219340b740d780de061c17080d702710a6e0c3829b234a069a14dc18700b60a8438642258e8e0ff20efc0630735053693d871881af089c8cc86bc813700342f485dd03be003404d8acd0ce9026e33a8299001a099c038863906724c6c19392ab033a035c0a6829901360034133863906720c9c0ce80a126364aac2868071000a32146558c8907c6095c0db82790466088c1f586e48137035c00682670c720ce4193819d26364aac038809b029b2e1c1e881f10466001463c8c7d0a02320463580d5007a054c05f807d02761a340a4c7c30d6d026e002809a81af0034133863906720c9c0ce80a12636143403882f50c7618bc6908d130b5e34fc11283e304f208cc0a48d2501ae095c5ba8223187e2c9c37386eb05c60cbc3d987710e421b5c3a287cb040a0f343d5860306960d342e84149801a4c6c133863906720c9c0ce8d13044a345c32386450c760f440ba8cb702a6271a0a0d2470409003e066810e801b0f14006812d001e050414d9235000a327404dcc890b3632ba045c02b06fd003e14d800d000a32746578005246a))))) (q (q (q (ReplayFast.packedGroup 6 0x13fc32f48ff85de01cc03a84d502e920de17781db0152029c195833c8feb215c0ed80ab0152029c03a890509fe1fd4307832b106e413488f8307208e04cc4114837906e249c2728936906f137c274894e901b008c00a8f29020a122c09447f583b618b424581db0156029c48284ff00ea1fd44068917127e244a3fac1db120a1fd42c488fe906702a401282088feb02ac05384ff00ea20dc3fa8833127f04cc26f904c920b215c0ed807900ea3fa47508905097612f426e8403105e18b4477909d0c6e24fc2648e62927f11ac30682850c6e124c46d8581127e48443ae8d970a5e2512482cf4d11f523fe013801506f201dc01288d10b0a241447f81ed043a389a7a6c82f213a13047f4863711de398e35787191cc53aa614685f09d4302ac053807900ea17843078505097d398e6f580f3100d389e1b481dd213d21de713851c90d3134425e85e110bb124431647cb8f96215a3fdc7cd001d1f2e8fd81db105e1fec42e86010f96201c84e8fe91e9a18dc32186ab0e021edc983861f01d611ac09247cb905e1fec0ed885d100e2414477821d0b520a140398077099a1f2c7b6815320dd2176749885d10d1218e34e871908511fee417807300ea218c3fd887705de3a8243bc863100d1fee3fd885d03b61fec300863700e601dc40684c908f6187c3db92170d564bbc11c82371ed92176142863700e601d4177817502de130407582930e02427432147fb8a1218dc039807510ee1fec1778e632306217426486af0e3205d40b784d501d6484a731c2ef1d51218e41786370996398c7da887710ba1f1c7f491e910c6424e099867a9f6b3ed4417506389fe198a7dac601099618dc84e8ce58d561edc6724e63905e076c265847b1f6a1c6420d814f0c6e01cc011801501e6041421585c10c3e3c5c73187b6a06f0bd43304fb58c6e1efc357918f10ed3e8e7da8fa302a63c5a7a8c7b7242e4c1a0edc1db1ea140ce1498ffd8e021f0430f4f5184e620ba7a6c4c711e93ca67a68f5105c23ca27d9c54d1eb71b9437e4ecb84fa0a4a0edc1db11153aa603980751d43136c07f81769d270bbc8bb4e6d8d7a4c4a16fcfaf02a63c420edc2db121647ec8498fb3004a08cc00a81e903b601d403b90330152009410483391eb5076e0548025041201e4039806900ee076c7508e6d1ffa43447b0805906724354866906321a60f9413082de9cdb01cc03b82131d2639b419c8ecb1d520a840a987fa9d4301dc03a903704263a82794c07300ea3ca47a84ff7a3624bba7adcff71eb61fea8c8c7b720bb485c9774fb3843a24127d0c52d0a993d3603b8fa11e9a054c0ab8fb29e9b3e8403980771e2a05447a64f5b80e601dc7ad815320b942762d48904a1270bbc039807522ee05bc0ba80eb01fe130426a93070dfe1c648c888ef245a23d27fbd09d1fee0a84849522d880e10aa909c42b080e218a7f4c07900ea134c7f4520788560a4c8dcc7010eb13fa620784bc9f37005401281e89e5346e41508f9b1fd2056479451fb814e008c08b51b980e601d48118f9f02b23cca3e5c6370f960baa8d7cccb04a546b635486e50a953e86039807700ea3cd481281591f41411e49b830710c53f5e1298015004a07ba698cd310b413ede31b86aa9f4b18dc72d4f7b9ef6411a7a8c07300ea3d447d2467f8c0219fa7a8cfd71f6e055c7a85029a59e1c127d2cfa5205119fe154861f0cfe1f0243bc5a910ed466613f91f0a32f1384251470f8066019c387875ea32323ec23d88eea307217423d8868a2ef01cc03a84d902e93d060ac81511e8135766ae869ea0e736842144fa59f4a056479c4fd782a2054c78c4f5982ae3d627bdcf7b02a641ca7becfd72096055c7be513984d207141054f8784ca395a731d2170d5608e414b4e5f8c6216a42d6922c9cb716a410e87c725720b920e6c1cb039a17c272bc1bd0415394602d81b30ccd393e03883e30e5d393606482472559392697187b49c8b466c31045518a5a154247ec8cf06d223f2720d2f7094538f6019807e8273061406a81389c77099c1904e2d84ce09e2715d2cb07f5389e39586ae884b010c2124e238b3616e2710c07704d602e270fc0cd01aa3c3270ec0e52451386633586849c2714ec30c85f09c1f064c06f81169b970fb46e54e0b832a09ac1904e0581924ab2700d1dd0e4537e617a833c9be707f486b4def8a5615326f5c40508da10aa6f2c4051bc937a639587de9bcb11b4332842b0eaa1f6a6f0c4d70c9d377626b84429bb303740a24dd589de0f3a6e8c40f0885372e1ab83949b8718ec3274dbf8b9a15426ddc5f307030bc4327437786ee006c1c04db380a20e026d7c5e50c9d36ae025835106f1369613e87010521368638c86ae9b3713846c9c4c30a39363e269840f0889362e2d38d0c9b0f13a42544d85881e11226c1c2fb05d135fe13e83010551168e35486fb0b4535ee38891dd260d35de2388d739ace10aa6b7c7750a3535a627084a49acf1c646b1c7bf0c3d35763aa842a9ab717ec30f4d5784d60c9a6a5c5390a6e00ba683c4cb1a0d351e20784b6999b09bc6664cf9898a33e26a1c309066134fe07f84449a7703cc0b04d378dea08fa69ac4711a1534c637d86a89a5b0bd41984d29a5721afa690c11f02e5346e32185bd0c3d345e3e3827f25720baa689c27f05d534460df822a9a1b01c40378cfc9a17) (ReplayFast.packedGroup 6 0x49661d683b1073a018c92c526387ea0eb41d887ef073a018c08f9259a2b6018c03090f50042004c1bd8559042642f292bc5f50c9d16e62fd8654849f093c13c43f588e61fbc0318ef90fd601847618c9700be3a5c1fa83f7016202b402a80211dee047c7438eaf019a05fc27f8505092e194492b927725fe1a1c14f86a10dae3bec2dc85bb0a5e45dc20583c7079e3bca92bc06100c63b0c12f8efa9fdb0bec90d47ef873e0e9c1d28287016202b43f78eed1daa3bbc7f684ff241f103c269811f0891467e0588021079d3fb61cf83a7074a3bb41ce84949cd30d1c1e347ef873a0a1c73484950fdd3b1e08281208fdf0084009839d1cd20df42bd83a7074a0fd41fb8287233e1fbc92b4ea7815e02b47f647ef80c23b1c02f8e9b0ca2496448e87ef12ba483c312817f0f7e1cac93e4e69874e0e941fa83f70a1a02c4056805f0bee39a48cf8e9b24ae194427f8d8f09a6193c7a68ea700da0614907c0611d8e0154783925904be126a32ec0611d8e017c74d86170c2a197492c920f1dcd3fb619a83288a1b02c405686390c76140c2864e69887610fc1d385f70c9e3fb473482f124c549ce3db926da42e0a42931c0af013e09e2734c43f08763fb47348802a49307849774e69815a027c21f846b050e0074009814524921b5473452499cf6068c463887f1ea33d443124fed8bee193c056809f003a004c17682ef011205144018e799cd239ec73281531cf139a67348e6b02ae3a7a734c15902a239a270cc1e30b56154a4c2c43f24bd20ce03f898501ed0a1e4198fed0c560a1c245839d00c600840098e1924c63b5a70cc39d0042004c1d3839f249123661ce862b00c60084009848b0b02161449e837d07161a7691c8ed6850f3fb494092730b12183424588d3080a236431592790fd220cc031806100be015401080130b02161493688dd06fa07f429590db1d7e3ffc6e390d9071a0314085869d00720a1c70c8066a503162402f8fed0c56189c03082cf04f6236424588d324f21bfc02f9275052549f6264851ca4f3132402f87191bd649d60758120a4e7124c429526d8926237a935c4052421200646980f31001498e1d383ad0b0a0df4891525f80be0482924d2631da93a160318e85074e0eb47ec4e8580c63a1c1cf8e84a4730e9c1d69122a41f0a84437519f80c63c141d391729fdb3fb4419919f24720b6403180610026007c9079249074e43d42c2821303de42f2924c0610026007c763858503de3aec2c0925ea41f16140308013003e07bc92490990b12078446e519f9fda0184009801f1e0a43f41099133218d3fb690785891fd91f4e13e87d29fdb3fb441980630042004c2c2919f074a0ec41d5837b1dd1498e2c2837c86270d041894fed8b1220cc91e806300c2236428c906700c2017c22a8feca47b018c03083a507623b0a419d23d05b220cc931806300c2017c801845521e5498e924858108e6219292fc1e110d607f44a848339066497a930cf5b0521497e03090fb0026007c2c281ef218a084c77f525980c63c1c2b28ef6a4af02c40568504a4a70bd41695251923a07f442c52498b12467e4298581233d491e358836a90cb21940fe893ca483018c02f8f051d3a115477c523f860243aa91ec833247248ee02f8063228244c422a900ea47302c4056862d0c1e1412419c833015a02c4282862b227948de180873d24670cbc909c7270fc135be7288d6f0e5d481e32784db06f1480e1218278907707640f0883aa3f7135432751e1a3724c1a8cfc1fd11bd20ce2358493091618ac4194d6f85fa0a9a419d19f0c1e16042c291830042004c1be91e11066237c48e895106d23b5410990a490670084009837d106635ba8f0c0631dae084c85348338aca018c41951af87160da48914d6f80c2017c46988d911be23743048405099207f42958853059e220c13d86371b2e35ba8cfc06121bd460e009801f03dd45de3048793242144ce2c281eea253192c8d75121830a061c901511f89b6110a3eac26d0fa944061a881aca1ab033c0ab813aa1a7185c33044b1896248a23a2d225041116de1e485b70d7a1d12868c35f0be1433604f809d06a2013c017509f8966471a837c2570409413607181168ddb088c37686d70b6d39b673685b6a08f0dd4026855a9f6b350c3124f4d82ca3762794c2f102ea330406e92289dbf1b6437b4ea180c2082c01280b89cc71edc3c0854a9c4f131c31a8285026647826f2c76302bd25c630a865e929f10441bd49459eb60a4a49fc5cd052924de1b4892d8a5a152a493c5c10b86481a48bc4d90a45244e30b83170c5d21a62648de490af130c27084a08117005c04548498b560774120484386020cc2420c4851b1d20ce8948edf074644ca40dcebf21b20e8c86d42158f121b8410a480d84e6076a3fac48b0c591f2e23f84cb1a15076e44581db10ae1fd43e5880d092218b442180a9014e18443078841065621242d68307224120360ed8e930152029c03b880d10360874248862d0c1e0cac4118307220120360ed80ab014e01d4406849702661244316860f0a0e4134419821d09d225c2419c07700ea40f2406c1db23f62034489821d00f201d4434892c901b0bd44198e931019244e05480a700ee4404195860f10b91f2e3e5890a91ff182c297919e906f185433047f58f96242c3fa80ab014e20dc30788ff120b)) (q (ReplayFast.packedGroup 6 0x10c47e857b0fd6240447581f706ca07f43fd470d817e2a1a230c05f02450d9e2f5844883f7018c76b805f1d2e39fc77b862b00c63bd40a0805f1d2e39fc757870d0a2a0f7422c8461018e05fc06680611d86325c4a383b50086187c3da81b90fda01541b389390af624f4432829903f649da1b3c36707fa1b44008470d80c6017c74b8e7f1dee0504075839d016202b477c828703aa13fc24a8947081e134c2ff844906c60ed630f870d076939fe22984731d1d2616031882d9d5a3ac41cf8eae879b0e7c7624141905a050403183cd24b23b5a1e6c3cd028220b408f89849cef017c74a8cab873e3a6247ec39d11f926167428e88905b26141d6882d079a018c896811f1fbd26164168141079a018c891811f1fb120b61e6814107460e9c7ed811f074e0504031882c82830f341ce802100260de421f837b130a050402f85591956117c73b4cab80c20e9c6558fcc992302bc04f8c7d192209e24c2c98500c63a1c0308fcb073a00840098e7ea4c71b441fe4985930a047c1e64fe7815a00749144985873a0084009898506f13a0e3808296930b26141e64e818042004c32ec43b06f1118e00e801302090f360a08063003e0f3432e84631d063f9c8b683ad1d02456a7f3c06300be0ec4229901a8cbb113c030801f0cba0e8c1d392629fc3137429043cd80c60f347f38fe107623f7a7f3c3a9074e3f9a1e6c063079a3a1a942c3a7227548b61d8912ca2c338fc7e9c3ad1c5d3a6e09e864e8cbb017c22f8e9a88c7018c02f8ef708a63a5a0a0c39d0282118c32e9285245a0e9c1d183a90a4e3f4c8b052878b56078c14b8f5b0aa548b60a084630cba4a141ce8063250e0ebc1d8922d22b14a1e031839d22da0eb4916915aa50b19742318141073a018c9428ef71dea0eac9168ee8a50b0e749428eff073e48b47765285873a0e941d0922d1dd548f67249324a45b3f4c29350fba55e3b2a85bc021002617dc2fa837c9fa70084009844106f119760a084630cba42dc7e9811f090a0e7c76a8833873a20ca112c72f044904f605880610042158c04dc09b02793f4e0a0865d1fa523f647e88eaa16f197487d8140a1071314916465d8282420c1d683630cb9420e2318141073a018c08f8485106648e48924e8b9ffa4c1a5bcc06121de084c85b4941a1020e9c84148338042004c1bc446396f23a2c231838b1279118e231828702820e7441981411d16118c4a0923d24b33b541cf8ed8a47b118c08f814092830e740108013128210fc7e2c57b06f93a9e10990aa92830e9c32ec063023e20b2231ce8b0282118c1d383a91f8a48f2231ce8b16f20a1c4a380b1015a017c7538f051d3649641c5893d0a0a118c32e861f00c601844a052599dda0e7c77f523d87463fe61d391609d1748f40a08ff91d16018c08f9239105948f60a08ff921f7018c08f8ed69ff3018c7fc8ea71ded3fe674580631d4e456c1d6916c9d172de414389471d1605027e2c061003e43ea7e1c5c305253a9e5bc8e8f850e11dc4a34e8d85424522745c477073a00840098379087e3a0c031801f1dee3a0692c82131d013a0e031806121ea48f48794e81a17a0ec485d4141873a018c0308021002605047e58e871fbe3a1473fc37b0ab2084c7e1414182820e8c1d38fc49cfb00840098e7b890a0de20dcc1bb037219e2216c61f0cf21ed21e6ce8b074a3a220a0ce7b00c239fc746805f1cee31b474083cd073a018c02a8021002605fc091846b1ff2147c24884851d123a141ed839f018e0df43cc85551cfa193c0d98e8f0aca097c21685790c2a18647538e8305421f940a0442d92ba247422d84631ace10b27fcc46b00be39dc0308e8d16f20e7405880ad00c60a1c28284ff128e12541c58463081e134c49e84490c2a187c4a0c7b70f0215e41b185290aaa24e44a085a70a952de628481d516f23a242848ff8842f1bf4994821681af06dc06b52838a5a169c2a64ff996f23fe2386c70d0f7d4a0640e81a3118d3fe60ea8ff908e63bfa7fcc1d51fa7047c76c4b799fa63fe408f8b789ff33fe41d483a31fa60754030801f24c7458487dd0fb24b3156466f50fba18a084c87d4ff988e60754031916c9fab485c14b4fd383aa018c7ef81d507463f167ed8fd31faa460c7e24fd580c2084c7e64fd380c23f342ac8cab84263f125bcc1d51faa017c094839d050e125421f806303aa20b689687ef874644923ccc02100261e620eac39d050e018c3f781d51dae0ec491c912f105a3f4c419c43f092920b60ea878380be49d2286c0f7083612521fac559230507563f7839d050e02c4056806300c2017c010801307ea0eb49319259092a075480b9001203a10cc27f821319563fe20eac39d050e1fbc1fa926324b2125405880ad00c607547428fe3086613fc03180611f960084009821319563f0a1fbc09f16f107561ce828707ee1fbc1fa9259092a106c04f8063002600d406681d5211605fc2868f8d0f06018403190f7006a02bc07b86a70d9e069c109832d132242fa286c159106507561fa8035073a0a1c3f7926324b212541d8850d016202b427f840f09a611240ea80210026495c1bd41d58836015448387eb0c4a17fc3db87b5242e1d6c232840b2502053c17880f7105a221c35192ef03aa199a940c0ad013e018c00e80130daa200c93cc1451e7b3cf481681571ea93cf60ac81511e79) (q (ReplayFast.packedGroup 6 0x399c178815910210fd602f8061074e197480183f504263fea3cfc39d03ee001473e865d80be39dc1d183a720310f361cf8f00870f1314203842883ff131420388168103465432a407d80761faa002c3f7073a0084009807d0cba05040fb83f71e5a00148cf807d03fe0f341c3839d216e030404043cd87ee01f41ce8021002639ec1e647998cfa18921e6cf2d07ee001403e919f070e0e7485b83cd1cd63a0464843cd828207dc79683f7000a01f48cf81ff073a008400981d5071624f42bd837a843306a493186d283ff03341ce806100aa008400983cd00d600ec77e8ec51d620f841a3817f02b202fc1bc841b090a122c07b82190d4649c433381ff001d0f361ce8e751d020e1c85b8c90810300ec63e80af015a027c00e862b0c9e09e411982f101020b740a28691053249ec66a83cc8a1b12cc0a343cd8cda3a7a1e2c1e90ab50e1e05780ad25a2003210cc0cd0e5e1a8c286407d83ee00140a08f2d070e0fa403e8565130a05fc066801304323bac06383c500de01ac7668e4d1ce10f1612f80af015a015493b868705320a8436b8ee103f716ec19c81fa843307dc0028f2d07ee0e1c03e862b130a0e7c10c801300de01ac7688e4d1ce908660a081f7000a015410c8906870f3c0c1cf8ef08433097c2b283e9019a0d040218e850f3e16ec99287bd265208640d986732376117c657923c80fb01841e68ec0800b07dc1d383a3028200141fb8f2d073a1e643f187ed19220e8c1d387c500fa0fd47c2407d874e0e8c030807d07ea43ba03ec15900d6030c01a80550026007c1c386ad254a0f1403e438782fe030c01a80cd001e07e40fa8385070e49923e2c7c5074e01847b482131ebd1f16315839d07460e9c3cc80050c9e0cec49c82330f891fb61d183a700c601844a0906907ea084c83047e3828207dc79683f70fc60e8c1ce80630042004c3f6865d12811fb61fb839d1d021fb240bc75308511fb61fb8f2d0c5613041ce87ed09b612523f6c3f71e5a07dc1d183a70c5611ac0a0809f00261b547c281591022207431287bf0e56117c28d47e3874e0e8c1ce87e310ca147c22f91628fc712141ce83a3074e1e6400287e310661fb48c18b788fdb02bc04f864f0af609e417887ed01e60e2c40b47ed871624723f1c799000a31f23ccd0b71c651a9e20c85f08d2705640a88f4287ef0504075846085371404327424f831a043a0fbc1f70282018c030824f20ce0a6c1c9824d07d7084c82f4393813e004c956429b80c600d47aa80bd05360e4c348807e87270a6c031805f1fde03340309067006a0e74353821301ee417c20d879921020eb4843429b80c602b400e814f24f1093e796839303aa07dc1d883ad05360fdc1278141018600d41ce806300aa008400987e3019a05fc1f5833903521b3c353927b01ee003c20d829906f20b748ad849111b1075628481d487d7093c14d81f707260eb46b18141073a1f8c06683f7006a03ac05780630d260cb41f5841b09b603dc0bc86a3132249c4657821321650fae1ce814103ee0e4c1d6824f0536358c3f180cd02fe030c03183eb00aa0084009837922c245148af864f04ba0a841ef84d924ee07543f64d6380c60fac1ce80610042004c6e7920721d91f8e03183eb00be00840098d33240e405a349c0c3006a018c0bf929b034e0a843678213228a1a9c85980f708361e621c9c29b07ee093c0fb814100c6018402f912d21e6406c0668393065a0ce4746929a8727018c1c9905700c638fc1f580ad003a193c26a922885370fdc12781f70282030c075806300c2017c09081231d1e1f8c879901b20ae0e4c1968339053645221c9c03500be018c80d806121e6030c05780ad013e084c85d8279049a2e1c1198f89221a01f41c9869322911f8e23587e303ee0504061839d00aa0eb47ec8509090a12446b18809103a060c1ee84050bfe06a430f86cf0d961ed493d872f0eb611a400781f900c60fac0308dcf1d0e43b2747c01d015a05121fbc141015a018c00e814f02a20fdc0a2905687ef05040a781f7075a0ec40ac824f00c60fac1ce83f71f06334c7c58e879d02193a127c1f70282018c1ce809f0026193412785271d5a3a3c0a781511d0e0eb47e686d51e793a1e0318f891d0e415a747c24f0c9a149c29184dd1d1d3f36031802100263a1c73d8f829d5b1934127852309ba149c0a081591d1f3a3c6b14e7f85f648f26b1c46b090a1244404881d080a17fc366c4650e36358a127c1f7028200d4127807b02b239fc36681d51f9a092c3d4424f9e5a3ab40a080eb00c6093c0b78f3d1f123f660ea8810849f1934325806307d631f41274fcd80c60184879821321753cb63c181409d5b02b400e81451d1f02bc04f82f11d1d1b360bf80c3015e027c366881104663a3e17782789cff0504031805f2016406c79681d51cfd3a1e056801d02ce051273fc15910220bc473f4e85a4f6033400781f50cdd1f163e28cd49cff1934325806307d624e264bc40522ed2a1e12f82572221093e057809f049d1ea600987a8927302bc04f8c7d04f1075628a81d49203056405f807e83f7194419441f780c60e740fd8ef503ee3bdc1d58ee910ca149a47ec03b02ae03da35dc6a70d752196010801309ae0de20fbc14103f6121403181f71d5d1fae0ac8a8683ef018c02f8e97019a0184761839d00aa008400983791dd2) (ReplayFast.packedGroup 6 0x464c24cc4992665479e8f3830124654e2e0759032a713139423a8080a4b7496c2245387838607a29c2c6310c6a30fa9c1c1d925f14e063008d0aa65f18d4997537f86a20f4a9bec5fd1a154dee992919da33a1edc2e6926ca6f3170c9305163a2c645bc1d18f00a6ef03ac2359003a00618929bac4c317bd4dce07f844aa6e303ac9b7c48b1b1d4db64fa85ab1301128620484a0a6d7130c5ed5369860219929b3cbe109862faa49fd1dd127d4d9629e85f093e34d9461784c713e14d9626184cb13d139f626d8e7ca6c72d6c2618b588613068c1845361a336187a9afc4d3081e110c6c7935d86a2013c1bd47978f2e167a9adc0eb1d954d665be84cb13654d5e0ec8a6ca6ab17ec9a9c5fd17f54d4623b8a3c92fb169c2d4897ca637169c98d534d93a2132c5f5534b891211129a4cbe50996272a9a3cb5b099626a299fd33f17954d162d38bcea6870f4c13992e2a683076411e467d8cfa18823e9c3010fa539162d38e4512594cfe2618bcca67b13145ed533b841215e299cc36917254ca63809328a66f11e41b484288e471ccc3915335898a2f8a999c5ad0c061952997c40720e510b613e842ca653170c1485323898a13245ec531f898a1324618531b8b5228ba98cc4e50ca941be237840520dd4c5e13e860b0cf1159e29785ad0acd4c4623a8c0c9ff71cac38d87190c0a10142728ffaa61b3d7c6a7530ba0de3b2a982c1e325174a2c8c7530384fa49cc30f53018c1e197a979d2e325e54bee2fe89cca5f309f414852f7880a10aa868c35d21a13a0e7418642a5e74bb41e752f183c60a5a973c5a725cd4b8e016801b25c54bb605b80a504f1167e29785ad0b3d4ba65f885ab14a54b9e2d48a4ea5cb03ac49352e386be0d441e252e18ab6161c1bc52df88f64b760798926a5b3001442952d5a5a22714969c4cb17994b4626484cd13910d560d18354a59b3d6c14a52c988f6249a766c5a716b9249e4938ecca58b169c5f252bf8b4e2fca95ec5a713954aee2fe8620a56b03cc4939288a557194c19752a983c237ba953c0f321f54a8e37f87010e32190c2e3842ea543185c3174eb19d6210ba94fc47b17c94a762368c4690ef139443b529b86ae0fb41e752978b4e1aaa94ac40723314a4e16e8120a52318cc29685a7236746cc2a6528b84fa49ca944d0030c3d474e28e91d30c3d49e638885fb1a01498e00288e6a4b3001447148ad800a22b2926c1331a2533962ff8ce4a40f00a40158231016e06b2888c0b3016a4442135c26b032a0c9a8fac27d052933f62d38cfca3e7173c14851e78c0e0c0432b51998c6614bc2fe8d971cf521d68f98874a32b18dc8cc518385f64c948f28874a22308c401681ac9eb33d643ed50b7a3ea195a859c19301be051a766c61f0f6e485c3a98ecca0df46e42155061a4e618927a1c6311e8539ee3db86208f2f17ec73d8796a0bf0bd48fe4fc38d561a7c3db91dd1f8618826d0cda1085d40c637b8290a0073f543db4fdb880e215c2fd8fda9ff710a4232839f0a35279e07989e69fbf138491e430986660c243104d77880a35da0f7c01b03dd3f6e8f386209fb3174c3274c91992204a247fc63304fa23fa7e6cd1323e64bba724ce490c3d159e1c585668b4b14bc2d685a49f17139428e4f8581e6353a6bbc0f31aed3da66b384289aef17fc6bb4f5f8eb21c047654d439a86463a7acd31526493d0e35587b726493cb616a82c89e5311e423d8bc49e0703cc21891b9052d3bf600288d29de3183c3174ed1a5fa195a2d1c6330b4e168a766c42b1d63173c1494d178c6e345a2d1c52d0b453ab631885fb1a153a7e99586249d2313940404e8785ba38522dbc3e50b6d399e26c8f2890cb031443247ed81861fb203ec0bf00f937ae06181a8811b031404649858bfe261247ec0cf11f924de2d389369b0f030403f4cd1807633426b5c4091b0d35a62618d6898bf030462f470384b21c0a3b8c0c70ee11db6019876c9ac3071c73341ed80a207b2408c3d910211f8e0cb87e29abf065c28643f581920fd2480c03b120115462d385508fab06643ea4d5386021cf26a7c4c91bd5003e02c800e8ebf02f43af4d0d80da18ec0388d61238e357c0378d53246a353c6b585e50bba3a1a258c197096119762b8865c845309a4114481980d601bc40c87f31a1a2052747c06d00de344a746c02d079d3a1e2b2857912053a161f88cea9d03103c73ec0ff089139ee98a86209a6f06f41044d0d9a1a078c69b879a9cef0c5c8694e7583ba16ac6f74e7184ca083a735c029002e07ba733c2af0419398e0de820c9b9f17bc1674d63a49a019a648ca8b025531be0db906e96f30134082493d898a24f24c2c471080a11a249ec4cd138d1a4e3498f59206124e626b8444922b18242ff860518c1236607988688963039c2584865876219c20f6c2430ab206fc0f64833881e12e211ac0c107be08d240bc53d005d02062fd808090230d0c1e347ed830a31bc33647eb864e322419047e387de12cc28147c583b207844be438189b20e023cfc199065119762ef85d70bca17ac91283f784ca082a1fac24707a3012c04441f780da03540c2926483ab17f42958e630c4105062388475122900161fb800503ee0fd4002805f18e205041e881f7073a3a1c32e41418f3e017c00281f707ea3a4474c80051e5a05040ea864d0c96017c1e88c911272)))) (q (q (ReplayFast.packedGroup 6 0x216a36946b07a614e42f685eb010e0214178857b00e617d413791430cba05b40b48495072e13f41f98461005e02e4074943d0332412aa3ac4d5082e050c8da9473a79a12f28dac4d5285a12e41e78143236935fe2048405181134862ee8d21023a493c91582d30166395a3bdd2f90ef635faa38d1f905f6510aa37c2fb09ca2c22a36c53728d71b7ca34c24d0ab5519e312808115db1edc90b92ef15d951965b1932528c71edc90b92ef15c52a6e17d8b10952f2a5c54d847b15411b7e2bd86de90eb2db458e8c23043a21d2a30c61921fe17c2a2fc7b70f821bbc39382410b522d4c2758afe8e7f0bec39f545d89ca2cc2a2dc59b0b6d48260ec8fcc85d30cbc90482e8a8b3103ca16543b83b250ea72fc4791e52397c5e0545783b24bba98fd3f5263d51569569453814602841935451a64a1edc90b9390a89f318c10e8b448dbf012c36f8e04a89b12540955441890a149aa1fc1670c9d508e2728a6a943f287c040537da1d2342a87fc289287d39fe03080af284528c65228a6b08f2298a50fca311cfe287a53bc19b0251287e50f85ad144129b65128a6d1462511453c85ad14e928c65188a3294db020452a4a25944a29b453e8a77273a18dca20937ca1930b7408981229dcf3b9c85a4f07a1923c1c10990fe94cb09fc8cc4a4794fa29945238a770c3e10149fd92108dbf156436f543f851600ba32dc6550cb6180c59e82fb1705370e9778b108dbf0bc42fa86df1b560d4426d8dc307a5450e137820b0136193a88ed0e1215a084c76d504ba27644dc870911d225e3b6c8a1904b04be15940c3808c8dbf0bc42fa943f09b603fc327800d0dbe05caa1fc2f104de012c2fa8379005a082c04d94210c9e05b426a804b06f200b4105834f00420214039944d09ba0fcc05c8495287d513624a8c1109fa512e86390fd04263c12577caef28923d6413f8af0a89309fc576544785f647e497e82e8a88b020491e82fb0d1d2bbe5b1932501021edc96782eb15db2bbc2d68aec8d1f1a3c5875443968216b459e544189922f5a4a5c94b09be24caa1bc40909d24842a1ac4db231a00bc07e84449d23356c3db921725de020474884e116114ecea1b9435276550fe095943d85ba0454091543b9626300413f9060a8734bbc58f53ad8bde0b2a768c2fb1da20ba25bed3b115792d365a68b5516da11e45be4b4da75a11f423d8b4ca86f2f24613847918a950d623e847b176d50ce1468352a8631c1c3ed542f85f6220aa16c4d5096d50ae16c82ca90eb4bbc17d8874950b09fc13e8a84a8534644992542783fa4742a12c4e117c1508e02f80ad064e0b22733c0b9010a399a9a9c621264a4d4aa10c4d90c9d3d667ac85b8a83f12540914e9197b23a445f15335a66a2f5aa0ec46b28371364293541980260084031837f077d505e20a83cea82b11c423b8a38a03311c423b8b9ea02f11dc5a44e95a0323a541d39016a6f7078c9bd4dd59baa12f2861d0a12186166c86452538c0a494aa09c2610b6d50462628aa4a81f13145ef540d84ce0ca2a05c6310c6630929edd3db0f8d4c2630293090ca9487e248921ea8132f842628bd4a80f0da45ca540586d22e2aa01c4db088950062648bcea63b1c043e0931ca7ff11ec5e9537987be096c0974817a6f2153229dc53b102d494e3ad9193081213a423391f9020e494a984d30908cd1b4e36886d29c9317ec724526189ca48f22a8d2610aa13e862d38fa09a0711d468153fd8b56169c53c519b880e10b6300842c878f0f941e34fa18c3e466c7d053fb8eb61ed29fcd3db0ded4fde3c486e123014c7e98f8c129c83181420484e91c8247e29f8c4db27e14fd626484c318154fce0968172a7e348842f093ef81fe122c2224a318b5a28c29f6c52d0b414fae0f092f91eb63e829f4c1e327cf49847d04c338c6a18cc61953e583fa15a29f1c3ef09fd4f867d98290a5d347fc1544d2d89ba34b477852e7a5ce4ba29efc35b03bd340e2ff8d02a7bb13749805063816e418a9c6c3ef25651e5e9c68796a7b747a425153d98c6a18cc5ef53d78716429a9eac029005a10629e9c0a50a094f4635587d90ca94f3e318863318c54f361f783cea79709f48f853c9a7763ab28cbd227232d34d62ff8d34a67f13743175323a6464cfa9e3caad278b16a450253c397a616a452453c1803200b41bc53bf8c6a18cc61641ff83fe4eea9c2c63327094ef668d8701052217242e18d0aa7772f7c2d48a4aa32f101c8cb53b997d216a452653b789c228aa9dac5c90521233e00288ce86970d2c1484f698b9e170c7b44c078c6a18cc60353b3982611fc5d153b1959e11e455053ada75a2d9a9d7c1d914b54eb623f8b48a7572ad423e8a9a989b2ed462a8c51189a0e2c2d69174a29f185c16e4c11982211b423a914e9823304423893aa9823304423b8b98a75711bc5da514f88e62e82874c5fb0c0217f456d43c5805a006c29b83c4a0f741ec8a8851920fd41ee289851120f541f683e914f0a2a454a0bbc07500e605da773d0e904263b9a9d4c6350c6630f29d3c6350c662b0a68dc7c11a354e962618aa4a74702dc27f53a181ee1a940d4539f86a20f3a9cecbff0b52295a93fc05924fd4e6e5fe85a914a94e6626d80ff0912112a9cbc0ff02f1496e20185cf24b54e5613d8290a72748cc32b539183b20a429c7c4e90b714e369928f430f6a) (q (ReplayFast.packedGroup 6 0x28d453a8a7905f60f1630185ad27250c9619293cf273636ac32186f5078a29f45769340878b325c19293cf0e824e6c6d5869f23ba15ec54b8a2d078a17ac43a855b03a2370a1e2ca6d279e4e6c6d586ab0fb250b425e84dd025a196c1e2944305f607643ab48758e820c942bd836314da36ac9cd93cf03b21a7c8ee887523e641ca6d5cbd509922faa64bc74125e529b6a118a6c98bb04b4075816e989b01e462e4ae985f60b9a518d35725dd289604e80a904f10c96192874125da2db42bd86f9010618943e08727065e0ccc518943b144928c60c09445060613743298495073231347cb917d22ea035c03780bf0a2a017411246f984c608b2281c64f0df205d2192c74125da361c54b8a2d16da0c9428284ba864b1d049768b6d146215ec5b28a2d1ab61edc90b812d078a137424a942d0bd6105428181d1064a194c977909115d245f2281d2e100320fdc2814b6da5c60f3a516d32314592a5e26d84d918222a5a172c21d05c92cc69d98c9716d92a5e26c874109b613542608a2d8af64c7c5168a9705f62c44a2286531661361e05992549463514c7164741810628c426c82730e8128c60418a3104e6136c3a04c99807e361a3a0c5f505de193c2f28c990e82156a518c2ef010617d46d58a310c9e09cc3a0c2ef02ea05e40b5874096632cc45b64e058246064c9144dd5832a48a2679c02919e536be7ca8f0522ca317c8bd4dab85de020c2fa8a310c9e17942ad8c99827a05d40bc807502d6037496b804f001a31761a8802e96db4ee47a14b31810213849dd8f4295e30f4c29b83510ab528c626a84c105de09cc2bd8b31067a0bd49c28b6d2766326464b8a3115e2397c6044b6da8d22a5e54b938518ba2db452a4b3198222cc264cd3b91e862faa64bc47b27863d0a598cb3104e61354260946896630b545984c5da47a13849e44b7d803200b49704b31810609cc260857b152e130426a8b3116fa3ab409693c325ca05ba54bca9717d52df659893251d5a1edc9e1919727752cc63188a5516622db65788b2916da30f2598cb11060e2aba281cee72896194c78340d787c63262041c08305de17d406b84db0c9e17942818b310ab52bc69cd8a5509c22c4434085c30c06396c62e40d78106053c2818af109aa13640b6816901ae2cc613980c91941035e2bd855b0a6e14e4139944d07a6130411783390a52197406b941e952f4ee475640d785aa041c08e80d7192e4ecc5988a9703b228c254bd3b321d24c9454b87b504fa4ba2598cb7d27724ebc7a193b1060e2cc264bcc971a43076452a4c97a70a4df49e193bb23364f1a06bcc1101ad2df664b8b7d060e2c4264bca9708f611fc1838af481af428484c90c31f8e40d406b90b495e30bbc2fa864f0bca19d42ad8dab0672003236fc59b0445140e04182730a051a6690b92ef162505ae01680290c7648a492780b50ac60032041c0830dbe05ac57886990bde39f2578c4db0bea36bc2ad46998106136c36f80730092325c0f28af10d32058c2248413231a02b49144c978092020c36f81e9005206f4578869909b6058c9148449089606540c985e10696048234cc08302d61a62578c4db1d0105ae04184db0dbe05ac1788449089617842f585ef08262bc42ad4b8389d213946174b6d84fe396a578c04928aa01240f481bd069604841658117016626421a5c34b05b92a5e9d5847f152d02168fb82908107020c26c8085148f11ac29341c18336048a042c083010a1b7c2bd85f50382156c2f285372842059c5238af118024e7499a93851d3d2bc652393850a52348464b939b122a37545bb8b5515e22e0c5b6840704fe45da6ead40915361a02690c4dd122d0706042804903d200b40e04c97a47a3d6459eca1f0d1e0bec8894a478bd613646ea84b88a033b4c10990d689e70b2c1a5c11d05a5070604184d9010a15ec2fa804903d200a40e084f30a0201240f4802908320d2a280c4d9284219d42808d2105b90d2e02481e903a201ec32381c30a4617e426e834a89e701240f4802903a2136403d863b284205ac291852709ba13cc59e8121022e291c0de81c1009251541654b3d89ba18ec02481e9037a07040e8807b05ba047470281c3148f17e41a5cb3d148e325c30f8c63168a2bb42d4827f0695325e3db87b5242e1d6c9778b3f163e49ac5814b3d8c622cf4a338b55170a2bc45c18b6d04fe14bc64b4b3da09621d459e94710ca92cf63ed87e10e761c9c2758b3d24d62c02825d325143e48f43db87b505f61bbc3ad945f048216a459d926b163538162f0945505a52bbe136820a810702140418503809238121e2caef14d9020e36f80850a060f142fa855b0a7217ac82591b5285a020c1e780b704f1412e26a863b279a412a88ac3f107292bbe5779115170a087457851158102444ea249450a09750fc25e4c4da22a194c8894aeda89e29f2192d32515da0c9243ac87514c5140e042857b28d6140c516cb4d28ca28b40ec8a6c945b07649db8a2c8a0715ec04283c528d6032413c8267182202dc1ca80b30a0612548aa8c4d284a412a8aad325288a1f0439392ab28de4552a35c085263f4ecc98f9469a70a4e7474f8c00a87b0bec1985143865e380497743c5810a1b7c1e2504b96220bec8a940d7819e035a042c6df0bea0bc404294210bca51a2042cc1128d614e4a36808700e60214a3a88cf005d) (ReplayFast.packedGroup 6 0x4bbc6cb81d10a562464928855b077a43d2448c005242e17e42f0889111ae243c31b827f260e12246cb80eb0a56111c1b989289a3f136c07f934a98e71d4c23a8d4f01e631cc68f47e79d1e1f9a68fc5d3027a217c3fb84d523ad31ce002832d00c601843c181fd1f9643d206cc0d9019a10aa448c4df1121256613f82e6921b23dc272890c90d7156c4ac430f91ee42dc30e85f9061e11d42728005213221ac16a861b202e4c0c2bfc1e10afe2562435d0b711ee11d431287b70ea60c3c002909909ca017c806883f89121cd647b805f124249d46a744e78912363a187c6170c2a194426e88f7216e17e423a84e709be138c435886f125609f4312867f0f6e1ed490b91ff05560c3c20290b512390c3e1968c7304ba1d6c00284690cf20d241c88735269e0c3ca2b8273107d31ce02f8c7290d723dc85b84750bf2400430f87b523fe21ac13e81fd055521ae2fc84750c2e187c3da875b08d20e2c3db921710a6460c43585f9232d21ae030805f1a3e19e4295858710d5465e02f85610cf231ce63982130521460e30b827f1095400647b84df0c2e185426e806300c2017c20284572002460c85a9250a307018c02f80612002185c0fe885ea16b178485a517d850a0a9a8bac5650101403e02f82a1201d3f2e03180611d86047c7e5906722ab03cc07a91438186069c9618066a16f42dc4835121880a1324031806100be43f480f917322261f643ef87531ff610a44718363077d444e2fc91f90caa0a842b288790c32257285bc627216d252e47b84e5129543a60029098a16f184c05682db192142d6269919f096d4286031806109ca117c229896103fa43d284cc4e511cd424622a9098a097136c8eb503589ca25ca80bc4e510f53f9e264847b23a53f1e26684309f2f018c03090db08be438a7b4c63704fe19e27acd2170c6e09fc33c86ab0982496a783c28505ee0a9a1b3c3670ab5251e0a0891f08da251a06bc4dd01ad3b9e26d93ee9dbf169c9f64ed38c72495a748c4cd25a524b62d3892c99a302fc6684b338c622cca6e8c4d31ba1217630982d910b93a0602c92769cbf05f48904c8187b2320272dc3ad0072019a716c51b1bd247e262ec4d118b938160278378827349bc09c4939890a24e26d7c4f50cbd330618d8319017131762788522989b068c265851c969b450422f912e9687044c1674b3d979211bc6134b31989a12f2352c6a516b12ba6262932e952f2d442d68b528d3349bc34245039c1e048214dc2ef198107fe3db81ff278505d65c484c91719020e2078413245101f6041807d05e205d426d939682eb15ec03e82f1010617d4281817500fa0bc414d450389b2140c26a8c01152e020c0a78495182213f45c18dae8a0701f417880830bea1a645748175a84233040ba85030c7603e46ea80b525660032574c07d05e21a6414dc5f5092a304414d47418a722df234cc4d9010601f41788a9715d207443a093b30d321edc9aa861e8e8301f404182f1152e2ba40e8874109b22cc46088d5b0f821c9c26c84d505e22ba40e8944525563a42598cb4d28c6356a574c2530ab609bc29c8230952f01f41788083152e00b42ac8a30952f01f4178808306f200640f38a3184a609bc11842d189ca0b4203ec57b00f9059617d90b725dd01f60b2941d00f908f610e823c943f503c5e9487588e2405a352c4c516ad059603e8165180211d46278a31084f17f4957416582ca109c03e846b0b4303fc6c74427982201f20b2c74100fa11ac54b816526e6109a0b2c74100fa1684213837506e201f404186a508d601d47f38165005250d2352c0ff02dd059623581651c0916863a0807d152e020c9cb8427969a4c8c5988b3c80fb15ec03e4237890a148203ece2d0e8201f411b4325843a515c76f85a080fb1d04192807d08361424041814f084e356c3e0872710ea13ac6ad87c10e4e1edc90b86ef0bf629b41978333060a0764944829104820a0c05f803b2741196e35280f6884f356c3db92cf0cb501f63a0808300fa396c6ad87b7259e196c43a8d5b0f821c9c27585fb14da3ab40ec9289084e2c1232dca1718ba289a03ec74100fa08de5a1865a80fb0c9454b874101064bcc11b85fb0c3e1f0439387b70dde142450f887509d629b403e4a1f8bf6187c3db92cf143e289c26e84bb025a285c515c27f15d108de28485fb0c3e1f0439387b70dde28ac43a82370c8201f60ec8333065e0904944818100f928ae2fd861f0f6e1d4c9678a2b1cbe317696d827f18ba2ba272fca19070e286a72dcb4314a928ae514838714552d0e5b18b1105f607648a142379d5a356c3db921716864bbc11b918296872c140ec8f6905212cce31b8633168528c65188b32864b0c94716d43b14ad325e31a863716552cb61b8841108910c962bd8324946b28d45844a6d8b522c3a51ac4c3160d0c961928741152e28d45368b631d022cf2536ca35064a1d0454b8e81165928d61928741152e29b45b18b3d16220bec2078a3528b212f426e812d09d61c8438f92cf23260b9c2e191f8967b4e6c318936716222cbe27586ab0e4129b619287411ab61ed48c98a6d165a516426e8081167a486a596cc971ab61f04393944509d638b49dc8b2f16421e5c5964e2d89c22c1a64bd363144e3ab453ac5a916c129b63a08a35a5da4e7a516c653214521d66ad87b715c6485ca2b465b9446))) (q (ReplayFast.packedGroup 6 0x4d349408ff10a3a41ac6c6845b193a1dd217cc0f702720a1c0dd92590bc2138c07b8139050e036430b887904fa06ec2fc805f123e1014232875d242e0c3c14940d9837603dc0c88139050e1fc447b85f900aa25cc17c80d909ce247c24a84c9080a0e74232871b0e761f7c3bb91f90caa147428d8303060a0f7c0d289b08503122492c40d9837603dc09c82f9050e49642448139050e03dc0dd8191016202b428280d9050218644ae838f0532018402f900705f225cc3f888f7123e14c417a8303060a0b2408f906d1f9e06940778e808a6321a487580eb056e0482140c973015e02b40308879065248fa06cc139050e03dc4b981bb032223dc273891f01b248dc43c40d9880a132431887f10bf2015414c861912ba0e342b285610caa4c243ec87df0ea6365c3958d4f01b20a0428e80f50ff5139e0dd80f702720a1c92c848905f302c40568505050e25cc47b81910bc2018c030805f224245cc87e901f123e444c3ef872b189a24ac40e413985f203dc47b90350c2e06ec30a895d05ba04e2271c8f700c612244959281211104e643c80af015a018c030805f09c6402c86d82a1064204e2271c06100be117c0fe8ffe85f323dc272860f0c26184443d80052132124c272896100c2017c8509004832323dc46382870c1e139446540f78376064407b88f70bf2177c17c84e51196185c42788ad2516074430f87b70ea609f4945903301d6138c27388b689c713248e6836310fe18dc67285490ab6230217cc8f709be22ea0c8c0f711ee137c17c80f709c617e430e81bb0322217a271c61712950be607b81bb11ee0be426084d309aa007400981050bf2187c3db92170c3a017c27192df024213948a7892089c70074009810500be0484272882b05b90be647b80f70bf206ec2f084dd097204b43f48183034a068c17c827d206603ac14c87f685f323dc2f085f90c3e1edc96787e7242e001402a84e309ca2114415883b0c36212c42c87350c6e09fc4ac92ef05f2344c20280ef01ea4a3c0da8d970a6219ba415c6171056207a422d0990c2e214a41dc87b0c2a21ba3f4c5f90c3e1f042dcc727066504e6031805f2012117c88c40f791ee06ec07b88b10bf2187c3e087270fd20cbc30b85f90c3e1efc3958c4d103e20ec14c87b50eb61edc90b882b126610246818467030a19b42dc86ad05f204e2415c5d309aa22a4a2b884505e23a6a3f4ce4905f6221a2dcc61f0f7e1cac3da875b0f6e489c26184091a06462428d846700da0f6493f40f781ee18542dc87e910f6392417d884a8fd317e430e81bb0323017c13e830f206503de47b85f90c3e1efc39585b9189a1ed43ad91ff0f6e485c002861d00be20ac42988df0fd209f497c903301d6087c0c8883b01ee106ca0f483b8f821c9c351c1a5066506460d0810d05fe397c0c8421f819a103423340f780820014031806100aa03dc351821f0d12019c41d84651d86102c728483b871e0e346b74569840615a2415c8f70bf216e42f081bb0c3e1efc3958c4d0c361cd407587f78c3a017c94947358c3e1edc3a98d4f206609f442c461b80be122449587f7024609f49c545b991ee06ec2fc805f109e22b413e85b9116e122490e90328b73187430f87b70ea6017c6a7830f81d64a4a0ddc96d10aa02c4056882b0a0a0c3c47b90b70c3a0cb42fc8c73125212541ce87350c3616e42ae861f03763924183832d0bf2069c44641bb8c3e1efc39587b50eb61edc913875300aa248449993f51a9e10147f38635231219ec28d80f5085a119c23280c702fe0d1c1f0812d112206ec0fc81f68e6b31cc2fc82d510760bd47248d670e6924a602f89290b720b5409445b990f616e442c49299252450419c915298e702c405685050bc2027c031806100be0154010801d002631cc1ce848921fa407c7829173125606b436a814722f23e5482d8071068e0f8401980bd030a019c341926924e21cbc1c882030cd931ce05880ad0a0a23dc30e85f900c2017c93180050c3e020472488d70f6e1ed43df826105ea130c2048d03244e1d6c395883b19b6462423384650a36186c429855d05420234764496d88b242da495c4db1a7d215647b90b708ea2152494c06100be43f4150901e90ab215405880ad1056141485a490f815a017c00e82d5028a03fc090485590aa04b4415830f11ee42dc2fc805f121e24a416a883b05ea47e43ec92cf024225640758869111924a630e861b0b72160c77e45b98c3a186c2ae832d0bf2187c0d3c40509921edc3da87bf0ea6464c3ad872b1ff6353c8e6921b0b72119428d851d01e60d040c083e9034d243e30e832d0bf224842648405121e20ec30d926310f615741ce861f1fce1edc3da87bf0ea61d6c3958d4f239a119c232851b01e60d0408683db034f031c0d392450721243e2fc82f511522564680871090ab02c4056882b0a0a178401083cf097d20ee030805f1e5920ae85b84590c2e21549458273000a07644158587107524360318ef90aca3c22448c0611d9240ec033815112d9116623a88f6861f23dc85b830f121a17e430a861708ea187c3db8753242e116426f84dd0bbe2244437892b113242d431b92ef123a10b40e884c9239a151c1b1855b12a1234e0798eca912300142fc86150c2e11d430f87b7242e116422f84df031a13742ef806300c231cc44890b511a62164446827d0c6e) (q (ReplayFast.packedGroup 6 0x243617b832e91b318dc8d044af8bee0bc4646435d86ba12bc0d648cb83c6139a463ceb9075242ea3ddc0190f7523060f084e6917707f48be48b7837a337a456c5fb0b564dea454c5f70c76134c32748918bfe137c8ea487f890a112a43dc4d109b2051a437c1e1143921ae49b847d26c1218e02784428ff7473420291de8fef218c3fb87fa90d3136c224486382b21fea42fc15902a23cca42ac5e12759213e0c080c70d0d212e30581fd1e0d21168c582f725e9210e9098842907f1334355483b9076055c0a88f5290773cec0ac902a903f207c78e4817902e3c4a419cf231f5a054c7df482b9f4e054c7dc481f9f76054c7d448179f3e054c7d847fb9e9e054479b47f782ae409a3f8c1e103b2282a3f4c03700cd1f9e107820b057648923eecc7d02511f460e18cde8f9b0fbc880478382fe450a3bdc03300cd1dce26b94408e6b005c39a42e7850a0b9a39cc06f00da3cd239ac02b06f51a66016802b286519c69668e188cab39dc0ed461b818e1f4230cd07b20f909a60e2826904110d5e1f6835703bd16e632e8f870ab516ce1d286708aff0d449e6456d984a1214629456180b2016c155453589a213c425c453198361214624451381d64b6a273c4e70b7e205a273d19d0c41138e07984cd124d128e26f8d92871f0f641fd438d8bfa16b432a434b8bd612e425e835f2799069e31d81a686931bc43ee43278e024bba187d1eb09450c0e303877a85f3127c81c4281806a033c0a880c302761a6403342039ac2077c9ef802d05760832100c513030637aa0fcc4d3106507d624591a683d307f42b641bb8ea61ce20d3c4d50f710646983810ba372353a07bc2f5267d015606c80f700aa042c23588f70c4a1edc90b8191034e258400288e7115215fc97741a788d618943da9193000a187403180610cca0bd40d3832d05f60d2c2f68579113106460c880d901ee0154085846b016202b428288f7023e06ec085846b11ee18943db8753242e001405780ad00c2017c43d88e705aa122449084c9239a0d8c19388a905a64bbc2f681d103c221aa0ddc00500c2017c27280810376401c8368ec903723f3a0ddc06300be1594486908b203a3f8c0dcc0c3001e00d46b1419181b203dc02a846b11ee18943da9193000a17fc05880ad0a0a018c02f827d032218c4272866526d202040d381b90542159480e41b980c6018402f90f7200e157c22d8678834f13942ff846b00c601840d381b911be15e429a852911c223742d385b2837312242c1891c832303dc02a846b000a239c24488f71242132445486250f6e1d4c8e68363080a485c31b92ef085a07440f0852910d5042e23588f70c4a1ed48c987b70ea6001405880ad0a0a064408581b8832311ac47b86250f6e1d4c00280b1015a14140c881b9907e239a0c8c6250f6a464c002806300c2017c27286652262438c17a9175059221bc2c188528217018427281910cc9015607b80b1015a141406c88f7015e018402f805501d6047c085828712e606e443c82c9059e0bd42f7866510d2228c19387d9123e243c96780ff087a12e44ac881d026624ba0dcc11f01d611ac1008973099207a443481f905423e5a085c0f711ee06ec81a405581ee02c4056850511ee497c0028055050e124c84c405588d6018c030805f00aa25cc81a87f124b2122448f81b90216231c0fa92330cc907d646382fb1145042e26481f90fe20014031806100aa0cb416a8879021a042c1508ec922aa3f3a085c10b04fa101426488d910d203d40fa41f9880a1814031806100be119c9848e9d200e40743ae83e90aca030c3a98313239907d608691431df23b2408686050c620a840fc81f50cca38b43ec80c707b6365c1a4926483733acc7e0906d21163fcc01a80ef03710806140891e83d3132428e87750ea61e0c6a741bb892643a20dcc45b0c0a139431884c90a3a1dd43b98753232606e48e6866506821f3465740f788c2036407b81bb034a07a407588f700c2017c07f881f040225cc2ff90330c4a09ec13e87c110f61c9c16a82d320be232a100c0050b12239a0f4c8f700c6017c23a8973050e114c22785131fdd06ee07b80eb11ee24846a787590e024c1c45440f7816202b428288f700c20074009801f01ee04140a784e524820a1c4a390fd000a084c86381e9046609343b68f94834b017c09441a189924b220c8d00f21c503de07b894b050e02c40568505034224bc05880ad0a0a48ec20488f70c0a0a1c31880eb01fe064443c827d1d961bdc8c991e90cf219548c4859712cd064614380b1015a141447b82d52502064484741a1a482181447b80eb00c211d487e8213251103de05880ad0a0a103c26984b9015a0074495814481b303dc06c846b00be18a409440f791ee036423a80d90376178447b81a101ee4a020d0c1bb01b211ac02f8129229e064647b80b1015a018c02f90350a0a3fcc22a908a8273484ca1e40f788d624ac4a340d9837603dc09c80d905f20a1c2f085f911ee064430a895d0c2e496443c827d0606247c20284c9071a0e3c3f885df00aa0c3c0d081a509c61c143ae84e70406119c085820084070a1c30b88790bf23c1c451420184fa080c100856124ca174443180451b49138e90b875325f2473427186ab09cf18dc45144e386c607442a4855b12a90c3e93e83058b721df2181c28711ee018402f84891256) (ReplayFast.packedGroup 6 0x1006028837e836717dc6b68da7197e1db40a7815919da049e027810481f303a42fa85f7049a369c02580f902230d441bf40f981d209346d3804b048e36640378d6d00ae022c2fa85f71b5a0f6407c8067006a33b408281631a920ddc0be81110d0e096c6de411187b21b4443283bd1b6903e61ec85f50bee1a2c36888651b6a0ef41bb40e984de09cc1198039022203a41268db1075a019c960868b0e9603e41c78dac81f309346d8808b0da21dc46dc83ef2566125c2598d4902fa17dc03382810d061a2467681490d6e011c082814f0c3604ec6da80d502363462074c23304e609bc088803901d233641d680670d161b443c28ce081d3022c2fa85f3046603e41ce83ad0746162c6d88e5d1c7e15741218df704b64a6c0748e4a81f300e409380f91b61049e01c85f700ce1db4342814f02b24a945bc8ca71a11044601c8d6d1b1226441d68cbb01f3329c799869081d30d0ca2d40958bea192c13a8ccd035601cc7eb408b8bea17cc1398e6b0802025406d80dd01d20b7408f829901f236d468c8d490cda46ec3448db10bea17dc1d8808b1d6503e6200809501f2005c13a8111018602f436a8cba822303a404a811f0c920444089c5270ced044613985f301d20b7414c8095023e037406d84011aca311c69e878b0fd103a620080e9018635e2074c09501b610042fa8e6b1b3a03a400e8023199a0f5c01580170be617dc0948e1119260df47038111075a16d2074c09501b6349c06e8d550bea39ac6ce8401005219242ec826f01d2067470b84b91af2030c0938e070222044c34181b324e2371433682990d2d049e2fa85f70115044e200809501b617d47358d9d01ba35546bc80c31a4e01b401b805701960444341866708be0d0c70491c71c19044672d8e1081d3174c2ed82cd04121aca04ac0950bb6176408880e90be6065c09386490bee148c24a826f005202542ed85d9022203a40ca85d304e617cc09082dd05a6160c1054095824e10042fa8e6b005209bc04a8113023a08246ce86b38426371204ac5f51cd61004093801d0046333449983d70056005c04a8db119da00d463c83d70bea17cc2fb837d1b4e0eb42da8e5a812b032c2fa840104de00740118ccd12661acc0158017005217dc4b98c9306fa02522dac68b0da216d424a409587ae17d42f9858b1836025434187e90426396c1d38dcd0aee38ba04ac5f30bea162c1eb85d324e21ca439682131c8e02541f683f10aee374c32f8ddf1b9a20441d684e9172d02562ae85d70ba64cec14c810f012a06340c585bb1c9239441d38fd29ca317d42f981e11779391e2ae8e391bc60c4c2bb8e469837157460d857704263472649c401006e0f5c63cc39d1c56019a4b9c401006e032c093826f003a008c66689330056005c0148d3912e61a0c63c83bb1c7e117c72c83ef0b06392c1058071068e39446eb4c7987ae015c2fa85f30bee0df4719858b1cba15741898e3f07da0fc42bb8e4b1cb2375c0c6825f1c9d25ce200802b002e17d42f985f70fd2084c1ce8dd706fa162c2bb8e33074638fa499c0c501863622093c6b3080217d473580cb04e636d401b89330532044c0938d3d12e6043c8dd8689188e019c0628e52988f100401580170bea17dc1ce837d1c6a0eb472949738316084c71482b31bb524ce2f98e868d6709cc23586490a4e1aca36dc0c518f11ad633b8d9c8d6711ac2fa8e6b0be619dc8648d9c8cef17d42f98677126611c40f08c468cef17d42f985f708da11d44b94401993e09cc00b8c9b022631c414c85f51cd631fc065802b0be617dc63d8401073a0df42c5817f021e324c2ae8cad0d660e7c33b8c950aee320c12f81b30409100663d827319360a6406586db01b603746388c77030a043c35a86d10801326e2f982dd1915100606384010a32328c08f8c8a8db731ec06385f51cd631fc139827504de3cd465683df0db61d241fd46db995a31b4015801d0046176c2ec823325324a946688c69048e321c12d81b50446166c64d83ef0db602e4259811101d13cd66368c7b19521dc43a5927b191617cc16e82990226003c6384f33a582019a507ca0f07f53cb689c8f8704a53c261bb8e329e0f00b400d91289d930ddc667478f80961e3a75cc5f50bee0dda3afc75f199d3ace06287e91cb6369a711c25b1c4512b60cb84ad24b93a7607281449d370b6416447cd89561f32716c019005a0df270cc4cd17a137ae26c83ca914318dc31988a09b531014238842a9067463c8f2918a8d271a4c41948ef900e133447744818902149a66fc4d919bd23d647d84c311e92b3603980771599210e4218d529b4b0964740435589960d5216fc2df1f39364e7a4902102ae3eba6c6c0bd0e1d207e0ab8f4a83b73cf440f40a98152029c0ed83209adf054c0d44217842e0a526b3c02d00560a326b0c5a727d534fe31c861526c9344e2ff8d01a6c224b2672c6411181275e26584c913ad337e31c864e99b74dd45f44c9d84a60a0e06486d481db0a0c0768292991b132c3554c73874e36a260dcd391a6634bc062831294cf1e04505d26d0b9a153a4d8d2470d0925ce0f08c1892db07844fb49678c024abc97c496183c20764533494b8b9a0a42499c5f50bee078460648cb8b56232a497d24b0a9524a60628e5a8f1f17d42fb878e9243192429342eb84fe0874175491d83c250a2487c60b27c9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c72398c4d70891080e73280c31e3205ec059805704060a6469b8269041e3c4478a85771e3a3c9c1f4825925821fa41d38f20840739940618f19016a32cc6588f171e4e1cc478e857704051cc60bd826107d2117c79281971e1a387c335c06d1d010d7614c82088213071478a806f037a3c44785897304da117c792819d03621574658866b06ba3c7c0848f2086bb029410381c704da06741ae8d3f065519ae7888f0b08be3c940d88025003e02e41f78f211e3e3994084c34700ba00dc67b808d0e6204243354973838a3c5412d8f269267066408b48b784ca3e1c107870f1e21219678f83571e391fde0c18f0e8fdb0f748d1478b9e1e1db402b80bb1e4604ac15c82b51e263c6412e81810e5e000436d425980de09649474785823a3c5a3b6cf210ebf0f7c793470f84263c5c15c8f128ddb4a343a5838e8dc70ce478b46df822e3c2a356c2b91e2d1a3612d86ec8cdb098c13c8243246a3c4c78882131cc90fee1598f1686ff0a6478a8e0b1e190936786817d1e1d091e787817d1c1e3c320e4cd7b12b106d6222892b1bb1044e0898ff91dd9044e1cf83a31dfd04462d58a5681d31fdc7d14095805a07245be837e801f03a463d80e904e6003c14c8c9a81170f6c1fd400f81d209cc119811100c2044c64d8c9f18e2031c0bf808b024231b41598cd5019a003c6478c690d5a091c1269299190e31fc0da870f0e060f5c1ee8c77012a065c654408b81d2044c6388c9f0222022c325826f0cda15dc796820b0d1a00b41eb81de8cdb044c13980e9193631c464f81110116192c64a83db0d1a3cb4103866d009a332a336c1110c9619b2346c17f018e17dc12385d902c6321c63b806f01aa3a0412d8cac8cdb48d41294113822603a43464113822619b40944113822203a432485f50be609cc16e82b91946048c45b811318fd12762fa849c822303a464180e9022219b4346c11d191519b602f827301d2326c08a809507ae17cc2fb823319462484608839d193e031c28c83ff19161d2408c92a518da334433b8c69049a31fa2d9c3db0b650446088805b01d208cc3368c7118d205fc03580bf19aa31b408f8ca3193e1464656825f07be0892088c24d01d219b40888c7e8cdb03a42e985db04e60b3c64d41118222091c37180e90c9219b408f8113194519b66388c87193e31b40bf806f018e0f7c19fc0cd1d01044665680e9811617cc13980e90d1a091c36f82dd0532044415982b5067e084c33646e384ae097c6ff466d8186015c6e08d1d0cda375c6f1806f02fe46ec9bc466d8bee3474007866d19e235340b185d8867f1b7c13985f305ba044415980e9042635c2088c6df0be609cc371811d0222345408f8ce9019a35f40c5875f05ba0a646c489331b220f7c38741118ebe01bc36f86e3023a1a34074803700ae030c0888d2b0302096469c8d4107be4a3c96080671cb60e741d38d2f0f1e34ca088c0c301d21d7c0da86df0dc6047c346823302fe0cfc67d825900de015c6848d0f07be4bfc94792992582088c72d859b19fe0444682433f82fe030c074875f036a01bc2ed85d304e617cc36f82dd0dc60474169806105321a34039803700ae022c2fa80cd001e1ab48dd866b0d120cfc033839d0b16081c2bb802f00961db47128e5d1c7e0fa4387476d9cb60e9c717475f8bb6174c13985f30dbe0b74371811d05a6047c14c868d048e03a401b85f51a4633d46ba800f018646ec3448067073a162c2bb8df7074e37c2371c2730be61b7c16e82990d1a091c074808b0bee1d7c3b681230bb2053c0b186e31aa2348c6fd8d750fda14646fb46e38d1a17cc13986df01d20b743af876d024617dc04585d902c60a6411981b50f0a35f468a86e31a891e1634685f304e61b7c07482dd0ebe1db409185f7011617640b1814f05321e146958d591c521fb428c8e248f0b03a40da868d0be609cc36f81230bee022c2ec816305ba0a6411987851a7a3594371c6e30cd91e16074864902251db608c82b9042633c23afc2730be61b7c16e80e90c9203ac09182b90226084c6ed470f80de3692371c6ad25321c0a36fcd79018603a434682471bce06d402b82131b8a01847088e1b07be1b8c34187e91cb60e741d386df1c0d1b8e12d806f04661b8c397822302f6060c2cd80951c2e0fbc70646df8f1e3822346c0e9006e09cc387868d018a019c34192710dbe33242f982dd0eda0a64658875f023a32ec0078cb48ebf19243af476d8c92047c3afc11319b91b7e34680c50e1e1b7a346c68d0e1f03a42fa85f30bee0e742c5870f0426375c2bb872d9c7e0e8c784470f8be617d41ce858b01d209cc11983ad07620e9c38785f30bea162c2fb82130e5a15dc1bb8e2e8e5b17cc6e28ddb05ba047c08e829919e2347466a8d708e1f334c2bb821319851b7e119870e8d1b33641198d8c8bb3011c08245b581f20fea088c04b0bea17dc08841b3871e166c07cc7490d420f22074c26f04e603a406180bd1ada264465d40e98bea17cc07480f9073a162c0d9824d1b4e36c43c78c7283670e742fa85f703660ddc6d341b3873a08cc1218eb91c6637b471c83a704b638bc3af857725361a346e68e310dc606dc36f40f981d217d42fb826f04e603e46d88e331322090c0288f0706fd03e6074808b0bee08cc07c81b30b6a3604667876d029e05645bc8cfe8b6b090c78385f50bee) (ReplayFast.packedGroup 6 0x39941098f11011a3c540c98f2507b62df407c87cd06263c6a046c2632405016678e80f91cca01647938f21011a3c7c1f78f25032619b478a408d9cca0e9c5be86ed19ed016613980f91e4e399479083a716fa4bb41eb8057011a3c4c0d68f111e2e0ce47878f1900b206041348f150fd24b0412c408d9cca0e9c1eb825f1e2e0ce47878f190302023478f83ef1e4a1dc432982a50e9906b671b8f8681f33c8407c81ad1e2639940df826304f2090c1098f10837f2df479381ad1e26159478e855d038a372c78f8e651e2a06fc9188f1a837f0f940df41c5835a3c4c793825f07723c8478d81df02f6018c0d58f150aba0d5c79083df16fa399478f81bf8686166c1e481c50e8503e60d68f130aba05ec13882731e4e3c8412f85651e3a018c0df839d07760ee47918f1b03be06ac05c8f1500f203e428c8f0e83bf0fc41f68f251e3e01c40ef41bf96fa05ec6238e6500ae06fc6e583f11e3e3c9403886e31e32194c0c786870dae388c37c8f1483bf0ee478d8e650fee1cda0dfc0630172009c1ca41ad9e42157489c8f1502f63c9c12d82651d4206b478e8e6507ae2df40c98f2507de3c7c1a38e651f0e3c4401b8265041606c47388057196632c43878f0b1e2e07dc3f384b11e1906b6132813f1e410616912820a827f06fc24d40e79ce23c84071cf1700b30a6415c82b305760abc7858c1b1e31008e0c18e4e800300ac0008f1d030a3c3401183d707ce0f840738f24804721940718f0b027e077c78c8267035a038c78580231e2607ec78b829903be3c6402c87bb02f61a1c36b81fd067216ec79341df81c63c2c0118f130f76032c15081de83f7038c78587bb0196077e74081ad83be3c940c28f0d005601c40fd8f1e81cf06b478f402384ca061478680e70056005c00e8023005232cc6588209041615c4a3041fb87de06b625981ac83bf000478e80e3078506167938185044e3c4c0718f0b04ce3c64150886503bd061643280e31e16089c78981df1e2e0a8478c80011e3a0fa40c287bb00da016498986bd049a15940bd81fa83bf00040ef8f1c849b000478e83e901c63c2c0c2806d0f76032c14c88651d01089e432822700023c7479381df87d2038c785806d030a032c3dd8e808003038c785800103be3c4c78b82a11e320a640bd826706720c820efc5770056077c7908b7d01c63c2c02c83d707e23c940c687bb07da3c7c038872f0d0600ac22983971e460edc78d8e5b1cc9000600083f11e4a038c78583d7031a3c845be80cb0f760fb478f80711d0100063b68000827f05fc787400181c63c2c02c87bb00560004132826704c63c4c78c8f15031601bc09f8865251d00060718f0b0f76032c015801d004605ec6598cb1017202ec7328f0f02fe043c74091bb00da00043448f0d00ce0394073839d0ef1089e132802906b904fe96387a718dd038e793824d0dd2037c786806d01c603843dd8cb31962099409f82e1044e46dc78e42279e26016c1f4822685c304fc37482651e26016c06f8f0d049a01b43dd8703044f219497f413f81be3c3437482671e32098c78a82e104ca3c4c0db824d016e1eec065802b253249bc113813f0b36125c0d68f1e849b037c1264973856a3c5a374c6e91e3231ac78b46e98dd221965be8f208e070fa41f288648dd33c9c06f8f0d030e25cc789805b005208c478a81b705c21ba438182331cca084c6798f108dd301b43dd80cb0dd24a6493392ff027e0fa41f284971e3a471c78f49738d5a00a410447bb8f76095401482090f763c9c13089728f773c4c12b8f1504aa00a41184247831e091c15a8f188e6f015c1ee8b7d251e07169608e5a81f30f7c78f87370b360d0c07c41bf805a077c1ab839707ae0fc478f8f271e4a06fc78981c51e2a166c1dd83b91e46399478d8511068603e415141bf87e23c941eb81be8cd3060c3f641bf87760ee47918e651e3614441a182a30e92084c3508f11079206fc2cd8f14840f06c42ae8c730532081c789825f040a399433486831e422df472d82131e363c442ac83b90f7531ce014817b022d16ee19486510b75311e1ef8f209837062c02c8b7d188e31a434192c124e2043c0048c1a98d32df46598cb11cb63c6c1a98067073a0e9c78e8577072d311e0c5805916fa0004001810f24f6306e7938a5787be098494748b79e320604787473796fa3c7c335c3d907f1080e061806683271fdc1f4825b00de080c0c985651e2622dc1e1c45f1e15064e037825b07d201745be86870e6e1cbc34183a70325080e02e8b7d0d0e1cdc3978683074e15740c9c3c30ec105ee732817b1e4219ac78e80b507620eb452b8f2282f73c843af8e651e422df41018f1302f601b400080091e1a064c0ca8f0b1e32358c657417b9e4e3c845be866b1e3a080c789805b02f602d412f928f2582396c78d87cf869e1f3a5bec0c71e1d19ae79082031e26016c0bd866b1e1606640c9819b1e323c347928f0f04ba01b40638e65074e1fb2335cf2107b6080c789817b1e1e031c22f8f25033a065c78c8f0d1c3e0974150866a94af33ac78d4991839a08c24b9c3fb1e31126e2bb820a840702cc732849b1cae083c788870f1e163c5c15982028937399402b817b0aba15dc7938f1d07d225cc78581990326066c78c8f0d1e4a3c3c130865300da030c24d49738aee25cc792819d0407080c787497388be)) (q (ReplayFast.packedGroup 6 0x11ac3f38081091216bc8de83f10ebe018c24580ab0f561e9c1cb87cf0fce02d405280b70ebe17fc3d5846b0bde106c11887f71c3a219419590ff0fda224435d81871c911fb645b804b010e112426091d302a2271a195c75f0fee11ac70e88650bde106c19588bb0d76224445b82730fd922ee0c3817d20fd22de6508e7d011d1fde7e887f71fc922467c887f71eed219682290590fef166c5ef47ed9ab61ed48c98aa526d22d623f3c75f17c11f3e620846b0bde30fc0ef844906c6344c2bd8c368f4f12248de85af07e21d7c24285e30f4e18bc3e6c7cd17c51ea65c18c408f4f018c24491bd01561eac03184890b5e46f41f8875f0916121423585ef0f761ea43d3844903be1f362728bd88f4f0d8c1ba87a68f5302d405b80ab21fe0caa3d3c30d0f521e9a3ddc489237a0fc44b883968f5703ec080802e8f53139461b8d1318811e9e61481c71a2630b205fc17d017d077e26d81de850305f414043e587ca388a2d9c0c70b651e2e26493368f0b181498c423d8b5208f2387c0290e1d0c6605983188ef7133469d466d87c239a2251c4d709450b162eb866c83f70b140fd4779817a1dea3b6c48f12411d8632889148ebf134c6a3473980d61ce23a6c5a727cd1cde26692b48e1f005ca3a47038b524fa218cc31920c51bb626692de8dd30d3c1ac84488dc72eb42728ba48d77435435d88fc81c712cc07146df809a482a05fc0bf1add1ab6025835106f51a760ca8e2087430cdc32741138bc2373a04cc09902260ea41d283a11dd5026604c869d075e0eac77a469da2b20ec477440998132456a346c69d225919b62ef85ed0bca07b2136c26d041d188e38382a68ba337a462645bb8c1622ea2baca910c4915c627c865e8a7b0bbc987450f881248420f4c60d071607a225bc60505f613ac90991f88947120c222449ba09a2a2c222443d890a24aa218c4c702664f6a1fdc0eb27e50fa617a92a087cf0bdc17381511a8508de26b823687ab17dc6f04099813245b21e4c0f31f8d0f0e2f78289028a2cc20eac1d506c64aec3db8f590f690ede2d385ab14650e5629e823086ff33cc5bc435d9ace0d6a166c2cd059e09b40c242e1a4020a9a15ec60126610aee0f082a4856318dc1428d96854b1aa432186e50e020a92157c5ab03c61e0490b82a592961532134c2fb1d5a356c72487c10a1e1c9ca1e425988ea1892126c19b0a09091e17d8664848705fc0d442278a5618242e84209828a052c0cb84b6840f0d6c8de4205899a3c0a0fdc19904da0c820fbc69f0b8a152a0efc1df091630020f6c35b072d077e4e984d709a62fb4260843d08762f8c2358489172e13f42ff84df0812224430f87b70f6a1efc913875b0e5619ec23284a302a20e7c7ee41c7970631520e2c1e102120a5a0dfc47b1a1506b631b8d0a835713f40ce88368327078413f92b082f7169c5ef413f85e205ca084cf5b0a9d03e626b852681cf139461540e3832e4f8a04fc5e10bde0b3204cc113075a3bda02cc4cd01e64784218403784760b8c1484031a3624e0a005c2f1115100262f685df0595001e7f581531e55000e16e862b0245000600180011e26097c79340018006026473280011e323c84071803680071db400580031e2600061fd800100b2028c7328209041e15dc0848f1c8007002c0008f0b00b202ec0528e6500ae084c7888f1706723c84787817f00121cbc9478683251a396c0188f1b000e000c74081fd0ec21f3c78e400980023c2c787817f00de01b41bf80088063016405d80a51cca396c0338f1b07620e9c7918ceb1e39002e0008f0b00b202ec0528e6500ae3c640c58f2100623c4c150821300163c42018c0311e3200de73286231e2200dc02c80e700023c2c790818b0176015c34b8269038e3c542ba8259258231a2018c0311e263c840718e6480630a640008f0b1e32062c02c80bb014a399402b82131e223c84005c0090e5e4a3c7408683258e000c0058e5b00ce081478d83a70aba1eac78e400980b23c840008f0b0176399403780091e2a043c0f691bb1e361a2472d4001800205ec08b803112e63c62018c0311e3a00040bd81170eda0a6404f8f1301f2159479340f980b202ec73282131e223c3c0c0805706263c6c0f681931e29027e000817b0d5a045a018c7851e423c9c7328f23076200040bd811700b202ec052809f013a32cc6588f0f0256146415e82b10f164f7c1ad8683040e00bc0188066812f0e742d7405980b23c8404b8f1304ca15dc09f40979e421d7c79380f903563c5412b8f2116fa399402b809700de4a3c9638c6f0532071402c8063000205ec0df8f1f00f202e413381ad1e3106fe07c81ab1e2a095c7908b7d1cca015c0df8097838a06ac78a81b71e2e016403180f902f6025c45b8267067202e413c80791e4e08cc78f859b0d1907160d58f1504ae399478b8f2116fa016407c805707ae0fc41f68f251e3e3c9c0df8247031a3c2a0dfc59b00de39b20d5ce651e2e084c7888f2116fa0164031805702f606ac04681ed07e20fb419c8f1b1e4a3c7c7938f0f1e320eb4038825f03021fb202ccf1d01f239947908b7d074e0f6c02c8f1f07aa33da0d6c2a10dbd064e12c92c718dd016602c817b00f22b7c7898f1d1cca084c788819304e61ea48ed41939cca3c9c79082131e2232cc658808d1e2a064c79281ad0c9e092c91793cc835b) (q (ReplayFast.packedGroup 6 0x184009801f1996228e65188999bb6084c6da4895815e0bbc09e80610026007c3278ccb0d6736743598c8a910f0e8c8434853892206923f6c3812559166613980ae850f420c478419389a63612057c8530fda02bc14382d911621664244819312aa247c451852b080a182431b924904fe1e8a0c9c8b10b3212240c98919112a101413f919912a5064e2fe819290a71fb43048287015e214c47b88b105b2017c4438955112a11d490e8e8a910f0a1c05782d9120e064e0c9888690a712042cc47ed9162214c057828705b225444ae85ff0c421edc4488898890312043f648b18b0e1662429c5830b3300142cc81e111ba15ec14380af05b2496400288b111be17f433e80af000a0a1c4298883055a22c417d90d311cd214e14380051162018402f885305ea0b4c30b942f11cd214e057828705b2496400288b111be17f433e4599815e0a1c16c9259000a16642bd88dd19ca4a444704599800a496446f92bb0f6e485c9778882850f1664002828711c6214c009801f226602bc315800500c6018402f85850b02237446f81e103fa425c8488ff49837306c80a457588ea15d246bc10502451fb62478587283116662cc80ae850f1fb4057c287015e235c63785ff0282017c09080eb111b3a2c4464c6f919e017c634c489025102be057890691af233c24781a4850f017c93a8286900317fc7f34287815e233c0d2846b050e249c264848f11ed0a1e24788f70322228a089c4851bb902be0578e7f234e124c057805f00c2044c73f8005234e02c4010888310ba122c47b82871dfa137c0c884dd11ae20041e7942c865331a485340af916202bc056858918de0ca463b858118f20c049314c79800a01846f988de98ef162496c4c738c2218b2637d1a70c1e12441438c6b89ba197a634c5652161314e60d90128903135c2404c47a5460a4c2e485cf1b41310626d844a85bf310416f4157988e055c0a98fbc988f00040a88f569883364c0ac81511e6130fe03580711e7d30de50084e913d130c60638a56985701bc03580711ee5306e60d845f08a6452a60dd14d08aa454a5d6c7ab088d2e0e31d85f1082b105c20a413f89b204fa20ac415005d2df64e289d1127a34d25bcc3db07be0f648b54b3196f2049c2ad47f585b2184c3fa4b2b8fd6198a590c4cd01e63a0a3d3c1951d39088611087a713492b7e29581e10a9d2b1e2748c48958b464430f4ac397aa13344e84a9b80de01ac7b84a91818602f47aa4a33889e114c8084563832e0fbc915802b0ac5286e9fe8a710b5231624dac2f113a106ee23791cf03760eca4cac1d125dd25ce239840909be45da170c2e1066124be0d1813311f924863dd9029109524560cb925c91fb0bdc90287ba917718bc39584dd189911962708464916f3f847f6489183c24172432c02b003604123fbc13327f24c1a187c30f05cd1fb630e82dc8f9f26940798b1e8f4301442ac87a0844308843d3c7a70f9e26d23f3d1cb024d1f3e18389868f9b2c24265899a8f770bdc17347a785f60bdc4ca4777834650f23a6ce9d23b20512366c27f03c21d322c8cb0508f62c22111c591044501661b480588d77138c4cd467b8c9a0d2c2ad45e996ae138c4d445d1a4f228aa2cec5d11aa515b64d080f3163514c60a8943c852b46e414a446585f63922186c5e30bb617a42f789908457038449941df841212f20c3c38308d6121424485af237a0fc43af81870512077c115830d0bfe119455f8ad106564fec6ad446584f611ac24284890b5e46f41f8875f030e0a241cb81df04560c342ff93d908361194618856d0812187c3db8d970a5a15ec298446588d6121424485af237a0fc43af81870512077c115830d0bfe0e0c6ad87b50eb60cac59083070f9a3922195c40909d21192186c39708d615ec2d791bd07e21d7c1c185ff0fce187c3db87b523260c341958ac1158e2474541432ba3260cac5958b2326d24c14573827314350cae8c985ff0b2e30dc2d3852d0656344a2cbc3070cc90c361868c3f15862c9c1a6c3070e790cae1b18f588457178c32f41df891216bc1cb91bd07e2061c0e5828903be0e0c235848b0af608ac13d8bfd155e18342cb422b89161d7c5628c3d1ac230d20efc48509162faa0c3c32b090a122424591bd0f761aec0c385ff08d60d341f880b704f60e0c0ef859704e608aa0efc32b090a12242458063237a02ac3d587bb030e10242ff846b069a18d41cb827b0bde106c1c187a703be11241b1857b0a62169c296892e869b0e5c2ae827b070617fc204834d18a613a4366434d881217fc31a84df08ca1d7438d92271b2e1f7c8c4834d17fe486ca098784830f0e5c2ae91bd07ae11ac1c1859d12d225946288c630812130c26f860508ca1d7438d873b244e1f7c3bb867b0cca1e146cd851b04c2061c0638e6c8b3b2fac1cb846b0f9e15ec2ce47cf8c0a30022cec4df081218d413d838308ca1d746cb852d17e5165e204863509be11943ae92271b2e46242cb859d222d1aee23583830d761f3c1c187e78bfe102426f86cc8f9f137c60084090c0a11945b1871b0fbe2a6c8fc46bb97d611ac1c186bb18a61e9e27485fb08121b3235dc3970c6a11ac13d83830bfe10245f684e908ca1d746cb852d0af62f92195c7bb091246f42d783f1090a0cac3af8bd88657122c24485af072e46f405583f10ebe018c3d587a70f9e) (ReplayFast.packedGroup 6 0x13245e840f7989a03dc8fe495589a2193a4a9cc431a9e3052187c637061d06161779396813f027c0c2495183f20fbc497494788ea2eca497c40f09a6247e0ef80dd0979246605093d291ef17dc31d840f0be123c609182b5025523ae0078d86890312045c7486390c6111246fd2e70d55233e2fd84c309c24752422c4e91fd91fde26387f6908713346bb474d85162d0a370d2ef1c0213aa36fc317261d1a66318863318b50c3e3198b36852b1014079829508550a362728574850f275c26689ec82bb05741204227919e26da0dac4711745062e27486e2820b138442140d98e9a26e2030c0d911be488c03040ad839a08ba030c8df01b21fd431c80d911be183c0308571034a134c20785f7091637440da8699079e12f2030c0ad051a01841878013050e089c0828b4b11d62d42082c0ad051a01840828287061e089c17b892f0316130c46c430f80262b8457c8a7f142a2bdc2d581dd0986190c8d086e105ea460441b8afc80c3036446f87f511be03642c08061051a02b41878227020a2462187ca7f142a1b7c57e428d815a036446f8b4f15f628fc4788845043a2eea143c971111a20da056c0d911be1fd405641a589f63bc40ca81f8815b18e406c88df061e02b430785f7091637446c7869902020dea056c7f50159062e20481a4815b247c31c84af0b0223dc0c58227050a0a1c5a58ba505ee02b2143c28d050d089e54c827f24921024380822691ef23dc53f4287850e2d42146c4090519247e03087f5123d24be3668baa8317004c4cc89c1137609fc204818a923f160454a88f70902246648c8d61177d246614289078a5607849f048f780262bdc57e88eb88120cea187c63901b212bc46f8b4f15f626fc2c08bb9061e2ebc0d188eb11e31fd454e48eb8c1209fc17b81fd05c10c3e31c80d9095e26fc46f84830fea0c3a473c4f1046d238e2fb904a91c313ec19348df972a2e3c24088c1171d075629585fd03a923766f284a6861f036402a84d715f62a745d3852108120bdc263813309ba0c3a46bc1750889015626b8054919f131c5c548b19332132c57c4895936e132c5c6488d833a4e8c190488396022d5417b8aa090f313dc317485989b61114225841106f6012c0bc485386c6310240ec3631013496c21648038d320dea113c013044e2a7a400c47526a11f966b382068f5706540b9478389b651023a6c47113851cce2ff93308dbf07749fb8e74800b00145c14415800a105234ec005175919fe00286de8b8300143d543c3800a0f0a2ccc0050d3914ee002853a8a7f0014a304505800a352a267c005198112ee00290fe88c300147334417800a3332193c00523b502e600280b8805f00140174175800a46320aac5ab03c62c820a6c3270f1103665c48b8f01b21304058c48101622bca06cc0d915e605d40a68b8f082e055424080b0882f183c2b885f30c7213c4317897108c206540a284170e9911862788535282e12ea0a6c0d902ea2bcc2308b9b09aa18e46dd8a390b0205345ce446181b22bcc0ba846109aa133c5c684c90c7236ec0098581020a28dc34f87331cea2e42267c6391b76004c5d78a3f09922eec2d486430dea076411e44618c1e017a22cc0f3032105d65c484cf02ea30442308458899f317406c408f8192023a0bac0d9099e05d46088459971e2e542408458899f13c448b44818b4e2e4a230c4cd136d055626684c91379035614287bb05ee19fc72f833101aa055409d8149099d11660098e9e872741cc2e08d0a86770784295827d262e40c2146c52b0c164f74713428797622a7c49789c0834b09fc0098bb1031749243808226829b49247ad8e7482831244293413d862e14f2082c5ab0b4e290a06ccb8b15e62e245c78b930b4e1314058c0130d3e477492440af800a36bc66640ad8346078404240639742501c5de406189a6120c02a405f89e2197a02ac4f10a41004e31b8af2800b02bc00982db015e004c02f885311ee0364002862d2442124c77e888324ea0642010c3a321dd007e2de85c71ae500762028d5c8027233c240801d0042134c4a384c1002602bc16a84d500aa21e448f801f1039015647592dd10050086057848100aa004c06c80b1015a13fc2cc4013803a12040098906803f1014079930a802711640d284890bfe187c3db875300be004c09084d501d60a1c446401d80be018463480610902008400f84890b06161c230853f015e036416a84890bee04f4031801d003e0a342f88439077d018605783930676120447b814100c20e4c05780d900aa041416a8947073a05340c5891f10f2118e079930c831704f40c588592516078492b89188317132c96e414d815e0cb440e88090bfe189420288010f6e1ed43a9875b1a9e119c01a8782820b02bc26e859880c30534057839305aa047c2318105018e02bc09e806300c2017c63e8339191e31b46418c71192a062c12e82a1019a0f6c3f28e8088c702bc09e8c7b18f90e4e0a0801380be00740098ec686233aac76e85151db105360a08392820b050424080b1015a118c282801d00260414030805f02423b1432880af065a017c7448e9902fe033419c8ee504ba0a84657814d0621118e24080af00be118c09080d900aa166619c862e88c70504231439380be007400988d68283241c2408895028222c408f8599015e0bbc1c98178916302bc177813d0c9e)))) (q (q (ReplayFast.packedGroup 6 0x271c2978972821b18040df80110af6161c02286210f6e485c76580eb09a6064c59683630d9204b430086210f6e4b3c3dd87b523fe09f408686331a1616a44b392171d9601042b087bd0de21bac360899b15e62c3458481a302be14bc2b4890f046a45fa022c1bf002216c40228a3509b6187430086210f6e485c76580eb165a1b247079292808b2a5430e807d101206fc2bd86010c421ed48ff87bd0de218cc6858ba70b52212a008c32b008a004406ac471179d011619581bf050e0aa42068509008a18043198baf1a15011630086210f6e485c765896700821ed48ff827d0ac21f043938795259e18cc2d3852d1b16011438181d7083a342c21680ed098e056c20580d51f6a19bc17e86e70e860a3c76f83c719f90a1e154832b05fe18cc30082871a1610369a284e325790bfe30086210f6e0114748843c85530aa430081bf0c421f04393890d16150aa60a780458c023e8468080450c421edc3ca8d8b0a5a1ed48ff92170c6609f476581d7085a10742b0840b081a1ec2086c2ff021a0aa22d8c2f70cf90cae30e82dd0c0218843db921706564d6c1b5432b8b6206fc195867d05ee2c2a195c6010c421edc90b86330b4e0cac68045b1802211d45f245358a6a17c2212c6f10ad50dae242812a837f06fc1b585b1084a2d5c23885871039109613e86010c421edc90b857b0f5e100c21247afa6b624e22d8c5b1037e180431087b7242e1ebc4d688d316d11ebe2d3863317720af22d8c36b037e180431087b709ae12142d880eb1082112c1b18e4519261eba2d8c60121f5146e31985b086d70dac0df851a903b180430f87b50eb61ef437887b7242e15ec40e88d3169232ec5b5481d934e26ac14f89ae8a37146c30091870c3e1ef4378857b168e32ec5af451b8c02461c40e43b38f7e1cac3de86eb0a36115c1d9481d8c3e1edc9a387af8c663b34355436b8b0e0daa21ec633252d0dae0df93470c6618045ae85a7266106fe0df836b087a1e0c6f584d90c3a15ec5ce82f110ea180430f87b50eb61ef43788b47053e20ca21ec6011bd6136430e8783173a21d41788ae514520764562436b86d606fc6f58601083621d430f87b70f022d7449b8b4686d706fc6f5836b0f0621d21b5c60106d637ac21e861f0f6e1e0490b8ca8887b2d5c26c82f102f2021c21e8485129e31021b5c60101d643ea0dfc7af037e18041b58a430c3e1ed43ad87bd0de22d5c5a3829f0af62d7a3d7c587037d10968cc8b5e837f2d6c1b5860116ba18cc2d381bf16ad0dae3008425230e0dac73d4425884a03fc31986010c3a207468587af26c520766598c7a8f5f136c59686c9025a180430f87b7259e18745718cb305d6289a364c40f28e607e2212cb5d09b620721b5d39906c61e044968a9516b90d166728ab68023180431087b7242e3b2c4b380410f6a47fc13e85610f2a18cc2d3852d1b1639140eb8425107e365c076834500221b2423b836a884b010431087b70f2a18cc2968d8b1c8a075c6cb80d3068a1ebc2124cc183c24be233ec6010cf932ee29781fd196b0e2c2b5484b8a5e07f4425856b0716285207ec10301fa1412659c2f11963136c657c587173932b62658e9e995332a49c18a2e995307849414c7b8b52289a20ec5a7231e1ed4319860104fa1074685429f880a180414f4985880a17fc31287b7155218cc2968d9704fe2a0214fc52f23320e2c2b5829f130930fe202919897072e0c4c545b18b523232195c2bd09820caa2b4c52f0b6215a2404c639095d151e63d89c686574a2c1b185471011088e12d8222837b18141954019837a006229ac5e30a6925f60ca925c828313640a0470f80561c3a40cc06d187d08ae160822a886318dc21843c38c6634c20d9c3d903650a2e14583c2837f13240df409592fa206200cc0190129329e31b8ff68e0709f4381481d8c4a1edc90b87810c6614b440e892c993f3a7c00f8c0692a34dac5f2492f925e0f3c05a8dd912a11e9e9ec93231d3d14d62f787a70a69326e2f883530872381264ac8f51d3d10762968e45083a19e20dac4770369324e4d684c716e1323e4e784c717bd322e20484e90861207e094881f12652d9e5b389ca990f11c4202842c956b11d42388ab490bf24f442f8c83898e2f2a63dc4c3139131e670c89cc98ef273c2668bd290bf18fc5be481f8256036c0944817902e217c40f902298e34cf45e74baf975e2f3a637d29f2621039e27480e698db50045f24c69959611ec55c4c0d8bea475a5fbcb6505ee2c4a5dfcaa709922a8a5dec98b09962a9a5ddc9d3099a2f5a5dccb57099a26a25d7c4cd13952eb61db931b16fd25f64be936c93af2a8c266898a850f275c1438c0c9757068c1994ba797ee2aac419ca5116be20cc5864ba38bbe017a5ceced300f92e6e4978d8e972728dc2d48b928f4f13c43d3862e9707131c5524b67898e2f6a5a7c1d925150e4e5a7839296a31bdc8ff91d0969f171c2144b4b89a2077a419c21d10652d0e2d489ce944318dc3198a2096430bc492b49eb93d6197a57ec61705aa0b2a57dc2b902450c7618e90d2954313648eb495d92ba2f9a54cca991a152a760518ce2866b0cd43274a99a652346a54ac373273125de5368976862b0b5418a81150591290e23a847116cd28fe9dc847b27851f2e5f386410f9627324dfc4e51899266629c85c090f3185c18f887892bb) (q (ReplayFast.packedGroup 6 0x1d4282482ba60222348f64001907620ac0004a778c6e18cc5a041f183e21982521d25d032a065c3174a2b8a262c1a49ecd0b084724f421146a786a61a9a514c11117e927be5e884c517b9276e2fe860118d101160228e9e93b316ac52649b9a6be2e6a4a0d2bf17f920b6416888792820eb44434211816e08424d5ca771921269e4d3830706022b8a4d3ca8105f62a32486ceab121a41d24c2cc23183e16b461347dba8862d121b0c5e10bbe0d8232bc63b23f5188e30386570c461f6a3d4c63127a1039e07387a892ab2f3c2d58a48927302d46484937926e24e460c494f9a1620be84e882e92730da45f9493786d22f52487c63b12a924361d1907691eb131c42fc4cb17b1039e07384df18751ea60738c4e838f071c26f87a890970da45e648418ab2162a419c2650e890b7e16f8e788f7720cc3dd83a3075a4522419d1471dc20e9c8a2481f83b639e41d1883b0002207c0a98fa6903f3ee41d18fba8a7f0eb429f47ef8a72156a16fc2df0426205a3ddcee3073e3b9214ec0610539172e2e587ba8f631ec475f468d9d2a1a343f747cb972a2e5c3e58e48903b30042748be08fdf32ac74b47cb972e13a45c547bba25e4a1476d47b1a1b60e9c86f43cd9dde0f3477c47af9d7643141d390bc8f2b0ddc04c47038ab20262375d0a7074e42aa373c4df24211b8e1d783a92245095e12b825f04ba442a364d019184611bc5e246a980421aa2360c81f0679081e2b982068d531aa4762418b83161b8c26f8bb68d533b041cf8ec2804300841d683a721d9008601090f2835f030c0d7468d875a0e8c80d45698d1a15a43f78ed88cfb44fc89a859b220d172e2e58ed9074a3b5a2e5c3a9245916c64cb93008ad348e41cf8ed48ac302dc95b45438a862e7c2368bb28a8711bc2398c0e8a7f0e8c82b453b8d521b941b4854b0b9641ca298c63b09aa495a081c3750206064a022c641008a151c65684c717b1144e26f8b0888f7159c5ee443d968e159c5af4423990627121b5c61700bd0576320833303b205721a2c40f0d920d4425e42eb898e27220fbce130a7614fa02aca2b0a624c1a008c011155a108c1b5805503ee0bac008861d068a37ac62e807c86d707dc175801106d6108e02a80111316210c551436b8c660dac9e28732881b10343da436b8c3a0bc41b3405585d607dc00880550c3a2ac416e8a810a260daa02ac48500aa2a9454084090af609fc8cc8aaa83ef07dc0088aa8868b504455141f783ee0bac00883e70f6e1e044968363087a0d142118984887b13042428dd1089603fc5c1442d8f6e0f9a20ed2ef150510362978f6885d7004420e842d09822efc5de840d152a03fc59686c9025a46142ff861f0f6e4b3c5de8bbf151a2a042e882eb15622024502442d885a10f40088ab4887b004420e842d154618943da85ff080a15ec555852f1ed22a02216c011085a11d4553442d80221074216862513161f045468aa70e4e2eaa216c6330c3a2a548c28e9f0b5232cc502441d802207dc5df8bbd01fe17fc2068d8f032611ac1b18d01155110369d28aa683ef00440fb86330e650f9e2ff862083ef169c554410d881a0ac2008c0110c02043431087b7242e4e0c52941ad97a613245f4413f8c421edc98a878103ed0436008813f021a180431087b7242e10f2086c1ad0c0218843db9217021906b621680110c0218843db92171d961f04393813f07ce06b44698c0f23fa0bdc2b641ad835a004409f86010c421edc1f386410c7a150c4b381d10ea627bc4ed847b08390f9e2a18601085a18843db921700223b2c075896703a204fc2b086010c421edc90b8ecb259e273c02283e7161d06b609f80110c0218843db9217087a00444b381d10c0218843db92171d9603ac2a18561027e273c5f48045099606b4587456189120dcc2ad85eb088d150e00886010c421edc90b8cc117e110f64e788d317a510be2e5842e827f004421e842d0c0218843db921726b604fc967812d0f762c3a21ec011087a150c5f484c90ac2180431087b70ea611ec4b381d1083b101420e91cc8a8710f430086210f6e1d4c0088be917e211c426491cd0ad218f42a18c868ad32fa426493810ac318dc587443d80222f4c008842d0c0218843da919310122fa49b48bfe885b00445b0441d885a0d8c206c5290ab50f1e13e929486cf17d466f82ff9bd601f217ec64110bd0a7e3268366851f3fa447a428788ee2bd20dfc61d08ee0362086cecb01d61874086415f88ea2f32022c47708ea2e32008c6010c421edc90b8ecb01d6004423582868023057c02280110af6161c0df84e30c0218843da875b0f7a1bc44db829f139906fe30086210f7a1bc45e88b8905fe14bc65a415f851e01140088deb037e180431087b7242e3b2c13e84d90c6618745ce857b05e2057c68582fd083e466441942fd8c0218843db921727060bf2195c9d9071626e217fc1fd17a10bf62d88a1885531354657428f8022011430086210f6e485c30e8ecb0b0e125407582878c3a0b74095415f8c0218843da875b0f7a1bc42d493c3146e0a7c5d340458c0218843db92170c3a3b2c0758045021b0b741b54045808a180400886330b0e15ec08688950f96180431087bd0de232ea086c6330c0206fc008857b0b0e0114310827d0f6a04340af828717ce2f642978409262d0a1e300830882bf18cc4db89c9139a) (ReplayFast.packedGroup 6 0x22dc2c382868727161c43a434b8b0e06d213ac47102bb4d54004815d04ea2f2c1c98b050266271213ac61d05fa187c3db8753239a1aec1b1855b0a52187c3da92dd16d23da20aec15d26aa002413a855b0cf614a4096834b072717a458285d117ad0d2e30f87b50d760d162028f6884eb4d5430f87c10e4e002413a834517722eec2758b04868b0d8c9aa861f0f821c9c3db8753001217a460f84eb17ad09d69aa8275177231dc63c8bbb099a16b439f899a84eb0d8c30f87b70ea647320aed3550c3e1ed43a080d90bea243c1fb815d0b0e156c29485ed0bbe0b1413a8bcb24a62c7c18ac4091ed109d630e80090ab614a42fa890f05fa17a430f87c10e4e1edc3a987b5239a09d46d487cf08423da213ac55b0bbe17b42c385f5121e03643cc84eb05ea13cc929809915ed05760ae874104ea338c51841bf963e302c92689de82bb161c0ae861d092a30440df92d51d3e18cc6db81d914a506fe96a8a3f062905760ae80d906d618741a28ba70d9218cc2ff81be868b187417e8315193e3a7c31a863313ce301a0aec58702b90af69c281bf0bf617f45dd89fb057a30820dfc423266105760ae81bf0ab6187460882c5092a026447741bfa6aa002430e81bf270a0bf41a28ba726610d169c2861d05fa303c7568315a7864b745a141bf8bea0d120aec15d06c6002430e8c110c4a1edc3e092170ea61c9c18a93c308520f242e7939112f105761b180090bea4d540ae81bf068b0bcc48741bf8c3e1edc3a9861d270a0bf41c38d0a82bb187443a8ba70d9250540da8633264a4cc43db87c10dde1c9c0ae81be862b4b54756839315c90b0605b870a81fb17ac07e88688013161c06c8e770c3a01f41398008831748c49bf83f2821b2e6c6c78dd106a224ba004c0d9001211ac18a83450af60b540c2818b066e04341b89231025204ac08a892f09fa0b049a183f3064d062e16788a9067a313c17a818a868b1dcc18ac0090c3a30440048ba7001211ac0da852709823d0a167c47508ee2eda160c47711a1062e3b78477031506162c693b880130364004813d0012014e30e807c808b136c0c240098af609cc06c8e7701b2014c3b982d50bea2ccc022855b0bca197418a8009058a4d5419b83a1115213049a184fd07e6253c193404585aa023c022843b03bf11040954045966648c49aa861f0f6e077c21f812119720d1402292171882208c4bc41dfa25e3b6c94288ee80a709cc06c8e771666014c96a82c10bea18742ad85e50bda177c0f69355092a02645c98d0a821b156c2dc800880a70434160808f01b21d04138855b1cee082c2f585ed0bbe14dc18a80090e9a0b3c1cb814505ea077c1a5811b00a50d2e30e80990f950b0608682c10fce1874a2642c1821a472c9e087e706c6023c06c827104160b04326833710aa434c2918b330afe2d2c40093551882187c4fd8b69134a10344ff42c181b217d4487937f01360cf42fa890f02420b0416385550695191e7f488a119290b3632385f50ab60a7c2f585ed02360b32477cb931831208ea2b8a6c80a7014c01788ef11a220bc756881f1045077e26881de900317ec6ad87b70ea624f20f4c3170679043616a80d98c3a0364086801105de32c2086c01104e604342fa80d900220bbc32b93a70af607a45df93c713b50436008827302190aa617882a8821b0364008810d05de2002493c3190459200630e8cb0884f29342618a4a821b15ec21381e926464f64300862113b643ec3db93c314da28fc3a9838706c61084086442781b21354008863b18190d9e30e8b6e83d3036430e836705de004206cc1e901b22a8c0f480d9084e161c23b8b88884f004413981e901b22d3c52440d988e207a406c89d7124e03cc4c540d983d2004406c86010c3e1edc90b88d3169e09cc4bc40d98c3a11f4213858701b1109e30092a6857b03cc7e141e98b0e07a4139801083d31dcc2bd81e9084e0af440085bd0bfa18045de8a9e900318843db921727064e445de85c92661109e00881e9084e18943db880112f2132c7db8cad239218d44548a4a90031dcc526442783d21dcc312921918f507a62bd877303d22004213858d88fe2e4a213caa717ce109c9c141e9972618943db921719061ef4378857b14a228142fe81fd03d20e2c2b5858d14a5320e9c1945715010af6526847f0026225415e8a0298f707649c18bbd27791e8e29787a298d311dc5794a9f857a2b2c23f8a9e989f11dc11348f5a7b223d43554c2f985e004a620c0e919720482617cca51c860e9c72a44bf816a051425f4c1fa39a2c1260cc013112a3a7a609cc9d15aa028c1184a9d953a08c25b7c58700f92b965b789df1756304a49ec93d070f2b949e18387149510a632084292785303e5dd939d1a152e9e5c9847d27852e7623e8386956b16ac5024a6d94da285a280c50121450f3e5ce8ad882eb17c40e7817486972ad42ad85872395077e1a581df028a02d41e74b9fa38a09e25a1cb4312f12e769488af4971b13245244b83a06e3e924edce9f13b64cc25b5c9d1098e2f825b4c405081227525a4ca6308da29aa56cd29d18311836306860915b10c6e19e831b0ae20c9a596c471181d2bd6628846d18452b969e185a9070e2f7a55bc983099629aa55ac6a70ab524de6a78c2e8973247c1e793cd016a376425c488d983e0e2c5d04063926e018a41dc67b0ab6))) (q (ReplayFast.packedGroup 6 0x210c5e9442999ca4c943db8753242e3d0c2d38bd3139e109e07982970a923ac2211c91d133510862fb840f174614d220fc103002104fe09f85bf0b7a46b214ac27f0529007e31f801e87ef18e447142eb89860baa1e4c2f110b10e1e26388dc862b18d44b942cd818e19a20d9c34303650af618b8afc852b133414a4287a5ce23020fdc47d25b9040e13981fb1cee0a1c08188c0851f13d427b83268207040c98e8ab4850f17fc0048b0b0c4209fc3db92172722293a0ffc46b10a507ee139800903f607fc51488c083ff07ec456891d142d07ee0048bf50012293c00493250f6e485ca2b8b0a837f3ad41d190a682db1b4c3b8412599ca31b2081ccc1156903f64258be481ef359c86840d997b616ac525408785de195a02fc471050d014e1788530801315ec2c380d900a618e402f80f70c3a00242578b210e8203f42ad85eb0bda14dc56682f11462021c0b4816d08ba00ba07ec639095e1d0459082f10c2e17d4518808702da3214a2682ad21a5002606c80530c2e017c07b861d037e32c408193d90012156c14f80fd01d60a3c4178fc2801306fc1ba805f01ee036402986170c3a32c408193d9063a08b400485f503f611ac0c2892b0bd617bc092828f0e6507ee0df80f701fe0dc41ba805f01b2014c30b861d1962040c9ec831d045a00242fa86250f6e485c96781ff097604942f585390a0a24ac105845d09e604b417a81fb1d3e28d4a2b842683f72564536412581fe0c7430b863902ea17c42198b9f254207ec159812483ff20bc32341038e1e3fa40818505107623dc1b884ba837f017c30e81bf03fe156c2948c110c4a0c5430e8c1127b21e9c9dc8b9314da16a413f8a5112e6292a0ffc1bf00be18741b18c1103fd09d62fe8ac483ff18940ff87a6837f017c30e805301b2185c2b88b6d182218943da8495063a08b40df81ad12ba430c2fe852f03b2285c5c68f511ed2107c52d41bf8012014c06c805f0c2e15c40df82f50c3a304431287c10e4e0e6424a832f185e0af474f41bf80a6434c06c405380a603da02fc05f0f0603da02fc0f7037e036430b805f0e820c7426c863916420024166855b041617b452393d90c4a1edc1c386170a4e09d42794387857a1a9435543158f6e485c9ec8a5310461edc50f86aa859b03dc0df84d901b2185c02f93d90c722c8400483630a4e11ac31287b70ea60e1c35582cd0bfa27ba166c6250f6e1d4c1c393d926621a94869827585ea1e620dfc36701ed057623a93be81ef06fc23580f702ba161c08693d9189e1cca0dfc3c901b205740df80f70c2e191c13a810d11520e8490782cc81ef03640df861702ba03dc2358587063a0f241c98185062a09fc21085fd23321d9420180eb088e111432683f6884311d45f3431588ea2c2207bc3c9037e036418e815d0c4a1f0439387bf0e561edc9138617001203dc18a83a10fde156c10585ed0a6e13cc16782f5065e2d6c4d48b5921262b8a1d0c37506e210cc2104315801206fc06c86170c4a1efc39587c10e4e0f2407b815d062a0e8207bc8fb100e03dc45a44218c2e18e42fa84bb0aaa17c218ac0090c4a1f0439383c9062a23ec4038bab11690c5606c815d037e161c1e4810d0c2e0c7400486250f7e1cac3e08727061216a418a83f70c9a0dc41ba87b50eb618e425d840d080610844e389c9139a1b9c4db442181b2002430b86250f7e1cac3e08727061216a418a810d0c720c741fb864d06e20dd425d840d087217ac5218af1084244dc7be859504924422210c0d90c2e290c2fa86170c721a4c1248afb02e910362fa85f1133211121fbc3750c7217d47698c9d086e264218ac2bd062a25e21e4c77302b90ed60238c1284eb4f643128e9f04ea1eda18ac0f727710c263e087270f7e1cac5f48b6101ee273a0dfc0090c3a161c184831526aa06fa1d0c55b0fde17ac29b869c872711dc4a343158612161c18a8477172d0c560ae858726aa135c184846b00124c943de87b50de2464c18a843d116e31a218acb61116e2c3a184c009062a0e4c9aa8bed16ca0c244e94393862a05742c3839326aa187c3de86f10f6e485c1b18bff16262fec5cb92ef0a5e0e2c2b5821307690e4e2ad85eb02250c569aa861f0f821c9c3da91930f7a1bc43db92cf242e161c0048315072610f41d0824700aa27221d0cb09198a1e121c9cb61139e2fa43bb8b0e862b4d540ae84d70b0e00241a584850c3e1ed43ad91930f7a1bc41c9843d116e0c521c9c393116e2cec57f9437164d0e4e5c08b53286e2dd21a5c48502190c56586856715e50b3e2e08192857b29d4513427591ea151a0dfc2cf0ed218843db87c1242e4b3c393847508ee2be402a89bc82bb06fc06c815d04ea0af217ec6370c662c6a13acb0504ea11d42048bcb06d62f3215ec15d037e036430b80090bd218943df87c10e561c9c15e836b138a03dc5e642bd837e2c145e5840904eb2f4c5328bd0837f057406c861d037e4b441b582fc837f11c435d86250f6e1ed43a985ff080a47341b1855b0a523da20aec15d037e057e238815e837f4d54004815d0c421efc39581bf0bd22f5c5e689bf138906fe9aa815d0c421ed43db875325aa10148e683630ab614a47b486ba82bb4d54004815d0c421edc3da92cf232609d41a582bd17962c140df8845072506fe5828bcb037e30942c98314869711ac268834b0726) (q (ReplayFast.packedGroup 6 0xefc75f89290d161b4408d85d1238e4372093c39d0072438486f809d08720ee475f90db024e3d8c68f8ad4824f1de434586d10b66419208dc51920c903962d790dc8073122421f90d921be106c07290db0b5e3afc86e83ad007224a41a189b081cb10fc86c90df08360e7c1a08ebf007226c449440a18182283c03f409d8f9202743f290e2813b1e5486f809d21b23afc2df8685254a028464c87c881431f2404e90d90f2a3afc2df86830e52049c832820321be02840a9811b207243740728147092e2042093c14f013a436486f8ebf18be1f2204ec09d1d7d03860c0817f21ae08ac7ff409d813a0384094411b82b21a42070c0e120c90276832809d0256038674290db019219b204ec2030142038408b82890456435c8328795013a013c08d90cd09764384103814f024e0dbc1b88b9b0539081e0c090df0c361b3c3e587c884071f248328ebf0066081c87087fb0f2a437c28c82030d0a1a2c95286d10f2a437c05d80a1120201fc1fc8fc907b21e9a348c0dd1f91081e0648f63040e436c75f90df07b61e5405d8e2b0ef119b67b18ebf0066437c1ed879501761f2c34887430e960fe428491c5092e02ec050890100fe19b43d5419f833e1a2a103c7fb014a37146e4820690030e3c86e42078776081c4cb47fba1c603243f28f628f971e543e547e59d7e41943ca90df0ee21d2c3e5d2c10ef11f260648f628f5f015c75f4795a1be02941ce879521c20eac1d290d90f92436a3d5cfc90f4f037486e47958f6202943ca8ceb21b11e5686f850d875a3afa06ec14f02a640e406e850c8ed3183c9808b250cc11c8e9178cf3083106b63918e74829b078c0a68dee824b04940d6823d0ed1085610a8e74887b087443841258ed210f43ca81250f6d1e566d5815f0c49049690b8dab25de074400481248edf184ca15476996121324582443d887a4b542608dbb0c764c8a3b2c46f24d5026e006809b118a19d23a6c4d710fd1cfe05a84f5165510be38c842e8e7b030c3d9470f8f2a0182224c5870af611245c9932a8e1716145c746ed932603cc55e45958b2a314a373cd210cd11b862a78bd48da701bc61c46c9892e13f2352c1e103b229c234ecd290ef519ee3219329266119be30382a728621cf209cc139048d109e3a99217107e133421343258b520c92171c3070b7508f60ec823d05c6515a334c7af118e0ec41d28eb68b8f16142c385c700122e5202ac7270e021c5c02a45c78b0e2bcc0e880070b0a161c2bd92ef0e021f042248b9489574bbc58144498c424c942fe8bc286bf2f245aa86e11601093e0f381e5005d0336066824e84a3268c50084b71365001e31c85f525361124015835106be161c2ad86630b0a0fbc9c68b6d096612ac27d8ed304a2470486988371cc6045c00882dd155e26d47bd888310362434150800688934f3433143c997822f242d68bc4850f125490784fc833f1b442e3413f83c20764517411583b22972005c1ff001603fc0ff8541050e122417884db022a04fc39a922902e504fe26d8449010605ca08ac78301fe19a40ff880909fa0bc46728b3309b61eac08a819f025a04fc2d3817b1a062fa2143c583079107fe2a08286827f04fc0ff8e9e8cd30c24008465d86460032323c7e5237915460f1827f0aa118fe05180a1064117a60da8b3c8bcb185c28345d187b20a8a2e3c39f011516fe01c80671252030c83441c3a7aa070a1adc35b13d516565198c1a84db09b48f645939cf2055c1d381da8b1b184c316457f932e197a0dfc1bf214915d6957829687871ea41e1454f88de2e522a5d2ed0731055e0ab854b205d14fe29f8ea48a97055c7a08faa879b458c1e683a7075a457229cc53903ca156a214c1c30851151e27283488a8b361c9768506803316e400c820a8787318c5768c610a5e0f0a1a4c60526660d242b3440d881e374443183710976103229ac9fd01e6308a298ca6301e6260a1f4c5ab07d114a60f0929083d30bb40f4450589ca18146fc8680859326f457c82951731027e30985f3013e0b22261d0d107a512161b4848485a318c416844858716182463587fa883f107c2a5445d88f2180c1c584e50ff5107e2e3841f0f0d10f65c68a4c8853073464e442387162fe21f4c63103c60fa2210c2890c2e489415e42eb8a8e0bac42f441f8e321e2a205c36916ad0fee9ff8b2c87d31a7c49f91b2876b17747ec41ef805a07ba1d9d30707f62562185c27305190c261398541051b07ac081425986c6153a0ebc5a7191903b61b48b9c81ab040c00480ed16ba272c06a8be503464d2420f81d717ea11d42ba8fb509ba0fa206ac0ed001203545d78b670c76107c12c81d781da002408181d716b9035600480ed13961dcc5e780d525b9075e4e5932503ae2c2a12ccbf50c2e10820ebc7b70f82485c967872700a903c61da8a3081db230421e841f0206169c0768bff0c2e2fa412c8475061103b621e84290206108c99287c10e4e1edc91392cf242e03b4146805516b6424c5ac40eda64a1edc90b80ed0f821c9c3da9193259e17ec320828d00aa4b6c9778e8f115e2d6c07580f10a8a15240eb8d8f1ed211ac2448b4724c21e14272840b07660c2c2ba866f18610a363208ae31612068c146443d8ee610a6214843d0b4e230221ec9cf17a61bb45f444298852107c30e843d13a6273c1b586330b4e2df221ec8c10b4e) (ReplayFast.packedGroup 6 0x6a2103d39b18024f642d68c3d191627f2100c875036a0bec02f41f7a56209fc02f928883632ae49c18a5e835315a45c982271e862e5a0cfcb01178a29142978324831750e46d492ef0f9d061e02d822482fb2ff460083c516c505b657883f303160b142ad41639a420ca203cc4dd00f2025c1a48c0080f301e45e441598a6e156a0a4ca2d215d04ee2118b948253047c2b441278b2620643d9411b9df20f8c77940f9986e0942074ca530b5a2942072c2130651019e7558ea31cde3b5c0a9806681c307840ec8a7281bb1a946ce40db8f8a25840d1813e81a731fc33b8ca281a31814272840508da18c443b801d05a21abc3d486810302031c38d83df04c20cfc23340cf849e002205ec1a31f6a189417a88bb0f7d02860fe802e813b01441bd84870801025e6318b85096e2d0203ccb55096e2c02033c38b138501761fd8af4808f0ee4918404389b2035201dc20f0c2a1d1201ac1fd155d00be83287af005e437c28a80c700f243741f1818300e2089401d8f63006a436401790df0a2a031c03c90dd07c6060c872825b21960fd40a78218806b01e486e802f21be145405e402f812e438c04e87b1008e3f248718ebf006a030c03392c10086027486d803b1ec6012c0178fff02fe0282017d0e3008600ec7b1804b00e6027486d807921ba0f841a380471f923afc01a80c300ce1a0c93483910c124b0402e846b00e237146e38dc9014205f407081812072435c06f8e0f058e43941a9855f005e06c433380d101a61e4c10f40a180f243741f0805d21ca1b4c72690ca8077011c7e481590075010e03c90dd013a436c1a380a121b2033c021874921be031c1c740cfa1b201e486e850921be02f605f8ebe8087011c7e4804300f2437486f86b10d4220441b684970a82018427e40a1877a436404e90db21be031c75f819f1251027603c90dd1d0a436486f80c7013a0e7475f89290d161b441c7409d808e3a141f891bd06b2027439880bc813b265c2c083f1237a0d6400d809d008e3a1424a819310d213fc36a81971ec603a401d4079a0ca028486c90df018e01e41f683ef21b6438c072839f030614540d4814f054501e607c90df20ca011c7e480dd00f2436c8e3909f092e40e41408ebe80f33afc86f83db014243641a0805d01f2137483280c7008e3f2402183c11b8e24a418986830292182403c85090a2e038c81c806d019e05f40a8813b0736199c250840904fe14cc3d64079a1be028486c89290d121adc1ed805d01f241940638079008e3f2404e80db0172095408d903909664aca08dc06d02fa054439e40f9a0ca437c06380a121b2438c0c1851501ca06a40a78ebf075a0a72072c0a121b21b3c96089291d7d037605090d9073a0e7c2d790da8143011c7e480a11ec600ec0ac90648143025c1de804b013a1b5465083511b9212bc1bc4097808e04aa045c4d706ed00ee04590e121be011c7e4803b012e43741ec81270141025e06e809721be41941008ebe81bb022c87090df008e3f2401d90db074a0f6c050408b808e3f2401d8ebf0116437c75f8c5f21b203046e28dc9073a1ec404b8c811c7a1a5436883fd0a1248c42b9856f0b020d3c24a8433030e17c205ed0df017a0d3c1dc85af21ba48c475f80c50a1246a43a492a501ba3d8c0258fc481bb011c7e4890120c9036e0238fc90336065c7ff90652072054412140bf92524b2c2e840bda1b2437c2848ebf125207dc34586d10ba243742c18356808f00e402380dd01ca3ffc06d90df01f23afc05e80be81cb041c06e8128817f17647b140bd81ba43841d887790d161b4434486b7017a011c01c850907f20f741ec90e321ba357c05f903881bb058c08d80dd0fae436206ed0df0236058c75f80dd07b203920b1cebf21b6437c3d883db01ba436406280470072142404e8ce31ec631d43bc411b891e00e206ec0390a120a2a023cdc91b8a00e406e8f63013a011c3f640dd8072053c06e90d91d7e419486f820109b2149c48b8e850f6103760a78ebf18be437a05fc0bf20c9022e3bc80bd113500e686f808b21c2046c86f9065018e05b4871808b00720e7475f8163040e3d8c3bc820102521a2c0cd86d101ba19ac86e41639d7e437c83280c70116438401c839d029e08047b18163207205f430d86b70d121fa454990948403031c3bc8685254a38f20b6c08b21c2437c01c82f9029e3afc832839d02da080217cd06521be00e41ce82a39d7e0a763b880c70e964b043bc87e91ec6196484a428b92521a2c36882a2840f027456a408b8072022c1dd90da811700e41de906521be3afc0638039073a4364494868b0da2022a01cd0651d7e00e486c90df0a1a436486f89290d161b44061808b21b616bc400410184fa2d4476540398202436c10390e10072113c8714039840e00e48708c110b1a26aa103c039092a080e2c28376820300e402787c2807300e4080812883ef24a434586d10ba20392080c03921c2437c080812787623afa080c03921c2437c093810121b6080c871851101fe16bc0fb420392c637448e141f7a1ba438c3af8ba521660be2080c03921c2437c1d2812701d637146e4844f08aa11348718fff020203ec07f819b1516419428c88db137a080c6e884d3081e0a2c0fb8bb1040e2edc87285ad1765081e26980610c2e1032101cba50fee2be2093c03921c2437c09390d91ba2))))) (q (q (q (ReplayFast.packedGroup 6 0x24ea148b0503f62bfa010c9ff2852268200cc0230032024c008401980460024000801903a2244c556860125f200847fe4065a5ba308413a8b1e80030084011800903a200042e190608003008c30f87b7242e00240e8809700021cdc9778b04800315ec03c89cd00ee15ec011806500f2025c000832b0126026c1c58000813726ec4e083c71311024e00c8c8880f3006448b40658b0a2dbc000857b00ee26dc1c589cc807f03cc6234023800215ec2c280770275008600c846b0a4900062bd8077004200642928397012e245c1cc816d005a006c67380b710ca16140e88283016a00ac918846b0a46130439f8147000218943db87bd0f6a485c3a986f10eb64d540c581bd00f100061af80f902ae00041d68e788043006401083d72566026a010c0970af60064284852303ee008401180ab00ca024c053916922de4dfc01f915c815743cc87880c5007e4dfc8764065815601942ac937f042642e2032c50900ca421c14590808157097c543916b170e2bc2032c0c300ae1424032803f22ce2bc41e992b3170e2a4c01580b51f122a6c43d87b302a6415a032c50922ae2bc41e992b3170e2a4c01580b51f062a6c43d87b302a64152011c021012e15ec0fb80190a123abc77c8efb1de63bd476180a715e2031c02d825f170e2a4c54d82248043025c2bd81f70032142403880211d5e3be477d8ef51d86029c063805b04be0892010c585004201dc5ca80970af607dc00c8023079a43dc2ac8213217d008e04b857b03ee01dc2c28021172a02ac0328019122e2fe428480a7004502ae44390670ab20faa032d0f922e2084c1d690c10ab2457a011c585172a01944e8857b03ee008c12f826104b61aa487390cf0ab215548e583f512fa2cc416f402380ae01c4a048023262604bc36587470d7a1ae40d780ab065a127c27483e517aa20741fe81bb0cbe198c29f910d0c2e382a055cc3d0b5a13b2053c1830312063c0c6902d20f23fbc06f8dd4807f24a41d68c748043008401f80090ab215ec2848b871f0e029c54390f121e602fc87640a78012156401f8021170e2a4c54880ab0a1200640578183013630ac2bd8f8700ae029c39786a921da1a0c2df40afa2ba45a405f916e8157221c842908120e242340d99086814f0064010809b007e00245498a91170e30ac02b85590a121cbc3a380a7110e0ffc84340a7807e00245498a9100ae00845c38c2b0032026c39786cb0a1206bc196803f00ae1424010800915262e1c615801901362a4439786cb035e149423585230982245c2ac8077014e1e646c382f50cc64e1422481a9023e497409340a780ae30ac04d872f0d9606bc989932103a208cc3cc82f50cc64e1454c822522e244340db822281372de406b916e804300fc02b80090ab2025c2bd80190a120f4c9598523122e2e1c5498f87005a00ac00d80b7016a0f5c54d8ce710f621940ed87eb0b8e1eec443802104ba060439e403f801215642bd80191d5e3be4774818301360f4c9598ef5170e2a4c7c3802d003602dc0528efb1d9e39cc7618ce704f2096c01f805b046608d204dceaf00323be40c180090af61424779811b00e22e1c5498f871dea3bec7678e731d86030412d8186812f006411b407997c62e2c23d8bde806b2fe401a802e80ef32dc00cc077003216142c3857b00f213dc139809b038101e604b801904e615ec03b809b0b0a2fe42c38078812f006403b84f5082d00662c280970af62fe400c8bfd0a5e2c441928a54812f026c03bc0ab014e141c03b8e77101901de512858500ed00662c280190156029c28380970caa289204bc01900ef02ac05385070af618e40138587237a005403b84dd0bea0e0404b864f193a147c38188d0812f092c0048027015646f4039807512be24c447289b5114e10241c58f3d0fed0066057809b0b0a15ec5fc8587271a265c04b865109ea13dc20b80cb0a4e043c2b2802f0b7239c413283a10031043e896907722562de406380710df2440c12d859b07ca259461e8b4114f21b5c0ec884f0d0e04d43ab40cb8af6161c4cb8bf909ae147c0fb802f0aca1b8489740978af6161c4cb80af013606d40cd858517f24e3426e83c90716151404b84d70a3e2614237912e812f495c12291032256166c04b40af8336026c0da858505ba0a642bd8bf90b0e17d44cb820105ea067413382b5056e05f40578cef01962c045e2823d1489032e27a80b901761dcc2848207029e506c08f816f2452032c8e5882d0d1a05fc08791a50485081e3b982f30c9e147c09187e7013108062bd819b0136161416e858721a607020fbc2650031070603c8bf88337161404d828f0af62fe42fa81b51542066a0dac587271a18e4006819d0b0a0e242bd8bf900fa066e3ed8273040d026e2c3938d0012026c00481d10bea06d412583810c9e0f5428f857b0ab207dc0cd84f726aa070409141f78a3e09cc0048a9303a2105c27a83f101324d5431087c1136e1c9c0e08b47065e24541008692838303ac0fb41b580122a4c2fa81b525da00446c385e50af61564679922f222a141c33082f51baa4f640e0851f24ae0bcc0b7867f086a10620e0c527013213045c991a1168d06d62bd8009245e445414785f515422a4c2ac821909ae147c1bf81c1001248bc88a851f01322e4c26b837f098233cc0a389b71e8606d43494219801215642fa8aa118fa) (ReplayFast.packedGroup 6 0x2dc95942159a1a490c038806f1a4a37d410d85631bf908464128607288d0256440884d246e22aa034c069012a083624880e683ef000448d409580d202544b48d8b0f361c5c0fb420799f21d8c3bd41f79d1e229204ac00112ad01a6034809503ee2422100cd7b1d1d07de47980e70926122c0d9876b0e2e3a3c0d987670e761d544478885080e137c3c587650402225a0d9c07123110256034806d00e2252449280e70812122c09284a70ed61c5c7478b0880d301a448481f700e201bc04a894d1612250c74787130df616946c589030afa24ea04ac07100de02543fe889f0996168c0d4c585112d025631d81a90b0a081c26084cb03660252103c06d00de345a100c57d120506a62c2827325cd01a647c890900d207dc10084cb040207ec307922100da01ac44780f30ef647bc0d442018ffa07ee747827f0e2247749c841f78be6021a034c60f0be601a404381f703f61fca0fbd223099601b4035820102c207dc36142018c1e01a4079883103f70b6c176831a83ef1d548ee80e708d63b2c14985cf0856216c04b88308353039c24988850352223a0f4c4d50c7636ea0eec8bd119a317445f41c5870a16da0e0c2690a163fb20ddc14f01a906de4e88b6303462faa0dac3010c3106be16e80348337327454e8a30832b082c72b87ee82bf0acc2e5414983fa43da09dc1d903c22584437819114b903fe0f081d9149d039e16d82730b0a07ac073920d01fe06543f840ff8b0a162407f819b01ce31cc8d3920d032a2e3c56b81b5159103fe31685e1035e066c09d85850b12039c07f8c73234e483413981eb03c2057c0a483e91cea1e2438091f5156105260f091a70292280c50981b58716139423990bd132e431a0a4c149146d057e0af8e751412052451e415f83c21e2438091f5154d05260f0827d03fa057c017821702921b8a0d7c5890b0a06bc5c78c732462172a0d9c2ed0f7106be073852b06c603fc0e241ad85de4c9a0d4c46f25ed05261cb8399005a0842073c5850c5a17840cd81a9027603fc63991a7241a039c11981eb02922b6c62b80e104fa16ac6cf91f082930fa45f7413b8982110c09240e798e6483407382731419039e0cd80ff18e606bc0f091f50dfa1b949418c4b035e078407f91f50dfe1c640d4819b0c5a178463991a71a9e05246108ee71ba227ec073813b18761fdc59f4149835e078407f8fd50fb247d437f87191a9e06a40cd8c730c5a19943c282f504e607ac52f81ad029106be0d4819b01fe18b463991a71886315c27281af228246ac6e88f5f12a506be62184730b122e3a0d6cdd1235506a60cd80ff18e648341b181a90b1216140d681eb036629bc52081e1035d06ce0d4858503d6483463980ff03360d8c0d6858903b24a1c5c781af88e642b20d6cacb188629a413e81e30ce106a62c281a90b120dda01cc039215e084c76e41a98c5a177417681df0f71066e90689ab0a490656639920d031f07f40c6ce71005d057e0fe81e1005e398c85640ff81d604aa067c00103d500860108773019d00862388bd301fe033c238815f0042169c39940ff819e11c40af80ff0042305c9a2873282bf502c62e8c0681ff0004067c15f019e03ac07f8065031717fc2ba40cf88ea033c0c4cb0902ef03540e8815da5de1c043e083e6819f033c2358d8f02ba00843998475021b4b145f440cf88d624ac26d8d8f02ba00840048a9503a219ec0c282f102ee104c20880ce8043008423584c10a4d008601082eb004211ac08681248043049423585a1024a13042358189072603fc22583630bfe39140108477171d062623a8125152a4e6466d85ff06c639145f24187a60e2c220c1c0b904ce19820becea71db105be307890482db16c42b441538c861e74380894a828f4bbc584413b881230ea097c52b198207847d9412783ba085208dc1ad065d044e16b8674821f03cc07cc1e1052e071421786fe81d31e040f08a0a81bf11bc24240d78bfe21aa065c5ff0c1903160ca8e1c818700045c740bf976a2f2458089c316aa02be0d18138815716b40b2409b813616142bd82dd015614e4106802f0022029a055c57b0b0a1564738802f0012029e56781fd17f1026e04d858517d5026e08181d112ce2a9a04bc2d703d1024e3758eb4810340dc17240799ba24ddc0c9406583a2035202ac7f51799008e90b8cc08033078461a40018002317403285850af600645fc860900f2008c4e8808117fa30045b18b110ace01543c840818b0a006400085f50046161c4e884d10c7646fc5ea854f1a420a5458840798b0a00642c38b9480ef0154321406580020d2c011c02300bf16145b7402398ba000200cc00118ba006430e82fe803300240e885f50002243c011857b0b0e0064176801106d64d5431087b7242e4bbc582805f0d7500662c3857b0046006400481d10c3a0004679922f00ca2d2c201807909ba13c49aa807700be50a42f440778c3e01dc3da8bbb18f2464c1c6407980021344291407780ee3ab404085a901d101de30f87b70ea6485ca1c842b158a1f3a032c00109a24f3429140238002103c08980218ab2002200cc0010032239c0008019081e00240e8857b0ab24d546ee873108d603ac9444019800213441e590190012074431287b7242e400c977856c800301dc2bd8097004601e40008019001207446478021012630945e3847d00c9)) (q (ReplayFast.packedGroup 6 0x47743fa88671982161449d40e3898e01b40388d0703461afc36291e90e4a34b425240c5818a02cc02a806901ee03cc0718201112503de4888bcd117206cc3b18d0681c701b4038806b040d031602a800d00da01c4407880b19f21dac38b8e8f0ff902ce02a800d01660314071880f098a202a071c4c7099a2442062c90901661304241852109ba015400680c50ffa131c44940c592120034034806d00e23a3c100871501d61c7425184030952203c45e815b11fa038a059c77300da01c405986c30d7e47748f480c512120154006880f122203cc76580e390ba2182059c055001a01b403580b3101e1dec48840b392120034036807110ba02cc40587f919f21d9c8ee8cc101ed02ce03680710166031620484a68167242442e876723ba02cc42d8cc103ed02ce036806b0ef502b602a800d00da01c403580ad126a20840598207124502ce06280ad0ee62532056c0c511f202cc05680691166131c484806900da038c38e87df09d2390442e8d5302d503de0008814815b03dc38e80ac81ef015400680e3101d02b638a80ac81c701b40388d6a818b026c034805500da01c403580c5126a23340d18409070d03160368071012a341c35f91e91ad202ce4798055816601a4440809b018a242407180550166341c0d186c30d8e1b148ee877d0e4a3b2c469833101d60bd477884dd189a11ac6c7888e818b038c62e88f880ab015406280b31155038e0598055115503160598c5d1612242405980c50fea2132062c09b016601a4440888f1a0e03cc36187551a9d02ce02a800d0c6e02cc4108c5d10263a3c38b80c5101604943218e8f0e221d54484800d00da01bc7e6846d239a15242c28814818b0804075936f121102ce48480b326e20802059c0c500da01ac0718c5d01662f32071c05500da01ac0598922818b01540628d070d7e4ae474740c5892e2424006806900da01ac0ee87ff09963a3c38a86c50ef605849b888b881671a747474055812a0154036806f0136341c35f92b90431026e006880480ab01a4459888900da01bc6c187150d8a1c448ee800d100a2424036806b0ef602cc0008055013502ce484800d249224ec48d8589092226e2056c00d00d201b403787fd1b061ffa04ac069116500364848069028202b43098095018a0034038806f01660bd416c910504520b2c0e5822e816701b403880b305b24122059c5d500e20b6488d40ad9112031404a80ad06461974036807100d602cc43e82f705ce413c7c0871302ce05a437d925712b6362c4b740b3818a025405683230cba01b4038806b05f6413c0988f80815b01b444088cd117e21443a787170fc2165a04ac06d015a137407180b3012a2204428874f25fa0d3204ac00d015a137407180b301ee031404a806d00de511c7e686030c0e078c481857d10d903de036806f0422209a059c0c5015a137400680f70166067207bc00d105207ec44040b381c600340598229018a02b41f780f70e42050c19740f780da01ac03786ef259e360c42481a881c700340598229018a02b41f788cd1156038c07b814385ea093474d40f780da01bc17440e391562334036887d05ee4bd417340b3818a00340a1800d00da01bc059882924122202059c0c5015a1f8c036806f0166038c191884d060240fa071c06d00de07a2059c4dd00da01bc07b40ad80de02b405980e300d63ddc0b48dfd02e10676036806f1052209c42380f78c0a511a059c0b301ed05ae42882fb1099050e42381fb115502ce2ae80ad01c60314035806f06ae02cc0ce84e502862a6c227838b1eea124c47440b3815a038c062855d06ae02cc0a1c215026102ce035806f153615947b080b310e63dba059c223044d02b607180c5001a17cc03592eb045209ac116816b0166050c25a80ad0c26184408b8357120607c410b821f044e3d942b28f7e844f194c46688ab05ee21f210fcf8f08be3cba0f8c00d02d61354975817182ce1ee2071c00d01c608b411780b71d19038e036806f208a01bc03680c5001a01ac07188bf129a2c2441a89431b0616a438981710b0a258411f40e380da01bc0719042833b01b403788bf129a2c24768860301ef160448140e38a2a4092062d30101c60314006860f0be601b4037819d01ee07a616c903c81ef18e407b93cc833b183c0f840e3818a038c98040c5801a183c036807100de03140f89040818b00340628639026317cc0b381690c9d0316307807100d601bc0f88f72801b06749808131001a031440c806b00e201bc7b981e91f02514c2cc41e980e20314035800d1f2607a40ce821f1f2104c60f4800d018a2064038806b00de3dcc05b80b502610316113800d0e7201ac0378cc7033a07a42f9930104620c8c0628613098508c6035800d00de3de40ce93011eee07a410f8f6e844f06740f49301044e355c0b5819d260207a4006806d00d63d147a3821f1e71089e0f49110843f194c4a684df126906760f4821f033a47b427e421f83d200349f191ab0be601c40358cd7103248a470e84b1005217c427f806b00e201bc7b980b707e20e5410f8902844701ac03782d91ed9087e65e820b1ecd00360068d0d043e13546dd421f801a343425788ed11e601b40388cf90ed61c5c10dce8f111108666c18888801b05a40068dba842f3dac7cc85651f1905ae888920724510036686816b0c76085434d8231001a) (q (ReplayFast.packedGroup 6 0x235a014c07303b500962bd858500122fe44da838b01a2155401a831f0b0e02e40658397004a00a414483a1028a03ec0af81ce81f709240ed40e586ea18e42fa8ed30336327421b81cc81a3161c2bd80b901960e5c00480010b0a09cc5ca81b7105902e601a857b0b0a00242c38001092a02e430b857f01a202645ca40d1806a161c0008585092a034205cc57b0e822bbc2c380010b0a1254608803505ea02e4068c7e711e102e62c2857b00122fe4304858704e600042ad82c5223a02e406883c8806b161413982dd0af639c400485850af600d2068c099023e1254143829f1152071c1e640b998024e4c5b140a390120222033c1e305b21fd46cf81250039009e1398014803b078c04d4015863a185c04486390bea15ec0518015004e02e400e85571cae33cc91785f1057a10640528066803b39dc30b80a3002a0c742bd8027003a02e2013c02504160af451240158002185c2f680a3002a02e405283270cbe019c27f4015811200540138f9b25c102e618e80b91cee4bb2051c31f21a5019e2bd80890002161c2c2857f092a3044033818309f618bc18f819905ba2d3480640678112161c00085850af617d4051801d03a20344330863f14ee4e6c6888c11092a15fc47880eb00ce100c0728143221d039660881251aba2232068c0890b0e00042c28c11024a17fc0d9863d2779007605180890b0e00042c2857b0afe1d04004820b2736304424a8125223a0b746178661056a048c07586e7003a2e82065c37102b102467f482ce8113012401d800125e628949768d870cc2197c27f826709a6103c45484bd05e63d341908e7d0742500a024c03b0c2a185c30785870a960b74008804900d7398c0d7404997f22e541c590a71dae084c0c6403b80920dcc1ba80010c7217d42bd85850aaa2104004803b0bc217bc2078319124e242c0ba8e77041d00ee04480490aaa18e42fa803b0be218e4035864d0cc20cd4115812080d718e4327843b0cc208ac091403b809202240008007063218e42fa861700760dcc2bd8585108200241fb8375012201ac326843b0c2e0344360833902620b7a035c3f7000e01242c2837501220dcc2bd88410012000404483190c7217d430b803b246231f4281819e800f22a40358337000d01ae7f4806b0ebd022607d83f7009216142aa83730af6210400485f508820dc44858001087e18e404480b51cee045c3ee4089888210e425c89270632210431c85c104ee133c210803b039e178c330404987ee0124269840f0326247c971892e80cf01340b1404980020c64024855b152639dc2c285870af648bc1cb83f719e6052c0e880cb27b206541758067033e2e54094809880cf00840d940498092161400083190af606541fb86390bea17ac2f685df02c60d6c330865f1486161c8e2808900120ce45fc806701ca00ba0b1c639270d012602485df0cc2006c2c28001063215ec0ca89eb0672155c0048bf902c600ba024ce77002e411c024893306720482024c00107ee411c1758e770af6161400b80cb0ab601242c381d100360e5c0a593d90632065433085e1088e11ac0cf81b3958a29b474f419f97f203442c9881703b615940cf41ab801207440ae8a6c835326042718a60833b1aec582418b87ce1edc3558f43192d05ee23f8bcc82e307ac06a40e388f2038c29d416f8c820ccc197824103021c320b5c67b0b7a172495840d19306268c11e89fc801b00340684169801a295a0b3c00d05990586006822482b700343394155a24a1564855414397fa295410e8b108263198433184ad076902b624580e6813716ac15240938a82026c0f5858103c219440568131012618ac33441318ca202b41ce85b081ef18ac2b4409b81ee21742c0809a81ef055407b814305b2026e0f081311eb6026a0aac15505b2050a0aac16f016e09cc3b4414383ea1944056839d0a820ddc2c085b1179646bc5ee413182f637bc5ee410b91a603cc83740e386d2171431e841e815b2f8c05680e300c216245f040f7835625c2071c587171503165fc89e9165230246bf860901e63da43a88936815b02b40718273018a15ec5d485fd147618843db81d9242e4bbc57b40e3815a161c062c30917b502ce13981ea815b2c1c056815d03a200245ed40ad960e02b431b88cb02f6139c0e880d5149620240928732815b232c2ff86210f6e485c97781d101aa00445258617063a21e45668daf08c1026e97c841c812b18843db921725de2c1a038c26d014101be079818a80db078462c406b89f22382034cc4303fa2b2202ac10b052d00de30b8aae801b003421692cf0435003604a809b001a00dc02a88351a0e1b0c3aa890900d220943fa8f85106101a600680370136015441a8d070d8647744848cc10b0a20f202ac037001a2424000883d10ba20942c0827d120633040fe860b0a561bf437b86e50de247fc954856b055618f422d833a806f076402a809b00da01ac037823b0de61b14683877b006e219c3b9885a80ab0764006805503d6242404d807100d61fd416c85810b12367c8548f5d1b961ab40df88d502aa2e3a02ac585121100de13e806b00de076401b400d801a2014059805500d202b449288bd1a0e1afc95c8e8f112502b603480b31212031403880ad117e46243b391dd0fea21446608585118502b605684c701662424062806d00e2038c20484a70ece) (ReplayFast.packedGroup 6 0x97c0b3409b8bee04942fa81eb0be619242e985db0c960b2c27982d3023205e4069889902e219dc5a48ad918ca026a055c6490bea174c2ed85f30bee099c00781eb00fa13cc1e5812501a6226433b8021079d01862fa85f303d61a940488c7f1ada047c08e8060812317d42f981eb01b9021e2fa808583b2287203ec8eb0be60b742fa85f703d63674352813f0fe200d4a0680e10602380a039c5f503d6228a030cd19037233b2009c0610b02004a030cb9100261c2c03080b080e315740c7406783c21f4a030c067172e004c2c2806080db14ac18382850c0607f4171866f0e0a1c2415886f108ae15aa033c6410026019c2c2812f171d019e0338641002616145c7806d00e229fc954877f23261b64039885d116101ce00984c10c8236ec31d8aff15ee12642cf4071802616145c7827f0c82241a036c0130b0a2e3c3208a1504fe241a033c06d002616145c78e750f121c04119945703d629fc309807115c2487c03340719cea1e24380939104f6004c08d812705ea07cc3b7406d80261c2c320812e80272e5403680710186004c2a083e70f6e12043554071972a01c46728b8e80db01b45c78071972a0f9c3db921700122654579406d972a0f9c3db8541002612043558125112a002c5c881d515e5017617d83b2807f133401f405580ba150402a806100da04941b48027021e160406f89f880db15040308369006a31444fe8f2900da081202ac0350b12314402e80350a6a078402a405d80ba00d461182db00e62aec2c08071183901ce01383170cc101765e980730c7a00d4013807d18a22e144fe81a3084e1c843ba833105ea18bc26e805d189901f62a08125004e01f407985810b1227e42a1848500c101f62a081250b1201841b480f880e70494039807583c24ed415d40738dfa1c0437286430b8a07842a6406b8022001400a4053933e0194977403787ce1edc09286ab0c7a05aa01ac011006e001401a404988fa05ea01bc007004e198417a83e70f821c9c02481e1006d01261978b5c806f0f9c3db921725de0f9c3e08727065e2b8a01ac035024a0f9c3db801511be2884465830e806b00dc1f387b7006a18e401dc00f070100d601d878100023174973803527b21aaa01ad40f267a00d4941403b800231744aa803b180e1aaa01dcc71055e292201bc02101aa07441f387b7242e01ca01ac1e118e1009e01386170023001c0084027804e00d4307861517f2185c55e81fd0bf200146118a630a5e4e0c2c386fd111a109201ac0270c1e18545fc86170bf200142c3803504fa29dc202803714462d043d19382806f10140fe8037148a29e41c5852f05621e342b5403783fa07649969456806b2a2456e80050a5e284401286f728ad009e013860f17e5009e013860f0c2a2fe4015840517a900ae19d863d025d009e3078036800f09cc1858001061600ac00380350af6009c2c393d905d600240e889db030a4f0c0d984e325f500d601d830a80570c2c013830b0012155c003830b001200ac2fa863911c633cc31c81c30e463aa2015c30b000217e4010830b0092049400393d90356342a00fc961028d001e139828d0b0e17d4043802118ba001c092801f04e615ec00a85ff1d3e187c3db87bd242e1bc401584e3036200d42d49383157500d60d48a391976281a015c0210bfe187c3db921712ee09fc9c88021035225ec61f897e803f18dc31982fd0ada007a014c005011100963048344800b09cc015801107ce1edc90b802503a24bbc00080290042185c2ab81e503ce161c2bd85f5111600d49ca8004806b0f9c3da875b15e62c1c515850f161900ae2c285870af62fe4015805317fa00045f58b110a5e09fc5ca831517c100ae01282730af616140358b11000216141398b6317d600042c28273036e161401281d125de1bfc395827f005200049a68587010a0bd495084dd0a3a11cc5ca4029800209cc2c2805f004a15640e885870af600d4015807517f2370c90b8721162230045f5807d00522d8a03ec9fd0eee2e1203acdcb078207449a987b7242e489c0a38291052e4bbc2e785c301d61f3403a80952566215c25380a50956269409687a5103d01d603c8021033900d603a803504fe222a03acbf9114e25d44b58029119100d69399352805700ac01280010b0a07442c3857b04f600d403a402b804a00042c281d10b0e15ec015807d012202ac03ac07517f102ae01093551589024658883e70f6a464c5898b0f26662c3203ec1c700424d5404a8ac50a2500ae02f858504e600942ac855703ca079c0e885870af600042fa8415000a00ac1b08091092a02646088125059202fc31287b70f6a1efc4db921723261cac2558f8b0f0a068c54b402b872e265c1cc802b097d01d65f58bfd172a151c6004073a5de067201ad27307cd00a630180aa804b161c2c2857b0002002401a802505e232c403e8053092a18e430b857f21a62e542fa80990b9615548e582ad0d4d009601a802521a616140048c01000216140048beb0b0a00241398001036e2d8c09c8b10804b0004139858500122d8c0db80010b0a002417a802506622fac38f91930cca3002012c5850012161c5ca80d10aaa00d430b86390b0e15ec05c80cb072e17d40728025087e326c15685ca804b15ec2c2800917f226d41c5864d01a2161c05c80cb072e00d4012807300ea00a2039c3750742)))) (q (q (ReplayFast.packedGroup 6 0x64274838c80df03540e883e70f6e1e049418177161d010e0218049815e00f40ff88090bfe035401081d11f422c3a021c0af16264c943da91930f6e1e0401e80430092169c296892d25060d8c0e880d5001601bc3479389161101be2fd8f5880932fa41238b0e8087194405c93250f6e485c3c0803d03fe169c496928306c6074406a82f100e200ec00580190bce21a43cb80eb260e2c3201ec03d07ce1edc3c081d12506485c9778b0e807b0c241f387b70ea600d401e801300de00640768b57008601245e68bd708ca2c12021c30907ce1edc3a9803d002601bc00c80ed16ae00d40ff80d505e24b3c90b804317ae0174582403d81aa37ac0378035073a0f9c3db92170a82006405185a7007a4924589403d87ce0c243e087270f6e24745828b0915c616447ed80e90d4600f205ccb0f123a2ffa037c1ff01aa0bc403740b183f20062057c891085902ae3da875b23261edc913938f09d202ac130921a815710240de9211038a128201ec03d119d029e14c89a717ed028e01a818b19ca31c204dc48d01cd026607981c8812b26d4037408b892202542c48585011502562c4885d0c1e18e4292809309ea01f2049c099077e004a045c08b0a4d02463fa8b56811f028c5b7400f801e200a043c00f085101fe007835c80fb003c3234073801e07b2038c00f121d01be007865680db003c4194059801e1f4202bc00f18f900a6007864e8033006402b8b58803300a400c814100b101962b4801280b30194092802900b2004c5ec8bcb0b0a2f6c049836917c61174037406580524fc400c40598b1200a202bc0570052024c5f180670052015c552885d0fea04942948c2d00ae00a40498be3154a21743fa81250b12004c2c08bcb280a11745ee405797b61614014c01917c200a45f180350146202402b83e7262a0364619869f0f06254202bc02917c200645f180351012232c5254029960e2f841f387c10e4e13ac5ac8be106122f840038bdb16de006602b805900ca2ddc573802900b2006402b8b7710ba2a3c0498be30b0201b45b9406580ca015c5f040658b0a0194037c58117b90196037801910ba01c403289e300ce2632038ca8300ce2c8a037cbe301262f6a032c01910ba2a9430182fb04fe24840fe810102a20b82030c3690025015e4e3805701aa07440378bca80af006402b83e70f6e03540e892170f023f5414880eb0b9a09643a6405787ce1edc90b801901aa07449778060805316145b84019803200a42c28bda805300a400c809317c6015c3fa85810b120494009806513aa2f340d181391629019600c809317c60da408789e108ba279202bc057242e1c8400c809317c600a45528301065d015e6608aa480330064014c05916b100665ec8be10032271c5ef854107ce1edc28d805680330f9c3db8019133a4f6459381d71645006600c81d102ba2f8200cc0d5003227c40148ca7186a169c61e401981aa0064014c9e90af62fe40578be3187a14bc01480c480c30004591405980b22f840038be30bf6019404a405980e202b4092806101264e1400e805904e6296202cc0e708d602b42c4801300c2024c5f1807100b204941b4810f00f90186073846b00e202b42c4801300b201fc039819101e60182039c585164501664f08bcd1612161402c8c2880e32174039807117c101ce06a81d112ce2a92038c0e709221614039807100fe2b0423189e280ff02b42c28c0280e302b416d807f156616040388c0480ff01cc0498be3015a04942c4801301ce11ac1b4807d03c2081203ec45d0b022792039c0ad024a162400989e1157e042c5e640618b0a278a02bca4b000a2f6a026cbf525062ffa01ec3d9068616d2019c3ab0025003e007803d0066004c2fa85f30bee292452a8a4f01ae294a01ec5f5046607ac119803d009a31fc2fa823301fd013601980130bea17dc0268cd9075a3b22026c0330bea17cc2c5804d1b62015c2bb82131bad015e01980130bea17dc396404d819200cc00985f50bae174c2fb83a7075a0ec402691610af20f44025826506fa33bc0168e09067214f434b404d819200cc2f985f70f1e38d4956808f092a006c44e8916807b01ec1198057009a00f47084057846600cc32485f50be617dc29381251822319c6da82391d3e1a9201ec0c1006617cc119807b0bee1254284804d0122367470d803d07be0ff43a492a5037601fa026c0330be617dc32485f50c96047c0bc837701aa1a940318da68067015c01982d500c2192c19e86df0faa0484026810300ae00cc16a800f01210136026849c80af018402b8583041d01862fa800f03d61acc2c180330c9217d41e58073001e07ac1ce8339023a040c2fa81eb0be61a940308d951b460a8468c40738bea003c0f585f30bee021c039867700fa36c46ca8d6d06121464053408785aa1ad470a407d98de2b6202bc271006719241e585f7006609942f9839d0bea003c0f5807d04f233bc05d80570cee04fc3528799006a038417d81e1010d015e6b68d9d18fe36c465f8dbd05720acc02b87791a32368c960817f02d100ce2f9839d0bea17dc055809b006a02c4007807d19de1a946de82991ada31fc6d88cbf07be01840198db50a321b6a058c5f5001e07aa04dc00f015617cc1ce85f503d601f413c8cef0eda246404d82f5016219dc09f87990d4902c663f80571ada36546dc8db11b7a) (q (ReplayFast.packedGroup 6 0x4a050c3a9002502661d68012812f0ebc00940958762004a048c38b0025022e23980128113125c9144019897a0062042c4ef0031017e26a801880ab134c00c40278c760062012c00b00bd0036264800c803f0004005806f0af6042c06a876101fd005606880e506960302005c00b003e00542c292e6801700542c480130b0a002c08a880906ee16c4044401f804e007c00a8585004a1fd45e74025802a009431b808b05761fd40924025803e00542c28115011600943fa8125162e2c6450c80551ce9009600588091609007e00a858900261614045841b024a009400f80e31615007e00a808b003e106c092809111b1009604580150b0a1624005802505e2069c00c841b002603f42378ae8804b022c20d8125002a16240098585022a02840718479004a021414c86371f6e465434f875d01ea03bc3aa81d914de20e40e98609080a0e2c9088469239e03341b291bb02b5009600a85890026022c2c2841b024a028407181eb022a0092048c2f523d900960098ca7166a0b642d893d6802b009c0128015000e045407c80c90103014c0a680ba804b002c40480bf0016053c04a80d9000a001c08a80f900a614ac08c8035004a1f1a00fc01f0172002c09e8026803f007c0408097004d0206005801f101218e42c4801300ea102c5ab8dbb0982473c3ac870124922b8a00fc5890b0a022c0138e770102026417a813f175a02a46f787890e02007c09f8bad1bde1e2438087870e32004c14885cf0f160242054caeb145e2dfc13f843c8133434c0134081822a2d7a03ac0b90b0a2d7202ac7890e0201d2005c0270132005430b808b0102015404581150c2e026400a80a921a639dc04092e705ea18cc06b81eb0026185c3fa82d906ee42ac2bf800b2149035e4b0813f06aa1f12054c099002a0454045858901f2008400380ed21a639dc94882f501be046c06b40998132185c0134099804e03dc05480050132001a07bc5890fea00141bb82d9234e04542bf80f7002502a6002808b0042015605487f500a902a60108b37188a27d43fa8459182d020601080070176020402940a1961225846534027804e022c05480a1105502a601380e70916009c2c2811d06ee004c08a80e70c5605b2050c0270b12009c2c281150b62047c05081a50e1d028601391ed004e183c08f80e7014215c4054863f0305047e013860f014215c408f91ed01520c9c71d411f822a009c2d880130b0a06941bb80f6823b162401340a1804e09cc1378768811303dc049408183c64bbc37b92b904fe0202013c11501f2014c05e811d01420b7413980bb27061bf437b86e523fe39d42dd800705ea02240138660823b04547384119811618e409284af0181045e0e48b08822b15ec2c080c5800e008404cc6cd00a5022e3b9808b18ba0314013809901760084029827f1705026662e80190116026420484dd0c7200ec0558001000e00842d3843100a5026631c803b18ba022c0558019022a0bd40298133013208dc05f4115811625c407c8639007631740728001000e00842d38019254202f420488fe821f03cc0554007800e2fca04ac0070129043600381428217001ca2e4103800e1bb2080c007036d03fe00383c281f7001c29840f9800e2fe2076c0070d4903a60038d2081cb001c5b540df800e2ada031c00700c503760038a7681b3001c9d440d7800e4d6206ac0070fb5034e00393ce81a3001c56140c9800e286a062c0072811030e003939a8183001c9a640bf800e2f5205ec007155d02ee0038a548173001c5b140af800e2faa055c00713a1028e0038a62811f001c5354079800e29f2038c007180101be0038b4480d7001c62a405d800e309a029c007162101360038a228093001c58e4043800e268a01ec007140100de00389dc806b001c4a04021800e2ff2008c40f0031002e1cf90a68013045407987c4800f0084004803d0016001400393b9034203cc5a140078016001400483e7000e00f49e185870026061401a939d0c82004400c4021800e0d9c00540098c3a001c01e800b001200841f387b7242e18740c586ab1e860aa40214021811e0492004c03d001600240e8803702d6008417540438b9218cc9c88a7a807b00040054035801600240e880218ab201e2008c7b523261edc91380210155002e00380350016004406a402189d212842c7938e80230744003932500421eda005c00b16160c2c00580070022010c17883e70f6e4b3c90b84d90079010e00583e70f821c9c3db9217009213ac021404998b629cc11e8b388087002ca2b8a2e807b2fd402e8b5c806b002c5fa401180220bc4003800b07ce1edc90b92cf007a3124584814703a200d408184c100ba2dea01ec3e70f6e001c01e81d100431e04010403d8022001c00581031616002c5ae800b17ea0f9c3db92cf242e0bc417d8fdf0032135402e4035800e002c62485fb0d320434998402180160134a148b0a80230a341f387b7242e007c3da9193000e002c34c92e70d562fd458581c116b9001e01a83e70f6e485c003806b0022202400f80350f06004601a87730312001e0358035007a00840088007001620245ae800b07ce1edc90b8617017a014a01ec03d07ce1edc90b800b1616515c527403d811200d2005c049008600f40ff806f05e2002c1398b6516be4c943da919300e20f545ad84e5071a2d82038c63b16c2) (ReplayFast.packedGroup 6 0x184c000403b80122dfa01cc009151900de0048b56806b00245af403180120c8a016c62b000100a62498000804f006c1bb402580021624012802d225900960048001004e16bc012848b005202943d09125011a19f42c28bd326722fc2016c001004a3b640e8802709160e0c06080a302aa36ca014c0010b0a00040128027091636cc0f791bd00c900960008585000200248558029004e12444b0817d005e099413c800b123200940704029800216041378001004e122c0be802f041600b47168006804f00042c0913b0052009c76c4029a27644b40508ed8804f025c9189124804b139489e40198d92003e0008585002e006400d80550022110c39a800f01a9006e2458000803300040088ee6801f4d7400c400980020b6c0008585000200942c481150036039c235800f016609cc004802706c648c4853809113e6081460a4027800202cc2c4801e80130004106800f001204ea00fc01f214900260078008804b02cc00081e10b12009400783772149009600085890166007e75a80992155006e1398001035a08342c281eb01ce189c007801706ee1604005801b022600a4012806500e608ac00f4025857e01cc032401f8d92048401c801d89be13a45f6401b800206b42c2800f002e0ddc2c0800b0ac20e64032400f815a0002003c39700c900161018000800700042c480010036000c31685e103be0012001c0010fea161400d86450c52001c001800f0009001e00085810c8a17bc03980068037006c000801d00aa135c00586c909b6039c3fa85810b0a152c0f584df01b642fc86380a11d790076000805509ae002c36487f50b021614738806903d62584563909a8037002c00087f500aa136c26b80e7003616ac4ec8111076e2ad44bc84e10116167200dc0010a82136c07387f500aa18d426b84c101b60a92002c001000a1624000862d0c26184400e40058002006c22384430c8a18a400280588037000400b801b0c22184c314801d812624e41cc401b888e110c001911f0c9a191404380f0802f1624000400380021624000801b0006111c00b8581072d000e000858100020144431804b09ae136c02a837508820074316864d04a6098c1b180e70fea007c0014021a2de45ec0508f00803f000400586c901ce041c3cf8e0f01b2039407189f7135a0c0c4c7401d800218a40954017809e024a00ac5850001001e21b80928003001c05c80c50002002c0388015002e001c057810101560c1406640178b0e031200ac0890189003630291f909ba13a405840078016005c0068273002a03b40108007004a007c94187890dea043411f807b0089005600a8273002e007400340178af6005a012c273002e15ec064401f84e602ea00cc0550031005e139800d002e161c00f80cb072e0094013805500ae03e404880e9214d0096006800b002e000436480d10b0e007c065839701f2009416a80f91ce202f40488148804b0244898401f802e074401280150186329c00f401784e603e4064800704e60202006c00b002e034c0068125006e09cc01a82d5017600c405e4037807e00ec01b81d1007900fe01b800d04e600940f5403b806e003413980cf024900de00b8125001a09cc0058035006e07640428079011e18c401d80fb279603ca01dc00d04e6018a01bc03b1b3e005c0928035006e3a0a01dc017024a0034005803505de329c0378505161100de0928035194e026a00bc0bf0042002c00080d7001a005c14b86f7000e14b4038803704fe014a01bc631080a181433c400d817200ec0068037006a04947db8721001600fc275805c807f049401a86370d5e1c647db87210016473423684eb00d5003605c803b024a002c01a80d300921aac3ec806f001a2c2201dc0bf006e00d401f870100a6000400386370c8600542628027007602ec2a88020807f00040039249017200040038037001600d4037803f00ee01340f1804305221e246df4077800218c4003803b0042009c29684c52359010e37a87270002053c31880070a12078c978815301ea05ba01fc037006a00fc0214037817202fc0058037006a01dc09280d300e22cbc02940778002001c6f5806080c70094076400da6d2003201ec0ef006a03747414037802a002c01a80d3007a01740248077006d00f600580d3002a00d4031869f0eaa00f404d8d4e807b00d400a91950016034c00a80350079018e00580d3002a00d407b8063007b2cbc01e40f78016034c00a803501362c2434f800123ba001c0f0829681e7002c006807880bf07f43114035806a032401280350192000405780bf01de06440294035800a00d200cc209003100a6177805f005103be08780be807b00f402e40e5801625b40f0898f13da06d44d640e394ce1b740718987230226ba071ca670e42088419740db827e258407087f101b6041206fc0951dad03663498e79012a055a051d1251db20304896409b808603cc024408980162dba031c015232900f6079803c802f018c04d8773017e03cc00b8063013602aa031c773002e08340008273000e03b407d81eb0b560ddc0318553214a1e2416a870125f2040a042c1d90145005e075891709b20bbc0b981971d260c9c042827704e60a6c95680170111035e0f0800681ab004402a844481a313a426f806a803b02ec038863100390336272808b1899004e1d2801281830e8c00940a9874e))) (q (ReplayFast.packedGroup 4 0x186a013d05120a62564274845108a61c448f18ad08047000c3b9812d1c1e008c2ca80eb0dd2112c2228083077202d48de40258ee602c406a812d01d6008e30c8116803b045400e801317dd0076009803500ce007200fc11515a5007600981151555004e2d68013000a2ab2009c01f002607f400e4013803e00ac009801f04fa100c20280370006111422180eb06c6251456f402182124be200fc27d0b5a007c18094270e0e485200fc0150075007613e83010c060a9c01187048003010c0004013805a0002003c07d003900160228001801604540038013005219d4000803d004a00840028399008e01cc4cb80b707ae007c11582c3005e016c18682570a02084c7558311018e06040b04005802600a4032801b0009008600980290cea006c0108399000a0192010c007016e01340254001802a004c0f780290001001e08a801300520082000c001000d008600a8013004e004c01f867500ca01fc1cb4013822a009400b80210026011c06f912e8043008401980951da9008689380991db5004e00980a91db5007600e80208093013c0248ab0804300840298ef900263c12029c095015245ca028c55900b100260048074809f0024053404d80120b02000c09d0001012e04f8000809300244d3404585b20002021c629000100fe3138000807b) (q (ReplayFast.packedGroup 3 0x400f40038002045401a4001800600040044003802a001400080070026000c55440078002002c5fa400384fa0c0402f40018002000c01b80070026180c0f081651609001e001800100162f5a001c0050016000c55880130c060784001803902ca2a02001c01700c214ac0f080208003002c00280170036003c006808b09be142436480110032398400080030246126c05a8006803300340458e61000210e4028806d28950046001800d0a12110c00886c90116137c7829165013245ea006c0490ee62c24018841b150a006400d80250046009c0998135026e2fb4274800d22a641fc8a887d9242e051c0c380410cb6) (ReplayFast.packedGroup 1 0x15022a002c0008bfb000a000c00e800923ce001a004c0050006019c0008aaa800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38509 : (runProg 6 (evenMask 217) (s38509,get4 s38509 0) p38509).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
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
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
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
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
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
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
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
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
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
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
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
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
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
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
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
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h20 h26 h28 h30 h38 h43 h64 h68 h76 h80 h84 h88 h90 h93 h102 h107 h116 h117 h120 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u24 := (R u88 Z1182 88)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u119 := (R u120 (R u116 (R u88 Z2911 88) 116) 120)
  have u118 := (R u120 (R u116 (R u88 Z2917 88) 116) 120)
  have u104 := (R u120 (R u116 (R u88 Z2923 88) 116) 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s38509 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4074,Z7220,(R u1 Z4 1)⟩,⟨Z932,Z5056,Z932,Z932⟩,⟨(R (R Z2056 u38 38) u56 56),(R (R Z5752 u38 38) u102 102),(R (R Z2056 u38 38) u56 56),(R (R Z2056 u38 38) u56 56)⟩,⟨(R u57 Z3022 57),(R Z6492 u119 119),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4371 u93 93),(R Z7461 u80 80),(R Z270 u38 38)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R (R (R Z5420 u38 38) u93 93) u102 102),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2279,(R Z5976 u68 68),Z2279,Z2279⟩,⟨Z3341,(R (R Z6738 u28 28) u68 68),Z3341,Z3341⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z4534 u38 38) u102 102),(R Z7643 u28 28),(R u76 Z481 76)⟩,⟨Z1560,(R Z5530 u93 93),Z1560,Z1560⟩,⟨(R Z2450 u107 107),Z6140,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3570,(R (R Z6875 u68 68) u104 104),Z3570,Z3570⟩⟩,⟨⟨(R u7 Z713 7),(R Z4933 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1764 u102 102),(R Z5643 u117 117),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z6318 u80 80),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3776,Z7003,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4119,(R Z7293 u80 80),(R u65 Z27 65)⟩,⟨Z1044,(R (R Z5231 u93 93) u117 117),Z1044,Z1044⟩,⟨Z2145,Z5782,Z2145,Z2145⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6576,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4408 u93 93) u117 117),Z7508,(R u71 Z320 71)⟩,⟨Z1358,Z5452,Z1358,Z1358⟩,⟨Z2316,(R (R Z6012 u68 68) u104 104),Z2316,Z2316⟩,⟨Z3390,(R Z6767 u68 68),Z3390,Z3390⟩⟩,⟨⟨(R (R u76 (R Z593 u68 68) 76) u80 80),Z4586,(R (R Z7740 u28 28) u119 119),(R (R u76 (R Z593 u68 68) 76) u80 80)⟩,⟨(R Z1600 u93 93),(R Z5559 u93 93),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R (R Z2503 u80 80) u128 128),Z6184,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3615,(R Z6896 u104 104),Z3615,Z3615⟩⟩,⟨⟨Z768,(R (R Z4975 u93 93) u117 117),Z768,Z768⟩,⟨Z1820,Z5670,Z1820,Z1820⟩,⟨Z2741,(R Z6364 u28 28),Z2741,Z2741⟩,⟨Z3823,Z7056,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4236,Z7337,(R u1 Z43 1)⟩,⟨(R (R Z1102 u24 24) u30 30),Z5253,(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨Z2180,Z5837,Z2180,Z2180⟩,⟨(R u62 Z3191 62),(R Z6636 u104 104),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z338 7),Z4446,(R Z7551 u119 119),(R u7 Z338 7)⟩,⟨Z1379,Z5482,Z1379,Z1379⟩,⟨Z2348,Z6048,Z2348,Z2348⟩,⟨Z3452,(R Z6810 u68 68),Z3452,Z3452⟩⟩,⟨⟨Z626,(R Z4658 u117 117),(R Z7763 u28 28),Z626⟩,⟨(R u1 Z1663 1),(R (R Z5582 u93 93) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2560,(R Z6230 u119 119),Z2560,Z2560⟩,⟨Z3663,(R Z6927 u104 104),Z3663,Z3663⟩⟩,⟨⟨(R u65 Z845 65),Z4997,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1871,Z5700,Z1871,Z1871⟩,⟨(R u57 Z2940 57),Z6402,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3864,(R Z7079 u80 80),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4339,(R (R Z7406 u80 80) u104 104),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1149 7),(R Z5273 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u43 Z2208 43),Z5868,(R u43 Z2208 43),(R u43 Z2208 43)⟩,⟨(R (R Z3259 u119 119) u128 128),Z6692,(R (R Z3259 u119 119) u128 128),(R (R Z3259 u119 119) u128 128)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4498 u117 117),(R Z7593 u28 28),(R u65 Z427 65)⟩,⟨Z1461,(R Z5509 u93 93),Z1461,Z1461⟩,⟨Z2404,(R Z6098 u119 119),Z2404,Z2404⟩,⟨Z3515,(R Z6848 u68 68),Z3515,Z3515⟩⟩,⟨⟨(R Z677 u30 30),Z4706,(R Z7808 u104 104),(R Z677 u30 30)⟩,⟨Z1706,(R (R (R Z5604 u38 38) u102 102) u117 117),Z1706,Z1706⟩,⟨Z2629,Z6272,Z2629,Z2629⟩,⟨Z3722,Z6959,Z3722,Z3722⟩⟩,⟨⟨(R u26 (R u20 Z879 20) 26),Z5029,(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨(R u7 Z1990 7),(R (R Z5730 u38 38) u102 102),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2956 121),Z6440,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z3886,Z7154,Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4082,(R Z7248 u28 28),(R u1 Z12 1)⟩,⟨(R Z964 u84 84),Z5215,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u57 (R u43 Z2095 43) 57),Z5766,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨(R u57 (R u43 Z3032 43) 57),(R Z6542 u28 28),(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩⟩,⟨⟨Z294,(R (R (R Z4379 u38 38) u93 93) u102 102),(R Z7470 u80 80),Z294⟩,⟨(R u121 Z1276 121),(R Z5429 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u76 Z2283 76),(R Z5984 u68 68),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3355,(R (R Z6743 u68 68) u104 104),Z3355,Z3355⟩⟩,⟨⟨(R u43 Z506 43),(R (R Z4547 u38 38) u102 102),(R Z7648 u28 28),(R u43 Z506 43)⟩,⟨Z1568,(R (R (R Z5535 u38 38) u93 93) u102 102),Z1568,Z1568⟩,⟨Z2454,(R Z6150 u104 104),Z2454,Z2454⟩,⟨Z3577,(R (R Z6882 u68 68) u119 119),Z3577,Z3577⟩⟩,⟨⟨(R u7 Z720 7),Z4954,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1771,(R (R Z5653 u38 38) u102 102),Z1771,Z1771⟩,⟨(R u120 (R u116 Z2709 116) 120),(R (R Z6330 u80 80) u104 104),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3783,(R Z7017 u104 104),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4203,(R Z7298 u80 80),(R u65 Z31 65)⟩,⟨(R Z1070 u93 93),Z5237,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R Z2157 u58 58),Z5817,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u116 Z3106 116),Z6586,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4418 u93 93),(R Z7525 u28 28),(R u71 Z325 71)⟩,⟨(R Z1364 u28 28),(R (R Z5458 u38 38) u102 102),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2321,(R Z6018 u68 68),Z2321,Z2321⟩,⟨Z3417,(R (R Z6781 u68 68) u80 80),Z3417,Z3417⟩⟩,⟨⟨(R (R u76 (R Z597 u68 68) 76) u80 80),Z4626,(R (R Z7747 u28 28) u119 119),(R (R u76 (R Z597 u68 68) 76) u80 80)⟩,⟨Z1604,(R Z5564 u93 93),Z1604,Z1604⟩,⟨Z2507,(R Z6196 u28 28),Z2507,Z2507⟩,⟨Z3620,Z6901,Z3620,Z3620⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z4980 u38 38) u102 102),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1827,Z5682,Z1827,Z1827⟩,⟨(R u62 Z2781 62),Z6374,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3833,Z7061,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4252,(R Z7356 u28 28),(R u65 Z67 65)⟩,⟨Z1110,(R (R Z5258 u38 38) u102 102),Z1110,Z1110⟩,⟨Z2187,Z5842,Z2187,Z2187⟩,⟨(R u126 Z3205 126),(R Z6652 u119 119),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u88 (R u71 Z363 71) 88),Z4464,(R Z7563 u119 119),(R u88 (R u71 Z363 71) 88)⟩,⟨Z1388,Z5488,Z1388,Z1388⟩,⟨(R u62 Z2360 62),(R Z6062 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3465,(R Z6815 u68 68),Z3465,Z3465⟩⟩,⟨⟨(R Z649 u93 93),Z4667,(R Z7777 u104 104),(R Z649 u93 93)⟩,⟨(R u1 Z1675 1),Z5588,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2579,Z6238,Z2579,Z2579⟩,⟨Z3690,(R Z6932 u80 80),Z3690,Z3690⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5005 u38 38) u102 102),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1894 u38 38),Z5707,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u57 Z2944 57),(R Z6412 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨Z3874,(R Z7097 u28 28),Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z194,Z4344,(R (R Z7418 u80 80) u104 104),Z194⟩,⟨(R u71 Z1167 71),Z5293,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u43 Z2213 43),(R Z5954 u68 68),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3318,(R Z6715 u68 68),Z3318,Z3318⟩⟩,⟨⟨Z436,Z4511,Z7601,Z436⟩,⟨(R Z1471 u30 30),(R Z5514 u93 93),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u43 Z2413 43),(R Z6110 u80 80),(R u43 Z2413 43),(R u43 Z2413 43)⟩,⟨Z3522,(R Z6856 u68 68),Z3522,Z3522⟩⟩,⟨⟨Z687,(R Z4715 u117 117),Z7820,Z687⟩,⟨Z1726,Z5611,Z1726,Z1726⟩,⟨(R Z2635 u52 52),Z6284,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3739,(R Z6966 u104 104),Z3739,Z3739⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5034,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1996 7),(R (R (R Z5734 u38 38) u102 102) u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2960 121),(R Z6456 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨Z3927,(R Z7173 u80 80),Z3927,Z3927⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4094,Z7258,(R u1 Z18 1)⟩,⟨Z969,Z5220,Z969,Z969⟩,⟨(R u121 Z2117 121),Z5772,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3046 121),(R (R Z6550 u28 28) u104 104),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4390 u93 93),(R (R Z7485 u80 80) u119 119),(R Z298 u102 102)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z5439 u117 117),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R u76 Z2287 76),(R Z5996 u68 68),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3375,(R (R Z6749 u68 68) u80 80),Z3375,Z3375⟩⟩,⟨⟨(R u76 Z520 76),Z4559,(R Z7672 u119 119),(R u76 Z520 76)⟩,⟨Z1578,(R (R (R Z5540 u38 38) u93 93) u102 102),Z1578,Z1578⟩,⟨Z2459,(R Z6168 u119 119),Z2459,Z2459⟩,⟨Z3593,Z6887,Z3593,Z3593⟩⟩,⟨⟨Z728,(R Z4962 u117 117),Z728,Z728⟩,⟨Z1788,(R (R Z5658 u38 38) u102 102),Z1788,Z1788⟩,⟨Z2723,(R (R Z6346 u80 80) u119 119),Z2723,Z2723⟩,⟨Z3792,Z7024,Z3792,Z3792⟩⟩⟩,⟨⟨⟨Z35,Z4215,(R Z7303 u80 80),Z35⟩,⟨(R (R Z1075 u93 93) u117 117),Z5242,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R Z2162 u58 58),Z5822,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6606,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4426 u38 38) u102 102),(R (R Z7530 u28 28) u119 119),(R u71 Z329 71)⟩,⟨Z1370,(R (R Z5463 u38 38) u102 102),Z1370,Z1370⟩,⟨Z2334,Z6030,Z2334,Z2334⟩,⟨Z3427,(R (R (R Z6788 u68 68) u80 80) u104 104),Z3427,Z3427⟩⟩,⟨⟨Z606,Z4644,(R Z7751 u28 28),Z606⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5570 u93 93),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2521 57),Z6204,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3644,Z6918,Z3644,Z3644⟩⟩,⟨⟨Z811,(R Z4987 u117 117),Z811,Z811⟩,⟨Z1836,Z5688,Z1836,Z1836⟩,⟨Z2838,(R Z6382 u104 104),Z2838,Z2838⟩,⟨Z3841,(R Z7069 u80 80),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4319,Z7366,(R u65 Z71 65)⟩,⟨Z1119,(R (R Z5263 u38 38) u102 102),Z1119,Z1119⟩,⟨(R u43 Z2195 43),(R Z5848 u117 117),(R u43 Z2195 43),(R u43 Z2195 43)⟩,⟨Z3211,(R Z6672 u119 119),Z3211,Z3211⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4472 u38 38) u102 102),Z7572,(R u1 Z395 1)⟩,⟨Z1392,Z5493,Z1392,Z1392⟩,⟨(R u126 Z2377 126),Z6072,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3472,(R (R Z6824 u68 68) u104 104),Z3472,Z3472⟩⟩,⟨⟨Z653,Z4674,(R Z7788 u104 104),Z653⟩,⟨(R u65 Z1692 65),Z5593,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2585 u58 58),Z6246,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3707,(R Z6937 u80 80),Z3707,Z3707⟩⟩,⟨⟨Z864,(R (R Z5010 u38 38) u102 102),Z864,Z864⟩,⟨(R (R Z1921 u102 102) u117 117),(R (R Z5712 u38 38) u102 102),(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨(R (R u57 Z2948 57) u58 58),Z6424,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩,⟨Z3878,Z7115,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4353 u117 117),(R Z7427 u80 80),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u120 (R u88 Z1217 88) 120),Z5301,(R u120 (R u88 Z1217 88) 120),(R u120 (R u88 Z1217 88) 120)⟩,⟨(R u43 Z2245 43),(R Z5962 u68 68),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3322,(R Z6723 u68 68),Z3322,Z3322⟩⟩,⟨⟨(R u26 Z457 26),(R (R Z4522 u38 38) u102 102),Z7612,(R u26 Z457 26)⟩,⟨(R u126 Z1546 126),(R Z5519 u93 93),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2430,Z6118,Z2430,Z2430⟩,⟨Z3531,(R (R Z6862 u68 68) u119 119),Z3531,Z3531⟩⟩,⟨⟨(R Z700 u80 80),(R Z4720 u117 117),(R (R Z7826 u104 104) u119 119),(R Z700 u80 80)⟩,⟨Z1746,Z5626,Z1746,Z1746⟩,⟨(R u116 Z2643 116),(R Z6298 u80 80),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3756,Z6975,Z3756,Z3756⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5040,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u71 Z2021 71),(R (R (R Z5739 u38 38) u102 102) u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2964 121),Z6466,(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨Z3967,(R Z7198 u80 80),Z3967,Z3967⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4107 u117 117),(R Z7267 u104 104),(R u65 Z22 65)⟩,⟨(R (R (R (R u20 Z996 20) u24 24) u28 28) u52 52),(R Z5225 u93 93),(R (R (R (R u20 Z996 20) u24 24) u28 28) u52 52),(R (R (R (R u20 Z996 20) u24 24) u28 28) u52 52)⟩,⟨(R Z2131 u107 107),Z5777,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u121 Z3059 121),(R Z6560 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4402 u93 93),Z7497,(R u7 Z316 7)⟩,⟨Z1341,Z5446,Z1341,Z1341⟩,⟨Z2297,(R Z6004 u68 68),Z2297,Z2297⟩,⟨Z3384,(R (R Z6759 u68 68) u104 104),Z3384,Z3384⟩⟩,⟨⟨(R u76 Z575 76),Z4566,(R Z7734 u28 28),(R u76 Z575 76)⟩,⟨Z1588,(R Z5546 u93 93),Z1588,Z1588⟩,⟨Z2472,Z6178,Z2472,Z2472⟩,⟨Z3609,Z6892,Z3609,Z3609⟩⟩,⟨⟨(R u71 Z748 71),(R Z4967 u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1816 u107 107),Z5665,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2732,Z6354,Z2732,Z2732⟩,⟨Z3806,(R Z7035 u119 119),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4229,(R Z7322 u28 28),(R u1 Z39 1)⟩,⟨Z1095,Z5248,Z1095,Z1095⟩,⟨Z2171,(R Z5828 u117 117),Z2171,Z2171⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z6626 u119 119),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u71 Z333 71),Z4431,Z7546,(R u71 Z333 71)⟩,⟨Z1375,Z5468,Z1375,Z1375⟩,⟨Z2344,Z6040,Z2344,Z2344⟩,⟨Z3443,(R (R Z6801 u68 68) u104 104),Z3443,Z3443⟩⟩,⟨⟨Z620,Z4650,(R (R Z7758 u28 28) u119 119),Z620⟩,⟨(R u88 Z1637 88),(R Z5576 u93 93),(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u121 Z2542 121),(R Z6214 u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3653,Z6923,Z3653,Z3653⟩⟩,⟨⟨(R u1 Z825 1),Z4992,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u116 Z1847 116),Z5693,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R Z2849 u56 56),Z6390,(R Z2849 u56 56),(R Z2849 u56 56)⟩,⟨Z3860,(R Z7074 u80 80),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4330,Z7385,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1143 7),Z5269,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u43 Z2202 43),(R Z5858 u117 117),(R u43 Z2202 43),(R u43 Z2202 43)⟩,⟨(R Z3234 u64 64),(R Z6678 u104 104),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u1 Z402 1),Z4486,(R Z7589 u28 28),(R u1 Z402 1)⟩,⟨(R u76 Z1430 76),Z5501,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u126 Z2390 126),(R Z6082 u104 104),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3503,(R (R (R Z6843 u28 28) u68 68) u104 104),Z3503,Z3503⟩⟩,⟨⟨Z663,Z4690,(R Z7798 u104 104),Z663⟩,⟨(R u65 Z1700 65),(R (R Z5600 u38 38) u102 102),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2602 116),Z6258,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3715,(R Z6942 u80 80),Z3715,Z3715⟩⟩,⟨⟨(R u26 (R u20 Z875 20) 26),Z5016,(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨(R u7 Z1981 7),(R (R Z5725 u38 38) u102 102),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2952 121),(R Z6432 u104 104),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z3882,Z7145,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4362,(R Z7454 u80 80),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u88 (R Z1229 u84 84) 88),(R Z5308 u117 117),(R u88 (R Z1229 u84 84) 88),(R u88 (R Z1229 u84 84) 88)⟩,⟨Z2253,(R Z5968 u68 68),Z2253,Z2253⟩,⟨Z3327,(R Z6732 u68 68),Z3327,Z3327⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z4527 u38 38) u102 102),(R Z7617 u119 119),(R u76 Z467 76)⟩,⟨Z1555,(R Z5525 u93 93),Z1555,Z1555⟩,⟨Z2441,(R Z6132 u28 28),Z2441,Z2441⟩,⟨Z3564,(R Z6866 u68 68),Z3564,Z3564⟩⟩,⟨⟨(R Z704 u80 80),(R (R Z4926 u38 38) u102 102),Z7837,(R Z704 u80 80)⟩,⟨(R Z1760 u102 102),Z5631,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R Z2665 u119 119),(R (R Z6310 u28 28) u80 80),(R Z2665 u119 119),(R Z2665 u119 119)⟩,⟨Z3762,(R Z6981 u119 119),Z3762,Z3762⟩⟩,⟨⟨(R u20 Z922 20),(R Z5047 u117 117),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R Z2052 u38 38),(R (R Z5745 u38 38) u102 102),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z3018,(R Z6476 u104 104),Z3018,Z3018⟩,⟨Z4063,Z7208,Z4063,Z4063⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4078 u38 38) u102 102),(R Z7222 u104 104),(R u1 Z5 1)⟩,⟨Z935,Z5210,Z935,Z935⟩,⟨Z2083,Z5762,Z2083,Z2083⟩,⟨(R u57 Z3029 57),(R Z6534 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z284,(R Z4374 u93 93),(R (R Z7463 u80 80) u104 104),Z284⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z5423 u93 93),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2280,(R Z5978 u68 68),Z2280,Z2280⟩,⟨Z3351,(R Z6739 u68 68),Z3351,Z3351⟩⟩,⟨⟨Z484,(R (R Z4535 u38 38) u102 102),(R Z7645 u28 28),Z484⟩,⟨Z1562,(R Z5531 u93 93),Z1562,Z1562⟩,⟨Z2451,Z6144,Z2451,Z2451⟩,⟨Z3572,(R (R (R Z6877 u68 68) u104 104) u119 119),Z3572,Z3572⟩⟩,⟨⟨(R u7 Z714 7),Z4935,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1765,Z5645,Z1765,Z1765⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z6320 u80 80),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3778,Z7009,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4120,(R Z7294 u80 80),(R u65 Z28 65)⟩,⟨Z1046,(R Z5233 u93 93),Z1046,Z1046⟩,⟨Z2147,(R Z5784 u117 117),Z2147,Z2147⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6580,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4414 u93 93),(R Z7522 u28 28),(R u71 Z321 71)⟩,⟨Z1359,(R (R Z5454 u38 38) u102 102),Z1359,Z1359⟩,⟨Z2318,(R Z6014 u68 68),Z2318,Z2318⟩,⟨Z3412,(R (R Z6769 u28 28) u68 68),Z3412,Z3412⟩⟩,⟨⟨(R (R u76 (R Z594 u68 68) 76) u80 80),Z4587,(R Z7741 u28 28),(R (R u76 (R Z594 u68 68) 76) u80 80)⟩,⟨(R Z1601 u93 93),(R Z5560 u93 93),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R (R (R Z2504 u80 80) u104 104) u128 128),Z6186,(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R (R Z2504 u80 80) u104 104) u128 128)⟩,⟨Z3616,Z6897,Z3616,Z3616⟩⟩,⟨⟨Z774,(R Z4977 u93 93),Z774,Z774⟩,⟨Z1822,Z5671,Z1822,Z1822⟩,⟨Z2744,Z6366,Z2744,Z2744⟩,⟨Z3824,(R Z7058 u28 28),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4240 u117 117),(R Z7338 u104 104),(R u1 Z44 1)⟩,⟨(R u88 Z1103 88),(R Z5254 u117 117),(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨Z2183,Z5838,Z2183,Z2183⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z6639,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),Z4447,Z7553,(R u7 Z339 7)⟩,⟨Z1381,(R Z5484 u117 117),Z1381,Z1381⟩,⟨(R u62 Z2351 62),Z6050,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3454,(R Z6811 u68 68),Z3454,Z3454⟩⟩,⟨⟨Z632,(R Z4659 u117 117),(R (R Z7765 u28 28) u119 119),Z632⟩,⟨(R u1 Z1666 1),(R (R Z5583 u93 93) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2566,(R Z6232 u119 119),Z2566,Z2566⟩,⟨Z3665,Z6928,Z3665,Z3665⟩⟩,⟨⟨(R u65 Z847 65),Z5000,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1885,Z5701,Z1885,Z1885⟩,⟨(R u57 Z2941 57),Z6404,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3866,Z7088,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4340,(R Z7411 u80 80),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u88 (R u71 Z1158 71) 88),Z5275,(R u88 (R u71 Z1158 71) 88),(R u88 (R u71 Z1158 71) 88)⟩,⟨(R u43 Z2209 43),(R Z5871 u117 117),(R u43 Z2209 43),(R u43 Z2209 43)⟩,⟨(R Z3260 u128 128),(R Z6708 u119 119),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u65 Z428 65),Z4506,(R Z7594 u28 28),(R u65 Z428 65)⟩,⟨Z1464,(R (R (R Z5510 u38 38) u93 93) u102 102),Z1464,Z1464⟩,⟨(R u43 Z2406 43),(R Z6100 u119 119),(R u43 Z2406 43),(R u43 Z2406 43)⟩,⟨Z3517,(R Z6849 u68 68),Z3517,Z3517⟩⟩,⟨⟨Z683,Z4707,(R Z7809 u104 104),Z683⟩,⟨Z1712,(R (R Z5606 u38 38) u102 102),Z1712,Z1712⟩,⟨Z2630,(R Z6276 u104 104),Z2630,Z2630⟩,⟨Z3733,(R Z6961 u28 28),Z3733,Z3733⟩⟩,⟨⟨(R u26 Z882 26),Z5030,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u7 Z1992 7),(R (R Z5731 u38 38) u102 102),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2957 121),(R Z6446 u119 119),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z3899,Z7155,Z3899,Z3899⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4083,(R Z7250 u28 28),(R u1 Z15 1)⟩,⟨(R Z966 u84 84),Z5216,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u57 (R u43 Z2097 43) 57),Z5767,(R u57 (R u43 Z2097 43) 57),(R u57 (R u43 Z2097 43) 57)⟩,⟨(R u57 Z3033 57),(R Z6544 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z295 u102 102),(R (R (R Z4380 u38 38) u93 93) u102 102),(R Z7471 u80 80),(R Z295 u102 102)⟩,⟨(R u121 Z1277 121),(R Z5430 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u76 Z2284 76),(R (R Z5990 u28 28) u68 68),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3359,(R Z6744 u68 68),Z3359,Z3359⟩⟩,⟨⟨(R u43 Z509 43),(R (R Z4548 u38 38) u102 102),(R Z7659 u119 119),(R u43 Z509 43)⟩,⟨Z1569,(R (R (R Z5536 u38 38) u93 93) u102 102),Z1569,Z1569⟩,⟨Z2455,(R Z6152 u104 104),Z2455,Z2455⟩,⟨Z3579,Z6884,Z3579,Z3579⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4955 u38 38) u102 102),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u43 Z1773 43),(R (R Z5655 u38 38) u102 102),(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨(R u116 (R Z2716 u84 84) 116),(R (R Z6332 u80 80) u104 104),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3784,Z7018,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4206,(R Z7299 u80 80),(R u65 Z32 65)⟩,⟨(R Z1072 u117 117),Z5239,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z2159 u58 58),Z5818,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u116 Z3117 116),Z6592,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4419 u93 93),(R (R Z7526 u28 28) u104 104),(R u71 Z326 71)⟩,⟨(R Z1365 u28 28),(R (R Z5459 u38 38) u102 102),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2323,(R Z6020 u68 68),Z2323,Z2323⟩,⟨Z3422,(R (R (R Z6783 u28 28) u68 68) u80 80),Z3422,Z3422⟩⟩,⟨⟨(R (R u76 (R Z598 u68 68) 76) u80 80),Z4630,(R Z7748 u28 28),(R (R u76 (R Z598 u68 68) 76) u80 80)⟩,⟨(R Z1605 u93 93),(R Z5565 u93 93),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u57 Z2509 57),Z6198,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3633,(R Z6907 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R Z781 u12 12),Z4981,(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1829,(R Z5683 u117 117),Z1829,Z1829⟩,⟨(R u62 Z2790 62),Z6376,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3835,(R Z7063 u104 104),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4314 u93 93),(R Z7358 u28 28),(R u65 Z68 65)⟩,⟨(R u88 Z1113 88),(R (R Z5260 u38 38) u102 102),(R u88 Z1113 88),(R u88 Z1113 88)⟩,⟨Z2188,(R Z5843 u117 117),Z2188,Z2188⟩,⟨(R u126 Z3206 126),(R Z6654 u104 104),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z387,Z4466,(R Z7568 u28 28),Z387⟩,⟨Z1389,Z5489,Z1389,Z1389⟩,⟨(R u62 Z2364 62),(R Z6064 u28 28),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3469,(R Z6820 u68 68),Z3469,Z3469⟩⟩,⟨⟨(R Z650 u93 93),Z4670,Z7778,(R Z650 u93 93)⟩,⟨(R u1 Z1677 1),Z5590,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R (R Z2581 u52 52) u58 58),Z6240,(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,⟨Z3691,(R Z6933 u80 80),Z3691,Z3691⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5006 u38 38) u102 102),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1895 u38 38),(R (R Z5709 u38 38) u102 102),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u57 Z2945 57),Z6416,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3875,Z7100,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4346,(R Z7419 u80 80),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1169 71),Z5296,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2242,(R Z5956 u68 68),Z2242,Z2242⟩,⟨Z3319,(R (R Z6716 u68 68) u80 80),Z3319,Z3319⟩⟩,⟨⟨Z440,(R (R Z4514 u38 38) u102 102),Z7602,Z440⟩,⟨(R Z1472 u30 30),(R Z5515 u93 93),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2415,(R Z6112 u80 80),Z2415,Z2415⟩,⟨Z3524,(R (R Z6858 u68 68) u104 104),Z3524,Z3524⟩⟩,⟨⟨Z695,(R Z4716 u117 117),(R Z7822 u119 119),Z695⟩,⟨(R Z1734 u38 38),Z5612,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2637 u52 52),(R Z6292 u119 119),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3741,Z6968,Z3741,Z3741⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5035,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1997 7),(R (R Z5736 u38 38) u102 102),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2961 121),Z6460,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R (R Z3931 u38 38) u102 102),(R Z7178 u28 28),(R (R Z3931 u38 38) u102 102),(R (R Z3931 u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4095,Z7261,(R u65 Z19 65)⟩,⟨(R u20 Z973 20),Z5221,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u121 Z2119 121),Z5773,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3048 121),(R (R Z6552 u28 28) u104 104),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4391 u93 93),Z7489,(R u7 Z304 7)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z5442,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R u76 Z2288 76),(R Z5998 u68 68),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3376,(R Z6752 u68 68),Z3376,Z3376⟩⟩,⟨⟨(R u76 Z522 76),Z4560,Z7682,(R u76 Z522 76)⟩,⟨Z1579,(R (R (R Z5541 u38 38) u93 93) u102 102),Z1579,Z1579⟩,⟨Z2461,Z6172,Z2461,Z2461⟩,⟨Z3594,Z6888,Z3594,Z3594⟩⟩,⟨⟨(R u71 Z742 71),Z4964,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1813 u107 107),(R (R (R Z5659 u38 38) u102 102) u117 117),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2726,(R (R Z6348 u80 80) u119 119),Z2726,Z2726⟩,⟨Z3801,(R Z7026 u119 119),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4224,Z7308,(R u1 Z36 1)⟩,⟨Z1076,(R Z5243 u117 117),Z1076,Z1076⟩,⟨Z2164,(R Z5824 u117 117),Z2164,Z2164⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6610 u104 104),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4427 u38 38) u102 102),Z7532,(R u71 Z330 71)⟩,⟨Z1372,Z5465,Z1372,Z1372⟩,⟨Z2336,Z6032,Z2336,Z2336⟩,⟨Z3428,(R (R Z6790 u68 68) u80 80),Z3428,Z3428⟩⟩,⟨⟨Z609,Z4646,(R (R Z7753 u28 28) u119 119),Z609⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R Z5571 u93 93),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2522 57),Z6206,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3645,Z6919,Z3645,Z3645⟩⟩,⟨⟨(R u1 Z814 1),Z4989,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1839 u52 52),(R Z5689 u117 117),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2839,(R Z6384 u104 104),Z2839,Z2839⟩,⟨Z3854,(R Z7070 u80 80),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z4322,Z7367,(R Z87 u68 68)⟩,⟨(R Z1127 u118 118),(R (R (R Z5264 u38 38) u102 102) u117 117),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u43 Z2196 43),(R Z5849 u117 117),(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨Z3231,(R Z6674 u104 104),Z3231,Z3231⟩⟩,⟨⟨(R u1 Z396 1),Z4474,(R Z7573 u104 104),(R u1 Z396 1)⟩,⟨Z1393,Z5494,Z1393,Z1393⟩,⟨(R u126 Z2380 126),Z6074,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3475,(R (R Z6839 u28 28) u68 68),Z3475,Z3475⟩⟩,⟨⟨Z654,(R Z4678 u117 117),Z7791,Z654⟩,⟨(R u65 Z1694 65),(R Z5594 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2586 u52 52) u58 58),Z6248,(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,⟨Z3708,(R Z6938 u80 80),Z3708,Z3708⟩⟩,⟨⟨(R u26 (R u20 Z866 20) 26),(R (R Z5011 u38 38) u102 102),(R u26 (R u20 Z866 20) 26),(R u26 (R u20 Z866 20) 26)⟩,⟨(R (R Z1922 u102 102) u117 117),(R (R (R Z5713 u38 38) u102 102) u117 117),(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨(R u121 Z2949 121),Z6426,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z3879,(R Z7130 u28 28),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4354 u117 117),(R (R Z7444 u28 28) u80 80),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u120 (R u88 Z1223 88) 120),Z5302,(R u120 (R u88 Z1223 88) 120),(R u120 (R u88 Z1223 88) 120)⟩,⟨(R u43 Z2247 43),(R Z5963 u68 68),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3323,(R Z6724 u68 68),Z3323,Z3323⟩⟩,⟨⟨(R u26 Z459 26),(R (R Z4523 u38 38) u102 102),(R Z7613 u104 104),(R u26 Z459 26)⟩,⟨(R (R Z1547 u90 90) u93 93),(R (R (R Z5521 u38 38) u93 93) u102 102),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨Z2431,Z6120,Z2431,Z2431⟩,⟨Z3533,(R Z6863 u68 68),Z3533,Z3533⟩⟩,⟨⟨(R Z701 u80 80),Z4730,Z7827,(R Z701 u80 80)⟩,⟨Z1752,Z5627,Z1752,Z1752⟩,⟨(R u116 Z2647 116),(R Z6300 u80 80),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3758,Z6976,Z3758,Z3758⟩⟩,⟨⟨Z917,Z5042,Z917,Z917⟩,⟨(R (R Z2024 u104 104) u119 119),(R (R Z5741 u38 38) u102 102),(R (R Z2024 u104 104) u119 119),(R (R Z2024 u104 104) u119 119)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6468,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨Z4055,(R Z7199 u80 80),Z4055,Z4055⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4108 u117 117),(R Z7273 u104 104),(R u65 Z23 65)⟩,⟨Z1027,(R Z5227 u93 93),Z1027,Z1027⟩,⟨Z2136,Z5778,Z2136,Z2136⟩,⟨(R Z3069 u107 107),(R (R Z6566 u28 28) u119 119),(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4404 u93 93),Z7498,(R u7 Z317 7)⟩,⟨Z1352,Z5447,Z1352,Z1352⟩,⟨Z2299,(R Z6006 u68 68),Z2299,Z2299⟩,⟨Z3385,(R Z6760 u68 68),Z3385,Z3385⟩⟩,⟨⟨(R u76 Z576 76),Z4567,(R Z7735 u28 28),(R u76 Z576 76)⟩,⟨Z1589,(R (R Z5547 u93 93) u117 117),Z1589,Z1589⟩,⟨(R Z2475 u64 64),Z6180,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3610,Z6893,Z3610,Z3610⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4968 u38 38) u93 93) u102 102),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1817 u107 107),Z5666,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2735,Z6356,Z2735,Z2735⟩,⟨Z3809,Z7037,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4230,Z7329,(R u1 Z40 1)⟩,⟨(R (R Z1097 u24 24) u30 30),Z5250,(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨Z2173,Z5831,Z2173,Z2173⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6628 u119 119),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z334,Z4438,(R Z7547 u104 104),Z334⟩,⟨Z1376,(R Z5469 u117 117),Z1376,Z1376⟩,⟨Z2345,(R Z6042 u80 80),Z2345,Z2345⟩,⟨Z3445,(R Z6802 u68 68),Z3445,Z3445⟩⟩,⟨⟨Z621,Z4651,(R (R Z7759 u28 28) u104 104),Z621⟩,⟨(R u88 Z1643 88),(R (R Z5577 u93 93) u117 117),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u121 Z2547 121),(R Z6216 u104 104),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3656,Z6924,Z3656,Z3656⟩⟩,⟨⟨(R u1 Z827 1),Z4994,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u116 Z1852 116),(R Z5694 u117 117),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R Z2850 u56 56),Z6392,(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3861,(R Z7075 u80 80),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4331,Z7392,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1145 7),Z5270,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u43 Z2204 43),(R Z5859 u117 117),(R u43 Z2204 43),(R u43 Z2204 43)⟩,⟨(R Z3235 u64 64),(R Z6680 u104 104),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u65 Z415 65),Z4488,(R Z7590 u28 28),(R u65 Z415 65)⟩,⟨(R u76 Z1439 76),Z5502,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u126 Z2393 126),(R Z6084 u104 104),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3505,(R (R Z6844 u28 28) u68 68),Z3505,Z3505⟩⟩,⟨⟨Z665,Z4691,Z7799,Z665⟩,⟨(R u65 Z1701 65),(R (R Z5601 u38 38) u102 102),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2611 u118 118),Z6260,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3716,Z6947,Z3716,Z3716⟩⟩,⟨⟨(R u20 Z876 20),(R Z5017 u117 117),(R u20 Z876 20),(R u20 Z876 20)⟩,⟨(R u7 Z1984 7),(R (R Z5726 u38 38) u102 102),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2953 121),Z6434,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z3883,(R Z7147 u104 104),Z3883,Z3883⟩⟩⟩,⟨⟨⟨Z247,Z4366,(R (R Z7456 u80 80) u104 104),Z247⟩,⟨Z1235,(R Z5309 u117 117),Z1235,Z1235⟩,⟨Z2254,(R (R Z5970 u68 68) u80 80),Z2254,Z2254⟩,⟨Z3328,(R (R Z6733 u68 68) u80 80),Z3328,Z3328⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z4528 u38 38) u102 102),(R Z7623 u104 104),(R u76 Z470 76)⟩,⟨Z1557,(R Z5526 u93 93),Z1557,Z1557⟩,⟨Z2443,Z6134,Z2443,Z2443⟩,⟨Z3566,(R (R Z6868 u68 68) u119 119),Z3566,Z3566⟩⟩,⟨⟨Z705,Z4927,(R Z7843 u104 104),Z705⟩,⟨(R Z1761 u102 102),Z5632,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u120 (R u116 Z2693 116) 120),(R (R Z6312 u28 28) u80 80),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3763,(R Z6992 u28 28),Z3763,Z3763⟩⟩,⟨⟨(R u20 Z924 20),Z5050,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R (R Z2053 u38 38) u56 56),(R (R Z5746 u38 38) u102 102),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u57 Z3019 57),Z6478,(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨Z4064,(R Z7210 u104 104),Z4064,Z4064⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4079 u38 38) u102 102),Z7223,(R u1 Z6 1)⟩,⟨Z943,(R (R Z5211 u38 38) u102 102),Z943,Z943⟩,⟨(R u57 (R u43 Z2086 43) 57),Z5763,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨(R u57 (R u43 Z3030 43) 57),(R Z6536 u28 28),(R u57 (R u43 Z3030 43) 57),(R u57 (R u43 Z3030 43) 57)⟩⟩,⟨⟨Z287,(R Z4375 u93 93),(R Z7468 u80 80),Z287⟩,⟨(R u57 Z1248 57),(R Z5424 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u76 Z2281 76),(R Z5980 u68 68),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3352,(R Z6740 u68 68),Z3352,Z3352⟩⟩,⟨⟨(R Z491 u90 90),(R (R (R Z4540 u38 38) u102 102) u117 117),(R Z7646 u28 28),(R Z491 u90 90)⟩,⟨Z1563,(R (R (R Z5532 u38 38) u93 93) u102 102),Z1563,Z1563⟩,⟨(R Z2452 u107 107),Z6146,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3574,(R Z6878 u68 68),Z3574,Z3574⟩⟩,⟨⟨(R u7 Z716 7),(R Z4952 u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u43 Z1767 43),(R Z5648 u117 117),(R u43 Z1767 43),(R u43 Z1767 43)⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z6324 u80 80),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3780,(R Z7011 u104 104),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4195,(R Z7295 u80 80),(R u65 Z29 65)⟩,⟨Z1047,(R Z5234 u93 93),Z1047,Z1047⟩,⟨Z2151,(R Z5785 u117 117),Z2151,Z2151⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z6582 u104 104),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4415 u93 93),(R Z7523 u28 28),(R u71 Z322 71)⟩,⟨Z1360,(R (R Z5456 u38 38) u102 102),Z1360,Z1360⟩,⟨Z2319,(R Z6015 u68 68),Z2319,Z2319⟩,⟨Z3413,(R (R Z6774 u68 68) u104 104),Z3413,Z3413⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),Z4623,(R (R Z7743 u28 28) u104 104),(R (R u76 Z595 76) u80 80)⟩,⟨(R Z1602 u93 93),(R Z5561 u93 93),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),Z6188,(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩,⟨Z3618,Z6898,Z3618,Z3618⟩⟩,⟨⟨Z778,(R Z4978 u93 93),Z778,Z778⟩,⟨Z1823,Z5680,Z1823,Z1823⟩,⟨Z2745,Z6368,Z2745,Z2745⟩,⟨Z3825,Z7059,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4250,Z7340,(R u1 Z45 1)⟩,⟨(R u88 Z1104 88),Z5256,(R u88 Z1104 88),(R u88 Z1104 88)⟩,⟨Z2185,(R Z5839 u117 117),Z2185,Z2185⟩,⟨(R u126 Z3198 126),Z6644,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4455 u117 117),(R Z7557 u104 104),(R u7 Z341 7)⟩,⟨Z1384,Z5486,Z1384,Z1384⟩,⟨(R u62 Z2354 62),Z6052,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3456,(R (R Z6813 u68 68) u104 104),Z3456,Z3456⟩⟩,⟨⟨(R Z646 u93 93),(R Z4660 u117 117),Z7769,(R Z646 u93 93)⟩,⟨(R u1 Z1668 1),(R Z5586 u93 93),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2567,(R Z6234 u80 80),Z2567,Z2567⟩,⟨Z3668,Z6929,Z3668,Z3668⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5002 u38 38) u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1888,(R Z5703 u117 117),Z1888,Z1888⟩,⟨(R u57 Z2942 57),(R Z6410 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z3868,(R Z7090 u104 104),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4342,(R (R Z7413 u28 28) u80 80),(R u20 Z160 20)⟩,⟨(R u88 (R u71 Z1161 71) 88),Z5276,(R u88 (R u71 Z1161 71) 88),(R u88 (R u71 Z1161 71) 88)⟩,⟨(R u43 Z2210 43),Z5899,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R (R Z3261 u119 119) u128 128),(R Z6713 u68 68),(R (R Z3261 u119 119) u128 128),(R (R Z3261 u119 119) u128 128)⟩⟩,⟨⟨(R u65 Z430 65),Z4508,(R (R Z7596 u28 28) u119 119),(R u65 Z430 65)⟩,⟨(R Z1469 u30 30),(R Z5511 u93 93),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u43 Z2407 43),Z6104,(R u43 Z2407 43),(R u43 Z2407 43)⟩,⟨Z3519,(R (R Z6851 u68 68) u104 104),Z3519,Z3519⟩⟩,⟨⟨Z684,(R Z4713 u117 117),Z7812,Z684⟩,⟨Z1714,(R (R Z5607 u38 38) u102 102),Z1714,Z1714⟩,⟨Z2632,Z6278,Z2632,Z2632⟩,⟨Z3735,Z6962,Z3735,Z3735⟩⟩,⟨⟨Z897,Z5031,Z897,Z897⟩,⟨(R u7 Z1993 7),(R (R Z5732 u38 38) u102 102),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2958 121),(R Z6448 u119 119),(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨Z3915,Z7160,Z3915,Z3915⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4084,(R Z7253 u28 28),(R u1 Z16 1)⟩,⟨(R Z967 u84 84),Z5217,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u57 (R u43 Z2099 43) 57),Z5768,(R u57 (R u43 Z2099 43) 57),(R u57 (R u43 Z2099 43) 57)⟩,⟨(R u57 (R u43 Z3034 43) 57),(R Z6546 u28 28),(R u57 (R u43 Z3034 43) 57),(R u57 (R u43 Z3034 43) 57)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4382 u93 93),(R (R Z7473 u80 80) u119 119),(R Z296 u102 102)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5432 u38 38) u102 102),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2285,(R (R Z5992 u28 28) u68 68),Z2285,Z2285⟩,⟨Z3372,(R Z6745 u68 68),Z3372,Z3372⟩⟩,⟨⟨(R u43 Z512 43),(R (R Z4550 u38 38) u102 102),(R Z7668 u104 104),(R u43 Z512 43)⟩,⟨Z1574,(R (R (R Z5537 u38 38) u93 93) u102 102),Z1574,Z1574⟩,⟨Z2456,Z6160,Z2456,Z2456⟩,⟨Z3589,Z6885,Z3589,Z3589⟩⟩,⟨⟨(R u7 Z723 7),Z4958,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u43 Z1779 43),(R (R Z5656 u38 38) u102 102),(R u43 Z1779 43),(R u43 Z1779 43)⟩,⟨Z2720,(R Z6335 u80 80),Z2720,Z2720⟩,⟨Z3786,Z7019,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4210 u38 38) u102 102),(R Z7300 u80 80),(R u65 Z33 65)⟩,⟨(R (R Z1073 u93 93) u117 117),Z5240,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R Z2160 u58 58),(R Z5819 u117 117),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R Z3120 u128 128),(R Z6600 u119 119),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u71 Z327 71),Z4422,(R Z7527 u28 28),(R u71 Z327 71)⟩,⟨Z1368,(R (R (R Z5460 u38 38) u102 102) u117 117),Z1368,Z1368⟩,⟨Z2325,(R (R Z6026 u68 68) u119 119),Z2325,Z2325⟩,⟨Z3424,(R (R Z6785 u68 68) u80 80),Z3424,Z3424⟩⟩,⟨⟨Z599,(R Z4636 u117 117),(R (R Z7749 u28 28) u104 104),Z599⟩,⟨Z1606,(R Z5567 u93 93),Z1606,Z1606⟩,⟨(R u57 Z2512 57),Z6200,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3641,Z6910,Z3641,Z3641⟩⟩,⟨⟨Z782,Z4985,Z782,Z782⟩,⟨Z1831,Z5686,Z1831,Z1831⟩,⟨Z2836,Z6378,Z2836,Z2836⟩,⟨Z3837,Z7064,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4315 u93 93),(R Z7359 u28 28),(R u65 Z69 65)⟩,⟨(R u88 Z1114 88),(R (R Z5261 u38 38) u102 102),(R u88 Z1114 88),(R u88 Z1114 88)⟩,⟨(R u43 Z2191 43),Z5845,(R u43 Z2191 43),(R u43 Z2191 43)⟩,⟨(R u126 Z3209 126),(R Z6656 u104 104),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4467,Z7569,(R u1 Z389 1)⟩,⟨Z1390,(R Z5490 u117 117),Z1390,Z1390⟩,⟨(R u62 Z2367 62),Z6068,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3470,(R Z6821 u68 68),Z3470,Z3470⟩⟩,⟨⟨(R Z651 u93 93),Z4671,Z7779,(R Z651 u93 93)⟩,⟨(R u1 Z1678 1),Z5591,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R (R Z2582 u52 52) u58 58),Z6242,(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,⟨Z3694,(R Z6934 u80 80),Z3694,Z3694⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5007 u38 38) u102 102),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1897,(R (R Z5710 u38 38) u102 102),Z1897,Z1897⟩,⟨(R u57 Z2946 57),Z6418,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z3876,(R Z7102 u104 104),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4347,(R Z7420 u80 80),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1172 71),Z5297,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u43 Z2243 43),(R Z5958 u68 68),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3320,(R Z6719 u68 68),Z3320,Z3320⟩⟩,⟨⟨(R u26 Z446 26),(R (R Z4515 u38 38) u102 102),Z7605,(R u26 Z446 26)⟩,⟨(R u126 Z1541 126),(R Z5516 u93 93),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2425,Z6114,Z2425,Z2425⟩,⟨Z3525,(R Z6859 u68 68),Z3525,Z3525⟩⟩,⟨⟨Z696,(R Z4718 u117 117),(R Z7823 u104 104),Z696⟩,⟨(R Z1735 u38 38),Z5615,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2638 u52 52),(R Z6294 u80 80),(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3742,(R Z6972 u28 28),Z3742,Z3742⟩⟩,⟨⟨(R Z913 u84 84),Z5036,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u71 Z2016 71),(R (R Z5737 u38 38) u102 102),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2962 121),Z6462,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨Z3947,(R Z7189 u80 80),Z3947,Z3947⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4099,Z7262,(R u65 Z20 65)⟩,⟨(R (R (R (R u20 Z992 20) u24 24) u28 28) u52 52),(R Z5223 u93 93),(R (R (R (R u20 Z992 20) u24 24) u28 28) u52 52),(R (R (R (R u20 Z992 20) u24 24) u28 28) u52 52)⟩,⟨(R u121 Z2126 121),Z5774,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3055 121),(R Z6554 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4398 u93 93),(R Z7491 u28 28),(R u7 Z314 7)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R Z5443 u38 38) u102 102),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R Z2289 u107 107),(R Z6002 u68 68),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3380,(R Z6756 u68 68),Z3380,Z3380⟩⟩,⟨⟨(R u76 Z525 76),Z4562,(R Z7684 u119 119),(R u76 Z525 76)⟩,⟨Z1585,(R Z5543 u93 93),Z1585,Z1585⟩,⟨Z2463,(R Z6174 u80 80),Z2463,Z2463⟩,⟨Z3595,Z6889,Z3595,Z3595⟩⟩,⟨⟨(R u71 Z745 71),Z4965,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1814,(R (R Z5661 u38 38) u102 102),Z1814,Z1814⟩,⟨Z2729,Z6350,Z2729,Z2729⟩,⟨Z3803,Z7031,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4227,Z7316,(R u1 Z37 1)⟩,⟨Z1082,Z5245,Z1082,Z1082⟩,⟨Z2166,Z5826,Z2166,Z2166⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6614,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4428 u38 38) u102 102),Z7535,(R u71 Z331 71)⟩,⟨Z1373,Z5466,Z1373,Z1373⟩,⟨Z2339,Z6034,Z2339,Z2339⟩,⟨Z3430,(R (R Z6796 u28 28) u68 68),Z3430,Z3430⟩⟩,⟨⟨Z615,Z4647,(R (R Z7754 u28 28) u104 104),Z615⟩,⟨Z1633,(R Z5572 u93 93),Z1633,Z1633⟩,⟨(R u121 Z2535 121),Z6208,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3647,Z6920,Z3647,Z3647⟩⟩,⟨⟨(R u1 Z817 1),Z4990,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1842 u52 52),Z5691,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨Z2842,Z6386,Z2842,Z2842⟩,⟨Z3858,(R (R Z7072 u28 28) u80 80),Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4326 u38 38) u102 102),Z7370,Z88⟩,⟨Z1129,(R (R Z5266 u38 38) u102 102),Z1129,Z1129⟩,⟨(R u43 Z2198 43),Z5852,(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨(R Z3232 u64 64),(R Z6675 u104 104),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u1 Z398 1),Z4475,(R Z7577 u119 119),(R u1 Z398 1)⟩,⟨(R u76 Z1426 76),(R Z5495 u117 117),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u126 Z2384 126),Z6076,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3498,(R (R Z6840 u28 28) u68 68),Z3498,Z3498⟩⟩,⟨⟨Z656,Z4686,(R Z7793 u119 119),Z656⟩,⟨(R u65 Z1695 65),Z5596,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2589 116),(R Z6254 u28 28),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3710,(R Z6939 u80 80),Z3710,Z3710⟩⟩,⟨⟨(R u26 Z869 26),Z5013,(R u26 Z869 26),(R u26 Z869 26)⟩,⟨(R Z1923 u117 117),(R (R Z5715 u38 38) u102 102),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2950 121),Z6428,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨Z3880,(R (R Z7132 u28 28) u104 104),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4355 u117 117),(R (R Z7445 u28 28) u80 80),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u120 (R u88 Z1224 88) 120),Z5305,(R u120 (R u88 Z1224 88) 120),(R u120 (R u88 Z1224 88) 120)⟩,⟨(R u43 Z2248 43),(R Z5964 u68 68),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3324,(R (R Z6726 u68 68) u104 104),Z3324,Z3324⟩⟩,⟨⟨(R u26 Z460 26),(R (R Z4524 u38 38) u102 102),Z7614,(R u26 Z460 26)⟩,⟨Z1553,(R Z5522 u93 93),Z1553,Z1553⟩,⟨Z2435,Z6122,Z2435,Z2435⟩,⟨Z3534,(R (R Z6864 u68 68) u104 104),Z3534,Z3534⟩⟩,⟨⟨(R Z702 u80 80),Z4732,(R Z7829 u119 119),(R Z702 u80 80)⟩,⟨Z1758,(R Z5628 u117 117),Z1758,Z1758⟩,⟨(R u116 Z2648 116),(R Z6302 u80 80),(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3759,Z6978,Z3759,Z3759⟩⟩,⟨⟨(R u20 Z919 20),(R Z5043 u117 117),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z2035,(R (R Z5742 u38 38) u102 102),Z2035,Z2035⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6472,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨Z4056,Z7202,Z4056,Z4056⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4114,Z7275,(R u65 Z25 65)⟩,⟨Z1032,(R Z5229 u93 93),Z1032,Z1032⟩,⟨Z2141,(R Z5779 u117 117),Z2141,Z2141⟩,⟨Z3071,(R (R Z6568 u28 28) u119 119),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4405 u93 93) u117 117),Z7503,(R u71 Z318 71)⟩,⟨Z1353,Z5448,Z1353,Z1353⟩,⟨Z2308,(R Z6008 u68 68),Z2308,Z2308⟩,⟨Z3386,(R Z6761 u68 68),Z3386,Z3386⟩⟩,⟨⟨(R u76 Z582 76),Z4570,(R Z7737 u28 28),(R u76 Z582 76)⟩,⟨Z1597,(R Z5549 u93 93),Z1597,Z1597⟩,⟨(R Z2477 u64 64),Z6182,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3613,Z6894,Z3613,Z3613⟩⟩,⟨⟨(R u71 Z751 71),(R Z4971 u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1818,Z5667,Z1818,Z1818⟩,⟨Z2738,(R Z6362 u28 28),Z2738,Z2738⟩,⟨Z3818,Z7054,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4231,(R Z7333 u28 28),(R u1 Z41 1)⟩,⟨(R (R Z1098 u24 24) u30 30),Z5251,(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨Z2175,(R Z5833 u117 117),Z2175,Z2175⟩,⟨(R u62 Z3181 62),Z6632,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 Z335 7),Z4439,Z7548,(R u7 Z335 7)⟩,⟨Z1377,Z5471,Z1377,Z1377⟩,⟨Z2346,(R Z6044 u80 80),Z2346,Z2346⟩,⟨Z3446,(R Z6803 u68 68),Z3446,Z3446⟩⟩,⟨⟨Z623,Z4654,(R (R Z7760 u28 28) u104 104),Z623⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5579 u93 93),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u121 Z2548 121),Z6218,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3658,Z6925,Z3658,Z3658⟩⟩,⟨⟨(R u65 Z840 65),Z4995,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u116 Z1858 116),Z5696,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u57 Z2938 57),(R Z6398 u119 119),(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3862,(R (R Z7077 u80 80) u104 104),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4332,(R Z7399 u80 80),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1146 7),Z5271,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u43 Z2206 43),(R Z5864 u117 117),(R u43 Z2206 43),(R u43 Z2206 43)⟩,⟨Z3256,(R (R Z6686 u104 104) u119 119),Z3256,Z3256⟩⟩,⟨⟨(R u65 Z418 65),Z4490,(R Z7591 u28 28),(R u65 Z418 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5504 u117 117),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2401,Z6086,Z2401,Z2401⟩,⟨Z3509,(R (R Z6845 u28 28) u68 68),Z3509,Z3509⟩⟩,⟨⟨Z667,Z4702,Z7800,Z667⟩,⟨(R u65 Z1703 65),(R (R Z5602 u38 38) u102 102),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2613,Z6264,Z2613,Z2613⟩,⟨Z3718,(R Z6949 u28 28),Z3718,Z3718⟩⟩,⟨⟨(R u20 Z877 20),Z5019,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u7 Z1986 7),(R (R Z5727 u38 38) u102 102),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2954 121),Z6436,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z3884,Z7149,Z3884,Z3884⟩⟩⟩,⟨⟨⟨Z268,Z4367,(R Z7457 u80 80),Z268⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5312,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2256,(R (R Z5972 u68 68) u80 80),Z2256,Z2256⟩,⟨Z3333,(R Z6734 u68 68),Z3333,Z3333⟩⟩,⟨⟨Z473,(R (R Z4530 u38 38) u102 102),Z7627,Z473⟩,⟨Z1558,(R Z5527 u93 93),Z1558,Z1558⟩,⟨(R Z2448 u107 107),Z6136,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3568,(R (R Z6869 u68 68) u104 104),Z3568,Z3568⟩⟩,⟨⟨(R u7 Z707 7),Z4931,(R (R Z7845 u104 104) u119 119),(R u7 Z707 7)⟩,⟨Z1762,Z5636,Z1762,Z1762⟩,⟨(R u116 Z2694 116),(R Z6314 u80 80),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3764,(R Z6997 u28 28),Z3764,Z3764⟩⟩,⟨⟨(R u20 Z926 20),(R Z5052 u117 117),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R (R Z2054 u38 38) u56 56),(R (R (R Z5748 u38 38) u102 102) u117 117),(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨(R u57 Z3020 57),Z6484,(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R Z4067 u93 93),Z7215,(R Z4067 u93 93),(R Z4067 u93 93)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4080 u38 38) u102 102),Z7224,(R u1 Z7 1)⟩,⟨Z958,Z5212,Z958,Z958⟩,⟨(R u57 Z2089 57),(R Z5764 u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3031 57),(R Z6538 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z290,(R (R (R Z4378 u38 38) u93 93) u102 102),(R (R Z7469 u80 80) u104 104),Z290⟩,⟨(R u57 Z1250 57),(R (R Z5427 u93 93) u117 117),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2282,(R Z5982 u68 68),Z2282,Z2282⟩,⟨Z3353,(R Z6741 u68 68),Z3353,Z3353⟩⟩,⟨⟨Z493,(R (R Z4546 u38 38) u102 102),(R (R Z7647 u28 28) u104 104),Z493⟩,⟨Z1566,(R (R (R Z5534 u38 38) u93 93) u102 102),Z1566,Z1566⟩,⟨(R Z2453 u107 107),Z6148,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3575,(R (R Z6880 u68 68) u119 119),Z3575,Z3575⟩⟩,⟨⟨(R u7 Z719 7),Z4953,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u43 Z1770 43),(R Z5649 u117 117),(R u43 Z1770 43),(R u43 Z1770 43)⟩,⟨(R u120 (R u116 Z2704 116) 120),(R Z6328 u80 80),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3782,Z7016,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4199 u93 93),(R (R Z7297 u28 28) u80 80),(R u65 Z30 65)⟩,⟨Z1049,(R (R Z5236 u38 38) u102 102),Z1049,Z1049⟩,⟨Z2154,Z5788,Z2154,Z2154⟩,⟨(R u116 Z3105 116),(R Z6584 u104 104),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4416 u93 93),(R Z7524 u28 28),(R u71 Z324 71)⟩,⟨(R Z1363 u28 28),(R (R Z5457 u38 38) u102 102),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2320,(R Z6016 u68 68),Z2320,Z2320⟩,⟨Z3415,(R Z6775 u68 68),Z3415,Z3415⟩⟩,⟨⟨(R u76 (R Z596 u68 68) 76),Z4624,(R Z7744 u28 28),(R u76 (R Z596 u68 68) 76)⟩,⟨(R Z1603 u93 93),(R (R Z5562 u93 93) u117 117),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R (R (R Z2506 u80 80) u104 104) u128 128),(R Z6194 u28 28),(R (R (R Z2506 u80 80) u104 104) u128 128),(R (R (R Z2506 u80 80) u104 104) u128 128)⟩,⟨Z3619,(R Z6900 u119 119),Z3619,Z3619⟩⟩,⟨⟨(R Z779 u12 12),Z4979,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1825,Z5681,Z1825,Z1825⟩,⟨(R u62 Z2777 62),Z6370,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3830,Z7060,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4251,(R Z7353 u28 28),(R u65 Z66 65)⟩,⟨(R u88 Z1105 88),Z5257,(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨Z2186,Z5841,Z2186,Z2186⟩,⟨(R u126 Z3199 126),(R Z6650 u119 119),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 Z343 7),Z4462,Z7561,(R u7 Z343 7)⟩,⟨Z1386,Z5487,Z1386,Z1386⟩,⟨(R u62 Z2358 62),Z6056,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3458,(R Z6814 u68 68),Z3458,Z3458⟩⟩,⟨⟨Z647,Z4666,(R Z7771 u104 104),Z647⟩,⟨(R u1 Z1672 1),(R (R Z5587 u38 38) u102 102),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2570,(R Z6236 u80 80),Z2570,Z2570⟩,⟨Z3689,(R Z6931 u119 119),Z3689,Z3689⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5004 u38 38) u102 102),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1893 u38 38),(R Z5704 u117 117),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u57 Z2943 57),(R Z6411 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨Z3873,Z7091,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4343,(R Z7416 u80 80),(R Z163 u12 12)⟩,⟨(R u88 (R u71 Z1163 71) 88),Z5292,(R u88 (R u71 Z1163 71) 88),(R u88 (R u71 Z1163 71) 88)⟩,⟨(R u43 Z2212 43),Z5939,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3317,(R Z6714 u68 68),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z431 65),Z4510,Z7598,(R u65 Z431 65)⟩,⟨(R Z1470 u30 30),(R Z5513 u93 93),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u43 Z2408 43),Z6108,(R u43 Z2408 43),(R u43 Z2408 43)⟩,⟨Z3521,(R Z6852 u68 68),Z3521,Z3521⟩⟩,⟨⟨Z686,(R Z4714 u117 117),(R Z7818 u104 104),Z686⟩,⟨Z1715,Z5610,Z1715,Z1715⟩,⟨(R Z2634 u52 52),Z6280,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3737,Z6965,Z3737,Z3737⟩⟩,⟨⟨Z909,(R Z5032 u117 117),Z909,Z909⟩,⟨(R u7 Z1995 7),(R (R Z5733 u38 38) u102 102),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2959 121),(R Z6454 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R Z3919 u93 93),(R Z7163 u104 104),(R Z3919 u93 93),(R Z3919 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4091,(R Z7254 u28 28),(R u1 Z17 1)⟩,⟨(R Z968 u84 84),(R Z5218 u117 117),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u121 Z2115 121),(R Z5770 u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3045 121),(R Z6548 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4383 u93 93),(R Z7483 u80 80),(R Z297 u102 102)⟩,⟨(R u26 Z1296 26),Z5435,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u76 Z2286 76),(R Z5994 u68 68),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3373,(R (R Z6747 u68 68) u119 119),Z3373,Z3373⟩⟩,⟨⟨(R Z514 u12 12),Z4558,Z7669,(R Z514 u12 12)⟩,⟨Z1577,(R (R (R (R Z5538 u38 38) u93 93) u102 102) u117 117),Z1577,Z1577⟩,⟨Z2458,(R Z6166 u119 119),Z2458,Z2458⟩,⟨Z3591,(R Z6886 u80 80),Z3591,Z3591⟩⟩,⟨⟨(R u7 Z725 7),Z4960,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u43 Z1782 43),(R (R Z5657 u38 38) u102 102),(R u43 Z1782 43),(R u43 Z1782 43)⟩,⟨Z2722,(R Z6340 u80 80),Z2722,Z2722⟩,⟨Z3789,(R Z7021 u119 119),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4212 u38 38) u102 102),(R (R Z7302 u80 80) u104 104),(R u65 Z34 65)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5241,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R Z2161 u58 58),Z5821,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨Z3124,Z6602,Z3124,Z3124⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4425 u38 38) u102 102),(R Z7528 u28 28),(R u71 Z328 71)⟩,⟨Z1369,(R (R Z5462 u38 38) u102 102),Z1369,Z1369⟩,⟨Z2332,(R (R Z6028 u68 68) u119 119),Z2332,Z2332⟩,⟨Z3425,(R (R Z6786 u68 68) u80 80),Z3425,Z3425⟩⟩,⟨⟨Z605,Z4642,(R Z7750 u28 28),Z605⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R Z5568 u93 93) u117 117),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2518 57),Z6202,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3642,(R Z6916 u119 119),Z3642,Z3642⟩⟩,⟨⟨(R Z783 u12 12),Z4986,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1833,Z5687,Z1833,Z1833⟩,⟨Z2837,Z6380,Z2837,Z2837⟩,⟨Z3840,(R Z7068 u80 80),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4318,Z7364,(R u65 Z70 65)⟩,⟨(R u88 Z1116 88),(R (R Z5262 u38 38) u102 102),(R u88 Z1116 88),(R u88 Z1116 88)⟩,⟨(R u43 Z2194 43),Z5846,(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨(R (R u126 (R Z3210 u118 118) 126) u128 128),Z6664,(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R u126 (R Z3210 u118 118) 126) u128 128)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4470 u38 38) u102 102),Z7571,(R u1 Z392 1)⟩,⟨Z1391,Z5492,Z1391,Z1391⟩,⟨(R Z2370 u38 38),Z6070,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3471,(R Z6822 u68 68),Z3471,Z3471⟩⟩,⟨⟨Z652,Z4672,(R Z7787 u104 104),Z652⟩,⟨(R u65 Z1689 65),Z5592,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6244,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3696,(R (R Z6936 u28 28) u80 80),Z3696,Z3696⟩⟩,⟨⟨Z859,(R (R (R Z5008 u38 38) u102 102) u117 117),Z859,Z859⟩,⟨(R (R Z1920 u102 102) u117 117),(R (R Z5711 u38 38) u102 102),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R u57 Z2947 57),Z6422,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3877,Z7104,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4350,(R (R Z7424 u28 28) u80 80),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u120 (R u88 Z1212 88) 120),Z5298,(R u120 (R u88 Z1212 88) 120),(R u120 (R u88 Z1212 88) 120)⟩,⟨(R u43 Z2244 43),(R Z5960 u68 68),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3321,(R (R Z6721 u28 28) u68 68),Z3321,Z3321⟩⟩,⟨⟨(R u26 Z450 26),(R (R Z4516 u38 38) u102 102),(R Z7607 u104 104),(R u26 Z450 26)⟩,⟨(R u126 Z1542 126),(R (R Z5517 u93 93) u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2429,Z6116,Z2429,Z2429⟩,⟨Z3528,(R Z6860 u68 68),Z3528,Z3528⟩⟩,⟨⟨(R Z699 u80 80),(R Z4719 u117 117),(R Z7824 u104 104),(R Z699 u80 80)⟩,⟨Z1740,Z5616,Z1740,Z1740⟩,⟨(R u116 Z2642 116),(R Z6296 u80 80),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3754,Z6973,Z3754,Z3754⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5038 u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u71 Z2018 71),(R (R Z5738 u38 38) u102 102),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2963 121),Z6464,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨Z3955,(R Z7195 u80 80),Z3955,Z3955⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4102,Z7265,(R u65 Z21 65)⟩,⟨(R (R (R u20 Z994 20) u28 28) u52 52),(R (R (R Z5224 u38 38) u93 93) u102 102),(R (R (R u20 Z994 20) u28 28) u52 52),(R (R (R u20 Z994 20) u28 28) u52 52)⟩,⟨(R u121 Z2128 121),(R Z5775 u117 117),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3057 121),(R Z6558 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4399 u93 93),Z7494,(R u7 Z315 7)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z5444,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2295,(R Z6003 u68 68),Z2295,Z2295⟩,⟨Z3382,(R Z6757 u68 68),Z3382,Z3382⟩⟩,⟨⟨(R Z545 u107 107),Z4564,(R Z7686 u119 119),(R Z545 u107 107)⟩,⟨Z1586,(R Z5545 u93 93),Z1586,Z1586⟩,⟨Z2469,(R Z6176 u80 80),Z2469,Z2469⟩,⟨Z3596,(R Z6891 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R u71 Z746 71),(R Z4966 u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1815 u107 107),(R (R Z5662 u38 38) u102 102),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2731,Z6352,Z2731,Z2731⟩,⟨Z3805,(R Z7033 u119 119),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4228,Z7320,(R u1 Z38 1)⟩,⟨Z1083,(R (R Z5247 u38 38) u102 102),Z1083,Z1083⟩,⟨Z2167,Z5827,Z2167,Z2167⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6620,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z332 71),Z4430,(R Z7541 u104 104),(R u71 Z332 71)⟩,⟨Z1374,Z5467,Z1374,Z1374⟩,⟨Z2342,Z6036,Z2342,Z2342⟩,⟨Z3441,(R Z6799 u68 68),Z3441,Z3441⟩⟩,⟨⟨Z618,Z4648,(R Z7755 u28 28),Z618⟩,⟨(R u88 Z1634 88),(R (R Z5573 u93 93) u117 117),(R u88 Z1634 88),(R u88 Z1634 88)⟩,⟨(R u121 Z2541 121),Z6212,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3651,(R Z6922 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4991 u38 38) u102 102),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1846,Z5692,Z1846,Z1846⟩,⟨(R Z2848 u56 56),Z6387,(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3859,(R Z7073 u80 80),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4328 u38 38) u102 102),(R Z7378 u104 104),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1141 7),(R (R Z5267 u38 38) u102 102),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u43 Z2200 43),Z5856,(R u43 Z2200 43),(R u43 Z2200 43)⟩,⟨(R Z3233 u64 64),(R Z6676 u104 104),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u1 Z401 1),Z4482,(R Z7588 u28 28),(R u1 Z401 1)⟩,⟨Z1427,Z5498,Z1427,Z1427⟩,⟨(R u126 Z2386 126),Z6080,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3501,(R (R Z6841 u28 28) u68 68),Z3501,Z3501⟩⟩,⟨⟨Z657,Z4687,Z7797,Z657⟩,⟨(R u65 Z1698 65),(R (R Z5598 u38 38) u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2590 116),(R Z6256 u28 28),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3713,(R (R Z6941 u80 80) u104 104),Z3713,Z3713⟩⟩,⟨⟨(R u26 Z873 26),Z5015,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1977,(R (R Z5716 u38 38) u102 102),Z1977,Z1977⟩,⟨(R u121 Z2951 121),(R Z6430 u104 104),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z3881,(R Z7133 u28 28),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4356 u117 117),(R (R Z7446 u28 28) u80 80),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u120 (R u88 Z1228 88) 120),Z5306,(R u120 (R u88 Z1228 88) 120),(R u120 (R u88 Z1228 88) 120)⟩,⟨(R u43 Z2250 43),(R Z5966 u68 68),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3326,(R Z6731 u68 68),Z3326,Z3326⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4526 u38 38) u102 102),Z7615,(R Z462 u12 12)⟩,⟨Z1554,(R Z5524 u93 93),Z1554,Z1554⟩,⟨Z2437,Z6124,Z2437,Z2437⟩,⟨Z3563,(R Z6865 u68 68),Z3563,Z3563⟩⟩,⟨⟨Z703,(R Z4923 u93 93),(R Z7834 u104 104),Z703⟩,⟨(R Z1759 u102 102),Z5630,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u116 Z2649 116),(R Z6304 u80 80),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3760,Z6979,Z3760,Z3760⟩⟩,⟨⟨(R u20 Z921 20),Z5046,(R u20 Z921 20),(R u20 Z921 20)⟩,⟨Z2048,(R (R (R Z5743 u38 38) u102 102) u117 117),Z2048,Z2048⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6474 u104 104),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨Z4062,Z7203,Z4062,Z4062⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4118,Z7287,(R u65 Z26 65)⟩,⟨Z1038,(R Z5230 u93 93),Z1038,Z1038⟩,⟨Z2143,Z5781,Z2143,Z2143⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6572,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4407 u93 93) u117 117),Z7504,(R u71 Z319 71)⟩,⟨Z1355,Z5449,Z1355,Z1355⟩,⟨Z2310,(R (R Z6010 u68 68) u104 104),Z2310,Z2310⟩,⟨Z3388,(R (R Z6764 u68 68) u80 80),Z3388,Z3388⟩⟩,⟨⟨(R u76 Z588 76),Z4582,(R Z7738 u28 28),(R u76 Z588 76)⟩,⟨Z1598,(R Z5550 u93 93),Z1598,Z1598⟩,⟨Z2481,Z6183,Z2481,Z2481⟩,⟨Z3614,Z6895,Z3614,Z3614⟩⟩,⟨⟨(R Z754 u80 80),(R Z4973 u93 93),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1819,(R Z5668 u117 117),Z1819,Z1819⟩,⟨Z2740,(R Z6363 u28 28),Z2740,Z2740⟩,⟨Z3821,Z7055,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4234,Z7334,(R u1 Z42 1)⟩,⟨(R Z1101 u30 30),Z5252,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2177,(R Z5834 u117 117),Z2177,Z2177⟩,⟨(R u62 Z3182 62),(R Z6634 u104 104),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u7 Z336 7),Z4443,Z7549,(R u7 Z336 7)⟩,⟨Z1378,Z5481,Z1378,Z1378⟩,⟨Z2347,Z6046,Z2347,Z2347⟩,⟨Z3451,(R (R Z6808 u28 28) u68 68),Z3451,Z3451⟩⟩,⟨⟨Z625,Z4656,(R (R (R Z7762 u28 28) u104 104) u119 119),Z625⟩,⟨Z1659,(R Z5580 u93 93),Z1659,Z1659⟩,⟨(R Z2556 u117 117),Z6224,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3661,Z6926,Z3661,Z3661⟩⟩,⟨⟨(R u65 Z843 65),Z4996,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1866 u68 68) u104 104),(R Z5698 u117 117),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u57 Z2939 57),(R Z6400 u119 119),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3863,(R Z7078 u80 80),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4338,(R Z7404 u80 80),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1148 7),Z5272,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u43 Z2207 43),(R Z5865 u117 117),(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨(R (R Z3258 u119 119) u128 128),(R (R Z6688 u104 104) u119 119),(R (R Z3258 u119 119) u128 128),(R (R Z3258 u119 119) u128 128)⟩⟩,⟨⟨(R u65 Z424 65),Z4494,(R (R Z7592 u28 28) u104 104),(R u65 Z424 65)⟩,⟨Z1458,(R Z5505 u117 117),Z1458,Z1458⟩,⟨(R u43 Z2402 43),Z6092,(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z3512,(R (R (R Z6847 u28 28) u68 68) u119 119),Z3512,Z3512⟩⟩,⟨⟨(R Z676 u30 30),Z4704,(R Z7802 u119 119),(R Z676 u30 30)⟩,⟨(R u65 Z1704 65),(R (R Z5603 u38 38) u102 102),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2625,Z6268,Z2625,Z2625⟩,⟨Z3719,(R Z6954 u104 104),Z3719,Z3719⟩⟩,⟨⟨(R u26 (R u20 Z878 20) 26),Z5020,(R u26 (R u20 Z878 20) 26),(R u26 (R u20 Z878 20) 26)⟩,⟨(R u7 Z1987 7),(R (R (R Z5728 u38 38) u102 102) u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2955 121),Z6438,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z3885,(R Z7153 u104 104),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R Z269 u38 38),(R Z4370 u93 93),(R Z7458 u80 80),(R Z269 u38 38)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5419 u93 93),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2259,(R Z5974 u68 68),Z2259,Z2259⟩,⟨Z3339,(R Z6735 u68 68),Z3339,Z3339⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z4532 u38 38) u102 102),(R Z7629 u119 119),(R u76 Z479 76)⟩,⟨Z1559,(R (R Z5528 u93 93) u117 117),Z1559,Z1559⟩,⟨(R Z2449 u107 107),Z6138,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3569,(R (R Z6874 u68 68) u104 104),Z3569,Z3569⟩⟩,⟨⟨(R u7 Z710 7),Z4932,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1763 u102 102),(R Z5639 u117 117),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u116 Z2695 116),(R Z6316 u80 80),(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3775,Z7002,Z3775,Z3775⟩⟩,⟨⟨Z928,(R Z5053 u117 117),Z928,Z928⟩,⟨(R Z2055 u56 56),(R (R (R Z5749 u38 38) u102 102) u117 117),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 (R u43 Z3021 43) 57),(R Z6490 u119 119),(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩,⟨Z4071,(R Z7217 u28 28),Z4071,Z4071⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38509 ok38509)
